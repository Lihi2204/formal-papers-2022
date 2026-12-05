module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "The Subdifferential
   Descent Method in a Nonsmooth Variational Problem", arXiv:2205.01093,
   https://arxiv.org/abs/2205.01093. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01093.Subdifferential

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Analytical `Example 3` and the Wirtinger–Poincaré Inequality on $[0, 1]$

Formalization of `Example 3` (Section 6, lines 534–565) of A. V. Fominyh, *The Subdifferential
Descent Method in a Nonsmooth Variational Problem* (`arXiv:2205.01093`):

1. **Wirtinger–Poincaré inequality on $[0, 1]$**: every piecewise-$C^1$ trajectory $u \in C_1[0, 1]$
   with $u(0) = u(1) = 0$ satisfies $\int_0^1 u(t)^2\,dt \le \frac{1}{8} \int_0^1 \dot{u}(t)^2\,dt$
   (`wirtinger_poincare_unit_interval`).
2. **Reduced smooth minimum (`Example 3`, line 557)**: on $[0, 1]$ with $x_1(0) = x_1(1) = 0$,
   $\overline{x}_1(t) = \sin t / \sin 1 - t$ minimizes
   $\overline{J}_0(x_1) = \int_0^1 (\dot{x}_1(t)^2 - x_1(t)^2 - 2 t x_1(t))\,dt$ over $C_1[0, 1]$
   with minimum value $\cot 1 - 2/3 \approx -0.02457$ (`example_three_reduced_min`).
3. **Nonsmooth minimum equivalence (`Example 3`, lines 558–565)**: for
   $\overline{J}(x) = \int_0^1 \max\{\dot{x}_1(t)^2 - x_1(t)^2 - 2 t x_1(t), x_2(t)\}\,dt$ with
   $x(0) = x(1) = 0$, the infimum over $C_2[0, 1]$ equals $\cot 1 - 2/3$ and is attained at
   $(\overline{x}_1, \overline{x}_2)$ for every $\overline{x}_2 \in C_1[0, 1]$ with
   $\overline{x}_2 \le \dot{\overline{x}}_1^2 - \overline{x}_1^2 - 2 t \overline{x}_1$,
   witnessed explicitly by $\overline{x}_2(t) = -6 t (1 - t)$ (`example_three_global_min`).

## Main declarations

* `Papers.arxiv_2205_01093.wirtinger_poincare_unit_interval`.
* `Papers.arxiv_2205_01093.exampleThreeReducedIntegrand`,
  `Papers.arxiv_2205_01093.exampleThreeReducedIntegrand_def`,
  `Papers.arxiv_2205_01093.exampleThreeIntegrand`,
  `Papers.arxiv_2205_01093.exampleThreeIntegrand_def`.
* `Papers.arxiv_2205_01093.example_three_reduced_min`,
  `Papers.arxiv_2205_01093.example_three_global_min`.

## Source correspondence

* `nonsmooth_variational_problem.tex` (`arXiv:2205.01093`):
  - Section 6, `Example 3` (lines 534–565): `wirtinger_poincare_unit_interval`,
    `exampleThreeReducedIntegrand`, `exampleThreeIntegrand`, `example_three_reduced_min`,
    `example_three_global_min`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2205_01093

/-- Helper Cauchy–Schwarz inequality on a real interval $[a, b]$. -/
private lemma cauchy_schwarz_real_interval {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg1 : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, g t ^ 2 := by
  have h_expand : ∀ c : ℝ,
      (∫ t in a..b, (g t - c) ^ 2) =
        (∫ t in a..b, g t ^ 2) - 2 * c * (∫ t in a..b, g t) + c ^ 2 * (b - a) := by
    intro c
    have heq : (fun t ↦ (g t - c) ^ 2) = (fun t ↦ g t ^ 2 - 2 * c * g t + c ^ 2) := by
      ext t
      ring
    rw [heq, intervalIntegral.integral_add (hg2.sub (hg1.const_mul (2 * c)))
      intervalIntegrable_const, intervalIntegral.integral_sub hg2 (hg1.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    have hq : 0 ≤ ∫ t in a..b, (g t - (∫ s in a..b, g s) / (b - a)) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
    rw [h_expand] at hq
    set A := ∫ t in a..b, g t
    set B := ∫ t in a..b, g t ^ 2
    have h1 : 2 * (A / (b - a)) * A = 2 * (A ^ 2 / (b - a)) := by ring
    have h2 : (A / (b - a)) ^ 2 * (b - a) = A ^ 2 / (b - a) := by field_simp [hpos.ne']
    rw [h1, h2] at hq
    have h3 : A ^ 2 / (b - a) ≤ B := by linarith
    rw [mul_comm]
    exact (div_le_iff₀ hpos).mp h3

private lemma intervalIntegrable_sq_of_pc {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : IsPiecewiseContinuousOn T g) :
    IntervalIntegrable (fun t ↦ g t ^ 2) volume 0 T := by
  obtain ⟨⟨S, hc⟩, ⟨M, hb⟩⟩ := hg
  refine IsPiecewiseContinuousOn.intervalIntegrable hT
    ⟨⟨S, hc.pow 2⟩, ⟨max M 0 ^ 2, fun t ht ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, abs_pow]
  have hmt : |g t| ≤ max M 0 := by
    have ht' := hb t ht
    rw [Real.norm_eq_abs] at ht'
    exact ht'.trans (le_max_left M 0)
  exact pow_le_pow_left₀ (abs_nonneg (g t)) hmt 2

/-- **Wirtinger–Poincaré inequality on $[0, 1]$**: every piecewise-$C^1$ function
$u \in C_1[0, 1]$ satisfying $u(0) = u(1) = 0$ obeys
$\int_0^1 u(t)^2\,dt \le \frac{1}{8} \int_0^1 \dot{u}(t)^2\,dt$. -/
theorem wirtinger_poincare_unit_interval {u : ℝ → ℝ}
    (hu : TauCeti.IsPiecewiseC1On u 0 1) (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    ∫ t in (0 : ℝ)..1, u t ^ 2 ≤ (1 / 8 : ℝ) * ∫ t in (0 : ℝ)..1, deriv u t ^ 2 := by
  have hu_cont : ContinuousOn u (Set.Icc 0 1) := hu.continuousOn.mono Set.Icc_subset_uIcc
  have hdu_pc : IsPiecewiseContinuousOn 1 (deriv u) :=
    isPiecewiseContinuousOn_deriv_of_isPiecewiseC1On hu
  have hdu_int : IntervalIntegrable (deriv u) volume 0 1 := hu.intervalIntegrable_deriv
  have hdu_sq_int : IntervalIntegrable (fun t ↦ deriv u t ^ 2) volume 0 1 :=
    intervalIntegrable_sq_of_pc zero_le_one hdu_pc
  have hac : AbsolutelyContinuousOnInterval u 0 1 :=
    absolutelyContinuousOnInterval_of_isPiecewiseC1On hu
  have hsub_l : Set.uIcc (0 : ℝ) (1 / 2) ⊆ Set.Icc 0 1 := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc le_rfl (by norm_num)
  have hsub_r : Set.uIcc (1 / 2 : ℝ) 1 ⊆ Set.Icc 0 1 := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc (by norm_num) le_rfl
  have hsub_uIcc : Set.Icc (0 : ℝ) 1 ⊆ Set.uIcc 0 1 := Set.Icc_subset_uIcc
  have h_left : ∫ t in (0 : ℝ)..(1 / 2), u t ^ 2 ≤
      (1 / 8 : ℝ) * ∫ t in (0 : ℝ)..(1 / 2), deriv u t ^ 2 := by
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        u t ^ 2 ≤ t * ∫ s in (0 : ℝ)..(1 / 2), deriv u s ^ 2 := by
      intro t ht
      have ht01 : Set.uIcc (0 : ℝ) t ⊆ Set.uIcc 0 1 :=
        Set.uIcc_subset_uIcc_left (hsub_uIcc ⟨ht.1, by linarith [ht.2]⟩)
      have hftc : u t = ∫ s in (0 : ℝ)..t, deriv u s := by
        have h := (hac.mono ht01).integral_deriv_eq_sub_of_finiteDimensional
        linarith [hu0]
      have hcs := cauchy_schwarz_real_interval ht.1 (hdu_int.mono_set ht01)
        (hdu_sq_int.mono_set ht01)
      have hcs' : u t ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, deriv u s ^ 2 := by
        simpa [← hftc] using hcs
      have hmono : ∫ s in (0 : ℝ)..t, deriv u s ^ 2 ≤
          ∫ s in (0 : ℝ)..(1 / 2), deriv u s ^ 2 :=
        intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (hdu_sq_int.mono_set (hsub_l.trans hsub_uIcc))
      exact hcs'.trans (mul_le_mul_of_nonneg_left hmono ht.1)
    have hlin : ∫ t in (0 : ℝ)..(1 / 2), t * ∫ s in (0 : ℝ)..(1 / 2), deriv u s ^ 2 =
        (1 / 8 : ℝ) * ∫ s in (0 : ℝ)..(1 / 2), deriv u s ^ 2 := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      norm_num
    calc
      ∫ t in (0 : ℝ)..(1 / 2), u t ^ 2 ≤
          ∫ t in (0 : ℝ)..(1 / 2), t * ∫ s in (0 : ℝ)..(1 / 2), deriv u s ^ 2 := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((hu_cont.pow 2).mono hsub_l).intervalIntegrable
          ((continuous_id.intervalIntegrable (0 : ℝ) (1 / 2)).mul_const _) hpt
      _ = (1 / 8 : ℝ) * ∫ s in (0 : ℝ)..(1 / 2), deriv u s ^ 2 := hlin
  have h_right : ∫ t in (1 / 2 : ℝ)..1, u t ^ 2 ≤
      (1 / 8 : ℝ) * ∫ t in (1 / 2 : ℝ)..1, deriv u t ^ 2 := by
    have hpt : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1,
        u t ^ 2 ≤ (1 - t) * ∫ s in (1 / 2 : ℝ)..1, deriv u s ^ 2 := by
      intro t ht
      have ht01 : Set.uIcc t 1 ⊆ Set.uIcc 0 1 :=
        Set.uIcc_subset_uIcc_right (hsub_uIcc ⟨by linarith [ht.1], ht.2⟩)
      have hftc : -u t = ∫ s in t..1, deriv u s := by
        have h := (hac.mono ht01).integral_deriv_eq_sub_of_finiteDimensional
        linarith [hu1]
      have hcs := cauchy_schwarz_real_interval ht.2 (hdu_int.mono_set ht01)
        (hdu_sq_int.mono_set ht01)
      have hcs' : u t ^ 2 ≤ (1 - t) * ∫ s in t..1, deriv u s ^ 2 := by
        have hsq : (-u t) ^ 2 = u t ^ 2 := by ring
        simpa [← hftc, hsq] using hcs
      have hmono : ∫ s in t..1, deriv u s ^ 2 ≤ ∫ s in (1 / 2 : ℝ)..1, deriv u s ^ 2 :=
        intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (hdu_sq_int.mono_set (hsub_r.trans hsub_uIcc))
      exact hcs'.trans (mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr ht.2))
    have hlin : ∫ t in (1 / 2 : ℝ)..1, (1 - t) * ∫ s in (1 / 2 : ℝ)..1, deriv u s ^ 2 =
        (1 / 8 : ℝ) * ∫ s in (1 / 2 : ℝ)..1, deriv u s ^ 2 := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub intervalIntegrable_const
          (continuous_id'.intervalIntegrable (1 / 2 : ℝ) 1),
        intervalIntegral.integral_const, integral_id]
      simp only [smul_eq_mul]
      norm_num
    calc
      ∫ t in (1 / 2 : ℝ)..1, u t ^ 2 ≤
          ∫ t in (1 / 2 : ℝ)..1, (1 - t) * ∫ s in (1 / 2 : ℝ)..1, deriv u s ^ 2 := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((hu_cont.pow 2).mono hsub_r).intervalIntegrable
          ((intervalIntegrable_const.sub
            (continuous_id'.intervalIntegrable (1 / 2 : ℝ) 1)).mul_const _) hpt
      _ = (1 / 8 : ℝ) * ∫ s in (1 / 2 : ℝ)..1, deriv u s ^ 2 := hlin
  have hsplit1 : (∫ t in (0 : ℝ)..(1 / 2), u t ^ 2) + (∫ t in (1 / 2 : ℝ)..1, u t ^ 2) =
      ∫ t in (0 : ℝ)..1, u t ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hu_cont.pow 2).mono hsub_l).intervalIntegrable
      ((hu_cont.pow 2).mono hsub_r).intervalIntegrable
  have hsplit2 : (∫ t in (0 : ℝ)..(1 / 2), deriv u t ^ 2) +
      (∫ t in (1 / 2 : ℝ)..1, deriv u t ^ 2) = ∫ t in (0 : ℝ)..1, deriv u t ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals
      (hdu_sq_int.mono_set (hsub_l.trans hsub_uIcc))
      (hdu_sq_int.mono_set (hsub_r.trans hsub_uIcc))
  linarith

/-- Smooth reduced integrand $y_1^2 - x_1^2 - 2 t x_1$ of `Example 3` (line 556). -/
def exampleThreeReducedIntegrand (x₁ y₁ t : ℝ) : ℝ :=
  y₁ ^ 2 - x₁ ^ 2 - 2 * t * x₁

/-- Definitional characterization of `exampleThreeReducedIntegrand`. -/
lemma exampleThreeReducedIntegrand_def (x₁ y₁ t : ℝ) :
    exampleThreeReducedIntegrand x₁ y₁ t = y₁ ^ 2 - x₁ ^ 2 - 2 * t * x₁ := by
  unfold exampleThreeReducedIntegrand
  rfl

/-- Nonsmooth integrand $f_3(x, y, t) = \max\{\dot{x}_1^2 - x_1^2 - 2 t x_1, x_2\}$ of
`Example 3` (line 536). -/
noncomputable def exampleThreeIntegrand (w : StateDeriv 2) (t : ℝ) : ℝ :=
  max
    (exampleThreeReducedIntegrand
      (WithLp.ofLp (statePart w) 0) (WithLp.ofLp (derivPart w) 0) t)
    (WithLp.ofLp (statePart w) 1)

/-- Definitional characterization of `exampleThreeIntegrand`. -/
lemma exampleThreeIntegrand_def (w : StateDeriv 2) (t : ℝ) :
    exampleThreeIntegrand w t =
      max
        (exampleThreeReducedIntegrand
          (WithLp.ofLp (statePart w) 0) (WithLp.ofLp (derivPart w) 0) t)
        (WithLp.ofLp (statePart w) 1) := by
  unfold exampleThreeIntegrand
  rfl

/-- **`Example 3` reduced smooth minimizer (line 557)**: on $[0, 1]$ with $x_1(0) = x_1(1) = 0$,
$\overline{x}_1(t) = \frac{\sin t}{\sin 1} - t$ uniquely minimizes
$\overline{J}_0(x_1) = \int_0^1 (\dot{x}_1(t)^2 - x_1(t)^2 - 2 t x_1(t))\,dt$ over all
$x_1 \in C_1[0, 1]$ with exact minimum value
$\overline{J}_0(\overline{x}_1) = \cot 1 - \frac{2}{3} \approx -0.02457$. -/
theorem example_three_reduced_min :
    let xBar1 : ℝ → ℝ := fun t ↦ Real.sin t / Real.sin 1 - t
    let dxBar1 : ℝ → ℝ := fun t ↦ Real.cos t / Real.sin 1 - 1
    xBar1 0 = 0 ∧
    xBar1 1 = 0 ∧
    (∫ t in (0 : ℝ)..1, exampleThreeReducedIntegrand (xBar1 t) (dxBar1 t) t) =
      Real.cos 1 / Real.sin 1 - 2 / 3 ∧
    (∀ x₁ : ℝ → ℝ, TauCeti.IsPiecewiseC1On x₁ 0 1 → x₁ 0 = 0 → x₁ 1 = 0 →
      ∫ t in (0 : ℝ)..1, exampleThreeReducedIntegrand (xBar1 t) (dxBar1 t) t ≤
        ∫ t in (0 : ℝ)..1, exampleThreeReducedIntegrand (x₁ t) (deriv x₁ t) t) := by
  dsimp only
  have hpi2 : (2 : ℝ) < Real.pi := by
    have hlt := Real.sin_lt (half_pos Real.pi_pos)
    rw [Real.sin_pi_div_two] at hlt
    linarith
  have hsin1 : Real.sin 1 ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith)).ne'
  refine ⟨by simp, by simp [div_self hsin1], ?_, ?_⟩
  · let F : ℝ → ℝ := fun t ↦
      Real.sin t * Real.cos t / Real.sin 1 ^ 2 - 2 * Real.sin t / Real.sin 1 + t + t ^ 3 / 3
    have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F
          (exampleThreeReducedIntegrand (Real.sin t / Real.sin 1 - t)
            (Real.cos t / Real.sin 1 - 1) t) t := by
      intro t _
      have hd1 : HasDerivAt (fun s ↦ Real.sin s * Real.cos s / Real.sin 1 ^ 2)
          ((Real.cos t * Real.cos t + Real.sin t * (-Real.sin t)) / Real.sin 1 ^ 2) t :=
        ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).div_const _
      have hd2 : HasDerivAt (fun s ↦ 2 * Real.sin s / Real.sin 1)
          (2 * Real.cos t / Real.sin 1) t :=
        ((Real.hasDerivAt_sin t).const_mul 2).div_const _
      have hd3 : HasDerivAt (fun s ↦ s ^ 3 / 3) (3 * t ^ 2 / 3) t := by
        simpa using (((hasDerivAt_id t).pow 3).div_const (3 : ℝ))
      dsimp only [F]
      refine (((hd1.sub hd2).add (hasDerivAt_id t)).add hd3).congr_deriv ?_
      rw [exampleThreeReducedIntegrand_def]
      field_simp [hsin1]
      ring
    have hint : IntervalIntegrable
        (fun t ↦ exampleThreeReducedIntegrand (Real.sin t / Real.sin 1 - t)
          (Real.cos t / Real.sin 1 - 1) t) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      unfold exampleThreeReducedIntegrand
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
    simp only [F, Real.sin_zero, Real.cos_zero, zero_mul, zero_div, mul_zero, sub_zero, add_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    field_simp [hsin1]
    ring
  · intro x₁ hx1 hx1_0 hx1_1
    let xBar1 : ℝ → ℝ := fun t ↦ Real.sin t / Real.sin 1 - t
    let dxBar1 : ℝ → ℝ := fun t ↦ Real.cos t / Real.sin 1 - 1
    let h : ℝ → ℝ := fun t ↦ x₁ t - xBar1 t
    have hxBar1_c1 : TauCeti.IsPiecewiseC1On xBar1 0 1 :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn
        (((Real.contDiff_sin.div_const _).sub contDiff_id).contDiffOn)
    have hdxBar1_c1 : TauCeti.IsPiecewiseC1On dxBar1 0 1 :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn
        (((Real.contDiff_cos.div_const _).sub contDiff_const).contDiffOn)
    have hh_c1 : TauCeti.IsPiecewiseC1On h 0 1 := hx1.sub hxBar1_c1
    have hh0 : h 0 = 0 := by simp [h, xBar1, hx1_0]
    have hh1 : h 1 = 0 := by simp [h, xBar1, hx1_1, div_self hsin1]
    have hx1_cont : ContinuousOn x₁ (Set.Icc 0 1) := hx1.continuousOn.mono Set.Icc_subset_uIcc
    have hh_cont : ContinuousOn h (Set.Icc 0 1) := hh_c1.continuousOn.mono Set.Icc_subset_uIcc
    have hdh_pc : IsPiecewiseContinuousOn 1 (deriv h) :=
      isPiecewiseContinuousOn_deriv_of_isPiecewiseC1On hh_c1
    have hdh_int : IntervalIntegrable (deriv h) volume 0 1 := hh_c1.intervalIntegrable_deriv
    have hdh_sq_int : IntervalIntegrable (fun t ↦ deriv h t ^ 2) volume 0 1 :=
      intervalIntegrable_sq_of_pc zero_le_one hdh_pc
    have hdx1_pc : IsPiecewiseContinuousOn 1 (deriv x₁) :=
      isPiecewiseContinuousOn_deriv_of_isPiecewiseC1On hx1
    have hdx1_sq_int : IntervalIntegrable (fun t ↦ deriv x₁ t ^ 2) volume 0 1 :=
      intervalIntegrable_sq_of_pc zero_le_one hdx1_pc
    have hh_ae_deriv : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → HasDerivAt h (deriv h t) t := by
      obtain ⟨p, hp⟩ := hh_c1.exists_finset_differentiableAt
      have hnull : ∀ᵐ t ∂volume, t ∉ ((p ∪ {0, 1} : Finset ℝ) : Set ℝ) := by
        rw [ae_iff]
        exact measure_mono_null (fun _ ht ↦ Classical.not_not.mp ht)
          ((p ∪ {0, 1} : Finset ℝ).countable_toSet.measure_zero volume)
      filter_upwards [hnull] with t ht hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
      have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 ht.2.2⟩
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hp
      exact (hp t ⟨ht_Ioo, ht.1⟩).hasDerivAt
    have hx1_ae_eq : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → deriv x₁ t = deriv h t + dxBar1 t := by
      obtain ⟨p, hp⟩ := hx1.exists_finset_differentiableAt
      have hnull : ∀ᵐ t ∂volume, t ∉ ((p ∪ {0, 1} : Finset ℝ) : Set ℝ) := by
        rw [ae_iff]
        exact measure_mono_null (fun _ ht ↦ Classical.not_not.mp ht)
          ((p ∪ {0, 1} : Finset ℝ).countable_toSet.measure_zero volume)
      filter_upwards [hnull] with t ht hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
      have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 ht.2.2⟩
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hp
      have hdx1_at : HasDerivAt x₁ (deriv x₁ t) t := (hp t ⟨ht_Ioo, ht.1⟩).hasDerivAt
      have hdxBar1_at : HasDerivAt xBar1 (dxBar1 t) t :=
        ((Real.hasDerivAt_sin t).div_const (Real.sin 1)).sub (hasDerivAt_id t)
      have hh_at : HasDerivAt h (deriv x₁ t - dxBar1 t) t := hdx1_at.sub hdxBar1_at
      linarith [hh_at.deriv]
    have hibp : ∫ t in (0 : ℝ)..1, (dxBar1 t * deriv h t - (xBar1 t + t) * h t) = 0 := by
      have hac_dxBar1 := absolutelyContinuousOnInterval_of_isPiecewiseC1On hdxBar1_c1
      have hac_h := absolutelyContinuousOnInterval_of_isPiecewiseC1On hh_c1
      have hdd_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
          HasDerivAt dxBar1 (-Real.sin t / Real.sin 1) t :=
        Filter.Eventually.of_forall fun t _ ↦
          ((Real.hasDerivAt_cos t).div_const (Real.sin 1)).sub_const 1
      have hparts := hac_dxBar1.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hac_h
        hdd_ae hh_ae_deriv
      rw [hh0, hh1, mul_zero, mul_zero, sub_zero, zero_sub] at hparts
      have hc1 : ContinuousOn dxBar1 (Set.Icc 0 1) := by
        unfold dxBar1
        exact Continuous.continuousOn (by fun_prop)
      have hc2 : ContinuousOn (fun t ↦ xBar1 t + t) (Set.Icc 0 1) := by
        unfold xBar1
        exact Continuous.continuousOn (by fun_prop)
      have hint_a : IntervalIntegrable (fun t ↦ dxBar1 t * deriv h t) volume 0 1 :=
        hdh_int.continuousOn_mul (hc1.mono (by rw [Set.uIcc_of_le zero_le_one]))
      have hint_b : IntervalIntegrable (fun t ↦ (xBar1 t + t) * h t) volume 0 1 :=
        ((hc2.mul hh_cont).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      have heq_sin :
          (∫ t in (0 : ℝ)..1, (-Real.sin t / Real.sin 1) * h t) =
            -(∫ t in (0 : ℝ)..1, (xBar1 t + t) * h t) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp only [xBar1]
        ring
      rw [intervalIntegral.integral_sub hint_a hint_b, hparts, heq_sin]
      ring
    have hwp := wirtinger_poincare_unit_interval hh_c1 hh0 hh1
    have hint_bar : IntervalIntegrable
        (fun t ↦ exampleThreeReducedIntegrand (xBar1 t) (dxBar1 t) t) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      unfold exampleThreeReducedIntegrand xBar1 dxBar1
      fun_prop
    have hint_x1 : IntervalIntegrable
        (fun t ↦ exampleThreeReducedIntegrand (x₁ t) (deriv x₁ t) t) volume 0 1 := by
      have hint_tail : IntervalIntegrable (fun t ↦ x₁ t ^ 2 + 2 * t * x₁ t) volume 0 1 :=
        (((hx1_cont.pow 2).add (((continuousOn_const.mul continuous_id.continuousOn).mul
          hx1_cont))).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      have heq : (fun t ↦ exampleThreeReducedIntegrand (x₁ t) (deriv x₁ t) t) =
          fun t ↦ deriv x₁ t ^ 2 - (x₁ t ^ 2 + 2 * t * x₁ t) := by
        ext t
        simp only [exampleThreeReducedIntegrand_def]
        ring
      rw [heq]
      exact hdx1_sq_int.sub hint_tail
    have hquad : IntervalIntegrable (fun t ↦ deriv h t ^ 2 - h t ^ 2) volume 0 1 :=
      hdh_sq_int.sub
        (((hh_cont.pow 2).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
    have hlin_int : IntervalIntegrable
        (fun t ↦ 2 * (dxBar1 t * deriv h t - (xBar1 t + t) * h t)) volume 0 1 := by
      have hc1 : ContinuousOn dxBar1 (Set.Icc 0 1) := by
        unfold dxBar1
        exact Continuous.continuousOn (by fun_prop)
      have hc2 : ContinuousOn (fun t ↦ xBar1 t + t) (Set.Icc 0 1) := by
        unfold xBar1
        exact Continuous.continuousOn (by fun_prop)
      have hint_a : IntervalIntegrable (fun t ↦ dxBar1 t * deriv h t) volume 0 1 :=
        hdh_int.continuousOn_mul (hc1.mono (by rw [Set.uIcc_of_le zero_le_one]))
      have hint_b : IntervalIntegrable (fun t ↦ (xBar1 t + t) * h t) volume 0 1 :=
        ((hc2.mul hh_cont).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      exact (hint_a.sub hint_b).const_mul 2
    have hdiff :
        (∫ t in (0 : ℝ)..1, exampleThreeReducedIntegrand (x₁ t) (deriv x₁ t) t) -
        (∫ t in (0 : ℝ)..1, exampleThreeReducedIntegrand (xBar1 t) (dxBar1 t) t) =
        (∫ t in (0 : ℝ)..1, (deriv h t ^ 2 - h t ^ 2)) +
        2 * ∫ t in (0 : ℝ)..1, (dxBar1 t * deriv h t - (xBar1 t + t) * h t) := by
      rw [← intervalIntegral.integral_sub hint_x1 hint_bar, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hquad hlin_int]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hx1_ae_eq] with t ht hmem
      have hdx1_t := ht hmem
      have hx1_t : x₁ t = h t + xBar1 t := by simp only [h]; ring
      simp only [exampleThreeReducedIntegrand_def, hdx1_t, hx1_t]
      ring
    have hquad_nn : 0 ≤ ∫ t in (0 : ℝ)..1, (deriv h t ^ 2 - h t ^ 2) := by
      have hh_sq_int : IntervalIntegrable (fun t ↦ h t ^ 2) volume 0 1 :=
        ((hh_cont.pow 2).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      rw [intervalIntegral.integral_sub hdh_sq_int hh_sq_int]
      have hdh_nn : 0 ≤ ∫ t in (0 : ℝ)..1, deriv h t ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
      linarith
    linarith

/-- **`Example 3` nonsmooth global minimum equivalence (lines 558–565)**: for all $x \in
C_2[0, 1]$ vanishing in its first component at $0$ and $1$ (and in particular $x(0) = x(1) = 0$),
we have $\overline{J}(x) \ge \overline{J}_0(\overline{x}_1) = \cot 1 - \frac{2}{3}$, with
equality attained at $(\overline{x}_1, \overline{x}_2)$ for every $\overline{x}_2 \in C_1[0, 1]$
satisfying $\overline{x}_2(t) \le \dot{\overline{x}}_1(t)^2 - \overline{x}_1(t)^2 -
2 t \overline{x}_1(t)$ on $[0, 1]$ (witnessed explicitly by $\overline{x}_2(t) = -6 t (1 - t)$,
matching the paper's note that the reduced integrand is positive at $t = 0$ and $t = 1$ so
non-unique $C_2[0, 1]$ minimizers with $x(0) = x(1) = 0$ exist). -/
theorem example_three_global_min :
    let xBar1 : ℝ → ℝ := fun t ↦ Real.sin t / Real.sin 1 - t
    let dxBar1 : ℝ → ℝ := fun t ↦ Real.cos t / Real.sin 1 - 1
    (∀ x : ℝ → Eucl 2, TauCeti.IsPiecewiseC1On x 0 1 →
      WithLp.ofLp (x 0) 0 = 0 → WithLp.ofLp (x 1) 0 = 0 →
      Real.cos 1 / Real.sin 1 - 2 / 3 ≤
        bolzaFunctional 1 exampleThreeIntegrand x (deriv x)) ∧
    (∀ x₂ : ℝ → ℝ, TauCeti.IsPiecewiseC1On x₂ 0 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, x₂ t ≤ exampleThreeReducedIntegrand (xBar1 t) (dxBar1 t) t) →
      let xStar : ℝ → Eucl 2 := fun t ↦ WithLp.toLp 2 ![xBar1 t, x₂ t]
      TauCeti.IsPiecewiseC1On xStar 0 1 ∧
      bolzaFunctional 1 exampleThreeIntegrand xStar (deriv xStar) =
        Real.cos 1 / Real.sin 1 - 2 / 3) ∧
    (let x₂ : ℝ → ℝ := fun t ↦ -6 * t * (1 - t)
     let xStar : ℝ → Eucl 2 := fun t ↦ WithLp.toLp 2 ![xBar1 t, x₂ t]
     TauCeti.IsPiecewiseC1On xStar 0 1 ∧ xStar 0 = 0 ∧ xStar 1 = 0 ∧
     (∀ t ∈ Set.Icc (0 : ℝ) 1, x₂ t ≤ exampleThreeReducedIntegrand (xBar1 t) (dxBar1 t) t) ∧
     bolzaFunctional 1 exampleThreeIntegrand xStar (deriv xStar) =
       Real.cos 1 / Real.sin 1 - 2 / 3) := by
  dsimp only
  let xBar1 : ℝ → ℝ := fun t ↦ Real.sin t / Real.sin 1 - t
  let dxBar1 : ℝ → ℝ := fun t ↦ Real.cos t / Real.sin 1 - 1
  have hpi2 : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hsin1 : Real.sin 1 ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith)).ne'
  let proj0 : Eucl 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  have hmk_c1 : ∀ x₂ : ℝ → ℝ, TauCeti.IsPiecewiseC1On x₂ 0 1 →
      TauCeti.IsPiecewiseC1On (fun t ↦ WithLp.toLp 2 ![xBar1 t, x₂ t]) 0 1 := by
    intro x₂ hx₂
    let e₀ : Eucl 2 := WithLp.toLp 2 ![1, 0]
    let e₁ : Eucl 2 := WithLp.toLp 2 ![0, 1]
    have hbar_c1 : TauCeti.IsPiecewiseC1On xBar1 0 1 :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn
        (((Real.contDiff_sin.div_const _).sub contDiff_id).contDiffOn)
    have h0 : TauCeti.IsPiecewiseC1On (fun t ↦ xBar1 t • e₀) 0 1 :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight e₀).contDiff.contDiffOn.comp_isPiecewiseC1On
        hbar_c1 (mapsTo_univ _ _)
    have h1 : TauCeti.IsPiecewiseC1On (fun t ↦ x₂ t • e₁) 0 1 :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight e₁).contDiff.contDiffOn.comp_isPiecewiseC1On
        hx₂ (mapsTo_univ _ _)
    refine (h0.add h1).congr fun t _ ↦ ?_
    ext i
    fin_cases i <;> simp [e₀, e₁]
  have hmk_val : ∀ x₂ : ℝ → ℝ, TauCeti.IsPiecewiseC1On x₂ 0 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, x₂ t ≤ exampleThreeReducedIntegrand (xBar1 t) (dxBar1 t) t) →
      bolzaFunctional 1 exampleThreeIntegrand (fun t ↦ WithLp.toLp 2 ![xBar1 t, x₂ t])
        (deriv fun t ↦ WithLp.toLp 2 ![xBar1 t, x₂ t]) = Real.cos 1 / Real.sin 1 - 2 / 3 := by
    intro x₂ hx₂ hx₂_le
    let xStar : ℝ → Eucl 2 := fun t ↦ WithLp.toLp 2 ![xBar1 t, x₂ t]
    obtain ⟨p, hp⟩ := hx₂.exists_finset_differentiableAt
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        exampleThreeIntegrand (pairStateDeriv (xStar t) (deriv xStar t)) t =
          exampleThreeReducedIntegrand (xBar1 t) (dxBar1 t) t := by
      have hnull : ∀ᵐ t ∂volume, t ∉ ((p ∪ {0, 1} : Finset ℝ) : Set ℝ) := by
        rw [ae_iff]
        exact measure_mono_null (fun _ ht ↦ Classical.not_not.mp ht)
          ((p ∪ {0, 1} : Finset ℝ).countable_toSet.measure_zero volume)
      filter_upwards [hnull] with t ht hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
      have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 ht.2.2⟩
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hp
      have hx2_diff := hp t ⟨ht_Ioo, ht.1⟩
      have hxBar_diff : DifferentiableAt ℝ xBar1 t :=
        (((Real.hasDerivAt_sin t).div_const (Real.sin 1)).sub (hasDerivAt_id t)).differentiableAt
      have heq_proj : (fun s ↦ WithLp.ofLp (xStar s) 0) = xBar1 := funext fun s ↦ rfl
      have hcomp_diff : DifferentiableAt ℝ xStar t := by
        let e₀ : Eucl 2 := WithLp.toLp 2 ![1, 0]
        let e₁ : Eucl 2 := WithLp.toLp 2 ![0, 1]
        have heq_star : xStar = fun s ↦ xBar1 s • e₀ + x₂ s • e₁ := by
          ext s i
          fin_cases i <;> simp [xStar, e₀, e₁]
        rw [heq_star]
        exact (hxBar_diff.smul_const e₀).add (hx2_diff.smul_const e₁)
      have hderiv0 : WithLp.ofLp (deriv xStar t) 0 = dxBar1 t := by
        have hd := proj0.hasFDerivAt.comp_hasDerivAt t hcomp_diff.hasDerivAt
        have hhd : HasDerivAt (fun s ↦ WithLp.ofLp (xStar s) 0)
            (WithLp.ofLp (deriv xStar t) 0) t := hd
        rw [heq_proj] at hhd
        have hd_bar : HasDerivAt xBar1 (dxBar1 t) t :=
          ((Real.hasDerivAt_sin t).div_const (Real.sin 1)).sub (hasDerivAt_id t)
        exact hhd.unique hd_bar
      simp only [exampleThreeIntegrand_def, statePart_pairStateDeriv, derivPart_pairStateDeriv,
        xStar, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, hderiv0]
      exact max_eq_left (hx₂_le t (Set.Ioo_subset_Icc_self ht_Ioo))
    rw [bolzaFunctional_def, intervalIntegral.integral_congr_ae hae]
    exact example_three_reduced_min.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hx0 hx1
    let x₀ : ℝ → ℝ := fun t ↦ WithLp.ofLp (x t) 0
    have hx0_c1 : TauCeti.IsPiecewiseC1On x₀ 0 1 :=
      (proj0.contDiff.contDiffOn.comp_isPiecewiseC1On hx (mapsTo_univ _ _)).congr fun _ _ ↦ rfl
    have hred := example_three_reduced_min.2.2.2 x₀ hx0_c1 hx0 hx1
    have hval := example_three_reduced_min.2.2.1
    dsimp only at hred hval
    have hx_cont : ContinuousOn x (Set.Icc 0 1) := hx.continuousOn.mono Set.Icc_subset_uIcc
    have hx0_cont : ContinuousOn x₀ (Set.Icc 0 1) :=
      (continuous_apply 0).comp_continuousOn ((PiLp.continuous_ofLp 2 _).comp_continuousOn hx_cont)
    have hx1_cont : ContinuousOn (fun t ↦ WithLp.ofLp (x t) 1) (Set.Icc 0 1) :=
      (continuous_apply 1).comp_continuousOn ((PiLp.continuous_ofLp 2 _).comp_continuousOn hx_cont)
    have hdx_pc : IsPiecewiseContinuousOn 1 (deriv x) :=
      isPiecewiseContinuousOn_deriv_of_isPiecewiseC1On hx
    have hdx0_pc : IsPiecewiseContinuousOn 1 (fun t ↦ WithLp.ofLp (deriv x t) 0) := by
      obtain ⟨⟨S, hc⟩, ⟨M, hb⟩⟩ := hdx_pc
      refine ⟨⟨S, (continuous_apply 0).comp_continuousOn
        ((PiLp.continuous_ofLp 2 _).comp_continuousOn hc)⟩, ⟨M, fun t ht ↦ ?_⟩⟩
      calc
        ‖WithLp.ofLp (deriv x t) 0‖ ≤ ‖deriv x t‖ := by
          rw [Real.norm_eq_abs]
          exact PiLp.norm_apply_le (deriv x t) 0
        _ ≤ M := hb t ht
    have hint_red : IntervalIntegrable
        (fun t ↦ exampleThreeReducedIntegrand (x₀ t) (deriv x₀ t) t) volume 0 1 := by
      have hdx0_sq := intervalIntegrable_sq_of_pc zero_le_one
        (isPiecewiseContinuousOn_deriv_of_isPiecewiseC1On hx0_c1)
      have hint_tail : IntervalIntegrable (fun t ↦ x₀ t ^ 2 + 2 * t * x₀ t) volume 0 1 :=
        (((hx0_cont.pow 2).add ((continuousOn_const.mul continuous_id.continuousOn).mul
          hx0_cont)).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      have heq : (fun t ↦ exampleThreeReducedIntegrand (x₀ t) (deriv x₀ t) t) =
          fun t ↦ deriv x₀ t ^ 2 - (x₀ t ^ 2 + 2 * t * x₀ t) := by
        ext t
        simp only [exampleThreeReducedIntegrand_def]
        ring
      rw [heq]
      exact hdx0_sq.sub hint_tail
    have hint_full : IntervalIntegrable
        (fun t ↦ exampleThreeIntegrand (pairStateDeriv (x t) (deriv x t)) t) volume 0 1 := by
      have hpc_full : IsPiecewiseContinuousOn 1
          (fun t ↦ exampleThreeIntegrand (pairStateDeriv (x t) (deriv x t)) t) := by
        obtain ⟨⟨S, hc_dx⟩, ⟨M_dx, hb_dx⟩⟩ := hdx0_pc
        obtain ⟨M₀, hb₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hx0_cont
        obtain ⟨M₁, hb₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hx1_cont
        refine ⟨⟨S, ?_⟩, ⟨max (max M_dx 0 ^ 2 + max M₀ 0 ^ 2 + 2 * max M₀ 0) (max M₁ 0),
            fun t ht ↦ ?_⟩⟩
        · have hc_red : ContinuousOn (fun t ↦ exampleThreeReducedIntegrand (x₀ t)
              (WithLp.ofLp (deriv x t) 0) t) (Set.Icc 0 1 \ (S : Set ℝ)) := by
            have hx0_s : ContinuousOn x₀ (Set.Icc 0 1 \ (S : Set ℝ)) :=
              hx0_cont.mono Set.sdiff_subset
            exact ((hc_dx.pow 2).sub (hx0_s.pow 2)).sub
              (((continuousOn_const.mul continuous_id.continuousOn).mono Set.sdiff_subset).mul
                hx0_s)
          have hmax : ContinuousOn (fun t ↦ max
              (exampleThreeReducedIntegrand (x₀ t) (WithLp.ofLp (deriv x t) 0) t)
              (WithLp.ofLp (x t) 1)) (Set.Icc 0 1 \ (S : Set ℝ)) :=
            hc_red.sup (hx1_cont.mono Set.sdiff_subset)
          simpa [exampleThreeIntegrand_def, x₀] using hmax
        · simp only [exampleThreeIntegrand_def, statePart_pairStateDeriv, derivPart_pairStateDeriv,
            exampleThreeReducedIntegrand_def, Real.norm_eq_abs]
          have hbd_dx : |WithLp.ofLp (deriv x t) 0| ≤ max M_dx 0 := by
            have h1 := hb_dx t ht
            rw [Real.norm_eq_abs] at h1
            exact h1.trans (le_max_left _ _)
          have hbd_0 : |WithLp.ofLp (x t) 0| ≤ max M₀ 0 := by
            have h1 := hb₀ t ht
            rw [Real.norm_eq_abs] at h1
            exact h1.trans (le_max_left _ _)
          have hbd_1 : |WithLp.ofLp (x t) 1| ≤ max M₁ 0 := by
            have h1 := hb₁ t ht
            rw [Real.norm_eq_abs] at h1
            exact h1.trans (le_max_left _ _)
          have hbd_red :
              |WithLp.ofLp (deriv x t) 0 ^ 2 - WithLp.ofLp (x t) 0 ^ 2 -
                2 * t * WithLp.ofLp (x t) 0| ≤
                max M_dx 0 ^ 2 + max M₀ 0 ^ 2 + 2 * max M₀ 0 := by
            calc
              |WithLp.ofLp (deriv x t) 0 ^ 2 - WithLp.ofLp (x t) 0 ^ 2 -
                  2 * t * WithLp.ofLp (x t) 0| ≤
                  |WithLp.ofLp (deriv x t) 0 ^ 2 - WithLp.ofLp (x t) 0 ^ 2| +
                    |2 * t * WithLp.ofLp (x t) 0| := abs_sub _ _
              _ ≤ (|WithLp.ofLp (deriv x t) 0 ^ 2| + |WithLp.ofLp (x t) 0 ^ 2|) +
                    2 * |t| * |WithLp.ofLp (x t) 0| := by
                  refine add_le_add (abs_sub _ _) ?_
                  rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
              _ ≤ (max M_dx 0 ^ 2 + max M₀ 0 ^ 2) + 2 * 1 * max M₀ 0 := by
                  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
                  refine add_le_add (add_le_add ?_ ?_) ?_
                  · rw [abs_pow]
                    exact pow_le_pow_left₀ (abs_nonneg _) hbd_dx 2
                  · rw [abs_pow]
                    exact pow_le_pow_left₀ (abs_nonneg _) hbd_0 2
                  · refine mul_le_mul (mul_le_mul_of_nonneg_left ht_abs zero_le_two) hbd_0
                      (abs_nonneg _) (by positivity)
              _ = max M_dx 0 ^ 2 + max M₀ 0 ^ 2 + 2 * max M₀ 0 := by ring
          have hlow : -max (max M_dx 0 ^ 2 + max M₀ 0 ^ 2 + 2 * max M₀ 0) (max M₁ 0) ≤
              max (WithLp.ofLp (deriv x t) 0 ^ 2 - WithLp.ofLp (x t) 0 ^ 2 -
                2 * t * WithLp.ofLp (x t) 0) (WithLp.ofLp (x t) 1) := by
            calc
              -max (max M_dx 0 ^ 2 + max M₀ 0 ^ 2 + 2 * max M₀ 0) (max M₁ 0)
                  ≤ -(max M₁ 0) := neg_le_neg (le_max_right _ _)
              _ ≤ -|WithLp.ofLp (x t) 1| := neg_le_neg hbd_1
              _ ≤ WithLp.ofLp (x t) 1 := neg_abs_le (WithLp.ofLp (x t) 1)
              _ ≤ max _ (WithLp.ofLp (x t) 1) := le_max_right _ _
          exact abs_le.mpr ⟨hlow,
            max_le (le_trans (le_abs_self _) (hbd_red.trans (le_max_left _ _)))
              (le_trans (le_abs_self _) (hbd_1.trans (le_max_right _ _)))⟩
      exact hpc_full.intervalIntegrable zero_le_one
    have hderiv_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        deriv x₀ t = WithLp.ofLp (deriv x t) 0 := by
      obtain ⟨p, hp⟩ := hx.exists_finset_differentiableAt
      have hnull : ∀ᵐ t ∂volume, t ∉ ((p ∪ {0, 1} : Finset ℝ) : Set ℝ) := by
        rw [ae_iff]
        exact measure_mono_null (fun _ ht ↦ Classical.not_not.mp ht)
          ((p ∪ {0, 1} : Finset ℝ).countable_toSet.measure_zero volume)
      filter_upwards [hnull] with t ht hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
      have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 ht.2.2⟩
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hp
      exact (proj0.hasFDerivAt.comp_hasDerivAt t (hp t ⟨ht_Ioo, ht.1⟩).hasDerivAt).deriv
    have hmono :
        (∫ t in (0 : ℝ)..1, exampleThreeReducedIntegrand (x₀ t) (deriv x₀ t) t) ≤
          ∫ t in (0 : ℝ)..1, exampleThreeIntegrand (pairStateDeriv (x t) (deriv x t)) t := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine MeasureTheory.integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_red)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_full) ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hderiv_ae] with t ht hmem
      simp only [exampleThreeIntegrand_def, statePart_pairStateDeriv, derivPart_pairStateDeriv,
        ← ht (by rwa [Set.uIoc_of_le zero_le_one])]
      exact le_max_left _ _
    rw [bolzaFunctional_def]
    linarith
  · intro x₂ hx₂ hx₂_le
    exact ⟨hmk_c1 x₂ hx₂, hmk_val x₂ hx₂ hx₂_le⟩
  · let x₂ : ℝ → ℝ := fun t ↦ -6 * t * (1 - t)
    have hx₂_c1 : TauCeti.IsPiecewiseC1On x₂ 0 1 :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn
        (((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).contDiffOn)
    have hx₂_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        x₂ t ≤ exampleThreeReducedIntegrand (xBar1 t) (dxBar1 t) t := by
      intro t ht
      have hsin_half : (1 / 2 : ℝ) < Real.sin 1 := by
        have hlt_pi6 : Real.pi / 6 < 1 := by linarith [Real.pi_lt_four]
        have h1_lt : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
        have hmono := Real.strictMonoOn_sin
          (⟨by linarith [Real.pi_pos], by linarith⟩ :
            Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
          (⟨by linarith [Real.pi_pos], h1_lt.le⟩ :
            (1 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
          hlt_pi6
        simpa [Real.sin_pi_div_six] using hmono
      have hsin_pos : 0 < Real.sin 1 := by linarith
      have hdx_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖dxBar1 s‖ ≤ 1 := by
        intro s hs
        have h1_lt : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
        have hcos_nn : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [Real.pi_pos, hs.1], by linarith [hs.2]⟩
        have hcos_le : Real.cos s ≤ 1 := Real.cos_le_one s
        have hdiv : Real.cos s / Real.sin 1 ≤ 2 := by
          rw [div_le_iff₀ hsin_pos]
          nlinarith
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [div_nonneg hcos_nn hsin_pos.le], by linarith⟩
      have hxBar_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt xBar1 (dxBar1 s) s := fun s _ ↦
        ((Real.hasDerivAt_sin s).div_const (Real.sin 1)).sub (hasDerivAt_id s)
      have hxBar_le_t : |xBar1 t| ≤ t := by
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
          (fun s hs ↦ (hxBar_diff s hs).differentiableAt)
          (fun s hs ↦ by rw [(hxBar_diff s hs).deriv]; exact hdx_bound s hs)
          (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ht
        simpa [xBar1, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] using hmvt
      have hxBar_le_1mt : |xBar1 t| ≤ 1 - t := by
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
          (fun s hs ↦ (hxBar_diff s hs).differentiableAt)
          (fun s hs ↦ by rw [(hxBar_diff s hs).deriv]; exact hdx_bound s hs)
          (convex_Icc 0 1) ht ⟨zero_le_one, le_rfl⟩
        have hx1 : xBar1 1 = 0 := by simp [xBar1, div_self hsin_pos.ne']
        simpa [hx1, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] using
          hmvt
      have hxBar_quad : |xBar1 t| ≤ 2 * t * (1 - t) := by
        rcases le_total t (1 / 2) with htl | htr
        · calc
            |xBar1 t| ≤ t := hxBar_le_t
            _ = 2 * t * (1 / 2) := by ring
            _ ≤ 2 * t * (1 - t) := by nlinarith [ht.1]
        · calc
            |xBar1 t| ≤ 1 - t := hxBar_le_1mt
            _ = 2 * (1 / 2) * (1 - t) := by ring
            _ ≤ 2 * t * (1 - t) := by nlinarith [ht.2]
      have hxBar_abs_le1 : |xBar1 t| ≤ 1 := hxBar_le_t.trans ht.2
      have hbd_sq : xBar1 t ^ 2 + 2 * t * xBar1 t ≤ 6 * t * (1 - t) := by
        have h1 : xBar1 t ^ 2 ≤ |xBar1 t| := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (xBar1 t)]
        have h2 : 2 * t * xBar1 t ≤ 2 * |xBar1 t| := by
          calc
            2 * t * xBar1 t ≤ 2 * t * |xBar1 t| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith [ht.1])
            _ ≤ 2 * 1 * |xBar1 t| := by nlinarith [abs_nonneg (xBar1 t), ht.2]
            _ = 2 * |xBar1 t| := by ring
        linarith
      simp only [x₂, exampleThreeReducedIntegrand_def]
      nlinarith [sq_nonneg (dxBar1 t)]
    refine ⟨hmk_c1 x₂ hx₂_c1, ?_, ?_, hx₂_le, hmk_val x₂ hx₂_c1 hx₂_le⟩
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp [div_self hsin1]

end Papers.arxiv_2205_01093
