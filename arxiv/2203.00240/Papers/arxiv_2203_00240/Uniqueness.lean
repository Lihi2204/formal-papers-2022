module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akanksha Saxena, J. P. Jaiswal, K. R.
   Pardasani, "Convergence Criteria of a Three Step Scheme under generalized Lipschitz Condition
   in Banach Spaces", arXiv:2203.00240 (v1), https://arxiv.org/abs/2203.00240. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2203_00240.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Uniqueness Balls, Constant and Affine Specializations, and Counterexamples

This module formalizes Section 4 of `arXiv:2203.00240v1` under standard Lean axioms: the
uniqueness ball theorem under the center $\kappa_0$-average condition, its constant and affine
$\kappa_0$ corollaries, the constant and affine local convergence corollaries for the three-step
fifth-order Newton–Traub scheme, and compiling counterexamples for the Section 2 and Section 4
source discrepancies.

## Main declarations

* `Papers.arxiv_2203_00240.theorem_4_1`, `Papers.arxiv_2203_00240.theorem_4_1_strict`:
  uniqueness of $x^*$ in $B(x^*, \delta)$ under $\frac{1}{2\delta}\int_0^{2\delta}
  \kappa_0(u)(2\delta - u)\,du \le 1$.
* `Papers.arxiv_2203_00240.corollary_4_2`: uniqueness ball $\delta = 1 / \kappa_0$ under constant
  center Lipschitz $\kappa_0$.
* `Papers.arxiv_2203_00240.integral_affine_uniqueness_eq`,
  `Papers.arxiv_2203_00240.errata_corollary_4_4_counterexample`,
  `Papers.arxiv_2203_00240.corollary_4_4_repaired`: affine uniqueness integral evaluation,
  counterexample to the stated radius, and repaired radius
  $\delta = \frac{-2\gamma + \sqrt{4\gamma^2 + (32/3)\kappa_0}}{(8/3)\kappa_0}$.
* `Papers.arxiv_2203_00240.errata_literal_eq_2_3_forces_const_fderiv`,
  `Papers.arxiv_2203_00240.errata_literal_eq_2_1_forces_const_fderiv`,
  `Papers.arxiv_2203_00240.errata_literal_eq_2_3_quadratic_impossible`,
  `Papers.arxiv_2203_00240.errata_corollary_4_1_counterexample`: disproofs of the literal
  cross-point inequalities Eqs. (2.1)/(2.3) and the stated one-step radius
  $1 / (2\kappa_0 + \kappa)$.
* `Papers.arxiv_2203_00240.corollary_4_1_repaired`,
  `Papers.arxiv_2203_00240.corollary_4_3_repaired`: repaired fifth-order convergence balls for
  constant ($\delta = 1 / (2\kappa_0 + 3\kappa)$) and affine generalized Lipschitz functions.

## Source correspondence

* Uniqueness ball $\leftrightarrow$ `theorem_4_1`,
  `theorem_4_1_strict`.
* Constant three-step convergence
  $\leftrightarrow$ `errata_corollary_4_1_counterexample`, `corollary_4_1_repaired`.
* Constant uniqueness $\leftrightarrow$ `corollary_4_2`.
* Affine three-step convergence (Corollary 4.3, Eqs. (4.9)–(4.12))
  $\leftrightarrow$ `corollary_4_3_repaired`.
* Affine uniqueness (Corollary 4.4, Eqs. (4.13)–(4.14)) $\leftrightarrow$
  `errata_corollary_4_4_counterexample`, `corollary_4_4_repaired`.

## Formalization Notes

* **Derivative-difference degeneracy in `(2.1)` / `(2.3)` / `(2.5)`**: In `arXiv:2203.00240v1`,
  `IsLiteralAverageRadiusLipschitz` vanishes at $\tau = 1$ for all $x, y \in B(x^*, \delta)$,
  forcing $G'$ to be constant (`errata_literal_eq_2_3_forces_const_fderiv`). Moreover, even with
  the $\tau = 1 \implies x = y$ guard in Definition 1 Eq. (2.1) (`IsOpLiteralRadiusLipschitz`),
  letting $\tau \to 1^-$ forces $G'$ to be constant on $B(x^*, \delta)$ whenever $G'$ is
  continuous on $B(x^*, \delta)$ (`errata_literal_eq_2_1_forces_const_fderiv`).
* **One-step vs three-step radius in Corollaries 4.1 and 4.3**:
  The cross-point substeps require $\delta = 1 / (2\kappa_0 + 3\kappa)$ rather than
  $1 / (2\kappa_0 + \kappa)$; for $G(x) = x^2 + x$ at $x^* = 0$ ($\kappa = \kappa_0 = 1$), iterates
  from $-33/100 \in B(0, 1/3)$ escape and converge to $-1$ (`errata_corollary_4_1_counterexample`).
* **Quadratic sign error in Corollary 4.4**: Solving
  $\frac{4}{3}\kappa_0 \delta^2 + 2\gamma\delta - 2 = 0$ gives
  $\delta = \frac{-2\gamma + \sqrt{4\gamma^2 + (32/3)\kappa_0}}{(8/3)\kappa_0}$; the formula in
  Eq. (4.14) fails on $G(x) = x - x^2 - \frac{1}{2}x^3$ at $\gamma = 1$, $\kappa_0 = 3/4$
  (`errata_corollary_4_4_counterexample`).
-/

public section

open MeasureTheory Set Filter

namespace Papers.arxiv_2203_00240

private lemma integral_zero_to_quad (a₀ a₁ a₂ b : ℝ) :
    (∫ u in (0 : ℝ)..b, (a₀ + a₁ * u + a₂ * u ^ 2)) =
      a₀ * b + (a₁ / 2) * b ^ 2 + (a₂ / 3) * b ^ 3 := by
  let F : ℝ → ℝ := fun u ↦ a₀ * u + (a₁ / 2) * u ^ 2 + (a₂ / 3) * u ^ 3
  have hd : ∀ u ∈ uIcc (0 : ℝ) b, HasDerivAt F (a₀ + a₁ * u + a₂ * u ^ 2) u := by
    intro u _
    have h1 := (hasDerivAt_id u).const_mul a₀
    have h2 := (hasDerivAt_pow 2 u).const_mul (a₁ / 2)
    have h3 := (hasDerivAt_pow 3 u).const_mul (a₂ / 3)
    convert (h1.add h2).add h3 using 1
    · ext y; simp [F]
    · push_cast; ring
  have hi : IntervalIntegrable (fun u ↦ a₀ + a₁ * u + a₂ * u ^ 2) volume 0 b :=
    (by fun_prop : Continuous fun u : ℝ ↦ a₀ + a₁ * u + a₂ * u ^ 2).intervalIntegrable 0 b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  dsimp only [F]; ring

/-! ### Uniqueness Ball under Center $\kappa_0$-Average Condition -/

section UniquenessBall

private lemma uniqueness_integral_strict_lt_one {κ₀ : ℝ → ℝ} {r δ : ℝ}
    (hr_pos : 0 < r) (hrδ : r < δ)
    (hInt₀ : IntervalIntegrable κ₀ volume 0 (2 * δ))
    (hNonneg₀ : ∀ u ∈ Icc 0 (2 * δ), 0 ≤ κ₀ u)
    (hRadius : (∫ u in (0 : ℝ)..(2 * δ), κ₀ u * (2 * δ - u)) / (2 * δ) ≤ 1) :
    (∫ u in (0 : ℝ)..(2 * r), κ₀ u * (2 * r - u)) / (2 * r) < 1 := by
  have hδ_pos : 0 < δ := hr_pos.trans hrδ
  have h2r_pos : 0 < 2 * r := by positivity
  have h2δ_pos : 0 < 2 * δ := by positivity
  have h2r_le_2δ : 2 * r ≤ 2 * δ := by linarith
  have hInt_2r : IntervalIntegrable κ₀ volume 0 (2 * r) :=
    hInt₀.mono_set (by rw [uIcc_of_le h2r_pos.le, uIcc_of_le h2δ_pos.le]
                       exact Icc_subset_Icc_right h2r_le_2δ)
  have hInt_tail : IntervalIntegrable κ₀ volume (2 * r) (2 * δ) :=
    hInt₀.mono_set (by rw [uIcc_of_le h2r_le_2δ, uIcc_of_le h2δ_pos.le]
                       exact Icc_subset_Icc_left h2r_pos.le)
  have hCont_δ : Continuous fun u : ℝ ↦ 1 - u / (2 * δ) := by fun_prop
  have hCont_r : Continuous fun u : ℝ ↦ 1 - u / (2 * r) := by fun_prop
  have hInt_wδ_2r : IntervalIntegrable (fun u ↦ κ₀ u * (1 - u / (2 * δ))) volume 0 (2 * r) :=
    hInt_2r.mul_continuousOn hCont_δ.continuousOn
  have hInt_wδ_tail :
      IntervalIntegrable (fun u ↦ κ₀ u * (1 - u / (2 * δ))) volume (2 * r) (2 * δ) :=
    hInt_tail.mul_continuousOn hCont_δ.continuousOn
  have hInt_wr_2r : IntervalIntegrable (fun u ↦ κ₀ u * (1 - u / (2 * r))) volume 0 (2 * r) :=
    hInt_2r.mul_continuousOn hCont_r.continuousOn
  have hInt_u_2r : IntervalIntegrable (fun u ↦ κ₀ u * u) volume 0 (2 * r) :=
    hInt_2r.mul_continuousOn continuousOn_id
  have hRewrite_δ : (∫ u in (0 : ℝ)..(2 * δ), κ₀ u * (2 * δ - u)) / (2 * δ) =
      ∫ u in (0 : ℝ)..(2 * δ), κ₀ u * (1 - u / (2 * δ)) := by
    rw [← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun u _ ↦ by field_simp [h2δ_pos.ne']
  have hRewrite_r : (∫ u in (0 : ℝ)..(2 * r), κ₀ u * (2 * r - u)) / (2 * r) =
      ∫ u in (0 : ℝ)..(2 * r), κ₀ u * (1 - u / (2 * r)) := by
    rw [← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun u _ ↦ by field_simp [h2r_pos.ne']
  have hSplit := intervalIntegral.integral_add_adjacent_intervals hInt_wδ_2r hInt_wδ_tail
  have hTail_nonneg : 0 ≤ ∫ u in (2 * r)..(2 * δ), κ₀ u * (1 - u / (2 * δ)) :=
    intervalIntegral.integral_nonneg h2r_le_2δ fun u hu ↦
      mul_nonneg (hNonneg₀ u ⟨h2r_pos.le.trans hu.1, hu.2⟩)
        (sub_nonneg.mpr ((div_le_one h2δ_pos).mpr hu.2))
  have h2r_wδ_le_one : (∫ u in (0 : ℝ)..(2 * r), κ₀ u * (1 - u / (2 * δ))) ≤ 1 := by
    have hfull_le : (∫ u in (0 : ℝ)..(2 * δ), κ₀ u * (1 - u / (2 * δ))) ≤ 1 := by
      rwa [← hRewrite_δ]
    linarith
  let c : ℝ := 1 / (2 * r) - 1 / (2 * δ)
  have hc_pos : 0 < c :=
    sub_pos.mpr (one_div_lt_one_div_of_lt h2r_pos (by linarith : 2 * r < 2 * δ))
  have hDecomp : (∫ u in (0 : ℝ)..(2 * r), κ₀ u * (1 - u / (2 * δ))) =
      (∫ u in (0 : ℝ)..(2 * r), κ₀ u * (1 - u / (2 * r))) +
        c * ∫ u in (0 : ℝ)..(2 * r), κ₀ u * u := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hInt_wr_2r (hInt_u_2r.const_mul c)]
    exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [c]; ring
  have hInt_u_nonneg : 0 ≤ ∫ u in (0 : ℝ)..(2 * r), κ₀ u * u :=
    intervalIntegral.integral_nonneg h2r_pos.le fun u hu ↦
      mul_nonneg (hNonneg₀ u ⟨hu.1, hu.2.trans h2r_le_2δ⟩) hu.1
  rw [hRewrite_r]
  rcases hInt_u_nonneg.eq_or_lt with hZero | hPos
  · have hIntOn : IntegrableOn (fun u ↦ κ₀ u * u) (Ioc 0 (2 * r)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h2r_pos.le).mp hInt_u_2r
    have hae_nonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 (2 * r))] fun u ↦ κ₀ u * u := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun u hu ↦
        mul_nonneg (hNonneg₀ u ⟨hu.1.le, hu.2.trans h2r_le_2δ⟩) hu.1.le
    have hSetZero : ∫ u in Ioc 0 (2 * r), κ₀ u * u = 0 := by
      rw [← intervalIntegral.integral_of_le h2r_pos.le, ← hZero]
    have hae_zero : (fun u ↦ κ₀ u * u) =ᵐ[volume.restrict (Ioc 0 (2 * r))] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hIntOn).mp hSetZero
    have hae_wr_zero :
        (fun u ↦ κ₀ u * (1 - u / (2 * r))) =ᵐ[volume.restrict (Ioc 0 (2 * r))] 0 := by
      filter_upwards [hae_zero, ae_restrict_mem measurableSet_Ioc] with u hu0 hu_mem
      simp [(mul_eq_zero.mp hu0).resolve_right hu_mem.1.ne']
    have hwr_eq_zero : (∫ u in (0 : ℝ)..(2 * r), κ₀ u * (1 - u / (2 * r))) = 0 := by
      rw [intervalIntegral.integral_of_le h2r_pos.le, integral_congr_ae hae_wr_zero]; simp
    linarith
  · linarith [mul_pos hc_pos hPos]

/-- Uniqueness of the zero $x^*$ of $G$ in $B(x^*, \delta)$ under the normalized center
$\kappa_0$-average Lipschitz condition when $\kappa_0 \ge 0$ is interval integrable on
$[0, 2\delta]$ and $\frac{1}{2\delta} \int_0^{2\delta} \kappa_0(u)(2\delta - u)\,du \le 1$. -/
theorem theorem_4_1 {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : X → Y} {xStar : X} {δ : ℝ} {κ₀ : ℝ → ℝ}
    (hδ : 0 < δ) (hRoot : G xStar = 0)
    (hDiff : ∀ x ∈ Metric.ball xStar δ, DifferentiableAt ℝ G x)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hLip₀ : IsAverageCenterLipschitz G xStar δ κ₀)
    (hInt₀ : IntervalIntegrable κ₀ volume 0 (2 * δ))
    (hNonneg₀ : ∀ u ∈ Icc 0 (2 * δ), 0 ≤ κ₀ u)
    (hRadius : (∫ u in (0 : ℝ)..(2 * δ), κ₀ u * (2 * δ - u)) / (2 * δ) ≤ 1) :
    ∀ yStar ∈ Metric.ball xStar δ, G yStar = 0 → yStar = xStar := by
  intro yStar hy hGy
  by_contra hne
  let r := radialDist xStar yStar
  have hr_pos : 0 < r := radialDist_pos_iff.mpr hne
  have hr_lt_δ : r < δ := mem_ball_iff_radialDist_lt.mp hy
  have h2r_pos : 0 < 2 * r := by positivity
  have hInt_2r : IntervalIntegrable κ₀ volume 0 (2 * r) :=
    hInt₀.mono_set (by rw [uIcc_of_le h2r_pos.le, uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * δ)]
                       exact Icc_subset_Icc_right (by linarith))
  have hMaster := norm_sub_inverse_apply_sub_root_le hRoot hDiff hCont hInv hy hInv
  rw [hGy, map_zero, sub_zero, hInv.inverse_comp_self] at hMaster
  have hIntNonneg : 0 ≤ ∫ τ in (0 : ℝ)..1,
      ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G xStar - fderiv ℝ G (rayPoint xStar yStar τ))‖ *
        r :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ mul_nonneg (norm_nonneg _) hr_pos.le
  have hSymm : (∫ τ in (0 : ℝ)..1,
        ‖(fderiv ℝ G xStar).inverse.comp
          (fderiv ℝ G xStar - fderiv ℝ G (rayPoint xStar yStar τ))‖ * r) =
      ∫ τ in (0 : ℝ)..1,
        ‖(fderiv ℝ G xStar).inverse.comp
          (fderiv ℝ G (rayPoint xStar yStar τ) - fderiv ℝ G xStar)‖ * r :=
    intervalIntegral.integral_congr fun τ _ ↦ by
      rw [← neg_sub (fderiv ℝ G (rayPoint xStar yStar τ)) (fderiv ℝ G xStar),
        ContinuousLinearMap.comp_neg, norm_neg]
  have hr_le_int : r ≤ ∫ u in (0 : ℝ)..(2 * r), κ₀ u * (r - u / 2) := by
    calc
      r ≤ 1 * ∫ τ in (0 : ℝ)..1,
            ‖(fderiv ℝ G xStar).inverse.comp
              (fderiv ℝ G xStar - fderiv ℝ G (rayPoint xStar yStar τ))‖ * r :=
        hMaster.trans (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le hIntNonneg)
      _ ≤ ∫ u in (0 : ℝ)..(2 * r), κ₀ u * (r - u / 2) := by
        rw [one_mul, hSymm]; exact lemma_2_1_ii hCont hLip₀ hy hInt_2r
  have hFactor : (∫ u in (0 : ℝ)..(2 * r), κ₀ u * (r - u / 2)) =
      ((∫ u in (0 : ℝ)..(2 * r), κ₀ u * (2 * r - u)) / (2 * r)) * r := by
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun u _ ↦ by field_simp [hr_pos.ne']
  have hlt_one := uniqueness_integral_strict_lt_one hr_pos hr_lt_δ hInt₀ hNonneg₀ hRadius
  have hr_lt_r : r < r := by
    calc
      r ≤ ((∫ u in (0 : ℝ)..(2 * r), κ₀ u * (2 * r - u)) / (2 * r)) * r := by rwa [← hFactor]
      _ < 1 * r := mul_lt_mul_of_pos_right hlt_one hr_pos
      _ = r := one_mul r
  exact lt_irrefl r hr_lt_r

/-- Strict-inequality variant of the center $\kappa_0$-average uniqueness ball theorem when
$\frac{1}{2\delta} \int_0^{2\delta} \kappa_0(u)(2\delta - u)\,du < 1$. -/
theorem theorem_4_1_strict {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : X → Y} {xStar : X} {δ : ℝ} {κ₀ : ℝ → ℝ}
    (hδ : 0 < δ) (hRoot : G xStar = 0)
    (hDiff : ∀ x ∈ Metric.ball xStar δ, DifferentiableAt ℝ G x)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hLip₀ : IsAverageCenterLipschitz G xStar δ κ₀)
    (hInt₀ : IntervalIntegrable κ₀ volume 0 (2 * δ))
    (hNonneg₀ : ∀ u ∈ Icc 0 (2 * δ), 0 ≤ κ₀ u)
    (hRadius : (∫ u in (0 : ℝ)..(2 * δ), κ₀ u * (2 * δ - u)) / (2 * δ) < 1) :
    ∀ yStar ∈ Metric.ball xStar δ, G yStar = 0 → yStar = xStar :=
  theorem_4_1 hδ hRoot hDiff hCont hInv hLip₀ hInt₀ hNonneg₀ hRadius.le

/-- Uniqueness ball $\delta = 1 / \kappa_0$ for a zero $x^*$ of $G$ under the constant normalized
center Lipschitz condition with $\kappa_0 > 0$. -/
theorem corollary_4_2 {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : X → Y} {xStar : X} {δ κ₀ : ℝ}
    (hκ₀ : 0 < κ₀) (hδ : δ = 1 / κ₀) (hRoot : G xStar = 0)
    (hDiff : ∀ x ∈ Metric.ball xStar δ, DifferentiableAt ℝ G x)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hLip₀ : IsCenterLipschitz G xStar δ κ₀) :
    ∀ yStar ∈ Metric.ball xStar δ, G yStar = 0 → yStar = xStar := by
  have hδ_pos : 0 < δ := by rw [hδ]; positivity
  have hEval : (∫ u in (0 : ℝ)..(2 * δ), κ₀ * (2 * δ - u)) / (2 * δ) = 1 := by
    have heq : (fun u ↦ κ₀ * (2 * δ - u)) = fun u ↦ 2 * κ₀ * δ + (-κ₀) * u + 0 * u ^ 2 := by
      ext u; ring
    rw [heq, integral_zero_to_quad, hδ]
    field_simp [hκ₀.ne']; ring
  exact theorem_4_1 hδ_pos hRoot hDiff hCont hInv hLip₀.isAverageCenterLipschitz
    intervalIntegrable_const (fun _ _ ↦ hκ₀.le) hEval.le

end UniquenessBall

/-! ### Affine Center $\kappa_0$-Average Uniqueness Ball & Counterexample -/

section AffineUniqueness

/-- Exact closed form of the normalized uniqueness integral for an affine center function
$\kappa_0(u) = \gamma + \kappa_0 u$ with $\delta > 0$:
$\frac{1}{2\delta} \int_0^{2\delta} (\gamma + \kappa_0 u)(2\delta - u)\,du =
\gamma \delta + \frac{2}{3} \kappa_0 \delta^2$. -/
theorem integral_affine_uniqueness_eq {γ κ₀ δ : ℝ} (hδ : 0 < δ) :
    (∫ u in (0 : ℝ)..(2 * δ), (γ + κ₀ * u) * (2 * δ - u)) / (2 * δ) =
      γ * δ + (2 / 3) * κ₀ * δ ^ 2 := by
  have heq : (fun u ↦ (γ + κ₀ * u) * (2 * δ - u)) =
      fun u ↦ 2 * γ * δ + (2 * κ₀ * δ - γ) * u + (-κ₀) * u ^ 2 := by ext u; ring
  rw [heq, integral_zero_to_quad]
  field_simp [hδ.ne']; ring

/-- Disproof of the stated uniqueness radius formula for affine $\kappa_0(u) = \gamma + \kappa_0 u$:
1. For $\gamma = 1 > 0$ and $\kappa_0 = 1 > 0$, the stated discriminant
   $4\gamma^2 - \frac{16}{3}\kappa_0 = -\frac{4}{3}$ is strictly negative.
2. Even when $4\gamma^2 - \frac{16}{3}\kappa_0 \ge 0$ holds, taking $\gamma = 1 > 0$,
   $\kappa_0 = 3/4 > 0$, and $G(x) = x - x^2 - \frac{1}{2}x^3$ on $\mathbb{R}$ at $x^* = 0$ yields
   stated radius $\delta = 1$, satisfies $G(0) = 0$, invertibility of $G'(0)$, and the normalized
   center $\kappa_0$-average condition with $\kappa_0(u) = 1 + \frac{3}{4} u$ on $B(0, 1)$, yet
   admits a second zero $y^* = \sqrt{3} - 1 \in B(0, 1)$ with $y^* \ne 0$. -/
theorem errata_corollary_4_4_counterexample :
    (4 * (1 : ℝ) ^ 2 - (16 / 3) * (1 : ℝ) < 0) ∧
      let γ : ℝ := 1
      let κ₀ : ℝ := 3 / 4
      let δ : ℝ := (2 * γ - Real.sqrt (4 * γ ^ 2 - (16 / 3) * κ₀)) / ((8 / 3) * κ₀)
      let G : ℝ → ℝ := fun x ↦ x - x ^ 2 - (1 / 2) * x ^ 3
      let yStar : ℝ := Real.sqrt 3 - 1
      0 < γ ∧ 0 < κ₀ ∧ 0 ≤ 4 * γ ^ 2 - (16 / 3) * κ₀ ∧ δ = 1 ∧
        G 0 = 0 ∧
        (∀ x ∈ Metric.ball (0 : ℝ) δ, DifferentiableAt ℝ G x) ∧
        ContinuousOn (fderiv ℝ G) (Metric.ball (0 : ℝ) δ) ∧
        (fderiv ℝ G 0).IsInvertible ∧
        IsAverageCenterLipschitz G 0 δ (fun u ↦ γ + κ₀ * u) ∧
        yStar ∈ Metric.ball (0 : ℝ) δ ∧ yStar ≠ 0 ∧ G yStar = 0 := by
  refine ⟨by norm_num, ?_⟩
  dsimp only
  have hdisc : 4 * (1 : ℝ) ^ 2 - (16 / 3) * (3 / 4 : ℝ) = 0 := by norm_num
  have hδ_eq :
      (2 * (1 : ℝ) - Real.sqrt (4 * (1 : ℝ) ^ 2 - (16 / 3) * (3 / 4 : ℝ))) /
          ((8 / 3) * (3 / 4 : ℝ)) = 1 := by rw [hdisc, Real.sqrt_zero]; norm_num
  let G : ℝ → ℝ := fun x ↦ x - x ^ 2 - (1 / 2) * x ^ 3
  have hHasDeriv : ∀ x : ℝ, HasDerivAt G (1 - 2 * x - (3 / 2) * x ^ 2) x := fun x ↦ by
    convert ((hasDerivAt_id x).sub (hasDerivAt_pow 2 x)).sub
      ((hasDerivAt_pow 3 x).const_mul (1 / 2 : ℝ)) using 1
    · ext y; simp [G]
    · push_cast; ring
  have hfderiv : ∀ x : ℝ,
      fderiv ℝ G x = (1 - 2 * x - (3 / 2) * x ^ 2) • ContinuousLinearMap.id ℝ ℝ := fun x ↦ by
    rw [(hHasDeriv x).hasFDerivAt.fderiv]; ext; simp
  have hfderiv0 : fderiv ℝ G 0 = ContinuousLinearMap.id ℝ ℝ := by rw [hfderiv 0]; norm_num
  have hInv0 : (fderiv ℝ G 0).IsInvertible := by
    rw [hfderiv0]; exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩
  have hInv0_eq : (fderiv ℝ G 0).inverse = ContinuousLinearMap.id ℝ ℝ := by
    rw [hfderiv0]; exact ContinuousLinearMap.inverse_id
  have hDiff : ∀ x ∈ Metric.ball (0 : ℝ) 1, DifferentiableAt ℝ G x :=
    fun x _ ↦ (hHasDeriv x).differentiableAt
  have hCont : ContinuousOn (fderiv ℝ G) (Metric.ball (0 : ℝ) 1) := by
    have hC : Continuous (fderiv ℝ G) := by
      rw [funext hfderiv]
      exact (by fun_prop : Continuous fun x : ℝ ↦ 1 - 2 * x - (3 / 2) * x ^ 2).smul continuous_const
    exact hC.continuousOn
  have hLip : IsAverageCenterLipschitz G 0 1 (fun u ↦ 1 + (3 / 4 : ℝ) * u) := by
    rw [isAverageCenterLipschitz_iff]
    intro x _
    rw [hInv0_eq, ContinuousLinearMap.id_comp, hfderiv x, hfderiv0]
    have hclm :
        (1 - 2 * x - (3 / 2) * x ^ 2) • ContinuousLinearMap.id ℝ ℝ -
          ContinuousLinearMap.id ℝ ℝ =
          (-2 * x - (3 / 2) * x ^ 2) • ContinuousLinearMap.id ℝ ℝ := by ext; simp; ring
    rw [hclm, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
      radialDist_def, sub_zero, Real.norm_eq_abs]
    have hIntEval :
        (∫ u in (0 : ℝ)..(2 * |x|), (1 + (3 / 4 : ℝ) * u)) =
          2 * |x| + (3 / 2) * |x| ^ 2 := by
      have heq : (fun u : ℝ ↦ 1 + (3 / 4 : ℝ) * u) = fun u ↦ 1 + (3 / 4) * u + 0 * u ^ 2 := by
        ext u; ring
      rw [heq, integral_zero_to_quad]; ring
    rw [hIntEval]
    calc
      |-2 * x - (3 / 2) * x ^ 2| = |-(2 * x + (3 / 2) * x ^ 2)| := by ring_nf
      _ = |2 * x + (3 / 2) * x ^ 2| := abs_neg _
      _ ≤ |2 * x| + |(3 / 2) * x ^ 2| := abs_add_le _ _
      _ = 2 * |x| + (3 / 2) * |x| ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), abs_pow]
  have hsqrt3_gt_1 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt3_lt_2 : Real.sqrt 3 < 2 := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hy_mem : Real.sqrt 3 - 1 ∈ Metric.ball (0 : ℝ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hy_ne : Real.sqrt 3 - 1 ≠ 0 := by linarith
  have hy_root : G (Real.sqrt 3 - 1) = 0 := by
    dsimp only [G]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc
      (Real.sqrt 3 - 1) - (Real.sqrt 3 - 1) ^ 2 - (1 / 2) * (Real.sqrt 3 - 1) ^ 3
        = -(1 / 2) * (Real.sqrt 3 ^ 2 - 3) * (Real.sqrt 3 - 1) := by ring
      _ = 0 := by rw [hsq]; ring
  rw [hδ_eq]
  exact ⟨by norm_num, by norm_num, by linarith, rfl, by norm_num [G], hDiff, hCont, hInv0, hLip,
    hy_mem, hy_ne, hy_root⟩

/-- Repaired uniqueness ball for an affine center $\kappa_0$-average function
$\kappa_0(u) = \gamma + \kappa_0 u$ with $\gamma \ge 0$ and $\kappa_0 > 0$: setting
$\delta = \frac{-2\gamma + \sqrt{4\gamma^2 + (32/3)\kappa_0}}{(8/3)\kappa_0}$ yields $\delta > 0$,
$\frac{1}{2\delta} \int_0^{2\delta} (\gamma + \kappa_0 u)(2\delta - u)\,du = 1$, and uniqueness of
the zero $x^*$ of $G$ in $B(x^*, \delta)$. -/
theorem corollary_4_4_repaired {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : X → Y} {xStar : X} {δ γ κ₀ : ℝ}
    (hγ : 0 ≤ γ) (hκ₀ : 0 < κ₀)
    (hδ : δ = (-2 * γ + Real.sqrt (4 * γ ^ 2 + (32 / 3) * κ₀)) / ((8 / 3) * κ₀))
    (hRoot : G xStar = 0)
    (hDiff : ∀ x ∈ Metric.ball xStar δ, DifferentiableAt ℝ G x)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hLip₀ : IsAverageCenterLipschitz G xStar δ (fun u ↦ γ + κ₀ * u)) :
    0 < δ ∧
      (∫ u in (0 : ℝ)..(2 * δ), (γ + κ₀ * u) * (2 * δ - u)) / (2 * δ) = 1 ∧
      ∀ yStar ∈ Metric.ball xStar δ, G yStar = 0 → yStar = xStar := by
  have hdisc_gt : (2 * γ) ^ 2 < 4 * γ ^ 2 + (32 / 3) * κ₀ := by nlinarith
  have hsqrt_gt : 2 * γ < Real.sqrt (4 * γ ^ 2 + (32 / 3) * κ₀) :=
    (le_abs_self _).trans_lt ((Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg _)
      hdisc_gt)
  have hδ_pos : 0 < δ := by rw [hδ]; exact div_pos (by linarith) (by positivity)
  have hsq : Real.sqrt (4 * γ ^ 2 + (32 / 3) * κ₀) ^ 2 = 4 * γ ^ 2 + (32 / 3) * κ₀ :=
    Real.sq_sqrt (by positivity)
  have hEval : (∫ u in (0 : ℝ)..(2 * δ), (γ + κ₀ * u) * (2 * δ - u)) / (2 * δ) = 1 := by
    rw [integral_affine_uniqueness_eq hδ_pos, hδ]
    set S := Real.sqrt (4 * γ ^ 2 + (32 / 3) * κ₀)
    field_simp [hκ₀.ne']; nlinarith [hsq]
  have hInt : IntervalIntegrable (fun u ↦ γ + κ₀ * u) volume 0 (2 * δ) :=
    (by fun_prop : Continuous fun u : ℝ ↦ γ + κ₀ * u).intervalIntegrable 0 (2 * δ)
  exact ⟨hδ_pos, hEval, theorem_4_1 hδ_pos hRoot hDiff hCont hInv hLip₀ hInt
    (fun u hu ↦ add_nonneg hγ (mul_nonneg hκ₀.le hu.1)) hEval.le⟩

end AffineUniqueness

/-! ### Cross-Point Degeneracy at $\tau = 1$ & One-Step vs Three-Step Radius Counterexample -/

section ErrataDisproofs

/-- If $G'(x^*)$ is invertible and `IsLiteralAverageRadiusLipschitz` holds on $B(x^*, \delta)$
without restricting $\tau = 1$ to $x = y$, then $G'$ is constant on $B(x^*, \delta)$. -/
theorem errata_literal_eq_2_3_forces_const_fderiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y} {xStar : X} {δ : ℝ} {κ : ℝ → ℝ}
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hLip : IsLiteralAverageRadiusLipschitz G xStar δ κ) :
    ∀ x ∈ Metric.ball xStar δ, ∀ y ∈ Metric.ball xStar δ, fderiv ℝ G x = fderiv ℝ G y := by
  intro x hx y hy
  have h1 := isLiteralAverageRadiusLipschitz_iff.mp hLip x hx y hy 1 ⟨zero_le_one, le_rfl⟩
  rw [one_mul, intervalIntegral.integral_same, rayPoint_one] at h1
  have hzero_comp : (fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G y) = 0 :=
    norm_le_zero_iff.mp h1
  refine sub_eq_zero.mp ?_
  calc
    fderiv ℝ G x - fderiv ℝ G y
      = ((fderiv ℝ G xStar).comp (fderiv ℝ G xStar).inverse).comp (fderiv ℝ G x - fderiv ℝ G y) :=
        by rw [hInv.self_comp_inverse, ContinuousLinearMap.id_comp]
    _ = (fderiv ℝ G xStar).comp
          ((fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G y)) :=
        ContinuousLinearMap.comp_assoc _ _ _
    _ = 0 := by rw [hzero_comp, ContinuousLinearMap.comp_zero]

/-- Even with the $\tau = 1 \implies x = y$ guard in Definition 1 Eq. (2.1)
(`IsOpLiteralRadiusLipschitz`), taking $\tau \to 1^-$ forces $G'$ to be constant on $B(x^*, \delta)$
for every operator with `ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ)`. -/
theorem errata_literal_eq_2_1_forces_const_fderiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y} {xStar : X} {δ κ : ℝ}
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hLip : IsOpLiteralRadiusLipschitz G xStar δ κ) :
    ∀ x ∈ Metric.ball xStar δ, ∀ y ∈ Metric.ball xStar δ, fderiv ℝ G x = fderiv ℝ G y := by
  intro x hx y hy
  let τ : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hτ_mem : ∀ n : ℕ, τ n ∈ Icc (0 : ℝ) 1 ∧ τ n ≠ 1 := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hinv_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
    exact ⟨⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩, by dsimp [τ]; linarith⟩
  have hτ_tend : Tendsto τ atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [τ] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hray_tend : Tendsto (fun n : ℕ ↦ rayPoint xStar y (τ n)) atTop (nhds y) := by
    have heq : (fun n : ℕ ↦ rayPoint xStar y (τ n)) = fun n ↦ xStar + τ n • (y - xStar) := rfl
    rw [heq]
    conv_rhs => rw [show y = xStar + (1 : ℝ) • (y - xStar) by simp]
    exact tendsto_const_nhds.add (hτ_tend.smul_const (y - xStar))
  have hf_tend : Tendsto (fun n : ℕ ↦ ‖fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y (τ n))‖)
      atTop (nhds ‖fderiv ℝ G x - fderiv ℝ G y‖) :=
    (tendsto_const_nhds.sub ((hCont.continuousWithinAt hy).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hray_tend, Filter.Eventually.of_forall fun n ↦
        rayPoint_mem_ball hy (hτ_mem n).1.1 (hτ_mem n).1.2⟩))).norm
  have hbound_tend :
      Tendsto (fun n : ℕ ↦ κ * (1 - τ n) * (radialDist xStar x + radialDist xStar y))
        atTop (nhds 0) := by
    have h1 := ((tendsto_const_nhds (x := κ)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hτ_tend)).mul_const
      (radialDist xStar x + radialDist xStar y)
    simpa using h1
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' hf_tend hbound_tend fun n ↦
    hLip x hx y hy (τ n) (hτ_mem n).1 fun h1 ↦ False.elim ((hτ_mem n).2 h1)))

/-- For the quadratic polynomial $G(x) = x - x^2$ on $\mathbb{R}$ at $x^* = 0$, no function
$\kappa : \mathbb{R} \to \mathbb{R}$ can satisfy `IsLiteralAverageRadiusLipschitz` on
$B(0, \delta)$ for any $\delta > 0$. -/
theorem errata_literal_eq_2_3_quadratic_impossible {δ : ℝ} (hδ : 0 < δ) (κ : ℝ → ℝ) :
    ¬ IsLiteralAverageRadiusLipschitz (fun x : ℝ ↦ x - x ^ 2) 0 δ κ := by
  intro hLip
  let G : ℝ → ℝ := fun x ↦ x - x ^ 2
  have hHasDeriv : ∀ x : ℝ, HasDerivAt G (1 - 2 * x) x := fun x ↦ by
    convert (hasDerivAt_id x).sub (hasDerivAt_pow 2 x) using 1
    · ext y; simp [G]
    · push_cast; ring
  have hfderiv : ∀ x : ℝ, fderiv ℝ G x = (1 - 2 * x) • ContinuousLinearMap.id ℝ ℝ := fun x ↦ by
    rw [(hHasDeriv x).hasFDerivAt.fderiv]; ext; simp
  have hInv0 : (fderiv ℝ G 0).IsInvertible := by
    rw [hfderiv 0, mul_zero, sub_zero, one_smul]; exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩
  have hhalf_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]; linarith
  have heq := errata_literal_eq_2_3_forces_const_fderiv hInv0 hLip 0 (Metric.mem_ball_self hδ)
    (δ / 2) hhalf_mem
  have happ := DFunLike.congr_fun heq 1
  rw [hfderiv 0, hfderiv (δ / 2)] at happ
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at happ
  linarith

private lemma quad_fderiv_eq (x : ℝ) :
    fderiv ℝ (fun t : ℝ ↦ t ^ 2 + t) x = (2 * x + 1) • ContinuousLinearMap.id ℝ ℝ := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + t) (2 * x + 1) x := by
    convert (hasDerivAt_pow 2 x).add (hasDerivAt_id x) using 1
    · ext y; simp
    · push_cast; ring
  rw [hd.hasFDerivAt.fderiv]; ext; simp

private lemma quad_fderiv_inverse_apply {x : ℝ} (hx : 2 * x + 1 ≠ 0) (v : ℝ) :
    (fderiv ℝ (fun t : ℝ ↦ t ^ 2 + t) x).inverse v = v / (2 * x + 1) := by
  let L : ℝ →L[ℝ] ℝ := fderiv ℝ (fun t : ℝ ↦ t ^ 2 + t) x
  let B : ℝ →L[ℝ] ℝ := (2 * x + 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hLB : L.comp B = ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [L, B, quad_fderiv_eq x, inv_mul_cancel₀ hx]
  have hBL : B.comp L = ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [L, B, quad_fderiv_eq x, mul_inv_cancel₀ hx]
  change L.inverse v = v / (2 * x + 1)
  rw [ContinuousLinearMap.inverse_eq hLB hBL]; simp [B, div_eq_mul_inv, mul_comm]

private lemma quad_newtonTraubStep_near_neg_one {x : ℝ} (hx : |x + 1| ≤ 1 / 6) :
    |newtonTraubStep (fun t : ℝ ↦ t ^ 2 + t) x + 1| ≤ (1 / 2) * |x + 1| := by
  let G : ℝ → ℝ := fun t ↦ t ^ 2 + t
  let u : ℝ := x + 1
  have hu_bounds : -(1 / 6 : ℝ) ≤ u ∧ u ≤ 1 / 6 := abs_le.mp hx
  have h2x1_ne : 2 * x + 1 ≠ 0 := by
    have : 2 * x + 1 = 2 * u - 1 := by dsimp [u]; ring
    linarith [hu_bounds.2]
  have h2x1_abs : 2 / 3 ≤ |2 * x + 1| := by
    have heq : 2 * x + 1 = -(1 - 2 * u) := by dsimp [u]; ring
    rw [heq, abs_neg, abs_of_pos (by linarith [hu_bounds.2])]; linarith [hu_bounds.2]
  let y : ℝ := newtonTraubY G x
  have hy_eq : y + 1 = u ^ 2 / (2 * u - 1) := by
    dsimp only [y, G]
    rw [newtonTraubY_eq_sub, quad_fderiv_inverse_apply h2x1_ne]
    have h2u : 2 * u - 1 = 2 * x + 1 := by dsimp [u]; ring
    rw [h2u, eq_div_iff h2x1_ne]
    calc (x - (x ^ 2 + x) / (2 * x + 1) + 1) * (2 * x + 1)
        = (x + 1) * (2 * x + 1) - (x ^ 2 + x) / (2 * x + 1) * (2 * x + 1) := by ring
      _ = (x + 1) * (2 * x + 1) - (x ^ 2 + x) := by rw [div_mul_cancel₀ _ h2x1_ne]
      _ = u ^ 2 := by dsimp [u]; ring
  let v : ℝ := y + 1
  have hv_abs : |v| ≤ (1 / 4) * |u| := by
    change |y + 1| ≤ (1 / 4) * |u|
    rw [hy_eq, abs_div, abs_pow, show 2 * u - 1 = 2 * x + 1 by dsimp [u]; ring,
      div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg u, hx, h2x1_abs]
  have hv_le : |v| ≤ 1 / 24 := by linarith [hv_abs, hx]
  have hv_bounds : -(1 / 24 : ℝ) ≤ v ∧ v ≤ 1 / 24 := abs_le.mp hv_le
  have h2y1_ne : 2 * y + 1 ≠ 0 := by
    have : 2 * y + 1 = 2 * v - 1 := by dsimp [v]; ring
    linarith [hv_bounds.2]
  let z : ℝ := newtonTraubZ G x
  have hz_eq : z + 1 = v * (2 * u - v) / (2 * u - 1) := by
    dsimp only [z, G]
    rw [newtonTraubZ_def, quad_fderiv_inverse_apply h2x1_ne]
    change y - (y ^ 2 + y) / (2 * x + 1) + 1 = v * (2 * u - v) / (2 * u - 1)
    have h2 : 2 * x + 1 = 2 * u - 1 := by dsimp [u]; ring
    have hGy : y ^ 2 + y = v ^ 2 - v := by dsimp [v]; ring
    have hne : 2 * u - 1 ≠ 0 := by linarith [hu_bounds.2]
    rw [h2, hGy]; field_simp [hne]; dsimp [v]; ring
  let w : ℝ := z + 1
  have hw_abs : |w| ≤ |v| := by
    change |z + 1| ≤ |v|
    rw [hz_eq, abs_div, abs_mul,
      show |2 * u - 1| = 1 - 2 * u by
        rw [← abs_neg, neg_sub, abs_of_pos (by linarith [hu_bounds.2])],
      div_le_iff₀ (by linarith [hu_bounds.2])]
    have htri : |2 * u - v| ≤ 2 * |u| + |v| := by
      simpa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using abs_sub (2 * u) v
    nlinarith [abs_nonneg v, htri, hx, hv_le, hu_bounds.2]
  have hw_le : |w| ≤ 1 / 24 := hw_abs.trans hv_le
  have hstep_eq : newtonTraubStep G x + 1 = w * (2 * v - w) / (2 * v - 1) := by
    rw [newtonTraubStep_def]
    change z - (fderiv ℝ G y).inverse (G z) + 1 = w * (2 * v - w) / (2 * v - 1)
    rw [quad_fderiv_inverse_apply h2y1_ne]
    have h2 : 2 * y + 1 = 2 * v - 1 := by dsimp [v]; ring
    have hGz : G z = w ^ 2 - w := by dsimp [G, w]; ring
    have hne : 2 * v - 1 ≠ 0 := by linarith [hv_bounds.2]
    rw [h2, hGz]; field_simp [hne]; dsimp [w]; ring
  change |newtonTraubStep G x + 1| ≤ (1 / 2) * |u|
  rw [hstep_eq, abs_div, abs_mul,
    show |2 * v - 1| = 1 - 2 * v by
      rw [← abs_neg, neg_sub, abs_of_pos (by linarith [hv_bounds.2])],
    div_le_iff₀ (by linarith [hv_bounds.2])]
  have htri : |2 * v - w| ≤ 2 * |v| + |w| := by
    simpa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using abs_sub (2 * v) w
  nlinarith [abs_nonneg w, hw_abs, hv_abs, htri, hv_le, hw_le, hv_bounds.2, abs_nonneg u]

/-- Compiling counterexample to the stated one-step convergence radius
$\delta = \frac{1}{2\kappa_0 + \kappa}$ for the three-step Newton–Traub scheme:
for $G(x) = x^2 + x$ on $\mathbb{R}$ at $x^* = 0$, $G$ satisfies the intended Lipschitz
hypotheses (`IsPairwiseLipschitz`, `IsRayAverageLipschitz`, `IsCrossRayAverageLipschitz`, and
`IsCenterLipschitz`, though not literal Eq. (2.1) by `errata_literal_eq_2_1_forces_const_fderiv`)
with $\kappa = \kappa_0 = 1$ and $\delta = \frac{1}{2\kappa_0 + \kappa} = \frac{1}{3}$, yet for
the initial guess $x_0 = -\frac{33}{100} \in B(0, 1/3)$:
1. the stated constants $C_1$ and $C_2$ are strictly less than $1$,
2. the stated second-substep bound $\rho(z_0) \le \frac{C_1 C_2}{\rho(x_0)\rho(y_0)} \rho(x_0)^3$
   fails strictly,
3. the first full iterate $x_1$ escapes $B(0, 1/3)$, and
4. the sequence `newtonTraubIter G x₀` converges to the extraneous root $-1$ and therefore does
   not converge to $x^* = 0$. -/
theorem errata_corollary_4_1_counterexample :
    let G : ℝ → ℝ := fun x ↦ x ^ 2 + x
    let κ : ℝ := 1
    let κ₀ : ℝ := 1
    let δ : ℝ := 1 / (2 * κ₀ + κ)
    let x₀ : ℝ := -33 / 100
    let y₀ := newtonTraubY G x₀
    let z₀ := newtonTraubZ G x₀
    let C₁ := κ * radialDist 0 x₀ / (1 - 2 * κ₀ * radialDist 0 x₀)
    let C₂ := κ * (radialDist 0 x₀ + radialDist 0 y₀) / (2 * (1 - 2 * κ₀ * radialDist 0 x₀))
    G 0 = 0 ∧ δ = 1 / 3 ∧
      (∀ x ∈ Metric.ball (0 : ℝ) δ, DifferentiableAt ℝ G x) ∧
      ContinuousOn (fderiv ℝ G) (Metric.ball (0 : ℝ) δ) ∧
      (fderiv ℝ G 0).IsInvertible ∧
      IsPairwiseLipschitz G 0 δ κ ∧
      IsRayAverageLipschitz G 0 δ (fun _ ↦ κ) ∧
      IsCrossRayAverageLipschitz G 0 δ (fun _ ↦ κ) ∧
      IsCenterLipschitz G 0 δ κ₀ ∧
      x₀ ∈ Metric.ball (0 : ℝ) δ ∧ C₁ < 1 ∧ C₂ < 1 ∧
      ¬ (radialDist 0 z₀ ≤
          (C₁ * C₂ / (radialDist 0 x₀ * radialDist 0 y₀)) * radialDist 0 x₀ ^ 3) ∧
      newtonTraubStep G x₀ ∉ Metric.ball (0 : ℝ) δ ∧
      Tendsto (newtonTraubIter G x₀) atTop (nhds (-1 : ℝ)) ∧
      ¬ Tendsto (newtonTraubIter G x₀) atTop (nhds (0 : ℝ)) := by
  dsimp only
  let G : ℝ → ℝ := fun x ↦ x ^ 2 + x
  let δ : ℝ := 1 / (2 * 1 + 1)
  let x₀ : ℝ := -33 / 100
  have hδ_eq : δ = 1 / 3 := by dsimp [δ]; norm_num
  have hδ_pos : 0 < δ := by rw [hδ_eq]; norm_num
  have hfderiv0 : fderiv ℝ G 0 = ContinuousLinearMap.id ℝ ℝ := by simpa [G] using quad_fderiv_eq 0
  have hInv0 : (fderiv ℝ G 0).IsInvertible := by
    rw [hfderiv0]; exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩
  have hInv0_eq : (fderiv ℝ G 0).inverse = ContinuousLinearMap.id ℝ ℝ := by
    rw [hfderiv0]; exact ContinuousLinearMap.inverse_id
  have hDiff : ∀ x ∈ Metric.ball (0 : ℝ) δ, DifferentiableAt ℝ G x :=
    fun x _ ↦ (by fun_prop : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ 2 + t) x)
  have hCont : ContinuousOn (fderiv ℝ G) (Metric.ball (0 : ℝ) δ) := by
    have hC : Continuous (fderiv ℝ G) := by
      rw [funext quad_fderiv_eq]
      exact (by fun_prop : Continuous fun x : ℝ ↦ 2 * x + 1).smul continuous_const
    exact hC.continuousOn
  have hDiffNorm : ∀ a b : ℝ, ‖fderiv ℝ G a - fderiv ℝ G b‖ = 2 * |a - b| := fun a b ↦ by
    have hclm : fderiv ℝ G a - fderiv ℝ G b = (2 * (a - b)) • ContinuousLinearMap.id ℝ ℝ := by
      rw [quad_fderiv_eq a, quad_fderiv_eq b]; ext; simp; ring
    rw [hclm, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hPair : IsPairwiseLipschitz G 0 δ 1 := by
    rw [isPairwiseLipschitz_iff]; intro a _ b _
    rw [hInv0_eq, ContinuousLinearMap.id_comp, hDiffNorm, Real.norm_eq_abs, mul_one]
  have hx₀_mem : x₀ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, hδ_eq]; dsimp [x₀]; norm_num
  have hy₀_eq : newtonTraubY G x₀ = x₀ - (x₀ ^ 2 + x₀) / (2 * x₀ + 1) := by
    rw [newtonTraubY_eq_sub, quad_fderiv_inverse_apply (by dsimp [x₀]; norm_num)]
  have hz₀_eq : newtonTraubZ G x₀ =
      newtonTraubY G x₀ - ((newtonTraubY G x₀) ^ 2 + newtonTraubY G x₀) / (2 * x₀ + 1) := by
    rw [newtonTraubZ_def, quad_fderiv_inverse_apply (by dsimp [x₀]; norm_num)]
  have h2y₀_ne : 2 * newtonTraubY G x₀ + 1 ≠ 0 := by rw [hy₀_eq]; dsimp [x₀]; norm_num
  have hx₁_eq : newtonTraubStep G x₀ =
      newtonTraubZ G x₀ -
        ((newtonTraubZ G x₀) ^ 2 + newtonTraubZ G x₀) / (2 * newtonTraubY G x₀ + 1) := by
    rw [newtonTraubStep_def, quad_fderiv_inverse_apply h2y₀_ne]
  have hrx₀ : radialDist 0 x₀ = 33 / 100 := by
    rw [radialDist_def, sub_zero, Real.norm_eq_abs]; dsimp [x₀]; norm_num
  have hry₀ : radialDist 0 (newtonTraubY G x₀) = 1089 / 3400 := by
    rw [radialDist_def, sub_zero, Real.norm_eq_abs, hy₀_eq]; dsimp [x₀]; norm_num
  have hC₁_lt : 1 * radialDist 0 x₀ / (1 - 2 * 1 * radialDist 0 x₀) < 1 := by rw [hrx₀]; norm_num
  have hC₂_lt : 1 * (radialDist 0 x₀ + radialDist 0 (newtonTraubY G x₀)) /
      (2 * (1 - 2 * 1 * radialDist 0 x₀)) < 1 := by rw [hrx₀, hry₀]; norm_num
  have hSubstepFail : ¬ (radialDist 0 (newtonTraubZ G x₀) ≤
      ((1 * radialDist 0 x₀ / (1 - 2 * 1 * radialDist 0 x₀)) *
          (1 * (radialDist 0 x₀ + radialDist 0 (newtonTraubY G x₀)) /
            (2 * (1 - 2 * 1 * radialDist 0 x₀))) /
        (radialDist 0 x₀ * radialDist 0 (newtonTraubY G x₀))) * radialDist 0 x₀ ^ 3) := by
    rw [hrx₀, hry₀, radialDist_def, sub_zero, Real.norm_eq_abs, hz₀_eq, hy₀_eq]
    dsimp [x₀]; norm_num
  have hx₁_not_mem : newtonTraubStep G x₀ ∉ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, hδ_eq, hx₁_eq, hz₀_eq, hy₀_eq]
    dsimp [x₀]; norm_num
  have hx₁_trap : |newtonTraubStep G x₀ + 1| ≤ 1 / 6 := by
    rw [hx₁_eq, hz₀_eq, hy₀_eq]; dsimp [x₀]; norm_num
  have hIterBound : ∀ k : ℕ, |newtonTraubIter G x₀ (k + 1) + 1| ≤ (1 / 2 : ℝ) ^ k * (1 / 6) := by
    intro k; induction k with
    | zero => rw [zero_add, newtonTraubIter_succ, newtonTraubIter_zero, pow_zero, one_mul]
              exact hx₁_trap
    | succ k ih =>
      have hk_le : (1 / 2 : ℝ) ^ k * (1 / 6) ≤ 1 / 6 := by
        linarith [pow_le_one₀ (n := k) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
      rw [newtonTraubIter_succ]
      exact (quad_newtonTraubStep_near_neg_one (ih.trans hk_le)).trans
        ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))
  have hShiftTendsto :
      Tendsto (fun k : ℕ ↦ newtonTraubIter G x₀ (k + 1)) atTop (nhds (-1 : ℝ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hUpper : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (1 / 6)) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 6 : ℝ)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hUpper
    rw [sub_neg_eq_add, Real.norm_eq_abs]; exact hIterBound k
  have hTendstoNegOne : Tendsto (newtonTraubIter G x₀) atTop (nhds (-1 : ℝ)) :=
    (tendsto_add_atTop_iff_nat 1).mp hShiftTendsto
  have hNotTendstoZero : ¬ Tendsto (newtonTraubIter G x₀) atTop (nhds (0 : ℝ)) := fun h0 ↦ by
    have heq : (-1 : ℝ) = 0 := tendsto_nhds_unique hTendstoNegOne h0
    norm_num at heq
  exact ⟨by norm_num [G], hδ_eq, hDiff, hCont, hInv0, hPair, hPair.isRayAverageLipschitz,
    hPair.isCrossRayAverageLipschitz zero_le_one, hPair.isCenterLipschitz hδ_pos, hx₀_mem,
    hC₁_lt, hC₂_lt, hSubstepFail, hx₁_not_mem, hTendstoNegOne, hNotTendstoZero⟩

end ErrataDisproofs

/-! ### Repaired Constant & Affine Three-Step Fifth-Order Convergence Corollaries -/

section RepairedConvergenceCorollaries

/-- Closed-form evaluation of `crossRayIntegral` for an affine generalized Lipschitz function
$\kappa(u) = \gamma + \kappa u$:
$\int_0^1 \int_0^{2(r_x + \tau r_y)} (\gamma + \kappa u)\,du\,d\tau =
\gamma (2 r_x + r_y) + \kappa \left(2 r_x^2 + 2 r_x r_y + \frac{2}{3} r_y^2\right)$. -/
theorem crossRayIntegral_affine (γ κ rx ry : ℝ) :
    crossRayIntegral (fun u ↦ γ + κ * u) rx ry =
      γ * (2 * rx + ry) + κ * (2 * rx ^ 2 + 2 * rx * ry + (2 / 3) * ry ^ 2) := by
  have hInner : ∀ P : ℝ, (∫ u in (0 : ℝ)..P, (γ + κ * u)) = γ * P + (κ / 2) * P ^ 2 := fun P ↦ by
    have heq : (fun u : ℝ ↦ γ + κ * u) = fun u ↦ γ + κ * u + 0 * u ^ 2 := by ext u; ring
    rw [heq, integral_zero_to_quad]; ring
  rw [crossRayIntegral_def]
  have hCongr :
      (∫ τ in (0 : ℝ)..1, ∫ u in (0 : ℝ)..(2 * (rx + τ * ry)), (γ + κ * u)) =
        ∫ τ in (0 : ℝ)..1,
          ((2 * γ * rx + 2 * κ * rx ^ 2) + (2 * γ * ry + 4 * κ * rx * ry) * τ +
            (2 * κ * ry ^ 2) * τ ^ 2) :=
    intervalIntegral.integral_congr fun τ _ ↦ by rw [hInner]; ring
  rw [hCongr, integral_zero_to_quad]; ring

private lemma integral_affine_center (c₀ m₀ r : ℝ) :
    (∫ u in (0 : ℝ)..(2 * r), (c₀ + m₀ * u)) = 2 * c₀ * r + 2 * m₀ * r ^ 2 := by
  have heq : (fun u : ℝ ↦ c₀ + m₀ * u) = fun u ↦ c₀ + m₀ * u + 0 * u ^ 2 := by ext u; ring
  rw [heq, integral_zero_to_quad]; ring

private lemma integral_affine_single_ray (c m r : ℝ) :
    (∫ u in (0 : ℝ)..(2 * r), (c + m * u) * u) / 2 = r ^ 2 * (c + (4 / 3) * m * r) := by
  have heq : (fun u : ℝ ↦ (c + m * u) * u) = fun u ↦ 0 + c * u + m * u ^ 2 := by ext u; ring
  rw [heq, integral_zero_to_quad]; ring

private lemma frac_mono_of_le {a b c d : ℝ}
    (hb : 0 ≤ b) (hab : a ≤ b) (hc : 0 < c) (hd : 0 < d) (hdc : d ≤ c) :
    a / c ≤ b / d := by
  rw [div_le_div_iff₀ hc hd]
  exact (mul_le_mul_of_nonneg_right hab hd.le).trans (mul_le_mul_of_nonneg_left hdc hb)

private lemma crossRay_ratio_le {c m c₀ m₀ a a₀ b b₀ : ℝ}
    (hc : 0 ≤ c) (hm : 0 ≤ m) (hc₀ : 0 ≤ c₀) (hm₀ : 0 ≤ m₀)
    (ha₀ : 0 ≤ a) (ha : a ≤ a₀) (hb₀ : 0 ≤ b) (hb : b ≤ b₀)
    (hba : b ≤ a) (hb₀_pos : 0 < b₀) (hb₀a₀ : b₀ ≤ a₀)
    (hden₀ : 0 < 1 - (2 * c₀ * a₀ + 2 * m₀ * a₀ ^ 2)) :
    crossRayIntegral (fun u ↦ c + m * u) a b / (1 - (2 * c₀ * a + 2 * m₀ * a ^ 2)) ≤
      (crossRayIntegral (fun u ↦ c + m * u) a₀ b₀ /
        (1 - (2 * c₀ * a₀ + 2 * m₀ * a₀ ^ 2)) / b₀) * a := by
  have hpoly :
      b₀ * crossRayIntegral (fun u ↦ c + m * u) a b ≤
        a * crossRayIntegral (fun u ↦ c + m * u) a₀ b₀ := by
    rw [crossRayIntegral_affine, crossRayIntegral_affine]
    have hc_part : b₀ * (2 * a + b) ≤ a * (2 * a₀ + b₀) := by
      have : a * (2 * a₀ + b₀) - b₀ * (2 * a + b) = 2 * a * (a₀ - b₀) + b₀ * (a - b) := by ring
      nlinarith
    have hm1 : b₀ * a ^ 2 ≤ a * a₀ ^ 2 := by
      have : b₀ * a ≤ a₀ * a₀ := mul_le_mul hb₀a₀ ha ha₀ (hb₀_pos.le.trans hb₀a₀)
      nlinarith
    have hm2 : b₀ * (a * b) ≤ a * (a₀ * b₀) := by
      have : b * b₀ ≤ a₀ * b₀ := mul_le_mul_of_nonneg_right (hba.trans ha) hb₀_pos.le
      nlinarith
    have hm3 : b₀ * b ^ 2 ≤ a * b₀ ^ 2 := by
      have : b ^ 2 ≤ a * b₀ := by rw [sq]; exact mul_le_mul hba hb hb₀ ha₀
      nlinarith
    nlinarith
  have hcross_le :
      crossRayIntegral (fun u ↦ c + m * u) a b ≤
        (a / b₀) * crossRayIntegral (fun u ↦ c + m * u) a₀ b₀ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb₀_pos, mul_comm]; exact hpoly
  have hden_ge : 1 - (2 * c₀ * a₀ + 2 * m₀ * a₀ ^ 2) ≤ 1 - (2 * c₀ * a + 2 * m₀ * a ^ 2) := by
    have : a ^ 2 ≤ a₀ ^ 2 := sq_le_sq' (by linarith) ha
    nlinarith
  have hden_a : 0 < 1 - (2 * c₀ * a + 2 * m₀ * a ^ 2) := hden₀.trans_le hden_ge
  have ha₀_nn : 0 ≤ a₀ := ha₀.trans ha
  have hb₀_nn : 0 ≤ b₀ := hb₀_pos.le
  have hrhs_nonneg : 0 ≤ (a / b₀) * crossRayIntegral (fun u ↦ c + m * u) a₀ b₀ :=
    mul_nonneg (by positivity) (by rw [crossRayIntegral_affine]; positivity)
  exact (frac_mono_of_le hrhs_nonneg hcross_le hden_a hden₀ hden_ge).trans_eq (by ring)

private lemma affine_budget_strict_lt_one {c m c₀ m₀ r δ : ℝ}
    (hc : 0 ≤ c) (hm : 0 ≤ m) (hcm : 0 < c + m) (hc₀ : 0 ≤ c₀) (hm₀ : 0 ≤ m₀)
    (hr₀ : 0 ≤ r) (hrδ : r < δ)
    (hRadius : crossRayIntegral (fun u ↦ c + m * u) δ δ +
        (∫ u in (0 : ℝ)..(2 * δ), (c₀ + m₀ * u)) ≤ 1) :
    crossRayIntegral (fun u ↦ c + m * u) r r + (2 * c₀ * r + 2 * m₀ * r ^ 2) < 1 := by
  rw [crossRayIntegral_affine, integral_affine_center] at hRadius
  rw [crossRayIntegral_affine]
  have hdiff_pos : 0 < δ - r := sub_pos.mpr hrδ
  have hsq_pos : 0 < δ ^ 2 - r ^ 2 := by
    have : δ ^ 2 - r ^ 2 = (δ - r) * (δ + r) := by ring
    rw [this]; exact mul_pos hdiff_pos (by linarith)
  have hcross_lt :
      c * (2 * r + r) + m * (2 * r ^ 2 + 2 * r * r + (2 / 3) * r ^ 2) <
        c * (2 * δ + δ) + m * (2 * δ ^ 2 + 2 * δ * δ + (2 / 3) * δ ^ 2) := by
    have : (c * (2 * δ + δ) + m * (2 * δ ^ 2 + 2 * δ * δ + (2 / 3) * δ ^ 2)) -
        (c * (2 * r + r) + m * (2 * r ^ 2 + 2 * r * r + (2 / 3) * r ^ 2)) =
        3 * c * (δ - r) + (14 / 3) * m * (δ ^ 2 - r ^ 2) := by ring
    rcases hc.eq_or_lt with rfl | hc_pos
    · have hm_pos : 0 < m := by linarith
      have : 0 < (14 / 3) * m * (δ ^ 2 - r ^ 2) := by positivity
      linarith
    · have : 0 < 3 * c * (δ - r) := by positivity
      have : 0 ≤ (14 / 3) * m * (δ ^ 2 - r ^ 2) := by positivity
      linarith
  have hrsq : r ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith) hrδ.le
  nlinarith

private lemma affine_cross_substep_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : X → Y} {xStar w z : X} {δ c m c₀ m₀ : ℝ}
    (hc : 0 ≤ c) (hm : 0 ≤ m) (hcm : 0 < c + m) (hc₀ : 0 ≤ c₀) (hm₀ : 0 ≤ m₀) (hRoot : G xStar = 0)
    (hDiff : ∀ u ∈ Metric.ball xStar δ, DifferentiableAt ℝ G u)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hCross : IsCrossRayAverageLipschitz G xStar δ (fun u ↦ c + m * u))
    (hCenter : IsAverageCenterLipschitz G xStar δ (fun u ↦ c₀ + m₀ * u))
    (hRadius : crossRayIntegral (fun u ↦ c + m * u) δ δ +
        (∫ u in (0 : ℝ)..(2 * δ), (c₀ + m₀ * u)) ≤ 1)
    (hw : w ∈ Metric.ball xStar δ) (hz : z ∈ Metric.ball xStar δ)
    (hzw : radialDist xStar z ≤ radialDist xStar w) :
    0 < 1 - (2 * c₀ * radialDist xStar w + 2 * m₀ * radialDist xStar w ^ 2) ∧
      radialDist xStar (z - (fderiv ℝ G w).inverse (G z)) ≤
        (crossRayIntegral (fun u ↦ c + m * u) (radialDist xStar w) (radialDist xStar z) /
          (1 - (2 * c₀ * radialDist xStar w + 2 * m₀ * radialDist xStar w ^ 2))) *
          radialDist xStar z ∧
      radialDist xStar (z - (fderiv ℝ G w).inverse (G z)) ≤ radialDist xStar z ∧
      z - (fderiv ℝ G w).inverse (G z) ∈ Metric.ball xStar δ := by
  set rw_ := radialDist xStar w
  set rz := radialDist xStar z
  have hrw₀ : 0 ≤ rw_ := radialDist_nonneg xStar w
  have hrz₀ : 0 ≤ rz := radialDist_nonneg xStar z
  have hrwδ : rw_ < δ := mem_ball_iff_radialDist_lt.mp hw
  have hbud := affine_budget_strict_lt_one hc hm hcm hc₀ hm₀ hrw₀ hrwδ hRadius
  have hcross_ww : 0 ≤ crossRayIntegral (fun u ↦ c + m * u) rw_ rw_ := by
    rw [crossRayIntegral_affine]; positivity
  have hden_pos : 0 < 1 - (2 * c₀ * rw_ + 2 * m₀ * rw_ ^ 2) := by linarith
  have hCenter_w :
      ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G w - fderiv ℝ G xStar)‖ ≤
        2 * c₀ * rw_ + 2 * m₀ * rw_ ^ 2 :=
    (isAverageCenterLipschitz_iff.mp hCenter w hw).trans_eq (integral_affine_center c₀ m₀ rw_)
  obtain ⟨hInvW, hNormW⟩ := isInvertible_and_norm_inverse_comp_le hInv hCenter_w (by linarith)
  have hIntWZ : IntervalIntegrable (fun u ↦ c + m * u) volume 0 (2 * (rw_ + rz)) :=
    (by fun_prop : Continuous fun u : ℝ ↦ c + m * u).intervalIntegrable 0 (2 * (rw_ + rz))
  have hMaster := norm_sub_inverse_apply_sub_root_le hRoot hDiff hCont hInv hz hInvW
  have hIntNonneg :
      0 ≤ ∫ τ in (0 : ℝ)..1,
        ‖(fderiv ℝ G xStar).inverse.comp
          (fderiv ℝ G w - fderiv ℝ G (rayPoint xStar z τ))‖ * rz :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ mul_nonneg (norm_nonneg _) hrz₀
  have hCrossWZ := lemma_2_1_i_crossRay hCont hCross hw hz hIntWZ
  have hBound :
      radialDist xStar (z - (fderiv ℝ G w).inverse (G z)) ≤
        (crossRayIntegral (fun u ↦ c + m * u) rw_ rz /
          (1 - (2 * c₀ * rw_ + 2 * m₀ * rw_ ^ 2))) * rz :=
    (hMaster.trans (mul_le_mul hNormW hCrossWZ hIntNonneg (by positivity))).trans_eq (by ring)
  have hcross_le_ww :
      crossRayIntegral (fun u ↦ c + m * u) rw_ rz ≤
        crossRayIntegral (fun u ↦ c + m * u) rw_ rw_ := by
    rw [crossRayIntegral_affine, crossRayIntegral_affine]
    have hrsq : rz ^ 2 ≤ rw_ ^ 2 := sq_le_sq' (by linarith) hzw
    have hrmul : rw_ * rz ≤ rw_ * rw_ := mul_le_mul_of_nonneg_left hzw hrw₀
    nlinarith
  have hlt1 :
      crossRayIntegral (fun u ↦ c + m * u) rw_ rz /
          (1 - (2 * c₀ * rw_ + 2 * m₀ * rw_ ^ 2)) < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hle_rz : radialDist xStar (z - (fderiv ℝ G w).inverse (G z)) ≤ rz :=
    hBound.trans ((mul_le_mul_of_nonneg_right hlt1.le hrz₀).trans_eq (one_mul _))
  exact ⟨hden_pos, hBound, hle_rz,
    mem_ball_iff_radialDist_lt.mpr (hle_rz.trans_lt (mem_ball_iff_radialDist_lt.mp hz))⟩

private lemma newtonTraub_affine_one_step {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : X → Y} {xStar x : X} {δ c m c₀ m₀ : ℝ}
    (hc : 0 ≤ c) (hm : 0 ≤ m) (hcm : 0 < c + m) (hc₀ : 0 ≤ c₀) (hm₀ : 0 ≤ m₀) (hRoot : G xStar = 0)
    (hDiff : ∀ u ∈ Metric.ball xStar δ, DifferentiableAt ℝ G u)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hRay : IsRayAverageLipschitz G xStar δ (fun u ↦ c + m * u))
    (hCross : IsCrossRayAverageLipschitz G xStar δ (fun u ↦ c + m * u))
    (hCenter : IsAverageCenterLipschitz G xStar δ (fun u ↦ c₀ + m₀ * u))
    (hRadius : crossRayIntegral (fun u ↦ c + m * u) δ δ +
        (∫ u in (0 : ℝ)..(2 * δ), (c₀ + m₀ * u)) ≤ 1)
    (hx : x ∈ Metric.ball xStar δ) :
    let rx := radialDist xStar x
    let ry := radialDist xStar (newtonTraubY G x)
    let rz := radialDist xStar (newtonTraubZ G x)
    let rx' := radialDist xStar (newtonTraubStep G x)
    0 < 1 - (2 * c₀ * rx + 2 * m₀ * rx ^ 2) ∧
      0 < 1 - (2 * c₀ * ry + 2 * m₀ * ry ^ 2) ∧
      ry ≤ (rx * (c + (4 / 3) * m * rx) / (1 - (2 * c₀ * rx + 2 * m₀ * rx ^ 2))) * rx ∧
      rz ≤ (crossRayIntegral (fun u ↦ c + m * u) rx ry /
              (1 - (2 * c₀ * rx + 2 * m₀ * rx ^ 2))) * ry ∧
      rx' ≤ (crossRayIntegral (fun u ↦ c + m * u) ry rz /
              (1 - (2 * c₀ * ry + 2 * m₀ * ry ^ 2))) * rz ∧
      rx' ≤ rz ∧ rz ≤ ry ∧ ry ≤ rx ∧
      newtonTraubY G x ∈ Metric.ball xStar δ ∧
      newtonTraubStep G x ∈ Metric.ball xStar δ := by
  dsimp only
  set rx := radialDist xStar x
  have hrx₀ : 0 ≤ rx := radialDist_nonneg xStar x
  have hrxδ : rx < δ := mem_ball_iff_radialDist_lt.mp hx
  have hbud_x := affine_budget_strict_lt_one hc hm hcm hc₀ hm₀ hrx₀ hrxδ hRadius
  have hcross_xx : 0 ≤ crossRayIntegral (fun u ↦ c + m * u) rx rx := by
    rw [crossRayIntegral_affine]; positivity
  have hden_x_pos : 0 < 1 - (2 * c₀ * rx + 2 * m₀ * rx ^ 2) := by linarith
  have hCenter_x :
      ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G xStar)‖ ≤
        2 * c₀ * rx + 2 * m₀ * rx ^ 2 :=
    (isAverageCenterLipschitz_iff.mp hCenter x hx).trans_eq (integral_affine_center c₀ m₀ rx)
  obtain ⟨hInvX, hNormX⟩ := isInvertible_and_norm_inverse_comp_le hInv hCenter_x (by linarith)
  have hIntRayX : IntervalIntegrable (fun u ↦ c + m * u) volume 0 (2 * rx) :=
    (by fun_prop : Continuous fun u : ℝ ↦ c + m * u).intervalIntegrable 0 (2 * rx)
  have hry_bound :
      radialDist xStar (newtonTraubY G x) ≤
        (rx * (c + (4 / 3) * m * rx) / (1 - (2 * c₀ * rx + 2 * m₀ * rx ^ 2))) * rx := by
    have hMasterY :
        radialDist xStar (newtonTraubY G x) ≤
          ‖(fderiv ℝ G x).inverse.comp (fderiv ℝ G xStar)‖ *
            ∫ τ in (0 : ℝ)..1,
              ‖(fderiv ℝ G xStar).inverse.comp
                (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar x τ))‖ * rx := by
      rw [newtonTraubY_eq_sub]
      exact norm_sub_inverse_apply_sub_root_le hRoot hDiff hCont hInv hx hInvX
    have hIntNonneg :
        0 ≤ ∫ τ in (0 : ℝ)..1,
          ‖(fderiv ℝ G xStar).inverse.comp
            (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar x τ))‖ * rx :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ mul_nonneg (norm_nonneg _) hrx₀
    have hRayY := lemma_2_1_i_ray hCont hRay hx hIntRayX
    rw [integral_affine_single_ray] at hRayY
    exact (hMasterY.trans (mul_le_mul hNormX hRayY hIntNonneg (by positivity))).trans_eq (by ring)
  have hC1_le : rx * (c + (4 / 3) * m * rx) ≤ crossRayIntegral (fun u ↦ c + m * u) rx rx := by
    rw [crossRayIntegral_affine]
    have : c * (2 * rx + rx) + m * (2 * rx ^ 2 + 2 * rx * rx + (2 / 3) * rx ^ 2) -
        rx * (c + (4 / 3) * m * rx) = 2 * c * rx + (10 / 3) * m * rx ^ 2 := by ring
    have : 0 ≤ 2 * c * rx + (10 / 3) * m * rx ^ 2 := by positivity
    linarith
  have hlt1 : rx * (c + (4 / 3) * m * rx) / (1 - (2 * c₀ * rx + 2 * m₀ * rx ^ 2)) < 1 :=
    (div_lt_one hden_x_pos).mpr (by linarith)
  have hry_le_rx : radialDist xStar (newtonTraubY G x) ≤ rx :=
    hry_bound.trans ((mul_le_mul_of_nonneg_right hlt1.le hrx₀).trans_eq (one_mul _))
  have hy_mem : newtonTraubY G x ∈ Metric.ball xStar δ :=
    mem_ball_iff_radialDist_lt.mpr (hry_le_rx.trans_lt hrxδ)
  obtain ⟨_, hrz_raw, hrz_le_ry, hz_mem⟩ :=
    affine_cross_substep_le hc hm hcm hc₀ hm₀ hRoot hDiff hCont hInv hCross hCenter hRadius
      hx hy_mem hry_le_rx
  rw [← newtonTraubZ_def] at hrz_raw hrz_le_ry hz_mem
  obtain ⟨hden_y_pos, hrx'_raw, hrx'_le_rz, hx'_mem⟩ :=
    affine_cross_substep_le hc hm hcm hc₀ hm₀ hRoot hDiff hCont hInv hCross hCenter hRadius
      hy_mem hz_mem hrz_le_ry
  rw [← newtonTraubStep_def] at hrx'_raw hrx'_le_rz hx'_mem
  exact ⟨hden_x_pos, hden_y_pos, hry_bound, hrz_raw, hrx'_raw,
    hrx'_le_rz, hrz_le_ry, hry_le_rx, hy_mem, hx'_mem⟩

private lemma newtonTraub_affine_traj {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : X → Y} {xStar x₀ : X} {δ c m c₀ m₀ : ℝ}
    (hc : 0 ≤ c) (hm : 0 ≤ m) (hcm : 0 < c + m) (hc₀ : 0 ≤ c₀) (hm₀ : 0 ≤ m₀) (hRoot : G xStar = 0)
    (hDiff : ∀ u ∈ Metric.ball xStar δ, DifferentiableAt ℝ G u)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hRay : IsRayAverageLipschitz G xStar δ (fun u ↦ c + m * u))
    (hCross : IsCrossRayAverageLipschitz G xStar δ (fun u ↦ c + m * u))
    (hCenter : IsAverageCenterLipschitz G xStar δ (fun u ↦ c₀ + m₀ * u))
    (hRadius : crossRayIntegral (fun u ↦ c + m * u) δ δ +
        (∫ u in (0 : ℝ)..(2 * δ), (c₀ + m₀ * u)) ≤ 1)
    (hx₀ : x₀ ∈ Metric.ball xStar δ) (t : ℕ) :
    newtonTraubIter G x₀ t ∈ Metric.ball xStar δ ∧
      radialDist xStar (newtonTraubIter G x₀ t) ≤ radialDist xStar x₀ ∧
      radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t)) ≤
        radialDist xStar (newtonTraubY G x₀) ∧
      radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t)) ≤
        radialDist xStar (newtonTraubZ G x₀) := by
  have hStep0 := newtonTraub_affine_one_step hc hm hcm hc₀ hm₀ hRoot hDiff hCont hInv
    hRay hCross hCenter hRadius hx₀
  rcases hStep0 with ⟨_, _, _, _, _, hrx₁_le_rz₀, hrz₀_le_ry₀, hry₀_le_rx₀, _, _⟩
  have hCore : ∀ k : ℕ,
      newtonTraubIter G x₀ k ∈ Metric.ball xStar δ ∧
        (1 ≤ k → radialDist xStar (newtonTraubIter G x₀ k) ≤
          radialDist xStar (newtonTraubZ G x₀)) := by
    intro k
    induction k with
    | zero => rw [newtonTraubIter_zero]; exact ⟨hx₀, fun h ↦ by omega⟩
    | succ k ih =>
      rcases ih with ⟨hmem_k, hle_k⟩
      obtain ⟨_, _, _, _, _, h1, h2, h3, _, hmem_next⟩ :=
        newtonTraub_affine_one_step hc hm hcm hc₀ hm₀ hRoot hDiff hCont hInv
          hRay hCross hCenter hRadius hmem_k
      rw [newtonTraubIter_succ]
      refine ⟨hmem_next, fun _ ↦ ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [newtonTraubIter_zero]; exact hrx₁_le_rz₀
      · exact (h1.trans (h2.trans h3)).trans (hle_k hk_pos)
  rcases hCore t with ⟨hmem_t, hle_rz₀⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · rw [newtonTraubIter_zero]; exact ⟨hx₀, le_rfl, le_rfl, le_rfl⟩
  · obtain ⟨_, _, _, _, _, _, hrz_le_ry, hry_le_rx, _, _⟩ :=
      newtonTraub_affine_one_step hc hm hcm hc₀ hm₀ hRoot hDiff hCont hInv
        hRay hCross hCenter hRadius hmem_t
    have hrxt_rz₀ := hle_rz₀ ht_pos
    exact ⟨hmem_t, hrxt_rz₀.trans (hrz₀_le_ry₀.trans hry₀_le_rx₀),
      hry_le_rx.trans (hrxt_rz₀.trans hrz₀_le_ry₀),
      hrz_le_ry.trans (hry_le_rx.trans hrxt_rz₀)⟩

private lemma newtonTraub_affine_substeps {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : X → Y} {xStar x₀ : X} {δ c m c₀ m₀ : ℝ}
    (hc : 0 ≤ c) (hm : 0 ≤ m) (hcm : 0 < c + m) (hc₀ : 0 ≤ c₀) (hm₀ : 0 ≤ m₀) (hRoot : G xStar = 0)
    (hDiff : ∀ u ∈ Metric.ball xStar δ, DifferentiableAt ℝ G u)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hRay : IsRayAverageLipschitz G xStar δ (fun u ↦ c + m * u))
    (hCross : IsCrossRayAverageLipschitz G xStar δ (fun u ↦ c + m * u))
    (hCenter : IsAverageCenterLipschitz G xStar δ (fun u ↦ c₀ + m₀ * u))
    (hRadius : crossRayIntegral (fun u ↦ c + m * u) δ δ +
        (∫ u in (0 : ℝ)..(2 * δ), (c₀ + m₀ * u)) ≤ 1)
    (hx₀ : x₀ ∈ Metric.ball xStar δ) :
    let rx₀ := radialDist xStar x₀
    let ry₀ := radialDist xStar (newtonTraubY G x₀)
    let rz₀ := radialDist xStar (newtonTraubZ G x₀)
    let C₁ := rx₀ * (c + (4 / 3) * m * rx₀) / (1 - (2 * c₀ * rx₀ + 2 * m₀ * rx₀ ^ 2))
    let C₂ := crossRayIntegral (fun u ↦ c + m * u) rx₀ ry₀ /
                (1 - (2 * c₀ * rx₀ + 2 * m₀ * rx₀ ^ 2))
    let C₃ := crossRayIntegral (fun u ↦ c + m * u) ry₀ rz₀ /
                (1 - (2 * c₀ * ry₀ + 2 * m₀ * ry₀ ^ 2))
    0 ≤ C₁ ∧ C₁ < 1 ∧ C₂ < 1 ∧ C₃ < 1 ∧
      (x₀ ≠ xStar → ∀ t : ℕ,
        radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t)) ≤
          (C₁ / rx₀) * radialDist xStar (newtonTraubIter G x₀ t) ^ 2) ∧
      (x₀ ≠ xStar → newtonTraubY G x₀ ≠ xStar → ∀ t : ℕ,
        radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t)) ≤
          (C₁ * C₂ / (rx₀ * ry₀)) * radialDist xStar (newtonTraubIter G x₀ t) ^ 3) ∧
      (x₀ ≠ xStar → newtonTraubY G x₀ ≠ xStar → newtonTraubZ G x₀ ≠ xStar → ∀ t : ℕ,
        radialDist xStar (newtonTraubIter G x₀ (t + 1)) ≤
          (C₁ ^ 2 * C₂ * C₃ / (rx₀ ^ 2 * ry₀ * rz₀)) *
            radialDist xStar (newtonTraubIter G x₀ t) ^ 5) := by
  dsimp only
  set rx₀ := radialDist xStar x₀
  set y₀ := newtonTraubY G x₀
  set ry₀ := radialDist xStar y₀
  set z₀ := newtonTraubZ G x₀
  set rz₀ := radialDist xStar z₀
  set C₁ := rx₀ * (c + (4 / 3) * m * rx₀) / (1 - (2 * c₀ * rx₀ + 2 * m₀ * rx₀ ^ 2))
  set C₂ := crossRayIntegral (fun u ↦ c + m * u) rx₀ ry₀ /
              (1 - (2 * c₀ * rx₀ + 2 * m₀ * rx₀ ^ 2))
  set C₃ := crossRayIntegral (fun u ↦ c + m * u) ry₀ rz₀ /
              (1 - (2 * c₀ * ry₀ + 2 * m₀ * ry₀ ^ 2))
  set D₂ := crossRayIntegral (fun u ↦ c + m * u) rx₀ rx₀ /
              (1 - (2 * c₀ * rx₀ + 2 * m₀ * rx₀ ^ 2))
  have hrx₀_nn : 0 ≤ rx₀ := radialDist_nonneg _ _
  have hry₀_nn : 0 ≤ ry₀ := radialDist_nonneg _ _
  have hrz₀_nn : 0 ≤ rz₀ := radialDist_nonneg _ _
  obtain ⟨hden_x₀, hden_y₀, _, _, _, _, hrz₀_le_ry₀, hry₀_le_rx₀, hy₀_mem, _⟩ :=
    newtonTraub_affine_one_step hc hm hcm hc₀ hm₀ hRoot hDiff hCont hInv
      hRay hCross hCenter hRadius hx₀
  have hbud₀ := affine_budget_strict_lt_one hc hm hcm hc₀ hm₀ hrx₀_nn
    (mem_ball_iff_radialDist_lt.mp hx₀) hRadius
  have hD₂_lt : D₂ < 1 := (div_lt_one hden_x₀).mpr (by linarith)
  have hC₁_nn : 0 ≤ C₁ := div_nonneg (by positivity) hden_x₀.le
  have hC₁_lt : C₁ < 1 := by
    refine (div_le_div_of_nonneg_right ?_ hden_x₀.le).trans_lt hD₂_lt
    rw [crossRayIntegral_affine]
    have : c * (2 * rx₀ + rx₀) + m * (2 * rx₀ ^ 2 + 2 * rx₀ * rx₀ + (2 / 3) * rx₀ ^ 2) -
        rx₀ * (c + (4 / 3) * m * rx₀) = 2 * c * rx₀ + (10 / 3) * m * rx₀ ^ 2 := by ring
    have : 0 ≤ 2 * c * rx₀ + (10 / 3) * m * rx₀ ^ 2 := by positivity
    linarith
  have hC₂_nn : 0 ≤ C₂ := div_nonneg (by rw [crossRayIntegral_affine]; positivity) hden_x₀.le
  have hC₂_lt : C₂ < 1 := by
    refine (div_le_div_of_nonneg_right ?_ hden_x₀.le).trans_lt hD₂_lt
    rw [crossRayIntegral_affine, crossRayIntegral_affine]
    have hrsq : ry₀ ^ 2 ≤ rx₀ ^ 2 := sq_le_sq' (by linarith) hry₀_le_rx₀
    have hrmul : rx₀ * ry₀ ≤ rx₀ * rx₀ := mul_le_mul_of_nonneg_left hry₀_le_rx₀ hrx₀_nn
    nlinarith
  have hC₃_nn : 0 ≤ C₃ := div_nonneg (by rw [crossRayIntegral_affine]; positivity) hden_y₀.le
  have hC₃_lt : C₃ < 1 := by
    have hbud_y₀ := affine_budget_strict_lt_one hc hm hcm hc₀ hm₀ hry₀_nn
      (mem_ball_iff_radialDist_lt.mp hy₀_mem) hRadius
    rw [div_lt_one hden_y₀]
    have hle : crossRayIntegral (fun u ↦ c + m * u) ry₀ rz₀ ≤
        crossRayIntegral (fun u ↦ c + m * u) ry₀ ry₀ := by
      rw [crossRayIntegral_affine, crossRayIntegral_affine]
      have hrsq : rz₀ ^ 2 ≤ ry₀ ^ 2 := sq_le_sq' (by linarith) hrz₀_le_ry₀
      have hrmul : ry₀ * rz₀ ≤ ry₀ * ry₀ := mul_le_mul_of_nonneg_left hrz₀_le_ry₀ hry₀_nn
      nlinarith
    linarith
  have hSubY : x₀ ≠ xStar → ∀ t : ℕ,
      radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t)) ≤
        (C₁ / rx₀) * radialDist xStar (newtonTraubIter G x₀ t) ^ 2 := by
    intro hx₀_ne t
    have hrx₀_pos : 0 < rx₀ := radialDist_pos_iff.mpr hx₀_ne
    obtain ⟨hmem_t, hrxt_le, _, _⟩ := newtonTraub_affine_traj hc hm hcm hc₀ hm₀
      hRoot hDiff hCont hInv hRay hCross hCenter hRadius hx₀ t
    obtain ⟨hden_xt, _, hry_t, _, _, _, _, _, _, _⟩ := newtonTraub_affine_one_step hc hm hcm hc₀ hm₀
      hRoot hDiff hCont hInv hRay hCross hCenter hRadius hmem_t
    set rxt := radialDist xStar (newtonTraubIter G x₀ t)
    have hrxt₀ : 0 ≤ rxt := radialDist_nonneg _ _
    have hden_ge :
        1 - (2 * c₀ * rx₀ + 2 * m₀ * rx₀ ^ 2) ≤ 1 - (2 * c₀ * rxt + 2 * m₀ * rxt ^ 2) := by
      have hrsq : rxt ^ 2 ≤ rx₀ ^ 2 := sq_le_sq' (by linarith) hrxt_le
      nlinarith
    have hfrac := frac_mono_of_le (by positivity)
      (by nlinarith : c + (4 / 3) * m * rxt ≤ c + (4 / 3) * m * rx₀) hden_xt hden_x₀ hden_ge
    calc
      radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t))
        ≤ ((c + (4 / 3) * m * rxt) / (1 - (2 * c₀ * rxt + 2 * m₀ * rxt ^ 2))) * rxt ^ 2 :=
          hry_t.trans_eq (by ring)
      _ ≤ ((c + (4 / 3) * m * rx₀) / (1 - (2 * c₀ * rx₀ + 2 * m₀ * rx₀ ^ 2))) * rxt ^ 2 :=
          mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
      _ = (C₁ / rx₀) * rxt ^ 2 := by dsimp only [C₁]; field_simp [hrx₀_pos.ne']
  have hSubZ : x₀ ≠ xStar → y₀ ≠ xStar → ∀ t : ℕ,
      radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t)) ≤
        (C₁ * C₂ / (rx₀ * ry₀)) * radialDist xStar (newtonTraubIter G x₀ t) ^ 3 := by
    intro hx₀_ne hy₀_ne t
    have hry₀_pos : 0 < ry₀ := radialDist_pos_iff.mpr hy₀_ne
    obtain ⟨hmem_t, hrxt_le, hryt_le, _⟩ := newtonTraub_affine_traj hc hm hcm hc₀ hm₀
      hRoot hDiff hCont hInv hRay hCross hCenter hRadius hx₀ t
    obtain ⟨_, _, _, hrz_t, _, _, _, hry_le_rx_t, _, _⟩ :=
      newtonTraub_affine_one_step hc hm hcm hc₀ hm₀
        hRoot hDiff hCont hInv hRay hCross hCenter hRadius hmem_t
    set rxt := radialDist xStar (newtonTraubIter G x₀ t)
    set ryt := radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t))
    have hrat := crossRay_ratio_le hc hm hc₀ hm₀ (radialDist_nonneg _ _) hrxt_le
      (radialDist_nonneg _ _) hryt_le hry_le_rx_t hry₀_pos hry₀_le_rx₀ hden_x₀
    calc
      radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t))
        ≤ ((C₂ / ry₀) * rxt) * ryt :=
          hrz_t.trans (mul_le_mul_of_nonneg_right hrat (radialDist_nonneg _ _))
      _ ≤ ((C₂ / ry₀) * rxt) * ((C₁ / rx₀) * rxt ^ 2) :=
          mul_le_mul_of_nonneg_left (hSubY hx₀_ne t)
            (mul_nonneg (div_nonneg hC₂_nn hry₀_pos.le) (radialDist_nonneg _ _))
      _ = (C₁ * C₂ / (rx₀ * ry₀)) * rxt ^ 3 := by ring
  have hSubStep : x₀ ≠ xStar → y₀ ≠ xStar → z₀ ≠ xStar → ∀ t : ℕ,
      radialDist xStar (newtonTraubIter G x₀ (t + 1)) ≤
        (C₁ ^ 2 * C₂ * C₃ / (rx₀ ^ 2 * ry₀ * rz₀)) *
          radialDist xStar (newtonTraubIter G x₀ t) ^ 5 := by
    intro hx₀_ne hy₀_ne hz₀_ne t
    have hrz₀_pos : 0 < rz₀ := radialDist_pos_iff.mpr hz₀_ne
    obtain ⟨hmem_t, _, hryt_le, hrzt_le⟩ := newtonTraub_affine_traj hc hm hcm hc₀ hm₀
      hRoot hDiff hCont hInv hRay hCross hCenter hRadius hx₀ t
    obtain ⟨_, _, _, _, hrx'_t, _, hrz_le_ry_t, _, _, _⟩ :=
      newtonTraub_affine_one_step hc hm hcm hc₀ hm₀
        hRoot hDiff hCont hInv hRay hCross hCenter hRadius hmem_t
    set rxt := radialDist xStar (newtonTraubIter G x₀ t)
    set ryt := radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t))
    set rzt := radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t))
    have hrat := crossRay_ratio_le hc hm hc₀ hm₀ (radialDist_nonneg _ _) hryt_le
      (radialDist_nonneg _ _) hrzt_le hrz_le_ry_t hrz₀_pos hrz₀_le_ry₀ hden_y₀
    rw [newtonTraubIter_succ]
    calc
      radialDist xStar (newtonTraubStep G (newtonTraubIter G x₀ t))
        ≤ (C₃ / rz₀) * (ryt * rzt) := by
          have := hrx'_t.trans (mul_le_mul_of_nonneg_right hrat (radialDist_nonneg _ _))
          linarith
      _ ≤ (C₃ / rz₀) * (((C₁ / rx₀) * rxt ^ 2) * ((C₁ * C₂ / (rx₀ * ry₀)) * rxt ^ 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hSubY hx₀_ne t) (hSubZ hx₀_ne hy₀_ne t) (radialDist_nonneg _ _)
              (mul_nonneg (div_nonneg hC₁_nn hrx₀_nn) (sq_nonneg _)))
            (div_nonneg hC₃_nn hrz₀_pos.le)
      _ = (C₁ ^ 2 * C₂ * C₃ / (rx₀ ^ 2 * ry₀ * rz₀)) * rxt ^ 5 := by ring
  exact ⟨hC₁_nn, hC₁_lt, hC₂_lt, hC₃_lt, hSubY, hSubZ, hSubStep⟩

private lemma newtonTraub_affine_fifth_order {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : X → Y} {xStar x₀ : X} {δ c m c₀ m₀ : ℝ}
    (hc : 0 ≤ c) (hm : 0 ≤ m) (hcm : 0 < c + m) (hc₀ : 0 ≤ c₀) (hm₀ : 0 ≤ m₀) (hRoot : G xStar = 0)
    (hDiff : ∀ u ∈ Metric.ball xStar δ, DifferentiableAt ℝ G u)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hRay : IsRayAverageLipschitz G xStar δ (fun u ↦ c + m * u))
    (hCross : IsCrossRayAverageLipschitz G xStar δ (fun u ↦ c + m * u))
    (hCenter : IsAverageCenterLipschitz G xStar δ (fun u ↦ c₀ + m₀ * u))
    (hRadius : crossRayIntegral (fun u ↦ c + m * u) δ δ +
        (∫ u in (0 : ℝ)..(2 * δ), (c₀ + m₀ * u)) ≤ 1)
    (hx₀ : x₀ ∈ Metric.ball xStar δ) :
    (∃ E : ℝ, 0 ≤ E ∧ E < 1 ∧
      ∀ t : ℕ, radialDist xStar (newtonTraubIter G x₀ t) ≤
        E ^ (5 ^ t - 1) * radialDist xStar x₀) ∧
      Tendsto (newtonTraubIter G x₀) atTop (nhds xStar) := by
  obtain ⟨hC₁_nn, hC₁_lt, _, _, hSubY, _, _⟩ :=
    newtonTraub_affine_substeps hc hm hcm hc₀ hm₀ hRoot hDiff hCont hInv
      hRay hCross hCenter hRadius hx₀
  set rx₀ := radialDist xStar x₀
  set C₁ := rx₀ * (c + (4 / 3) * m * rx₀) / (1 - (2 * c₀ * rx₀ + 2 * m₀ * rx₀ ^ 2))
  set D₂ := crossRayIntegral (fun u ↦ c + m * u) rx₀ rx₀ /
              (1 - (2 * c₀ * rx₀ + 2 * m₀ * rx₀ ^ 2))
  have hrx₀_nn : 0 ≤ rx₀ := radialDist_nonneg _ _
  obtain ⟨hden_x₀, _, _, _, _, _, _, _, _, _⟩ :=
    newtonTraub_affine_one_step hc hm hcm hc₀ hm₀ hRoot hDiff hCont hInv
      hRay hCross hCenter hRadius hx₀
  have hbud₀ := affine_budget_strict_lt_one hc hm hcm hc₀ hm₀ hrx₀_nn
    (mem_ball_iff_radialDist_lt.mp hx₀) hRadius
  have hD₂_nn : 0 ≤ D₂ := div_nonneg (by rw [crossRayIntegral_affine]; positivity) hden_x₀.le
  have hD₂_lt : D₂ < 1 := (div_lt_one hden_x₀).mpr (by linarith)
  let E : ℝ := Real.sqrt (C₁ * D₂)
  have hE_nn : 0 ≤ E := Real.sqrt_nonneg _
  have hE_lt : E < 1 := by
    calc E = Real.sqrt (C₁ * D₂) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (mul_nonneg hC₁_nn hD₂_nn) (by nlinarith)
      _ = 1 := Real.sqrt_one
  have hE4 : E ^ 4 = C₁ ^ 2 * D₂ ^ 2 := by
    have hsq : E ^ 2 = C₁ * D₂ := Real.sq_sqrt (mul_nonneg hC₁_nn hD₂_nn)
    calc E ^ 4 = (E ^ 2) ^ 2 := by ring
      _ = C₁ ^ 2 * D₂ ^ 2 := by rw [hsq]; ring
  have hFifth : ∀ t : ℕ, radialDist xStar (newtonTraubIter G x₀ t) ≤ E ^ (5 ^ t - 1) * rx₀ := by
    intro t
    by_cases hx₀_eq : x₀ = xStar
    · rw [hx₀_eq, newtonTraubIter_of_root hRoot, radialDist_self]
      exact mul_nonneg (pow_nonneg hE_nn _) hrx₀_nn
    · have hrx₀_pos : 0 < rx₀ := radialDist_pos_iff.mpr hx₀_eq
      induction t with
      | zero => rw [newtonTraubIter_zero]; simp only [pow_zero, tsub_self, one_mul]; exact le_rfl
      | succ t ih =>
        obtain ⟨hmem_t, hrxt_le, _, _⟩ := newtonTraub_affine_traj hc hm hcm hc₀ hm₀
          hRoot hDiff hCont hInv hRay hCross hCenter hRadius hx₀ t
        obtain ⟨_, _, _, hrz_t, hrx'_t, _, hrz_le_ry_t, hry_le_rx_t, _, _⟩ :=
          newtonTraub_affine_one_step hc hm hcm hc₀ hm₀
            hRoot hDiff hCont hInv hRay hCross hCenter hRadius hmem_t
        set rxt := radialDist xStar (newtonTraubIter G x₀ t)
        set ryt := radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t))
        set rzt := radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t))
        have hryt_le : ryt ≤ rx₀ := hry_le_rx_t.trans hrxt_le
        have hrzt_le : rzt ≤ rx₀ := hrz_le_ry_t.trans hryt_le
        have hrat_z := crossRay_ratio_le hc hm hc₀ hm₀ (radialDist_nonneg _ _) hrxt_le
          (radialDist_nonneg _ _) hryt_le hry_le_rx_t hrx₀_pos le_rfl hden_x₀
        have hrat_x := crossRay_ratio_le hc hm hc₀ hm₀ (radialDist_nonneg _ _) hryt_le
          (radialDist_nonneg _ _) hrzt_le hrz_le_ry_t hrx₀_pos le_rfl hden_x₀
        have hz_cub : rzt ≤ (C₁ * D₂ / rx₀ ^ 2) * rxt ^ 3 :=
          ((hrz_t.trans (mul_le_mul_of_nonneg_right hrat_z (radialDist_nonneg _ _))).trans
            (mul_le_mul_of_nonneg_left (hSubY hx₀_eq t)
              (mul_nonneg (div_nonneg hD₂_nn hrx₀_pos.le) (radialDist_nonneg _ _)))).trans_eq
            (by ring)
        have hstep5 : radialDist xStar (newtonTraubIter G x₀ (t + 1)) ≤
            (E ^ 4 / rx₀ ^ 4) * rxt ^ 5 := by
          rw [newtonTraubIter_succ, hE4]
          calc
            radialDist xStar (newtonTraubStep G (newtonTraubIter G x₀ t))
              ≤ (D₂ / rx₀) * (ryt * rzt) := by
                have := hrx'_t.trans (mul_le_mul_of_nonneg_right hrat_x (radialDist_nonneg _ _))
                linarith
            _ ≤ (D₂ / rx₀) * (((C₁ / rx₀) * rxt ^ 2) * ((C₁ * D₂ / rx₀ ^ 2) * rxt ^ 3)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (hSubY hx₀_eq t) hz_cub
                  (radialDist_nonneg _ _) (mul_nonneg (div_nonneg hC₁_nn hrx₀_nn) (sq_nonneg _)))
                  (div_nonneg hD₂_nn hrx₀_pos.le)
            _ = (C₁ ^ 2 * D₂ ^ 2 / rx₀ ^ 4) * rxt ^ 5 := by ring
        have h5_pos : 1 ≤ 5 ^ t := Nat.one_le_pow t 5 (by norm_num)
        have hexp : 4 + 5 * (5 ^ t - 1) = 5 ^ (t + 1) - 1 := by
          have : 5 ^ (t + 1) = 5 * 5 ^ t := by ring
          omega
        refine (hstep5.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (radialDist_nonneg _ _) ih 5) (by positivity))).trans_eq ?_
        rw [mul_pow, ← pow_mul, ← hexp]; field_simp [hrx₀_pos.ne']; ring
  refine ⟨⟨E, hE_nn, hE_lt, hFifth⟩, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hUpper : Tendsto (fun k : ℕ ↦ E ^ k * rx₀) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hE_nn hE_lt).mul_const rx₀
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hUpper
  rw [← radialDist_def]
  have hk_le : k ≤ 5 ^ (k + 1) - 1 := by
    have hk5 : k + 1 ≤ 5 ^ (k + 1) := by
      induction k with
      | zero => norm_num
      | succ m _ =>
        have h1 : 1 ≤ 5 ^ (m + 1) := Nat.one_le_pow (m + 1) 5 (by norm_num)
        have hpow : 5 ^ (m + 2) = 5 * 5 ^ (m + 1) := by ring
        omega
    omega
  exact (hFifth (k + 1)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hE_nn hE_lt.le hk_le) hrx₀_nn)

private lemma newtonTraub_finite_step_of_substep_root {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y} {xStar x₀ : X} (hRoot : G xStar = 0)
    (hDeg : newtonTraubY G x₀ = xStar ∨ newtonTraubZ G x₀ = xStar) :
    ∀ t : ℕ, 1 ≤ t → newtonTraubIter G x₀ t = xStar := by
  intro t ht_pos
  have hx1_eq : newtonTraubIter G x₀ 1 = xStar := by
    rw [newtonTraubIter_succ, newtonTraubIter_zero]
    exact newtonTraubStep_eq_of_newtonTraubZ_eq_root hRoot
      (hDeg.elim (newtonTraubZ_eq_of_newtonTraubY_eq_root hRoot) id)
  exact newtonTraubIter_eq_root_of_ge hRoot hx1_eq ht_pos

/-- Repaired constant-Lipschitz local convergence theorem for the three-step fifth-order
Newton–Traub scheme under `IsPairwiseLipschitz` and `IsCenterLipschitz`: within the sharp
three-step convergence ball of radius $\delta = \frac{1}{2\kappa_0 + 3\kappa}$, the constants
$C_1$, $C_{2,\mathrm{rep}}$, and $C_{3,\mathrm{rep}}$ are strictly less than $1$, hitting $x^*$
at $y_0$ or $z_0$ yields exact convergence in one step, the guarded quadratic/cubic/quintic
substep bounds hold whenever the corresponding denominators are nonzero, a genuine contracting
fifth-order bound $\rho(x_t) \le E^{5^t - 1} \rho(x_0)$ holds with $0 \le E < 1$, and
`newtonTraubIter G x₀` converges to $x^*$ for every $x_0 \in B(x^*, \delta)$. -/
theorem corollary_4_1_repaired {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : X → Y} {xStar : X} {δ κ κ₀ : ℝ}
    (hκ : 0 < κ) (hκ₀ : 0 ≤ κ₀) (hδ : δ = 1 / (2 * κ₀ + 3 * κ)) (hRoot : G xStar = 0)
    (hDiff : ∀ x ∈ Metric.ball xStar δ, DifferentiableAt ℝ G x)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hLip : IsPairwiseLipschitz G xStar δ κ)
    (hCenter : IsCenterLipschitz G xStar δ κ₀) :
    0 < δ ∧
      crossRayIntegral (fun _ ↦ κ) δ δ + (∫ _ in (0 : ℝ)..(2 * δ), κ₀) = 1 ∧
      ∀ x₀ ∈ Metric.ball xStar δ,
        let rx₀ := radialDist xStar x₀
        let y₀ := newtonTraubY G x₀
        let ry₀ := radialDist xStar y₀
        let z₀ := newtonTraubZ G x₀
        let rz₀ := radialDist xStar z₀
        let C₁ := κ * rx₀ / (1 - 2 * κ₀ * rx₀)
        let C₂_rep := κ * (2 * rx₀ + ry₀) / (1 - 2 * κ₀ * rx₀)
        let C₃_rep := κ * (2 * ry₀ + rz₀) / (1 - 2 * κ₀ * ry₀)
        C₁ < 1 ∧ C₂_rep < 1 ∧ C₃_rep < 1 ∧
          (∀ t : ℕ, newtonTraubIter G x₀ t ∈ Metric.ball xStar δ) ∧
          (y₀ = xStar ∨ z₀ = xStar →
            ∀ t : ℕ, 1 ≤ t → newtonTraubIter G x₀ t = xStar) ∧
          (x₀ ≠ xStar → ∀ t : ℕ,
            radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t)) ≤
              (C₁ / rx₀) * radialDist xStar (newtonTraubIter G x₀ t) ^ 2) ∧
          (x₀ ≠ xStar → y₀ ≠ xStar → ∀ t : ℕ,
            radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t)) ≤
              (C₁ * C₂_rep / (rx₀ * ry₀)) * radialDist xStar (newtonTraubIter G x₀ t) ^ 3) ∧
          (x₀ ≠ xStar → y₀ ≠ xStar → z₀ ≠ xStar → ∀ t : ℕ,
            radialDist xStar (newtonTraubIter G x₀ (t + 1)) ≤
              (C₁ ^ 2 * C₂_rep * C₃_rep / (rx₀ ^ 2 * ry₀ * rz₀)) *
                radialDist xStar (newtonTraubIter G x₀ t) ^ 5) ∧
          (∃ E : ℝ, 0 ≤ E ∧ E < 1 ∧
            ∀ t : ℕ, radialDist xStar (newtonTraubIter G x₀ t) ≤ E ^ (5 ^ t - 1) * rx₀) ∧
          Tendsto (newtonTraubIter G x₀) atTop (nhds xStar) := by
  have hden_pos : 0 < 2 * κ₀ + 3 * κ := by positivity
  have hδ_pos : 0 < δ := by rw [hδ]; positivity
  have hEval : crossRayIntegral (fun _ ↦ κ) δ δ + (∫ _ in (0 : ℝ)..(2 * δ), κ₀) = 1 := by
    rw [crossRayIntegral_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, hδ]
    field_simp [hden_pos.ne']; ring
  refine ⟨hδ_pos, hEval, fun x₀ hx₀ ↦ ?_⟩
  have hRay' : IsRayAverageLipschitz G xStar δ (fun u ↦ κ + 0 * u) := by
    simpa using hLip.isRayAverageLipschitz
  have hCross' : IsCrossRayAverageLipschitz G xStar δ (fun u ↦ κ + 0 * u) := by
    simpa using hLip.isCrossRayAverageLipschitz hκ.le
  have hCenter' : IsAverageCenterLipschitz G xStar δ (fun u ↦ κ₀ + 0 * u) := by
    simpa using hCenter.isAverageCenterLipschitz
  have hRad' :
      crossRayIntegral (fun u ↦ κ + 0 * u) δ δ + (∫ u in (0 : ℝ)..(2 * δ), (κ₀ + 0 * u)) ≤ 1 := by
    simpa using hEval.le
  have hSub := newtonTraub_affine_substeps hκ.le le_rfl (by linarith) hκ₀ le_rfl
    hRoot hDiff hCont hInv hRay' hCross' hCenter' hRad' hx₀
  obtain ⟨hE, hT⟩ := newtonTraub_affine_fifth_order hκ.le le_rfl (by linarith) hκ₀ le_rfl
    hRoot hDiff hCont hInv hRay' hCross' hCenter' hRad' hx₀
  have hMem : ∀ t : ℕ, newtonTraubIter G x₀ t ∈ Metric.ball xStar δ := fun t ↦
    (newtonTraub_affine_traj hκ.le le_rfl (by linarith) hκ₀ le_rfl
      hRoot hDiff hCont hInv hRay' hCross' hCenter' hRad' hx₀ t).1
  dsimp only at hSub ⊢
  simp only [crossRayIntegral_affine] at hSub
  simp only [mul_zero, zero_mul, add_zero] at hSub
  have hmul : radialDist xStar x₀ * κ = κ * radialDist xStar x₀ := mul_comm _ _
  rw [hmul] at hSub
  rcases hSub with ⟨_, h1, h2, h3, hY, hZ, hS⟩
  exact ⟨h1, h2, h3, hMem, newtonTraub_finite_step_of_substep_root hRoot, hY, hZ, hS, hE, hT⟩

/-- Repaired affine-Lipschitz local convergence theorem for the three-step fifth-order
Newton–Traub scheme under $\kappa(u) = \gamma + \kappa u$ and $\kappa_0(u) = \gamma + \kappa_0 u$
($\gamma \ge 0$, $\kappa > 0$, $\kappa_0 \ge 0$): setting
$\delta = \frac{-5\gamma + \sqrt{25\gamma^2 + (56/3)\kappa + 8\kappa_0}}{(28/3)\kappa + 4\kappa_0}$
solves $5\gamma\delta + \left(\frac{14}{3}\kappa + 2\kappa_0\right)\delta^2 = 1$ uniquely on
$(0, \infty)$, gives exact one-step convergence when $y_0 = x^*$ or $z_0 = x^*$, guarded substep
bounds, and contracting fifth-order convergence to $x^*$ for every $x_0 \in B(x^*, \delta)$. -/
theorem corollary_4_3_repaired {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : X → Y} {xStar : X} {δ γ κ κ₀ : ℝ}
    (hγ : 0 ≤ γ) (hκ : 0 < κ) (hκ₀ : 0 ≤ κ₀)
    (hδ : δ = (-5 * γ + Real.sqrt (25 * γ ^ 2 + (56 / 3) * κ + 8 * κ₀)) /
                ((28 / 3) * κ + 4 * κ₀))
    (hRoot : G xStar = 0)
    (hDiff : ∀ x ∈ Metric.ball xStar δ, DifferentiableAt ℝ G x)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hRay : IsRayAverageLipschitz G xStar δ (fun u ↦ γ + κ * u))
    (hCross : IsCrossRayAverageLipschitz G xStar δ (fun u ↦ γ + κ * u))
    (hCenter : IsAverageCenterLipschitz G xStar δ (fun u ↦ γ + κ₀ * u)) :
    0 < δ ∧
      crossRayIntegral (fun u ↦ γ + κ * u) δ δ +
          (∫ u in (0 : ℝ)..(2 * δ), (γ + κ₀ * u)) = 1 ∧
      ∀ x₀ ∈ Metric.ball xStar δ,
        let rx₀ := radialDist xStar x₀
        let y₀ := newtonTraubY G x₀
        let ry₀ := radialDist xStar y₀
        let z₀ := newtonTraubZ G x₀
        let rz₀ := radialDist xStar z₀
        let C₁ := rx₀ * (γ + (4 / 3) * κ * rx₀) / (1 - 2 * γ * rx₀ - 2 * κ₀ * rx₀ ^ 2)
        let C₂_rep :=
          (γ * (2 * rx₀ + ry₀) + κ * (2 * rx₀ ^ 2 + 2 * rx₀ * ry₀ + (2 / 3) * ry₀ ^ 2)) /
            (1 - 2 * γ * rx₀ - 2 * κ₀ * rx₀ ^ 2)
        let C₃_rep :=
          (γ * (2 * ry₀ + rz₀) + κ * (2 * ry₀ ^ 2 + 2 * ry₀ * rz₀ + (2 / 3) * rz₀ ^ 2)) /
            (1 - 2 * γ * ry₀ - 2 * κ₀ * ry₀ ^ 2)
        C₁ < 1 ∧ C₂_rep < 1 ∧ C₃_rep < 1 ∧
          (∀ t : ℕ, newtonTraubIter G x₀ t ∈ Metric.ball xStar δ) ∧
          (y₀ = xStar ∨ z₀ = xStar →
            ∀ t : ℕ, 1 ≤ t → newtonTraubIter G x₀ t = xStar) ∧
          (x₀ ≠ xStar → ∀ t : ℕ,
            radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t)) ≤
              (C₁ / rx₀) * radialDist xStar (newtonTraubIter G x₀ t) ^ 2) ∧
          (x₀ ≠ xStar → y₀ ≠ xStar → ∀ t : ℕ,
            radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t)) ≤
              (C₁ * C₂_rep / (rx₀ * ry₀)) * radialDist xStar (newtonTraubIter G x₀ t) ^ 3) ∧
          (x₀ ≠ xStar → y₀ ≠ xStar → z₀ ≠ xStar → ∀ t : ℕ,
            radialDist xStar (newtonTraubIter G x₀ (t + 1)) ≤
              (C₁ ^ 2 * C₂_rep * C₃_rep / (rx₀ ^ 2 * ry₀ * rz₀)) *
                radialDist xStar (newtonTraubIter G x₀ t) ^ 5) ∧
          (∃ E : ℝ, 0 ≤ E ∧ E < 1 ∧
            ∀ t : ℕ, radialDist xStar (newtonTraubIter G x₀ t) ≤ E ^ (5 ^ t - 1) * rx₀) ∧
          Tendsto (newtonTraubIter G x₀) atTop (nhds xStar) := by
  have hden_pos : 0 < (28 / 3) * κ + 4 * κ₀ := by positivity
  have hdisc_gt : (5 * γ) ^ 2 < 25 * γ ^ 2 + (56 / 3) * κ + 8 * κ₀ := by nlinarith
  have hsqrt_gt : 5 * γ < Real.sqrt (25 * γ ^ 2 + (56 / 3) * κ + 8 * κ₀) :=
    (le_abs_self _).trans_lt ((Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg _)
      hdisc_gt)
  have hδ_pos : 0 < δ := by rw [hδ]; exact div_pos (by linarith) hden_pos
  have hsq : Real.sqrt (25 * γ ^ 2 + (56 / 3) * κ + 8 * κ₀) ^ 2 =
      25 * γ ^ 2 + (56 / 3) * κ + 8 * κ₀ := Real.sq_sqrt (by positivity)
  have hEval : crossRayIntegral (fun u ↦ γ + κ * u) δ δ +
      (∫ u in (0 : ℝ)..(2 * δ), (γ + κ₀ * u)) = 1 := by
    rw [crossRayIntegral_affine, integral_affine_center, hδ]
    set S := Real.sqrt (25 * γ ^ 2 + (56 / 3) * κ + 8 * κ₀)
    field_simp [hden_pos.ne']; nlinarith [hsq]
  refine ⟨hδ_pos, hEval, fun x₀ hx₀ ↦ ?_⟩
  have hSub := newtonTraub_affine_substeps hγ hκ.le (by linarith) hγ hκ₀
    hRoot hDiff hCont hInv hRay hCross hCenter hEval.le hx₀
  obtain ⟨hE, hT⟩ := newtonTraub_affine_fifth_order hγ hκ.le (by linarith) hγ hκ₀
    hRoot hDiff hCont hInv hRay hCross hCenter hEval.le hx₀
  have hMem : ∀ t : ℕ, newtonTraubIter G x₀ t ∈ Metric.ball xStar δ := fun t ↦
    (newtonTraub_affine_traj hγ hκ.le (by linarith) hγ hκ₀
      hRoot hDiff hCont hInv hRay hCross hCenter hEval.le hx₀ t).1
  dsimp only at hSub ⊢
  simp only [crossRayIntegral_affine, sub_add_eq_sub_sub] at hSub
  rcases hSub with ⟨_, h1, h2, h3, hY, hZ, hS⟩
  exact ⟨h1, h2, h3, hMem, newtonTraub_finite_step_of_substep_root hRoot, hY, hZ, hS, hE, hT⟩

end RepairedConvergenceCorollaries

end Papers.arxiv_2203_00240
