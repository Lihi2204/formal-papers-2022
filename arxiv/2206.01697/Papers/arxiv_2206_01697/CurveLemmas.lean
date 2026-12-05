module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Dmitrishin, Daniel Gray, Alexander
   Stokolos, "Koebe's theorem for trinomials with fold symmetry", arXiv:2206.01697v1,
   https://arxiv.org/abs/2206.01697. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Parametric Curve Lemmas for Fold-Symmetric Univalent Trinomials

Analytic calculus, positivity, limit, monotonicity, and algebraic curve identities for the
boundary component $\Gamma_3^+$ of the univalence domain $U_T$ of $T$-fold symmetric real
trinomials $z + a z^{1+T} + b z^{1+2T}$ with $\alpha = 1 / (1 + T) \in (0, 1 / 2]$.

## Main declarations

- `curveG`, `curveG_def`, `curveG_pos_Ioo`, `curveG_pos`: auxiliary cosine combination
  $G(\alpha, t)$ and its positivity on $(0, \pi / (2 - \alpha))$.
- `hasDerivAt_curveW`, `hasDerivAt_curveV`, `hasDerivAt_curveU`, `curveW_pos`, `curveV_pos`,
  `curveU_pos`, `curveU_deriv_mul_curveW_sub`, `curveV_deriv_mul_curveW_sub`,
  `hasDerivAt_curveU_div_curveW`, `hasDerivAt_curveV_div_curveW`,
  `curveU_div_curveW_deriv_ne_alphaSq_at_pi_div_three`: quotient-rule calculus for
  $A = U / W$ and $B = V / W$ and counterexample to the printed $\alpha^2$ factor.
- `sin_div_sin_strictMonoOn`, `slope_ratio_curveB_div_curveA_eq`,
  `slope_curveB_div_curveA_strictMonoOn`, `tendsto_curveU_div_curveW_nhdsGT_zero`,
  `tendsto_curveV_div_curveW_nhdsGT_zero`, `continuousOn_curveACont`, `continuousOn_curveBCont`,
  `strictMonoOn_curveACont`, `strictMonoOn_curveBCont`, `curveU_div_curveW_pi_div_two`,
  `curveV_div_curveW_pi_div_two`, `curveU_div_curveW_tStar`, `curveV_div_curveW_tStar`,
  `neg_curveACont_add_curveBCont_strictAntiOn`, `neg_curveACont_add_curveBCont_strictMonoOn`,
  `neg_curveACont_add_curveBCont_unique_min`: convexity, limits, and main-direction minimum.
- `curveU_div_curveW_mul_sin_sub_curveV_div_curveW_mul_sin`,
  `curveACont_mul_one_add_curveBCont_div_curveBCont_strictAntiOn`, `curveMu_strictAntiOn`,
  `curveBCont_div_curveACont_strictMonoOn`, `two_sqrt_two_mul_curveBCont_le_curveACont`,
  `two_sqrt_two_mul_curveBCont_lt_curveACont`, `pos_sq_sub_eight_sq_add_mul`,
  `hasDerivAt_phiSpecial_b`, `phiSpecial_strictMonoOn_b`: `μ(t)` monotonicity,
  $2 \sqrt{2} B(t) \le A(t)$, and $\partial \Phi / \partial b > 0$.
- `curveACont_sq_add_four_sub_half_sq_of_alpha_half`, `phiSpecial_eq_of_ellipse`,
  `strictMonoOn_mul_one_sub_sq`, `curveACont_add_curveBCont_sq_of_alpha_third`,
  `phiSpecial_eq_of_alpha_third_curve`, `strictMonoOn_alpha_third_phiSpecial`: algebraic curves
  and special-direction monotonicity for $T = 1$ ($\alpha = 1 / 2$) and $T = 2$ ($\alpha = 1 / 3$).

## Source correspondence

- Section 2 (`T = 1, 2` curves and endpoints at `0`, `π / (3 - α)`, `π / 2`), Section 3.4
  (`-A(t) + B(t)` minimum), Section 3.5.3 (`T = 1, 2` and `∂Φ/∂b > 0`), Appendix Lemmas 5.1,
  5.3, and 5.5.

## Formalization Notes

- Appendix Lemma 5.1: prints an extraneous $\alpha^2$ in the denominator of
  $A'(t)$ and $B'(t)$; refuted at $\alpha = 1 / 2$, $t = \pi / 3$ in
  `curveU_div_curveW_deriv_ne_alphaSq_at_pi_div_three`.
-/

public section

noncomputable section

open Filter Set

open scoped Topology

namespace Papers.arxiv_2206_01697

/-- Auxiliary cosine combination `G(α, t)` appearing in the derivatives of `A(t)` and `B(t)` along
the boundary curve `Γ₃⁺`. -/
@[expose] def curveG (α t : ℝ) : ℝ :=
  (1 + α) * Real.cos ((3 - 2 * α) * t) + (3 - α) * Real.cos ((1 - 2 * α) * t) -
    (1 - α) ^ 2 * Real.cos (3 * t) - (1 + α) * (3 - α) * Real.cos t

theorem curveG_def (α t : ℝ) :
    curveG α t =
      (1 + α) * Real.cos ((3 - 2 * α) * t) + (3 - α) * Real.cos ((1 - 2 * α) * t) -
        (1 - α) ^ 2 * Real.cos (3 * t) - (1 + α) * (3 - α) * Real.cos t :=
  rfl

private abbrev cU (α t : ℝ) : ℝ :=
  2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)

private abbrev cV (α t : ℝ) : ℝ :=
  (1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)

private abbrev cW (α t : ℝ) : ℝ :=
  (3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t)

private abbrev cA (α t : ℝ) : ℝ :=
  if t = 0 then 4 * α / (3 - α) else cU α t / cW α t

private abbrev cB (α t : ℝ) : ℝ :=
  if t = 0 then (4 * α / (3 - α) - α) / (2 - α) else cV α t / cW α t

private lemma hasDerivAt_sin_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (c * s)) (c * Real.cos (c * t)) t := by
  have h : HasDerivAt (fun s ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
  have h2 := (Real.hasDerivAt_sin (c * t)).comp t h
  change HasDerivAt (fun s ↦ Real.sin (c * s)) (Real.cos (c * t) * c) t at h2
  rwa [mul_comm] at h2

private lemma hasDerivAt_cos_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (c * s)) (-(c * Real.sin (c * t))) t := by
  have h : HasDerivAt (fun s ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
  have h2 := (Real.hasDerivAt_cos (c * t)).comp t h
  change HasDerivAt (fun s ↦ Real.cos (c * s)) (-Real.sin (c * t) * c) t at h2
  rwa [neg_mul, mul_comm] at h2

private lemma two_mul_sin_mul_sin (x y : ℝ) :
    2 * Real.sin x * Real.sin y = Real.cos (x - y) - Real.cos (x + y) := by
  rw [Real.cos_sub, Real.cos_add]; ring

private lemma cos_sub_cos_eq (x y : ℝ) :
    Real.cos x - Real.cos y = 2 * Real.sin ((x + y) / 2) * Real.sin ((y - x) / 2) := by
  have h := two_mul_sin_mul_sin ((x + y) / 2) ((y - x) / 2)
  rw [show (x + y) / 2 - (y - x) / 2 = x by ring,
    show (x + y) / 2 + (y - x) / 2 = y by ring] at h
  linarith

/-! ### Derivatives and positivity of `U`, `V`, `W` -/

/-- Exact derivative formula for
`W(α, t) = (3 - α) * sin((1 - α) * t) - (1 - α) * sin((3 - α) * t)`. -/
theorem hasDerivAt_curveW (α t : ℝ) :
    HasDerivAt (fun s ↦ (3 - α) * Real.sin ((1 - α) * s) - (1 - α) * Real.sin ((3 - α) * s))
      (2 * (3 - α) * (1 - α) * Real.sin ((2 - α) * t) * Real.sin t) t := by
  have h := ((hasDerivAt_sin_mul (1 - α) t).const_mul (3 - α)).fun_sub
    ((hasDerivAt_sin_mul (3 - α) t).const_mul (1 - α))
  have hc := cos_sub_cos_eq ((1 - α) * t) ((3 - α) * t)
  rw [show ((1 - α) * t + (3 - α) * t) / 2 = (2 - α) * t by ring,
    show ((3 - α) * t - (1 - α) * t) / 2 = t by ring] at hc
  convert h using 1
  rw [show 2 * (3 - α) * (1 - α) * Real.sin ((2 - α) * t) * Real.sin t =
      (3 - α) * (1 - α) * (2 * Real.sin ((2 - α) * t) * Real.sin t) by ring, ← hc]
  ring

/-- Exact derivative formula for
`V(α, t) = (1 + α) * sin((1 - α) * t) - (1 - α) * sin((1 + α) * t)`. -/
theorem hasDerivAt_curveV (α t : ℝ) :
    HasDerivAt (fun s ↦ (1 + α) * Real.sin ((1 - α) * s) - (1 - α) * Real.sin ((1 + α) * s))
      (2 * (1 - α ^ 2) * Real.sin t * Real.sin (α * t)) t := by
  have h := ((hasDerivAt_sin_mul (1 - α) t).const_mul (1 + α)).fun_sub
    ((hasDerivAt_sin_mul (1 + α) t).const_mul (1 - α))
  have hc := cos_sub_cos_eq ((1 - α) * t) ((1 + α) * t)
  rw [show ((1 - α) * t + (1 + α) * t) / 2 = t by ring,
    show ((1 + α) * t - (1 - α) * t) / 2 = α * t by ring] at hc
  convert h using 1
  rw [show 2 * (1 - α ^ 2) * Real.sin t * Real.sin (α * t) =
      (1 - α ^ 2) * (2 * Real.sin t * Real.sin (α * t)) by ring, ← hc]
  ring

/-- Exact derivative formula for
`U(α, t) = 2 * sin(2 * (1 - α) * t) - 2 * (1 - α) * sin(2 * t)`. -/
theorem hasDerivAt_curveU (α t : ℝ) :
    HasDerivAt (fun s ↦ 2 * Real.sin (2 * (1 - α) * s) - 2 * (1 - α) * Real.sin (2 * s))
      (8 * (1 - α) * Real.sin ((2 - α) * t) * Real.sin (α * t)) t := by
  have h := ((hasDerivAt_sin_mul (2 * (1 - α)) t).const_mul 2).fun_sub
    ((hasDerivAt_sin_mul 2 t).const_mul (2 * (1 - α)))
  have hc := cos_sub_cos_eq (2 * (1 - α) * t) (2 * t)
  rw [show (2 * (1 - α) * t + 2 * t) / 2 = (2 - α) * t by ring,
    show (2 * t - 2 * (1 - α) * t) / 2 = α * t by ring] at hc
  convert h using 1
  rw [show 8 * (1 - α) * Real.sin ((2 - α) * t) * Real.sin (α * t) =
      4 * (1 - α) * (2 * Real.sin ((2 - α) * t) * Real.sin (α * t)) by ring, ← hc]
  ring

private lemma curveW_at_pi {α : ℝ} : cW α Real.pi = 2 * Real.sin (α * Real.pi) := by
  rw [cW, show (1 - α) * Real.pi = Real.pi - α * Real.pi by ring,
    show (3 - α) * Real.pi = (Real.pi - α * Real.pi) + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.sin_pi_sub]; ring

private lemma curveW_strictMonoOn {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictMonoOn (cW α) (Set.Icc 0 (Real.pi / (2 - α))) := by
  have h2α : 0 < 2 - α := by linarith [hα.1, hα.2]
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / (2 - α)))
    (by unfold cW; fun_prop) fun s hs ↦ ?_
  rw [interior_Icc] at hs; rw [(hasDerivAt_curveW α s).deriv]
  have hsin1 : 0 < Real.sin ((2 - α) * s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos h2α hs.1) ((lt_div_iff₀' h2α).mp hs.2)
  have hsin2 : 0 < Real.sin s :=
    Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans (div_lt_self Real.pi_pos (by linarith [hα.2])))
  have h3α : 0 < 3 - α := by linarith [hα.2]
  have h1α : 0 < 1 - α := by linarith [hα.2]
  positivity

private lemma curveW_strictAntiOn {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictAntiOn (cW α) (Set.Icc (Real.pi / (2 - α)) Real.pi) := by
  have h2α : 0 < 2 - α := by linarith [hα.1, hα.2]
  refine strictAntiOn_of_deriv_neg (convex_Icc (Real.pi / (2 - α)) Real.pi)
    (by unfold cW; fun_prop) fun s hs ↦ ?_
  rw [interior_Icc] at hs; rw [(hasDerivAt_curveW α s).deriv]
  have hlt1 : Real.pi < (2 - α) * s := (div_lt_iff₀' h2α).mp hs.1
  have hlt2 : (2 - α) * s < 2 * Real.pi := by
    have : (2 - α) * s < 2 * s :=
      mul_lt_mul_of_pos_right (by linarith [hα.1]) (lt_trans (div_pos Real.pi_pos h2α) hs.1)
    linarith [hs.2]
  have hsin1 : Real.sin ((2 - α) * s) < 0 := by
    have hp := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt1) (by linarith)
    rw [Real.sin_sub_pi] at hp; linarith
  have hsin2 : 0 < Real.sin s :=
    Real.sin_pos_of_pos_of_lt_pi (lt_trans (div_pos Real.pi_pos h2α) hs.1) hs.2
  have h3α : 0 < 3 - α := by linarith [hα.2]
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have hmul : 0 < 2 * (3 - α) * (1 - α) * Real.sin s := by positivity
  nlinarith

/-- Positivity of `W(α, t)` for all `α ∈ (0, 1)` and `t ∈ (0, π]`. -/
theorem curveW_pos {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioc 0 Real.pi) :
    0 < (3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t) := by
  change 0 < cW α t
  have h2α : 0 < 2 - α := by linarith [hα.1, hα.2]
  have hp_pos : 0 < Real.pi / (2 - α) := div_pos Real.pi_pos h2α
  have hp_lt : Real.pi / (2 - α) < Real.pi := div_lt_self Real.pi_pos (by linarith [hα.2])
  rcases le_or_gt t (Real.pi / (2 - α)) with hle | hgt
  · rw [← show cW α 0 = 0 by simp [cW]]
    exact (curveW_strictMonoOn hα) ⟨le_rfl, hp_pos.le⟩ ⟨ht.1.le, hle⟩ ht.1
  · have hpi : 0 < cW α Real.pi := by
      rw [curveW_at_pi]
      exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hα.1 Real.pi_pos)
        (mul_lt_of_lt_one_left Real.pi_pos hα.2))
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hpi
    · exact hpi.trans ((curveW_strictAntiOn hα) ⟨hgt.le, ht.2⟩ ⟨hp_lt.le, le_rfl⟩ hlt)

/-- Positivity of `V(α, t)` for all `α ∈ (0, 1)` and `t ∈ (0, π]`. -/
theorem curveV_pos {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioc 0 Real.pi) :
    0 < (1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t) := by
  change 0 < cV α t
  have hmono : StrictMonoOn (cV α) (Set.Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) (by unfold cV; fun_prop) fun s hs ↦ ?_
    rw [interior_Icc] at hs; rw [(hasDerivAt_curveV α s).deriv]
    have hs1 : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
    have hs2 : 0 < Real.sin (α * s) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hα.1 hs.1)
      (lt_trans (mul_lt_of_lt_one_left hs.1 hα.2) hs.2)
    have hsq : 0 < 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
    positivity
  rw [← show cV α 0 = 0 by simp [cV]]
  exact hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1

/-- Positivity of `U(α, t)` for all `α ∈ (0, 1)` and `t ∈ (0, π / 2]`. -/
theorem curveU_pos {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioc 0 (Real.pi / 2)) :
    0 < 2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t) := by
  change 0 < cU α t
  let u : ℝ → ℝ := fun s ↦ Real.sin ((1 - α) * s) - (1 - α) * Real.sin s
  have hu_mono : StrictMonoOn u (Set.Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) (by dsimp [u]; fun_prop) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hd : HasDerivAt u ((1 - α) * (Real.cos ((1 - α) * s) - Real.cos s)) s := by
      convert (hasDerivAt_sin_mul (1 - α) s).fun_sub ((Real.hasDerivAt_sin s).const_mul (1 - α))
        using 1; ring
    rw [hd.deriv]
    have h1α : 0 < 1 - α := by linarith [hα.2]
    have hlt : (1 - α) * s < s := mul_lt_of_lt_one_left hs.1 (by linarith [hα.1])
    exact mul_pos h1α (sub_pos.mpr (Real.strictAntiOn_cos
      ⟨mul_nonneg h1α.le hs.1.le, hlt.le.trans hs.2.le⟩ ⟨hs.1.le, hs.2.le⟩ hlt))
  have h2t : 2 * t ∈ Set.Ioc 0 Real.pi := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hupos : 0 < u (2 * t) := by
    rw [← show u 0 = 0 by simp [u]]
    exact hu_mono ⟨le_rfl, Real.pi_pos.le⟩ ⟨h2t.1.le, h2t.2⟩ h2t.1
  calc 0 < 2 * u (2 * t) := mul_pos two_pos hupos
    _ = cU α t := by dsimp [u, cU]; ring_nf

/-! ### Quotient-rule identities, Lemma 5.1 erratum counterexample, and positivity of `curveG` -/

private lemma trig_p1 (α t : ℝ) : 2 * Real.sin (α * t) * Real.sin ((1 - α) * t) =
    Real.cos ((1 - 2 * α) * t) - Real.cos t := by
  rw [two_mul_sin_mul_sin, show α * t - (1 - α) * t = -((1 - 2 * α) * t) by ring,
    Real.cos_neg, show α * t + (1 - α) * t = t by ring]

private lemma trig_p2 (α t : ℝ) : 2 * Real.sin (α * t) * Real.sin ((3 - α) * t) =
    Real.cos ((3 - 2 * α) * t) - Real.cos (3 * t) := by
  rw [two_mul_sin_mul_sin, show α * t - (3 - α) * t = -((3 - 2 * α) * t) by ring,
    Real.cos_neg, show α * t + (3 - α) * t = 3 * t by ring]

/-- Exact algebraic quotient-rule numerator `U'(t) * W(t) - U(t) * W'(t)`. -/
theorem curveU_deriv_mul_curveW_sub (α t : ℝ) :
    (8 * (1 - α) * Real.sin ((2 - α) * t) * Real.sin (α * t)) *
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t)) -
      (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) *
        (2 * (3 - α) * (1 - α) * Real.sin ((2 - α) * t) * Real.sin t) =
      2 * (1 - α) * curveG α t * Real.sin ((2 - α) * t) := by
  have h3 : 2 * Real.sin t * Real.sin (2 * (1 - α) * t) =
      Real.cos ((1 - 2 * α) * t) - Real.cos ((3 - 2 * α) * t) := by
    rw [two_mul_sin_mul_sin, show t - 2 * (1 - α) * t = -((1 - 2 * α) * t) by ring,
      Real.cos_neg, show t + 2 * (1 - α) * t = (3 - 2 * α) * t by ring]
  have h4 : 2 * Real.sin t * Real.sin (2 * t) = Real.cos t - Real.cos (3 * t) := by
    rw [two_mul_sin_mul_sin, show t - 2 * t = -t by ring, Real.cos_neg,
      show t + 2 * t = 3 * t by ring]
  have hlin : 4 * Real.sin (α * t) * cW α t - (3 - α) * Real.sin t * cU α t = curveG α t := by
    rw [show 4 * Real.sin (α * t) * cW α t - (3 - α) * Real.sin t * cU α t =
        2 * (3 - α) * (2 * Real.sin (α * t) * Real.sin ((1 - α) * t)) -
          2 * (1 - α) * (2 * Real.sin (α * t) * Real.sin ((3 - α) * t)) -
          (3 - α) * (2 * Real.sin t * Real.sin (2 * (1 - α) * t)) +
          (3 - α) * (1 - α) * (2 * Real.sin t * Real.sin (2 * t)) by dsimp [cW, cU]; ring,
      trig_p1, trig_p2, h3, h4, curveG_def]; ring
  rw [show (8 * (1 - α) * Real.sin ((2 - α) * t) * Real.sin (α * t)) * cW α t -
      cU α t * (2 * (3 - α) * (1 - α) * Real.sin ((2 - α) * t) * Real.sin t) =
      2 * (1 - α) * (4 * Real.sin (α * t) * cW α t - (3 - α) * Real.sin t * cU α t) *
        Real.sin ((2 - α) * t) by ring, hlin]

/-- Exact algebraic quotient-rule numerator `V'(t) * W(t) - V(t) * W'(t)`. -/
theorem curveV_deriv_mul_curveW_sub (α t : ℝ) :
    (2 * (1 - α ^ 2) * Real.sin t * Real.sin (α * t)) *
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t)) -
      ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) *
        (2 * (3 - α) * (1 - α) * Real.sin ((2 - α) * t) * Real.sin t) =
      2 * (1 - α) * curveG α t * Real.sin t := by
  have h3 : 2 * Real.sin ((2 - α) * t) * Real.sin ((1 - α) * t) =
      Real.cos t - Real.cos ((3 - 2 * α) * t) := by
    rw [two_mul_sin_mul_sin, show (2 - α) * t - (1 - α) * t = t by ring,
      show (2 - α) * t + (1 - α) * t = (3 - 2 * α) * t by ring]
  have h4 : 2 * Real.sin ((2 - α) * t) * Real.sin ((1 + α) * t) =
      Real.cos ((1 - 2 * α) * t) - Real.cos (3 * t) := by
    rw [two_mul_sin_mul_sin, show (2 - α) * t - (1 + α) * t = (1 - 2 * α) * t by ring,
      show (2 - α) * t + (1 + α) * t = 3 * t by ring]
  have hlin : (1 + α) * Real.sin (α * t) * cW α t -
      (3 - α) * Real.sin ((2 - α) * t) * cV α t = curveG α t := by
    rw [show (1 + α) * Real.sin (α * t) * cW α t - (3 - α) * Real.sin ((2 - α) * t) * cV α t =
        (1 + α) * (3 - α) / 2 * (2 * Real.sin (α * t) * Real.sin ((1 - α) * t)) -
          (1 - α ^ 2) / 2 * (2 * Real.sin (α * t) * Real.sin ((3 - α) * t)) -
          (3 - α) * (1 + α) / 2 * (2 * Real.sin ((2 - α) * t) * Real.sin ((1 - α) * t)) +
          (3 - α) * (1 - α) / 2 * (2 * Real.sin ((2 - α) * t) * Real.sin ((1 + α) * t)) by
            dsimp [cW, cV]; ring, trig_p1, trig_p2, h3, h4, curveG_def]; ring
  rw [show (2 * (1 - α ^ 2) * Real.sin t * Real.sin (α * t)) * cW α t -
      cV α t * (2 * (3 - α) * (1 - α) * Real.sin ((2 - α) * t) * Real.sin t) =
      2 * (1 - α) * ((1 + α) * Real.sin (α * t) * cW α t -
        (3 - α) * Real.sin ((2 - α) * t) * cV α t) * Real.sin t by ring, hlin]

/-- Exact derivative of `A(t) = U(t) / W(t)` whenever `W(α, t) ≠ 0`, without the extraneous `α²`
factor printed in the source paper. -/
theorem hasDerivAt_curveU_div_curveW {α t : ℝ}
    (hW : (3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t) ≠ 0) :
    HasDerivAt
      (fun s ↦ (2 * Real.sin (2 * (1 - α) * s) - 2 * (1 - α) * Real.sin (2 * s)) /
        ((3 - α) * Real.sin ((1 - α) * s) - (1 - α) * Real.sin ((3 - α) * s)))
      (2 * (1 - α) * curveG α t /
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t)) ^ 2 *
          Real.sin ((2 - α) * t)) t := by
  convert (hasDerivAt_curveU α t).fun_div (hasDerivAt_curveW α t) hW using 1
  rw [curveU_deriv_mul_curveW_sub]; ring

/-- Exact derivative of `B(t) = V(t) / W(t)` whenever `W(α, t) ≠ 0`, without the extraneous `α²`
factor printed in the source paper. -/
theorem hasDerivAt_curveV_div_curveW {α t : ℝ}
    (hW : (3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t) ≠ 0) :
    HasDerivAt
      (fun s ↦ ((1 + α) * Real.sin ((1 - α) * s) - (1 - α) * Real.sin ((1 + α) * s)) /
        ((3 - α) * Real.sin ((1 - α) * s) - (1 - α) * Real.sin ((3 - α) * s)))
      (2 * (1 - α) * curveG α t /
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t)) ^ 2 *
          Real.sin t) t := by
  convert (hasDerivAt_curveV α t).fun_div (hasDerivAt_curveW α t) hW using 1
  rw [curveV_deriv_mul_curveW_sub]; ring

/-- Counterexample showing that at `α = 1 / 2` (`T = 1`) and `t = π / 3 ∈ (0, π / 2)`, the
derivative `A'(t)` equals `1 / 8` and does not match the formula with `α²` in the denominator. -/
theorem curveU_div_curveW_deriv_ne_alphaSq_at_pi_div_three :
    Real.pi / 3 ∈ Set.Ioo 0 (Real.pi / 2) ∧
      deriv (fun s ↦ (2 * Real.sin (2 * (1 - 1 / 2) * s) - 2 * (1 - 1 / 2) * Real.sin (2 * s)) /
          ((3 - 1 / 2) * Real.sin ((1 - 1 / 2) * s) -
            (1 - 1 / 2) * Real.sin ((3 - 1 / 2) * s))) (Real.pi / 3) ≠
        2 * (1 - 1 / 2) * curveG (1 / 2) (Real.pi / 3) /
          ((1 / 2) ^ 2 * ((3 - 1 / 2) * Real.sin ((1 - 1 / 2) * (Real.pi / 3)) -
            (1 - 1 / 2) * Real.sin ((3 - 1 / 2) * (Real.pi / 3))) ^ 2) *
          Real.sin ((2 - 1 / 2) * (Real.pi / 3)) := by
  refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
  have hWval : (3 - 1 / 2 : ℝ) * Real.sin ((1 - 1 / 2) * (Real.pi / 3)) -
      (1 - 1 / 2) * Real.sin ((3 - 1 / 2) * (Real.pi / 3)) = 1 := by
    rw [show (1 - 1 / 2 : ℝ) * (Real.pi / 3) = Real.pi / 6 by ring,
      show (3 - 1 / 2 : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 6 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_six]; norm_num
  have hGval : curveG (1 / 2) (Real.pi / 3) = 1 / 8 := by
    rw [curveG_def, show (3 - 2 * (1 / 2 : ℝ)) * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
      show (1 - 2 * (1 / 2 : ℝ)) * (Real.pi / 3) = 0 by ring,
      show 3 * (Real.pi / 3) = Real.pi by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three, Real.cos_zero, Real.cos_pi]; norm_num
  have hsinval : Real.sin ((2 - 1 / 2 : ℝ) * (Real.pi / 3)) = 1 := by
    rw [show (2 - 1 / 2 : ℝ) * (Real.pi / 3) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hd := (hasDerivAt_curveU_div_curveW (α := 1 / 2) (t := Real.pi / 3)
    (by rw [hWval]; norm_num)).deriv
  rw [hd, hWval, hGval, hsinval]; norm_num

/-- Strict monotonicity of `t ↦ sin(β * t) / sin((2 - α) * t)` on `(0, π / (2 - α))` whenever
`0 < β < 2 - α`. -/
theorem sin_div_sin_strictMonoOn {α β : ℝ} (hβ0 : 0 < β) (hβα : β < 2 - α) :
    StrictMonoOn (fun t ↦ Real.sin (β * t) / Real.sin ((2 - α) * t))
      (Set.Ioo 0 (Real.pi / (2 - α))) := by
  have h2α : 0 < 2 - α := by linarith
  let num : ℝ → ℝ := fun s ↦
    β * Real.cos (β * s) * Real.sin ((2 - α) * s) -
      (2 - α) * Real.sin (β * s) * Real.cos ((2 - α) * s)
  have hnum_mono : StrictMonoOn num (Set.Ico 0 (Real.pi / (2 - α))) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 (Real.pi / (2 - α)))
      (by dsimp [num]; fun_prop) fun s hs ↦ ?_
    rw [interior_Ico] at hs
    have hd1 := ((hasDerivAt_cos_mul β s).const_mul β).fun_mul (hasDerivAt_sin_mul (2 - α) s)
    have hd2 := ((hasDerivAt_sin_mul β s).const_mul (2 - α)).fun_mul (hasDerivAt_cos_mul (2 - α) s)
    have hd : HasDerivAt num (((2 - α) ^ 2 - β ^ 2) * Real.sin (β * s) * Real.sin ((2 - α) * s))
        s := by convert hd1.fun_sub hd2 using 1; ring
    rw [hd.deriv]
    have h2αs_lt : (2 - α) * s < Real.pi := (lt_div_iff₀' h2α).mp hs.2
    have hβs_lt : β * s < Real.pi := (mul_lt_mul_of_pos_right hβα hs.1).trans h2αs_lt
    have hs1 : 0 < Real.sin (β * s) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hβ0 hs.1) hβs_lt
    have hs2 : 0 < Real.sin ((2 - α) * s) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos h2α hs.1) h2αs_lt
    have hdiff : 0 < (2 - α) ^ 2 - β ^ 2 := by nlinarith
    positivity
  have hnum_pos : ∀ s ∈ Set.Ioo 0 (Real.pi / (2 - α)), 0 < num s := fun s hs ↦ by
    have h0 : num 0 = 0 := by simp [num]
    rw [← h0]; exact hnum_mono ⟨le_rfl, div_pos Real.pi_pos h2α⟩ ⟨hs.1.le, hs.2⟩ hs.1
  have hcont : ContinuousOn (fun s ↦ Real.sin (β * s) / Real.sin ((2 - α) * s))
      (Set.Ioo 0 (Real.pi / (2 - α))) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ ?_
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos h2α hs.1) ((lt_div_iff₀' h2α).mp hs.2)).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / (2 - α))) hcont fun s hs ↦ ?_
  rw [interior_Ioo] at hs
  have hsin_ne : Real.sin ((2 - α) * s) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos h2α hs.1) ((lt_div_iff₀' h2α).mp hs.2)).ne'
  have hd : HasDerivAt (fun x ↦ Real.sin (β * x) / Real.sin ((2 - α) * x))
      (num s / Real.sin ((2 - α) * s) ^ 2) s := by
    convert (hasDerivAt_sin_mul β s).fun_div (hasDerivAt_sin_mul (2 - α) s) hsin_ne using 1
    dsimp [num]; ring
  rw [hd.deriv]
  exact div_pos (hnum_pos s hs) (sq_pos_of_ne_zero hsin_ne)

/-- Positivity of `curveG α t` for all `α ∈ (0, 1)` and `t ∈ (0, π / (2 - α))`. -/
theorem curveG_pos_Ioo {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioo 0 (Real.pi / (2 - α))) :
    0 < curveG α t := by
  have h2α : 0 < 2 - α := by linarith [hα.1, hα.2]
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have h3α : 0 < 3 - α := by linarith [hα.2]
  have hg_mono : StrictMonoOn
      (fun s ↦ (1 + α) / (3 - α) * (Real.sin (α * s) / Real.sin ((2 - α) * s)))
      (Set.Ioo 0 (Real.pi / (2 - α))) := fun x hx y hy hxy ↦ mul_lt_mul_of_pos_left
    ((sin_div_sin_strictMonoOn hα.1 (by linarith [hα.2])) hx hy hxy)
    (div_pos (by linarith [hα.1]) h3α)
  let gt : ℝ := (1 + α) / (3 - α) * (Real.sin (α * t) / Real.sin ((2 - α) * t))
  let F : ℝ → ℝ := fun s ↦ gt * cW α s - cV α s
  have hF_mono : StrictMonoOn F (Set.Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) (by dsimp [F, cW, cV]; fun_prop) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(((hasDerivAt_curveW α s).const_mul gt).fun_sub (hasDerivAt_curveV α s)).deriv]
    have hs_mem : s ∈ Set.Ioo 0 (Real.pi / (2 - α)) := ⟨hs.1, hs.2.trans ht.2⟩
    have hsin2α : 0 < Real.sin ((2 - α) * s) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos h2α hs.1) ((lt_div_iff₀' h2α).mp hs_mem.2)
    have hsin1 : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1
      (hs_mem.2.trans (div_lt_self Real.pi_pos (by linarith [hα.2])))
    have hmul : (1 + α) * Real.sin (α * s) < gt * (3 - α) * Real.sin ((2 - α) * s) := by
      have hdiv : (1 + α) * Real.sin (α * s) / ((3 - α) * Real.sin ((2 - α) * s)) < gt := by
        simpa [gt, div_mul_div_comm] using hg_mono hs_mem ht hs.2
      linarith [(div_lt_iff₀ (mul_pos h3α hsin2α)).mp hdiv]
    have hdiff : 0 < 2 * (1 - α) * Real.sin s *
        (gt * (3 - α) * Real.sin ((2 - α) * s) - (1 + α) * Real.sin (α * s)) :=
      mul_pos (mul_pos (mul_pos two_pos h1α) hsin1) (sub_pos.mpr hmul)
    linarith [show 2 * (1 - α) * Real.sin s *
        (gt * (3 - α) * Real.sin ((2 - α) * s) - (1 + α) * Real.sin (α * s)) =
      gt * (2 * (3 - α) * (1 - α) * Real.sin ((2 - α) * s) * Real.sin s) -
        2 * (1 - α ^ 2) * Real.sin s * Real.sin (α * s) by ring]
  have hFt_pos : 0 < F t := by
    rw [← show F 0 = 0 by simp [F, cW, cV]]
    exact hF_mono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
  have hsin2αt : 0 < Real.sin ((2 - α) * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos h2α ht.1) ((lt_div_iff₀' h2α).mp ht.2)
  have hsint : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (div_lt_self Real.pi_pos (by linarith [hα.2])))
  have hmul_pos : 0 < (2 * (3 - α) * (1 - α) * Real.sin ((2 - α) * t) * Real.sin t) * F t := by
    positivity
  have hprod_eq : (2 * (3 - α) * (1 - α) * Real.sin ((2 - α) * t) * Real.sin t) * F t =
      (2 * (1 - α ^ 2) * Real.sin t * Real.sin (α * t)) * cW α t -
        cV α t * (2 * (3 - α) * (1 - α) * Real.sin ((2 - α) * t) * Real.sin t) := by
    dsimp [F, gt]; field_simp [h3α.ne', hsin2αt.ne']; ring
  rw [hprod_eq, curveV_deriv_mul_curveW_sub] at hmul_pos
  have h2sin : 0 < 2 * (1 - α) * Real.sin t := by positivity
  nlinarith

/-- Positivity of `curveG α t` for all `α ∈ (0, 1)` and `t ∈ (0, π / 2]`. -/
theorem curveG_pos {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioc 0 (Real.pi / 2)) :
    0 < curveG α t :=
  curveG_pos_Ioo hα ⟨ht.1, ht.2.trans_lt
    (div_lt_div_of_pos_left Real.pi_pos (by linarith [hα.1, hα.2]) (by linarith [hα.1]))⟩

/-- Convexity / slope identity on `Γ₃⁺`: `B'(t) / A'(t) = sin t / sin((2 - α) * t)`. -/
theorem slope_ratio_curveB_div_curveA_eq {α t : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (ht : t ∈ Set.Ioc 0 (Real.pi / 2)) :
    (2 * (1 - α) * curveG α t /
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t)) ^ 2 *
          Real.sin t) /
      (2 * (1 - α) * curveG α t /
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t)) ^ 2 *
          Real.sin ((2 - α) * t)) =
      Real.sin t / Real.sin ((2 - α) * t) := by
  have h1α : (1 - α) ≠ 0 := by linarith [hα.2]
  have hG : curveG α t ≠ 0 := (curveG_pos hα ht).ne'
  have hW : cW α t ≠ 0 := (curveW_pos hα ⟨ht.1, ht.2.trans (by linarith [Real.pi_pos])⟩).ne'
  have hc : 2 * (1 - α) * curveG α t / cW α t ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h1α) hG) (pow_ne_zero 2 hW)
  field_simp [hc]

/-- Strict monotonicity of the slope `t ↦ sin t / sin((2 - α) * t)` of `Γ₃⁺` on `(0, π / 2]`. -/
theorem slope_curveB_div_curveA_strictMonoOn {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictMonoOn (fun t ↦ Real.sin t / Real.sin ((2 - α) * t)) (Set.Ioc 0 (Real.pi / 2)) := by
  have hsub : Set.Ioc 0 (Real.pi / 2) ⊆ Set.Ioo 0 (Real.pi / (2 - α)) := fun t ht ↦
    ⟨ht.1, ht.2.trans_lt (div_lt_div_of_pos_left Real.pi_pos
      (by linarith [hα.1, hα.2]) (by linarith [hα.1]))⟩
  simpa using (sin_div_sin_strictMonoOn (β := 1) one_pos (by linarith [hα.2])).mono hsub

/-! ### Endpoint limits, continuity, monotonicity, and main-direction behavior of `Γ₃⁺` -/

private def sinRem (x : ℝ) : ℝ :=
  if x = 0 then 0 else (Real.sin x - (x - x ^ 3 / 6)) / x ^ 3

private lemma sin_eq_sub_cube_add_mul_sinRem (x : ℝ) :
    Real.sin x = x - x ^ 3 / 6 + x ^ 3 * sinRem x := by
  by_cases hx : x = 0
  · subst hx; simp [sinRem]
  · simp only [sinRem, hx, ↓reduceIte]; field_simp [pow_ne_zero 3 hx]; ring

private lemma tendsto_sinRem_zero : Tendsto sinRem (𝓝 0) (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ x ^ 2 / 100) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).div_const (100 : ℝ)).tendsto 0
  have hneg : Tendsto (fun x : ℝ ↦ -(x ^ 2 / 100)) (𝓝 0) (𝓝 0) := by
    simpa using h0.neg
  have hbd_ev : ∀ᶠ x in 𝓝 (0 : ℝ), |sinRem x| ≤ x ^ 2 / 100 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    by_cases hx0 : x = 0
    · simp [sinRem, hx0]
    · simp only [sinRem, hx0, ↓reduceIte]
      rw [abs_div, abs_pow, div_le_iff₀ (pow_pos (abs_pos.mpr hx0) 3)]
      have hbd := Real.sin_bound hx.le
      rwa [show |x| ^ 5 / 100 = x ^ 2 / 100 * |x| ^ 3 by rw [← sq_abs]; ring] at hbd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg h0 ?_ ?_
  · filter_upwards [hbd_ev] with x hx; exact (abs_le.mp hx).1
  · filter_upwards [hbd_ev] with x hx; exact (abs_le.mp hx).2

private lemma tendsto_sinRem_mul (c : ℝ) : Tendsto (fun t ↦ sinRem (c * t)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_sinRem_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds
    (by simpa using (by fun_prop : Continuous fun t : ℝ ↦ c * t).tendsto 0))

private lemma tendsto_cubic_ratio_nhdsGT_zero {α L : ℝ} (c0 c1 c2 d1 d2 : ℝ)
    (hα : α ∈ Set.Ioo 0 1) {num : ℝ → ℝ}
    (hnum_eq : ∀ t : ℝ, num t = t ^ 3 * (c0 + c1 * sinRem (d1 * t) - c2 * sinRem (d2 * t)))
    (hL : L = c0 / (2 * (1 - α) * (3 - α) * (2 - α) / 3)) :
    Tendsto (fun t ↦ num t / cW α t) (𝓝[>] 0) (𝓝 L) := by
  have hden_pos : 0 < 2 * (1 - α) * (3 - α) * (2 - α) / 3 := by
    have : 0 < 1 - α := by linarith [hα.2]
    have : 0 < 2 - α := by linarith [hα.2]
    have : 0 < 3 - α := by linarith [hα.2]
    positivity
  have hnum : Tendsto (fun t ↦ c0 + c1 * sinRem (d1 * t) - c2 * sinRem (d2 * t))
      (𝓝[>] 0) (𝓝 c0) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_sinRem_mul d1))).sub
      (tendsto_const_nhds.mul (tendsto_sinRem_mul d2))
  have hden : Tendsto (fun t ↦ 2 * (1 - α) * (3 - α) * (2 - α) / 3 +
        (3 - α) * (1 - α) ^ 3 * sinRem ((1 - α) * t) -
        (1 - α) * (3 - α) ^ 3 * sinRem ((3 - α) * t))
      (𝓝[>] 0) (𝓝 (2 * (1 - α) * (3 - α) * (2 - α) / 3)) := by
    simpa using (tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_sinRem_mul (1 - α)))).sub
      (tendsto_const_nhds.mul (tendsto_sinRem_mul (3 - α)))
  refine ((by rw [hL]; exact hnum.div hden hden_pos.ne' : Tendsto (fun t ↦ _ / _) _ _)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hW_eq : cW α t = t ^ 3 * (2 * (1 - α) * (3 - α) * (2 - α) / 3 +
      (3 - α) * (1 - α) ^ 3 * sinRem ((1 - α) * t) -
      (1 - α) * (3 - α) ^ 3 * sinRem ((3 - α) * t)) := by
    dsimp [cW]
    rw [sin_eq_sub_cube_add_mul_sinRem ((1 - α) * t), sin_eq_sub_cube_add_mul_sinRem ((3 - α) * t)]
    ring
  rw [hnum_eq t, hW_eq, mul_div_mul_left _ _ (pow_ne_zero 3 (ne_of_gt ht))]

/-- Right-hand limit of `A(t) = U(t) / W(t)` as `t → 0⁺`. -/
theorem tendsto_curveU_div_curveW_nhdsGT_zero {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto
      (fun t ↦ (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t)))
      (𝓝[>] 0) (𝓝 (4 * α / (3 - α))) := by
  have h1α : 1 - α ≠ 0 := by linarith [hα.2]
  have h2α : 2 - α ≠ 0 := by linarith [hα.2]
  have h3α : 3 - α ≠ 0 := by linarith [hα.2]
  refine tendsto_cubic_ratio_nhdsGT_zero (8 * (1 - α) * α * (2 - α) / 3) (16 * (1 - α) ^ 3)
    (16 * (1 - α)) (2 * (1 - α)) 2 hα (fun t ↦ ?_) (by field_simp [h1α, h2α, h3α]; ring)
  rw [sin_eq_sub_cube_add_mul_sinRem (2 * (1 - α) * t), sin_eq_sub_cube_add_mul_sinRem (2 * t)]
  ring

/-- Algebraic equivalence between `(4 * α / (3 - α) - α) / (2 - α)` and
`α * (1 + α) / ((2 - α) * (3 - α))` for `α ≠ 3`. -/
theorem curveB_zero_eq {α : ℝ} (h3 : α ≠ 3) :
    (4 * α / (3 - α) - α) / (2 - α) = α * (1 + α) / ((2 - α) * (3 - α)) := by
  have h3' : 3 - α ≠ 0 := sub_ne_zero.mpr h3.symm; field_simp [h3']; ring

/-- Right-hand limit of `B(t) = V(t) / W(t)` as `t → 0⁺`. -/
theorem tendsto_curveV_div_curveW_nhdsGT_zero {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto
      (fun t ↦ ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t)))
      (𝓝[>] 0) (𝓝 ((4 * α / (3 - α) - α) / (2 - α))) := by
  have h1α : 1 - α ≠ 0 := by linarith [hα.2]
  have h2α : 2 - α ≠ 0 := by linarith [hα.2]
  have h3α : 3 - α ≠ 0 := by linarith [hα.2]
  refine tendsto_cubic_ratio_nhdsGT_zero (2 * α * (1 - α) * (1 + α) / 3)
    ((1 + α) * (1 - α) ^ 3) ((1 - α) * (1 + α) ^ 3) (1 - α) (1 + α) hα (fun t ↦ ?_)
    (by field_simp [h1α, h2α, h3α]; ring)
  rw [sin_eq_sub_cube_add_mul_sinRem ((1 - α) * t), sin_eq_sub_cube_add_mul_sinRem ((1 + α) * t)]
  ring

private lemma continuousOn_ite_zero_div {α L : ℝ} {num : ℝ → ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hnum : Continuous num)
    (hlim : Tendsto (fun t ↦ num t / cW α t) (𝓝[>] 0) (𝓝 L)) :
    ContinuousOn (fun t ↦ if t = 0 then L else num t / cW α t) (Set.Icc 0 (Real.pi / 2)) := by
  let f : ℝ → ℝ := fun t ↦ if t = 0 then L else num t / cW α t
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · change ContinuousWithinAt f (Set.Icc 0 (Real.pi / 2)) 0
    have hlim' : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
      rw [show f 0 = L by simp [f]]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs; simp [f, ne_of_gt hs]
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hmem⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim' ε hε
    refine ⟨δ, hδ, fun x hx hxd ↦ ?_⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simpa [dist_self]
    · exact hmem hx0 hxd
  · have hmem : Set.Ioo 0 Real.pi ∈ 𝓝 t :=
      Ioo_mem_nhds ht0 (ht.2.trans_lt (by linarith [Real.pi_pos]))
    have hcont : ContinuousAt (fun s ↦ num s / cW α s) t :=
      hnum.continuousAt.div (by unfold cW; fun_prop)
        (curveW_pos hα ⟨ht0, ht.2.trans (by linarith [Real.pi_pos])⟩).ne'
    have heq : (fun s ↦ num s / cW α s) =ᶠ[𝓝 t] f := by
      filter_upwards [hmem] with s hs
      simp [f, hs.1.ne']
    exact (hcont.congr heq).continuousWithinAt

/-- Continuity of the extended coordinate function `A(t)` on `[0, π / 2]`. -/
theorem continuousOn_curveACont {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ContinuousOn (fun t ↦ if t = 0 then 4 * α / (3 - α) else
      (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t)))
      (Set.Icc 0 (Real.pi / 2)) :=
  continuousOn_ite_zero_div hα (by fun_prop) (tendsto_curveU_div_curveW_nhdsGT_zero hα)

/-- Continuity of the extended coordinate function `B(t)` on `[0, π / 2]`. -/
theorem continuousOn_curveBCont {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ContinuousOn (fun t ↦ if t = 0 then (4 * α / (3 - α) - α) / (2 - α) else
      ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t)))
      (Set.Icc 0 (Real.pi / 2)) :=
  continuousOn_ite_zero_div hα (by fun_prop) (tendsto_curveV_div_curveW_nhdsGT_zero hα)

private lemma hasDerivAt_cA {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioc 0 (Real.pi / 2)) :
    HasDerivAt (cA α) (2 * (1 - α) * curveG α t / cW α t ^ 2 * Real.sin ((2 - α) * t)) t := by
  have hW : cW α t ≠ 0 := (curveW_pos hα ⟨ht.1, ht.2.trans (by linarith [Real.pi_pos])⟩).ne'
  refine (hasDerivAt_curveU_div_curveW hW).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht.1] with s hs
  simp [cA, ne_of_gt hs]

private lemma hasDerivAt_cB {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioc 0 (Real.pi / 2)) :
    HasDerivAt (cB α) (2 * (1 - α) * curveG α t / cW α t ^ 2 * Real.sin t) t := by
  have hW : cW α t ≠ 0 := (curveW_pos hα ⟨ht.1, ht.2.trans (by linarith [Real.pi_pos])⟩).ne'
  refine (hasDerivAt_curveV_div_curveW hW).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht.1] with s hs
  simp [cB, ne_of_gt hs]

/-- Strict monotonicity of the continuous extension of `A(t)` on `[0, π / 2]`. -/
theorem strictMonoOn_curveACont {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictMonoOn (fun t ↦ if t = 0 then 4 * α / (3 - α) else
      (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t)))
      (Set.Icc 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
    (continuousOn_curveACont hα) fun s hs ↦ ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_cA hα ⟨hs.1, hs.2.le⟩).deriv]
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have hG : 0 < curveG α s := curveG_pos hα ⟨hs.1, hs.2.le⟩
  have hW : cW α s ≠ 0 := (curveW_pos hα ⟨hs.1, hs.2.le.trans (by linarith [Real.pi_pos])⟩).ne'
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have hsin : 0 < Real.sin ((2 - α) * s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos h2α hs.1) (by nlinarith [hα.1, hs.2, Real.pi_pos])
  positivity

/-- Strict monotonicity of the continuous extension of `B(t)` on `[0, π / 2]`. -/
theorem strictMonoOn_curveBCont {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictMonoOn (fun t ↦ if t = 0 then (4 * α / (3 - α) - α) / (2 - α) else
      ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t)))
      (Set.Icc 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
    (continuousOn_curveBCont hα) fun s hs ↦ ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_cB hα ⟨hs.1, hs.2.le⟩).deriv]
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have hG : 0 < curveG α s := curveG_pos hα ⟨hs.1, hs.2.le⟩
  have hW : cW α s ≠ 0 := (curveW_pos hα ⟨hs.1, hs.2.le.trans (by linarith [Real.pi_pos])⟩).ne'
  have hsin : 0 < Real.sin s :=
    Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans (by linarith [Real.pi_pos]))
  positivity

private lemma curveACont_pos {α t : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (ht : t ∈ Set.Icc 0 (Real.pi / 2)) : 0 < cA α t := by
  have h0 : 0 < cA α 0 := by
    simp only [cA, ↓reduceIte]
    exact div_pos (mul_pos four_pos hα.1) (by linarith [hα.2])
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact h0
  · exact h0.trans ((strictMonoOn_curveACont hα) ⟨le_rfl, by positivity⟩ ht ht0)

private lemma curveBCont_pos {α t : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (ht : t ∈ Set.Icc 0 (Real.pi / 2)) : 0 < cB α t := by
  have h0 : 0 < cB α 0 := by
    simp only [cB, ↓reduceIte, curveB_zero_eq (by linarith [hα.2])]
    have hα0 : 0 < α := hα.1
    have h2 : 0 < 2 - α := by linarith [hα.2]
    have h3 : 0 < 3 - α := by linarith [hα.2]
    positivity
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact h0
  · exact h0.trans ((strictMonoOn_curveBCont hα) ⟨le_rfl, by positivity⟩ ht ht0)

/-- Evaluation of `A(α, π / 2) = 2 / (2 - α) * sin(π * α / 2)`. -/
theorem curveU_div_curveW_pi_div_two {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (2 * Real.sin (2 * (1 - α) * (Real.pi / 2)) - 2 * (1 - α) * Real.sin (2 * (Real.pi / 2))) /
      ((3 - α) * Real.sin ((1 - α) * (Real.pi / 2)) -
        (1 - α) * Real.sin ((3 - α) * (Real.pi / 2))) =
      2 / (2 - α) * Real.sin (Real.pi * α / 2) := by
  have hcos : Real.cos (Real.pi * α / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [hα.1, Real.pi_pos], by nlinarith [hα.2, Real.pi_pos]⟩).ne'
  have h2α : 2 - α ≠ 0 := by linarith [hα.2]
  rw [show Real.sin ((1 - α) * (Real.pi / 2)) = Real.cos (Real.pi * α / 2) by
      rw [show (1 - α) * (Real.pi / 2) = Real.pi / 2 - Real.pi * α / 2 by ring,
        Real.sin_pi_div_two_sub],
    show Real.sin ((3 - α) * (Real.pi / 2)) = -Real.cos (Real.pi * α / 2) by
      rw [show (3 - α) * (Real.pi / 2) = (Real.pi / 2 - Real.pi * α / 2) + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two_sub],
    show Real.sin (2 * (1 - α) * (Real.pi / 2)) =
        2 * Real.sin (Real.pi * α / 2) * Real.cos (Real.pi * α / 2) by
      rw [show 2 * (1 - α) * (Real.pi / 2) = Real.pi - Real.pi * α by ring, Real.sin_pi_sub]
      simpa [show 2 * (Real.pi * α / 2) = Real.pi * α by ring] using
        Real.sin_two_mul (Real.pi * α / 2),
    show Real.sin (2 * (Real.pi / 2)) = 0 by rw [mul_div_cancel₀ _ two_ne_zero, Real.sin_pi]]
  rw [show 2 * (2 * Real.sin (Real.pi * α / 2) * Real.cos (Real.pi * α / 2)) - 2 * (1 - α) * 0 =
      4 * Real.sin (Real.pi * α / 2) * Real.cos (Real.pi * α / 2) by ring,
    show (3 - α) * Real.cos (Real.pi * α / 2) - (1 - α) * -Real.cos (Real.pi * α / 2) =
      2 * (2 - α) * Real.cos (Real.pi * α / 2) by ring]
  rw [mul_comm Real.pi α] at hcos ⊢; field_simp [hcos, h2α]; ring

/-- Evaluation of `B(α, π / 2) = α / (2 - α)`. -/
theorem curveV_div_curveW_pi_div_two {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ((1 + α) * Real.sin ((1 - α) * (Real.pi / 2)) -
        (1 - α) * Real.sin ((1 + α) * (Real.pi / 2))) /
      ((3 - α) * Real.sin ((1 - α) * (Real.pi / 2)) -
        (1 - α) * Real.sin ((3 - α) * (Real.pi / 2))) =
      α / (2 - α) := by
  have hcos : Real.cos (Real.pi * α / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [hα.1, Real.pi_pos], by nlinarith [hα.2, Real.pi_pos]⟩).ne'
  have h2α : 2 - α ≠ 0 := by linarith [hα.2]
  rw [show Real.sin ((1 - α) * (Real.pi / 2)) = Real.cos (Real.pi * α / 2) by
      rw [show (1 - α) * (Real.pi / 2) = Real.pi / 2 - Real.pi * α / 2 by ring,
        Real.sin_pi_div_two_sub],
    show Real.sin ((1 + α) * (Real.pi / 2)) = Real.cos (Real.pi * α / 2) by
      rw [show (1 + α) * (Real.pi / 2) = Real.pi * α / 2 + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two],
    show Real.sin ((3 - α) * (Real.pi / 2)) = -Real.cos (Real.pi * α / 2) by
      rw [show (3 - α) * (Real.pi / 2) = (Real.pi / 2 - Real.pi * α / 2) + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two_sub]]
  rw [show (1 + α) * Real.cos (Real.pi * α / 2) - (1 - α) * Real.cos (Real.pi * α / 2) =
      2 * α * Real.cos (Real.pi * α / 2) by ring,
    show (3 - α) * Real.cos (Real.pi * α / 2) - (1 - α) * -Real.cos (Real.pi * α / 2) =
      2 * (2 - α) * Real.cos (Real.pi * α / 2) by ring]
  rw [mul_comm Real.pi α] at hcos ⊢; field_simp [hcos, h2α]

private lemma tStar_cos_two_mul (x : ℝ) : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
  rw [Real.cos_two_mul', Real.cos_sq']; ring

private lemma tStar_sin_two_mul_ne {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Real.sin (2 * (Real.pi / (3 - α))) ≠ 0 := by
  have h3α_pos : 0 < 3 - α := by linarith [hα.2]
  have hlt : 2 * (Real.pi / (3 - α)) < Real.pi := by
    rw [show 2 * (Real.pi / (3 - α)) = Real.pi * (2 / (3 - α)) by ring]
    exact mul_lt_of_lt_one_right Real.pi_pos (by rw [div_lt_one h3α_pos]; linarith [hα.2])
  exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos two_pos (div_pos Real.pi_pos h3α_pos)) hlt).ne'

/-- Evaluation of `A(α, t*)` at `t* = π / (3 - α)`. -/
theorem curveU_div_curveW_tStar {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    let tStar : ℝ := Real.pi / (3 - α)
    (2 * Real.sin (2 * (1 - α) * tStar) - 2 * (1 - α) * Real.sin (2 * tStar)) /
        ((3 - α) * Real.sin ((1 - α) * tStar) - (1 - α) * Real.sin ((3 - α) * tStar)) =
      -2 + 8 / (3 - α) * Real.sin (Real.pi / (3 - α)) ^ 2 := by
  intro tStar
  have h3α : 3 - α ≠ 0 := by linarith [hα.2]
  have hsin2 : Real.sin (2 * tStar) ≠ 0 := tStar_sin_two_mul_ne hα
  have h3t : (3 - α) * tStar = Real.pi := mul_div_cancel₀ Real.pi h3α
  rw [show Real.sin ((3 - α) * tStar) = 0 by rw [h3t, Real.sin_pi],
    show Real.sin ((1 - α) * tStar) = Real.sin (2 * tStar) by
      rw [show (1 - α) * tStar = Real.pi - 2 * tStar by linarith [h3t], Real.sin_pi_sub],
    show Real.sin (2 * (1 - α) * tStar) = -Real.sin (4 * tStar) by
      rw [show 2 * (1 - α) * tStar = 2 * Real.pi - 4 * tStar by linarith [h3t],
        Real.sin_two_pi_sub],
    show Real.sin (4 * tStar) = 2 * Real.sin (2 * tStar) * Real.cos (2 * tStar) by
      simpa [show 2 * (2 * tStar) = 4 * tStar by ring] using Real.sin_two_mul (2 * tStar),
    tStar_cos_two_mul]
  field_simp [h3α, hsin2]; ring

/-- Evaluation of `B(α, t*)` at `t* = π / (3 - α)`. -/
theorem curveV_div_curveW_tStar {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    let tStar : ℝ := Real.pi / (3 - α)
    ((1 + α) * Real.sin ((1 - α) * tStar) - (1 - α) * Real.sin ((1 + α) * tStar)) /
        ((3 - α) * Real.sin ((1 - α) * tStar) - (1 - α) * Real.sin ((3 - α) * tStar)) =
      1 - 4 * (1 - α) / (3 - α) * Real.sin (Real.pi / (3 - α)) ^ 2 := by
  intro tStar
  have h3α : 3 - α ≠ 0 := by linarith [hα.2]
  have hsin2 : Real.sin (2 * tStar) ≠ 0 := tStar_sin_two_mul_ne hα
  have h3t : (3 - α) * tStar = Real.pi := mul_div_cancel₀ Real.pi h3α
  rw [show Real.sin ((3 - α) * tStar) = 0 by rw [h3t, Real.sin_pi],
    show Real.sin ((1 - α) * tStar) = Real.sin (2 * tStar) by
      rw [show (1 - α) * tStar = Real.pi - 2 * tStar by linarith [h3t], Real.sin_pi_sub],
    show Real.sin ((1 + α) * tStar) = -Real.sin (4 * tStar) by
      rw [show (1 + α) * tStar = 4 * tStar - Real.pi by linarith [h3t], Real.sin_sub_pi],
    show Real.sin (4 * tStar) = 2 * Real.sin (2 * tStar) * Real.cos (2 * tStar) by
      simpa [show 2 * (2 * tStar) = 4 * tStar by ring] using Real.sin_two_mul (2 * tStar),
    tStar_cos_two_mul]
  field_simp [h3α, hsin2]; ring

private lemma sin_sub_sin_two_sub (α t : ℝ) :
    Real.sin t - Real.sin ((2 - α) * t) =
      -(2 * Real.cos ((3 - α) / 2 * t) * Real.sin ((1 - α) / 2 * t)) := by
  have hsin1 := Real.sin_add ((3 - α) / 2 * t) ((1 - α) / 2 * t)
  have hsin2 := Real.sin_sub ((3 - α) / 2 * t) ((1 - α) / 2 * t)
  rw [show (3 - α) / 2 * t + (1 - α) / 2 * t = (2 - α) * t by ring] at hsin1
  rw [show (3 - α) / 2 * t - (1 - α) / 2 * t = t by ring] at hsin2
  linarith

private lemma tStar_mem_Ioo {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Real.pi / (3 - α) ∈ Set.Ioo 0 (Real.pi / 2) :=
  ⟨div_pos Real.pi_pos (by linarith [hα.2]),
    div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith [hα.2])⟩

private lemma hasDerivAt_neg_cA_add_cB {α s : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hs : s ∈ Set.Ioc 0 (Real.pi / 2)) :
    HasDerivAt (fun t ↦ -cA α t + cB α t)
      (2 * (1 - α) * curveG α s / cW α s ^ 2 *
        (-(2 * Real.cos ((3 - α) / 2 * s) * Real.sin ((1 - α) / 2 * s)))) s := by
  convert (hasDerivAt_cA hα hs).neg.fun_add (hasDerivAt_cB hα hs) using 1
  rw [← sin_sub_sin_two_sub]; ring

/-- Strict decrease of `-A(t) + B(t)` on `[0, π / (3 - α)]`. -/
theorem neg_curveACont_add_curveBCont_strictAntiOn {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictAntiOn (fun t ↦
      -(if t = 0 then 4 * α / (3 - α) else
          (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
            ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))) +
        (if t = 0 then (4 * α / (3 - α) - α) / (2 - α) else
          ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
            ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))))
      (Set.Icc 0 (Real.pi / (3 - α))) := by
  have htStar := tStar_mem_Ioo hα
  have hcont : ContinuousOn (fun t ↦ -cA α t + cB α t) (Set.Icc 0 (Real.pi / (3 - α))) :=
    ((continuousOn_curveACont hα).neg.add (continuousOn_curveBCont hα)).mono
      (Set.Icc_subset_Icc_right htStar.2.le)
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / (3 - α))) hcont fun s hs ↦ ?_
  rw [interior_Icc] at hs
  have hs_mem : s ∈ Set.Ioc 0 (Real.pi / 2) := ⟨hs.1, hs.2.le.trans htStar.2.le⟩
  rw [(hasDerivAt_neg_cA_add_cB hα hs_mem).deriv]
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have h3α : 0 < 3 - α := by linarith [hα.2]
  have hG : 0 < curveG α s := curveG_pos hα hs_mem
  have hW : cW α s ≠ 0 := (curveW_pos hα ⟨hs.1, hs_mem.2.trans (by linarith [Real.pi_pos])⟩).ne'
  have hsin : 0 < Real.sin ((1 - α) / 2 * s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hs.1)
      (by nlinarith [hα.1, hα.2, hs_mem.2, Real.pi_pos])
  have hcos : 0 < Real.cos ((3 - α) / 2 * s) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [hs.1, Real.pi_pos], by have := (lt_div_iff₀' h3α).mp hs.2; linarith⟩
  have hpos : 0 < 2 * (1 - α) * curveG α s / cW α s ^ 2 *
      (2 * Real.cos ((3 - α) / 2 * s) * Real.sin ((1 - α) / 2 * s)) := by positivity
  linarith

/-- Strict increase of `-A(t) + B(t)` on `[π / (3 - α), π / 2]`. -/
theorem neg_curveACont_add_curveBCont_strictMonoOn {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictMonoOn (fun t ↦
      -(if t = 0 then 4 * α / (3 - α) else
          (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
            ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))) +
        (if t = 0 then (4 * α / (3 - α) - α) / (2 - α) else
          ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
            ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))))
      (Set.Icc (Real.pi / (3 - α)) (Real.pi / 2)) := by
  have htStar := tStar_mem_Ioo hα
  have hcont : ContinuousOn (fun t ↦ -cA α t + cB α t)
      (Set.Icc (Real.pi / (3 - α)) (Real.pi / 2)) :=
    ((continuousOn_curveACont hα).neg.add (continuousOn_curveBCont hα)).mono
      (Set.Icc_subset_Icc_left htStar.1.le)
  refine strictMonoOn_of_deriv_pos (convex_Icc (Real.pi / (3 - α)) (Real.pi / 2))
    hcont fun s hs ↦ ?_
  rw [interior_Icc] at hs
  have hs_mem : s ∈ Set.Ioc 0 (Real.pi / 2) := ⟨htStar.1.trans hs.1, hs.2.le⟩
  rw [(hasDerivAt_neg_cA_add_cB hα hs_mem).deriv]
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have h3α : 0 < 3 - α := by linarith [hα.2]
  have hG : 0 < curveG α s := curveG_pos hα hs_mem
  have hW : cW α s ≠ 0 := (curveW_pos hα ⟨hs_mem.1, hs.2.le.trans (by linarith [Real.pi_pos])⟩).ne'
  have hsin : 0 < Real.sin ((1 - α) / 2 * s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hs_mem.1)
      (by nlinarith [hα.1, hα.2, hs.2, Real.pi_pos])
  have hcos : Real.cos ((3 - α) / 2 * s) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
    (by have := (div_lt_iff₀' h3α).mp hs.1; linarith) (by nlinarith [hα.1, hα.2, hs.2, Real.pi_pos])
  have hnegcos : 0 < -Real.cos ((3 - α) / 2 * s) := neg_pos.mpr hcos
  rw [show -(2 * Real.cos ((3 - α) / 2 * s) * Real.sin ((1 - α) / 2 * s)) =
      2 * (-Real.cos ((3 - α) / 2 * s)) * Real.sin ((1 - α) / 2 * s) by ring]
  positivity

/-- Value of `-A(t) + B(t)` at `t* = π / (3 - α)`. -/
theorem neg_curveACont_add_curveBCont_at_tStar {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    let tStar : ℝ := Real.pi / (3 - α);
    -(if tStar = 0 then 4 * α / (3 - α) else
        (2 * Real.sin (2 * (1 - α) * tStar) - 2 * (1 - α) * Real.sin (2 * tStar)) /
          ((3 - α) * Real.sin ((1 - α) * tStar) - (1 - α) * Real.sin ((3 - α) * tStar))) +
      (if tStar = 0 then (4 * α / (3 - α) - α) / (2 - α) else
        ((1 + α) * Real.sin ((1 - α) * tStar) - (1 - α) * Real.sin ((1 + α) * tStar)) /
          ((3 - α) * Real.sin ((1 - α) * tStar) - (1 - α) * Real.sin ((3 - α) * tStar))) =
      -1 + 4 * Real.cos (Real.pi / (3 - α)) ^ 2 := by
  intro tStar
  have h3α : 3 - α ≠ 0 := by linarith [hα.2]
  have ht0 : tStar ≠ 0 := (tStar_mem_Ioo hα).1.ne'
  simp only [ht0, ↓reduceIte]
  rw [curveU_div_curveW_tStar hα, curveV_div_curveW_tStar hα, Real.sin_sq]; field_simp [h3α]; ring

/-- Unique minimum of `-A(t) + B(t)` on `[0, π / 2]`, attained at `t* = π / (3 - α)`. -/
theorem neg_curveACont_add_curveBCont_unique_min {α t : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
    -1 + 4 * Real.cos (Real.pi / (3 - α)) ^ 2 ≤
      -(if t = 0 then 4 * α / (3 - α) else
          (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
            ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))) +
        (if t = 0 then (4 * α / (3 - α) - α) / (2 - α) else
          ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
            ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))) ∧
      (t ≠ Real.pi / (3 - α) →
        -1 + 4 * Real.cos (Real.pi / (3 - α)) ^ 2 <
          -(if t = 0 then 4 * α / (3 - α) else
              (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
                ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))) +
            (if t = 0 then (4 * α / (3 - α) - α) / (2 - α) else
              ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
                ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t)))) := by
  have htStar := tStar_mem_Ioo hα
  have hval := neg_curveACont_add_curveBCont_at_tStar hα
  change _ ≤ -cA α t + cB α t ∧ (t ≠ Real.pi / (3 - α) → _ < -cA α t + cB α t)
  change -cA α (Real.pi / (3 - α)) + cB α (Real.pi / (3 - α)) = _ at hval
  rw [← hval]
  rcases lt_trichotomy t (Real.pi / (3 - α)) with hlt | rfl | hgt
  · have hlt' := (neg_curveACont_add_curveBCont_strictAntiOn hα)
      ⟨ht.1, hlt.le⟩ ⟨htStar.1.le, le_rfl⟩ hlt
    exact ⟨hlt'.le, fun _ ↦ hlt'⟩
  · exact ⟨le_rfl, fun hne ↦ absurd rfl hne⟩
  · have hlt' := (neg_curveACont_add_curveBCont_strictMonoOn hα)
      ⟨le_rfl, htStar.2.le⟩ ⟨hgt.le, ht.2⟩ hgt
    exact ⟨hlt'.le, fun _ ↦ hlt'⟩

/-! ### Appendix Lemma 5.3: identity and monotonicity of `μ(t)` -/

private lemma curveU_mul_sin_sub_curveV_mul_sin (α t : ℝ) :
    cU α t * Real.sin t - cV α t * Real.sin ((2 - α) * t) = Real.sin (α * t) * cW α t := by
  have h1 : 2 * Real.sin (2 * (1 - α) * t) * Real.sin t =
      Real.cos ((1 - 2 * α) * t) - Real.cos ((3 - 2 * α) * t) := by
    rw [two_mul_sin_mul_sin, show 2 * (1 - α) * t - t = (1 - 2 * α) * t by ring,
      show 2 * (1 - α) * t + t = (3 - 2 * α) * t by ring]
  have h2 : 2 * Real.sin (2 * t) * Real.sin t = Real.cos t - Real.cos (3 * t) := by
    rw [two_mul_sin_mul_sin, show 2 * t - t = t by ring, show 2 * t + t = 3 * t by ring]
  have h3 : 2 * Real.sin ((1 - α) * t) * Real.sin ((2 - α) * t) =
      Real.cos t - Real.cos ((3 - 2 * α) * t) := by
    rw [two_mul_sin_mul_sin, show (1 - α) * t - (2 - α) * t = -t by ring, Real.cos_neg,
      show (1 - α) * t + (2 - α) * t = (3 - 2 * α) * t by ring]
  have h4 : 2 * Real.sin ((1 + α) * t) * Real.sin ((2 - α) * t) =
      Real.cos ((1 - 2 * α) * t) - Real.cos (3 * t) := by
    rw [two_mul_sin_mul_sin, show (1 + α) * t - (2 - α) * t = -((1 - 2 * α) * t) by ring,
      Real.cos_neg, show (1 + α) * t + (2 - α) * t = 3 * t by ring]
  have hEq : 2 * (cU α t * Real.sin t - cV α t * Real.sin ((2 - α) * t)) =
      2 * (Real.sin (α * t) * cW α t) := by
    rw [show 2 * (cU α t * Real.sin t - cV α t * Real.sin ((2 - α) * t)) =
        2 * (2 * Real.sin (2 * (1 - α) * t) * Real.sin t) -
          2 * (1 - α) * (2 * Real.sin (2 * t) * Real.sin t) -
          (1 + α) * (2 * Real.sin ((1 - α) * t) * Real.sin ((2 - α) * t)) +
          (1 - α) * (2 * Real.sin ((1 + α) * t) * Real.sin ((2 - α) * t)) by dsimp [cU, cV]; ring,
      h1, h2, h3, h4, show 2 * (Real.sin (α * t) * cW α t) =
        (3 - α) * (2 * Real.sin (α * t) * Real.sin ((1 - α) * t)) -
          (1 - α) * (2 * Real.sin (α * t) * Real.sin ((3 - α) * t)) by dsimp [cW]; ring,
      trig_p1, trig_p2]; ring
  linarith

/-- Trigonometric identity `A(t) * sin t - B(t) * sin((2 - α) * t) = sin(α * t)` whenever
`W(α, t) ≠ 0`. -/
theorem curveU_div_curveW_mul_sin_sub_curveV_div_curveW_mul_sin {α t : ℝ}
    (hW : (3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t) ≠ 0) :
    ((2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))) * Real.sin t -
      (((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))) *
        Real.sin ((2 - α) * t) =
      Real.sin (α * t) := by
  change cU α t / cW α t * Real.sin t - cV α t / cW α t * Real.sin ((2 - α) * t) =
    Real.sin (α * t)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, curveU_mul_sin_sub_curveV_mul_sin,
    mul_div_cancel_right₀ _ hW]

private lemma alpha_div_two_sub_lt_sin_div_sin {α t : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (ht : t ∈ Set.Ioc 0 (Real.pi / 2)) :
    α / (2 - α) < Real.sin (α * t) / Real.sin ((2 - α) * t) := by
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have hmono : StrictMonoOn (fun s ↦ Real.sin (α * s) / Real.sin ((2 - α) * s))
      (Set.Ioo 0 (Real.pi / (2 - α))) :=
    sin_div_sin_strictMonoOn hα.1 (by linarith [hα.2])
  have hlim : Tendsto (fun s ↦ Real.sin (α * s) / Real.sin ((2 - α) * s))
      (𝓝[>] 0) (𝓝 (α / (2 - α))) := by
    have h1 : Tendsto (fun s ↦ Real.sinc (α * s)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous fun s : ℝ ↦ Real.sinc (α * s) :=
        Real.continuous_sinc.comp (by fun_prop)
      simpa [mul_zero, Real.sinc_zero] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s ↦ Real.sinc ((2 - α) * s)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous fun s : ℝ ↦ Real.sinc ((2 - α) * s) :=
        Real.continuous_sinc.comp (by fun_prop)
      simpa [mul_zero, Real.sinc_zero] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hsinc : Tendsto (fun s ↦ α / (2 - α) * (Real.sinc (α * s) / Real.sinc ((2 - α) * s)))
        (𝓝[>] 0) (𝓝 (α / (2 - α))) := by
      simpa using tendsto_const_nhds.mul (h1.div h2 one_ne_zero)
    refine hsinc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    rw [Real.sinc_of_ne_zero (mul_ne_zero hα.1.ne' hs0),
      Real.sinc_of_ne_zero (mul_ne_zero h2α.ne' hs0)]
    field_simp [hα.1.ne', h2α.ne', hs0]
  have hlt : Real.pi / 2 < Real.pi / (2 - α) :=
    div_lt_div_of_pos_left Real.pi_pos h2α (by linarith [hα.1])
  have ht2 : t / 2 ∈ Set.Ioo 0 (Real.pi / (2 - α)) :=
    ⟨half_pos ht.1, (half_lt_self ht.1).trans (ht.2.trans_lt hlt)⟩
  have hle : α / (2 - α) ≤ Real.sin (α * (t / 2)) / Real.sin ((2 - α) * (t / 2)) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht2.1] with s hs
    exact (hmono ⟨hs.1, hs.2.trans ht2.2⟩ ht2 hs.2).le
  exact hle.trans_lt (hmono ht2 ⟨ht.1, ht.2.trans_lt hlt⟩ (half_lt_self ht.1))

/-- Strict decrease of `t ↦ A(t) * (1 + B(t)) / B(t)` on `[0, π / 2]`. -/
theorem curveACont_mul_one_add_curveBCont_div_curveBCont_strictAntiOn {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) :
    StrictAntiOn (fun t ↦
      let a := if t = 0 then 4 * α / (3 - α) else
        (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
          ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))
      let b := if t = 0 then (4 * α / (3 - α) - α) / (2 - α) else
        ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
          ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))
      a * (1 + b) / b) (Set.Icc 0 (Real.pi / 2)) := by
  let f : ℝ → ℝ := fun t ↦ cA α t * (1 + cB α t) / cB α t
  change StrictAntiOn f (Set.Icc 0 (Real.pi / 2))
  have hcont : ContinuousOn f (Set.Icc 0 (Real.pi / 2)) :=
    ((continuousOn_curveACont hα).mul
      (continuousOn_const.add (continuousOn_curveBCont hα))).div
      (continuousOn_curveBCont hα) fun t ht ↦ (curveBCont_pos hα ht).ne'
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 2)) hcont fun s hs ↦ ?_
  rw [interior_Icc] at hs
  have hs_mem : s ∈ Set.Ioc 0 (Real.pi / 2) := ⟨hs.1, hs.2.le⟩
  have hB_pos : 0 < cB α s := curveBCont_pos hα ⟨hs.1.le, hs.2.le⟩
  have hW : cW α s ≠ 0 := (curveW_pos hα ⟨hs.1, hs.2.le.trans (by linarith [Real.pi_pos])⟩).ne'
  have hdA := hasDerivAt_cA hα hs_mem
  have hdB := hasDerivAt_cB hα hs_mem
  have hdf := (hdA.fun_mul ((hasDerivAt_const s 1).fun_add hdB)).fun_div hdB hB_pos.ne'
  rw [hdf.deriv]
  have hsin_pos : 0 < Real.sin s :=
    Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans (by linarith [Real.pi_pos]))
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have hsin2α_pos : 0 < Real.sin ((2 - α) * s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos h2α hs.1) (by nlinarith [hα.1, hs.2, Real.pi_pos])
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have hG : 0 < curveG α s := curveG_pos hα hs_mem
  have hid : cA α s * Real.sin s - cB α s * Real.sin ((2 - α) * s) = Real.sin (α * s) := by
    dsimp [cA, cB]; simp only [hs.1.ne', ↓reduceIte]
    exact curveU_div_curveW_mul_sin_sub_curveV_div_curveW_mul_sin hW
  let dB : ℝ := 2 * (1 - α) * curveG α s / cW α s ^ 2 * Real.sin s
  have hnum_eq : ((2 * (1 - α) * curveG α s / cW α s ^ 2 * Real.sin ((2 - α) * s) *
        (1 + cB α s) + cA α s * (0 + dB)) * cB α s - cA α s * (1 + cB α s) * dB) =
      dB * Real.sin ((2 - α) * s) / Real.sin s *
        (cB α s ^ 2 - Real.sin (α * s) / Real.sin ((2 - α) * s)) := by
    have hdB' : 2 * (1 - α) * curveG α s / cW α s ^ 2 * Real.sin ((2 - α) * s) =
        dB * Real.sin ((2 - α) * s) / Real.sin s := by
      dsimp [dB]; field_simp [hsin_pos.ne']
    rw [hdB', ← hid]
    field_simp [hsin_pos.ne', hsin2α_pos.ne']; ring
  rw [hnum_eq]
  have hB_le : cB α s ≤ α / (2 - α) := by
    have hpi : cB α (Real.pi / 2) = α / (2 - α) := by
      dsimp [cB]; simp only [(by positivity : (Real.pi / 2 : ℝ) ≠ 0), ↓reduceIte]
      exact curveV_div_curveW_pi_div_two hα
    rw [← hpi]
    exact ((strictMonoOn_curveBCont hα) ⟨hs.1.le, hs.2.le⟩ ⟨by positivity, le_rfl⟩ hs.2).le
  have hB_sq_lt : cB α s ^ 2 < Real.sin (α * s) / Real.sin ((2 - α) * s) := by
    have h1 : cB α s ^ 2 ≤ (α / (2 - α)) ^ 2 := pow_le_pow_left₀ hB_pos.le hB_le 2
    have h2 : (α / (2 - α)) ^ 2 < α / (2 - α) := by
      have hp : 0 < α / (2 - α) := div_pos hα.1 h2α
      have hlt1 : α / (2 - α) < 1 := by rw [div_lt_one h2α]; linarith [hα.2]
      nlinarith
    exact (h1.trans_lt h2).trans (alpha_div_two_sub_lt_sin_div_sin hα hs_mem)
  have hdB_pos : 0 < dB := by dsimp [dB]; positivity
  have hneg : dB * Real.sin ((2 - α) * s) / Real.sin s *
      (cB α s ^ 2 - Real.sin (α * s) / Real.sin ((2 - α) * s)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hB_sq_lt)
  exact div_neg_of_neg_of_pos hneg (sq_pos_of_pos hB_pos)

/-- Strict decrease of `μ(t) = A(t) * (1 + B(t)) / (4 * B(t))` on `[0, π / 2]`. -/
theorem curveMu_strictAntiOn {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictAntiOn (fun t ↦
      let a := if t = 0 then 4 * α / (3 - α) else
        (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
          ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))
      let b := if t = 0 then (4 * α / (3 - α) - α) / (2 - α) else
        ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
          ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))
      a * (1 + b) / (4 * b)) (Set.Icc 0 (Real.pi / 2)) := by
  intro x hx y hy hxy
  have h := curveACont_mul_one_add_curveBCont_div_curveBCont_strictAntiOn hα hx hy hxy
  simpa [div_div, mul_comm (4 : ℝ)] using div_lt_div_of_pos_right h (by norm_num : (0 : ℝ) < 4)

/-! ### Appendix Lemma 5.5 and special-direction monotonicity `∂Φ/∂b > 0` -/

/-- Strict increase of `B(t) / A(t)` on `[0, π / 2]`. -/
theorem curveBCont_div_curveACont_strictMonoOn {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictMonoOn (fun t ↦
      (if t = 0 then (4 * α / (3 - α) - α) / (2 - α) else
        ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
          ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))) /
      (if t = 0 then 4 * α / (3 - α) else
        (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
          ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))))
      (Set.Icc 0 (Real.pi / 2)) := by
  let f : ℝ → ℝ := fun t ↦ cB α t / cA α t
  change StrictMonoOn f (Set.Icc 0 (Real.pi / 2))
  have hcont : ContinuousOn f (Set.Icc 0 (Real.pi / 2)) :=
    (continuousOn_curveBCont hα).div (continuousOn_curveACont hα)
      fun t ht ↦ (curveACont_pos hα ht).ne'
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2)) hcont fun s hs ↦ ?_
  rw [interior_Icc] at hs
  have hs_mem : s ∈ Set.Ioc 0 (Real.pi / 2) := ⟨hs.1, hs.2.le⟩
  have hA_pos : 0 < cA α s := curveACont_pos hα ⟨hs.1.le, hs.2.le⟩
  have hW : cW α s ≠ 0 := (curveW_pos hα ⟨hs.1, hs.2.le.trans (by linarith [Real.pi_pos])⟩).ne'
  rw [((hasDerivAt_cB hα hs_mem).fun_div (hasDerivAt_cA hα hs_mem) hA_pos.ne').deriv]
  have hsin_pos : 0 < Real.sin s :=
    Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans (by linarith [Real.pi_pos]))
  have hsinα_pos : 0 < Real.sin (α * s) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hα.1 hs.1)
    ((mul_lt_of_lt_one_left hs.1 hα.2).trans (hs.2.trans (by linarith [Real.pi_pos])))
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have hG : 0 < curveG α s := curveG_pos hα hs_mem
  have hid : cA α s * Real.sin s - cB α s * Real.sin ((2 - α) * s) = Real.sin (α * s) := by
    dsimp [cA, cB]; simp only [hs.1.ne', ↓reduceIte]
    exact curveU_div_curveW_mul_sin_sub_curveV_div_curveW_mul_sin hW
  rw [show 2 * (1 - α) * curveG α s / cW α s ^ 2 * Real.sin s * cA α s -
      cB α s * (2 * (1 - α) * curveG α s / cW α s ^ 2 * Real.sin ((2 - α) * s)) =
      2 * (1 - α) * curveG α s / cW α s ^ 2 *
        (cA α s * Real.sin s - cB α s * Real.sin ((2 - α) * s)) by ring, hid]
  positivity

private lemma sqrt_two_mul_le_sin_pi_alpha_div_two {α : ℝ} (hα : α ∈ Set.Ioc 0 (1 / 2)) :
    Real.sqrt 2 * α ≤ Real.sin (Real.pi * α / 2) ∧
      (α < 1 / 2 → Real.sqrt 2 * α < Real.sin (Real.pi * α / 2)) := by
  have hsin_pi4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  rcases eq_or_lt_of_le hα.2 with rfl | hlt
  · refine ⟨?_, fun h ↦ absurd rfl h.ne⟩
    rw [show Real.pi * (1 / 2 : ℝ) / 2 = Real.pi / 4 by ring, hsin_pi4]; exact le_of_eq (by ring)
  · have hconc := _root_.strictConcaveOn_sin_Icc.2 ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos] : (0 : ℝ) ≠ Real.pi / 4)
      (sub_pos.mpr (by linarith : 2 * α < 1)) (by linarith [hα.1] : 0 < 2 * α) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, hsin_pi4] at hconc
    rw [show 2 * α * (Real.pi / 4) = Real.pi * α / 2 by ring] at hconc
    have hlt_sin : Real.sqrt 2 * α < Real.sin (Real.pi * α / 2) := by linarith
    exact ⟨hlt_sin.le, fun _ ↦ hlt_sin⟩

private lemma curveB_div_curveA_pi_div_two {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    cB α (Real.pi / 2) / cA α (Real.pi / 2) = α / (2 * Real.sin (Real.pi * α / 2)) := by
  have hpi0 : (Real.pi / 2 : ℝ) ≠ 0 := by positivity
  dsimp [cA, cB]; simp only [hpi0, ↓reduceIte]
  rw [curveU_div_curveW_pi_div_two hα, curveV_div_curveW_pi_div_two hα]
  have h2α : 2 - α ≠ 0 := by linarith [hα.2]
  field_simp [h2α]

/-- Strict inequality `2 * √2 * B(t) < A(t)` whenever `α ∈ (0, 1 / 2]`, `t ∈ [0, π / 2]`, and
`(α, t) ≠ (1 / 2, π / 2)`. -/
theorem two_sqrt_two_mul_curveBCont_lt_curveACont {α t : ℝ} (hα : α ∈ Set.Ioc 0 (1 / 2))
    (ht : t ∈ Set.Icc 0 (Real.pi / 2)) (hne : α < 1 / 2 ∨ t < Real.pi / 2) :
    2 * Real.sqrt 2 * (if t = 0 then (4 * α / (3 - α) - α) / (2 - α) else
      ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))) <
      (if t = 0 then 4 * α / (3 - α) else
        (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
          ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))) := by
  have hα0 : 0 < α := hα.1
  have hα' : α ∈ Set.Ioo 0 1 := ⟨hα0, hα.2.trans_lt (by norm_num)⟩
  change 2 * Real.sqrt 2 * cB α t < cA α t
  have hA_pos : 0 < cA α t := curveACont_pos hα' ht
  have hsin_pos : 0 < Real.sin (Real.pi * α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [hα'.2, Real.pi_pos])
  have hlt : cB α t / cA α t < 1 / (2 * Real.sqrt 2) := by
    rcases hne with hα_lt | ht_lt
    · have hratio_le : cB α t / cA α t ≤ cB α (Real.pi / 2) / cA α (Real.pi / 2) := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt'
        · exact le_rfl
        · exact ((curveBCont_div_curveACont_strictMonoOn hα') ht ⟨by positivity, le_rfl⟩ hlt').le
      have hbd := (sqrt_two_mul_le_sin_pi_alpha_div_two hα).2 hα_lt
      have h2sq : α / (2 * Real.sin (Real.pi * α / 2)) < 1 / (2 * Real.sqrt 2) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      exact hratio_le.trans_lt (curveB_div_curveA_pi_div_two hα' ▸ h2sq)
    · have hratio_lt : cB α t / cA α t < cB α (Real.pi / 2) / cA α (Real.pi / 2) :=
        (curveBCont_div_curveACont_strictMonoOn hα') ht ⟨by positivity, le_rfl⟩ ht_lt
      have hbd := (sqrt_two_mul_le_sin_pi_alpha_div_two hα).1
      have h2sq : α / (2 * Real.sin (Real.pi * α / 2)) ≤ 1 / (2 * Real.sqrt 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      exact hratio_lt.trans_le (curveB_div_curveA_pi_div_two hα' ▸ h2sq)
  rw [div_lt_div_iff₀ hA_pos (by positivity)] at hlt; linarith

/-- Sharp ratio bound `2 * √2 * B(t) ≤ A(t)` for `α ∈ (0, 1 / 2]` and `t ∈ [0, π / 2]`. -/
theorem two_sqrt_two_mul_curveBCont_le_curveACont {α t : ℝ} (hα : α ∈ Set.Ioc 0 (1 / 2))
    (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
    2 * Real.sqrt 2 * (if t = 0 then (4 * α / (3 - α) - α) / (2 - α) else
      ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
        ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))) ≤
      (if t = 0 then 4 * α / (3 - α) else
        (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
          ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))) := by
  rcases eq_or_lt_of_le hα.2 with rfl | hα_lt
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · have hpi0 : (Real.pi / 2 : ℝ) ≠ 0 := by positivity
      have hα' : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
      change 2 * Real.sqrt 2 * cB (1 / 2) (Real.pi / 2) ≤ cA (1 / 2) (Real.pi / 2)
      dsimp [cA, cB]; simp only [hpi0, ↓reduceIte]
      rw [curveV_div_curveW_pi_div_two hα', curveU_div_curveW_pi_div_two hα',
        show Real.pi * (1 / 2 : ℝ) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
      exact le_of_eq (by ring)
    · exact (two_sqrt_two_mul_curveBCont_lt_curveACont hα ht (Or.inr ht_lt)).le
  · exact (two_sqrt_two_mul_curveBCont_lt_curveACont hα ht (Or.inl hα_lt)).le

/-- Positivity of the polynomial factor `a² - 8 * b² + a² * b` in `∂Φ / ∂b` whenever `0 < b` and
`2 * √2 * b ≤ a`. -/
theorem pos_sq_sub_eight_sq_add_mul {a b : ℝ} (hb : 0 < b) (h : 2 * Real.sqrt 2 * b ≤ a) :
    0 < a ^ 2 - 8 * b ^ 2 + a ^ 2 * b := by
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) h
  have hsq : (2 * Real.sqrt 2 * b) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  rw [show (2 * Real.sqrt 2 * b) ^ 2 = 4 * Real.sqrt 2 ^ 2 * b ^ 2 by ring,
    Real.sq_sqrt (by norm_num)] at hsq
  linarith [mul_pos (sq_pos_of_pos ha_pos) hb]

/-- Derivative of the special-direction objective `b ↦ (1 - b)² * (1 - a² / (4 * b))`. -/
theorem hasDerivAt_phiSpecial_b {a b : ℝ} (hb : b ≠ 0) :
    HasDerivAt (fun x ↦ (1 - x) ^ 2 * (1 - a ^ 2 / (4 * x)))
      ((1 - b) / (4 * b ^ 2) * (a ^ 2 - 8 * b ^ 2 + a ^ 2 * b)) b := by
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) b := by
    simpa using (hasDerivAt_const b 1).fun_sub (hasDerivAt_id b)
  have hx : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 b := by
    simpa using (hasDerivAt_id b).const_mul 4
  have h2 := (hasDerivAt_const b 1).fun_sub
    ((hasDerivAt_const b (a ^ 2)).fun_div hx (mul_ne_zero four_ne_zero hb))
  convert (hsub.fun_pow 2).fun_mul h2 using 1; field_simp [hb]; ring

/-- Strict increase of `b ↦ (1 - b)² * (1 - a² / (4 * b))` on `(0, min (a / (2 * √2)) 1]`. -/
theorem phiSpecial_strictMonoOn_b_min {a : ℝ} :
    StrictMonoOn (fun b ↦ (1 - b) ^ 2 * (1 - a ^ 2 / (4 * b)))
      (Set.Ioc 0 (min (a / (2 * Real.sqrt 2)) 1)) := by
  have hcont : ContinuousOn (fun b ↦ (1 - b) ^ 2 * (1 - a ^ 2 / (4 * b)))
      (Set.Ioc 0 (min (a / (2 * Real.sqrt 2)) 1)) :=
    ContinuousOn.mul (by fun_prop) (continuousOn_const.sub
      (continuousOn_const.div (by fun_prop) fun b hb ↦ mul_ne_zero four_ne_zero hb.1.ne'))
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (min (a / (2 * Real.sqrt 2)) 1))
    hcont fun b hb ↦ ?_
  rw [interior_Ioc] at hb; have hb0 : 0 < b := hb.1
  rw [(hasDerivAt_phiSpecial_b hb0.ne').deriv]
  have hba : 2 * Real.sqrt 2 * b ≤ a :=
    ((lt_div_iff₀' (by positivity)).mp (hb.2.trans_le (min_le_left _ _))).le
  have hpoly : 0 < a ^ 2 - 8 * b ^ 2 + a ^ 2 * b := pos_sq_sub_eight_sq_add_mul hb0 hba
  have h1b : 0 < 1 - b := sub_pos.mpr (hb.2.trans_le (min_le_right _ _))
  positivity

/-- Strict increase of `b ↦ (1 - b)² * (1 - a² / (4 * b))` on `(0, a / (2 * √2)]` whenever
`a ≤ 2 * √2`. -/
theorem phiSpecial_strictMonoOn_b {a : ℝ} (ha_le : a ≤ 2 * Real.sqrt 2) :
    StrictMonoOn (fun b ↦ (1 - b) ^ 2 * (1 - a ^ 2 / (4 * b)))
      (Set.Ioc 0 (a / (2 * Real.sqrt 2))) := by
  have hmin : min (a / (2 * Real.sqrt 2)) 1 = a / (2 * Real.sqrt 2) :=
    min_eq_left ((div_le_one (by positivity)).mpr ha_le)
  simpa [hmin] using phiSpecial_strictMonoOn_b_min (a := a)

/-! ### Algebraic curves and monotonicity for `T = 1` (`α = 1 / 2`) and `T = 2` (`α = 1 / 3`) -/

/-- For `T = 1` (`α = 1 / 2`), the curve `Γ₃⁺` lies on the ellipse `a² + 4 * (b - 1 / 2)² = 1`. -/
theorem curveACont_sq_add_four_sub_half_sq_of_alpha_half {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
    let a := if t = 0 then 4 * (1 / 2 : ℝ) / (3 - 1 / 2) else
      (2 * Real.sin (2 * (1 - 1 / 2) * t) - 2 * (1 - 1 / 2) * Real.sin (2 * t)) /
        ((3 - 1 / 2) * Real.sin ((1 - 1 / 2) * t) - (1 - 1 / 2) * Real.sin ((3 - 1 / 2) * t))
    let b := if t = 0 then (4 * (1 / 2 : ℝ) / (3 - 1 / 2) - 1 / 2) / (2 - 1 / 2) else
      ((1 + 1 / 2) * Real.sin ((1 - 1 / 2) * t) - (1 - 1 / 2) * Real.sin ((1 + 1 / 2) * t)) /
        ((3 - 1 / 2) * Real.sin ((1 - 1 / 2) * t) - (1 - 1 / 2) * Real.sin ((3 - 1 / 2) * t))
    a ^ 2 + 4 * (b - 1 / 2) ^ 2 = 1 := by
  by_cases ht0 : t = 0
  · subst ht0; norm_num
  · simp only [ht0, ↓reduceIte]
    have hW : cW (1 / 2) t ≠ 0 :=
      (curveW_pos (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
        ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2.trans (by linarith [Real.pi_pos])⟩).ne'
    let x : ℝ := t / 2
    have hcs : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := Real.cos_sq' x
    have hsin2 : Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := Real.sin_two_mul x
    have hcos2 : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by rw [Real.cos_two_mul', hcs]; ring
    have hsin3 : Real.sin (3 * x) = 3 * Real.sin x - 4 * Real.sin x ^ 3 := by
      rw [show 3 * x = 2 * x + x by ring, Real.sin_add, hsin2, hcos2]
      linear_combination 2 * Real.sin x * hcs
    have hsin4 : Real.sin (4 * x) = 4 * Real.sin x * Real.cos x * (1 - 2 * Real.sin x ^ 2) := by
      rw [show 4 * x = 2 * (2 * x) by ring, Real.sin_two_mul, hsin2, hcos2]; ring
    have hcos3 : Real.cos (3 * x) = (1 - 4 * Real.sin x ^ 2) * Real.cos x := by
      rw [show 3 * x = 2 * x + x by ring, Real.cos_add, hcos2, hsin2]; ring
    have hsin5' :
        Real.sin (5 * x) = 5 * Real.sin x - 20 * Real.sin x ^ 3 + 16 * Real.sin x ^ 5 := by
      rw [show 5 * x = 3 * x + 2 * x by ring, Real.sin_add, hsin3, hcos2, hcos3, hsin2]
      linear_combination 2 * Real.sin x * (1 - 4 * Real.sin x ^ 2) * hcs
    have hU : cU (1 / 2) t = 8 * Real.sin x ^ 3 * Real.cos x := by
      dsimp [cU]; rw [show 2 * (1 - 1 / 2 : ℝ) * t = 2 * x by dsimp [x]; ring,
        show 2 * t = 4 * x by dsimp [x]; ring, hsin2, hsin4]; ring
    have hV : cV (1 / 2) t = 2 * Real.sin x ^ 3 := by
      dsimp [cV]; rw [show (1 - 1 / 2 : ℝ) * t = x by dsimp [x]; ring,
        show (1 + 1 / 2 : ℝ) * t = 3 * x by dsimp [x]; ring, hsin3]; ring
    have hW_eq : cW (1 / 2) t = 2 * Real.sin x ^ 3 * (5 - 4 * Real.sin x ^ 2) := by
      dsimp [cW]; rw [show (1 - 1 / 2 : ℝ) * t = x by dsimp [x]; ring,
        show (3 - 1 / 2 : ℝ) * t = 5 * x by dsimp [x]; ring, hsin5']; ring
    have hnum : cU (1 / 2) t ^ 2 + (2 * cV (1 / 2) t - cW (1 / 2) t) ^ 2 = cW (1 / 2) t ^ 2 := by
      rw [hU, hV, hW_eq]; linear_combination 64 * Real.sin x ^ 6 * hcs
    have hdiv : ∀ u v w : ℝ, w ≠ 0 →
        (u / w) ^ 2 + 4 * (v / w - 1 / 2) ^ 2 = (u ^ 2 + (2 * v - w) ^ 2) / w ^ 2 := by
      intro u v w hw; field_simp [hw]; ring
    change (cU (1 / 2) t / cW (1 / 2) t) ^ 2 + 4 * (cV (1 / 2) t / cW (1 / 2) t - 1 / 2) ^ 2 = 1
    rw [hdiv _ _ _ hW, hnum, div_self (pow_ne_zero 2 hW)]

/-- Algebraic simplification of `(1 - b)² * (1 - a² / (4 * b))` on the `T = 1` ellipse
`a² + 4 * (b - 1 / 2)² = 1`. -/
theorem phiSpecial_eq_of_ellipse {a b : ℝ} (hb : b ≠ 0) (hell : a ^ 2 + 4 * (b - 1 / 2) ^ 2 = 1) :
    (1 - b) ^ 2 * (1 - a ^ 2 / (4 * b)) = b * (1 - b) ^ 2 := by
  have ha2 : a ^ 2 = 4 * b * (1 - b) := by linarith
  rw [ha2]; field_simp [hb]; ring

/-- Strict increase of `b ↦ b * (1 - b)²` on `[0, 1 / 3]`. -/
theorem strictMonoOn_mul_one_sub_sq :
    StrictMonoOn (fun b : ℝ ↦ b * (1 - b) ^ 2) (Set.Icc 0 (1 / 3)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 3)) (by fun_prop) fun b hb ↦ ?_
  rw [interior_Icc] at hb
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 b := hasDerivAt_id b
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) b := by
    simpa using (hasDerivAt_const b 1).fun_sub hid
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (-2 * (1 - b)) b := by
    convert hsub.fun_pow 2 using 1; norm_num
  rw [(hid.fun_mul h1).deriv]
  have ha : 0 < 1 - b := by linarith [hb.2]
  have hc : 0 < 1 - 3 * b := by linarith [hb.2]
  nlinarith

/-- For `T = 2` (`α = 1 / 3`), the curve `Γ₃⁺` lies on `(a + b)² = 4 * b * (1 - b)`. -/
theorem curveACont_add_curveBCont_sq_of_alpha_third {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
    let a := if t = 0 then 4 * (1 / 3 : ℝ) / (3 - 1 / 3) else
      (2 * Real.sin (2 * (1 - 1 / 3) * t) - 2 * (1 - 1 / 3) * Real.sin (2 * t)) /
        ((3 - 1 / 3) * Real.sin ((1 - 1 / 3) * t) - (1 - 1 / 3) * Real.sin ((3 - 1 / 3) * t))
    let b := if t = 0 then (4 * (1 / 3 : ℝ) / (3 - 1 / 3) - 1 / 3) / (2 - 1 / 3) else
      ((1 + 1 / 3) * Real.sin ((1 - 1 / 3) * t) - (1 - 1 / 3) * Real.sin ((1 + 1 / 3) * t)) /
        ((3 - 1 / 3) * Real.sin ((1 - 1 / 3) * t) - (1 - 1 / 3) * Real.sin ((3 - 1 / 3) * t))
    (a + b) ^ 2 = 4 * b * (1 - b) := by
  by_cases ht0 : t = 0
  · subst ht0; norm_num
  · simp only [ht0, ↓reduceIte]
    have hW : cW (1 / 3) t ≠ 0 :=
      (curveW_pos (⟨by norm_num, by norm_num⟩ : (1 / 3 : ℝ) ∈ Set.Ioo 0 1)
        ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2.trans (by linarith [Real.pi_pos])⟩).ne'
    let y : ℝ := 2 * t / 3
    have hsin2 : Real.sin (2 * y) = 2 * Real.sin y * Real.cos y := Real.sin_two_mul y
    have hcos2 : Real.cos (2 * y) = 2 * Real.cos y ^ 2 - 1 := Real.cos_two_mul y
    have hsin3 : Real.sin (3 * y) = 4 * Real.sin y * Real.cos y ^ 2 - Real.sin y := by
      rw [show 3 * y = 2 * y + y by ring, Real.sin_add, hsin2, hcos2]; ring
    have hsin4 : Real.sin (4 * y) = 4 * Real.sin y * Real.cos y * (2 * Real.cos y ^ 2 - 1) := by
      rw [show 4 * y = 2 * (2 * y) by ring, Real.sin_two_mul, hsin2, hcos2]; ring
    have hU : cU (1 / 3) t = 4 * Real.sin y * Real.cos y - 4 * Real.sin y +
        16 / 3 * Real.sin y * (1 - Real.cos y ^ 2) := by
      dsimp [cU]; rw [show 2 * (1 - 1 / 3 : ℝ) * t = 2 * y by dsimp [y]; ring,
        show 2 * t = 3 * y by dsimp [y]; ring, hsin2, hsin3]; ring
    have hV : cV (1 / 3) t = 4 / 3 * Real.sin y * (1 - Real.cos y) := by
      dsimp [cV]; rw [show (1 - 1 / 3 : ℝ) * t = y by dsimp [y]; ring,
        show (1 + 1 / 3 : ℝ) * t = 2 * y by dsimp [y]; ring, hsin2]; ring
    have hW_eq : cW (1 / 3) t =
        8 / 3 * Real.sin y * (1 - Real.cos y) * (2 * Real.cos y ^ 2 + 2 * Real.cos y + 1) := by
      dsimp [cW]; rw [show (1 - 1 / 3 : ℝ) * t = y by dsimp [y]; ring,
        show (3 - 1 / 3 : ℝ) * t = 4 * y by dsimp [y]; ring, hsin4]; ring
    have hnum : (cU (1 / 3) t + cV (1 / 3) t) ^ 2 =
        4 * cV (1 / 3) t * (cW (1 / 3) t - cV (1 / 3) t) := by rw [hU, hV, hW_eq]; ring
    have hdiv : ∀ u v w : ℝ, w ≠ 0 →
        ((u / w + v / w) ^ 2 = 4 * (v / w) * (1 - v / w) ↔ (u + v) ^ 2 = 4 * v * (w - v)) := by
      intro u v w hw; field_simp [hw]
    change (cU (1 / 3) t / cW (1 / 3) t + cV (1 / 3) t / cW (1 / 3) t) ^ 2 =
      4 * (cV (1 / 3) t / cW (1 / 3) t) * (1 - cV (1 / 3) t / cW (1 / 3) t)
    exact (hdiv _ _ _ hW).mpr hnum

/-- Algebraic simplification of `(1 - b)² * (1 - a² / (4 * b))` on the `T = 2` curve
`(a + b)² = 4 * b * (1 - b)` when `0 ≤ a` and `0 < b`. -/
theorem phiSpecial_eq_of_alpha_third_curve {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hcurve : (a + b) ^ 2 = 4 * b * (1 - b)) :
    (1 - b) ^ 2 * (1 - a ^ 2 / (4 * b)) =
      (1 - b) ^ 2 * (3 / 4 * b + Real.sqrt (b * (1 - b))) := by
  have hb1 : 0 ≤ b * (1 - b) := by linarith [hcurve ▸ sq_nonneg (a + b)]
  have hab : a + b = 2 * Real.sqrt (b * (1 - b)) := by
    have hsq := congrArg Real.sqrt hcurve
    rw [Real.sqrt_sq (add_nonneg ha hb.le), show 4 * b * (1 - b) = 2 ^ 2 * (b * (1 - b)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)] at hsq
    exact hsq
  have ha2 : a ^ 2 = 4 * b * (1 - b) - 4 * b * Real.sqrt (b * (1 - b)) + b ^ 2 := by
    rw [eq_sub_of_add_eq hab]
    rw [show (2 * Real.sqrt (b * (1 - b)) - b) ^ 2 =
        4 * Real.sqrt (b * (1 - b)) ^ 2 - 4 * b * Real.sqrt (b * (1 - b)) + b ^ 2 by ring,
      Real.sq_sqrt hb1]; ring
  rw [ha2]; field_simp [hb.ne']; ring

/-- Strict increase of `b ↦ (1 - b)² * (3 / 4 * b + √(b * (1 - b)))` on `[0, 1 / 5]`. -/
theorem strictMonoOn_alpha_third_phiSpecial :
    StrictMonoOn (fun b : ℝ ↦ (1 - b) ^ 2 * (3 / 4 * b + Real.sqrt (b * (1 - b))))
      (Set.Icc 0 (1 / 5)) := by
  let f : ℝ → ℝ := fun b ↦ (1 - b) ^ 2 * (3 / 4 * b + Real.sqrt (b * (1 - b)))
  have hIoc : StrictMonoOn f (Set.Ioc 0 (1 / 5)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (1 / 5)) (by dsimp [f]; fun_prop) fun b hb ↦ ?_
    rw [interior_Ioc] at hb
    have h1b_pos : 0 < 1 - b := by linarith [hb.2]
    have hprod_pos : 0 < b * (1 - b) := mul_pos hb.1 h1b_pos
    have hsqrt_pos : 0 < Real.sqrt (b * (1 - b)) := Real.sqrt_pos.mpr hprod_pos
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 b := hasDerivAt_id b
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) b := by
      simpa using (hasDerivAt_const b 1).fun_sub hid
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (-2 * (1 - b)) b := by
      convert hsub.fun_pow 2 using 1; norm_num
    have hsq := (Real.hasDerivAt_sqrt hprod_pos.ne').comp b (hid.fun_mul hsub)
    change HasDerivAt (fun x : ℝ ↦ Real.sqrt (x * (1 - x))) _ b at hsq
    have h2 : HasDerivAt (fun x : ℝ ↦ 3 / 4 * x + Real.sqrt (x * (1 - x)))
        (3 / 4 + (1 - 2 * b) / (2 * Real.sqrt (b * (1 - b)))) b := by
      convert (hid.const_mul (3 / 4 : ℝ)).fun_add hsq using 1; ring
    rw [(h1.fun_mul h2).deriv]
    have hderiv_eq : (-2 * (1 - b)) * (3 / 4 * b + Real.sqrt (b * (1 - b))) +
          (1 - b) ^ 2 * (3 / 4 + (1 - 2 * b) / (2 * Real.sqrt (b * (1 - b)))) =
        (1 - b) / (4 * Real.sqrt (b * (1 - b))) *
          ((3 - 9 * b) * Real.sqrt (b * (1 - b)) + 2 * (1 - b) * (1 - 6 * b)) := by
      field_simp [hsqrt_pos.ne']; linarith [Real.sq_sqrt hprod_pos.le]
    rw [hderiv_eq]
    have hinner : 0 < (3 - 9 * b) * Real.sqrt (b * (1 - b)) + 2 * (1 - b) * (1 - 6 * b) := by
      rcases le_or_gt b (1 / 6) with hb6 | hb6
      · linarith [mul_pos (by linarith [hb.2] : 0 < 3 - 9 * b) hsqrt_pos,
          mul_nonneg (by linarith [hb.2] : 0 ≤ 2 * (1 - b)) (by linarith : 0 ≤ 1 - 6 * b)]
      · have hprod_ge : 1 / 9 < b * (1 - b) := by nlinarith [hb.2]
        have hsqrt_gt : 1 / 3 < Real.sqrt (b * (1 - b)) := by
          rw [Real.lt_sqrt (by norm_num)]; linarith
        have ht1 : 2 / 5 < (3 - 9 * b) * Real.sqrt (b * (1 - b)) := by nlinarith [hb.2]
        have ht2 : -8 / 25 < 2 * (1 - b) * (1 - 6 * b) := by nlinarith [hb.2]
        linarith
    positivity
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · change f 0 < f y
    have hfy : 0 < f y := by
      dsimp [f]; have : 0 < 1 - y := by linarith [hy.2]
      have : 0 < 3 / 4 * y + Real.sqrt (y * (1 - y)) := by
        linarith [Real.sqrt_nonneg (y * (1 - y))]
      positivity
    linarith [show f 0 = 0 by simp [f]]
  · exact hIoc ⟨hx0, hx.2⟩ ⟨hx0.trans hxy, hy.2⟩ hxy

end Papers.arxiv_2206_01697
