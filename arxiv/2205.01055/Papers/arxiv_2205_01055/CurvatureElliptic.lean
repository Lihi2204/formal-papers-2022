module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Eckmann, Farbod Hassani, Hatem
   Zaag, "Instabilities Appearing in Cosmological Effective Field theories: When and How?",
   arXiv:2205.01055, https://arxiv.org/abs/2205.01055 (DOI:
   https://doi.org/10.1088/1361-6544/ace769). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01055.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Elliptic Blowup and Turning-Time Integrals for the Curvature ODE

Turning-curvature ordering, desingularized elliptic primitives (`desingDen`, `desingWeight`,
`desingPrim`), and improper/interval integrability, positivity, and zero-energy divergence criteria
for `vTypeBlowupTime` and `vTypeTurningTime` (`main.tex`, Section 2
and Appendix A).

## Main declarations

- **Cubic radicand algebra and turning-curvature ordering**:
  `Papers.arxiv_2205_01055.vTypeTurningCurvature_le`,
  `Papers.arxiv_2205_01055.vTypeTurningCurvature_lt_of_ne_zero`,
  `Papers.arxiv_2205_01055.vTypeTurningCurvature_eq_of_vel_zero`,
  `Papers.arxiv_2205_01055.pos_and_vel_eq_of_energy_eq_zero`.
- **Desingularized elliptic primitive**:
  `Papers.arxiv_2205_01055.desingDen`, `Papers.arxiv_2205_01055.desingWeight`,
  `Papers.arxiv_2205_01055.desingPrim`, `Papers.arxiv_2205_01055.contDiff_desingPrim`,
  `Papers.arxiv_2205_01055.strictMono_desingPrim`,
  `Papers.arxiv_2205_01055.vTypeBlowupTime_zero_vel_eq_integral_desingWeight`,
  `Papers.arxiv_2205_01055.vTypeTurningTime_eq_desingPrim`.
- **Integrability, positivity, and divergence of blowup and turning integrals**:
  `Papers.arxiv_2205_01055.integrableOn_vTypeBlowupTime`,
  `Papers.arxiv_2205_01055.vTypeBlowupTime_pos`,
  `Papers.arxiv_2205_01055.intervalIntegrable_vTypeTurningTime`,
  `Papers.arxiv_2205_01055.vTypeTurningTime_pos`,
  `Papers.arxiv_2205_01055.vTypeTurningTime_lt_vTypeBlowupTime`,
  `Papers.arxiv_2205_01055.not_intervalIntegrable_vTypeTurningTime_of_energy_eq_zero`.

## Source correspondence

`main.tex` (`arXiv:2205.01055`):
- `\label{eq:smallc}`, `\label{eq:convalpha}` (lines 405–431): `integrableOn_vTypeBlowupTime`,
  `vTypeBlowupTime_pos`,
  `intervalIntegrable_vTypeTurningTime`, `vTypeTurningTime_pos`,
  `vTypeTurningTime_lt_vTypeBlowupTime`,
  `not_intervalIntegrable_vTypeTurningTime_of_energy_eq_zero`.

## Formalization notes

See `Papers/arxiv_2205_01055/Defs.lean` (`\label{prop:peteralpha}` and Appendix A): in the
zero-energy case $c = 0$ with $g_2 < 0$, the turning-time integral $t_-$ diverges
(`not_intervalIntegrable_vTypeTurningTime_of_energy_eq_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Cubic Radicand Factorization and Turning-Curvature Ordering -/

section RadicandAlgebra

/-- For $s \ne 0$, the cubic-difference quadratic factor $b^2 + b s + s^2$ is strictly positive
for all $b \in \mathbb{R}$. -/
theorem cubic_factor_quad_pos {s : ℝ} (hs : s ≠ 0) (b : ℝ) :
    0 < b ^ 2 + b * s + s ^ 2 := by
  have heq : b ^ 2 + b * s + s ^ 2 = (b + s / 2) ^ 2 + (3 / 4) * s ^ 2 := by ring
  rw [heq]; positivity

private lemma cubic_factor_quad_ge_quarter_sq (s b : ℝ) :
    (1 / 4) * b ^ 2 ≤ b ^ 2 + b * s + s ^ 2 := by
  have h : b ^ 2 + b * s + s ^ 2 - (1 / 4) * b ^ 2 =
      (3 / 4) * (b + (2 / 3) * s) ^ 2 + (2 / 3) * s ^ 2 := by ring
  linarith [show 0 ≤ (3 / 4) * (b + (2 / 3) * s) ^ 2 + (2 / 3) * s ^ 2 by positivity]

/-- Factorization $\frac{4}{3} \alpha b^3 + 2 c = \frac{4}{3} \alpha (b^3 - b_*^3)$ when
$\alpha \ne 0$. -/
theorem radicand_eq_sub_turning_cube {α c : ℝ} (hα : α ≠ 0) (b : ℝ) :
    (4 / 3) * α * b ^ 3 + 2 * c = (4 / 3) * α * (b ^ 3 - (vTypeTurningCurvature α c) ^ 3) := by
  linarith [two_thirds_mul_pow_three_vTypeTurningCurvature (c := c) hα]

/-- For $\alpha > 0$, the turning curvature $b_* = \mathrm{vTypeTurningCurvature}\,\alpha\,
(\mathrm{vTypeEnergy}\,\alpha\,f_2\,g_2)$ never exceeds $f_2$. -/
theorem vTypeTurningCurvature_le {α f₂ g₂ : ℝ} (hα : 0 < α) :
    vTypeTurningCurvature α (vTypeEnergy α f₂ g₂) ≤ f₂ := by
  have hid := radicand_eq_sub_turning_cube (c := vTypeEnergy α f₂ g₂) hα.ne' f₂
  have hval : (4 / 3) * α * f₂ ^ 3 + 2 * vTypeEnergy α f₂ g₂ = g₂ ^ 2 := by
    rw [vTypeEnergy_def]; ring
  rw [hval] at hid
  have hcube : (vTypeTurningCurvature α (vTypeEnergy α f₂ g₂)) ^ 3 ≤ f₂ ^ 3 := by
    nlinarith [sq_nonneg g₂]
  exact (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.1 hcube

/-- When $\alpha > 0$ and $g_2 \ne 0$, the turning curvature lies strictly below $f_2$. -/
theorem vTypeTurningCurvature_lt_of_ne_zero {α f₂ g₂ : ℝ} (hα : 0 < α) (hg₂ : g₂ ≠ 0) :
    vTypeTurningCurvature α (vTypeEnergy α f₂ g₂) < f₂ := by
  have hid := radicand_eq_sub_turning_cube (c := vTypeEnergy α f₂ g₂) hα.ne' f₂
  have hval : (4 / 3) * α * f₂ ^ 3 + 2 * vTypeEnergy α f₂ g₂ = g₂ ^ 2 := by
    rw [vTypeEnergy_def]; ring
  rw [hval] at hid
  have hcube : (vTypeTurningCurvature α (vTypeEnergy α f₂ g₂)) ^ 3 < f₂ ^ 3 := by
    nlinarith [sq_pos_of_ne_zero hg₂]
  exact (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.1 hcube

/-- When $\alpha > 0$ and $g_2 = 0$, the turning curvature equals $f_2$. -/
theorem vTypeTurningCurvature_eq_of_vel_zero {α f₂ : ℝ} (hα : 0 < α) :
    vTypeTurningCurvature α (vTypeEnergy α f₂ 0) = f₂ := by
  rw [vTypeTurningCurvature_def, vTypeEnergy_def]
  have h : -3 * (1 / 2 * (0 : ℝ) ^ 2 - 2 / 3 * α * f₂ ^ 3) / (2 * α) = f₂ ^ 3 := by
    have hα' : α ≠ 0 := hα.ne'
    field_simp; ring
  rw [h, Real.signedCbrt_cube]

/-- When $\alpha > 0$, $g_2 < 0$, and `vTypeEnergy α f₂ g₂ = 0`, one necessarily has $0 < f_2$
and $g_2 = -\sqrt{\frac{4}{3} \alpha f_2^3}$. -/
theorem pos_and_vel_eq_of_energy_eq_zero {α f₂ g₂ : ℝ} (hα : 0 < α) (hg₂ : g₂ < 0)
    (hc : vTypeEnergy α f₂ g₂ = 0) :
    0 < f₂ ∧ g₂ = -Real.sqrt ((4 / 3) * α * f₂ ^ 3) := by
  rw [vTypeEnergy_def] at hc
  have hg2_sq : g₂ ^ 2 = (4 / 3) * α * f₂ ^ 3 := by linarith
  have hcube_pos : (0 : ℝ) ^ 3 < f₂ ^ 3 := by nlinarith [sq_pos_of_ne_zero hg₂.ne]
  refine ⟨(Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.1 hcube_pos, ?_⟩
  rw [← hg2_sq, Real.sqrt_sq_eq_abs, abs_of_neg hg₂, neg_neg]

end RadicandAlgebra

/-! ### 2. Desingularized Primitive, Integrability, and Positivity -/

section DesingularizedIntegrals

/-- Exact improper integral $\int_a^\infty (u + m)^{-3/2}\,\mathrm{d}u = 2 (a + m)^{-1/2}$
whenever $a + m > 0$. -/
theorem integral_Ioi_add_rpow_neg_three_halves {a m : ℝ} (hm : 0 < a + m) :
    ∫ u in Ioi a, (u + m) ^ (-((3 : ℝ) / 2)) = 2 * (a + m) ^ (-((1 : ℝ) / 2)) := by
  let F : ℝ → ℝ := fun u ↦ -2 * (u + m) ^ (-((1 : ℝ) / 2))
  have hF_cont : ContinuousWithinAt F (Ici a) a :=
    (continuousAt_const.mul ((continuousAt_id.add continuousAt_const).rpow
      continuousAt_const (Or.inl hm.ne'))).continuousWithinAt
  have hF_deriv : ∀ u ∈ Ioi a, HasDerivAt F ((u + m) ^ (-((3 : ℝ) / 2))) u := by
    intro u (hu : a < u)
    have hpos : 0 < u + m := by linarith
    convert (((hasDerivAt_id' u).add_const m).rpow_const
      (p := -((1 : ℝ) / 2)) (Or.inl hpos.ne')).const_mul (-2) using 1
    ring_nf
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have ht1 : Tendsto (fun u : ℝ ↦ (u + m) ^ (-((1 : ℝ) / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_atTop_add_const_right atTop m tendsto_id)
    simpa [F] using ht1.const_mul (-2)
  have hF_nonneg : ∀ u ∈ Ioi a, 0 ≤ (u + m) ^ (-((3 : ℝ) / 2)) :=
    fun u (hu : a < u) ↦ Real.rpow_nonneg (by linarith) _
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hF_cont hF_deriv hF_nonneg hF_top]
  dsimp [F]; ring

/-- Power rewrite $(c u^3)^{-1/2} = (\sqrt{c})^{-1} u^{-3/2}$ for $c \ge 0$ and $u > 0$. -/
theorem inv_sqrt_cube_eq_rpow {c u : ℝ} (hc : 0 ≤ c) (hu : 0 < u) :
    1 / Real.sqrt (c * u ^ 3) = (Real.sqrt c)⁻¹ * u ^ (-((3 : ℝ) / 2)) := by
  have hsq : Real.sqrt (u ^ 3) = u ^ ((3 : ℝ) / 2) := by
    rw [show u ^ 3 = u ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast], Real.sqrt_eq_rpow,
      ← Real.rpow_mul hu.le]
    norm_num
  rw [Real.sqrt_mul hc, hsq, Real.rpow_neg hu.le, one_div, mul_inv]

/-- Desingularized cubic-factor denominator $\alpha ((s + u^2)^2 + (s + u^2) s + s^2)$. -/
def desingDen (α s u : ℝ) : ℝ := α * ((s + u ^ 2) ^ 2 + (s + u ^ 2) * s + s ^ 2)

/-- Definitional formula for `desingDen`. -/
theorem desingDen_def (α s u : ℝ) :
    desingDen α s u = α * ((s + u ^ 2) ^ 2 + (s + u ^ 2) * s + s ^ 2) := by rfl

/-- Desingularized elliptic integrand $\sqrt{3} / \sqrt{\mathrm{desingDen}\,\alpha\,s\,u}$. -/
def desingWeight (α s u : ℝ) : ℝ := Real.sqrt 3 / Real.sqrt (desingDen α s u)

/-- Definitional formula for `desingWeight`. -/
theorem desingWeight_def (α s u : ℝ) :
    desingWeight α s u = Real.sqrt 3 / Real.sqrt (desingDen α s u) := by rfl

/-- Desingularized elliptic primitive
$\int_0^z \mathrm{desingWeight}\,\alpha\,s\,u\,\mathrm{d}u$. -/
def desingPrim (α s z : ℝ) : ℝ := ∫ u in (0 : ℝ)..z, desingWeight α s u

/-- Definitional formula for `desingPrim`. -/
theorem desingPrim_def (α s z : ℝ) :
    desingPrim α s z = ∫ u in (0 : ℝ)..z, desingWeight α s u := by rfl

/-- Strict positivity of `desingDen α s u` whenever $\alpha > 0$ and $s \ne 0$. -/
theorem desingDen_pos {α s : ℝ} (hα : 0 < α) (hs : s ≠ 0) (u : ℝ) :
    0 < desingDen α s u := mul_pos hα (cubic_factor_quad_pos hs (s + u ^ 2))

/-- Smoothness ($C^\infty$) of $u \mapsto \mathrm{desingWeight}\,\alpha\,s\,u$ when $\alpha > 0$
and $s \ne 0$. -/
theorem contDiff_desingWeight {α s : ℝ} (hα : 0 < α) (hs : s ≠ 0) :
    ContDiff ℝ ∞ (desingWeight α s) := by
  have hden : ContDiff ℝ ∞ (desingDen α s) := by unfold desingDen; fun_prop
  unfold desingWeight
  exact contDiff_const.div (hden.sqrt fun u ↦ (desingDen_pos hα hs u).ne')
    fun u ↦ (Real.sqrt_pos.2 (desingDen_pos hα hs u)).ne'

/-- Strict positivity of `desingWeight α s u` whenever $\alpha > 0$ and $s \ne 0$. -/
theorem desingWeight_pos {α s : ℝ} (hα : 0 < α) (hs : s ≠ 0) (u : ℝ) :
    0 < desingWeight α s u :=
  div_pos (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_pos.2 (desingDen_pos hα hs u))

/-- Evenness of `desingWeight α s` in its third argument. -/
theorem desingWeight_neg (α s u : ℝ) : desingWeight α s (-u) = desingWeight α s u := by
  simp [desingWeight, desingDen]

private lemma integrableOn_desingWeight_Ioi {α s : ℝ} (hα : 0 < α) (hs : s ≠ 0) :
    IntegrableOn (desingWeight α s) (Ioi 0) := by
  let R : ℝ := max 1 (Real.sqrt (2 * |s|))
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hcont : Continuous (desingWeight α s) := (contDiff_desingWeight hα hs).continuous
  have hleft : IntegrableOn (desingWeight α s) (Ioc 0 R) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hright_maj : IntegrableOn (fun u : ℝ ↦ (4 * Real.sqrt 3 / Real.sqrt α) * u ^ (-2 : ℝ))
      (Ioi R) := (integrableOn_Ioi_rpow_of_lt (by norm_num) hR_pos).const_mul _
  have hright : IntegrableOn (desingWeight α s) (Ioi R) := by
    refine hright_maj.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : R < u)
    have hu_pos : 0 < u := hR_pos.trans hu
    have hu_sq : 2 * |s| ≤ u ^ 2 := by
      calc 2 * |s| = (Real.sqrt (2 * |s|)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ u ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * |s|)])
            ((le_max_right 1 _).trans hu.le)
    have hbs : (1 / 2) * u ^ 2 ≤ s + u ^ 2 := by linarith [neg_abs_le s]
    have hQ : (1 / 16) * u ^ 4 ≤ (s + u ^ 2) ^ 2 + (s + u ^ 2) * s + s ^ 2 := by
      have h1 := cubic_factor_quad_ge_quarter_sq s (s + u ^ 2)
      have h2 : ((1 / 2) * u ^ 2) ^ 2 ≤ (s + u ^ 2) ^ 2 :=
        sq_le_sq' (by linarith [sq_nonneg u]) hbs
      linarith
    have hsqrt_den : (Real.sqrt α / 4) * u ^ 2 ≤ Real.sqrt (desingDen α s u) := by
      have hsq_eq : ((Real.sqrt α / 4) * u ^ 2) ^ 2 = (α / 16) * u ^ 4 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hα.le]; ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt α / 4) * u ^ 2), hsq_eq]
      exact Real.sqrt_le_sqrt (by unfold desingDen; nlinarith)
    rw [Real.norm_of_nonneg (desingWeight_pos hα hs u).le,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le, Real.rpow_natCast]
    unfold desingWeight
    calc Real.sqrt 3 / Real.sqrt (desingDen α s u)
        ≤ Real.sqrt 3 / ((Real.sqrt α / 4) * u ^ 2) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg 3) (by positivity) hsqrt_den
      _ = (4 * Real.sqrt 3 / Real.sqrt α) * (u ^ 2)⁻¹ := by field_simp
  rw [← Ioc_union_Ioi_eq_Ioi hR_pos.le]
  exact hleft.union hright

/-- Derivative of `desingPrim α s` is `desingWeight α s` whenever $\alpha > 0$ and $s \ne 0$. -/
theorem hasDerivAt_desingPrim {α s : ℝ} (hα : 0 < α) (hs : s ≠ 0) (z : ℝ) :
    HasDerivAt (desingPrim α s) (desingWeight α s z) z :=
  ((contDiff_desingWeight hα hs).continuous.integral_hasStrictDerivAt 0 z).hasDerivAt

/-- Smoothness ($C^\infty$) of `desingPrim α s` whenever $\alpha > 0$ and $s \ne 0$. -/
theorem contDiff_desingPrim {α s : ℝ} (hα : 0 < α) (hs : s ≠ 0) :
    ContDiff ℝ ∞ (desingPrim α s) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun z ↦ (hasDerivAt_desingPrim hα hs z).differentiableAt, ?_⟩
  rw [funext fun z ↦ (hasDerivAt_desingPrim hα hs z).deriv]
  exact contDiff_desingWeight hα hs

/-- Strict monotonicity of `desingPrim α s` whenever $\alpha > 0$ and $s \ne 0$. -/
theorem strictMono_desingPrim {α s : ℝ} (hα : 0 < α) (hs : s ≠ 0) :
    StrictMono (desingPrim α s) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_desingPrim hα hs) (desingWeight_pos hα hs)

/-- Oddness of `desingPrim α s` in its third argument. -/
theorem desingPrim_neg (α s z : ℝ) : desingPrim α s (-z) = -desingPrim α s z := by
  unfold desingPrim
  have h := intervalIntegral.integral_comp_neg (f := desingWeight α s) (a := (0 : ℝ)) (b := -z)
  simp only [neg_zero, neg_neg, desingWeight_neg] at h
  rw [h, intervalIntegral.integral_symm]

/-- Limit of `desingPrim α s z` as $z \to +\infty$ equals
$\int_0^\infty \mathrm{desingWeight}\,\alpha\,s\,u\,\mathrm{d}u$. -/
theorem tendsto_desingPrim_atTop {α s : ℝ} (hα : 0 < α) (hs : s ≠ 0) :
    Tendsto (desingPrim α s) atTop (𝓝 (∫ u in Ioi (0 : ℝ), desingWeight α s u)) :=
  intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_desingWeight_Ioi hα hs) tendsto_id

private lemma hasDerivAt_desingPrim_comp_sqrt_sub {α s : ℝ} (hα : 0 < α) (hs : s ≠ 0)
    {b : ℝ} (hb : s < b) :
    HasDerivAt (fun y ↦ desingPrim α s (Real.sqrt (y - s)))
      (1 / Real.sqrt ((4 / 3) * α * (b ^ 3 - s ^ 3))) b := by
  have hsub : 0 < b - s := sub_pos.2 hb
  have hd_in : HasDerivAt (fun y ↦ Real.sqrt (y - s)) (1 / (2 * Real.sqrt (b - s))) b := by
    simpa using ((hasDerivAt_id b).sub_const s).sqrt hsub.ne'
  refine ((hasDerivAt_desingPrim hα hs (Real.sqrt (b - s))).comp b hd_in).congr_deriv ?_
  unfold desingWeight desingDen
  have hsq : (Real.sqrt (b - s)) ^ 2 = b - s := Real.sq_sqrt hsub.le
  rw [show s + (Real.sqrt (b - s)) ^ 2 = b by linarith]
  have hQpos : 0 < b ^ 2 + b * s + s ^ 2 := cubic_factor_quad_pos hs b
  have hcube_pos : 0 ≤ (4 / 3) * α * (b ^ 3 - s ^ 3) := by
    rw [show b ^ 3 - s ^ 3 = (b - s) * (b ^ 2 + b * s + s ^ 2) by ring]; positivity
  have hprod : Real.sqrt (α * (b ^ 2 + b * s + s ^ 2)) * (2 * Real.sqrt (b - s)) =
      Real.sqrt 3 * Real.sqrt ((4 / 3) * α * (b ^ 3 - s ^ 3)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt _ * (2 * Real.sqrt _)),
      ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 3 * Real.sqrt _)]
    congr 1
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hsub.le,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt hcube_pos]
    ring
  have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  calc Real.sqrt 3 / Real.sqrt (α * (b ^ 2 + b * s + s ^ 2)) * (1 / (2 * Real.sqrt (b - s)))
      = Real.sqrt 3 / (Real.sqrt (α * (b ^ 2 + b * s + s ^ 2)) * (2 * Real.sqrt (b - s))) := by
        rw [div_mul_div_comm, mul_one]
    _ = Real.sqrt 3 / (Real.sqrt 3 * Real.sqrt ((4 / 3) * α * (b ^ 3 - s ^ 3))) := by rw [hprod]
    _ = 1 / Real.sqrt ((4 / 3) * α * (b ^ 3 - s ^ 3)) := by field_simp

private lemma integral_Ioi_desingPrim_sub {α f₂ g₂ : ℝ} (hα : 0 < α)
    (hc_ne : vTypeEnergy α f₂ g₂ ≠ 0) :
    let s := vTypeTurningCurvature α (vTypeEnergy α f₂ g₂)
    IntegrableOn (fun b ↦ 1 / Real.sqrt ((4 / 3) * α * b ^ 3 + 2 * vTypeEnergy α f₂ g₂))
        (Ioi f₂) ∧
      vTypeBlowupTime α f₂ g₂ =
        (∫ u in Ioi (0 : ℝ), desingWeight α s u) - desingPrim α s (Real.sqrt (f₂ - s)) := by
  intro s
  have hs_ne : s ≠ 0 := fun h0 ↦ hc_ne ((vTypeTurningCurvature_eq_zero_iff hα.ne').1 h0)
  have hs_le : s ≤ f₂ := vTypeTurningCurvature_le hα
  let F : ℝ → ℝ := fun y ↦ desingPrim α s (Real.sqrt (y - s))
  have hF_cont : ContinuousWithinAt F (Ici f₂) f₂ :=
    ((contDiff_desingPrim hα hs_ne).continuous.comp
      (Real.continuous_sqrt.comp (continuous_id.sub continuous_const))).continuousWithinAt
  have hF_deriv : ∀ b ∈ Ioi f₂,
      HasDerivAt F (1 / Real.sqrt ((4 / 3) * α * b ^ 3 + 2 * vTypeEnergy α f₂ g₂)) b := by
    intro b (hb : f₂ < b)
    have hd := hasDerivAt_desingPrim_comp_sqrt_sub hα hs_ne (hs_le.trans_lt hb)
    rwa [← radicand_eq_sub_turning_cube hα.ne' b] at hd
  have hF_top : Tendsto F atTop (𝓝 (∫ u in Ioi (0 : ℝ), desingWeight α s u)) :=
    (tendsto_desingPrim_atTop hα hs_ne).comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hF_cont hF_deriv (fun _ _ ↦ by positivity) hF_top, ?_⟩
  rw [vTypeBlowupTime_def]
  exact integral_Ioi_of_hasDerivAt_of_nonneg hF_cont hF_deriv (fun _ _ ↦ by positivity) hF_top

/-- Desingularized representation of the zero-velocity blowup time
`vTypeBlowupTime α b₀ 0` when $\alpha > 0$ and $b_0 \ne 0$. -/
theorem vTypeBlowupTime_zero_vel_eq_integral_desingWeight {α b₀ : ℝ} (hα : 0 < α)
    (hb₀ : b₀ ≠ 0) :
    vTypeBlowupTime α b₀ 0 = ∫ u in Ioi (0 : ℝ), desingWeight α b₀ u := by
  have hc_ne : vTypeEnergy α b₀ 0 ≠ 0 := by
    rw [vTypeEnergy_def]; intro h
    exact mul_ne_zero (mul_ne_zero (by norm_num : (2 / 3 : ℝ) ≠ 0) hα.ne') (pow_ne_zero 3 hb₀)
      (by linarith)
  have h := (integral_Ioi_desingPrim_sub hα hc_ne).2
  rw [vTypeTurningCurvature_eq_of_vel_zero hα, sub_self, Real.sqrt_zero] at h
  simpa [desingPrim] using h

private lemma f₂_pos_of_energy_eq_zero_of_ne {α f₂ g₂ : ℝ} (hα : 0 < α) (hne : g₂ ≠ 0 ∨ f₂ ≠ 0)
    (hc : vTypeEnergy α f₂ g₂ = 0) : 0 < f₂ := by
  have hg₂_ne : g₂ ≠ 0 := by
    rcases hne with hg₂ | hf₂
    · exact hg₂
    · intro hg0; rw [vTypeEnergy_def, hg0] at hc
      exact mul_ne_zero (mul_ne_zero (by norm_num : (2 / 3 : ℝ) ≠ 0) hα.ne') (pow_ne_zero 3 hf₂)
        (by linarith)
  rw [vTypeEnergy_def] at hc
  have hcube : (0 : ℝ) ^ 3 < f₂ ^ 3 := by nlinarith [sq_pos_of_ne_zero hg₂_ne]
  exact (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.1 hcube

/-- **Improper-integral convergence of `vTypeBlowupTime`.** Whenever $\alpha > 0$ and $(g_2, f_2)
\ne (0, 0)$, the elliptic integrand in `vTypeBlowupTime α f₂ g₂` is Lebesgue integrable on
$(f_2, \infty)$. -/
theorem integrableOn_vTypeBlowupTime {α f₂ g₂ : ℝ} (hα : 0 < α) (hne : g₂ ≠ 0 ∨ f₂ ≠ 0) :
    IntegrableOn (fun b ↦ 1 / Real.sqrt ((4 / 3) * α * b ^ 3 + 2 * vTypeEnergy α f₂ g₂))
      (Ioi f₂) := by
  by_cases hc : vTypeEnergy α f₂ g₂ = 0
  · have hf₂_pos := f₂_pos_of_energy_eq_zero_of_ne hα hne hc
    have hmaj : IntegrableOn (fun b : ℝ ↦ (Real.sqrt ((4 / 3) * α))⁻¹ * b ^ (-((3 : ℝ) / 2)))
        (Ioi f₂) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -((3 : ℝ) / 2) < -1) hf₂_pos).const_mul _
    refine hmaj.congr_fun (fun b (hb : f₂ < b) ↦ ?_) measurableSet_Ioi
    rw [hc, mul_zero, add_zero,
      inv_sqrt_cube_eq_rpow (c := (4 / 3) * α) (by positivity) (hf₂_pos.trans hb)]
  · exact (integral_Ioi_desingPrim_sub hα hc).1

/-- **Strict positivity of `vTypeBlowupTime`.** Whenever $\alpha > 0$ and $(g_2, f_2) \ne (0, 0)$,
`0 < vTypeBlowupTime α f₂ g₂`. -/
theorem vTypeBlowupTime_pos {α f₂ g₂ : ℝ} (hα : 0 < α) (hne : g₂ ≠ 0 ∨ f₂ ≠ 0) :
    0 < vTypeBlowupTime α f₂ g₂ := by
  by_cases hc : vTypeEnergy α f₂ g₂ = 0
  · have hf₂_pos := f₂_pos_of_energy_eq_zero_of_ne hα hne hc
    have hcongr : ∫ b in Ioi f₂,
        1 / Real.sqrt ((4 / 3) * α * b ^ 3 + 2 * vTypeEnergy α f₂ g₂) =
        (Real.sqrt ((4 / 3) * α))⁻¹ * ∫ b in Ioi f₂, (b + 0) ^ (-((3 : ℝ) / 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun b (hb : f₂ < b) ↦ ?_
      rw [hc, mul_zero, add_zero, add_zero,
        inv_sqrt_cube_eq_rpow (c := (4 / 3) * α) (by positivity) (hf₂_pos.trans hb)]
    rw [vTypeBlowupTime_def, hcongr,
      integral_Ioi_add_rpow_neg_three_halves (by linarith : 0 < f₂ + 0), add_zero]
    positivity
  · obtain ⟨_, hval⟩ := integral_Ioi_desingPrim_sub hα hc
    let s := vTypeTurningCurvature α (vTypeEnergy α f₂ g₂)
    have hs_ne : s ≠ 0 := fun h0 ↦ hc ((vTypeTurningCurvature_eq_zero_iff hα.ne').1 h0)
    let z₀ := Real.sqrt (f₂ - s)
    have hlt : desingPrim α s z₀ < desingPrim α s (z₀ + 1) :=
      strictMono_desingPrim hα hs_ne (lt_add_one z₀)
    have hle : desingPrim α s (z₀ + 1) ≤ ∫ u in Ioi (0 : ℝ), desingWeight α s u := by
      unfold desingPrim
      rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ z₀ + 1)]
      exact setIntegral_mono_set (integrableOn_desingWeight_Ioi hα hs_ne)
        (ae_of_all _ fun u ↦ (desingWeight_pos hα hs_ne u).le)
        (Eventually.of_forall fun _ hu ↦ hu.1)
    linarith

/-- **Interval integrability of `vTypeTurningTime`.** Whenever $\alpha > 0$, $g_2 < 0$, and
`vTypeEnergy α f₂ g₂ ≠ 0`, the turning-time integrand is interval integrable on $[b_*, f_2]$. -/
theorem intervalIntegrable_vTypeTurningTime {α f₂ g₂ : ℝ} (hα : 0 < α) (hg₂ : g₂ < 0)
    (hc : vTypeEnergy α f₂ g₂ ≠ 0) :
    IntervalIntegrable (fun b ↦ 1 / Real.sqrt ((4 / 3) * α * b ^ 3 + 2 * vTypeEnergy α f₂ g₂))
      volume (vTypeTurningCurvature α (vTypeEnergy α f₂ g₂)) f₂ := by
  let s := vTypeTurningCurvature α (vTypeEnergy α f₂ g₂)
  have hs_ne : s ≠ 0 := fun h0 ↦ hc ((vTypeTurningCurvature_eq_zero_iff hα.ne').1 h0)
  have hslt : s < f₂ := vTypeTurningCurvature_lt_of_ne_zero hα hg₂.ne
  let F : ℝ → ℝ := fun y ↦ desingPrim α s (Real.sqrt (y - s))
  have hF_cont : ContinuousOn F (Icc s f₂) :=
    ((contDiff_desingPrim hα hs_ne).continuous.comp
      (Real.continuous_sqrt.comp (continuous_id.sub continuous_const))).continuousOn
  have hF_deriv : ∀ b ∈ Ioo s f₂,
      HasDerivAt F (1 / Real.sqrt ((4 / 3) * α * b ^ 3 + 2 * vTypeEnergy α f₂ g₂)) b := by
    intro b hb
    have hd := hasDerivAt_desingPrim_comp_sqrt_sub hα hs_ne hb.1
    rwa [← radicand_eq_sub_turning_cube hα.ne' b] at hd
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hslt.le).2
    (intervalIntegral.integrableOn_deriv_of_nonneg hF_cont hF_deriv fun _ _ ↦ by positivity)

/-- Desingularized evaluation of `vTypeTurningTime α f₂ g₂` in terms of `desingPrim`. -/
theorem vTypeTurningTime_eq_desingPrim {α f₂ g₂ : ℝ} (hα : 0 < α) (hg₂ : g₂ < 0)
    (hc : vTypeEnergy α f₂ g₂ ≠ 0) :
    let s := vTypeTurningCurvature α (vTypeEnergy α f₂ g₂)
    vTypeTurningTime α f₂ g₂ = desingPrim α s (Real.sqrt (f₂ - s)) := by
  intro s
  have hs_ne : s ≠ 0 := fun h0 ↦ hc ((vTypeTurningCurvature_eq_zero_iff hα.ne').1 h0)
  have hslt : s < f₂ := vTypeTurningCurvature_lt_of_ne_zero hα hg₂.ne
  let F : ℝ → ℝ := fun y ↦ desingPrim α s (Real.sqrt (y - s))
  have hF_cont : ContinuousOn F (Icc s f₂) :=
    ((contDiff_desingPrim hα hs_ne).continuous.comp
      (Real.continuous_sqrt.comp (continuous_id.sub continuous_const))).continuousOn
  have hF_deriv : ∀ b ∈ Ioo s f₂,
      HasDerivAt F (1 / Real.sqrt ((4 / 3) * α * b ^ 3 + 2 * vTypeEnergy α f₂ g₂)) b := by
    intro b hb
    have hd := hasDerivAt_desingPrim_comp_sqrt_sub hα hs_ne hb.1
    rwa [← radicand_eq_sub_turning_cube hα.ne' b] at hd
  rw [vTypeTurningTime_def, TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
    hslt.le hF_cont hF_deriv fun _ _ ↦ by positivity]
  simp [F, desingPrim]

/-- **Strict positivity of `vTypeTurningTime`.** Whenever $\alpha > 0$, $g_2 < 0$, and
`vTypeEnergy α f₂ g₂ ≠ 0`, `0 < vTypeTurningTime α f₂ g₂`. -/
theorem vTypeTurningTime_pos {α f₂ g₂ : ℝ} (hα : 0 < α) (hg₂ : g₂ < 0)
    (hc : vTypeEnergy α f₂ g₂ ≠ 0) : 0 < vTypeTurningTime α f₂ g₂ := by
  let s := vTypeTurningCurvature α (vTypeEnergy α f₂ g₂)
  have hs_ne : s ≠ 0 := fun h0 ↦ hc ((vTypeTurningCurvature_eq_zero_iff hα.ne').1 h0)
  rw [vTypeTurningTime_eq_desingPrim hα hg₂ hc, ← show desingPrim α s 0 = 0 by simp [desingPrim]]
  exact strictMono_desingPrim hα hs_ne
    (Real.sqrt_pos.2 (sub_pos.2 (vTypeTurningCurvature_lt_of_ne_zero hα hg₂.ne)))

/-- When $\alpha > 0$, $g_2 < 0$, and `vTypeEnergy α f₂ g₂ ≠ 0`, the turning time $t_-$ is strictly
smaller than the post-turning blowup time $t_+(b_*, 0)$. -/
theorem vTypeTurningTime_lt_vTypeBlowupTime {α f₂ g₂ : ℝ} (hα : 0 < α) (hg₂ : g₂ < 0)
    (hc : vTypeEnergy α f₂ g₂ ≠ 0) :
    vTypeTurningTime α f₂ g₂ <
      vTypeBlowupTime α (vTypeTurningCurvature α (vTypeEnergy α f₂ g₂)) 0 := by
  let s := vTypeTurningCurvature α (vTypeEnergy α f₂ g₂)
  have hs_ne : s ≠ 0 := fun h0 ↦ hc ((vTypeTurningCurvature_eq_zero_iff hα.ne').1 h0)
  rw [vTypeTurningTime_eq_desingPrim hα hg₂ hc,
    vTypeBlowupTime_zero_vel_eq_integral_desingWeight hα hs_ne]
  let z₀ := Real.sqrt (f₂ - s)
  have hlt : desingPrim α s z₀ < desingPrim α s (z₀ + 1) :=
    strictMono_desingPrim hα hs_ne (lt_add_one z₀)
  have hle : desingPrim α s (z₀ + 1) ≤ ∫ u in Ioi (0 : ℝ), desingWeight α s u := by
    unfold desingPrim
    rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ z₀ + 1)]
    exact setIntegral_mono_set (integrableOn_desingWeight_Ioi hα hs_ne)
      (ae_of_all _ fun u ↦ (desingWeight_pos hα hs_ne u).le)
      (Eventually.of_forall fun _ hu ↦ hu.1)
  exact hlt.trans_le hle

/-- **Divergence of the turning integral when `vTypeEnergy α f₂ g₂ = 0`.** For $\alpha > 0$,
$f_2 > 0$, and $c = 0$, the turning-time integrand fails to be interval integrable on $[0, f_2]$. -/
theorem not_intervalIntegrable_vTypeTurningTime_of_energy_eq_zero {α f₂ g₂ : ℝ} (hα : 0 < α)
    (hf₂ : 0 < f₂) (hc : vTypeEnergy α f₂ g₂ = 0) :
    ¬ IntervalIntegrable
        (fun b ↦ 1 / Real.sqrt ((4 / 3) * α * b ^ 3 + 2 * vTypeEnergy α f₂ g₂))
        volume 0 f₂ := by
  intro hint
  have hIoo : IntegrableOn
      (fun b : ℝ ↦ Real.sqrt ((4 / 3) * α) *
        (1 / Real.sqrt ((4 / 3) * α * b ^ 3 + 2 * vTypeEnergy α f₂ g₂))) (Ioo 0 f₂) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hf₂.le).1 hint).const_mul _
  have hrpow : IntegrableOn (fun b : ℝ ↦ b ^ (-((3 : ℝ) / 2))) (Ioo 0 f₂) := by
    refine hIoo.congr_fun (fun b hb ↦ ?_) measurableSet_Ioo
    dsimp only
    have hne : Real.sqrt ((4 / 3) * α) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [hc, mul_zero, add_zero, inv_sqrt_cube_eq_rpow (c := (4 / 3) * α) (by positivity) hb.1]
    field_simp
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff hf₂).1 hrpow]

end DesingularizedIntegrals

end Papers.arxiv_2205_01055
