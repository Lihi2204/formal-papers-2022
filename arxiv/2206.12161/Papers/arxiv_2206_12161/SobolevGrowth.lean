module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Xi Geng, "On the lack
   of Gaussian tail for rough line integrals along fractional Brownian paths", arXiv:2206.12161,
   https://arxiv.org/abs/2206.12161, DOI: https://doi.org/10.1007/s00440-023-01242-4. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2206_12161.SobolevFunctional
public import Papers.arxiv_2206_12161.WeierstrassGrowth

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hölder Continuity of the Triangular Fractional Sobolev Functional `J`

This module formalizes Lemma `lem:CtyEstJ` of Boedihardjo–Geng (arXiv:2206.12161):
for `H ∈ (1/4, 1/2)`, `α ∈ (H + 1/2, 1)`, and parameters `δ, σ, β` satisfying
`\label{eq:DGBCons}`,
$$|J(u) - J(v)| \le C \bigl(\|u - v\|_{H-\delta}^2 + \|u - v\|_{H-\delta}\|v\|_\alpha^\sigma
  + \|u - v\|_{H-\delta}^\beta \|v\|_\alpha^{2\beta}\bigr)$$
for all continuous paths `u, v : ℝ → ℝ` on `[0, 1]` satisfying `u 0 = v 0` and
`‖u - v‖_{H - δ} ≤ 1`.

## Main declarations

* `integral_triangle_rpow`, `integrableOn_Ioo_sub_rpow`, `integral_Ioo_sub_rpow`:
  power-kernel integrability and exact Beta/power evaluation on the unit triangle.
* `integrable_sobolevTriFunctional_slice`, `integrable_sobolevTriFunctional_outer`:
  slice and outer integrability of the `J`-functional for `(H - δ)`-Hölder paths.
* `sobolevTriFunctional_continuity_est`: Lemma `lem:CtyEstJ`.

## Source correspondence

Corresponds to `main.tex`:
* `\label{lem:CtyEstJ}`, `\label{eq:DGBCons}`, `\label{eq:CtyEstJ}`, `\label{eq:JDif}`,
  `\label{eq:GammaAB}`, `\label{eq:JAB}`, `\label{eq:CtyEstBeta}`:
  `sobolevTriFunctional_continuity_est`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the explicit `u 0 = v 0`
zero-anchor requirement in Lemma 3.17 (used implicitly in bounding `|B_{s,t}|`
on line 1157, and refuted without `u 0 = v 0` in `Papers.arxiv_2206_12161.JGrowthLocal`).
-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2206_12161

/-! ### Helper integral evaluations on the triangle `{(t, s) : 0 < s < t < 1}` -/

section TriangleIntegrals

/-- For each `t > 0` and `p > -1`, `s ↦ (t - s)^p` is integrable on `Ioo 0 t`. -/
theorem integrableOn_Ioo_sub_rpow {p t : ℝ} (hp : -1 < p) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ p) (Ioo (0 : ℝ) t) := by
  have hbase : IntegrableOn (fun u : ℝ ↦ u ^ p) (Ioo (0 : ℝ) t) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr hp
  rw [← integrable_indicator_iff measurableSet_Ioo] at hbase ⊢
  have hcomp := hbase.comp_sub_left t
  have hind : (fun s : ℝ ↦ (Ioo (0 : ℝ) t).indicator (fun u : ℝ ↦ u ^ p) (t - s)) =
      (Ioo (0 : ℝ) t).indicator (fun s : ℝ ↦ (t - s) ^ p) := by
    ext s
    by_cases hs : s ∈ Ioo (0 : ℝ) t
    · have hts : t - s ∈ Ioo (0 : ℝ) t := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simp [Set.indicator_of_mem hs, Set.indicator_of_mem hts]
    · have hts : t - s ∉ Ioo (0 : ℝ) t := fun h ↦ hs ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hts]
  rwa [hind] at hcomp

/-- Inner triangle integral evaluation: for `p > -1` and `t > 0`,
`∫ s in Ioo 0 t, (t - s)^p = t^(p + 1) / (p + 1)`. -/
theorem integral_Ioo_sub_rpow {p t : ℝ} (hp : -1 < p) (ht : 0 < t) :
    ∫ s in Ioo (0 : ℝ) t, (t - s) ^ p = t ^ (p + 1) / (p + 1) := by
  have hp1 : 0 < p + 1 := by linarith
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.le]
  have hcomp := intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ p) t (a := 0) (b := t)
  rw [sub_self, sub_zero] at hcomp
  rw [hcomp, integral_rpow (Or.inl hp), Real.zero_rpow hp1.ne', sub_zero]

/-- Outer unit-interval power integral: for `p > -1`,
`∫ t in Ioo 0 1, t^(p + 1) / (p + 1) = 1 / ((p + 1) * (p + 2))`. -/
theorem integral_Ioo_rpow_div {p : ℝ} (hp : -1 < p) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (p + 1) / (p + 1) = 1 / ((p + 1) * (p + 2)) := by
  have hp1 : 0 < p + 1 := by linarith
  have hp2 : 0 < p + 2 := by linarith
  rw [integral_div, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p + 1)),
    show p + 1 + 1 = p + 2 by ring, Real.one_rpow, Real.zero_rpow hp2.ne', sub_zero]
  field_simp [hp1.ne', hp2.ne']

/-- Elementary power integral on the unit triangle: for `p > -1`,
`∫_{t ∈ (0, 1)} ∫_{s ∈ (0, t)} (t - s)^p ds dt = 1 / ((p + 1) * (p + 2))`. -/
theorem integral_triangle_rpow {p : ℝ} (hp : -1 < p) :
    ∫ t in Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) t, (t - s) ^ p =
      1 / ((p + 1) * (p + 2)) := by
  have hinner : EqOn (fun t : ℝ ↦ ∫ s in Ioo (0 : ℝ) t, (t - s) ^ p)
      (fun t : ℝ ↦ t ^ (p + 1) / (p + 1)) (Ioo (0 : ℝ) 1) := fun t ht ↦
    integral_Ioo_sub_rpow hp ht.1
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_Ioo_rpow_div hp]

/-- Sum of three integrable functions on `s : Set ℝ` integrates to the sum of their integrals. -/
private lemma setIntegral_add3 {s : Set ℝ} {f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : IntegrableOn f₁ s) (h₂ : IntegrableOn f₂ s) (h₃ : IntegrableOn f₃ s) :
    (∫ x in s, (f₁ x + f₂ x + f₃ x)) =
      (∫ x in s, f₁ x) + (∫ x in s, f₂ x) + (∫ x in s, f₃ x) :=
  (integral_add (f := f₁ + f₂) (g := f₃) (h₁.add h₂) h₃).trans
    (congrArg (· + ∫ x in s, f₃ x) (integral_add h₁ h₂))

end TriangleIntegrals

/-! ### Integrability of `J(w)` for `(H - δ)`-Hölder paths -/

section JIntegrability

/-- Slice integrability of `(φ(w t) - φ(w s))^2 / |t - s|^(2 - 2H)` on `s ∈ (0, t)` for any
continuous `(H - δ)`-Hölder path `w` when `0 < δ < 2H - 1/2`. -/
theorem integrable_sobolevTriFunctional_slice {H δ M₁ : ℝ}
    (hH1 : H < 1 / 2) (hδ1 : δ < 2 * H - 1 / 2) (hM₁_nn : 0 ≤ M₁)
    {φ w : ℝ → ℝ} (hφ_cont : Continuous φ) (hlip_φ : ∀ a b : ℝ, |φ a - φ b| ≤ M₁ * |a - b|)
    (hw_cont : ContinuousOn w (Icc (0 : ℝ) 1)) (hw_hol : HasFiniteHolder01 (H - δ) w)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun s ↦ (φ (w t) - φ (w s)) ^ 2 / |t - s| ^ (2 - 2 * H)) (Ioo (0 : ℝ) t) := by
  obtain ⟨Cw, _, hwC⟩ := hw_hol
  have hp_w : -1 < 4 * H - 2 - 2 * δ := by linarith
  have hdom := (integrableOn_Ioo_sub_rpow hp_w ht.1).const_mul ((M₁ * Cw) ^ 2)
  have hcont_s : ContinuousOn (fun s ↦ (φ (w t) - φ (w s)) ^ 2 / |t - s| ^ (2 - 2 * H))
      (Ioo (0 : ℝ) t) := by
    have h1 : ContinuousOn (fun s ↦ (φ (w t) - φ (w s)) ^ 2) (Ioo (0 : ℝ) t) :=
      (continuousOn_const.sub (hφ_cont.comp_continuousOn
        (hw_cont.mono fun s (hs : s ∈ Ioo (0 : ℝ) t) ↦ ⟨hs.1.le, (hs.2.trans ht.2).le⟩))).pow 2
    have h2 : ContinuousOn (fun s ↦ |t - s| ^ (2 - 2 * H)) (Ioo (0 : ℝ) t) :=
      (continuousOn_const.sub continuousOn_id).abs.rpow_const fun _ _ ↦ Or.inr (by linarith)
    exact h1.div h2 fun s (hs : s ∈ Ioo (0 : ℝ) t) ↦
      (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hs.2.ne')) _).ne'
  refine hdom.mono' (hcont_s.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hts : 0 < t - s := sub_pos.mpr hs.2
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)),
    abs_of_pos hts]
  have hw_inc : |φ (w t) - φ (w s)| ≤ M₁ * Cw * (t - s) ^ (H - δ) := by
    have h1 := hwC s ⟨hs.1.le, (hs.2.trans ht.2).le⟩ t ⟨ht.1.le, ht.2.le⟩
    rw [abs_of_pos hts] at h1
    calc |φ (w t) - φ (w s)| ≤ M₁ * |w t - w s| := hlip_φ (w t) (w s)
      _ ≤ M₁ * (Cw * (t - s) ^ (H - δ)) := mul_le_mul_of_nonneg_left h1 hM₁_nn
      _ = M₁ * Cw * (t - s) ^ (H - δ) := by ring
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hw_inc 2
  rw [sq_abs, mul_pow, ← Real.rpow_natCast ((t - s) ^ (H - δ)) 2,
    ← Real.rpow_mul hts.le] at hsq
  refine (div_le_div_of_nonneg_right hsq (Real.rpow_pos_of_pos hts _).le).trans_eq ?_
  rw [mul_div_assoc, ← Real.rpow_sub hts]
  congr 2; push_cast; ring

/-- Outer integrability of `t ↦ ∫ s in Ioo 0 t, (φ(w t) - φ(w s))^2 / |t - s|^(2 - 2H)` on
`t ∈ (0, 1)` for any continuous `(H - δ)`-Hölder path `w` when `0 < δ < 2H - 1/2`. -/
theorem integrable_sobolevTriFunctional_outer {H δ M₁ : ℝ}
    (hH1 : H < 1 / 2) (hδ1 : δ < 2 * H - 1 / 2) (hM₁_nn : 0 ≤ M₁)
    {φ w : ℝ → ℝ} (hφ_cont : Continuous φ) (hlip_φ : ∀ a b : ℝ, |φ a - φ b| ≤ M₁ * |a - b|)
    (hw_cont : ContinuousOn w (Icc (0 : ℝ) 1)) (hw_hol : HasFiniteHolder01 (H - δ) w) :
    IntegrableOn (fun t ↦ ∫ s in Ioo (0 : ℝ) t,
      (φ (w t) - φ (w s)) ^ 2 / |t - s| ^ (2 - 2 * H)) (Ioo (0 : ℝ) 1) := by
  obtain ⟨Cw, _, hwC⟩ := id hw_hol
  set p_w : ℝ := 4 * H - 2 - 2 * δ
  have hp_w : -1 < p_w := by dsimp only [p_w]; linarith
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) q.1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_Ioi.preimage measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))
  let F : ℝ × ℝ → ℝ := fun q ↦ (φ (w q.1) - φ (w q.2)) ^ 2 / |q.1 - q.2| ^ (2 - 2 * H)
  have hcont_S : ContinuousOn F S := by
    have hw1 : ContinuousOn (fun q : ℝ × ℝ ↦ w q.1) S :=
      hw_cont.comp continuousOn_fst fun q hq ↦ ⟨hq.1.1.le, hq.1.2.le⟩
    have hw2 : ContinuousOn (fun q : ℝ × ℝ ↦ w q.2) S :=
      hw_cont.comp continuousOn_snd fun q hq ↦ ⟨hq.2.1.le, (hq.2.2.trans hq.1.2).le⟩
    have hnum : ContinuousOn (fun q : ℝ × ℝ ↦ (φ (w q.1) - φ (w q.2)) ^ 2) S :=
      ((hφ_cont.comp_continuousOn hw1).sub (hφ_cont.comp_continuousOn hw2)).pow 2
    have hden : ContinuousOn (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ (2 - 2 * H)) S :=
      (continuousOn_fst.sub continuousOn_snd).abs.rpow_const fun _ _ ↦ Or.inr (by linarith)
    exact hnum.div hden fun q (hq : q ∈ S) ↦
      (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hq.2.2.ne')) _).ne'
  have haesm_prod : AEStronglyMeasurable (S.indicator F) (volume.prod volume) := by
    change AEStronglyMeasurable (S.indicator F) (volume : Measure (ℝ × ℝ))
    exact (aestronglyMeasurable_indicator_iff hS_meas).mpr (hcont_S.aestronglyMeasurable hS_meas)
  have hdom_t : IntegrableOn
      (fun t : ℝ ↦ (M₁ * Cw) ^ 2 * (t ^ (p_w + 1) / (p_w + 1))) (Ioo (0 : ℝ) 1) :=
    (((intervalIntegral.integrableOn_Ioo_rpow_iff (s := p_w + 1) (t := 1) zero_lt_one).mpr
      (by linarith)).div_const (p_w + 1)).const_mul _
  have hS_int : Integrable (S.indicator F) (volume.prod volume) := by
    rw [integrable_prod_iff haesm_prod]
    constructor
    · filter_upwards with t
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · have hfun : (fun s : ℝ ↦ S.indicator F (t, s)) =
            (Ioo (0 : ℝ) t).indicator (fun s ↦ F (t, s)) := by
          ext s
          by_cases hs : s ∈ Ioo (0 : ℝ) t
          · simp [Set.indicator_of_mem (show (t, s) ∈ S from ⟨ht, hs⟩), Set.indicator_of_mem hs]
          · simp [Set.indicator_of_notMem (show (t, s) ∉ S from fun h ↦ hs h.2),
              Set.indicator_of_notMem hs]
        rw [hfun, integrable_indicator_iff measurableSet_Ioo]
        exact integrable_sobolevTriFunctional_slice hH1 hδ1 hM₁_nn hφ_cont hlip_φ hw_cont hw_hol ht
      · have hfun : (fun s : ℝ ↦ S.indicator F (t, s)) = fun _ ↦ 0 := by
          ext s; simp [Set.indicator_of_notMem (show (t, s) ∉ S from fun h ↦ ht h.1)]
        rw [hfun]; exact integrable_zero _ _ _
    · rw [← integrable_indicator_iff measurableSet_Ioo] at hdom_t
      refine hdom_t.mono' haesm_prod.norm.integral_prod_right' ?_
      filter_upwards with t
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht]
        have hfun : (fun s : ℝ ↦ ‖S.indicator F (t, s)‖) =
            (Ioo (0 : ℝ) t).indicator (fun s ↦ F (t, s)) := by
          ext s
          by_cases hs : s ∈ Ioo (0 : ℝ) t
          · rw [Set.indicator_of_mem (show (t, s) ∈ S from ⟨ht, hs⟩), Set.indicator_of_mem hs,
              Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
          · rw [Set.indicator_of_notMem (show (t, s) ∉ S from fun h ↦ hs h.2), norm_zero,
              Set.indicator_of_notMem hs]
        rw [hfun, integral_indicator measurableSet_Ioo,
          Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun s _ ↦
            div_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
        have hslice := integrable_sobolevTriFunctional_slice hH1 hδ1 hM₁_nn hφ_cont hlip_φ hw_cont
          hw_hol ht
        have hle_dom : ∫ s in Ioo (0 : ℝ) t, F (t, s) ≤
            ∫ s in Ioo (0 : ℝ) t, (M₁ * Cw) ^ 2 * (t - s) ^ p_w := by
          refine setIntegral_mono_on hslice
            ((integrableOn_Ioo_sub_rpow hp_w ht.1).const_mul _) measurableSet_Ioo fun s hs ↦ ?_
          have hts : 0 < t - s := sub_pos.mpr hs.2
          dsimp only [F]
          rw [abs_of_pos hts]
          have hw_inc : |φ (w t) - φ (w s)| ≤ M₁ * Cw * (t - s) ^ (H - δ) := by
            have h1 := hwC s ⟨hs.1.le, (hs.2.trans ht.2).le⟩ t ⟨ht.1.le, ht.2.le⟩
            rw [abs_of_pos hts] at h1
            calc |φ (w t) - φ (w s)| ≤ M₁ * |w t - w s| := hlip_φ (w t) (w s)
              _ ≤ M₁ * (Cw * (t - s) ^ (H - δ)) := mul_le_mul_of_nonneg_left h1 hM₁_nn
              _ = M₁ * Cw * (t - s) ^ (H - δ) := by ring
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hw_inc 2
          rw [sq_abs, mul_pow, ← Real.rpow_natCast ((t - s) ^ (H - δ)) 2,
            ← Real.rpow_mul hts.le] at hsq
          refine (div_le_div_of_nonneg_right hsq (Real.rpow_pos_of_pos hts _).le).trans_eq ?_
          rw [mul_div_assoc, ← Real.rpow_sub hts]
          dsimp only [p_w]; congr 2; push_cast; ring
        rw [integral_const_mul, integral_Ioo_sub_rpow hp_w ht.1] at hle_dom
        exact hle_dom
      · rw [Set.indicator_of_notMem ht]
        have hfun : (fun s : ℝ ↦ ‖S.indicator F (t, s)‖) = fun _ ↦ 0 := by
          ext s; simp [Set.indicator_of_notMem (show (t, s) ∉ S from fun h ↦ ht h.1)]
        rw [hfun, integral_zero, norm_zero]
  have hprod_left := hS_int.integral_prod_left
  rw [← integrable_indicator_iff measurableSet_Ioo]
  refine hprod_left.congr (ae_of_all _ fun t ↦ ?_)
  dsimp only
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem ht]
    have hfun : (fun s : ℝ ↦ S.indicator F (t, s)) =
        (Ioo (0 : ℝ) t).indicator (fun s ↦ F (t, s)) := by
      ext s
      by_cases hs : s ∈ Ioo (0 : ℝ) t
      · simp [Set.indicator_of_mem (show (t, s) ∈ S from ⟨ht, hs⟩), Set.indicator_of_mem hs]
      · simp [Set.indicator_of_notMem (show (t, s) ∉ S from fun h ↦ hs h.2),
          Set.indicator_of_notMem hs]
    rw [hfun, integral_indicator measurableSet_Ioo]
  · rw [Set.indicator_of_notMem ht]
    have hfun : (fun s : ℝ ↦ S.indicator F (t, s)) = fun _ ↦ 0 := by
      ext s; simp [Set.indicator_of_notMem (show (t, s) ∉ S from fun h ↦ ht h.1)]
    rw [hfun, integral_zero]

end JIntegrability

/-! ### Lemma `lem:CtyEstJ`: Hölder continuity of `J` -/

section ContinuityOfJ

/-- Interpolation inequality `|x| ≤ K^(1 - θ) * B^θ` from `|x| ≤ K` and `|x| ≤ B` for
`θ ∈ (0, 1)` and `0 ≤ K`, `0 ≤ B`. -/
private lemma abs_le_rpow_interp {x K B θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hK0 : 0 ≤ K) (hB0 : 0 ≤ B) (hxK : |x| ≤ K) (hxB : |x| ≤ B) :
    |x| ≤ K ^ (1 - θ) * B ^ θ := by
  rcases (abs_nonneg x).eq_or_lt with heq | hx_pos
  · rw [← heq]
    exact mul_nonneg (Real.rpow_nonneg hK0 _) (Real.rpow_nonneg hB0 _)
  · have h1 : |x| ^ (1 - θ) ≤ K ^ (1 - θ) := Real.rpow_le_rpow hx_pos.le hxK (by linarith)
    have h2 : |x| ^ θ ≤ B ^ θ := Real.rpow_le_rpow hx_pos.le hxB hθ0.le
    calc |x| = |x| ^ ((1 - θ) + θ) := by ring_nf; rw [Real.rpow_one]
      _ = |x| ^ (1 - θ) * |x| ^ θ := Real.rpow_add hx_pos (1 - θ) θ
      _ ≤ K ^ (1 - θ) * B ^ θ := mul_le_mul h1 h2 (by positivity) (by positivity)

private lemma rpow_sq_eq {z : ℝ} (hz : 0 ≤ z) (q : ℝ) : (z ^ q) ^ 2 = z ^ (2 * q) := by
  rw [← Real.rpow_natCast (z ^ q) 2, ← Real.rpow_mul hz]
  congr 1; push_cast; ring

/-- Pointwise bound on the integrand difference in Lemma `lem:CtyEstJ`. -/
private lemma ctyEstJ_pointwise_bound {H α δ σ β M₀ M₁ M₂ : ℝ}
    (hHδ_pos : 0 < H - δ)
    (hσ0 : 0 < σ) (hσ_high : σ < 1) (hβ0 : 0 < β) (hβ_high : β < 1)
    (hM₀_nn : 0 ≤ M₀) (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    {φ u v : ℝ → ℝ} (hd1 : Differentiable ℝ φ) (hd2 : Differentiable ℝ (deriv φ))
    (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (hlip_φ : ∀ a b, |φ a - φ b| ≤ M₁ * |a - b|)
    (hlip_φ' : ∀ a b, |deriv φ a - deriv φ b| ≤ M₂ * |a - b|)
    (huv0 : u 0 = v 0)
    (huv_hol : HasFiniteHolder01 (H - δ) (fun t ↦ u t - v t))
    (hv_hol : HasFiniteHolder01 α v)
    (huv_le1 : holderSeminorm01 (H - δ) (fun t ↦ u t - v t) ≤ 1)
    {t s : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) t) :
    let N_uv := holderSeminorm01 (H - δ) (fun r ↦ u r - v r)
    let N_v := holderSeminorm01 α v
    let K_B := 4 * M₀ + M₁
    let K_C := 2 * M₀
    |((φ (u t) - φ (u s)) ^ 2 / |t - s| ^ (2 - 2 * H)) -
        ((φ (v t) - φ (v s)) ^ 2 / |t - s| ^ (2 - 2 * H))| ≤
      M₁ ^ 2 * N_uv ^ 2 * (t - s) ^ (4 * H - 2 - 2 * δ) +
      2 * M₁ * (K_B ^ (1 - σ) * (2 * M₁) ^ σ + K_C ^ (1 - σ) * M₁ ^ σ) *
        N_uv * N_v ^ σ * (t - s) ^ (3 * H - 2 - δ + σ * α) +
      (K_B ^ (2 - 2 * β) * M₂ ^ (2 * β) +
        2 * K_B ^ (1 - β) * M₂ ^ β * K_C ^ (1 - β) * M₁ ^ β) *
        N_uv ^ β * N_v ^ (2 * β) * (t - s) ^ (2 * β * α + 2 * H - 2) := by
  intro N_uv N_v K_B K_C
  have hN_uv_nn : 0 ≤ N_uv := holderSeminorm01_nonneg _ _
  have hN_v_nn : 0 ≤ N_v := holderSeminorm01_nonneg _ _
  have hK_B_nn : 0 ≤ K_B := by positivity
  have hK_C_nn : 0 ≤ K_C := by positivity
  have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, (hs.2.trans ht.2).le⟩
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hst : s < t := hs.2
  have hts_pos : 0 < t - s := sub_pos.mpr hst
  have huv_sup : ∀ r ∈ Icc (0 : ℝ) 1, |u r - v r| ≤ N_uv := fun r hr ↦ by
    have hsub : |(u r - v r) - (u 0 - v 0)| ≤ N_uv * |r - 0| ^ (H - δ) :=
      huv_hol.abs_sub_le ⟨le_rfl, zero_le_one⟩ hr
    rw [huv0, sub_self, sub_zero, sub_zero, abs_of_nonneg hr.1] at hsub
    have hr_pow : r ^ (H - δ) ≤ 1 := Real.rpow_le_one hr.1 hr.2 hHδ_pos.le
    calc |u r - v r| ≤ N_uv * r ^ (H - δ) := hsub
      _ ≤ N_uv * 1 := mul_le_mul_of_nonneg_left hr_pow hN_uv_nn
      _ = N_uv := mul_one _
  have hftc : ∀ a b : ℝ,
      φ b - φ a = (∫ θ in (0 : ℝ)..1, deriv φ (a + θ * (b - a))) * (b - a) := fun a b ↦ by
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r ↦ φ (a + r * (b - a))) (deriv φ (a + θ * (b - a)) * (b - a)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun r ↦ a + r * (b - a)) (b - a) θ := by
        simpa using ((hasDerivAt_id θ).mul_const (b - a)).const_add a
      exact (hd1.differentiableAt.hasDerivAt).comp θ h1
    have hint : IntervalIntegrable (fun θ ↦ deriv φ (a + θ * (b - a)) * (b - a)) volume 0 1 :=
      ((hd2.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
        continuous_const).intervalIntegrable 0 1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_mul_const] at h
    simp only [one_mul, zero_mul, add_zero, add_sub_cancel] at h
    exact h.symm
  set Iu : ℝ := ∫ θ in (0 : ℝ)..1, deriv φ (u s + θ * (u t - u s))
  set Iv : ℝ := ∫ θ in (0 : ℝ)..1, deriv φ (v s + θ * (v t - v s))
  set A_val : ℝ := Iu * ((u t - v t) - (u s - v s))
  set B_val : ℝ := (Iu - Iv) * (v t - v s)
  set C_val : ℝ := Iv * (v t - v s)
  have hIu_le : |Iu| ≤ M₁ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := M₁)
      (f := fun θ ↦ deriv φ (u s + θ * (u t - u s)))
      fun θ _ ↦ by rw [Real.norm_eq_abs]; exact hM₁ _
    rwa [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h
  have hIv_le : |Iv| ≤ M₁ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := M₁)
      (f := fun θ ↦ deriv φ (v s + θ * (v t - v s)))
      fun θ _ ↦ by rw [Real.norm_eq_abs]; exact hM₁ _
    rwa [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h
  have hA_le : |A_val| ≤ M₁ * N_uv * (t - s) ^ (H - δ) := by
    dsimp only [A_val]
    rw [abs_mul]
    have huv_inc := huv_hol.abs_sub_le hs_Icc ht_Icc
    rw [abs_of_pos hts_pos] at huv_inc
    calc |Iu| * |(u t - v t) - (u s - v s)|
        ≤ M₁ * (N_uv * (t - s) ^ (H - δ)) := mul_le_mul hIu_le huv_inc (abs_nonneg _) hM₁_nn
      _ = M₁ * N_uv * (t - s) ^ (H - δ) := by ring
  have hC_eq : C_val = φ (v t) - φ (v s) := (hftc (v s) (v t)).symm
  have hC_raw1 : |C_val| ≤ K_C := by
    rw [hC_eq]
    calc |φ (v t) - φ (v s)| ≤ |φ (v t)| + |φ (v s)| := abs_sub _ _
      _ ≤ M₀ + M₀ := add_le_add (hM₀ _) (hM₀ _)
      _ = K_C := by dsimp only [K_C]; ring
  have hC_raw2 : |C_val| ≤ M₁ * N_v * (t - s) ^ α := by
    rw [hC_eq]
    have hv_inc := hv_hol.abs_sub_le hs_Icc ht_Icc
    rw [abs_of_pos hts_pos] at hv_inc
    calc |φ (v t) - φ (v s)| ≤ M₁ * |v t - v s| := hlip_φ (v t) (v s)
      _ ≤ M₁ * (N_v * (t - s) ^ α) := mul_le_mul_of_nonneg_left hv_inc hM₁_nn
      _ = M₁ * N_v * (t - s) ^ α := by ring
  have hB_raw1 : |B_val| ≤ K_B := by
    have hident : B_val = (φ (u t) - φ (u s)) - (φ (v t) - φ (v s)) - A_val := by
      rw [hftc (u s) (u t), hftc (v s) (v t)]
      dsimp only [A_val, B_val, Iu, Iv]; ring
    have hA1 : |A_val| ≤ M₁ := by
      have hts1 : (t - s) ^ (H - δ) ≤ 1 :=
        Real.rpow_le_one hts_pos.le (by linarith [hs_Icc.1, ht_Icc.2]) hHδ_pos.le
      have h1 : M₁ * N_uv ≤ M₁ * 1 := mul_le_mul_of_nonneg_left huv_le1 hM₁_nn
      calc |A_val| ≤ M₁ * N_uv * (t - s) ^ (H - δ) := hA_le
        _ ≤ (M₁ * 1) * 1 := mul_le_mul h1 hts1 (Real.rpow_nonneg hts_pos.le _) (by positivity)
        _ = M₁ := by ring
    have hφ4 : |(φ (u t) - φ (u s)) - (φ (v t) - φ (v s))| ≤ 4 * M₀ := by
      calc |(φ (u t) - φ (u s)) - (φ (v t) - φ (v s))|
          ≤ |φ (u t) - φ (u s)| + |φ (v t) - φ (v s)| := abs_sub _ _
        _ ≤ (|φ (u t)| + |φ (u s)|) + (|φ (v t)| + |φ (v s)|) :=
              add_le_add (abs_sub _ _) (abs_sub _ _)
        _ ≤ (M₀ + M₀) + (M₀ + M₀) :=
              add_le_add (add_le_add (hM₀ _) (hM₀ _)) (add_le_add (hM₀ _) (hM₀ _))
        _ = 4 * M₀ := by ring
    rw [hident]
    exact (abs_sub _ _).trans (add_le_add hφ4 hA1)
  have hB_raw2 : |B_val| ≤ 2 * M₁ * N_v * (t - s) ^ α := by
    dsimp only [B_val]
    rw [abs_mul]
    have h2M : |Iu - Iv| ≤ 2 * M₁ := by linarith [abs_sub Iu Iv]
    have hv_inc := hv_hol.abs_sub_le hs_Icc ht_Icc
    rw [abs_of_pos hts_pos] at hv_inc
    calc |Iu - Iv| * |v t - v s|
        ≤ (2 * M₁) * (N_v * (t - s) ^ α) := mul_le_mul h2M hv_inc (abs_nonneg _) (by positivity)
      _ = 2 * M₁ * N_v * (t - s) ^ α := by ring
  have hB_raw3 : |B_val| ≤ M₂ * N_uv * N_v * (t - s) ^ α := by
    dsimp only [B_val]
    rw [abs_mul]
    have hint1 : IntervalIntegrable (fun θ ↦ deriv φ (u s + θ * (u t - u s))) volume 0 1 :=
      (hd2.continuous.comp (continuous_const.add
        (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun θ ↦ deriv φ (v s + θ * (v t - v s))) volume 0 1 :=
      (hd2.continuous.comp (continuous_const.add
        (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    have hdiff_int : |Iu - Iv| ≤ M₂ * N_uv := by
      dsimp only [Iu, Iv]
      rw [← intervalIntegral.integral_sub hint1 hint2]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
        (C := M₂ * N_uv)
        (f := fun θ ↦ deriv φ (u s + θ * (u t - u s)) - deriv φ (v s + θ * (v t - v s)))
        fun θ hθ ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hθ
          have hθ0 : 0 ≤ θ := hθ.1.le
          have hθ1 : θ ≤ 1 := hθ.2
          rw [Real.norm_eq_abs]
          have hlip := hlip_φ' (u s + θ * (u t - u s)) (v s + θ * (v t - v s))
          have hconv : |(u s + θ * (u t - u s)) - (v s + θ * (v t - v s))| ≤ N_uv := by
            rw [show (u s + θ * (u t - u s)) - (v s + θ * (v t - v s)) =
              (1 - θ) * (u s - v s) + θ * (u t - v t) by ring]
            calc |(1 - θ) * (u s - v s) + θ * (u t - v t)|
                ≤ |(1 - θ) * (u s - v s)| + |θ * (u t - v t)| := abs_add_le _ _
              _ = (1 - θ) * |u s - v s| + θ * |u t - v t| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
              _ ≤ (1 - θ) * N_uv + θ * N_uv :=
                    add_le_add (mul_le_mul_of_nonneg_left (huv_sup s hs_Icc) (by linarith))
                      (mul_le_mul_of_nonneg_left (huv_sup t ht_Icc) hθ0)
              _ = N_uv := by ring
          exact hlip.trans (mul_le_mul_of_nonneg_left hconv hM₂_nn)
      rwa [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h
    have hv_inc := hv_hol.abs_sub_le hs_Icc ht_Icc
    rw [abs_of_pos hts_pos] at hv_inc
    calc |Iu - Iv| * |v t - v s|
        ≤ (M₂ * N_uv) * (N_v * (t - s) ^ α) :=
          mul_le_mul hdiff_int hv_inc (abs_nonneg _) (by positivity)
      _ = M₂ * N_uv * N_v * (t - s) ^ α := by ring
  -- Expand `(φ(u t) - φ(u s))^2 - (φ(v t) - φ(v s))^2`:
  have hdiff_ident : (φ (u t) - φ (u s)) ^ 2 - (φ (v t) - φ (v s)) ^ 2 =
      A_val ^ 2 + 2 * A_val * B_val + 2 * A_val * C_val + B_val ^ 2 + 2 * B_val * C_val := by
    have hu_eq : φ (u t) - φ (u s) = A_val + B_val + C_val := by
      rw [hftc (u s) (u t)]
      dsimp only [A_val, B_val, C_val, Iu, Iv]; ring
    rw [hu_eq, ← hC_eq]; ring
  rw [← sub_div, abs_div, abs_of_pos hts_pos,
    abs_of_pos (Real.rpow_pos_of_pos hts_pos _), hdiff_ident]
  have h1 : A_val ^ 2 / (t - s) ^ (2 - 2 * H) ≤
      M₁ ^ 2 * N_uv ^ 2 * (t - s) ^ (4 * H - 2 - 2 * δ) := by
    have hA : A_val ^ 2 ≤ M₁ ^ 2 * N_uv ^ 2 * (t - s) ^ (2 * (H - δ)) := by
      have hsq := pow_le_pow_left₀ (abs_nonneg A_val) hA_le 2
      have habs : |A_val| ^ 2 = A_val ^ 2 := sq_abs A_val
      have hrhs : (M₁ * N_uv * (t - s) ^ (H - δ)) ^ 2 =
          M₁ ^ 2 * N_uv ^ 2 * (t - s) ^ (2 * (H - δ)) := by
        rw [mul_pow, mul_pow, rpow_sq_eq hts_pos.le]
      rwa [habs, hrhs] at hsq
    refine (div_le_div_of_nonneg_right hA
      (Real.rpow_pos_of_pos hts_pos (2 - 2 * H)).le).trans_eq ?_
    rw [mul_div_assoc, ← Real.rpow_sub hts_pos]
    congr 2; ring
  have hB_σ : |B_val| ≤ K_B ^ (1 - σ) * (2 * M₁) ^ σ * N_v ^ σ * (t - s) ^ (α * σ) := by
    have hb := abs_le_rpow_interp hσ0 hσ_high hK_B_nn (by positivity) hB_raw1 hB_raw2
    refine hb.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hts_pos.le _),
      Real.mul_rpow (by positivity) hN_v_nn, ← Real.rpow_mul hts_pos.le]
    ring
  have hC_σ : |C_val| ≤ K_C ^ (1 - σ) * M₁ ^ σ * N_v ^ σ * (t - s) ^ (α * σ) := by
    have hc := abs_le_rpow_interp hσ0 hσ_high hK_C_nn (by positivity) hC_raw1 hC_raw2
    refine hc.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hts_pos.le _),
      Real.mul_rpow hM₁_nn hN_v_nn, ← Real.rpow_mul hts_pos.le]
    ring
  have h23 : (2 * |A_val| * |B_val| + 2 * |A_val| * |C_val|) / (t - s) ^ (2 - 2 * H) ≤
      2 * M₁ * (K_B ^ (1 - σ) * (2 * M₁) ^ σ + K_C ^ (1 - σ) * M₁ ^ σ) *
        N_uv * N_v ^ σ * (t - s) ^ (3 * H - 2 - δ + σ * α) := by
    have hBC : |B_val| + |C_val| ≤
        (K_B ^ (1 - σ) * (2 * M₁) ^ σ + K_C ^ (1 - σ) * M₁ ^ σ) *
          N_v ^ σ * (t - s) ^ (α * σ) := by linarith
    have hA2 : 2 * |A_val| ≤ 2 * M₁ * N_uv * (t - s) ^ (H - δ) := by linarith
    have hnum : 2 * |A_val| * (|B_val| + |C_val|) ≤
        2 * M₁ * (K_B ^ (1 - σ) * (2 * M₁) ^ σ + K_C ^ (1 - σ) * M₁ ^ σ) *
          N_uv * N_v ^ σ * ((t - s) ^ (H - δ) * (t - s) ^ (α * σ)) := by
      calc 2 * |A_val| * (|B_val| + |C_val|)
          ≤ (2 * M₁ * N_uv * (t - s) ^ (H - δ)) *
              ((K_B ^ (1 - σ) * (2 * M₁) ^ σ + K_C ^ (1 - σ) * M₁ ^ σ) *
                N_v ^ σ * (t - s) ^ (α * σ)) :=
            mul_le_mul hA2 hBC (by positivity) (by positivity)
        _ = _ := by ring
    rw [show 2 * |A_val| * |B_val| + 2 * |A_val| * |C_val| =
      2 * |A_val| * (|B_val| + |C_val|) by ring]
    refine (div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hts_pos _).le).trans_eq ?_
    rw [← Real.rpow_add hts_pos, mul_div_assoc, ← Real.rpow_sub hts_pos]
    congr 2; ring
  have hB_β : |B_val| ≤
      K_B ^ (1 - β) * M₂ ^ β * N_uv ^ β * N_v ^ β * (t - s) ^ (α * β) := by
    have hb := abs_le_rpow_interp hβ0 hβ_high hK_B_nn (by positivity) hB_raw1 hB_raw3
    refine hb.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hts_pos.le _),
      Real.mul_rpow (by positivity) hN_v_nn, Real.mul_rpow hM₂_nn hN_uv_nn,
      ← Real.rpow_mul hts_pos.le]
    ring
  have hC_β : |C_val| ≤ K_C ^ (1 - β) * M₁ ^ β * N_v ^ β * (t - s) ^ (α * β) := by
    have hc := abs_le_rpow_interp hβ0 hβ_high hK_C_nn (by positivity) hC_raw1 hC_raw2
    refine hc.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hts_pos.le _),
      Real.mul_rpow hM₁_nn hN_v_nn, ← Real.rpow_mul hts_pos.le]
    ring
  have h45 : (B_val ^ 2 + 2 * |B_val| * |C_val|) / (t - s) ^ (2 - 2 * H) ≤
      (K_B ^ (2 - 2 * β) * M₂ ^ (2 * β) +
        2 * K_B ^ (1 - β) * M₂ ^ β * K_C ^ (1 - β) * M₁ ^ β) *
        N_uv ^ β * N_v ^ (2 * β) * (t - s) ^ (2 * β * α + 2 * H - 2) := by
    have hNuv_pow : N_uv ^ (2 * β) ≤ N_uv ^ β := by
      rcases hN_uv_nn.eq_or_lt with heq | hpos
      · rw [← heq, Real.zero_rpow (by positivity), Real.zero_rpow hβ0.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hpos huv_le1 (by linarith)
    have hB2 : B_val ^ 2 ≤
        K_B ^ (2 - 2 * β) * M₂ ^ (2 * β) * N_uv ^ β * N_v ^ (2 * β) * (t - s) ^ (2 * β * α) := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hB_β 2
      rw [sq_abs] at hsq
      have hrhs : (K_B ^ (1 - β) * M₂ ^ β * N_uv ^ β * N_v ^ β * (t - s) ^ (α * β)) ^ 2 =
          K_B ^ (2 - 2 * β) * M₂ ^ (2 * β) * N_uv ^ (2 * β) * N_v ^ (2 * β) *
            (t - s) ^ (2 * β * α) := by
        calc (K_B ^ (1 - β) * M₂ ^ β * N_uv ^ β * N_v ^ β * (t - s) ^ (α * β)) ^ 2
            = (K_B ^ (1 - β)) ^ 2 * (M₂ ^ β) ^ 2 * (N_uv ^ β) ^ 2 * (N_v ^ β) ^ 2 *
                ((t - s) ^ (α * β)) ^ 2 := by ring
          _ = K_B ^ (2 * (1 - β)) * M₂ ^ (2 * β) * N_uv ^ (2 * β) * N_v ^ (2 * β) *
                (t - s) ^ (2 * (α * β)) := by
                rw [rpow_sq_eq hK_B_nn, rpow_sq_eq hM₂_nn, rpow_sq_eq hN_uv_nn,
                  rpow_sq_eq hN_v_nn, rpow_sq_eq hts_pos.le]
          _ = _ := by
                rw [show (2 : ℝ) * (1 - β) = 2 - 2 * β by ring,
                  show (2 : ℝ) * (α * β) = 2 * β * α by ring]
      rw [hrhs] at hsq
      refine hsq.trans ?_
      have h1' : K_B ^ (2 - 2 * β) * M₂ ^ (2 * β) * N_uv ^ (2 * β) ≤
          K_B ^ (2 - 2 * β) * M₂ ^ (2 * β) * N_uv ^ β :=
        mul_le_mul_of_nonneg_left hNuv_pow (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1' (by positivity)) (by positivity)
    have hBC : 2 * |B_val| * |C_val| ≤
        2 * K_B ^ (1 - β) * M₂ ^ β * K_C ^ (1 - β) * M₁ ^ β *
          N_uv ^ β * N_v ^ (2 * β) * (t - s) ^ (2 * β * α) := by
      have hmul := mul_le_mul hB_β hC_β (abs_nonneg _) (by positivity)
      have h2mul := mul_le_mul_of_nonneg_left hmul zero_le_two
      have hNv : N_v ^ β * N_v ^ β = N_v ^ (2 * β) := by
        rcases hN_v_nn.eq_or_lt with heq | hpos
        · rw [← heq, Real.zero_rpow hβ0.ne', mul_zero, Real.zero_rpow (by positivity)]
        · rw [← Real.rpow_add hpos]; congr 1; ring
      have hts : (t - s) ^ (α * β) * (t - s) ^ (α * β) = (t - s) ^ (2 * β * α) := by
        rw [← Real.rpow_add hts_pos]; congr 1; ring
      calc 2 * |B_val| * |C_val|
          = 2 * (|B_val| * |C_val|) := by ring
        _ ≤ 2 * ((K_B ^ (1 - β) * M₂ ^ β * N_uv ^ β * N_v ^ β * (t - s) ^ (α * β)) *
              (K_C ^ (1 - β) * M₁ ^ β * N_v ^ β * (t - s) ^ (α * β))) := h2mul
        _ = 2 * K_B ^ (1 - β) * M₂ ^ β * K_C ^ (1 - β) * M₁ ^ β * N_uv ^ β *
              (N_v ^ β * N_v ^ β) * ((t - s) ^ (α * β) * (t - s) ^ (α * β)) := by ring
        _ = _ := by rw [hNv, hts]
    have hsum : B_val ^ 2 + 2 * |B_val| * |C_val| ≤
        (K_B ^ (2 - 2 * β) * M₂ ^ (2 * β) +
          2 * K_B ^ (1 - β) * M₂ ^ β * K_C ^ (1 - β) * M₁ ^ β) *
          N_uv ^ β * N_v ^ (2 * β) * (t - s) ^ (2 * β * α) := by linarith
    refine (div_le_div_of_nonneg_right hsum (Real.rpow_pos_of_pos hts_pos _).le).trans_eq ?_
    rw [mul_div_assoc, ← Real.rpow_sub hts_pos]
    congr 2; ring
  have htri : |A_val ^ 2 + 2 * A_val * B_val + 2 * A_val * C_val + B_val ^ 2 + 2 * B_val * C_val| ≤
      A_val ^ 2 + (2 * |A_val| * |B_val| + 2 * |A_val| * |C_val|) +
        (B_val ^ 2 + 2 * |B_val| * |C_val|) := by
    have ha1 := abs_add_le
      (A_val ^ 2 + 2 * A_val * B_val + 2 * A_val * C_val + B_val ^ 2) (2 * B_val * C_val)
    have ha2 := abs_add_le (A_val ^ 2 + 2 * A_val * B_val + 2 * A_val * C_val) (B_val ^ 2)
    have ha3 := abs_add_le (A_val ^ 2 + 2 * A_val * B_val) (2 * A_val * C_val)
    have ha4 := abs_add_le (A_val ^ 2) (2 * A_val * B_val)
    have hm1 : |2 * A_val * B_val| = 2 * |A_val| * |B_val| := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
    have hm2 : |2 * A_val * C_val| = 2 * |A_val| * |C_val| := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
    have hm3 : |2 * B_val * C_val| = 2 * |B_val| * |C_val| := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
    have hsq1 : |A_val ^ 2| = A_val ^ 2 := abs_of_nonneg (sq_nonneg _)
    have hsq2 : |B_val ^ 2| = B_val ^ 2 := abs_of_nonneg (sq_nonneg _)
    linarith
  refine (div_le_div_of_nonneg_right htri (Real.rpow_pos_of_pos hts_pos _).le).trans ?_
  rw [add_div, add_div]
  exact add_le_add (add_le_add h1 h23) h45

/-- **Lemma `lem:CtyEstJ`** (with zero-anchor `u 0 = v 0`): let `H < 1/2`,
`α ∈ (H + 1/2, 1)`, and let `φ : ℝ → ℝ` be `C²` with `|φ| ≤ M₀`, `|φ'| ≤ M₁`, `|φ''| ≤ M₂`.
For any parameters `δ, σ, β` satisfying `\label{eq:DGBCons}`:
* `0 < δ < 2H - 1/2` (note this implies `H > 1/4`),
* `max ((1 + δ - 3H) / α) 0 < σ < 1`,
* `(1 - 2H) / (2α) < β < 1`,
there exists `C > 0` depending only on `H, α, δ, σ, β, M₀, M₁, M₂` such that for all
continuous paths `u, v : ℝ → ℝ` on `[0, 1]` satisfying `u 0 = v 0`, `‖u - v‖_{H - δ} ≤ 1`,
and finite `α`-Hölder seminorm on `v`,
$$|J(u) - J(v)| \le C \bigl(\|u - v\|_{H-\delta}^2 + \|u - v\|_{H-\delta}\|v\|_\alpha^\sigma
  + \|u - v\|_{H-\delta}^\beta \|v\|_\alpha^{2\beta}\bigr).$$ -/
theorem sobolevTriFunctional_continuity_est {H α δ σ β M₀ M₁ M₂ : ℝ}
    (hH1 : H < 1 / 2)
    (hα0 : H + 1 / 2 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 2 * H - 1 / 2)
    (hσ_low : max ((1 + δ - 3 * H) / α) 0 < σ) (hσ_high : σ < 1)
    (hβ_low : (1 - 2 * H) / (2 * α) < β) (hβ_high : β < 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₀ : ∀ y : ℝ, |φ y| ≤ M₀) (hM₁ : ∀ y : ℝ, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y : ℝ, |deriv (deriv φ) y| ≤ M₂) :
    ∃ C > 0, ∀ u v : ℝ → ℝ,
      ContinuousOn u (Icc (0 : ℝ) 1) → ContinuousOn v (Icc (0 : ℝ) 1) →
      u 0 = v 0 →
      HasFiniteHolder01 (H - δ) (fun t ↦ u t - v t) →
      HasFiniteHolder01 α v →
      holderSeminorm01 (H - δ) (fun t ↦ u t - v t) ≤ 1 →
      |sobolevTriFunctional H φ u - sobolevTriFunctional H φ v| ≤
        C * (holderSeminorm01 (H - δ) (fun t ↦ u t - v t) ^ 2 +
          holderSeminorm01 (H - δ) (fun t ↦ u t - v t) * holderSeminorm01 α v ^ σ +
          holderSeminorm01 (H - δ) (fun t ↦ u t - v t) ^ β * holderSeminorm01 α v ^ (2 * β)) := by
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (φ 0)).trans (hM₀ 0)
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg (deriv φ 0)).trans (hM₁ 0)
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg (deriv (deriv φ) 0)).trans (hM₂ 0)
  have hα_pos : 0 < α := by linarith
  have hσ0 : 0 < σ := lt_of_le_of_lt (le_max_right _ _) hσ_low
  have hβ0 : 0 < β := lt_trans (div_pos (by linarith) (by linarith)) hβ_low
  have hHδ_pos : 0 < H - δ := by linarith
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ_c1 : ContDiff ℝ 1 (deriv φ) := by
    have hfd : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
    have hderiv_eq : deriv φ = fun x ↦ fderiv ℝ φ x 1 := funext fun _ ↦ rfl
    rw [hderiv_eq]
    exact hfd.clm_apply contDiff_const
  have hd2 : Differentiable ℝ (deriv φ) := hφ_c1.differentiable (by norm_num)
  have hlip_φ : ∀ a b : ℝ, |φ a - φ b| ≤ M₁ * |a - b| := fun a b ↦ by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
      (fun x _ ↦ hd1.differentiableAt) (fun x _ ↦ by simpa [Real.norm_eq_abs] using hM₁ x)
      convex_univ (mem_univ b) (mem_univ a)
    simpa [Real.norm_eq_abs] using h
  have hlip_φ' : ∀ a b : ℝ, |deriv φ a - deriv φ b| ≤ M₂ * |a - b| := fun a b ↦ by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
      (fun x _ ↦ hd2.differentiableAt) (fun x _ ↦ by simpa [Real.norm_eq_abs] using hM₂ x)
      convex_univ (mem_univ b) (mem_univ a)
    simpa [Real.norm_eq_abs] using h
  set p_AA : ℝ := 4 * H - 2 - 2 * δ
  set p_AB : ℝ := 3 * H - 2 - δ + σ * α
  set p_BB : ℝ := 2 * β * α + 2 * H - 2
  have hp_AA : -1 < p_AA := by dsimp only [p_AA]; linarith
  have hp_AB : -1 < p_AB := by
    dsimp only [p_AB]
    have h1 : (1 + δ - 3 * H) / α < σ := lt_of_le_of_lt (le_max_left _ _) hσ_low
    have h2 : 1 + δ - 3 * H < σ * α := (div_lt_iff₀ hα_pos).mp h1
    linarith
  have hp_BB : -1 < p_BB := by
    dsimp only [p_BB]
    have h1 : 1 - 2 * H < β * (2 * α) := (div_lt_iff₀ (by positivity)).mp hβ_low
    linarith
  set K_B : ℝ := 4 * M₀ + M₁
  set K_C : ℝ := 2 * M₀
  set I_AA : ℝ := 1 / ((p_AA + 1) * (p_AA + 2))
  set I_AB : ℝ := 1 / ((p_AB + 1) * (p_AB + 2))
  set I_BB : ℝ := 1 / ((p_BB + 1) * (p_BB + 2))
  set C₁ : ℝ := M₁ ^ 2 * I_AA
  set C₂ : ℝ := 2 * M₁ * (K_B ^ (1 - σ) * (2 * M₁) ^ σ + K_C ^ (1 - σ) * M₁ ^ σ) * I_AB
  set C₃ : ℝ := (K_B ^ (2 - 2 * β) * M₂ ^ (2 * β) +
      2 * K_B ^ (1 - β) * M₂ ^ β * K_C ^ (1 - β) * M₁ ^ β) * I_BB
  set C : ℝ := max 1 (max C₁ (max C₂ C₃))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun u v hu_cont hv_cont huv0 huv_hol hv_hol huv_le1 ↦ ?_⟩
  set N_uv : ℝ := holderSeminorm01 (H - δ) (fun t ↦ u t - v t)
  set N_v : ℝ := holderSeminorm01 α v
  have hN_uv_nn : 0 ≤ N_uv := holderSeminorm01_nonneg _ _
  have hN_v_nn : 0 ≤ N_v := holderSeminorm01_nonneg _ _
  have hv_hol_Hδ : HasFiniteHolder01 (H - δ) v := by
    obtain ⟨Cv, hCv, hvC⟩ := hv_hol
    refine ⟨Cv, hCv, fun s hs t ht ↦ ?_⟩
    have hd : |t - s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have hp : |t - s| ^ α ≤ |t - s| ^ (H - δ) := by
      rcases (abs_nonneg (t - s)).eq_or_lt with heq | hpos
      · rw [← heq, Real.zero_rpow hα_pos.ne', Real.zero_rpow hHδ_pos.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hd (by linarith)
    exact (hvC s hs t ht).trans (mul_le_mul_of_nonneg_left hp hCv)
  have hu_hol_Hδ : HasFiniteHolder01 (H - δ) u := by
    obtain ⟨Cuv, hCuv, huvC⟩ := huv_hol
    obtain ⟨Cv, hCv, hvC⟩ := hv_hol_Hδ
    refine ⟨Cuv + Cv, add_nonneg hCuv hCv, fun s hs t ht ↦ ?_⟩
    rw [show u t - u s = ((u t - v t) - (u s - v s)) + (v t - v s) by ring]
    calc |((u t - v t) - (u s - v s)) + (v t - v s)|
        ≤ |(u t - v t) - (u s - v s)| + |v t - v s| := abs_add_le _ _
      _ ≤ Cuv * |t - s| ^ (H - δ) + Cv * |t - s| ^ (H - δ) :=
            add_le_add (huvC s hs t ht) (hvC s hs t ht)
      _ = (Cuv + Cv) * |t - s| ^ (H - δ) := by ring
  have hu_outer := integrable_sobolevTriFunctional_outer hH1 hδ1 hM₁_nn hd1.continuous hlip_φ
    hu_cont hu_hol_Hδ
  have hv_outer := integrable_sobolevTriFunctional_outer hH1 hδ1 hM₁_nn hd1.continuous hlip_φ
    hv_cont hv_hol_Hδ
  set K₁ : ℝ := M₁ ^ 2 * N_uv ^ 2
  set K₂ : ℝ := 2 * M₁ * (K_B ^ (1 - σ) * (2 * M₁) ^ σ + K_C ^ (1 - σ) * M₁ ^ σ) * N_uv * N_v ^ σ
  set K₃ : ℝ := (K_B ^ (2 - 2 * β) * M₂ ^ (2 * β) +
      2 * K_B ^ (1 - β) * M₂ ^ β * K_C ^ (1 - β) * M₁ ^ β) * N_uv ^ β * N_v ^ (2 * β)
  have hi1 : IntegrableOn (fun t : ℝ ↦ K₁ * (t ^ (p_AA + 1) / (p_AA + 1))) (Ioo (0 : ℝ) 1) :=
    (((intervalIntegral.integrableOn_Ioo_rpow_iff (s := p_AA + 1) (t := 1)
      zero_lt_one).mpr (by linarith)).div_const (p_AA + 1)).const_mul K₁
  have hi2 : IntegrableOn (fun t : ℝ ↦ K₂ * (t ^ (p_AB + 1) / (p_AB + 1))) (Ioo (0 : ℝ) 1) :=
    (((intervalIntegral.integrableOn_Ioo_rpow_iff (s := p_AB + 1) (t := 1)
      zero_lt_one).mpr (by linarith)).div_const (p_AB + 1)).const_mul K₂
  have hi3 : IntegrableOn (fun t : ℝ ↦ K₃ * (t ^ (p_BB + 1) / (p_BB + 1))) (Ioo (0 : ℝ) 1) :=
    (((intervalIntegral.integrableOn_Ioo_rpow_iff (s := p_BB + 1) (t := 1)
      zero_lt_one).mpr (by linarith)).div_const (p_BB + 1)).const_mul K₃
  rw [sobolevTriFunctional_def, sobolevTriFunctional_def, ← integral_sub hu_outer hv_outer]
  have hnorm_le : |∫ t in Ioo (0 : ℝ) 1,
      ((fun t ↦ ∫ s in Ioo (0 : ℝ) t, (φ (u t) - φ (u s)) ^ 2 / |t - s| ^ (2 - 2 * H)) -
        (fun t ↦ ∫ s in Ioo (0 : ℝ) t, (φ (v t) - φ (v s)) ^ 2 / |t - s| ^ (2 - 2 * H))) t| ≤
      ∫ t in Ioo (0 : ℝ) 1,
        (K₁ * (t ^ (p_AA + 1) / (p_AA + 1)) +
          K₂ * (t ^ (p_AB + 1) / (p_AB + 1)) +
          K₃ * (t ^ (p_BB + 1) / (p_BB + 1))) := by
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
    have hdom_outer : IntegrableOn
        (fun t : ℝ ↦ K₁ * (t ^ (p_AA + 1) / (p_AA + 1)) +
          K₂ * (t ^ (p_AB + 1) / (p_AB + 1)) +
          K₃ * (t ^ (p_BB + 1) / (p_BB + 1))) (Ioo (0 : ℝ) 1) := (hi1.add hi2).add hi3
    refine setIntegral_mono_on (hu_outer.sub hv_outer).norm hdom_outer
      measurableSet_Ioo fun t ht ↦ ?_
    have hu_sl := integrable_sobolevTriFunctional_slice hH1 hδ1 hM₁_nn hd1.continuous hlip_φ
      hu_cont hu_hol_Hδ ht
    have hv_sl := integrable_sobolevTriFunctional_slice hH1 hδ1 hM₁_nn hd1.continuous hlip_φ
      hv_cont hv_hol_Hδ ht
    have hs1 : IntegrableOn (fun s ↦ K₁ * (t - s) ^ p_AA) (Ioo (0 : ℝ) t) :=
      (integrableOn_Ioo_sub_rpow hp_AA ht.1).const_mul K₁
    have hs2 : IntegrableOn (fun s ↦ K₂ * (t - s) ^ p_AB) (Ioo (0 : ℝ) t) :=
      (integrableOn_Ioo_sub_rpow hp_AB ht.1).const_mul K₂
    have hs3 : IntegrableOn (fun s ↦ K₃ * (t - s) ^ p_BB) (Ioo (0 : ℝ) t) :=
      (integrableOn_Ioo_sub_rpow hp_BB ht.1).const_mul K₃
    change ‖(∫ s in Ioo (0 : ℝ) t, (φ (u t) - φ (u s)) ^ 2 / |t - s| ^ (2 - 2 * H)) -
      (∫ s in Ioo (0 : ℝ) t, (φ (v t) - φ (v s)) ^ 2 / |t - s| ^ (2 - 2 * H))‖ ≤ _
    rw [← integral_sub hu_sl hv_sl]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom_s : IntegrableOn
        (fun s ↦ K₁ * (t - s) ^ p_AA + K₂ * (t - s) ^ p_AB + K₃ * (t - s) ^ p_BB)
        (Ioo (0 : ℝ) t) := (hs1.add hs2).add hs3
    have hmono_s := setIntegral_mono_on (hu_sl.sub hv_sl).norm hdom_s
      measurableSet_Ioo fun s hs ↦ by
        change ‖(φ (u t) - φ (u s)) ^ 2 / |t - s| ^ (2 - 2 * H) -
          (φ (v t) - φ (v s)) ^ 2 / |t - s| ^ (2 - 2 * H)‖ ≤
          K₁ * (t - s) ^ p_AA + K₂ * (t - s) ^ p_AB + K₃ * (t - s) ^ p_BB
        rw [Real.norm_eq_abs]
        exact ctyEstJ_pointwise_bound hHδ_pos hσ0 hσ_high hβ0 hβ_high
          hM₀_nn hM₁_nn hM₂_nn hd1 hd2 hM₀ hM₁ hlip_φ hlip_φ' huv0 huv_hol hv_hol huv_le1 ht hs
    refine hmono_s.trans_eq ?_
    rw [setIntegral_add3 hs1 hs2 hs3,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_Ioo_sub_rpow hp_AA ht.1, integral_Ioo_sub_rpow hp_AB ht.1,
      integral_Ioo_sub_rpow hp_BB ht.1]
  refine hnorm_le.trans ?_
  rw [setIntegral_add3 hi1 hi2 hi3,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_Ioo_rpow_div hp_AA, integral_Ioo_rpow_div hp_AB, integral_Ioo_rpow_div hp_BB]
  have hC₁_le : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₂_le : C₂ ≤ C :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hC₃_le : C₃ ≤ C :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have ht1 : K₁ * I_AA = C₁ * N_uv ^ 2 := by dsimp only [K₁, C₁]; ring
  have ht2 : K₂ * I_AB = C₂ * (N_uv * N_v ^ σ) := by dsimp only [K₂, C₂]; ring
  have ht3 : K₃ * I_BB = C₃ * (N_uv ^ β * N_v ^ (2 * β)) := by dsimp only [K₃, C₃]; ring
  change K₁ * I_AA + K₂ * I_AB + K₃ * I_BB ≤
    C * (N_uv ^ 2 + N_uv * N_v ^ σ + N_uv ^ β * N_v ^ (2 * β))
  rw [ht1, ht2, ht3]
  have hnn1 : 0 ≤ N_uv ^ 2 := sq_nonneg _
  have hnn2 : 0 ≤ N_uv * N_v ^ σ := mul_nonneg hN_uv_nn (Real.rpow_nonneg hN_v_nn _)
  have hnn3 : 0 ≤ N_uv ^ β * N_v ^ (2 * β) :=
    mul_nonneg (Real.rpow_nonneg hN_uv_nn _) (Real.rpow_nonneg hN_v_nn _)
  nlinarith

end ContinuityOfJ

end Papers.arxiv_2206_12161
