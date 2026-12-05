/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Hu, Zhengce Zhang, "Liouville--type
   Theorems for Steady MHD and Hall--MHD Equations in $\R^2 \times \T$", arXiv:2212.05809,
   https://arxiv.org/abs/2212.05809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiStar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2212_05809.Cylindrical

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cylindrical Poincaré Inequalities and Mean-Zero Identities

Formalizes Lemma 2.2, the vanishing `z`-mean and `(θ, z)`-mean
identities for `u^r` and `b^r` (`\eqref{eq: urbrmean=0}`, `\eqref{eq: urbrmean=0(1)}`), and the
azimuthal gradient bound for `u^r` when `u^θ` is axisymmetric (`\eqref{eq: DV'_estimate}`).

## Main declarations

* `Papers.arxiv_2212_05809.poincare_interval_zero_mean`:
  1D zero-mean Poincaré inequality `∫_0^1 f(z)^2 dz ≤ ∫_0^1 f'(z)^2 dz`.
* `Papers.arxiv_2212_05809.zero_theta_z_mean_cylRadialComp`:
  vanishing `(θ, z)`-mean of `u^r` (`\eqref{eq: urbrmean=0(1)}`).
* `Papers.arxiv_2212_05809.zero_z_mean_cylRadialComp`:
  vanishing `z`-mean of `u^r` when `u^θ` or `u^r` is axisymmetric (`\eqref{eq: urbrmean=0}`).
* `Papers.arxiv_2212_05809.poincare_annulus_radial`:
  Lemma 2.2, `‖u^r‖_{L^2(O_R)}^2 ≤ ‖∂_z u^r‖_{L^2(O_R)}^2`.
* `Papers.arxiv_2212_05809.integral_cylPartialTheta_cylRadialComp_sq_le`:
  sharp azimuthal bound `∫_0^{2π} (∂_θ u^r)^2 dθ ≤ r^2 ∫_0^{2π} |∇u|^2 dθ` when `u^θ` is
  axisymmetric.

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809):
* Lemma 2.2, `\eqref{eq: urbrmean=0}`, `\eqref{eq: Poincare}`:
  `poincare_interval_zero_mean`, `zero_z_mean_cylRadialComp`, `poincare_annulus_radial`.
* Section 3.1 (`\eqref{eq: DV'_estimate}`): `integral_cylPartialTheta_cylRadialComp_sq_le`.
* Section 3.3 (`\eqref{eq: urbrmean=0(1)}`): `zero_theta_z_mean_cylRadialComp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval

section PoincareAndMeanZero

private lemma continuous_intervalIntegral_pair {α : Type*} [TopologicalSpace α]
    {F : α × ℝ → ℝ} (hF : Continuous F) (a b : ℝ) :
    Continuous (fun x : α ↦ ∫ y in a..b, F (x, y)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y ↦ F (x, y)) hF a b

private lemma intervalIntegral_abs_le_sqrt_sq {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    ∫ t in a..b, |g t| ≤ Real.sqrt ((b - a) * ∫ t in a..b, g t ^ 2) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hba : 0 < b - a := sub_pos.2 hlt
  have hI2_nn : 0 ≤ ∫ t in a..b, g t ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg (g t)
  have hM_nn : 0 ≤ Real.sqrt ((b - a) * ∫ t in a..b, g t ^ 2) := Real.sqrt_nonneg _
  have hM_sq : Real.sqrt ((b - a) * ∫ t in a..b, g t ^ 2) ^ 2 =
      (b - a) * ∫ t in a..b, g t ^ 2 := Real.sq_sqrt (mul_nonneg hba.le hI2_nn)
  have hint_abs := hg.abs.intervalIntegrable_of_Icc (μ := volume) hab
  have hint_sq : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set Mε : ℝ := Real.sqrt ((b - a) * ∫ t in a..b, g t ^ 2) + ε
  have hMε_pos : 0 < Mε := by positivity
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ (Mε / (b - a)) ^ 2) volume a b :=
    intervalIntegrable_const
  have hint_le := intervalIntegral.integral_mono_on hab (hint_abs.const_mul (2 * (Mε / (b - a))))
    (hint_sq.add hint_c) fun t _ ↦ by
      have hsq : 0 ≤ (|g t| - Mε / (b - a)) ^ 2 := sq_nonneg _
      have habs : |g t| ^ 2 = g t ^ 2 := sq_abs (g t)
      nlinarith
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_sq hint_c,
    intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le hba.le
  have halg1 : (b - a) * (2 * (Mε / (b - a)) * ∫ t in a..b, |g t|) =
      2 * Mε * ∫ t in a..b, |g t| := by field_simp [hba.ne']
  have halg2 : (b - a) * ((∫ t in a..b, g t ^ 2) + (b - a) * (Mε / (b - a)) ^ 2) =
      (b - a) * (∫ t in a..b, g t ^ 2) + Mε ^ 2 := by field_simp [hba.ne']
  rw [halg1, halg2] at hmul
  have hM_le : Real.sqrt ((b - a) * ∫ t in a..b, g t ^ 2) ^ 2 ≤ Mε ^ 2 := by nlinarith
  nlinarith

private lemma intervalIntegral_swap_continuous {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    (∫ x in a..b, ∫ y in c..d, F (x, y)) = ∫ y in c..d, ∫ x in a..b, F (x, y) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab]
  have hint : Integrable F ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma doubleIntegral_mono {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hFG : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, F (x, y) ≤ G (x, y)) :
    (∫ x in a..b, ∫ y in c..d, F (x, y)) ≤ ∫ x in a..b, ∫ y in c..d, G (x, y) :=
  intervalIntegral.integral_mono_on hab
    ((continuous_intervalIntegral_pair hF c d).intervalIntegrable a b)
    ((continuous_intervalIntegral_pair hG c d).intervalIntegrable a b)
    fun x hx ↦ intervalIntegral.integral_mono_on hcd
      ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) c d)
      ((hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) c d)
      fun y hy ↦ hFG x hx y hy

private lemma intervalIntegral_abs_sub_le_of_subinterval {a u v b : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) {g : ℝ → ℝ}
    (hint : IntervalIntegrable (fun t ↦ |g t|) volume a b) :
    ∫ t in u..v, |g t| ≤ ∫ t in a..b, |g t| := by
  have hav : a ≤ v := hau.trans huv
  have hab : a ≤ b := hav.trans hvb
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_of_le hau ▸ uIcc_of_le hab ▸ Icc_subset_Icc_right (huv.trans hvb)))
    (hint.mono_set (uIcc_of_le huv ▸ uIcc_of_le hab ▸ Icc_subset_Icc hau hvb))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_of_le hav ▸ uIcc_of_le hab ▸ Icc_subset_Icc_right hvb))
    (hint.mono_set (uIcc_of_le hvb ▸ uIcc_of_le hab ▸ Icc_subset_Icc_left hav))
  have hnn1 : 0 ≤ ∫ t in a..u, |g t| :=
    intervalIntegral.integral_nonneg hau fun t _ ↦ abs_nonneg _
  have hnn2 : 0 ≤ ∫ t in v..b, |g t| :=
    intervalIntegral.integral_nonneg hvb fun t _ ↦ abs_nonneg _
  linarith

private lemma intervalIntegral_diff_abs_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ ∫ t in a..b, |g t| := by
  have hint_g := hg_cont.intervalIntegrable_of_Icc (μ := volume) hab
  have hint_abs : IntervalIntegrable (fun t ↦ |g t|) volume a b :=
    hg_cont.abs.intervalIntegrable_of_Icc (μ := volume) hab
  rcases le_total y x with hyx | hxy
  · have hsub : Icc y x ⊆ Icc a b := Icc_subset_Icc hy.1 hx.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hyx (hf_cont.mono hsub)
      (fun t ht ↦ hderiv t ⟨lt_of_le_of_lt hy.1 ht.1, lt_of_lt_of_le ht.2 hx.2⟩)
      (hint_g.mono_set (uIcc_of_le hyx ▸ uIcc_of_le hab ▸ hsub))
    rw [← hftc]
    exact (intervalIntegral.abs_integral_le_integral_abs hyx).trans
      (intervalIntegral_abs_sub_le_of_subinterval hy.1 hyx hx.2 hint_abs)
  · have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy (hf_cont.mono hsub)
      (fun t ht ↦ hderiv t ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩)
      (hint_g.mono_set (uIcc_of_le hxy ▸ uIcc_of_le hab ▸ hsub))
    rw [abs_sub_comm, ← hftc]
    exact (intervalIntegral.abs_integral_le_integral_abs hxy).trans
      (intervalIntegral_abs_sub_le_of_subinterval hx.1 hxy hy.2 hint_abs)

/-- **1D zero-mean Poincaré inequality on `[0, 1]`**: if `f` is `C¹` on `[0, 1]` and
`∫_0^1 f(z) dz = 0`, then `∫_0^1 f(z)^2 dz ≤ ∫_0^1 f'(z)^2 dz`. -/
theorem poincare_interval_zero_mean {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hmean : ∫ z in (0 : ℝ)..1, f z = 0) :
    ∫ z in (0 : ℝ)..1, f z ^ 2 ≤ ∫ z in (0 : ℝ)..1, deriv f z ^ 2 := by
  let g : ℝ → ℝ := derivWithin f (Icc 0 1)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hderiv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g z) z := fun z hz ↦ by
    have hd : HasDerivAt f (deriv f z) z :=
      ((hf.differentiableOn one_ne_zero z (Ioo_subset_Icc_self hz)).differentiableAt
        (Icc_mem_nhds hz.1 hz.2)).hasDerivAt
    rwa [show g z = deriv f z from derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)]
  have hcs : ∫ t in (0 : ℝ)..1, |g t| ≤ Real.sqrt (∫ t in (0 : ℝ)..1, g t ^ 2) := by
    simpa using intervalIntegral_abs_le_sqrt_sq zero_le_one hg_cont
  have hI2_nn : 0 ≤ ∫ t in (0 : ℝ)..1, g t ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg (g t)
  have hpt_sq : ∀ z ∈ Icc (0 : ℝ) 1, f z ^ 2 ≤ ∫ t in (0 : ℝ)..1, g t ^ 2 := fun z hz ↦ by
    have hfz : f z = ∫ w in (0 : ℝ)..1, (f z - f w) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hf.continuousOn.intervalIntegrable_of_Icc (μ := volume) zero_le_one),
        intervalIntegral.integral_const, smul_eq_mul, hmean]
      ring
    have habs_fz : |f z| ≤ Real.sqrt (∫ t in (0 : ℝ)..1, g t ^ 2) := by
      rw [hfz]
      have hint_diff : IntervalIntegrable (fun w ↦ f z - f w) volume 0 1 :=
        intervalIntegrable_const.sub
          (hf.continuousOn.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      calc |∫ w in (0 : ℝ)..1, (f z - f w)|
          ≤ ∫ w in (0 : ℝ)..1, |f z - f w| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ _w in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, |g t| :=
            intervalIntegral.integral_mono_on zero_le_one hint_diff.abs intervalIntegrable_const
              fun w hw ↦
                intervalIntegral_diff_abs_le zero_le_one hf.continuousOn hg_cont hderiv hz hw
        _ = ∫ t in (0 : ℝ)..1, |g t| := by simp
        _ ≤ Real.sqrt (∫ t in (0 : ℝ)..1, g t ^ 2) := hcs
    calc f z ^ 2 = |f z| ^ 2 := (sq_abs (f z)).symm
      _ ≤ Real.sqrt (∫ t in (0 : ℝ)..1, g t ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_fz 2
      _ = ∫ t in (0 : ℝ)..1, g t ^ 2 := Real.sq_sqrt hI2_nn
  have hle_g : ∫ z in (0 : ℝ)..1, f z ^ 2 ≤ ∫ t in (0 : ℝ)..1, g t ^ 2 := by
    calc ∫ z in (0 : ℝ)..1, f z ^ 2
        ≤ ∫ _z in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, g t ^ 2 :=
          intervalIntegral.integral_mono_on zero_le_one
            ((hf.continuousOn.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
            intervalIntegrable_const hpt_sq
      _ = ∫ t in (0 : ℝ)..1, g t ^ 2 := by simp
  have hge_deriv : (∫ t in (0 : ℝ)..1, g t ^ 2) = ∫ t in (0 : ℝ)..1, deriv f t ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_iff.2 (by simp : volume {t : ℝ | ¬t ≠ 1} = 0)] with t ht1 ht_mem
    have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht1⟩
    rw [show g t = deriv f t from derivWithin_of_mem_nhds (Icc_mem_nhds ht_ioo.1 ht_ioo.2)]
  exact hle_g.trans_eq hge_deriv

private abbrev e3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)

private lemma contDiff_cylPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r θ z : E → ℝ} (hr : ContDiff ℝ ∞ r) (hθ : ContDiff ℝ ∞ θ) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun p ↦ cylPoint (r p) (θ p) (z p)) := by
  have heq : (fun p ↦ cylPoint (r p) (θ p) (z p)) =
      fun p ↦ (r p * Real.cos (θ p)) • e3 0 + (r p * Real.sin (θ p)) • e3 1 + (z p) • e3 2 := by
    funext p; ext i; fin_cases i <;> simp [cylPoint_def, vec3_apply, e3, EuclideanSpace.single]
  rw [heq]
  exact (((hr.mul (Real.contDiff_cos.comp hθ)).smul contDiff_const).add
    ((hr.mul (Real.contDiff_sin.comp hθ)).smul contDiff_const)).add (hz.smul contDiff_const)

private lemma contDiff_cylRadialComp
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r θ z : E → ℝ} (hr : ContDiff ℝ ∞ r) (hθ : ContDiff ℝ ∞ θ) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun p ↦ cylRadialComp u (r p) (θ p) (z p)) := by
  have hpt := contDiff_cylPoint hr hθ hz
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp (hu.comp hpt) |>.mul
    (Real.contDiff_cos.comp hθ)).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp (hu.comp hpt) |>.mul
      (Real.contDiff_sin.comp hθ))

private lemma contDiff_cylSwirlComp
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r θ z : E → ℝ} (hr : ContDiff ℝ ∞ r) (hθ : ContDiff ℝ ∞ θ) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun p ↦ cylSwirlComp u (r p) (θ p) (z p)) := by
  have hpt := contDiff_cylPoint hr hθ hz
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp (hu.comp hpt) |>.neg.mul
    (Real.contDiff_sin.comp hθ)).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp (hu.comp hpt) |>.mul
      (Real.contDiff_cos.comp hθ))

private lemma continuous_vecPartialDeriv
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u)
    (i j : Fin 3) :
    Continuous (fun x ↦ vecPartialDeriv i u x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)

private lemma continuous_cylPoint_prod3 :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ cylPoint p.1.1 p.1.2 p.2) :=
  (contDiff_cylPoint (contDiff_fst.comp contDiff_fst)
    (contDiff_snd.comp contDiff_fst) contDiff_snd).continuous

private lemma deriv_cylRadialComp_r_eq
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    deriv (fun ρ ↦ cylRadialComp u ρ θ z) r =
      (vecPartialDeriv 0 u (cylPoint r θ z) 0 * Real.cos θ +
          vecPartialDeriv 1 u (cylPoint r θ z) 0 * Real.sin θ) * Real.cos θ +
        (vecPartialDeriv 0 u (cylPoint r θ z) 1 * Real.cos θ +
          vecPartialDeriv 1 u (cylPoint r θ z) 1 * Real.sin θ) * Real.sin θ := by
  have hc0 : DifferentiableAt ℝ (fun ρ ↦ u (cylPoint ρ θ z) 0) r :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp
      (hu.comp (contDiff_cylPoint contDiff_id contDiff_const contDiff_const))).differentiable
      (by simp) r
  have hc1 : DifferentiableAt ℝ (fun ρ ↦ u (cylPoint ρ θ z) 1) r :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp
      (hu.comp (contDiff_cylPoint contDiff_id contDiff_const contDiff_const))).differentiable
      (by simp) r
  have h0 : deriv (fun ρ ↦ u (cylPoint ρ θ z) 0) r =
      Real.cos θ * vecPartialDeriv 0 u (cylPoint r θ z) 0 +
      Real.sin θ * vecPartialDeriv 1 u (cylPoint r θ z) 0 := by
    have hd := deriv_cylPoint_r (f := fun y ↦ u y 0)
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hu).differentiable (by simp) _)
      (r := r) (θ := θ) (z := z)
    rw [hd, vecPartialDeriv_coord (hu.differentiable (by simp) _) 0 0,
      vecPartialDeriv_coord (hu.differentiable (by simp) _) 1 0]
  have h1 : deriv (fun ρ ↦ u (cylPoint ρ θ z) 1) r =
      Real.cos θ * vecPartialDeriv 0 u (cylPoint r θ z) 1 +
      Real.sin θ * vecPartialDeriv 1 u (cylPoint r θ z) 1 := by
    have hd := deriv_cylPoint_r (f := fun y ↦ u y 1)
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hu).differentiable (by simp) _)
      (r := r) (θ := θ) (z := z)
    rw [hd, vecPartialDeriv_coord (hu.differentiable (by simp) _) 0 1,
      vecPartialDeriv_coord (hu.differentiable (by simp) _) 1 1]
  change deriv (fun ρ ↦ u (cylPoint ρ θ z) 0 * Real.cos θ +
    u (cylPoint ρ θ z) 1 * Real.sin θ) r = _
  rw [deriv_fun_add (hc0.mul_const _) (hc1.mul_const _),
    deriv_mul_const_field, deriv_mul_const_field, h0, h1]
  ring

private lemma deriv_cylRadialComp_theta_eq
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    deriv (fun φ ↦ cylRadialComp u r φ z) θ =
      r * (-(vecPartialDeriv 0 u (cylPoint r θ z) 0 * Real.cos θ +
          vecPartialDeriv 0 u (cylPoint r θ z) 1 * Real.sin θ) * Real.sin θ +
        (vecPartialDeriv 1 u (cylPoint r θ z) 0 * Real.cos θ +
          vecPartialDeriv 1 u (cylPoint r θ z) 1 * Real.sin θ) * Real.cos θ) +
        cylSwirlComp u r θ z := by
  have hc0 : DifferentiableAt ℝ (fun φ ↦ u (cylPoint r φ z) 0) θ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp
      (hu.comp (contDiff_cylPoint contDiff_const contDiff_id contDiff_const))).differentiable
      (by simp) θ
  have hc1 : DifferentiableAt ℝ (fun φ ↦ u (cylPoint r φ z) 1) θ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp
      (hu.comp (contDiff_cylPoint contDiff_const contDiff_id contDiff_const))).differentiable
      (by simp) θ
  have h0 : deriv (fun φ ↦ u (cylPoint r φ z) 0) θ =
      -r * Real.sin θ * vecPartialDeriv 0 u (cylPoint r θ z) 0 +
      r * Real.cos θ * vecPartialDeriv 1 u (cylPoint r θ z) 0 := by
    have hd := deriv_cylPoint_theta (f := fun y ↦ u y 0)
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hu).differentiable (by simp) _)
      (r := r) (θ := θ) (z := z)
    rw [hd, vecPartialDeriv_coord (hu.differentiable (by simp) _) 0 0,
      vecPartialDeriv_coord (hu.differentiable (by simp) _) 1 0]
  have h1 : deriv (fun φ ↦ u (cylPoint r φ z) 1) θ =
      -r * Real.sin θ * vecPartialDeriv 0 u (cylPoint r θ z) 1 +
      r * Real.cos θ * vecPartialDeriv 1 u (cylPoint r θ z) 1 := by
    have hd := deriv_cylPoint_theta (f := fun y ↦ u y 1)
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hu).differentiable (by simp) _)
      (r := r) (θ := θ) (z := z)
    rw [hd, vecPartialDeriv_coord (hu.differentiable (by simp) _) 0 1,
      vecPartialDeriv_coord (hu.differentiable (by simp) _) 1 1]
  change deriv (fun φ ↦ u (cylPoint r φ z) 0 * Real.cos φ +
    u (cylPoint r φ z) 1 * Real.sin φ) θ = _
  rw [deriv_fun_add (hc0.fun_mul Real.differentiableAt_cos)
      (hc1.fun_mul Real.differentiableAt_sin),
    deriv_fun_mul hc0 Real.differentiableAt_cos, deriv_fun_mul hc1 Real.differentiableAt_sin,
    Real.deriv_cos, Real.deriv_sin, h0, h1]
  simp only [cylSwirlComp_def]
  ring

private lemma deriv_cylRadialComp_z_eq
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    deriv (fun ζ ↦ cylRadialComp u r θ ζ) z =
      vecPartialDeriv 2 u (cylPoint r θ z) 0 * Real.cos θ +
        vecPartialDeriv 2 u (cylPoint r θ z) 1 * Real.sin θ := by
  have hc0 : DifferentiableAt ℝ (fun ζ ↦ u (cylPoint r θ ζ) 0) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp
      (hu.comp (contDiff_cylPoint contDiff_const contDiff_const contDiff_id))).differentiable
      (by simp) z
  have hc1 : DifferentiableAt ℝ (fun ζ ↦ u (cylPoint r θ ζ) 1) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp
      (hu.comp (contDiff_cylPoint contDiff_const contDiff_const contDiff_id))).differentiable
      (by simp) z
  have h0 : deriv (fun ζ ↦ u (cylPoint r θ ζ) 0) z =
      vecPartialDeriv 2 u (cylPoint r θ z) 0 := by
    have hd := deriv_cylPoint_z (f := fun y ↦ u y 0)
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hu).differentiable (by simp) _)
      (r := r) (θ := θ) (z := z)
    rw [hd, vecPartialDeriv_coord (hu.differentiable (by simp) _) 2 0]
  have h1 : deriv (fun ζ ↦ u (cylPoint r θ ζ) 1) z =
      vecPartialDeriv 2 u (cylPoint r θ z) 1 := by
    have hd := deriv_cylPoint_z (f := fun y ↦ u y 1)
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hu).differentiable (by simp) _)
      (r := r) (θ := θ) (z := z)
    rw [hd, vecPartialDeriv_coord (hu.differentiable (by simp) _) 2 1]
  change deriv (fun ζ ↦ u (cylPoint r θ ζ) 0 * Real.cos θ +
    u (cylPoint r θ ζ) 1 * Real.sin θ) z = _
  rw [deriv_fun_add (hc0.mul_const _) (hc1.mul_const _),
    deriv_mul_const_field, deriv_mul_const_field, h0, h1]

private lemma deriv_cylSwirlComp_theta_eq
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (r θ z : ℝ) :
    deriv (fun φ ↦ cylSwirlComp u r φ z) θ =
      r * ((vecPartialDeriv 0 u (cylPoint r θ z) 0 * Real.sin θ -
          vecPartialDeriv 1 u (cylPoint r θ z) 0 * Real.cos θ) * Real.sin θ +
        (-vecPartialDeriv 0 u (cylPoint r θ z) 1 * Real.sin θ +
          vecPartialDeriv 1 u (cylPoint r θ z) 1 * Real.cos θ) * Real.cos θ) -
        cylRadialComp u r θ z := by
  have hc0 : DifferentiableAt ℝ (fun φ ↦ u (cylPoint r φ z) 0) θ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp
      (hu.comp (contDiff_cylPoint contDiff_const contDiff_id contDiff_const))).differentiable
      (by simp) θ
  have hc1 : DifferentiableAt ℝ (fun φ ↦ u (cylPoint r φ z) 1) θ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp
      (hu.comp (contDiff_cylPoint contDiff_const contDiff_id contDiff_const))).differentiable
      (by simp) θ
  have h0 : deriv (fun φ ↦ u (cylPoint r φ z) 0) θ =
      -r * Real.sin θ * vecPartialDeriv 0 u (cylPoint r θ z) 0 +
      r * Real.cos θ * vecPartialDeriv 1 u (cylPoint r θ z) 0 := by
    have hd := deriv_cylPoint_theta (f := fun y ↦ u y 0)
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hu).differentiable (by simp) _)
      (r := r) (θ := θ) (z := z)
    rw [hd, vecPartialDeriv_coord (hu.differentiable (by simp) _) 0 0,
      vecPartialDeriv_coord (hu.differentiable (by simp) _) 1 0]
  have h1 : deriv (fun φ ↦ u (cylPoint r φ z) 1) θ =
      -r * Real.sin θ * vecPartialDeriv 0 u (cylPoint r θ z) 1 +
      r * Real.cos θ * vecPartialDeriv 1 u (cylPoint r θ z) 1 := by
    have hd := deriv_cylPoint_theta (f := fun y ↦ u y 1)
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hu).differentiable (by simp) _)
      (r := r) (θ := θ) (z := z)
    rw [hd, vecPartialDeriv_coord (hu.differentiable (by simp) _) 0 1,
      vecPartialDeriv_coord (hu.differentiable (by simp) _) 1 1]
  change deriv (fun φ ↦ -u (cylPoint r φ z) 0 * Real.sin φ +
    u (cylPoint r φ z) 1 * Real.cos φ) θ = _
  rw [deriv_fun_add (hc0.fun_neg.fun_mul Real.differentiableAt_sin)
      (hc1.fun_mul Real.differentiableAt_cos),
    deriv_fun_mul hc0.fun_neg Real.differentiableAt_sin,
    deriv_fun_mul hc1 Real.differentiableAt_cos,
    deriv.fun_neg, Real.deriv_sin, Real.deriv_cos, h0, h1]
  simp only [cylRadialComp_def]
  ring

private lemma continuous_deriv_cylRadialComp_r
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ deriv (fun ρ ↦ cylRadialComp u ρ p.1.2 p.2) p.1.1) := by
  have heq : (fun p : (ℝ × ℝ) × ℝ ↦ deriv (fun ρ ↦ cylRadialComp u ρ p.1.2 p.2) p.1.1) =
      fun p ↦
        (vecPartialDeriv 0 u (cylPoint p.1.1 p.1.2 p.2) 0 * Real.cos p.1.2 +
            vecPartialDeriv 1 u (cylPoint p.1.1 p.1.2 p.2) 0 * Real.sin p.1.2) * Real.cos p.1.2 +
          (vecPartialDeriv 0 u (cylPoint p.1.1 p.1.2 p.2) 1 * Real.cos p.1.2 +
            vecPartialDeriv 1 u (cylPoint p.1.1 p.1.2 p.2) 1 * Real.sin p.1.2) * Real.sin p.1.2 :=
    funext fun p ↦ deriv_cylRadialComp_r_eq hu p.1.1 p.1.2 p.2
  rw [heq]
  have hpt := continuous_cylPoint_prod3
  have hth : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) := continuous_snd.comp continuous_fst
  have hcos := Real.continuous_cos.comp hth
  have hsin := Real.continuous_sin.comp hth
  exact ((((continuous_vecPartialDeriv hu 0 0).comp hpt).mul hcos).add
    (((continuous_vecPartialDeriv hu 1 0).comp hpt).mul hsin) |>.mul hcos).add
    ((((continuous_vecPartialDeriv hu 0 1).comp hpt).mul hcos).add
      (((continuous_vecPartialDeriv hu 1 1).comp hpt).mul hsin) |>.mul hsin)

private lemma continuous_deriv_cylRadialComp_theta
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ deriv (fun φ ↦ cylRadialComp u p.1.1 φ p.2) p.1.2) := by
  have heq : (fun p : (ℝ × ℝ) × ℝ ↦ deriv (fun φ ↦ cylRadialComp u p.1.1 φ p.2) p.1.2) =
      fun p ↦
        p.1.1 * (-(vecPartialDeriv 0 u (cylPoint p.1.1 p.1.2 p.2) 0 * Real.cos p.1.2 +
            vecPartialDeriv 0 u (cylPoint p.1.1 p.1.2 p.2) 1 * Real.sin p.1.2) * Real.sin p.1.2 +
          (vecPartialDeriv 1 u (cylPoint p.1.1 p.1.2 p.2) 0 * Real.cos p.1.2 +
            vecPartialDeriv 1 u (cylPoint p.1.1 p.1.2 p.2) 1 * Real.sin p.1.2) * Real.cos p.1.2) +
          cylSwirlComp u p.1.1 p.1.2 p.2 :=
    funext fun p ↦ deriv_cylRadialComp_theta_eq hu p.1.1 p.1.2 p.2
  rw [heq]
  have hpt := continuous_cylPoint_prod3
  have hth : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) := continuous_snd.comp continuous_fst
  have hcos := Real.continuous_cos.comp hth
  have hsin := Real.continuous_sin.comp hth
  have hsw := (contDiff_cylSwirlComp hu (contDiff_fst.comp contDiff_fst)
    (contDiff_snd.comp contDiff_fst) contDiff_snd).continuous
  exact ((continuous_fst.comp continuous_fst).mul
    (((((continuous_vecPartialDeriv hu 0 0).comp hpt).mul hcos).add
      (((continuous_vecPartialDeriv hu 0 1).comp hpt).mul hsin)).neg.mul hsin |>.add
      ((((continuous_vecPartialDeriv hu 1 0).comp hpt).mul hcos).add
        (((continuous_vecPartialDeriv hu 1 1).comp hpt).mul hsin) |>.mul hcos))).add hsw

private lemma continuous_deriv_cylRadialComp_z
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ deriv (fun ζ ↦ cylRadialComp u p.1.1 p.1.2 ζ) p.2) := by
  have heq : (fun p : (ℝ × ℝ) × ℝ ↦ deriv (fun ζ ↦ cylRadialComp u p.1.1 p.1.2 ζ) p.2) =
      fun p ↦
        vecPartialDeriv 2 u (cylPoint p.1.1 p.1.2 p.2) 0 * Real.cos p.1.2 +
          vecPartialDeriv 2 u (cylPoint p.1.1 p.1.2 p.2) 1 * Real.sin p.1.2 :=
    funext fun p ↦ deriv_cylRadialComp_z_eq hu p.1.1 p.1.2 p.2
  rw [heq]
  have hpt := continuous_cylPoint_prod3
  have hth : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) := continuous_snd.comp continuous_fst
  exact (((continuous_vecPartialDeriv hu 2 0).comp hpt).mul (Real.continuous_cos.comp hth)).add
    (((continuous_vecPartialDeriv hu 2 1).comp hpt).mul (Real.continuous_sin.comp hth))

private lemma continuous_deriv_cylSwirlComp_theta
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) (r : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun φ ↦ cylSwirlComp u r φ p.2) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun φ ↦ cylSwirlComp u r φ p.2) p.1) =
      fun p ↦
        r * ((vecPartialDeriv 0 u (cylPoint r p.1 p.2) 0 * Real.sin p.1 -
            vecPartialDeriv 1 u (cylPoint r p.1 p.2) 0 * Real.cos p.1) * Real.sin p.1 +
          (-vecPartialDeriv 0 u (cylPoint r p.1 p.2) 1 * Real.sin p.1 +
            vecPartialDeriv 1 u (cylPoint r p.1 p.2) 1 * Real.cos p.1) * Real.cos p.1) -
          cylRadialComp u r p.1 p.2 :=
    funext fun p ↦ deriv_cylSwirlComp_theta_eq hu r p.1 p.2
  rw [heq]
  have hpt : Continuous (fun p : ℝ × ℝ ↦ cylPoint r p.1 p.2) :=
    (contDiff_cylPoint (contDiff_const (c := r)) contDiff_fst contDiff_snd).continuous
  have hcos := Real.continuous_cos.comp (continuous_fst : Continuous (fun p : ℝ × ℝ ↦ p.1))
  have hsin := Real.continuous_sin.comp (continuous_fst : Continuous (fun p : ℝ × ℝ ↦ p.1))
  have hur :=
    (contDiff_cylRadialComp hu (contDiff_const (c := r)) contDiff_fst contDiff_snd).continuous
  exact (continuous_const.mul
    (((((continuous_vecPartialDeriv hu 0 0).comp hpt).mul hsin).sub
      (((continuous_vecPartialDeriv hu 1 0).comp hpt).mul hcos) |>.mul hsin).add
      (((((continuous_vecPartialDeriv hu 0 1).comp hpt).neg.mul hsin).add
        (((continuous_vecPartialDeriv hu 1 1).comp hpt).mul hcos)) |>.mul hcos))).sub hur

private lemma hasDerivAt_intervalIntegral_unit_param {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..1, F (x, s))
      (∫ s in (0 : ℝ)..1, deriv (fun y ↦ F (y, s)) x₀) x₀ := by
  have hcont : Continuous (fun s : ℝ ↦ fderiv ℝ (fun y ↦ F (y, s)) x₀) := by
    have heq : (fun s : ℝ ↦ fderiv ℝ (fun y ↦ F (y, s)) x₀) =
        fun s : ℝ ↦ (fderiv ℝ F (x₀, s)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
      funext s
      exact ((hF.differentiable (by simp) (x₀, s)).hasFDerivAt.comp x₀
        ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const s x₀))).fderiv
    rw [heq]
    exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp
      ((hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id))
  refine (TauCeti.PDE.hasFDerivAt_intervalIntegral_unit hF x₀).hasDerivAt.congr_deriv ?_
  have hcomm := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 1)
  simpa [ContinuousLinearMap.apply_apply] using hcomm.symm

private lemma deriv_r_zMean_cylRadialComp_add_zMean_deriv_swirl
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hper : IsPeriodicInZ u) (hdiv : ∀ x, divergence3 u x = 0)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    deriv (fun ρ ↦ ρ * ∫ z in (0 : ℝ)..1, cylRadialComp u ρ θ z) r +
      ∫ z in (0 : ℝ)..1, deriv (fun φ ↦ cylSwirlComp u r φ z) θ = 0 := by
  have hG_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ cylRadialComp u p.1 θ p.2) :=
    contDiff_cylRadialComp hu contDiff_fst contDiff_const contDiff_snd
  have hd_int : HasDerivAt (fun ρ ↦ ∫ z in (0 : ℝ)..1, cylRadialComp u ρ θ z)
      (∫ z in (0 : ℝ)..1, deriv (fun ρ ↦ cylRadialComp u ρ θ z) r) r :=
    hasDerivAt_intervalIntegral_unit_param hG_cd r
  have hd_prod : HasDerivAt (fun ρ ↦ ρ * ∫ z in (0 : ℝ)..1, cylRadialComp u ρ θ z)
      (1 * (∫ z in (0 : ℝ)..1, cylRadialComp u r θ z) +
        r * ∫ z in (0 : ℝ)..1, deriv (fun ρ ↦ cylRadialComp u ρ θ z) r) r :=
    (hasDerivAt_id r).mul hd_int
  have hp : Continuous (fun s : ℝ ↦ ((r, θ), s)) :=
    (continuous_const.prodMk continuous_const).prodMk continuous_id
  have hint0 : IntervalIntegrable (fun s : ℝ ↦ cylRadialComp u r θ s) volume 0 1 :=
    (contDiff_cylRadialComp hu (contDiff_const (c := r)) (contDiff_const (c := θ))
      contDiff_id).continuous.intervalIntegrable (μ := volume) 0 1
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ deriv (fun ρ ↦ cylRadialComp u ρ θ s) r)
      volume 0 1 :=
    ((continuous_deriv_cylRadialComp_r hu).comp hp).intervalIntegrable (μ := volume) 0 1
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ deriv (fun φ ↦ cylSwirlComp u r φ s) θ)
      volume 0 1 :=
    ((continuous_deriv_cylSwirlComp_theta hu r).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) 0 1
  rw [hd_prod.deriv, one_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hint0 (hint1.const_mul r),
    ← intervalIntegral.integral_add (hint0.add (hint1.const_mul r)) hint2]
  have hper_z : cylAxialComp u r θ 1 = cylAxialComp u r θ 0 := by
    have h01 : (0 : ℝ) + 1 = 1 := zero_add 1
    simpa [cylAxialComp_def, cylPoint_def, h01] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2)
        (hper (r * Real.cos θ) (r * Real.sin θ) 0)
  have hz_int : ∫ z in (0 : ℝ)..1, deriv (fun ζ ↦ r * cylAxialComp u r θ ζ) z = 0 := by
    have hG : ContDiff ℝ ∞ (fun ζ : ℝ ↦ r * cylAxialComp u r θ ζ) :=
      contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
        (hu.comp (contDiff_cylPoint contDiff_const contDiff_const contDiff_id)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ (hG.differentiable (by simp) z).hasDerivAt)
      (((hG.continuous_fderiv (by simp)).clm_apply continuous_const).intervalIntegrable
        (μ := volume) 0 1)]
    simp [hper_z]
  have hsum : ∀ z : ℝ,
      cylRadialComp u r θ z + r * deriv (fun ρ ↦ cylRadialComp u ρ θ z) r +
        deriv (fun φ ↦ cylSwirlComp u r φ z) θ =
        -deriv (fun ζ ↦ r * cylAxialComp u r θ ζ) z := fun z ↦ by
    have hcd := cyl_divergence_eq hu hr θ z
    have hmul_r : deriv (fun ρ ↦ ρ * cylRadialComp u ρ θ z) r =
        cylRadialComp u r θ z + r * deriv (fun ρ ↦ cylRadialComp u ρ θ z) r := by
      have hd : HasDerivAt (fun ρ ↦ ρ * cylRadialComp u ρ θ z)
          (1 * cylRadialComp u r θ z + r * deriv (fun ρ ↦ cylRadialComp u ρ θ z) r) r :=
        (hasDerivAt_id r).mul
          ((contDiff_cylRadialComp hu contDiff_id (contDiff_const (c := θ))
            (contDiff_const (c := z))).differentiable (by simp) r).hasDerivAt
      simpa using hd.deriv
    rw [hdiv, hmul_r] at hcd
    linarith
  simp_rw [hsum, intervalIntegral.integral_neg, hz_int, neg_zero]

private lemma deriv_r_thetaZMean_cylRadialComp
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hper : IsPeriodicInZ u) (hdiv : ∀ x, divergence3 u x = 0)
    {r : ℝ} (hr : 0 < r) :
    deriv (fun ρ ↦ ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ z in (0 : ℝ)..1, cylRadialComp u ρ θ z) r = 0 := by
  let H : ℝ × ℝ → ℝ := fun p ↦
    p.1 * ∫ z in (0 : ℝ)..1, cylRadialComp u p.1 ((2 * Real.pi) * p.2) z
  have hF_cd : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦
      cylRadialComp u q.1.1 ((2 * Real.pi) * q.1.2) q.2) :=
    contDiff_cylRadialComp hu (contDiff_fst.comp contDiff_fst)
      (contDiff_const.mul (contDiff_snd.comp contDiff_fst)) contDiff_snd
  have hH_cd : ContDiff ℝ ∞ H :=
    contDiff_fst.mul (TauCeti.PDE.contDiff_intervalIntegral_unit hF_cd)
  have heq : (fun ρ ↦ ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ z in (0 : ℝ)..1, cylRadialComp u ρ θ z) =
      fun ρ ↦ (2 * Real.pi) * ∫ s in (0 : ℝ)..1, H (ρ, s) := by
    funext ρ
    have hscale := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun θ ↦ ∫ z in (0 : ℝ)..1, cylRadialComp u ρ θ z) (2 * Real.pi)
    rw [smul_eq_mul, mul_zero, mul_one] at hscale
    have hmul : (∫ s in (0 : ℝ)..1, H (ρ, s)) =
        ρ * ∫ s in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, cylRadialComp u ρ ((2 * Real.pi) * s) z :=
      intervalIntegral.integral_const_mul ρ _
    rw [hmul, ← mul_assoc, mul_comm (2 * Real.pi) ρ, mul_assoc, hscale]
  rw [heq, (((hasDerivAt_intervalIntegral_unit_param hH_cd r).const_mul (2 * Real.pi))).deriv]
  have hscale_back : (2 * Real.pi) * ∫ s in (0 : ℝ)..1, deriv (fun y ↦ H (y, s)) r =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (fun ρ ↦ ρ * ∫ z in (0 : ℝ)..1, cylRadialComp u ρ θ z) r := by
    have := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun θ ↦ deriv (fun ρ ↦ ρ * ∫ z in (0 : ℝ)..1, cylRadialComp u ρ θ z) r) (2 * Real.pi)
    simpa [H, smul_eq_mul] using this
  rw [hscale_back]
  have hsub : ∀ θ : ℝ,
      deriv (fun ρ ↦ ρ * ∫ z in (0 : ℝ)..1, cylRadialComp u ρ θ z) r =
        -∫ z in (0 : ℝ)..1, deriv (fun φ ↦ cylSwirlComp u r φ z) θ := fun θ ↦ by
    linarith [deriv_r_zMean_cylRadialComp_add_zMean_deriv_swirl hu hper hdiv hr θ]
  simp_rw [hsub, intervalIntegral.integral_neg]
  rw [intervalIntegral_swap_continuous (by positivity) zero_le_one
    (continuous_deriv_cylSwirlComp_theta hu r)]
  have hth_zero : ∀ z : ℝ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun φ ↦ cylSwirlComp u r φ z) θ = 0 := fun z ↦ by
    have hG : ContDiff ℝ ∞ (fun φ : ℝ ↦ cylSwirlComp u r φ z) :=
      contDiff_cylSwirlComp hu contDiff_const contDiff_id contDiff_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ (hG.differentiable (by simp) θ).hasDerivAt)
      (((hG.continuous_fderiv (by simp)).clm_apply continuous_const).intervalIntegrable 0
        (2 * Real.pi))]
    simp [cylSwirlComp_def, cylPoint_def, Real.cos_two_pi, Real.sin_two_pi]
  simp [hth_zero]

/-- **Vanishing `(θ, z)`-mean of `u^r` (`\eqref{eq: urbrmean=0(1)}`)**: for any smooth,
`z`-periodic, divergence-free vector field `u` on `ℝ³` and every `r > 0`,
`∫_0^{2π} ∫_0^1 u^r(r, θ, z) dz dθ = 0`. -/
theorem zero_theta_z_mean_cylRadialComp
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hper : IsPeriodicInZ u) (hdiv : ∀ x, divergence3 u x = 0)
    {r : ℝ} (hr : 0 < r) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, cylRadialComp u r θ z = 0 := by
  let g : ℝ → ℝ := fun ρ ↦
    ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, cylRadialComp u ρ θ z
  have hg_cd : ContDiff ℝ ∞ g := by
    have hF_cd : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦
        cylRadialComp u q.1.1 ((2 * Real.pi) * q.1.2) q.2) :=
      contDiff_cylRadialComp hu (contDiff_fst.comp contDiff_fst)
        (contDiff_const.mul (contDiff_snd.comp contDiff_fst)) contDiff_snd
    have heq : g = fun ρ ↦ (2 * Real.pi) * ρ *
        ∫ s in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, cylRadialComp u ρ ((2 * Real.pi) * s) z := by
      funext ρ; dsimp only [g]
      have hscale := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun θ ↦ ∫ z in (0 : ℝ)..1, cylRadialComp u ρ θ z) (2 * Real.pi)
      rw [smul_eq_mul, mul_zero, mul_one] at hscale
      rw [← hscale]; ring
    rw [heq]
    exact (contDiff_const.mul contDiff_id).mul
      (TauCeti.PDE.contDiff_intervalIntegral_unit
        (TauCeti.PDE.contDiff_intervalIntegral_unit hF_cd))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le
    hg_cd.continuous.continuousOn
    (fun ρ hρ ↦ by
      have hd := (hg_cd.differentiable (by simp) ρ).hasDerivAt
      rwa [deriv_r_thetaZMean_cylRadialComp hu hper hdiv hρ.1] at hd)
    intervalIntegrable_const
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero, g, zero_mul,
    sub_zero] at hftc
  exact (mul_eq_zero.mp hftc.symm).resolve_left hr.ne'

/-- **Vanishing `z`-mean of `u^r` under axisymmetry of `u^θ` or `u^r` (`\eqref{eq: urbrmean=0}`)**:
for any smooth, `z`-periodic, divergence-free vector field `u` on `ℝ³` such that either `u^θ` or
`u^r` is axisymmetric, `∫_0^1 u^r(r, θ, z) dz = 0` for all `r > 0` and `θ ∈ ℝ`. -/
theorem zero_z_mean_cylRadialComp
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hper : IsPeriodicInZ u) (hdiv : ∀ x, divergence3 u x = 0)
    (haxi : IsAxisymmetricCylComp (cylSwirlComp u) ∨ IsAxisymmetricCylComp (cylRadialComp u))
    {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ∫ z in (0 : ℝ)..1, cylRadialComp u r θ z = 0 := by
  rcases haxi with haxi_th | haxi_r
  · let g : ℝ → ℝ := fun ρ ↦ ρ * ∫ z in (0 : ℝ)..1, cylRadialComp u ρ θ z
    have hg_cd : ContDiff ℝ ∞ g :=
      contDiff_id.mul (TauCeti.PDE.contDiff_intervalIntegral_unit
        (contDiff_cylRadialComp hu contDiff_fst contDiff_const contDiff_snd))
    have hderiv_zero : ∀ ρ ∈ Ioo (0 : ℝ) r, HasDerivAt g 0 ρ := fun ρ hρ ↦ by
      have hd := (hg_cd.differentiable (by simp) ρ).hasDerivAt
      have hsw_deriv : ∀ z : ℝ, deriv (fun φ ↦ cylSwirlComp u ρ φ z) θ = 0 := fun z ↦ by
        have hc : (fun φ ↦ cylSwirlComp u ρ φ z) = fun _ ↦ cylSwirlComp u ρ 0 z :=
          funext fun φ ↦ haxi_th ρ hρ.1 φ 0 z
        rw [hc, deriv_const]
      have heq0 := deriv_r_zMean_cylRadialComp_add_zMean_deriv_swirl hu hper hdiv hρ.1 θ
      simp_rw [hsw_deriv] at heq0
      simp only [intervalIntegral.integral_zero, add_zero] at heq0
      rwa [heq0] at hd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le
      hg_cd.continuous.continuousOn hderiv_zero intervalIntegrable_const
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero, g, zero_mul,
      sub_zero] at hftc
    exact (mul_eq_zero.mp hftc.symm).resolve_left hr.ne'
  · have hmean_th := zero_theta_z_mean_cylRadialComp hu hper hdiv hr
    have hconst : (fun φ ↦ ∫ z in (0 : ℝ)..1, cylRadialComp u r φ z) =
        fun _ ↦ ∫ z in (0 : ℝ)..1, cylRadialComp u r θ z :=
      funext fun φ ↦ intervalIntegral.integral_congr fun z _ ↦ haxi_r r hr φ θ z
    rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmean_th
    exact (mul_eq_zero.mp hmean_th).resolve_left (by positivity)

private lemma continuous_cylRadialComp_sq_mul_r
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ cylRadialComp u p.1.1 p.1.2 p.2 ^ 2 * p.1.1) :=
  ((contDiff_cylRadialComp hu (contDiff_fst.comp contDiff_fst)
    (contDiff_snd.comp contDiff_fst) contDiff_snd).continuous.pow 2).mul
    (continuous_fst.comp continuous_fst)

/-- **Lemma 2.2**: if either `u^θ` or `u^r` is axisymmetric, then on
the cylindrical shell `O_R` (`R ≥ 2`),
`∫_{R-1}^R ∫_0^{2π} ∫_0^1 (u^r)^2 r dz dθ dr ≤ ∫_{R-1}^R ∫_0^{2π} ∫_0^1 (∂_z u^r)^2 r dz dθ dr`. -/
theorem poincare_annulus_radial
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hper : IsPeriodicInZ u) (hdiv : ∀ x, divergence3 u x = 0)
    (haxi : IsAxisymmetricCylComp (cylSwirlComp u) ∨ IsAxisymmetricCylComp (cylRadialComp u))
    {R : ℝ} (hR : 2 ≤ R) :
    ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        cylRadialComp u r θ z ^ 2 * r ≤
      ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2 * r := by
  have hcont_R : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
      deriv (fun ζ ↦ cylRadialComp u p.1.1 p.1.2 ζ) p.2 ^ 2 * p.1.1) :=
    ((continuous_deriv_cylRadialComp_z hu).pow 2).mul (continuous_fst.comp continuous_fst)
  refine doubleIntegral_mono (by linarith) (by positivity)
    (continuous_intervalIntegral_pair (continuous_cylRadialComp_sq_mul_r hu) 0 1)
    (continuous_intervalIntegral_pair hcont_R 0 1)
    fun r hr θ _ ↦ ?_
  have hr_pos : 0 < r := by linarith [hr.1]
  have hp := poincare_interval_zero_mean
    ((contDiff_cylRadialComp hu (contDiff_const (c := r)) (contDiff_const (c := θ))
      contDiff_id).of_le (by simp)).contDiffOn
    (zero_z_mean_cylRadialComp hu hper hdiv haxi hr_pos θ)
  dsimp only
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right hp hr_pos.le

end PoincareAndMeanZero

end Papers.arxiv_2212_05809
