module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Time evolution of
   superoscillations for the Schr\"odinger equation in $\mathbb{R}\setminus\{0\}$",
   arXiv:2203.10055 (v1), https://arxiv.org/abs/2203.10055. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10055.GreensSolver
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Contour.Primitive

/-!
# Corollary 3.4: Simplified Initial Condition on the Extended Sector `D_{α,h}`

This module formalizes Corollary 3.4 (`cor_Greensfunction`, `main.tex:424-430`, proof
`main.tex:606-715`) from Peter Schlosser, *Time evolution of superoscillations for the Schrödinger
equation on `ℝ \ {0}`*, `arXiv:2203.10055v1`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2203.10055».cor_easy_greens_initial`: initial condition limit
  `lim_{t → 0^+} Ψ(t, x; F) = F(x)` under `SatisfiesGreensCoreOn (extendedSector α h)` and the
  diagonal asymptotic `lim_{t → 0^+} G(t, x, x) / √a(t) = 1 / √(i π)`.
* `Papers.«arxiv-2203.10055».cor_greensFunction_easy_cauchy`: full Cauchy problem well-posedness,
  linearity, and continuous dependence under `SatisfiesEasyGreensAssumptions`.

## Source correspondence

* `main.tex:424-430`, `606-715` (`cor_Greensfunction`, `Eq_G_initial_easy`,
  `Eq_Gtilde_initial_z`, `Eq_Psi_Fresnel_decomposition`) — `cor_easy_greens_initial`,
  `cor_greensFunction_easy_cauchy`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal Real Interval

namespace Papers.arxiv_2203_10055

private lemma easy_ae_ne_zero : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
  rw [ae_iff]; exact measure_mono_null (fun (y : ℝ) hy ↦ not_not.mp hy) (measure_singleton 0)

private lemma easy_sin_pos {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.sin α :=
  Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])

private lemma easy_cos_pos {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.cos α :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, hα.2], hα.2⟩

private lemma easy_timeInterval_nhds {T : ℝ≥0∞} (hT : 0 < T) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ timeInterval T := by
  by_cases htop : T = ⊤
  · subst htop; filter_upwards [self_mem_nhdsWithin] with t ht; rw [timeInterval_top]; exact ht
  · have hT_pos : 0 < T.toReal := ENNReal.toReal_pos hT.ne' htop
    filter_upwards [Ioo_mem_nhdsGT hT_pos] with t ⟨ht0, htT⟩
    exact mem_timeInterval_iff.mpr ⟨ht0, (ENNReal.ofReal_lt_iff_lt_toReal ht0.le htop).mpr htT⟩

private lemma easy_ofReal_mul_cpow_half {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) :
    ((r : ℂ) * w) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) * w ^ (1 / 2 : ℂ) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hlog : Complex.log ((r : ℂ) * w) = (Real.log r : ℂ) + Complex.log w := by
    apply Complex.ext
    · simp only [Complex.log_re, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr, Complex.add_re, Complex.ofReal_re]
      exact Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hw)
    · simp [Complex.log_im, Complex.arg_real_mul w hr]
  have hsqrt : Real.sqrt r = Real.exp (Real.log r / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]; ring_nf
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hw), Complex.cpow_def_of_ne_zero hw,
    hlog, add_mul, Complex.exp_add, hsqrt, Complex.ofReal_exp]
  congr 2; push_cast; ring

private lemma easy_pair_exp_bound {p q : ℝ} (hp : p ∈ Ioo 0 2) (hq : q ∈ Ioo 0 2)
    {sqa A₀ B₀ MA MB₀ AF BF R : ℝ} (hsq : 0 < sqa) (hMA : 0 ≤ MA) (hMB₀ : 0 ≤ MB₀)
    (hAF : 0 ≤ AF) (hBF : 0 ≤ BF) (hR : 0 ≤ R)
    (hA_le : A₀ ≤ MA * sqa) (hB_le : B₀ ≤ MB₀)
    {z_red z_F : ℂ}
    (hred : ‖z_red‖ ≤ A₀ * Real.exp (B₀ * R ^ p))
    (hF : ‖z_F‖ ≤ AF * Real.exp (BF * R ^ q)) :
    sqa⁻¹ * (‖z_red‖ * ‖z_F‖) ≤ AF * MA * Real.exp ((MB₀ + BF) * (1 + R ^ max p q)) := by
  have hp_le := greensRpowLeOneAdd hp.1 hR (le_max_left p q)
  have hq_le := greensRpowLeOneAdd hq.1 hR (le_max_right p q)
  have hred' : ‖z_red‖ ≤ MA * sqa * Real.exp (MB₀ * R ^ p) :=
    hred.trans (mul_le_mul hA_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hB_le
      (Real.rpow_nonneg hR p))) (Real.exp_nonneg _) (mul_nonneg hMA hsq.le))
  have hmul : ‖z_red‖ * ‖z_F‖ ≤
      (AF * (MA * sqa)) * Real.exp ((MB₀ + BF) * (1 + R ^ max p q)) := by
    refine (mul_le_mul hred' hF (norm_nonneg _) (by positivity)).trans ?_
    have hr : MA * sqa * Real.exp (MB₀ * R ^ p) * (AF * Real.exp (BF * R ^ q)) =
        AF * (MA * sqa) * Real.exp (MB₀ * R ^ p + BF * R ^ q) := by rw [Real.exp_add]; ring
    rw [hr]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hp_le hMB₀, mul_le_mul_of_nonneg_left hq_le hBF]
  have hcancel : sqa⁻¹ * (AF * (MA * sqa) * Real.exp ((MB₀ + BF) * (1 + R ^ max p q))) =
      AF * MA * Real.exp ((MB₀ + BF) * (1 + R ^ max p q)) := by field_simp [hsq.ne']
  exact (mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hsq.le)).trans_eq hcancel

/-! ### Open convex subsector `extOpenPos ⊆ interior (extendedSector α h)` -/

private def extOpenPos (α h : ℝ) : Set ℂ :=
  {z : ℂ | -h < z.im ∧ z.im * Real.cos α < z.re * Real.sin α ∧
    -z.im * Real.cos α < z.re * Real.sin α}

private lemma isOpen_extOpenPos (α h : ℝ) : IsOpen (extOpenPos α h) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt (Complex.continuous_im.mul continuous_const)
        (Complex.continuous_re.mul continuous_const)).inter
      (isOpen_lt (Complex.continuous_im.neg.mul continuous_const)
        (Complex.continuous_re.mul continuous_const)))

private lemma convex_extOpenPos (α h : ℝ) : Convex ℝ (extOpenPos α h) := by
  rintro z ⟨hz1, hz2, hz3⟩ w ⟨hw1, hw2, hw3⟩ a b ha hb hab
  have hab_pos : 0 < a ∨ 0 < b := by by_contra! hle; linarith
  have h_im : -h < a * z.im + b * w.im := by
    have hsum : a * (-h) + b * (-h) = -h := by linear_combination -h * hab
    rcases hab_pos with ha_pos | hb_pos
    · linarith [mul_lt_mul_of_pos_left hz1 ha_pos, mul_le_mul_of_nonneg_left hw1.le hb]
    · linarith [mul_le_mul_of_nonneg_left hz1.le ha, mul_lt_mul_of_pos_left hw1 hb_pos]
  simp only [extOpenPos, mem_ofPred_eq, Complex.add_im, Complex.smul_im,
    Complex.add_re, Complex.smul_re, smul_eq_mul]
  rcases hab_pos with ha_pos | hb_pos <;> exact ⟨h_im, by nlinarith, by nlinarith⟩

private lemma extOpenPos_subset_extendedSector {α h : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    extOpenPos α h ⊆ extendedSector α h := by
  have hsin := easy_sin_pos hα
  have hcos := easy_cos_pos hα
  intro z ⟨him, hc1, hc2⟩
  have hre_pos : 0 < z.re := by nlinarith [abs_nonneg z.im]
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hre_pos
  have harg_lt : |z.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
  have hid1 : z.re * Real.sin α - z.im * Real.cos α = ‖z‖ * Real.sin (α - z.arg) := by
    rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z, Real.sin_sub]; ring
  have hid2 : z.re * Real.sin α + z.im * Real.cos α = ‖z‖ * Real.sin (α + z.arg) := by
    rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z, Real.sin_add]; ring
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hle_α : z.arg ≤ α := by
    by_contra! hgt
    have hneg : Real.sin (α - z.arg) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt
      (sub_neg.mpr hgt) (by linarith [(abs_lt.mp harg_lt).2, hα.1])
    linarith [mul_neg_of_pos_of_neg hz_pos hneg]
  have hge_neg_α : -α ≤ z.arg := by
    by_contra! hlt
    have hneg : Real.sin (α + z.arg) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt
      (by linarith) (by linarith [(abs_lt.mp harg_lt).1, hα.1, hα.2])
    linarith [mul_neg_of_pos_of_neg hz_pos hneg]
  exact mem_extendedSector_iff.mpr (Or.inl ⟨hz0, ⟨hge_neg_α, hle_α⟩, him.le⟩)

private lemma extOpenPos_subset_interior {α h : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    extOpenPos α h ⊆ interior (extendedSector α h) :=
  interior_maximal (extOpenPos_subset_extendedSector hα) (isOpen_extOpenPos α h)

private lemma closedBall_subset_extOpenPos {α h x : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    (hh : 0 < h) (hx : 0 < x) :
    Metric.closedBall (x : ℂ) (min h (x * Real.sin α) / 4) ⊆ extOpenPos α h := by
  set r : ℝ := min h (x * Real.sin α) / 4
  have hsin := easy_sin_pos hα; have hcos := easy_cos_pos hα
  have hr_h : r ≤ h / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hr_x : r ≤ x * Real.sin α / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have him_abs : |z.im| ≤ r := by
    simpa [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (Complex.abs_im_le_norm (z - (x : ℂ))).trans hz
  have hre_ge : x - r ≤ z.re := by
    have h1 := (Complex.abs_re_le_norm (z - (x : ℂ))).trans hz
    simp only [Complex.sub_re, Complex.ofReal_re, abs_le] at h1; linarith [h1.1]
  have hsin_le : Real.sin α ≤ 1 := Real.sin_le_one α
  have hcos_le : Real.cos α ≤ 1 := Real.cos_le_one α
  have hr_x4 : r ≤ x / 4 := hr_x.trans (by nlinarith)
  have h1 : -h < z.im := by linarith [(abs_le.mp him_abs).1]
  have h2 : |z.im| * Real.cos α ≤ r := by nlinarith [abs_nonneg z.im]
  have h3 : (3 * x / 4) * Real.sin α ≤ z.re * Real.sin α := by nlinarith
  have h4 : |z.im| * Real.cos α < z.re * Real.sin α := by nlinarith
  exact ⟨h1, lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_abs_self _) hcos.le) h4,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (neg_le_abs _) hcos.le) h4⟩

private lemma ofReal_pos_mem_extOpenPos {α h y : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    (hh : 0 < h) (hy : 0 < y) : (y : ℂ) ∈ extOpenPos α h := by
  have hsin := easy_sin_pos hα
  exact ⟨by simpa using hh, by simp [mul_pos hy hsin], by simp [mul_pos hy hsin]⟩

private lemma ray_shift_mem_extOpenPos {α h x δ : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    (hh : 0 < h) (hx : 0 < x) (hδ_h : δ * Real.sin α ≤ h / 2) (hδ_x : δ ≤ x / 4)
    {u : ℝ} (hu : -δ ≤ u) :
    (x : ℂ) + (u : ℂ) * Complex.exp ((α : ℂ) * Complex.I) ∈ extOpenPos α h := by
  have hsin := easy_sin_pos hα; have hcos := easy_cos_pos hα
  set z : ℂ := (x : ℂ) + (u : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
  have hre : z.re = x + u * Real.cos α := by
    simp [z, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have him : z.im = u * Real.sin α := by
    simp [z, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h1 : -h < z.im := by rw [him]; nlinarith
  have hcos_le : Real.cos α ≤ 1 := Real.cos_le_one α
  have hc1 : z.im * Real.cos α < z.re * Real.sin α := by
    rw [him, hre]; nlinarith [sq_nonneg (Real.sin α)]
  have hc2 : -z.im * Real.cos α < z.re * Real.sin α := by
    rw [him, hre]
    rcases le_or_gt 0 u with hu0 | hu0
    · nlinarith [mul_nonneg (mul_nonneg hu0 hsin.le) hcos.le]
    · have huc : -u * Real.cos α ≤ x / 4 := by nlinarith
      have hre_ge : 3 * x / 4 ≤ x + u * Real.cos α := by linarith
      have h1' : -u * Real.sin α * Real.cos α ≤ (x / 4) * Real.sin α := by
        have := mul_le_mul_of_nonneg_right huc hsin.le; linarith
      have h2' : (3 * x / 4) * Real.sin α ≤ (x + u * Real.cos α) * Real.sin α :=
        mul_le_mul_of_nonneg_right hre_ge hsin.le
      linarith [mul_pos hx hsin]
  exact ⟨h1, hc1, hc2⟩

private lemma smul_mem_extOpenPos_of_mem {α h : ℝ} {z : ℂ} (hz : z ∈ extOpenPos α h)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hh : 0 < h) : (s : ℂ) * z ∈ extOpenPos α h := by
  rcases hz with ⟨hz1, hz2, hz3⟩
  have him : ((s : ℂ) * z).im = s * z.im := by simp
  have hre : ((s : ℂ) * z).re = s * z.re := by simp
  refine ⟨?_, by rw [him, hre]; nlinarith, by rw [him, hre]; nlinarith⟩
  rw [him]
  rcases le_or_gt 0 z.im with him0 | him0
  · linarith [mul_nonneg hs0.le him0]
  · nlinarith

/-! ### Uniform Cauchy-integral continuity of `G̃` near `(t, x, x)` (`Eq_Gtilde_initial_z`) -/

private lemma reducedGreensKernel_diff_norm_le {α h : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    (hh : 0 < h) {a : ℝ → ℝ} {Gext : ℝ → ℝ → ℂ → ℂ} {t x : ℝ} (hx : 0 < x)
    (hhol : DifferentiableOn ℂ (Gext t x) (interior (extendedSector α h)))
    {p A₀ B₀ : ℝ} (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀) (hp : 0 ≤ p)
    (hbnd : ∀ z ∈ extendedSector α h,
      ‖reducedGreensKernel a Gext t x z‖ ≤ A₀ * Real.exp (B₀ * ‖z‖ ^ p))
    {w : ℂ} (hw : w ∈ Metric.ball (x : ℂ) (min h (x * Real.sin α) / 8)) :
    ‖reducedGreensKernel a Gext t x w - reducedGreensKernel a Gext t x (x : ℂ)‖ ≤
      ‖w - (x : ℂ)‖ * (2 / (min h (x * Real.sin α) / 4)) * A₀ *
        Real.exp (B₀ * (x + min h (x * Real.sin α) / 4) ^ p) := by
  set r : ℝ := min h (x * Real.sin α) / 4
  have hsin := easy_sin_pos hα; have hr : 0 < r := by dsimp [r]; positivity
  have hball_sub : Metric.closedBall (x : ℂ) r ⊆ interior (extendedSector α h) :=
    (closedBall_subset_extOpenPos hα hh hx).trans (extOpenPos_subset_interior hα)
  let f : ℂ → ℂ := reducedGreensKernel a Gext t x
  have hf_diff : DifferentiableOn ℂ f (Metric.closedBall (x : ℂ) r) := by
    have hexp : Differentiable ℂ (fun z : ℂ ↦
        Complex.exp (-Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2)) := by fun_prop
    exact (hexp.differentiableOn.mul (hhol.mono hball_sub)).congr fun z _ ↦
      reducedGreensKernel_def a Gext t x z
  have hw_ball : w ∈ Metric.ball (x : ℂ) r := by
    rw [Metric.mem_ball] at hw ⊢; dsimp [r] at *; linarith
  have hcw := hf_diff.circleIntegral_sub_inv_smul hw_ball
  have hcx := hf_diff.circleIntegral_sub_inv_smul (Metric.mem_ball_self hr)
  simp only [smul_eq_mul] at hcw hcx
  have hci_sub : (2 * Real.pi * Complex.I) * (f w - f (x : ℂ)) =
      (w - (x : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.I * (f (circleMap (x : ℂ) r θ) / (circleMap (x : ℂ) r θ - w)) := by
    have hc_sphere : ∀ v ∈ Metric.ball (x : ℂ) r,
        ContinuousOn (fun z : ℂ ↦ (z - v)⁻¹ * f z) (Metric.sphere (x : ℂ) r) := fun v hv ↦ by
      refine ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz hzv ↦ ?_).mul
        (hf_diff.continuousOn.mono Metric.sphere_subset_closedBall)
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      rw [Metric.mem_ball, dist_eq_norm] at hv
      have : z = v := sub_eq_zero.mp hzv; subst this; linarith
    have hint_w : IntervalIntegrable (fun θ : ℝ ↦ deriv (circleMap (x : ℂ) r) θ •
        ((circleMap (x : ℂ) r θ - w)⁻¹ * f (circleMap (x : ℂ) r θ))) volume 0 (2 * Real.pi) :=
      (circleIntegrable_iff r).mp ((hc_sphere w hw_ball).circleIntegrable hr.le)
    have hint_x : IntervalIntegrable (fun θ : ℝ ↦ deriv (circleMap (x : ℂ) r) θ •
        ((circleMap (x : ℂ) r θ - (x : ℂ))⁻¹ * f (circleMap (x : ℂ) r θ)))
        volume 0 (2 * Real.pi) :=
      (circleIntegrable_iff r).mp
        ((hc_sphere (x : ℂ) (Metric.mem_ball_self hr)).circleIntegrable hr.le)
    rw [show (2 * Real.pi * Complex.I) * (f w - f (x : ℂ)) =
        (2 * Real.pi * Complex.I) * f w - (2 * Real.pi * Complex.I) * f (x : ℂ) by ring,
      ← hcw, ← hcx, circleIntegral, circleIntegral, ← intervalIntegral.integral_sub hint_w hint_x,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [deriv_circleMap, smul_eq_mul, smul_eq_mul]
    have hne_w : circleMap (x : ℂ) r θ - w ≠ 0 := by
      intro h0
      have h1 : ‖circleMap (x : ℂ) r θ - (x : ℂ)‖ = r := by
        simp [circleMap, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
      rw [Metric.mem_ball, dist_eq_norm] at hw_ball
      rw [sub_eq_zero.mp h0] at h1; linarith
    have hne_x : circleMap (x : ℂ) r θ - (x : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (circleMap_ne_center hr.ne')
    rw [show circleMap (0 : ℂ) r θ = circleMap (x : ℂ) r θ - (x : ℂ) by simp [circleMap] ]
    field_simp [hne_w, hne_x]; ring
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdiff_eq : f w - f (x : ℂ) =
      ((w - (x : ℂ)) / (2 * Real.pi * Complex.I)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.I * (f (circleMap (x : ℂ) r θ) / (circleMap (x : ℂ) r θ - w)) := by
    calc f w - f (x : ℂ)
        = (2 * Real.pi * Complex.I)⁻¹ * ((2 * Real.pi * Complex.I) * (f w - f (x : ℂ))) := by
          field_simp [h2piI]
      _ = _ := by rw [hci_sub]; ring
  have hpt : ∀ θ ∈ Ι (0 : ℝ) (2 * Real.pi),
      ‖Complex.I * (f (circleMap (x : ℂ) r θ) / (circleMap (x : ℂ) r θ - w))‖ ≤
        (2 / r) * A₀ * Real.exp (B₀ * (x + r) ^ p) := fun θ _ ↦ by
    set ζ := circleMap (x : ℂ) r θ
    have hζ_mem : ζ ∈ extendedSector α h :=
      interior_subset (hball_sub (circleMap_mem_closedBall (x : ℂ) hr.le θ))
    have hζx : ‖ζ - (x : ℂ)‖ = r := by
      simp [ζ, circleMap, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
    have hζ_norm : ‖ζ‖ ≤ x + r := by
      calc ‖ζ‖ = ‖(x : ℂ) + (ζ - (x : ℂ))‖ := by ring_nf
        _ ≤ ‖(x : ℂ)‖ + ‖ζ - (x : ℂ)‖ := norm_add_le _ _
        _ = x + r := by rw [Complex.norm_of_nonneg hx.le, hζx]
    have hden_ge : r / 2 ≤ ‖ζ - w‖ := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have h2 : ‖w - (x : ℂ)‖ < r / 2 := by dsimp [r] at *; linarith
      have htri : ‖ζ - (x : ℂ)‖ ≤ ‖ζ - w‖ + ‖w - (x : ℂ)‖ := by
        calc ‖ζ - (x : ℂ)‖ = ‖(ζ - w) + (w - (x : ℂ))‖ := by ring_nf
          _ ≤ ‖ζ - w‖ + ‖w - (x : ℂ)‖ := norm_add_le _ _
      linarith
    have hf_le : ‖f ζ‖ ≤ A₀ * Real.exp (B₀ * (x + r) ^ p) :=
      (hbnd ζ hζ_mem).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hζ_norm hp) hB₀)) hA₀)
    rw [norm_mul, Complex.norm_I, one_mul, norm_div]
    calc ‖f ζ‖ / ‖ζ - w‖ ≤ (A₀ * Real.exp (B₀ * (x + r) ^ p)) / (r / 2) :=
          div_le_div₀ (by positivity) hf_le (by positivity) hden_ge
      _ = (2 / r) * A₀ * Real.exp (B₀ * (x + r) ^ p) := by ring
  have hint_le : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.I * (f (circleMap (x : ℂ) r θ) / (circleMap (x : ℂ) r θ - w))‖ ≤
      (2 * Real.pi) * ((2 / r) * A₀ * Real.exp (B₀ * (x + r) ^ p)) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at h1; linarith
  have hnorm_pref : ‖(w - (x : ℂ)) / (2 * Real.pi * Complex.I)‖ =
      ‖w - (x : ℂ)‖ / (2 * Real.pi) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le]
  rw [hdiff_eq, norm_mul, hnorm_pref]
  refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
  field_simp [Real.pi_ne_zero]

private lemma tendsto_reducedGreensKernel_div_sqrt_of_tendsto {α h : ℝ}
    (hα : α ∈ Ioo 0 (Real.pi / 2)) (hh : 0 < h) {T : ℝ≥0∞} (hT : 0 < T)
    {a : ℝ → ℝ} (haPos : ∀ t ∈ timeInterval T, 0 < a t)
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {x : ℝ} (hx : 0 < x)
    (hreal : ∀ t ∈ timeInterval T, Gext t x (x : ℂ) = G t x x)
    (hhol : ∀ t ∈ timeInterval T,
      DifferentiableOn ℂ (Gext t x) (interior (extendedSector α h)))
    {p : ℝ} (hp : p ∈ Ioo 0 2) {A₀ B₀ : ℝ → ℝ}
    (hA0 : ∀ t ∈ timeInterval T, 0 ≤ A₀ t) (hB0 : ∀ t ∈ timeInterval T, 0 ≤ B₀ t)
    (hbnd : ∀ t ∈ timeInterval T, ∀ z ∈ extendedSector α h,
      ‖reducedGreensKernel a Gext t x z‖ ≤ A₀ t * Real.exp (B₀ t * ‖z‖ ^ p))
    (hA_bd : ∃ C, ∀ᶠ t in 𝓝[>] 0, A₀ t / Real.sqrt (a t) ≤ C)
    (hB_bd : ∃ C, ∀ᶠ t in 𝓝[>] 0, B₀ t ≤ C)
    (hdiag : Tendsto (fun t ↦ G t x x / (Real.sqrt (a t) : ℂ)) (𝓝[>] 0)
      (𝓝 (((Complex.I * (Real.pi : ℂ)) ^ (1 / 2 : ℂ))⁻¹)))
    {z_fn : ℝ → ℂ} (hz_lim : Tendsto z_fn (𝓝[>] 0) (𝓝 (x : ℂ))) :
    Tendsto (fun t ↦ reducedGreensKernel a Gext t x (z_fn t) / (Real.sqrt (a t) : ℂ))
      (𝓝[>] 0) (𝓝 (((Complex.I * (Real.pi : ℂ)) ^ (1 / 2 : ℂ))⁻¹)) := by
  set r : ℝ := min h (x * Real.sin α) / 4
  have hsin := easy_sin_pos hα; have hr : 0 < r := by dsimp [r]; positivity
  rcases hA_bd with ⟨CA, hCA⟩; rcases hB_bd with ⟨CB, hCB⟩
  set MA : ℝ := max CA 0; set MB : ℝ := max CB 0
  have hdiff_zero : Tendsto (fun t : ℝ ↦
      (reducedGreensKernel a Gext t x (z_fn t) - reducedGreensKernel a Gext t x (x : ℂ)) /
        (Real.sqrt (a t) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have hnorm_lim : Tendsto (fun t : ℝ ↦
        ‖z_fn t - (x : ℂ)‖ * (2 / r) * MA * Real.exp (MB * (x + r) ^ p)) (𝓝[>] 0) (𝓝 0) := by
      have hsub : Tendsto (fun t : ℝ ↦ ‖z_fn t - (x : ℂ)‖) (𝓝[>] 0) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (by
          simpa using hz_lim.sub (tendsto_const_nhds (x := (x : ℂ))))
      simpa [zero_mul] using ((hsub.mul_const (2 / r)).mul_const MA).mul_const
        (Real.exp (MB * (x + r) ^ p))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    have hz_ball : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        z_fn t ∈ Metric.ball (x : ℂ) (min h (x * Real.sin α) / 8) :=
      hz_lim.eventually (Metric.ball_mem_nhds (x : ℂ) (by positivity))
    filter_upwards [easy_timeInterval_nhds hT, hCA, hCB, hz_ball] with t ht hca hcb hw
    have hsq_pos : 0 < Real.sqrt (a t) := Real.sqrt_pos.mpr (haPos t ht)
    have hle := reducedGreensKernel_diff_norm_le hα hh hx (hhol t ht) (hA0 t ht) (hB0 t ht)
      hp.1.le (hbnd t ht) hw
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le, div_le_iff₀ hsq_pos]
    have hA_le : A₀ t ≤ MA * Real.sqrt (a t) :=
      (div_le_iff₀ hsq_pos).mp (hca.trans (le_max_left _ _))
    have hB_le : Real.exp (B₀ t * (x + r) ^ p) ≤ Real.exp (MB * (x + r) ^ p) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hcb.trans (le_max_left _ _))
        (Real.rpow_nonneg (by positivity) p))
    refine hle.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hA_le (by positivity))
      hB_le (Real.exp_nonneg _) (by positivity)).trans_eq (by ring))
  have hdiag_red : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      reducedGreensKernel a Gext t x (x : ℂ) / (Real.sqrt (a t) : ℂ) =
        G t x x / (Real.sqrt (a t) : ℂ) := by
    filter_upwards [easy_timeInterval_nhds hT] with t ht
    rw [reducedGreensKernel_def, sub_self, zero_pow (by norm_num), mul_zero, Complex.exp_zero,
      one_mul, hreal t ht]
  have hsum := hdiff_zero.add (hdiag.congr' (hdiag_red.mono fun _ h ↦ h.symm))
  rw [zero_add] at hsum; exact hsum.congr fun t ↦ by ring

/-! ### Gaussian evaluation on the rotated ray -/

private lemma rotated_gaussian_prefactor_eq {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    Complex.exp ((α : ℂ) * Complex.I) * ((Complex.I * (Real.pi : ℂ)) ^ (1 / 2 : ℂ))⁻¹ *
      ∫ v : ℝ, Complex.exp (Complex.I * (v : ℂ) ^ 2 * Complex.exp (2 * (α : ℂ) * Complex.I)) =
      1 := by
  let b : ℂ := -Complex.I * Complex.exp (2 * (α : ℂ) * Complex.I)
  have hb_re : 0 < b.re := by
    have heq : b.re = Real.sin (2 * α) := by
      dsimp only [b]
      rw [show (2 : ℂ) * (α : ℂ) * Complex.I = ((2 * α : ℝ) : ℂ) * Complex.I by push_cast; ring,
        neg_mul, Complex.neg_re, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im, neg_neg]
    rw [heq]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2])
  have hint_eq : (∫ v : ℝ, Complex.exp (Complex.I * (v : ℂ) ^ 2 *
      Complex.exp (2 * (α : ℂ) * Complex.I))) = ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) := by
    have hcongr : (fun v : ℝ ↦ Complex.exp (Complex.I * (v : ℂ) ^ 2 *
        Complex.exp (2 * (α : ℂ) * Complex.I))) = fun v : ℝ ↦ Complex.exp (-b * (v : ℂ) ^ 2) := by
      ext v; congr 1; dsimp only [b]; ring
    rw [hcongr, integral_gaussian_complex hb_re]
  set θ : ℝ := Real.pi / 2 - 2 * α
  have hθ_range : θ ∈ Ioo (-Real.pi) Real.pi := by
    dsimp [θ]; constructor <;> linarith [hα.1, hα.2, Real.pi_pos]
  have hb_inv : b⁻¹ = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h_negI : (-Complex.I : ℂ) = Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]; simp
    have hb_eq : b = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [b]
      rw [h_negI, show (2 : ℂ) * (α : ℂ) * Complex.I = ((2 * α : ℝ) : ℂ) * Complex.I by
        push_cast; ring, ← Complex.exp_add]
      congr 1; dsimp [θ]; push_cast; ring
    rw [hb_eq, ← Complex.exp_neg]; congr 1; push_cast; ring
  have hlog : Complex.log (Complex.exp ((θ : ℂ) * Complex.I)) = (θ : ℂ) * Complex.I :=
    Complex.log_exp (by simpa using hθ_range.1) (by simpa using hθ_range.2.le)
  have hsqrt_I : (Complex.I : ℂ) ^ (1 / 2 : ℂ) = Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]; congr 1; ring
  have hsqrt_b : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) *
      (Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) * Complex.exp (-((α : ℂ) * Complex.I))) := by
    rw [div_eq_mul_inv, hb_inv, easy_ofReal_mul_cpow_half Real.pi_pos (Complex.exp_ne_zero _),
      Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), hlog, ← Complex.exp_add]
    congr 2; dsimp [θ]; push_cast; ring
  have hIpi : (Complex.I * (Real.pi : ℂ)) ^ (1 / 2 : ℂ) =
      Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) * (Real.sqrt Real.pi : ℂ) := by
    rw [mul_comm, easy_ofReal_mul_cpow_half Real.pi_pos Complex.I_ne_zero, hsqrt_I, mul_comm]
  have hsqrt_pi0 : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have he1 : Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (-((α : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [hint_eq, hsqrt_b, hIpi]
  field_simp [hsqrt_pi0, Complex.exp_ne_zero _]
  exact he1

/-! ### Cauchy path deformation `0 → x` to `0 → x - δ e^{iα} → x` -/

private lemma cauchy_deform_zero_to_pos {α h x δ M : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    (hh : 0 < h) (hx : 0 < x) (hδ : 0 < δ) (hδ_h : δ * Real.sin α ≤ h / 2)
    (hδ_x : δ ≤ x / 4) {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (extOpenPos α h))
    (hg_bnd : ∀ z ∈ extOpenPos α h,
      ‖z‖ ≤ max x ‖(x : ℂ) - (δ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ → ‖g z‖ ≤ M) :
    (∫ y in (0 : ℝ)..x, g (y : ℂ)) =
      ((x : ℂ) - (δ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
        (∫ s in (0 : ℝ)..1,
          g ((s : ℂ) * ((x : ℂ) - (δ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)))) +
      Complex.exp ((α : ℂ) * Complex.I) *
        ∫ u in Ioc (-δ) 0, g ((x : ℂ) + (u : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) := by
  let cα : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  let w : ℂ := (x : ℂ) - (δ : ℂ) * cα
  have hw_mem : w ∈ extOpenPos α h := by
    simpa [w, cα, sub_eq_add_neg, neg_mul] using
      ray_shift_mem_extOpenPos hα hh hx hδ_h hδ_x (u := -δ) le_rfl
  have hx_mem : (x : ℂ) ∈ extOpenPos α h := ofReal_pos_mem_extOpenPos hα hh hx
  have hconv := convex_extOpenPos α h
  rcases TauCeti.Contour.isExactOn_of_starConvex (isOpen_extOpenPos α h)
    (hconv.starConvex hx_mem) hg_diff with ⟨P, hP⟩
  have hseg_deriv : ∀ a b : ℝ, ∀ z₀ v : ℂ, a ≤ b →
      (∀ s ∈ Icc a b, z₀ + (s : ℂ) * v ∈ extOpenPos α h) →
      ∫ s in a..b, v * g (z₀ + (s : ℂ) * v) =
        P (z₀ + (b : ℂ) * v) - P (z₀ + (a : ℂ) * v) := fun a b z₀ v hab hseg ↦ by
    have hcont : ContinuousOn (fun s : ℝ ↦ v * g (z₀ + (s : ℂ) * v)) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact continuousOn_const.mul (hg_diff.continuousOn.comp (by fun_prop) hseg)
    have hd : ∀ s ∈ uIcc a b,
        HasDerivAt (fun r : ℝ ↦ P (z₀ + (r : ℂ) * v)) (v * g (z₀ + (s : ℂ) * v)) s := by
      rw [uIcc_of_le hab]; intro s hs
      have hlin : HasDerivAt (fun r : ℝ ↦ z₀ + (r : ℂ) * v) v s := by
        simpa using (((hasDerivAt_id s).ofReal_comp).mul_const v).const_add z₀
      have hd' := (hP _ (hseg s hs)).scomp s hlin
      rw [smul_eq_mul] at hd'; exact hd'
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  have hseg_w_x : ∀ s ∈ Icc (0 : ℝ) 1, w + (s : ℂ) * ((x : ℂ) - w) ∈ extOpenPos α h := fun s hs ↦ by
    have hcomb : w + (s : ℂ) * ((x : ℂ) - w) = (1 - s) • w + s • (x : ℂ) := by
      rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
    rw [hcomb]; exact hconv hw_mem hx_mem (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hwx_eq : (∫ s in (0 : ℝ)..1, ((x : ℂ) - w) * g (w + (s : ℂ) * ((x : ℂ) - w))) =
      P (x : ℂ) - P w := by simpa using hseg_deriv 0 1 w ((x : ℂ) - w) zero_le_one hseg_w_x
  have hseg_x : ∀ s ∈ Ioc (0 : ℝ) 1, (s : ℂ) * (x : ℂ) ∈ extOpenPos α h := fun s hs ↦
    smul_mem_extOpenPos_of_mem hx_mem hs.1 hs.2 hh
  have hseg_w : ∀ s ∈ Ioc (0 : ℝ) 1, (s : ℂ) * w ∈ extOpenPos α h := fun s hs ↦
    smul_mem_extOpenPos_of_mem hw_mem hs.1 hs.2 hh
  have hint_ray : ∀ {v : ℂ}, (∀ s ∈ Ioc (0 : ℝ) 1, (s : ℂ) * v ∈ extOpenPos α h) →
      ‖v‖ ≤ max x ‖w‖ → IntegrableOn (fun s : ℝ ↦ v * g ((s : ℂ) * v)) (Ioc 0 1) :=
    fun {v} hv hvn ↦ by
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := ‖v‖ * max M 0)).mono'
        ((continuousOn_const.mul (hg_diff.continuousOn.comp (by fun_prop) hv)).aestronglyMeasurable
          measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hns : ‖(s : ℂ) * v‖ ≤ max x ‖w‖ := by
        rw [norm_mul, Complex.norm_of_nonneg hs.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hvn
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hg_bnd _ (hv s hs) hns).trans (le_max_left _ _))
        (norm_nonneg _)
  have hlim_ray : ∀ {φ : ℝ → ℂ}, IntegrableOn φ (Ioc 0 1) →
      Tendsto (fun η : ℝ ↦ ∫ s in η..1, φ s) (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..1, φ s)) :=
    fun {φ} hφ ↦ by
      have hIcc : IntegrableOn φ (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]; exact hφ.congr_set_ae Ioc_ae_eq_Icc.symm
      exact ((intervalIntegral.continuousOn_primitive_interval_left hIcc) 0 left_mem_uIcc).tendsto
        |>.mono_left (nhdsWithin_le_of_mem (by
          rw [uIcc_of_le zero_le_one]; exact Icc_mem_nhdsGT zero_lt_one))
  have hlim_x := hlim_ray (hint_ray hseg_x
    (by rw [Complex.norm_of_nonneg hx.le]; exact le_max_left _ _))
  have hlim_w := hlim_ray (hint_ray hseg_w (le_max_right x ‖w‖))
  have hlim_Pdiff : Tendsto (fun η : ℝ ↦ P ((η : ℂ) * (x : ℂ)) - P ((η : ℂ) * w))
      (𝓝[>] 0) (𝓝 0) := by
    have hnorm_lim : Tendsto (fun η : ℝ ↦ η * ‖(x : ℂ) - w‖ * max M 0) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun η : ℝ ↦ η * ‖(x : ℂ) - w‖ * max M 0).tendsto
        0).mono_left nhdsWithin_le_nhds
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
    have hseg_η : ∀ s ∈ Icc (0 : ℝ) 1,
        (η : ℂ) * w + (s : ℂ) * ((η : ℂ) * ((x : ℂ) - w)) ∈ extOpenPos α h := fun s hs ↦ by
      rw [show (η : ℂ) * w + (s : ℂ) * ((η : ℂ) * ((x : ℂ) - w)) =
        (η : ℂ) * (w + (s : ℂ) * ((x : ℂ) - w)) by ring]
      exact smul_mem_extOpenPos_of_mem (hseg_w_x s hs) hη.1 hη.2.le hh
    have hP_eq := hseg_deriv 0 1 ((η : ℂ) * w) ((η : ℂ) * ((x : ℂ) - w)) zero_le_one hseg_η
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at hP_eq
    rw [show (η : ℂ) * w + (η : ℂ) * ((x : ℂ) - w) = (η : ℂ) * (x : ℂ) by ring] at hP_eq
    rw [← hP_eq]
    have hpt_η : ∀ s ∈ Ι (0 : ℝ) 1, ‖((η : ℂ) * ((x : ℂ) - w)) *
        g ((η : ℂ) * w + (s : ℂ) * ((η : ℂ) * ((x : ℂ) - w)))‖ ≤
        η * ‖(x : ℂ) - w‖ * max M 0 := fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      have hconv_norm : ‖(1 - s) • w + s • (x : ℂ)‖ ≤ max x ‖w‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2),
          Real.norm_of_nonneg hs.1.le, Complex.norm_of_nonneg hx.le]
        nlinarith [hs.1, hs.2, le_max_left x ‖w‖, le_max_right x ‖w‖]
      have hzn : ‖(η : ℂ) * w + (s : ℂ) * ((η : ℂ) * ((x : ℂ) - w))‖ ≤ max x ‖w‖ := by
        rw [show (η : ℂ) * w + (s : ℂ) * ((η : ℂ) * ((x : ℂ) - w)) =
          (η : ℂ) * ((1 - s) • w + s • (x : ℂ)) by
            rw [Complex.real_smul, Complex.real_smul]; push_cast; ring,
          norm_mul, Complex.norm_of_nonneg hη.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hη.2.le).trans hconv_norm
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg hη.1.le]
      exact mul_le_mul_of_nonneg_left
        ((hg_bnd _ (hseg_η s ⟨hs.1.le, hs.2⟩) hzn).trans (le_max_left _ _))
        (mul_nonneg hη.1.le (norm_nonneg _))
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt_η
  have hidentity_on_Ioo : ∀ η ∈ Ioo (0 : ℝ) 1,
      (∫ s in η..1, (x : ℂ) * g ((s : ℂ) * (x : ℂ))) =
        (∫ s in η..1, w * g ((s : ℂ) * w)) + (P (x : ℂ) - P w) -
          (P ((η : ℂ) * (x : ℂ)) - P ((η : ℂ) * w)) := fun η hη ↦ by
    have h1 := hseg_deriv η 1 0 (x : ℂ) hη.2.le fun s hs ↦ by
      simpa using hseg_x s ⟨lt_of_lt_of_le hη.1 hs.1, hs.2⟩
    have h2 := hseg_deriv η 1 0 w hη.2.le fun s hs ↦ by
      simpa using hseg_w s ⟨lt_of_lt_of_le hη.1 hs.1, hs.2⟩
    simp only [zero_add, Complex.ofReal_one, one_mul] at h1 h2; linear_combination h1 - h2
  have h01 : (∫ s in (0 : ℝ)..1, (x : ℂ) * g ((s : ℂ) * (x : ℂ))) =
      (∫ s in (0 : ℝ)..1, w * g ((s : ℂ) * w)) + (P (x : ℂ) - P w) := by
    have hlim_rhs := (hlim_w.add (tendsto_const_nhds (x := P (x : ℂ) - P w))).sub hlim_Pdiff
    simpa only [sub_zero] using tendsto_nhds_unique hlim_x
      (hlim_rhs.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one)
        fun η hη ↦ (hidentity_on_Ioo η hη).symm))
  have hlhs_eq : (∫ s in (0 : ℝ)..1, (x : ℂ) * g ((s : ℂ) * (x : ℂ))) =
      ∫ y in (0 : ℝ)..x, g (y : ℂ) := by
    rw [intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := fun y : ℝ ↦ g (y : ℂ)) hx.ne'
    have hcongr : (∫ s in (0 : ℝ)..1, g ((s : ℂ) * (x : ℂ))) =
        ∫ s in (0 : ℝ)..1, g (((x * s : ℝ) : ℂ)) :=
      intervalIntegral.integral_congr fun s _ ↦ by congr 1; push_cast; ring
    rw [hcongr, hcomp, mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv,
      ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne'), one_mul]
  have htail_eq : P (x : ℂ) - P w =
      cα * ∫ u in Ioc (-δ) 0, g ((x : ℂ) + (u : ℂ) * cα) := by
    rw [← hwx_eq]
    have h1 : (∫ s in (0 : ℝ)..1, ((x : ℂ) - w) * g (w + (s : ℂ) * ((x : ℂ) - w))) =
        cα * ((δ : ℂ) * ∫ s in (0 : ℝ)..1, g ((x : ℂ) + (((δ * (s - 1) : ℝ) : ℂ) * cα))) := by
      rw [intervalIntegral.integral_const_mul, ← mul_assoc,
        show (x : ℂ) - w = cα * (δ : ℂ) by dsimp [w]; ring]
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      congr 1; dsimp [w]; push_cast; ring
    have h2 : (δ : ℂ) * (∫ s in (0 : ℝ)..1, g ((x : ℂ) + (((δ * (s - 1) : ℝ) : ℂ) * cα))) =
        ∫ u in (-δ)..0, g ((x : ℂ) + (u : ℂ) * cα) := by
      have hsub := intervalIntegral.integral_comp_sub_right
        (f := fun r : ℝ ↦ g ((x : ℂ) + (((δ * r : ℝ) : ℂ) * cα))) 1 (a := 0) (b := 1)
      have hmul := intervalIntegral.integral_comp_mul_left
        (f := fun u : ℝ ↦ g ((x : ℂ) + (u : ℂ) * cα)) (a := -1) (b := 0) hδ.ne'
      simp only [zero_sub, sub_self, mul_neg, mul_one, mul_zero] at hsub hmul
      rw [hsub, hmul, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hδ.ne'), one_mul]
    rw [h1, h2, intervalIntegral.integral_of_le (by linarith)]
  rw [← hlhs_eq, h01, htail_eq, intervalIntegral.integral_const_mul]

/-! ### Bounds and limits for `I₁`, `I₂`, `I₃` -/

private lemma easy_add_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hmx : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hr := (Real.rpow_le_rpow (add_nonneg ha hb) hmx hp).trans_eq
    (Real.mul_rpow zero_le_two (le_max_of_le_left ha))
  refine hr.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p))
  rcases le_total a b with hle | hle
  · rw [max_eq_right hle]; linarith [Real.rpow_nonneg ha p]
  · rw [max_eq_left hle]; linarith [Real.rpow_nonneg hb p]

private lemma easy_tail_neg_tendsto_zero {α h : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} (hT : 0 < T) {a : ℝ → ℝ} (haPos : ∀ t ∈ timeInterval T, 0 < a t)
    (haTop : Tendsto a (𝓝[>] 0) atTop) {Gext : ℝ → ℝ → ℂ → ℂ} {x : ℝ} (hx : 0 < x)
    {p : ℝ} (hp : p ∈ Ioo 0 2) {A₀ B₀ : ℝ → ℝ}
    (hA0 : ∀ t ∈ timeInterval T, 0 ≤ A₀ t) (hB0 : ∀ t ∈ timeInterval T, 0 ≤ B₀ t)
    (hbnd : ∀ t ∈ timeInterval T, ∀ z ∈ extendedSector α h,
      ‖reducedGreensKernel a Gext t x z‖ ≤ A₀ t * Real.exp (B₀ t * ‖z‖ ^ p))
    (hh : 0 ≤ h)
    (hA_bd : ∃ C, ∀ᶠ t in 𝓝[>] 0, A₀ t / Real.sqrt (a t) ≤ C)
    (hB_bd : ∃ C, ∀ᶠ t in 𝓝[>] 0, B₀ t ≤ C)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q) :
    Tendsto (fun t : ℝ ↦ Complex.exp ((α : ℂ) * Complex.I) * ∫ y in Ioi (0 : ℝ),
      Gext t x (-rotRayC α y) * F (-rotRayC α y)) (𝓝[>] 0) (𝓝 0) := by
  rcases (isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF) with
    ⟨_, AF, hAF, BF, hBF, hF_bnd⟩
  rcases hA_bd with ⟨CA, hCA⟩; rcases hB_bd with ⟨CB, hCB⟩
  set MA : ℝ := max CA 0; set MB₀ : ℝ := max CB 0
  set pq : ℝ := max p q; have hpq : pq ∈ Ioo 0 2 := greensMaxMemIoo hp hq
  have hsin := easy_sin_pos hα; have hcos := easy_cos_pos hα
  set c_s : ℝ := 2 * Real.sin α * Real.cos α; have hc_s : 0 < c_s := by positivity
  set MB : ℝ := MB₀ + BF; set M₀ : ℝ := AF * MA * Real.exp MB
  have h_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ∈ timeInterval T ∧ 1 ≤ a t ∧ A₀ t / Real.sqrt (a t) ≤ MA ∧ B₀ t ≤ MB₀ := by
    filter_upwards [easy_timeInterval_nhds hT, haTop (Ici_mem_atTop 1), hCA, hCB] with
      t ht ha1 hca hcb
    exact ⟨ht, ha1, hca.trans (le_max_left _ _), hcb.trans (le_max_left _ _)⟩
  have h_rescale_bound : ∀ t : ℝ, t ∈ timeInterval T → 1 ≤ a t →
      A₀ t / Real.sqrt (a t) ≤ MA → B₀ t ≤ MB₀ →
      ‖Complex.exp ((α : ℂ) * Complex.I) * ∫ y in Ioi (0 : ℝ),
        Gext t x (-rotRayC α y) * F (-rotRayC α y)‖ ≤
        ∫ v in Ioi (0 : ℝ), M₀ * Real.exp (-c_s * v ^ 2 -
          2 * Real.sqrt (a t) * Real.sin α * x * v + MB * v ^ pq) := fun t ht ha1 hAt hBt ↦ by
    have hat_pos : 0 < a t := haPos t ht
    have hsq_pos : 0 < Real.sqrt (a t) := Real.sqrt_pos.mpr hat_pos
    have hsq_ge1 : 1 ≤ Real.sqrt (a t) := Real.sqrt_one ▸ Real.sqrt_le_sqrt ha1
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    let φ : ℝ → ℂ := fun y ↦ Gext t x (-rotRayC α y) * F (-rotRayC α y)
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi φ 0 (inv_pos.mpr hsq_pos)
    rw [mul_zero, inv_inv] at hcomp
    have hrescaled : (∫ y in Ioi (0 : ℝ), φ y) =
        ∫ v in Ioi (0 : ℝ), (Real.sqrt (a t))⁻¹ • φ ((Real.sqrt (a t))⁻¹ * v) := by
      rw [integral_smul, hcomp, inv_smul_smul₀ hsq_pos.ne']
    rw [hrescaled]
    have hMaj_t_int : IntegrableOn (fun v : ℝ ↦ M₀ * Real.exp (-c_s * v ^ 2 -
        2 * Real.sqrt (a t) * Real.sin α * x * v + MB * v ^ pq)) (Ioi (0 : ℝ)) volume := by
      have h1 : IntegrableOn (fun v : ℝ ↦ M₀ * Real.exp (-c_s * v ^ 2 +
          (-2 * Real.sqrt (a t) * Real.sin α * x) * |v| + MB * |v| ^ pq)) (Ioi (0 : ℝ)) volume :=
        (integrable_exp_quad_lin_rpow_real hc_s _ (by positivity) hpq).const_mul _ |>.integrableOn
      refine h1.congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
      dsimp only; rw [abs_of_pos (mem_Ioi.mp hv)]; congr 2; ring
    refine norm_integral_le_of_norm_le hMaj_t_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    set y : ℝ := (Real.sqrt (a t))⁻¹ * v
    have hy_pos : 0 < y := mul_pos (inv_pos.mpr hsq_pos) hv
    have hz_mem : -rotRayC α y ∈ extendedSector α h :=
      doubleSector_subset_extendedSector hα.1.le hh
        (mem_doubleSector_iff.mpr (Or.inr (by simpa using mul_exp_I_mem_sectorPos hα hy_pos)))
    have hph : ‖Complex.exp (Complex.I * (a t : ℂ) * (-rotRayC α y - (x : ℂ)) ^ 2)‖ =
        Real.exp (-c_s * v ^ 2 - 2 * Real.sqrt (a t) * Real.sin α * x * v) := by
      rw [Complex.norm_exp]; congr 1
      have hre_id : (Complex.I * (a t : ℂ) * (-rotRayC α y - (x : ℂ)) ^ 2).re =
          -(2 * a t * Real.sin α * Real.cos α) * y ^ 2 - 2 * a t * Real.sin α * x * y := by
        rw [show rotRayC α y = (y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) from rfl]
        simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.I_re, Complex.I_im]
        ring
      have hsq_sq : a t * y ^ 2 = v ^ 2 := by
        dsimp [y]; rw [mul_pow, inv_pow, Real.sq_sqrt hat_pos.le]; field_simp [hat_pos.ne']
      have hsq_y : a t * y = Real.sqrt (a t) * v := by
        dsimp [y]; rw [← mul_assoc]; congr 1
        rw [mul_inv_eq_iff_eq_mul₀ hsq_pos.ne', Real.mul_self_sqrt hat_pos.le]
      rw [hre_id]; dsimp [c_s]
      linear_combination -2 * Real.sin α * Real.cos α * hsq_sq - 2 * Real.sin α * x * hsq_y
    have hnorm_z : ‖-rotRayC α y‖ ≤ v := by
      rw [norm_neg, norm_rotRayC, abs_of_pos hy_pos]
      dsimp [y]; rw [inv_mul_eq_div]; exact div_le_self hv.le hsq_ge1
    have hpair := easy_pair_exp_bound hp hq hsq_pos (le_max_right _ _) (le_max_right _ _) hAF hBF
      hv.le ((div_le_iff₀ hsq_pos).mp hAt) hBt
      ((hbnd t ht _ hz_mem).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnorm_z hp.1.le)
          (hB0 t ht))) (hA0 t ht)))
      ((hF_bnd _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnorm_z hq.1.le) hBF)) hAF))
    dsimp only [φ]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsq_pos.le),
      greensExt_eq_exp_mul_reduced a Gext t x (-rotRayC α y), mul_assoc, norm_mul, norm_mul,
      hph, mul_left_comm (Real.sqrt (a t))⁻¹]
    refine (mul_le_mul_of_nonneg_left hpair (Real.exp_nonneg _)).trans_eq ?_
    dsimp only [M₀, MB]; rw [mul_add, mul_one, Real.exp_add]
    rw [show Real.exp (-c_s * v ^ 2 - 2 * Real.sqrt (a t) * Real.sin α * x * v) *
        (AF * MA * (Real.exp (MB₀ + BF) * Real.exp ((MB₀ + BF) * v ^ pq))) =
        AF * MA * Real.exp (MB₀ + BF) *
          (Real.exp (-c_s * v ^ 2 - 2 * Real.sqrt (a t) * Real.sin α * x * v) *
            Real.exp ((MB₀ + BF) * v ^ pq)) by ring, ← Real.exp_add]
  have hRHS_lim : Tendsto (fun t : ℝ ↦ ∫ v in Ioi (0 : ℝ),
      M₀ * Real.exp (-c_s * v ^ 2 - 2 * Real.sqrt (a t) * Real.sin α * x * v + MB * v ^ pq))
      (𝓝[>] 0) (𝓝 0) := by
    have hdom' : IntegrableOn (fun v : ℝ ↦ M₀ * Real.exp (-c_s * v ^ 2 + 0 * |v| + MB * |v| ^ pq))
        (Ioi 0) volume :=
      (integrable_exp_quad_lin_rpow_real hc_s 0 (by positivity) hpq).const_mul _ |>.integrableOn
    have hlim_int : Tendsto (fun t : ℝ ↦ ∫ v in Ioi (0 : ℝ), M₀ * Real.exp (-c_s * v ^ 2 -
        2 * Real.sqrt (a t) * Real.sin α * x * v + MB * v ^ pq)) (𝓝[>] 0)
        (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun v : ℝ ↦ M₀ * Real.exp (-c_s * v ^ 2 + 0 * |v| + MB * |v| ^ pq)) ?_ ?_ hdom' ?_
      · filter_upwards [self_mem_nhdsWithin] with t _
        refine ((Continuous.continuousOn ?_).aestronglyMeasurable measurableSet_Ioi)
        exact continuous_const.mul (Real.continuous_exp.comp
          ((((continuous_const.mul (continuous_pow 2)).sub (continuous_const.mul continuous_id)).add
            (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hpq.1.le)))))
      · filter_upwards [h_ev] with t _
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
        rw [Real.norm_of_nonneg (by positivity), abs_of_pos hv, zero_mul, add_zero]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have : 0 ≤ 2 * Real.sqrt (a t) * Real.sin α * x * v := by
          have := Real.sqrt_nonneg (a t); positivity
        linarith
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
        have hmul_top : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt (a t) * Real.sin α * x * v)
            (𝓝[>] 0) atTop :=
          (Tendsto.atTop_mul_const (by positivity : 0 < 2 * Real.sin α * x * v)
            (Real.tendsto_sqrt_atTop.comp haTop)).congr fun t ↦ by dsimp; ring
        have hexp_atBot : Tendsto (fun t : ℝ ↦ -c_s * v ^ 2 -
            2 * Real.sqrt (a t) * Real.sin α * x * v + MB * v ^ pq) (𝓝[>] 0) atBot :=
          ((tendsto_const_nhds (x := -c_s * v ^ 2 + MB * v ^ pq)).add_atBot
            (tendsto_neg_atTop_atBot.comp hmul_top)).congr fun t ↦ by dsimp; ring
        simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hexp_atBot).const_mul M₀
    simpa using hlim_int
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRHS_lim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [h_ev] with t ⟨ht, ha1, hAt, hBt⟩
  exact h_rescale_bound t ht ha1 hAt hBt

private lemma easy_seg_gamma2_tendsto_zero {α h : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    (hh : 0 < h) {T : ℝ≥0∞} (hT : 0 < T) {a : ℝ → ℝ} (haPos : ∀ t ∈ timeInterval T, 0 < a t)
    (haTop : Tendsto a (𝓝[>] 0) atTop) {Gext : ℝ → ℝ → ℂ → ℂ} {x δ : ℝ} (hx : 0 < x)
    (hδ : 0 < δ) (hδ_h : δ * Real.sin α ≤ h / 2) (hδ_x : δ ≤ x / 4)
    {p : ℝ} (hp : p ∈ Ioo 0 2) {A₀ B₀ : ℝ → ℝ}
    (hA0 : ∀ t ∈ timeInterval T, 0 ≤ A₀ t) (hB0 : ∀ t ∈ timeInterval T, 0 ≤ B₀ t)
    (hbnd : ∀ t ∈ timeInterval T, ∀ z ∈ extendedSector α h,
      ‖reducedGreensKernel a Gext t x z‖ ≤ A₀ t * Real.exp (B₀ t * ‖z‖ ^ p))
    (hA_bd : ∃ C, ∀ᶠ t in 𝓝[>] 0, A₀ t / Real.sqrt (a t) ≤ C)
    (hB_bd : ∃ C, ∀ᶠ t in 𝓝[>] 0, B₀ t ≤ C)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q) :
    Tendsto (fun t : ℝ ↦
      ((x : ℂ) - (δ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
        ∫ s in (0 : ℝ)..1,
          Gext t x ((s : ℂ) * ((x : ℂ) - (δ : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) *
            F ((s : ℂ) * ((x : ℂ) - (δ : ℂ) * Complex.exp ((α : ℂ) * Complex.I))))
      (𝓝[>] 0) (𝓝 0) := by
  rcases (isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF) with
    ⟨_, AF, hAF, BF, hBF, hF_bnd⟩
  rcases hA_bd with ⟨CA, hCA⟩; rcases hB_bd with ⟨CB, hCB⟩
  set MA : ℝ := max CA 0; set MB₀ : ℝ := max CB 0
  set pq : ℝ := max p q; have hpq : pq ∈ Ioo 0 2 := greensMaxMemIoo hp hq
  have hsin := easy_sin_pos hα; have hcos := easy_cos_pos hα
  let cα : ℂ := Complex.exp ((α : ℂ) * Complex.I); let w : ℂ := (x : ℂ) - (δ : ℂ) * cα
  have hw_mem : w ∈ extOpenPos α h := by
    simpa [w, cα, sub_eq_add_neg, neg_mul] using
      ray_shift_mem_extOpenPos hα hh hx hδ_h hδ_x (u := -δ) le_rfl
  set c₂ : ℝ := 2 * δ ^ 2 * Real.sin α * Real.cos α; have hc₂ : 0 < c₂ := by positivity
  set C₀ : ℝ := ‖w‖ * AF * MA * Real.exp ((MB₀ + BF) * (1 + ‖w‖ ^ pq)) / c₂
  have hRHS : Tendsto (fun t : ℝ ↦ C₀ / Real.sqrt (a t)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp haTop)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRHS
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [easy_timeInterval_nhds hT, hCA, hCB] with t ht hca hcb
  have hat_pos : 0 < a t := haPos t ht
  have hsq_pos : 0 < Real.sqrt (a t) := Real.sqrt_pos.mpr hat_pos
  have hAt : A₀ t ≤ MA * Real.sqrt (a t) := (div_le_iff₀ hsq_pos).mp (hca.trans (le_max_left _ _))
  have hBt : B₀ t ≤ MB₀ := hcb.trans (le_max_left _ _)
  set κ : ℝ := a t * c₂; have hκ : 0 < κ := mul_pos hat_pos hc₂
  have hpt : ∀ s ∈ Ι (0 : ℝ) 1, ‖Gext t x ((s : ℂ) * w) * F ((s : ℂ) * w)‖ ≤
      (AF * (MA * Real.sqrt (a t)) * Real.exp ((MB₀ + BF) * (1 + ‖w‖ ^ pq))) *
        Real.exp (-κ * s) := fun s hs ↦ by
    rw [uIoc_of_le zero_le_one] at hs
    have hsw_mem : (s : ℂ) * w ∈ extendedSector α h :=
      extOpenPos_subset_extendedSector hα (smul_mem_extOpenPos_of_mem hw_mem hs.1 hs.2 hh)
    have hsw_norm : ‖(s : ℂ) * w‖ ≤ ‖w‖ := by
      rw [norm_mul, Complex.norm_of_nonneg hs.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    have hph : ‖Complex.exp (Complex.I * (a t : ℂ) * ((s : ℂ) * w - (x : ℂ)) ^ 2)‖ ≤
        Real.exp (-κ * s) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      have hre_id : (Complex.I * (a t : ℂ) * ((s : ℂ) * w - (x : ℂ)) ^ 2).re =
          -2 * a t * δ * Real.sin α * s * ((1 - s) * x + s * δ * Real.cos α) := by
        dsimp [w, cα]
        simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Complex.I_re, Complex.I_im]
        ring
      have hconv_ge : δ * Real.cos α ≤ (1 - s) * x + s * δ * Real.cos α := by
        have hdx : δ * Real.cos α ≤ x := by nlinarith [Real.cos_le_one α]
        nlinarith [hs.1, hs.2]
      have hpref_nn : 0 ≤ 2 * a t * δ * Real.sin α * s := mul_nonneg (by positivity) hs.1.le
      have hmul_ge := mul_le_mul_of_nonneg_left hconv_ge hpref_nn
      rw [hre_id]; dsimp [κ, c₂]; linarith
    have hpair := greensCombinedExpBound hp hq (hA0 t ht) (hB0 t ht) hAF hBF
      (hbnd t ht _ hsw_mem) (hF_bnd _)
    have hpair2 : ‖reducedGreensKernel a Gext t x ((s : ℂ) * w) * F ((s : ℂ) * w)‖ ≤
        AF * (MA * Real.sqrt (a t)) * Real.exp ((MB₀ + BF) * (1 + ‖w‖ ^ pq)) := by
      refine hpair.trans ?_
      have h1 : AF * A₀ t * Real.exp (B₀ t + BF) ≤
          AF * (MA * Real.sqrt (a t)) * Real.exp (MB₀ + BF) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hAt hAF) (Real.exp_le_exp.mpr (by linarith))
          (Real.exp_nonneg _) (mul_nonneg hAF (mul_nonneg (le_max_right _ _) hsq_pos.le))
      have h2 : Real.exp ((B₀ t + BF) * ‖(s : ℂ) * w‖ ^ pq) ≤ Real.exp ((MB₀ + BF) * ‖w‖ ^ pq) :=
        Real.exp_le_exp.mpr (mul_le_mul (by linarith) (Real.rpow_le_rpow (norm_nonneg _)
          hsw_norm hpq.1.le) (Real.rpow_nonneg (norm_nonneg _) pq)
          (add_nonneg (le_max_right _ _) hBF))
      refine (mul_le_mul h1 h2 (Real.exp_nonneg _)
        (mul_nonneg (mul_nonneg hAF (mul_nonneg (le_max_right _ _) hsq_pos.le))
          (Real.exp_nonneg _))).trans_eq ?_
      rw [mul_assoc (AF * (MA * Real.sqrt (a t))), ← Real.exp_add]; congr 2; ring
    rw [greensExt_eq_exp_mul_reduced a Gext t x ((s : ℂ) * w), mul_assoc, norm_mul]
    exact (mul_le_mul hph hpair2 (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)
  have hint_exp : ∫ s in (0 : ℝ)..1, Real.exp (-κ * s) = (1 - Real.exp (-κ)) / κ := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ -(Real.exp (-κ * r) / κ)) (Real.exp (-κ * s)) s := fun s _ ↦ by
      have hl : HasDerivAt (fun r : ℝ ↦ -κ * r) (-κ) s := by
        simpa using (hasDerivAt_id s).const_mul (-κ)
      exact (((Real.hasDerivAt_exp _).comp s hl).div_const κ).neg.congr_deriv
        (by field_simp [hκ.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-κ * s)).intervalIntegrable 0 1)]
    simp only [mul_one, mul_zero, Real.exp_zero]; ring
  have hint_le : ‖∫ s in (0 : ℝ)..1, Gext t x ((s : ℂ) * w) * F ((s : ℂ) * w)‖ ≤
      (AF * (MA * Real.sqrt (a t)) * Real.exp ((MB₀ + BF) * (1 + ‖w‖ ^ pq))) * (1 / κ) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (zero_le_one : (0 : ℝ) ≤ 1)
      (ae_of_all _ fun s hs ↦ hpt s (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs))
      ((by fun_prop : Continuous fun s : ℝ ↦
        (AF * (MA * Real.sqrt (a t)) * Real.exp ((MB₀ + BF) * (1 + ‖w‖ ^ pq))) *
          Real.exp (-κ * s)).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul, hint_exp] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith [Real.exp_nonneg (-κ)]) hκ.le) (by positivity))
  change ‖w * ∫ s in (0 : ℝ)..1, Gext t x ((s : ℂ) * w) * F ((s : ℂ) * w)‖ ≤ C₀ / Real.sqrt (a t)
  rw [norm_mul]; refine (mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)).trans_eq ?_
  have hdiv : Real.sqrt (a t) / a t = (Real.sqrt (a t))⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt hat_pos.le, div_self hat_pos.ne'])
  calc ‖w‖ * ((AF * (MA * Real.sqrt (a t)) * Real.exp ((MB₀ + BF) * (1 + ‖w‖ ^ pq))) *
          (1 / (a t * c₂)))
      = C₀ * (Real.sqrt (a t) / a t) := by dsimp [C₀]; ring
    _ = C₀ / Real.sqrt (a t) := by rw [hdiv, div_eq_mul_inv]

private lemma easy_ray_gamma3_tendsto {α h : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    (hh : 0 < h) {T : ℝ≥0∞} (hT : 0 < T) {a : ℝ → ℝ} (haPos : ∀ t ∈ timeInterval T, 0 < a t)
    (haTop : Tendsto a (𝓝[>] 0) atTop) {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ}
    {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hδ_h : δ * Real.sin α ≤ h / 2) (hδ_x : δ ≤ x / 4)
    (hreal_diag : ∀ t ∈ timeInterval T, Gext t x (x : ℂ) = G t x x)
    (hhol : ∀ t ∈ timeInterval T, ContinuousOn (Gext t x) (extendedSector α h) ∧
      DifferentiableOn ℂ (Gext t x) (interior (extendedSector α h)))
    {p : ℝ} (hp : p ∈ Ioo 0 2) {A₀ B₀ : ℝ → ℝ}
    (hA0 : ∀ t ∈ timeInterval T, 0 ≤ A₀ t) (hB0 : ∀ t ∈ timeInterval T, 0 ≤ B₀ t)
    (hbnd : ∀ t ∈ timeInterval T, ∀ z ∈ extendedSector α h,
      ‖reducedGreensKernel a Gext t x z‖ ≤ A₀ t * Real.exp (B₀ t * ‖z‖ ^ p))
    (hA_bd : ∃ C, ∀ᶠ t in 𝓝[>] 0, A₀ t / Real.sqrt (a t) ≤ C)
    (hB_bd : ∃ C, ∀ᶠ t in 𝓝[>] 0, B₀ t ≤ C)
    (hdiag : Tendsto (fun t ↦ G t x x / (Real.sqrt (a t) : ℂ)) (𝓝[>] 0)
      (𝓝 (((Complex.I * (Real.pi : ℂ)) ^ (1 / 2 : ℂ))⁻¹)))
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q) :
    Tendsto (fun t : ℝ ↦ Complex.exp ((α : ℂ) * Complex.I) * ∫ u in Ioi (-δ),
      Gext t x ((x : ℂ) + (u : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
        F ((x : ℂ) + (u : ℂ) * Complex.exp ((α : ℂ) * Complex.I)))
      (𝓝[>] 0) (𝓝 (F (x : ℂ))) := by
  rcases (isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF) with
    ⟨hF_diff, AF, hAF, BF, hBF, hF_bnd⟩
  rcases hA_bd with ⟨CA, hCA⟩; rcases hB_bd with ⟨CB, hCB⟩
  set MA : ℝ := max CA 0; set MB₀ : ℝ := max CB 0
  set pq : ℝ := max p q; have hpq : pq ∈ Ioo 0 2 := greensMaxMemIoo hp hq
  have hsin := easy_sin_pos hα; have hcos := easy_cos_pos hα
  set c_s : ℝ := 2 * Real.sin α * Real.cos α; have hc_s : 0 < c_s := by positivity
  let cα : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  set MB : ℝ := MB₀ + BF; set M₀ : ℝ := AF * MA * Real.exp MB * Real.exp (MB * 2 ^ pq * x ^ pq)
  let dom : ℝ → ℝ := fun v ↦ M₀ * Real.exp (-c_s * v ^ 2 + 0 * |v| + (MB * 2 ^ pq) * |v| ^ pq)
  have hdom_int : Integrable dom volume :=
    (integrable_exp_quad_lin_rpow_real hc_s 0 (by positivity) hpq).const_mul M₀
  let L₀ : ℂ := ((Complex.I * (Real.pi : ℂ)) ^ (1 / 2 : ℂ))⁻¹
  let limFn : ℝ → ℂ := fun v ↦
    L₀ * Complex.exp (Complex.I * (v : ℂ) ^ 2 * Complex.exp (2 * (α : ℂ) * Complex.I)) * F (x : ℂ)
  let fn : ℝ → ℝ → ℂ := fun t ↦ (Ioi (-δ * Real.sqrt (a t))).indicator fun v ↦
    ((Real.sqrt (a t))⁻¹ : ℂ) *
      Gext t x ((x : ℂ) + (((Real.sqrt (a t))⁻¹ * v : ℝ) : ℂ) * cα) *
        F ((x : ℂ) + (((Real.sqrt (a t))⁻¹ * v : ℝ) : ℂ) * cα)
  have h_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ∈ timeInterval T ∧ 1 ≤ a t ∧ A₀ t / Real.sqrt (a t) ≤ MA ∧ B₀ t ≤ MB₀ := by
    filter_upwards [easy_timeInterval_nhds hT, haTop (Ici_mem_atTop 1), hCA, hCB] with
      t ht ha1 hca hcb
    exact ⟨ht, ha1, hca.trans (le_max_left _ _), hcb.trans (le_max_left _ _)⟩
  have hint_lim : Tendsto (fun t : ℝ ↦ ∫ v : ℝ, fn t v) (𝓝[>] 0) (𝓝 (∫ v : ℝ, limFn v)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · filter_upwards [easy_timeInterval_nhds hT] with t ht
      have hsq_pos : 0 < Real.sqrt (a t) := Real.sqrt_pos.mpr (haPos t ht)
      have hcont_on : ContinuousOn (fun v : ℝ ↦ ((Real.sqrt (a t))⁻¹ : ℂ) *
          Gext t x ((x : ℂ) + (((Real.sqrt (a t))⁻¹ * v : ℝ) : ℂ) * cα) *
            F ((x : ℂ) + (((Real.sqrt (a t))⁻¹ * v : ℝ) : ℂ) * cα))
          (Ioi (-δ * Real.sqrt (a t))) := by
        refine (continuousOn_const.mul ((hhol t ht).1.comp (by fun_prop) fun v hv ↦ ?_)).mul
          (hF_diff.continuous.comp (by fun_prop)).continuousOn
        refine extOpenPos_subset_extendedSector hα (ray_shift_mem_extOpenPos hα hh hx hδ_h hδ_x ?_)
        rw [← div_eq_inv_mul, le_div_iff₀ hsq_pos]; linarith [mem_Ioi.mp hv]
      exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
        (hcont_on.aestronglyMeasurable measurableSet_Ioi)
    · filter_upwards [h_ev] with t ⟨ht, ha1, hAt, hBt⟩
      have hat_pos : 0 < a t := haPos t ht
      have hsq_pos : 0 < Real.sqrt (a t) := Real.sqrt_pos.mpr hat_pos
      have hsq_ge1 : 1 ≤ Real.sqrt (a t) := Real.sqrt_one ▸ Real.sqrt_le_sqrt ha1
      refine Eventually.of_forall fun v ↦ ?_
      dsimp only [fn]
      by_cases hv : v ∈ Ioi (-δ * Real.sqrt (a t))
      · rw [Set.indicator_of_mem hv]
        set u : ℝ := (Real.sqrt (a t))⁻¹ * v
        have hu_ge : -δ ≤ u := by
          dsimp [u]; rw [← div_eq_inv_mul, le_div_iff₀ hsq_pos]; linarith [mem_Ioi.mp hv]
        set z : ℂ := (x : ℂ) + (u : ℂ) * cα
        have hz_mem : z ∈ extendedSector α h :=
          extOpenPos_subset_extendedSector hα (ray_shift_mem_extOpenPos hα hh hx hδ_h hδ_x hu_ge)
        have hph : ‖Complex.exp (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2)‖ =
            Real.exp (-c_s * v ^ 2) := by
          rw [Complex.norm_exp]; congr 1
          have hre_id : (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2).re =
              -(2 * a t * Real.sin α * Real.cos α) * u ^ 2 := by
            rw [show z - (x : ℂ) = (u : ℂ) * cα by dsimp [z]; ring]; dsimp [cα]
            simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.I_re, Complex.I_im]
            ring
          have hsq_sq : a t * u ^ 2 = v ^ 2 := by
            dsimp [u]; rw [mul_pow, inv_pow, Real.sq_sqrt hat_pos.le]; field_simp [hat_pos.ne']
          rw [hre_id]; dsimp [c_s]; linear_combination -2 * Real.sin α * Real.cos α * hsq_sq
        have hnorm_z : ‖z‖ ≤ x + |v| := by
          have h1 : ‖z‖ ≤ x + |u| := (norm_add_le _ _).trans_eq (by
            rw [Complex.norm_of_nonneg hx.le, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs])
          have hu_le : |u| ≤ |v| := by
            dsimp [u]; rw [abs_mul, abs_inv, abs_of_pos hsq_pos, inv_mul_eq_div]
            exact div_le_self (abs_nonneg v) hsq_ge1
          linarith
        have hpair := easy_pair_exp_bound hp hq hsq_pos (le_max_right _ _) (le_max_right _ _)
          hAF hBF (by positivity : 0 ≤ x + |v|) ((div_le_iff₀ hsq_pos).mp hAt) hBt
          ((hbnd t ht z hz_mem).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnorm_z hp.1.le)
              (hB0 t ht))) (hA0 t ht)))
          ((hF_bnd z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnorm_z hq.1.le)
              hBF)) hAF))
        have hxv_pq := easy_add_rpow_le hx.le (abs_nonneg v) hpq.1.le
        have hpair2 : (Real.sqrt (a t))⁻¹ * (‖reducedGreensKernel a Gext t x z‖ * ‖F z‖) ≤
            M₀ * Real.exp ((MB * 2 ^ pq) * |v| ^ pq) := by
          refine hpair.trans ?_; dsimp only [M₀, MB]
          rw [mul_assoc (AF * MA * Real.exp _), ← Real.exp_add, mul_assoc (AF * MA), ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left hxv_pq (by positivity : 0 ≤ MB₀ + BF)]
        rw [mul_assoc, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hsq_pos.le),
          greensExt_eq_exp_mul_reduced a Gext t x z, mul_assoc, norm_mul, norm_mul, hph,
          mul_left_comm (Real.sqrt (a t))⁻¹]
        refine (mul_le_mul_of_nonneg_left hpair2 (Real.exp_nonneg _)).trans_eq ?_
        dsimp only [dom]
        rw [zero_mul, add_zero, mul_left_comm (Real.exp (-c_s * v ^ 2)), ← Real.exp_add]
      · rw [Set.indicator_of_notMem hv, norm_zero]; dsimp only [dom]; positivity
    · refine Eventually.of_forall fun v ↦ ?_
      have hsq_top := Real.tendsto_sqrt_atTop.comp haTop
      have hbot : Tendsto (fun t : ℝ ↦ -δ * Real.sqrt (a t)) (𝓝[>] 0) atBot :=
        (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hδ hsq_top)).congr fun t ↦ by
          dsimp; ring
      have hev_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), v ∈ Ioi (-δ * Real.sqrt (a t)) :=
        hbot.eventually (eventually_lt_atBot v)
      let z_fn : ℝ → ℂ := fun t ↦ (x : ℂ) + (((Real.sqrt (a t))⁻¹ * v : ℝ) : ℂ) * cα
      have hz_lim : Tendsto z_fn (𝓝[>] 0) (𝓝 (x : ℂ)) := by
        have hinv : Tendsto (fun t : ℝ ↦ (Real.sqrt (a t))⁻¹ * v) (𝓝[>] 0) (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp hsq_top).mul_const v
        simpa [z_fn] using tendsto_const_nhds.add
          (((Complex.continuous_ofReal.tendsto 0).comp hinv).mul_const cα)
      have hred_lim := tendsto_reducedGreensKernel_div_sqrt_of_tendsto hα hh hT haPos hx
        hreal_diag (fun t ht ↦ (hhol t ht).2) hp hA0 hB0 hbnd ⟨CA, hCA⟩ ⟨CB, hCB⟩ hdiag hz_lim
      have hprod_lim : Tendsto (fun t : ℝ ↦
          (reducedGreensKernel a Gext t x (z_fn t) / (Real.sqrt (a t) : ℂ)) *
            Complex.exp (Complex.I * (v : ℂ) ^ 2 * Complex.exp (2 * (α : ℂ) * Complex.I)) *
            F (z_fn t)) (𝓝[>] 0) (𝓝 (limFn v)) :=
        (hred_lim.mul tendsto_const_nhds).mul ((hF_diff.continuous.tendsto (x : ℂ)).comp hz_lim)
      refine hprod_lim.congr' ?_
      filter_upwards [hev_mem, easy_timeInterval_nhds hT] with t hvt ht
      have hat_pos : 0 < a t := haPos t ht
      dsimp only [fn]; rw [Set.indicator_of_mem hvt]
      have hphase : Complex.I * (a t : ℂ) * (z_fn t - (x : ℂ)) ^ 2 =
          Complex.I * (v : ℂ) ^ 2 * Complex.exp (2 * (α : ℂ) * Complex.I) := by
        have hzx : z_fn t - (x : ℂ) = (((Real.sqrt (a t))⁻¹ * v : ℝ) : ℂ) * cα := by
          dsimp [z_fn]; ring
        have hc2 : cα ^ 2 = Complex.exp (2 * (α : ℂ) * Complex.I) := by
          dsimp [cα]; rw [← Complex.exp_nat_mul]; push_cast; ring
        have ha_sq : (a t : ℂ) * ((Real.sqrt (a t))⁻¹ : ℂ) ^ 2 = 1 := by
          have hsq : (Real.sqrt (a t) : ℂ) ^ 2 = (a t : ℂ) := by
            exact_mod_cast Real.sq_sqrt hat_pos.le
          have hsq0 : (Real.sqrt (a t) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hat_pos).ne'
          rw [← hsq]; field_simp [hsq0]
        rw [hzx, mul_pow, hc2]; push_cast
        rw [show Complex.I * (a t : ℂ) * ((((Real.sqrt (a t))⁻¹ : ℂ) * (v : ℂ)) ^ 2 *
            Complex.exp (2 * (α : ℂ) * Complex.I)) = Complex.I * ((a t : ℂ) *
            ((Real.sqrt (a t))⁻¹ : ℂ) ^ 2) * (v : ℂ) ^ 2 *
            Complex.exp (2 * (α : ℂ) * Complex.I) by ring, ha_sq, mul_one]
      rw [greensExt_eq_exp_mul_reduced a Gext t x (z_fn t), hphase]
      dsimp only [z_fn]; rw [div_eq_mul_inv]; ring
  have hI3_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      cα * (∫ u in Ioi (-δ), Gext t x ((x : ℂ) + (u : ℂ) * cα) *
        F ((x : ℂ) + (u : ℂ) * cα)) = cα * ∫ v : ℝ, fn t v := by
    filter_upwards [easy_timeInterval_nhds hT] with t ht
    have hsq_pos : 0 < Real.sqrt (a t) := Real.sqrt_pos.mpr (haPos t ht)
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi (E := ℂ)
      (fun u : ℝ ↦ Gext t x ((x : ℂ) + (u : ℂ) * cα) * F ((x : ℂ) + (u : ℂ) * cα))
      (-δ * Real.sqrt (a t)) (inv_pos.mpr hsq_pos)
    rw [show (Real.sqrt (a t))⁻¹ * (-δ * Real.sqrt (a t)) = -δ by field_simp [hsq_pos.ne'],
      inv_inv] at hcomp
    rw [show (∫ u in Ioi (-δ), Gext t x ((x : ℂ) + (u : ℂ) * cα) * F ((x : ℂ) + (u : ℂ) * cα)) =
        (Real.sqrt (a t))⁻¹ • ∫ v in Ioi (-δ * Real.sqrt (a t)),
          Gext t x ((x : ℂ) + (((Real.sqrt (a t))⁻¹ * v : ℝ) : ℂ) * cα) *
            F ((x : ℂ) + (((Real.sqrt (a t))⁻¹ * v : ℝ) : ℂ) * cα) by
      rw [hcomp, inv_smul_smul₀ hsq_pos.ne'], ← integral_smul]
    congr 1; rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    by_cases hv : v ∈ Ioi (-δ * Real.sqrt (a t))
    · simp only [fn]; rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, Complex.real_smul,
        Complex.ofReal_inv]; ring
    · simp only [fn, neg_mul] at hv ⊢
      rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv]
  have hlim_cα := (tendsto_const_nhds (x := cα)).mul hint_lim
  have hfinal_val : cα * ∫ v : ℝ, limFn v = F (x : ℂ) := by
    have heq : (∫ v : ℝ, limFn v) = L₀ * (∫ v : ℝ, Complex.exp (Complex.I * (v : ℂ) ^ 2 *
        Complex.exp (2 * (α : ℂ) * Complex.I))) * F (x : ℂ) := by
      dsimp only [limFn]; rw [integral_mul_const, integral_const_mul]
    rw [heq, show cα * (L₀ * (∫ v : ℝ, Complex.exp (Complex.I * (v : ℂ) ^ 2 *
        Complex.exp (2 * (α : ℂ) * Complex.I))) * F (x : ℂ)) =
      (cα * L₀ * ∫ v : ℝ, Complex.exp (Complex.I * (v : ℂ) ^ 2 *
        Complex.exp (2 * (α : ℂ) * Complex.I))) * F (x : ℂ) by ring,
      rotated_gaussian_prefactor_eq hα, one_mul]
  rw [hfinal_val] at hlim_cα; exact hlim_cα.congr' (hI3_eq.mono fun _ ht ↦ ht.symm)

/-! ### Core proof for `x > 0` (`main.tex:606-715`) -/

private lemma easy_add_sectorPos {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {x : ℝ} (hx : 0 < x) :
    (∀ z ∈ sectorPos α, (x : ℂ) + z ∈ doubleSector α) ∧
    (∀ z ∈ interior (sectorPos α), (x : ℂ) + z ∈ interior (doubleSector α)) ∧
    (∀ {f : ℂ → ℂ} {A B p : ℝ}, 0 ≤ A → 0 ≤ B → p ∈ Ioo 0 2 →
      (∀ w ∈ doubleSector α, ‖f w‖ ≤ A * Real.exp (B * ‖w‖ ^ p)) →
      ∀ z ∈ sectorPos α,
        ‖f ((x : ℂ) + z)‖ ≤ A * Real.exp (B * 2 ^ p * x ^ p) * Real.exp (B * 2 ^ p * ‖z‖ ^ p)) := by
  have hpos_mem : ∀ z ∈ sectorPos α, (x : ℂ) + z ∈ doubleSector α := fun z hz ↦ by
    rcases (mem_sectorPos_iff_cone hα).mp hz with ⟨_, him, hcone⟩
    refine sectorPos_subset_doubleSector α
      ((mem_sectorPos_iff_cone hα).mpr ⟨?_, by simpa using him, ?_⟩)
    · have hre : 0 < ((x : ℂ) + z).re := by
        have hsin := easy_sin_pos hα; have hcos := easy_cos_pos hα
        have : 0 ≤ z.re := by nlinarith
        simp only [Complex.add_re, Complex.ofReal_re]; linarith
      exact fun h0 ↦ by simp [h0] at hre
    · have hsin := easy_sin_pos hα
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.add_re, Complex.ofReal_re]
      nlinarith
  refine ⟨hpos_mem, fun z hz ↦ ?_, fun {f A B p} hA hB hp hf z hz ↦ ?_⟩
  · rcases (mem_interior_sectorPos_iff_cone hα).mp hz with ⟨him, hcone⟩
    refine interior_sectorPos_subset_interior_doubleSector α
      ((mem_interior_sectorPos_iff_cone hα).mpr ⟨by simpa using him, ?_⟩)
    have hsin := easy_sin_pos hα
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.add_re, Complex.ofReal_re]
    nlinarith
  · have htri : ‖(x : ℂ) + z‖ ≤ x + ‖z‖ :=
      (norm_add_le _ _).trans_eq (by rw [Complex.norm_real, Real.norm_of_nonneg hx.le])
    have hnorm_p : ‖(x : ℂ) + z‖ ^ p ≤ 2 ^ p * (x ^ p + ‖z‖ ^ p) :=
      (Real.rpow_le_rpow (norm_nonneg _) htri hp.1.le).trans
        (easy_add_rpow_le hx.le (norm_nonneg z) hp.1.le)
    refine ((hf _ (hpos_mem z hz)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnorm_p hB)) hA)).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma easy_initial_pos_core {α h : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) (hh : 0 < h)
    {T : ℝ≥0∞} (hT : 0 < T) {a : ℝ → ℝ} (haPos : ∀ t ∈ timeInterval T, 0 < a t)
    (haTop : Tendsto a (𝓝[>] 0) atTop) {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ}
    {x : ℝ} (hx : 0 < x)
    (hreal : ∀ t ∈ timeInterval T, ∀ (y : ℝ), y ≠ 0 → Gext t x (y : ℂ) = G t x y)
    (hhol : ∀ t ∈ timeInterval T, ContinuousOn (Gext t x) (extendedSector α h) ∧
      DifferentiableOn ℂ (Gext t x) (interior (extendedSector α h)))
    {p : ℝ} (hp : p ∈ Ioo 0 2) {A₀ B₀ : ℝ → ℝ}
    (hA0 : ∀ t ∈ timeInterval T, 0 ≤ A₀ t) (hB0 : ∀ t ∈ timeInterval T, 0 ≤ B₀ t)
    (hbnd : ∀ t ∈ timeInterval T, ∀ z ∈ extendedSector α h,
      ‖reducedGreensKernel a Gext t x z‖ ≤ A₀ t * Real.exp (B₀ t * ‖z‖ ^ p))
    (hA_bd : ∃ C, ∀ᶠ t in 𝓝[>] 0, A₀ t / Real.sqrt (a t) ≤ C)
    (hB_bd : ∃ C, ∀ᶠ t in 𝓝[>] 0, B₀ t ≤ C)
    (hdiag : Tendsto (fun t ↦ G t x x / (Real.sqrt (a t) : ℂ)) (𝓝[>] 0)
      (𝓝 (((Complex.I * (Real.pi : ℂ)) ^ (1 / 2 : ℂ))⁻¹)))
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q) :
    Tendsto (fun t ↦ waveFunction G F t x) (𝓝[>] 0) (𝓝 (F (x : ℂ))) := by
  have hsin := easy_sin_pos hα; have hcos := easy_cos_pos hα
  rcases (isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF) with
    ⟨hF_diff, AF, hAF, BF, hBF, hF_bnd⟩
  set δ : ℝ := min (h / (2 * Real.sin α)) (x / 4)
  have hδ : 0 < δ := lt_min (div_pos hh (by positivity)) (by positivity)
  have hδ_x : δ ≤ x / 4 := min_le_right _ _
  have hδ_h : δ * Real.sin α ≤ h / 2 := (le_div_iff₀ hsin).mp ((min_le_left _ _).trans_eq (by ring))
  let cα : ℂ := Complex.exp ((α : ℂ) * Complex.I); let w : ℂ := (x : ℂ) - (δ : ℂ) * cα
  set pq : ℝ := max p q; have hpq : pq ∈ Ioo 0 2 := greensMaxMemIoo hp hq
  let I1 : ℝ → ℂ := fun t ↦ cα * ∫ y in Ioi (0 : ℝ), Gext t x (-rotRayC α y) * F (-rotRayC α y)
  let I2 : ℝ → ℂ := fun t ↦ w * ∫ s in (0 : ℝ)..1, Gext t x ((s : ℂ) * w) * F ((s : ℂ) * w)
  let I3 : ℝ → ℂ := fun t ↦
    cα * ∫ u in Ioi (-δ), Gext t x ((x : ℂ) + (u : ℂ) * cα) * F ((x : ℂ) + (u : ℂ) * cα)
  have hsplit : ∀ t ∈ timeInterval T, waveFunction G F t x = I1 t + I2 t + I3 t := fun t ht ↦ by
    have hat_pos : 0 < a t := haPos t ht
    have hA₀ := hA0 t ht; have hB₀ := hB0 t ht
    let f : ℂ → ℂ := fun z ↦ reducedGreensKernel a Gext t x z * F z
    have hred_cont_D : ContinuousOn (fun z ↦ reducedGreensKernel a Gext t x z)
        (extendedSector α h) :=
      ((Continuous.continuousOn (by fun_prop : Continuous fun z : ℂ ↦
        Complex.exp (-Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2))).mul
        (hhol t ht).1).congr fun z _ ↦ reducedGreensKernel_def a Gext t x z
    have hf_cont_S : ContinuousOn f (doubleSector α) :=
      (hred_cont_D.mul hF_diff.continuous.continuousOn).mono
        (doubleSector_subset_extendedSector hα.1.le hh.le)
    have hred_holo_D : DifferentiableOn ℂ (fun z ↦ reducedGreensKernel a Gext t x z)
        (interior (extendedSector α h)) :=
      ((Differentiable.differentiableOn (by fun_prop : Differentiable ℂ fun z : ℂ ↦
        Complex.exp (-Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2))).mul
        (hhol t ht).2).congr fun z _ ↦ reducedGreensKernel_def a Gext t x z
    have hf_holo_S : DifferentiableOn ℂ f (interior (doubleSector α)) :=
      (hred_holo_D.mono (interior_mono (doubleSector_subset_extendedSector hα.1.le hh.le))).mul
        hF_diff.differentiableOn
    set A_tot : ℝ := AF * A₀ t * Real.exp (B₀ t + BF); set B_tot : ℝ := B₀ t + BF
    have hA_tot_nn : 0 ≤ A_tot := by positivity
    have hB_tot_nn : 0 ≤ B_tot := by positivity
    have hf_bnd_D : ∀ z ∈ extendedSector α h, ‖f z‖ ≤ A_tot * Real.exp (B_tot * ‖z‖ ^ pq) :=
      fun z hz ↦ greensCombinedExpBound hp hq hA₀ hB₀ hAF hBF (hbnd t ht z hz) (hF_bnd z)
    have hf_bnd_S : ∀ z ∈ doubleSector α, ‖f z‖ ≤ A_tot * Real.exp (B_tot * ‖z‖ ^ pq) :=
      fun z hz ↦ hf_bnd_D z (doubleSector_subset_extendedSector hα.1.le hh.le hz)
    rcases easy_add_sectorPos hα hx with ⟨hadd_S, hadd_int, hadd_bnd⟩
    have hprop_R := prop_fresnel_integral (a := a t) (x := 0) hat_pos hα
      (hf_cont_S.comp (by fun_prop) hadd_S) (hf_holo_S.comp (by fun_prop) hadd_int)
      (by positivity) (by positivity) hpq (hadd_bnd hA_tot_nn hB_tot_nn hpq hf_bnd_S) (-x)
    have hprop_L := prop_fresnel_integral (a := a t) (x := -x) hat_pos hα
      (hf_cont_S.comp continuous_neg.continuousOn fun z hz ↦
        mem_doubleSector_iff.mpr (Or.inr (by simpa using hz)))
      (hf_holo_S.comp differentiable_neg.differentiableOn fun z hz ↦
        neg_interior_sectorPos_subset_interior_doubleSector α (Set.mem_neg.mpr (by simpa using hz)))
      hA_tot_nn hB_tot_nn hpq
      (fun z hz ↦ (hf_bnd_S (-z) (mem_doubleSector_iff.mpr (Or.inr (by simpa using hz)))).trans_eq
        (by simp [norm_neg])) 0
    have hcor_full := cor_fresnel_integral (a := a t) (x := x) hat_pos hα hf_cont_S hf_holo_S
      hA_tot_nn hB_tot_nn hpq hf_bnd_S 0
    let g_fn : ℂ → ℂ := fun z ↦ Gext t x z * F z
    have hg_eq_f : ∀ z : ℂ, g_fn z =
        Complex.exp (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2) * f z := fun z ↦ by
      dsimp only [g_fn, f]; rw [← mul_assoc, ← greensExt_eq_exp_mul_reduced]
    have hg_diff_U : DifferentiableOn ℂ g_fn (extOpenPos α h) :=
      (((by fun_prop : Differentiable ℂ fun z : ℂ ↦
        Complex.exp (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2)).differentiableOn.mul
        (hred_holo_D.mul hF_diff.differentiableOn)).congr fun z _ ↦ hg_eq_f z).mono
        (extOpenPos_subset_interior hα)
    set M_tri : ℝ := Real.exp (2 * a t * (max x ‖w‖ + x) * max x ‖w‖) *
      (A_tot * Real.exp (B_tot * max x ‖w‖ ^ pq))
    have hg_tri_bnd : ∀ z ∈ extOpenPos α h, ‖z‖ ≤ max x ‖w‖ → ‖g_fn z‖ ≤ M_tri :=
      fun z hz hzn ↦ by
        have hphase2 : ‖Complex.exp (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2)‖ ≤
            Real.exp (2 * a t * (max x ‖w‖ + x) * max x ‖w‖) := by
          rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
          rw [show (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2).re =
              -2 * a t * (z.re - x) * z.im by simp [sq, Complex.mul_re, Complex.mul_im]; ring]
          have hmul := mul_le_mul ((abs_sub _ _).trans (add_le_add ((Complex.abs_re_le_norm z).trans
            hzn) (by rw [abs_of_pos hx]))) ((Complex.abs_im_le_norm z).trans hzn)
            (abs_nonneg _) (by positivity)
          have h1 : |-2 * a t * (z.re - x) * z.im| ≤ 2 * a t * (max x ‖w‖ + x) * max x ‖w‖ := by
            rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hat_pos]
            nlinarith
          exact (le_abs_self _).trans h1
        rw [hg_eq_f, norm_mul]
        exact mul_le_mul hphase2 ((hf_bnd_D z (extOpenPos_subset_extendedSector hα hz)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) hzn hpq.1.le) hB_tot_nn)) hA_tot_nn))
          (norm_nonneg _) (Real.exp_nonneg _)
    have hdeform := cauchy_deform_zero_to_pos hα hh hx hδ hδ_h hδ_x hg_diff_U hg_tri_bnd
    have hIoc_int : IntegrableOn (fun u : ℝ ↦ g_fn ((x : ℂ) + (u : ℂ) * cα)) (Ioc (-δ) 0) := by
      have hseg_u : ∀ u ∈ Ioc (-δ) 0, (x : ℂ) + (u : ℂ) * cα ∈ extOpenPos α h := fun u hu ↦
        ray_shift_mem_extOpenPos hα hh hx hδ_h hδ_x hu.1.le
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M_tri)).mono'
        ((hg_diff_U.continuousOn.comp (by fun_prop) hseg_u).aestronglyMeasurable
          measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have h1u : 0 ≤ 1 + u / δ := by
        rw [← div_self hδ.ne', add_comm, ← add_div]; exact div_nonneg (by linarith [hu.1]) hδ.le
      have h2u : 0 ≤ -u / δ := div_nonneg (by linarith [hu.2]) hδ.le
      have hzn : ‖(x : ℂ) + (u : ℂ) * cα‖ ≤ max x ‖w‖ := by
        rw [show (x : ℂ) + (u : ℂ) * cα = ((1 + u / δ : ℝ) : ℂ) * (x : ℂ) +
            ((-u / δ : ℝ) : ℂ) * w by dsimp [w]; push_cast; field_simp [hδ.ne']; ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg h1u, Complex.norm_of_nonneg h2u,
          Complex.norm_of_nonneg hx.le]
        calc (1 + u / δ) * x + (-u / δ) * ‖w‖
            ≤ (1 + u / δ) * max x ‖w‖ + (-u / δ) * max x ‖w‖ :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1u)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) h2u)
          _ = max x ‖w‖ := by ring
      exact hg_tri_bnd _ (hseg_u u hu) hzn
    have hIoi_int : IntegrableOn (fun u : ℝ ↦ g_fn ((x : ℂ) + (u : ℂ) * cα)) (Ioi 0) := by
      refine hprop_R.2.1.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      dsimp only [g_fn, f, Function.comp_apply]
      rw [show ((u : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - (0 : ℝ)) ^ 2 =
          ((x : ℂ) + (u : ℂ) * cα - (x : ℂ)) ^ 2 by dsimp [cα]; ring,
        ← mul_assoc _ (reducedGreensKernel _ _ _ _ _), ← greensExt_eq_exp_mul_reduced]
    have hI3_combine : I3 t =
        (cα * ∫ u : ℝ in Ioc (-δ) 0, g_fn ((x : ℂ) + (u : ℂ) * cα)) +
        (cα * ∫ u : ℝ in Ioi 0, g_fn ((x : ℂ) + (u : ℂ) * cα)) := by
      dsimp only [I3, g_fn]
      rw [← mul_add cα, ← MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi hIoc_int hIoi_int, Set.Ioc_union_Ioi_eq_Ioi (by linarith)]
    have h_mid_lim : Tendsto (fun ε : ℝ ↦ ∫ y in (0 : ℝ)..x,
        (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ))
        (𝓝[>] 0) (𝓝 (∫ y in (0 : ℝ)..x, g_fn (y : ℂ))) := by
      have hcongr_eps : ∀ ε : ℝ, (∫ y in (0 : ℝ)..x,
          (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ)) =
          ∫ y in Ioc 0 x, (Real.exp (-ε * y ^ 2) : ℂ) * g_fn (y : ℂ) := fun ε ↦ by
        rw [intervalIntegral.integral_of_le hx.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
        rw [← hreal t ht y hy.1.ne']; dsimp [g_fn]; ring
      rw [intervalIntegral.integral_of_le hx.le]; simp_rw [hcongr_eps]
      have hmeas_y : ∀ ε : ℝ, AEStronglyMeasurable
          (fun y : ℝ ↦ (Real.exp (-ε * y ^ 2) : ℂ) * g_fn (y : ℂ)) (volume.restrict (Ioc 0 x)) :=
        fun ε ↦ ((Continuous.continuousOn (by fun_prop)).mul
          (hg_diff_U.continuousOn.comp Complex.continuous_ofReal.continuousOn
            fun y (hy : y ∈ Ioc 0 x) ↦ ofReal_pos_mem_extOpenPos hα hh hy.1)).aestronglyMeasurable
            measurableSet_Ioc
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ A_tot * Real.exp (B_tot * x ^ pq))
        (Eventually.of_forall hmeas_y) ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y ⟨hy0, hyx⟩
        have hd_le : ‖(Real.exp (-ε * y ^ 2) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
        have hg_le : ‖g_fn (y : ℂ)‖ ≤ A_tot * Real.exp (B_tot * x ^ pq) := by
          rw [hg_eq_f, norm_mul, greensRealPhaseNormOne, one_mul]
          have hfb := hf_bnd_S (y : ℂ) (ofReal_mem_doubleSector hα hy0.ne')
          rw [Complex.norm_real, Real.norm_of_nonneg hy0.le] at hfb
          exact hfb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy0.le hyx hpq.1.le)
              hB_tot_nn)) hA_tot_nn)
        rw [norm_mul]
        exact (mul_le_mul hd_le hg_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y _
        simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
          (Real.exp (-ε * y ^ 2) : ℂ) * g_fn (y : ℂ)).tendsto 0).mono_left nhdsWithin_le_nhds
    have h_split_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (∫ y : ℝ, (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ)) =
          (∫ y in Ioi (0 : ℝ), Complex.exp (-(ε : ℂ) * ((y : ℂ) - (0 : ℝ)) ^ 2) *
            Complex.exp (Complex.I * (a t : ℂ) * ((y : ℂ) - (-x : ℝ)) ^ 2) * f (-y)) +
          (∫ y in (0 : ℝ)..x, (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ)) +
          (∫ y in Ioi (0 : ℝ), Complex.exp (-(ε : ℂ) * ((y : ℂ) - (-x : ℝ)) ^ 2) *
            Complex.exp (Complex.I * (a t : ℂ) * ((y : ℂ) - (0 : ℝ)) ^ 2) *
            f ((x : ℂ) + (y : ℂ))) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      let φ : ℝ → ℂ := fun y ↦ (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ)
      have hφ_int : Integrable φ volume := by
        refine (hcor_full.1 ε hε).congr ?_
        filter_upwards [easy_ae_ne_zero] with y hy; dsimp only [φ, f]
        rw [Complex.ofReal_zero, sub_zero, ← mul_assoc _ (reducedGreensKernel _ _ _ _ _),
          mul_assoc (Complex.exp (-(ε : ℂ) * (y : ℂ) ^ 2)), ← greensExt_eq_exp_mul_reduced,
          hreal t ht y hy, Complex.ofReal_exp]
        congr 2; push_cast; ring
      have hsp1 : (∫ y : ℝ, φ y) = (∫ y in Iic x, φ y) + ∫ y in Ioi x, φ y :=
        (intervalIntegral.integral_Iic_add_Ioi hφ_int.integrableOn hφ_int.integrableOn).symm
      have hsp2 : (∫ y in Iic x, φ y) = (∫ y in Iic (0 : ℝ), φ y) + ∫ y in (0 : ℝ)..x, φ y :=
        eq_add_of_sub_eq' (intervalIntegral.integral_Iic_sub_Iic (f := φ) (μ := volume)
          (a := 0) (b := x) hφ_int.integrableOn hφ_int.integrableOn)
      have htailL : (∫ y in Iic (0 : ℝ), φ y) = ∫ y in Ioi (0 : ℝ),
          Complex.exp (-(ε : ℂ) * ((y : ℂ) - (0 : ℝ)) ^ 2) *
            Complex.exp (Complex.I * (a t : ℂ) * ((y : ℂ) - (-x : ℝ)) ^ 2) * f (-y) := by
        rw [show (∫ y in Iic (0 : ℝ), φ y) = ∫ y in Ioi (0 : ℝ), φ (-y) by
          simp [integral_comp_neg_Ioi] ]
        refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
        dsimp only [φ, f]
        rw [← hreal t ht (-y) (neg_ne_zero.mpr hy.ne'),
          greensExt_eq_exp_mul_reduced a Gext t x ((-y : ℝ) : ℂ), Complex.ofReal_exp,
          show -(ε : ℂ) * ((y : ℂ) - ((0 : ℝ) : ℂ)) ^ 2 = (-(ε * (-y) ^ 2) : ℂ) by
            push_cast; ring,
          show Complex.I * (a t : ℂ) * ((y : ℂ) - ((-x : ℝ) : ℂ)) ^ 2 =
            Complex.I * (a t : ℂ) * (((-y : ℝ) : ℂ) - (x : ℂ)) ^ 2 by push_cast; ring]
        push_cast; ring
      have htailR : (∫ y in Ioi x, φ y) = ∫ y in Ioi (0 : ℝ),
          Complex.exp (-(ε : ℂ) * ((y : ℂ) - (-x : ℝ)) ^ 2) *
            Complex.exp (Complex.I * (a t : ℂ) * ((y : ℂ) - (0 : ℝ)) ^ 2) *
            f ((x : ℂ) + (y : ℂ)) := by
        have heq_m := (MeasureTheory.measurePreserving_add_right
          (volume : Measure ℝ) x).setIntegral_preimage_emb
          (MeasurableEquiv.addRight x).measurableEmbedding φ (Ioi x)
        rw [show (fun u : ℝ ↦ u + x) ⁻¹' Ioi x = Ioi (0 : ℝ) by ext u; simp] at heq_m
        rw [← heq_m]
        refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
        dsimp only [φ, f]
        rw [← hreal t ht (y + x) (by linarith),
          greensExt_eq_exp_mul_reduced a Gext t x ((y + x : ℝ) : ℂ), Complex.ofReal_exp,
          show ((y + x : ℝ) : ℂ) = (x : ℂ) + (y : ℂ) by push_cast; ring,
          show -(ε : ℂ) * ((y : ℂ) - ((-x : ℝ) : ℂ)) ^ 2 = (-(ε * (y + x) ^ 2) : ℂ) by
            push_cast; ring,
          show Complex.I * (a t : ℂ) * ((y : ℂ) - ((0 : ℝ) : ℂ)) ^ 2 =
            Complex.I * (a t : ℂ) * ((x : ℂ) + (y : ℂ) - (x : ℂ)) ^ 2 by push_cast; ring]
        push_cast; ring
      rw [hsp1, hsp2, htailL, htailR]
    have hL_lim_eq : Complex.exp ((α : ℂ) * Complex.I) * (∫ y in Ioi (0 : ℝ), Complex.exp
        (Complex.I * (a t : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - (-x : ℝ)) ^ 2) *
        f (-((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)))) = I1 t := by
      dsimp only [I1, cα, f]; congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [show ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - ((-x : ℝ) : ℂ)) ^ 2 =
          (-rotRayC α y - (x : ℂ)) ^ 2 by
          rw [show rotRayC α y = (y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) from rfl]
          push_cast; ring,
        ← mul_assoc _ (reducedGreensKernel _ _ _ _ _), ← greensExt_eq_exp_mul_reduced]
    have hR_lim_eq : Complex.exp ((α : ℂ) * Complex.I) * (∫ y in Ioi (0 : ℝ), Complex.exp
        (Complex.I * (a t : ℂ) * ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - (0 : ℝ)) ^ 2) *
        f ((x : ℂ) + (y : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) =
        cα * ∫ u : ℝ in Ioi 0, g_fn ((x : ℂ) + (u : ℂ) * cα) := by
      dsimp only [cα, f, g_fn]; congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [show ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - ((0 : ℝ) : ℂ)) ^ 2 =
          (((x : ℂ) + (y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) - (x : ℂ)) ^ 2 by
          push_cast; ring,
        ← mul_assoc _ (reducedGreensKernel _ _ _ _ _), ← greensExt_eq_exp_mul_reduced]
    have hlim_G : Tendsto (fun ε : ℝ ↦ ∫ y : ℝ, (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ))
        (𝓝[>] 0) (𝓝 (waveFunction G F t x)) := by
      have hae : ∀ ε : ℝ, (fun y : ℝ ↦ Complex.exp (-(ε : ℂ) * ((y : ℂ) - (0 : ℝ)) ^ 2) *
          Complex.exp (Complex.I * (a t : ℂ) * ((y : ℂ) - (x : ℝ)) ^ 2) * f (y : ℂ)) =ᵐ[volume]
          (fun y : ℝ ↦ (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ)) := fun ε ↦ by
        filter_upwards [easy_ae_ne_zero] with y hy; dsimp only [f]
        rw [Complex.ofReal_zero, sub_zero, ← mul_assoc _ (reducedGreensKernel _ _ _ _ _),
          mul_assoc (Complex.exp (-(ε : ℂ) * (y : ℂ) ^ 2)), ← greensExt_eq_exp_mul_reduced,
          hreal t ht y hy, Complex.ofReal_exp]
        congr 2; push_cast; ring
      have hwf := hcor_full.2.2.2.congr' (Eventually.of_forall fun ε ↦ integral_congr_ae (hae ε))
      rw [waveFunction_def, hwf.limUnder_eq]; exact hwf
    have hcomb_lim := (hprop_L.2.2.2.add h_mid_lim).add hprop_R.2.2.2
    dsimp only [Function.comp_apply] at hcomb_lim
    rw [hL_lim_eq, hR_lim_eq] at hcomb_lim
    have huniq := tendsto_nhds_unique hlim_G
      (hcomb_lim.congr' (h_split_eps.mono fun _ heq ↦ heq.symm))
    rw [huniq, hdeform]
    change I1 t + (I2 t + cα * ∫ u : ℝ in Ioc (-δ) 0, g_fn ((x : ℂ) + (u : ℂ) * cα)) +
        (cα * ∫ u : ℝ in Ioi 0, g_fn ((x : ℂ) + (u : ℂ) * cα)) = I1 t + I2 t + I3 t
    rw [hI3_combine]; ring
  have hI1_lim : Tendsto I1 (𝓝[>] 0) (𝓝 0) :=
    easy_tail_neg_tendsto_zero hα hT haPos haTop hx hp hA0 hB0 hbnd hh.le hA_bd hB_bd hq hF
  have hI2_lim : Tendsto I2 (𝓝[>] 0) (𝓝 0) :=
    easy_seg_gamma2_tendsto_zero hα hh hT haPos haTop hx hδ hδ_h hδ_x hp hA0 hB0 hbnd
      hA_bd hB_bd hq hF
  have hI3_lim : Tendsto I3 (𝓝[>] 0) (𝓝 (F (x : ℂ))) :=
    easy_ray_gamma3_tendsto hα hh hT haPos haTop hx hδ hδ_h hδ_x
      (fun t ht ↦ hreal t ht x hx.ne') hhol hp hA0 hB0 hbnd hA_bd hB_bd hdiag hq hF
  have hcomb_lim := (hI1_lim.add hI2_lim).add hI3_lim
  rw [zero_add, zero_add] at hcomb_lim
  exact hcomb_lim.congr' ((easy_timeInterval_nhds hT).mono fun t ht ↦ (hsplit t ht).symm)

/-! ### Corollary 3.4 (`cor_Greensfunction`, `main.tex:424-430`) -/

/-- **Corollary 3.4 (`cor_Greensfunction`), initial condition**: under
`SatisfiesGreensCoreOn (extendedSector α h)` and the diagonal asymptotic
`lim_{t → 0^+} G(t, x, x) / √a(t) = 1 / √(i π)`, every `F ∈ 𝒜_q(ℂ)` (`q ∈ (0, 2)`) satisfies
`lim_{t → 0^+} Ψ(t, x; F) = F(x)` for all `x ≠ 0`. -/
theorem cor_easy_greens_initial {α h : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) (hh : 0 < h)
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (extendedSector α h) T V M N G Gext a)
    (hdiag : ∀ x ≠ 0, Tendsto (fun t ↦ G t x x / (Real.sqrt (a t) : ℂ)) (𝓝[>] 0)
      (𝓝 (((Complex.I * (Real.pi : ℂ)) ^ (1 / 2 : ℂ))⁻¹)))
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q)
    {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun t ↦ waveFunction G F t x) (𝓝[>] 0) (𝓝 (F (x : ℂ))) := by
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨hT, hreal, hhol, _, _, _, haPos, haTop,
    p, hp, A₀, _, _, B₀, _, _, hc, hbnd, ht0_bnd, _⟩
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · set x' : ℝ := -x; have hx'_pos : 0 < x' := neg_pos.mpr hx_neg
    let G' : ℝ → ℝ → ℝ → ℂ := fun t u v ↦ G t (-u) (-v)
    let Gext' : ℝ → ℝ → ℂ → ℂ := fun t u z ↦ Gext t (-u) (-z)
    let F' : ℂ → ℂ := fun z ↦ F (-z)
    have hF' : F' ∈ expGrowthEntireSpace q := by
      rcases (isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF) with
        ⟨hF_diff, AF, hAF, BF, hBF, hF_bnd⟩
      exact (mem_expGrowthEntireSpace_iff).mpr ((isExpGrowthEntire_def q F').mpr
        ⟨hF_diff.comp differentiable_neg, AF, hAF, BF, hBF, fun z ↦ by
          simpa [F', norm_neg] using hF_bnd (-z)⟩)
    have h_neg_ext : ∀ {z : ℂ}, z ∈ extendedSector α h → -z ∈ extendedSector α h := fun {z} hz ↦ by
      rw [mem_extendedSector_iff] at hz ⊢
      rcases hz with ⟨hz0, harg, him⟩ | ⟨hz0, harg, him⟩
      · exact Or.inr ⟨by simpa using hz0, by simpa using harg, by simp; linarith⟩
      · exact Or.inl ⟨by simpa using hz0, by simpa using harg, by simp; linarith⟩
    have h_neg_int : ∀ {z : ℂ}, z ∈ interior (extendedSector α h) →
        -z ∈ interior (extendedSector α h) := fun {z} hz ↦ interior_maximal (fun w hw ↦ by
      simpa using h_neg_ext (interior_subset (Set.mem_neg.mp hw))) isOpen_interior.neg (by simpa)
    have hhol' : ∀ t ∈ timeInterval T, ContinuousOn (Gext' t x') (extendedSector α h) ∧
        DifferentiableOn ℂ (Gext' t x') (interior (extendedSector α h)) := fun t ht ↦ by
      have htx := hhol t ht (-x') (by simpa [x'] using hx)
      exact ⟨htx.1.comp continuous_neg.continuousOn fun z hz ↦ h_neg_ext hz,
        htx.2.comp differentiable_neg.differentiableOn fun z hz ↦ h_neg_int hz⟩
    have hbnd' : ∀ t ∈ timeInterval T, ∀ z ∈ extendedSector α h,
        ‖reducedGreensKernel a Gext' t x' z‖ ≤ A₀ t x * Real.exp (B₀ t x * ‖z‖ ^ p) :=
      fun t ht z hz ↦ by
        have hred_eq : reducedGreensKernel a Gext' t x' z =
            reducedGreensKernel a Gext t x (-z) := by
          rw [reducedGreensKernel_def, reducedGreensKernel_def]
          dsimp [Gext', x']; rw [neg_neg]; congr 2; push_cast; ring
        rw [hred_eq]; simpa [norm_neg] using (hbnd t ht x hx (-z) (h_neg_ext hz)).1
    have hpos' := easy_initial_pos_core (G := G') (Gext := Gext') hα hh hT haPos haTop hx'_pos
      (fun t ht y hy ↦ by simpa [Gext', G', x'] using hreal t ht x hx (-y) (neg_ne_zero.mpr hy))
      hhol' hp (fun t ht ↦ (hc A₀ (by simp)).2 t ht x hx)
      (fun t ht ↦ (hc B₀ (by simp)).2 t ht x hx) hbnd' (ht0_bnd x hx).1 (ht0_bnd x hx).2
      (by simpa [G', x', neg_neg] using hdiag x hx) hq hF'
    have hwave_eq : ∀ t : ℝ, waveFunction G F t x = waveFunction G' F' t x' := fun t ↦ by
      simp only [waveFunction_def]; congr 1; ext ε
      rw [← integral_neg_eq_self (fun y : ℝ ↦ (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ))]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp [G', F', x']; simp only [neg_neg, neg_sq, Complex.ofReal_neg])
    simpa [F', x', hwave_eq] using hpos'
  · exact easy_initial_pos_core hα hh hT haPos haTop hx_pos (fun t ht ↦ hreal t ht x hx)
      (fun t ht ↦ hhol t ht x hx) hp (fun t ht ↦ (hc A₀ (by simp)).2 t ht x hx)
      (fun t ht ↦ (hc B₀ (by simp)).2 t ht x hx) (fun t ht z hz ↦ (hbnd t ht x hx z hz).1)
      (ht0_bnd x hx).1 (ht0_bnd x hx).2 (hdiag x hx) hq hF

/-- **Corollary 3.4 (`cor_Greensfunction`), full Cauchy problem**: assuming
`SatisfiesEasyGreensAssumptions T V M N G`, for every `q ∈ (0, 2)` and `F ∈ 𝒜_q(ℂ)`, the wave
function `waveFunction G F` exists as the Gaussian-damped limit, solves the Schrödinger Cauchy
problem on `(0, T) × (ℝ \ {0})`, depends `ℂ`-linearly on `F`, and depends continuously on
`F ∈ 𝒜_q(ℂ)` uniformly on compact subsets of `ℝ \ {0}`. -/
theorem cor_greensFunction_easy_cauchy {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ}
    {M N : Matrix (Fin 2) (Fin 2) ℂ} {G : ℝ → ℝ → ℝ → ℂ}
    (hass : SatisfiesEasyGreensAssumptions T V M N G)
    {q : ℝ} (hq : q ∈ Ioo 0 2) :
    (∀ F ∈ expGrowthEntireSpace q,
      (∀ t ∈ timeInterval T, ∀ x ≠ 0,
        HasWaveFunctionLimit G F t x (waveFunction G F t x)) ∧
      IsSchrodingerSolution T V M N (fun x : ℝ ↦ F (x : ℂ)) (waveFunction G F)) ∧
    (∀ t ∈ timeInterval T, ∀ x ≠ 0,
      (∀ F₁ ∈ expGrowthEntireSpace q, ∀ F₂ ∈ expGrowthEntireSpace q,
        waveFunction G (fun z ↦ F₁ z + F₂ z) t x =
          waveFunction G F₁ t x + waveFunction G F₂ t x) ∧
      (∀ c : ℂ, ∀ F ∈ expGrowthEntireSpace q,
        waveFunction G (fun z ↦ c * F z) t x = c * waveFunction G F t x)) ∧
    (∀ Fseq : ℕ → ℂ → ℂ, ∀ F₀ : ℂ → ℂ, TendstoInExpGrowthEntire q Fseq F₀ →
      ∀ t ∈ timeInterval T, ∀ K : Set ℝ, IsCompact K → K ⊆ puncturedReal →
        TendstoUniformlyOn (fun n x ↦ waveFunction G (Fseq n) t x)
          (waveFunction G F₀ t) atTop K) := by
  rcases (satisfiesEasyGreensAssumptions_def _ _ _ _ _).mp hass with ⟨α, h, hassAt⟩
  rcases (satisfiesEasyGreensAssumptionsAt_def _ _ _ _ _ _ _).mp hassAt with
    ⟨hα, hh, Gext, a, hcore, hdiag⟩
  have hcore_S : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a :=
    hcore.mono (doubleSector_subset_extendedSector hα.1.le hh.le)
  refine ⟨fun F hF ↦ ⟨fun t ht x hx ↦ ?_, ?_⟩, fun t ht x hx ↦ ⟨?_, ?_⟩, ?_⟩
  · have hlim := hasWaveFunctionLimit_of_core hα hcore_S hq hF ht hx
    rwa [← hlim.waveFunction_eq] at hlim
  · rw [isSchrodingerSolution_def]
    exact ⟨memAC12_waveFunction_of_core hα hcore_S hq hF,
      ae_schrodinger_waveFunction_of_core hα hcore_S hq hF,
      fun t ht ↦ satisfiesTransmission_waveFunction_of_core hα hcore_S hq hF ht,
      fun x hx ↦ cor_easy_greens_initial hα hh hcore hdiag hq hF hx⟩
  · exact fun F₁ hF₁ F₂ hF₂ ↦ waveFunction_add hα hcore_S hq hF₁ hF₂ ht hx
  · exact fun c F hF ↦ waveFunction_smul hα hcore_S hq c hF ht hx
  · exact fun Fseq F₀ hconv t ht K hK hK_sub ↦
      tendstoUniformlyOn_waveFunction_of_core hα hcore_S hq hconv ht hK hK_sub

end Papers.arxiv_2203_10055
