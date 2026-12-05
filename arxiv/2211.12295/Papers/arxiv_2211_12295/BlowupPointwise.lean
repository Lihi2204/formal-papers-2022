module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, "Semilinear wave
   equations of derivative type with characteristic weights in one space dimension",
   arXiv:2211.12295 (v2), https://arxiv.org/abs/2211.12295v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2211_12295.Defs
import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pointwise Double-Characteristic Iteration and Finite-Time Blowup in the Subcritical Regime

This module proves finite-time blowup (`Proposition 5.2`) for the one-dimensional derivative-type
semilinear wave integral equation `IsIntegralDerivSol p a b eps R T f g U` in the critical and
subcritical characteristic weight regimes `p * (1 + a) + b ≤ 0` with `1 < p`, using pointwise
lower bounds on the backward light-cone `D = {(x, t) ∈ ℝ × [0, T] : R ≤ t - |x|}` and
characteristic ray iteration.

## Main declarations

* `Papers.arxiv_2211_12295.inConeD`: the interior backward light-cone `t ∈ [0, T]` and
  `R ≤ t - |x|`.
* `Papers.arxiv_2211_12295.freeWaveDt_eq_zero_of_inConeD`,
  `Papers.arxiv_2211_12295.isIntegralDerivSol_nonneg_of_inConeD`,
  `Papers.arxiv_2211_12295.isIntegralDerivSol_base_lower_bound`: Huygens vanishing on `D`,
  nonnegativity of `U` on `D`, and the initial Jensen lower bound
  `C_g * eps ^ p * (1 + t - |x|) ^ (-(1 + a)) ≤ U x t`.
* `Papers.arxiv_2211_12295.blowup_of_subcritical_general`: finite-time blowup for general
  `C¹` displacement `f` and continuous velocity `g` supported in `[-R, R]` with
  `0 < ∫ x in (-R)..R, g x` when `p * (1 + a) + b ≤ 0` (constants independent of `f`).
* `Papers.arxiv_2211_12295.blowup_of_subcritical_zero_disp`: specialization to `f = 0` and
  `0 < ∫ x : ℝ, g x` (`Proposition 5.2`).

## Source correspondence

* Shunsuke Kitamura, "Semilinear wave equations of derivative type with characteristic weights
  in one space dimension", `arXiv:2211.12295v2`, Section 5 (`Proposition 5.2`).

## Formalization notes

* In `arXiv:2211.12295v2`, Proposition 5.2 (eq. `(5.6)`, `main.tex:1513`) displays the subcritical
  lifespan exponent as `-p(p-1)/(-p(1+a)+b)` (with `+b` in the denominator), which is a
  typographical sign slip for `-p(p-1)/(-p(1+a)-b)` matching Theorem 2.2 and the proof in Section 5;
  `blowup_of_subcritical_general` and `blowup_of_subcritical_zero_disp` state the corrected
  exponent `-p * (p - 1) / (-p * (1 + a) - b)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_12295

open Filter Function MeasureTheory Set Topology intervalIntegral

/-! ### 1. Backward light-cone `D`, reflection symmetry, and base lower bound -/

section BaseLowerBound

/-- The interior backward light-cone `D = {(x, t) ∈ ℝ × [0, T] : R ≤ t - |x|}`. -/
def inConeD (R T x t : ℝ) : Prop := t ∈ Set.Icc 0 T ∧ R ≤ t - |x|
/-- Spatial reflection invariance of `inConeD`. -/
theorem inConeD_neg_left {R T x t : ℝ} : inConeD R T (-x) t ↔ inConeD R T x t := by
  simp [inConeD]
private lemma contDiff_one_continuous_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (deriv f) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
private lemma integral_subinterval_le_of_nonneg {h : ℝ → ℝ} {A B t : ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B) (hBt : B ≤ t)
    (hint : IntervalIntegrable h volume 0 t) (hnonneg : ∀ s ∈ Set.Icc 0 t, 0 ≤ h s) :
    ∫ s in A..B, h s ≤ ∫ s in (0 : ℝ)..t, h s := by
  have h0A := Set.mem_uIcc.mpr (Or.inl ⟨hA, hAB.trans hBt⟩)
  have hBt' := Set.mem_uIcc.mpr (Or.inl ⟨hA.trans hAB, hBt⟩)
  have hint0A := hint.mono_set (Set.uIcc_subset_uIcc_left h0A)
  have hintAB := hint.mono_set (Set.uIcc_subset_uIcc h0A hBt')
  have hsplit : (∫ s in (0 : ℝ)..t, h s) =
      (∫ s in (0 : ℝ)..A, h s) + (∫ s in A..B, h s) + (∫ s in B..t, h s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint0A hintAB,
      intervalIntegral.integral_add_adjacent_intervals (hint0A.trans hintAB)
        (hint.mono_set (Set.uIcc_subset_uIcc_right hBt'))]
  have h1 := intervalIntegral.integral_nonneg (μ := volume) hA fun s hs ↦
    hnonneg s ⟨hs.1, hs.2.trans (hAB.trans hBt)⟩
  have h2 := intervalIntegral.integral_nonneg (μ := volume) hBt fun s hs ↦
    hnonneg s ⟨(hA.trans hAB).trans hs.1, hs.2⟩
  linarith
private lemma continuous_eq_zero_of_le_neg_R {R : ℝ} {h : ℝ → ℝ}
    (hc : Continuous h) (hsupp : tsupport h ⊆ Set.Icc (-R) R) {z : ℝ} (hz : z ≤ -R) : h z = 0 := by
  refine tendsto_nhds_unique (hc.continuousAt.tendsto.comp
    (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))))
    (tendsto_const_nhds.congr fun n ↦ Eq.symm (Function.notMem_support.mp fun hmem ↦ ?_))
  have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  linarith [(hsupp (subset_tsupport h hmem)).1]
private lemma tsupport_neg_subset {R : ℝ} {h : ℝ → ℝ} (hsupp : tsupport h ⊆ Set.Icc (-R) R) :
    tsupport (fun z ↦ h (-z)) ⊆ Set.Icc (-R) R := by
  refine closure_minimal (fun z hz ↦ ?_) isClosed_Icc
  have hIcc := hsupp (subset_tsupport h hz); exact ⟨by linarith [hIcc.2], by linarith [hIcc.1]⟩
private lemma continuous_eq_zero_of_R_le {R : ℝ} {h : ℝ → ℝ}
    (hc : Continuous h) (hsupp : tsupport h ⊆ Set.Icc (-R) R) {z : ℝ} (hz : R ≤ z) : h z = 0 := by
  simpa using continuous_eq_zero_of_le_neg_R (hc.comp continuous_neg) (tsupport_neg_subset hsupp)
    (z := -z) (by linarith)
/-- Vanishing of `freeWaveDt f g x t` on the entire closed backward cone `0 ≤ t`, `R ≤ t - |x|`. -/
theorem freeWaveDt_eq_zero_of_inConeD {R : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    {x t : ℝ} (ht : 0 ≤ t) (hcone : R ≤ t - |x|) : freeWaveDt f g x t = 0 := by
  have hcont : Continuous (fun s : ℝ ↦ freeWaveDt f g x s) := by
    simp only [freeWaveDt_def]; have hdf := contDiff_one_continuous_deriv hf; fun_prop
  refine tendsto_nhds_unique (hcont.continuousAt.tendsto.comp
    (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))))
    (tendsto_const_nhds.congr fun n ↦ Eq.symm ?_)
  have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  refine freeWaveDt_eq_zero_of_notMem_strip hf_supp hg_supp (by linarith) fun hstrip ↦ ?_
  linarith [hstrip.1, le_max_right (0 : ℝ) (t + ((n : ℝ) + 1)⁻¹ - R)]
/-- Nonnegativity of any integral derivative solution `U` on `inConeD R T`. -/
theorem isIntegralDerivSol_nonneg_of_inConeD {p a b eps R T : ℝ} {f g : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hU : IsIntegralDerivSol p a b eps R T f g U) {x t : ℝ} (hD : inConeD R T x t) : 0 ≤ U x t := by
  rw [hU.2.2 x t hD.1, freeWaveDt_eq_zero_of_inConeD hf hg hf_supp hg_supp hD.1.1 hD.2,
    mul_zero, zero_add]
  exact duhamelDtOp_nonneg hD.1.1 fun y _ s _ ↦ Real.rpow_nonneg (abs_nonneg _) _
private lemma duhamel_ray_subinterval_le {p a b eps R T : ℝ} (hp : 1 < p)
    {f g : ℝ → ℝ} {U : ℝ → ℝ → ℝ} (hU : IsIntegralDerivSol p a b eps R T f g U)
    {t A B : ℝ} (ht : t ∈ Set.Icc 0 T) (hA : 0 ≤ A) (hAB : A ≤ B) (hBt : B ≤ t)
    {γ : ℝ → ℝ} (hγ : Continuous γ) {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume A B)
    (hpt : ∀ s ∈ Set.Icc A B, φ s ≤ |U (γ s) s| ^ p * charKernel a b (γ s) s) :
    2⁻¹ * ∫ s in A..B, φ s ≤ 2⁻¹ * ∫ s in (0 : ℝ)..t, |U (γ s) s| ^ p * charKernel a b (γ s) s := by
  have hint_full :
      IntervalIntegrable (fun s ↦ |U (γ s) s| ^ p * charKernel a b (γ s) s) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1 (ContinuousOn.mul
      ((ContinuousOn.abs (hU.1.comp (hγ.prodMk continuous_id).continuousOn
        fun s (hs : s ∈ Set.Icc 0 t) ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩)).rpow_const
          fun _ _ ↦ Or.inr (by linarith))
      ((contDiff_charKernel a b (n := 0)).continuous.comp (hγ.prodMk continuous_id)).continuousOn)
  have hsub := integral_subinterval_le_of_nonneg hA hAB hBt hint_full fun s _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (charKernel_nonneg _ _ _ _)
  have hint_rhs := hint_full.mono_set (Set.uIcc_subset_uIcc
    (Set.mem_uIcc.mpr (Or.inl ⟨hA, hAB.trans hBt⟩)) (Set.mem_uIcc.mpr (Or.inl ⟨hA.trans hAB, hBt⟩)))
  exact mul_le_mul_of_nonneg_left
    ((intervalIntegral.integral_mono_on hAB hφ hint_rhs hpt).trans hsub) (by norm_num)
private lemma duhamel_forward_ray_subinterval_le {p a b eps R T : ℝ} (hp : 1 < p)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    {U : ℝ → ℝ → ℝ} (hU : IsIntegralDerivSol p a b eps R T f g U)
    {x t A B : ℝ} (hD : inConeD R T x t) (hA : 0 ≤ A) (hAB : A ≤ B) (hBt : B ≤ t)
    {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume A B)
    (hpt : ∀ s ∈ Set.Icc A B, φ s ≤ |U (x + t - s) s| ^ p * charKernel a b (x + t - s) s) :
    2⁻¹ * ∫ s in A..B, φ s ≤ U x t := by
  have h1 := duhamel_ray_subinterval_le hp hU hD.1 hA hAB hBt (by fun_prop) hφ hpt
  rw [hU.2.2 x t hD.1, freeWaveDt_eq_zero_of_inConeD hf hg hf_supp hg_supp hD.1.1 hD.2,
    mul_zero, zero_add, duhamelDtOp_def]
  have h2 : 0 ≤ 2⁻¹ * ∫ s in (0 : ℝ)..t, |U (x - t + s) s| ^ p * charKernel a b (x - t + s) s :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hD.1.1 fun s _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (charKernel_nonneg _ _ _ _))
  linarith
private lemma isIntegralDerivSol_reflect {p a b eps R T : ℝ} {f g : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hU : IsIntegralDerivSol p a b eps R T f g U) :
    IsIntegralDerivSol p a b eps R T (fun z ↦ f (-z)) (fun z ↦ g (-z)) (fun y s ↦ U (-y) s) := by
  rw [isIntegralDerivSol_iff] at hU ⊢
  refine ⟨hU.1.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn fun _ hq ↦
      ⟨Set.mem_univ _, hq.2⟩, fun x t ht hx ↦ hU.2.1 (-x) t ht (by rwa [abs_neg]), fun x t ht ↦ ?_⟩
  have hfw : freeWaveDt f g (-x) t = freeWaveDt (fun z ↦ f (-z)) (fun z ↦ g (-z)) x t := by
    have hdf : ∀ y : ℝ, deriv (fun z ↦ f (-z)) y = -deriv f (-y) := fun y ↦ by
      have hcomp : HasDerivAt (fun z ↦ f (-z)) (deriv f (-y) * (-1)) y :=
        ((hf.differentiable one_ne_zero (-y)).hasDerivAt).comp y (hasDerivAt_neg y)
      simpa [mul_comm] using hcomp.deriv
    simp only [freeWaveDt_def, hdf]; ring_nf
  have hduh : duhamelDtOp a b (fun y s ↦ |U y s| ^ p) (-x) t =
      duhamelDtOp a b (fun y s ↦ |U (-y) s| ^ p) x t := by
    simp only [duhamelDtOp_def]
    simp_rw [show ∀ s : ℝ, |U (-x + t - s) s| ^ p * charKernel a b (-x + t - s) s =
        |U (-(x - t + s)) s| ^ p * charKernel a b (x - t + s) s from fun s ↦ by
          rw [show -x + t - s = -(x - t + s) by ring, charKernel_neg_left],
      show ∀ s : ℝ, |U (-x - t + s) s| ^ p * charKernel a b (-x - t + s) s =
        |U (-(x + t - s)) s| ^ p * charKernel a b (x + t - s) s from fun s ↦ by
          rw [show -x - t + s = -(x + t - s) by ring, charKernel_neg_left]]
    ring
  rw [hU.2.2 (-x) t ht, hfw, hduh]
private lemma duhamel_backward_ray_subinterval_le {p a b eps R T : ℝ} (hp : 1 < p)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    {U : ℝ → ℝ → ℝ} (hU : IsIntegralDerivSol p a b eps R T f g U)
    {x t A B : ℝ} (hD : inConeD R T x t) (hA : 0 ≤ A) (hAB : A ≤ B) (hBt : B ≤ t)
    {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume A B)
    (hpt : ∀ s ∈ Set.Icc A B, φ s ≤ |U (x - t + s) s| ^ p * charKernel a b (x - t + s) s) :
    2⁻¹ * ∫ s in A..B, φ s ≤ U x t := by
  have h := duhamel_forward_ray_subinterval_le hp (hf.comp contDiff_neg)
    (hg.comp continuous_neg) (tsupport_neg_subset hf_supp) (tsupport_neg_subset hg_supp)
    (isIntegralDerivSol_reflect hf hU) (x := -x) (inConeD_neg_left.mpr hD) hA hAB hBt hφ
    fun s hs ↦ by
      rw [show -(-x + t - s) = x - t + s by ring, show -x + t - s = -(x - t + s) by ring,
        charKernel_neg_left]; exact hpt s hs
  simpa [neg_neg] using h
private lemma charKernel_forward_ray_lower (a b : ℝ) {x t s : ℝ} (hx : 0 ≤ x) (hs0 : 0 ≤ s)
    (hst : s ≤ t) (hs_cone : 0 < 2 * s - (t + x)) :
    2 ^ (-|1 + a|) * 3 ^ (-|1 + b|) * (1 + t + x) ^ (-(1 + a)) *
        (1 + 2 * s - (t + x)) ^ (-(1 + b)) ≤ charKernel a b (x + t - s) s := by
  have habs_y : |x + t - s| = x + t - s := abs_of_nonneg (by linarith)
  have hkl := charKernel_lower a b (x + t - s) s hs0
  rw [show 1 + s + |x + t - s| = 1 + t + x by rw [habs_y]; ring,
    show 1 + |s - (|x + t - s|)| = 1 + 2 * s - (t + x) by
      rw [habs_y, show s - (x + t - s) = 2 * s - (t + x) by ring, abs_of_pos hs_cone]; ring] at hkl
  linarith
private lemma charKernel_backward_ray_lower (a b : ℝ) {x t s : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t - x)
    (hs_cone : 0 < 2 * s - (t - x)) :
    2 ^ (-|1 + a|) * 3 ^ (-|1 + b|) * (1 + t - x) ^ (-(1 + a)) *
        (1 + 2 * s - (t - x)) ^ (-(1 + b)) ≤ charKernel a b (x - t + s) s := by
  have habs_y : |x - t + s| = t - x - s := by rw [abs_of_nonpos (by linarith)]; ring
  have hkl := charKernel_lower a b (x - t + s) s hs0
  rw [show 1 + s + |x - t + s| = 1 + t - x by rw [habs_y]; ring,
    show 1 + |s - (|x - t + s|)| = 1 + 2 * s - (t - x) by
      rw [habs_y, show s - (t - x - s) = 2 * s - (t - x) by ring, abs_of_pos hs_cone]; ring] at hkl
  linarith
private lemma symmetrize_cone_bound {p a b eps R T : ℝ}
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    {U : ℝ → ℝ → ℝ} (hU : IsIntegralDerivSol p a b eps R T f g U)
    (Φ : ℝ → ℝ → ℝ) (hΦ_even : ∀ x t : ℝ, Φ (-x) t = Φ x t)
    (hstep : ∀ {f' g' : ℝ → ℝ} {U' : ℝ → ℝ → ℝ}, ContDiff ℝ 1 f' → Continuous g' →
      tsupport f' ⊆ Set.Icc (-R) R → tsupport g' ⊆ Set.Icc (-R) R →
      (∫ z in (-R)..R, g' z = ∫ z in (-R)..R, g z) →
      IsIntegralDerivSol p a b eps R T f' g' U' →
      ∀ {x t : ℝ}, 0 ≤ x → inConeD R T x t → Φ x t ≤ U' x t) :
    ∀ {x t : ℝ}, inConeD R T x t → Φ x t ≤ U x t := by
  intro x t hD; rcases le_total 0 x with hx | hx
  · exact hstep hf hg hf_supp hg_supp rfl hU hx hD
  · simpa [hΦ_even] using hstep (hf.comp contDiff_neg) (hg.comp continuous_neg)
      (tsupport_neg_subset hf_supp) (tsupport_neg_subset hg_supp) (by simp)
      (isIntegralDerivSol_reflect hf hU) (neg_nonneg.mpr hx) (inConeD_neg_left.mpr hD)
private lemma interval_jensen_posPart_rpow {p R : ℝ} (hp : 1 < p) (hR : 1 ≤ R)
    {h : ℝ → ℝ} (hc : Continuous h) (hpos : 0 < ∫ z in (-R)..R, h z) :
    2 * R * ((2 * R)⁻¹ * ∫ z in (-R)..R, h z) ^ p ≤ ∫ z in (-R)..R, (max 0 (h z)) ^ p := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-R) R)
  have hvolI : volume (Set.Ioc (-R) R) = ENNReal.ofReal (R - -R) := Real.volume_Ioc
  have : IsFiniteMeasure μ := ⟨by simp [μ, hvolI]⟩
  have : NeZero μ := ⟨fun h0 ↦ by
    have hvol : volume (Set.Ioc (-R) R) = 0 := by
      simpa [μ] using congrArg (fun m : Measure ℝ ↦ m Set.univ) h0
    rw [hvolI, ENNReal.ofReal_eq_zero] at hvol; linarith⟩
  have hμ_real : μ.real Set.univ = 2 * R := by
    rw [Measure.real_def, Measure.restrict_apply_univ, hvolI, ENNReal.toReal_ofReal (by linarith)]
    ring
  let δ : ℝ → ℝ := fun z ↦ max 0 (h z); have hδ_cont : Continuous δ := continuous_const.max hc
  have hjensen := PaperLib.ConvexOn.map_average_le_real (μ := μ)
    (convexOn_rpow (by linarith : 1 ≤ p))
    (Eventually.of_forall fun z ↦ Set.mem_Ici.mpr (le_max_left 0 (h z)))
    (hδ_cont.integrableOn_Ioc (μ := volume)).integrable
    ((hδ_cont.rpow_const fun _ ↦ Or.inr (by linarith)).integrableOn_Ioc (μ := volume)).integrable
  have havg_eq : ∀ φ : ℝ → ℝ, ⨍ z, φ z ∂μ = (2 * R)⁻¹ * ∫ z in (-R)..R, φ z := fun φ ↦ by
    rw [average_eq, hμ_real, smul_eq_mul, intervalIntegral.integral_of_le (by linarith)]
  rw [havg_eq δ, havg_eq (fun z ↦ δ z ^ p)] at hjensen
  have hle_avg : (2 * R)⁻¹ * ∫ z in (-R)..R, h z ≤ (2 * R)⁻¹ * ∫ z in (-R)..R, δ z :=
    mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith)
      (hc.intervalIntegrable (-R) R) (hδ_cont.intervalIntegrable (-R) R)
      fun z _ ↦ le_max_right 0 (h z)) (by positivity)
  have hpow := Real.rpow_le_rpow (mul_nonneg (by positivity) hpos.le) hle_avg (by linarith : 0 ≤ p)
  calc 2 * R * ((2 * R)⁻¹ * ∫ z in (-R)..R, h z) ^ p
      ≤ 2 * R * ((2 * R)⁻¹ * ∫ z in (-R)..R, δ z ^ p) :=
        mul_le_mul_of_nonneg_left (hpow.trans hjensen) (by positivity)
    _ = ∫ z in (-R)..R, δ z ^ p := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
/-- Positive constant `C_g` in the initial pointwise lower bound on `inConeD`. -/
def baseConstCg (p a b R : ℝ) (g : ℝ → ℝ) : ℝ :=
  2⁻¹ * 2 ^ (-p) * (2 ^ (-|1 + a|) * 3 ^ (-|1 + b|)) * min 1 ((1 + R) ^ (-(1 + b))) * R *
    ((2 * R)⁻¹ * ∫ z in (-R)..R, g z) ^ p
/-- Positivity of `baseConstCg` when `1 ≤ R` and `0 < ∫ z in (-R)..R, g z`. -/
theorem baseConstCg_pos {p a b R : ℝ} (hR : 1 ≤ R)
    {g : ℝ → ℝ} (hg_pos : 0 < ∫ z in (-R)..R, g z) : 0 < baseConstCg p a b R g := by
  unfold baseConstCg
  have hmin : 0 < min 1 ((1 + R) ^ (-(1 + b))) :=
    lt_min zero_lt_one (Real.rpow_pos_of_pos (by linarith) _)
  have hpow : 0 < ((2 * R)⁻¹ * ∫ z in (-R)..R, g z) ^ p :=
    Real.rpow_pos_of_pos (mul_pos (by positivity) hg_pos) p
  positivity

private lemma isIntegralDerivSol_base_lower_bound_nonneg {p a b eps R T : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (heps : 0 < eps)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hg_pos : 0 < ∫ z in (-R)..R, g z)
    {U : ℝ → ℝ → ℝ} (hU : IsIntegralDerivSol p a b eps R T f g U)
    {x t : ℝ} (hx : 0 ≤ x) (hD : inConeD R T x t) :
    baseConstCg p a b R g * eps ^ p * (1 + t - x) ^ (-(1 + a)) ≤ U x t := by
  have htx : R ≤ t - x := by simpa [abs_of_nonneg hx] using hD.2
  set A : ℝ := (t - x - R) / 2; set B : ℝ := (t - x + R) / 2
  have hA0 : 0 ≤ A := by dsimp [A]; linarith
  have hAB : A ≤ B := by dsimp [A, B]; linarith
  have hBt : B ≤ t := by dsimp [B]; linarith
  let h0 : ℝ → ℝ := fun z ↦ deriv f z + g z
  have hh0_cont : Continuous h0 := (contDiff_one_continuous_deriv hf).add hg
  let cKer : ℝ := 2 ^ (-|1 + a|) * 3 ^ (-|1 + b|) * min 1 ((1 + R) ^ (-(1 + b)))
  have hcKer_nonneg : 0 ≤ cKer :=
    mul_nonneg (by positivity) (le_min zero_le_one (Real.rpow_nonneg (by linarith) _))
  have hpt : ∀ s ∈ Set.Icc A B,
      eps ^ p * 2 ^ (-p) * (cKer * (1 + t - x) ^ (-(1 + a))) * (max 0 (h0 (2 * s - t + x))) ^ p ≤
        |U (x - t + s) s| ^ p * charKernel a b (x - t + s) s := by
    intro s hs
    have hs_cone : s ∈ Set.Icc 0 T := ⟨hA0.trans hs.1, (hs.2.trans hBt).trans hD.1.2⟩
    have hdf_zero : deriv f (x - t) = 0 := continuous_eq_zero_of_le_neg_R
      (contDiff_one_continuous_deriv hf) (tsupport_deriv_subset.trans hf_supp) (by linarith)
    have hg_zero : g (x - t) = 0 := continuous_eq_zero_of_le_neg_R hg hg_supp (by linarith)
    have hfw_val : freeWaveDt f g (x - t + s) s = 2⁻¹ * h0 (2 * s - t + x) := by
      rw [freeWaveDt_def, show x - t + s + s = 2 * s - t + x by ring,
        show x - t + s - s = x - t by ring, hdf_zero, hg_zero]; dsimp [h0]; ring
    have hU_ge : eps * 2⁻¹ * h0 (2 * s - t + x) ≤ U (x - t + s) s := by
      rw [hU.2.2 (x - t + s) s hs_cone, hfw_val]
      linarith [duhamelDtOp_nonneg (a := a) (b := b) (x := x - t + s) (t := s)
        (v := fun y r ↦ |U y r| ^ p) hs_cone.1 fun y _ r _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
    have hmax_le : eps * 2⁻¹ * max 0 (h0 (2 * s - t + x)) ≤ |U (x - t + s) s| := by
      have hprod : eps * 2⁻¹ * max 0 (h0 (2 * s - t + x)) =
          max 0 (eps * 2⁻¹ * h0 (2 * s - t + x)) := by
        rcases le_total 0 (h0 (2 * s - t + x)) with hz | hz
        · rw [max_eq_right hz, max_eq_right (mul_nonneg (by positivity) hz)]
        · rw [max_eq_left hz, mul_zero,
            max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz)]
      rw [hprod]; exact (max_le_max_left 0 hU_ge).trans (max_le (abs_nonneg _) (le_abs_self _))
    have hrpow_U : eps ^ p * 2 ^ (-p) * (max 0 (h0 (2 * s - t + x))) ^ p ≤
        |U (x - t + s) s| ^ p := by
      have heq : eps ^ p * 2 ^ (-p) * (max 0 (h0 (2 * s - t + x))) ^ p =
          (eps * 2⁻¹ * max 0 (h0 (2 * s - t + x))) ^ p := by
        rw [Real.mul_rpow (by positivity) (le_max_left _ _), Real.mul_rpow heps.le (by norm_num),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      exact heq.trans_le (Real.rpow_le_rpow (by positivity) hmax_le (by linarith))
    have habs_y : |x - t + s| = t - x - s := by
      have : s ≤ B := hs.2; dsimp [B] at this; rw [abs_of_nonpos (by linarith)]; ring
    have hs_minus : s - (|x - t + s|) = 2 * s - t + x := by rw [habs_y]; ring
    have habs_m : |s - (|x - t + s|)| ≤ R := by
      rw [hs_minus, abs_le]; have h1 : A ≤ s := hs.1; have h2 : s ≤ B := hs.2
      dsimp [A, B] at h1 h2; exact ⟨by linarith, by linarith⟩
    have hb_ge : min 1 ((1 + R) ^ (-(1 + b))) ≤ (1 + |s - (|x - t + s|)|) ^ (-(1 + b)) := by
      have hge1 : 1 ≤ 1 + |s - (|x - t + s|)| := by linarith [abs_nonneg (s - (|x - t + s|))]
      rcases le_total (-(1 + b)) 0 with hexp | hexp
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hexp)
      · exact (min_le_left _ _).trans (Real.one_le_rpow hge1 hexp)
    have hker_ge : cKer * (1 + t - x) ^ (-(1 + a)) ≤ charKernel a b (x - t + s) s := by
      dsimp [cKer]; rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
        (charKernel_lower a b (x - t + s) s (hA0.trans hs.1))
      rw [show 1 + s + |x - t + s| = 1 + t - x by rw [habs_y]; ring, mul_comm]
      exact mul_le_mul_of_nonneg_left hb_ge (Real.rpow_nonneg (by linarith) _)
    calc eps ^ p * 2 ^ (-p) * (cKer * (1 + t - x) ^ (-(1 + a))) * (max 0 (h0 (2 * s - t + x))) ^ p
        = (eps ^ p * 2 ^ (-p) * (max 0 (h0 (2 * s - t + x))) ^ p) *
            (cKer * (1 + t - x) ^ (-(1 + a))) := by ring
      _ ≤ |U (x - t + s) s| ^ p * charKernel a b (x - t + s) s :=
          mul_le_mul hrpow_U hker_ge (mul_nonneg hcKer_nonneg (Real.rpow_nonneg (by linarith) _))
            (Real.rpow_nonneg (abs_nonneg _) _)
  have hint_lhs : IntervalIntegrable (fun s ↦ eps ^ p * 2 ^ (-p) *
      (cKer * (1 + t - x) ^ (-(1 + a))) * (max 0 (h0 (2 * s - t + x))) ^ p) volume A B :=
    (continuous_const.mul ((continuous_const.max (hh0_cont.comp (by fun_prop))).rpow_const
      fun _ ↦ Or.inr (by linarith))).intervalIntegrable A B
  have hray := duhamel_backward_ray_subinterval_le hp hf hg hf_supp hg_supp hU hD hA0 hAB hBt
    hint_lhs hpt
  rw [intervalIntegral.integral_const_mul] at hray
  have hcov : ∫ s in A..B, (max 0 (h0 (2 * s - t + x))) ^ p =
      2⁻¹ * ∫ z in (-R)..R, (max 0 (h0 z)) ^ p := by
    have hcomp := intervalIntegral.integral_comp_mul_add
      (fun z ↦ (max 0 (h0 z)) ^ p) (by norm_num : (2 : ℝ) ≠ 0) (-t + x) (a := A) (b := B)
    have hfn : (fun s ↦ (max 0 (h0 (2 * s + (-t + x)))) ^ p) =
        fun s ↦ (max 0 (h0 (2 * s - t + x))) ^ p := by ext s; ring_nf
    rw [← hfn, hcomp, show 2 * A + (-t + x) = -R by dsimp [A]; ring,
      show 2 * B + (-t + x) = R by dsimp [B]; ring, smul_eq_mul]
  have hint_h0 : ∫ z in (-R)..R, h0 z = ∫ z in (-R)..R, g z := by
    dsimp [h0]
    rw [intervalIntegral.integral_add ((contDiff_one_continuous_deriv hf).intervalIntegrable (-R) R)
      (hg.intervalIntegrable (-R) R), intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z _ ↦ (hf.differentiable one_ne_zero z).hasDerivAt)
        ((contDiff_one_continuous_deriv hf).intervalIntegrable (-R) R),
      continuous_eq_zero_of_R_le hf.continuous hf_supp le_rfl,
      continuous_eq_zero_of_le_neg_R hf.continuous hf_supp le_rfl]; ring
  have hjensen := interval_jensen_posPart_rpow hp hR hh0_cont (by rwa [hint_h0])
  rw [hint_h0] at hjensen
  have hconst_nonneg : 0 ≤ eps ^ p * 2 ^ (-p) * (cKer * (1 + t - x) ^ (-(1 + a))) :=
    mul_nonneg (by positivity) (mul_nonneg hcKer_nonneg (Real.rpow_nonneg (by linarith) _))
  calc baseConstCg p a b R g * eps ^ p * (1 + t - x) ^ (-(1 + a))
      = 2⁻¹ * (eps ^ p * 2 ^ (-p) * (cKer * (1 + t - x) ^ (-(1 + a))) *
          (2⁻¹ * (2 * R * ((2 * R)⁻¹ * ∫ z in (-R)..R, g z) ^ p))) := by
        unfold baseConstCg; dsimp [cKer]; ring
    _ ≤ 2⁻¹ * (eps ^ p * 2 ^ (-p) * (cKer * (1 + t - x) ^ (-(1 + a))) *
          (2⁻¹ * ∫ z in (-R)..R, (max 0 (h0 z)) ^ p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hjensen (by norm_num)) hconst_nonneg) (by norm_num)
    _ ≤ U x t := by rw [← hcov]; exact hray
/-- Initial pointwise lower bound `C_g * eps ^ p * (1 + t - |x|) ^ (-(1 + a)) ≤ U x t` on `D`. -/
theorem isIntegralDerivSol_base_lower_bound {p a b eps R T : ℝ} (hp : 1 < p) (hR : 1 ≤ R)
    (heps : 0 < eps) {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hg_pos : 0 < ∫ z in (-R)..R, g z) {U : ℝ → ℝ → ℝ}
    (hU : IsIntegralDerivSol p a b eps R T f g U) {x t : ℝ} (hD : inConeD R T x t) :
    baseConstCg p a b R g * eps ^ p * (1 + t - |x|) ^ (-(1 + a)) ≤ U x t := by
  refine symmetrize_cone_bound hf hg hf_supp hg_supp hU
    (fun x t ↦ baseConstCg p a b R g * eps ^ p * (1 + t - |x|) ^ (-(1 + a))) (fun x t ↦ by simp)
    (fun {f' g' U'} hf' hg' hfs' hgs' hgi' hU' {x t} hx hD' ↦ ?_) hD
  have hCg' : baseConstCg p a b R g' = baseConstCg p a b R g := by simp [baseConstCg, hgi']
  rw [← hCg', abs_of_nonneg hx]
  exact isIntegralDerivSol_base_lower_bound_nonneg hp hR heps hf' hg' hfs' hgs' (by rwa [hgi']) hU'
    hx hD'
end BaseLowerBound
/-! ### 2. Characteristic ray integration and double-characteristic iteration steps -/
section IterationSteps
private lemma integral_ray_log_rpow {p R w v α : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hv : R ≤ v) (hα : 0 ≤ α) :
    ∫ s in ((w + R) / 2)..((w + v) / 2),
        (1 + 2 * s - w) ^ (-1 : ℝ) * (Real.log ((1 + 2 * s - w) / (1 + R))) ^ (p * α) =
      2⁻¹ * (p * α + 1)⁻¹ * (Real.log ((1 + v) / (1 + R))) ^ (p * α + 1) := by
  let q : ℝ := p * α; have hq : 0 ≤ q := mul_nonneg (by linarith) hα
  have hR1 : 0 < 1 + R := by linarith
  have hle : 1 + R ≤ 1 + v := by linarith
  have hcomp := intervalIntegral.integral_comp_mul_add
    (fun u ↦ u ^ (-1 : ℝ) * (Real.log (u / (1 + R))) ^ q)
    (by norm_num : (2 : ℝ) ≠ 0) (1 - w) (a := (w + R) / 2) (b := (w + v) / 2)
  have hfn : (fun s ↦ (2 * s + (1 - w)) ^ (-1 : ℝ) *
      (Real.log ((2 * s + (1 - w)) / (1 + R))) ^ q) =
      fun s ↦ (1 + 2 * s - w) ^ (-1 : ℝ) * (Real.log ((1 + 2 * s - w) / (1 + R))) ^ q := by
    ext s; ring_nf
  rw [← hfn, hcomp, show 2 * ((w + R) / 2) + (1 - w) = 1 + R by ring,
    show 2 * ((w + v) / 2) + (1 - w) = 1 + v by ring, smul_eq_mul]
  let F : ℝ → ℝ := fun u ↦ (Real.log (u / (1 + R))) ^ (q + 1) / (q + 1)
  have hlog_c : ContinuousOn (fun u ↦ Real.log (u / (1 + R))) (Set.Icc (1 + R) (1 + v)) :=
    ContinuousOn.log (continuous_id'.continuousOn.div_const _) fun u hu ↦
      (div_pos (by linarith [hu.1]) hR1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := F)
    (f' := fun u ↦ u ^ (-1 : ℝ) * (Real.log (u / (1 + R))) ^ q) hle
    ((hlog_c.rpow_const fun _ _ ↦ Or.inr (by linarith)).div_const _)
    (fun u hu ↦ by
      have hu_pos : 0 < u := by linarith [hu.1]
      have hlog_pos : 0 < Real.log (u / (1 + R)) := Real.log_pos ((one_lt_div hR1).mpr hu.1)
      refine ((((hasDerivAt_id' u).div_const (1 + R)).log (by positivity)).rpow_const
        (p := q + 1) (Or.inl hlog_pos.ne')).div_const (q + 1) |>.congr_deriv ?_
      rw [show (q + 1) - 1 = q by ring, Real.rpow_neg_one]; field_simp)
    (ContinuousOn.intervalIntegrable_of_Icc hle ((ContinuousOn.rpow_const
      continuous_id'.continuousOn fun u hu ↦ Or.inl (by linarith [hu.1])).mul
      (hlog_c.rpow_const fun _ _ ↦ Or.inr hq)))]
  have hFR : F (1 + R) = 0 := by
    dsimp [F]; rw [div_self hR1.ne', Real.log_one, Real.zero_rpow (by linarith), zero_div]
  rw [hFR, sub_zero]; dsimp [F, q]; ring
private lemma integral_ray_rpow {w v L γ m : ℝ}
    (hL : 0 < L) (hv : L - 1 ≤ v) (hγ : 0 < γ) (hm : 0 < m) :
    ∫ s in ((w + (L - 1)) / 2)..((w + v) / 2),
        (1 + 2 * s - w) ^ (γ - 1) * ((1 + 2 * s - w) ^ γ) ^ (m - 1) =
      (2 * γ * m)⁻¹ * ((1 + v) ^ (γ * m) - L ^ (γ * m)) := by
  have hle : L ≤ 1 + v := by linarith
  have hcomp := intervalIntegral.integral_comp_mul_add
    (fun u ↦ u ^ (γ - 1) * (u ^ γ) ^ (m - 1))
    (by norm_num : (2 : ℝ) ≠ 0) (1 - w) (a := (w + (L - 1)) / 2) (b := (w + v) / 2)
  have hfn : (fun s ↦ (2 * s + (1 - w)) ^ (γ - 1) * ((2 * s + (1 - w)) ^ γ) ^ (m - 1)) =
      fun s ↦ (1 + 2 * s - w) ^ (γ - 1) * ((1 + 2 * s - w) ^ γ) ^ (m - 1) := by ext s; ring_nf
  rw [← hfn, hcomp, show 2 * ((w + (L - 1)) / 2) + (1 - w) = L by ring,
    show 2 * ((w + v) / 2) + (1 - w) = 1 + v by ring, smul_eq_mul]
  let F : ℝ → ℝ := fun u ↦ u ^ (γ * m) / (γ * m)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := F)
    (f' := fun u ↦ u ^ (γ - 1) * (u ^ γ) ^ (m - 1)) hle
    ((ContinuousOn.rpow_const continuous_id'.continuousOn fun u hu ↦
      Or.inl (by linarith [hu.1])).div_const _)
    (fun u hu ↦ by
      have hu_pos : 0 < u := by linarith [hu.1]
      refine (((hasDerivAt_id' u).rpow_const (p := γ * m) (Or.inl hu_pos.ne')).div_const
        (γ * m)).congr_deriv ?_
      rw [← Real.rpow_mul hu_pos.le, ← Real.rpow_add hu_pos,
        show γ * m - 1 = (γ - 1) + γ * (m - 1) by ring]; field_simp)
    (ContinuousOn.intervalIntegrable_of_Icc hle ((ContinuousOn.rpow_const
      continuous_id'.continuousOn fun u hu ↦ Or.inl (by linarith [hu.1])).mul
      ((ContinuousOn.rpow_const continuous_id'.continuousOn fun u hu ↦
        Or.inl (by linarith [hu.1])).rpow_const
        fun u hu ↦ Or.inl (Real.rpow_pos_of_pos (by linarith [hu.1]) _).ne')))]
  dsimp [F]; ring
private lemma intervalIntegrable_ray_log_rpow {A B w R q c : ℝ}
    (hAB : A ≤ B) (hR : 0 < 1 + R) (hq : 0 ≤ q) (hA : 0 < 1 + 2 * A - w) :
    IntervalIntegrable (fun s ↦ c *
      ((1 + 2 * s - w) ^ (-1 : ℝ) * (Real.log ((1 + 2 * s - w) / (1 + R))) ^ q)) volume A B :=
  ContinuousOn.intervalIntegrable_of_Icc hAB (ContinuousOn.mul continuousOn_const
    (ContinuousOn.mul (ContinuousOn.rpow_const (by fun_prop) fun s hs ↦ Or.inl (by linarith [hs.1]))
      ((ContinuousOn.log ((by fun_prop : ContinuousOn (fun s ↦ 1 + 2 * s - w)
        (Set.Icc A B)).div_const _) fun s hs ↦
        (div_pos (by linarith [hs.1]) hR).ne').rpow_const fun _ _ ↦ Or.inr hq)))
private lemma intervalIntegrable_ray_rpow {A B w γ q c : ℝ}
    (hAB : A ≤ B) (hA : 0 < 1 + 2 * A - w) :
    IntervalIntegrable (fun s ↦ c *
      ((1 + 2 * s - w) ^ (γ - 1) * ((1 + 2 * s - w) ^ γ) ^ q)) volume A B :=
  ContinuousOn.intervalIntegrable_of_Icc hAB (ContinuousOn.mul continuousOn_const
    (ContinuousOn.mul (ContinuousOn.rpow_const (by fun_prop) fun s hs ↦ Or.inl (by linarith [hs.1]))
      ((ContinuousOn.rpow_const (by fun_prop) fun s hs ↦ Or.inl (by linarith [hs.1])).rpow_const
        fun s hs ↦ Or.inl (Real.rpow_pos_of_pos (by linarith [hs.1]) _).ne')))
private lemma backward_ray_crit_step {p a b eps R T : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hab : p * (1 + a) + b = 0)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    {U : ℝ → ℝ → ℝ} (hU : IsIntegralDerivSol p a b eps R T f g U)
    {M α : ℝ} (hM : 0 ≤ M) (hα : 0 ≤ α)
    {x t : ℝ} (hx : 0 ≤ x) (hD : inConeD R T x t)
    (hind : ∀ y s : ℝ, inConeD R T y s →
      M * (1 + s - |y|) ^ (-(1 + a)) * (Real.log ((1 + s - |y|) / (1 + R))) ^ α ≤ U y s) :
    2 ^ (-|1 + a|) * 3 ^ (-|1 + b|) * M ^ p / (4 * (p * α + 1)) *
        (1 + t - x) ^ (-(1 + a)) * (Real.log ((1 + t - x) / (1 + R))) ^ (p * α + 1) ≤
      U x t := by
  have htx : R ≤ t - x := by simpa [abs_of_nonneg hx] using hD.2
  set A : ℝ := (t - x + R) / 2
  have hA0 : 0 ≤ A := by dsimp [A]; linarith
  have hAB : A ≤ t - x := by dsimp [A]; linarith
  have hBt : t - x ≤ t := by linarith
  let cKer : ℝ := 2 ^ (-|1 + a|) * 3 ^ (-|1 + b|)
  have hpt : ∀ s ∈ Set.Icc A (t - x), cKer * M ^ p * (1 + t - x) ^ (-(1 + a)) *
      ((1 + 2 * s - (t - x)) ^ (-1 : ℝ) *
        (Real.log ((1 + 2 * s - (t - x)) / (1 + R))) ^ (p * α)) ≤
      |U (x - t + s) s| ^ p * charKernel a b (x - t + s) s := by
    intro s hs
    have habs_y : |x - t + s| = t - x - s := by rw [abs_of_nonpos (by linarith [hs.2])]; ring
    have hs_cone : R ≤ s - |x - t + s| := by
      rw [habs_y]; have h1 : A ≤ s := hs.1; dsimp [A] at h1; linarith
    have hs_pos : 0 < 2 * s - (t - x) := by
      have h1 : A ≤ s := hs.1; dsimp [A] at h1; linarith
    have h1s_pos : 0 ≤ 1 + s - |x - t + s| := by linarith [hs_cone]
    have hlog_nonneg : 0 ≤ Real.log ((1 + s - |x - t + s|) / (1 + R)) :=
      Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith [hs_cone]))
    have hU_ge := hind (x - t + s) s ⟨⟨hA0.trans hs.1, (hs.2.trans hBt).trans hD.1.2⟩, hs_cone⟩
    have hU_rpow : M ^ p * (1 + 2 * s - (t - x)) ^ (-p * (1 + a)) *
        (Real.log ((1 + 2 * s - (t - x)) / (1 + R))) ^ (p * α) ≤ |U (x - t + s) s| ^ p := by
      have h1 := Real.rpow_le_rpow (mul_nonneg (mul_nonneg hM
        (Real.rpow_nonneg h1s_pos (-(1 + a)))) (Real.rpow_nonneg hlog_nonneg α))
        (hU_ge.trans (le_abs_self _)) (by linarith : 0 ≤ p)
      rwa [Real.mul_rpow (mul_nonneg hM (Real.rpow_nonneg h1s_pos (-(1 + a))))
          (Real.rpow_nonneg hlog_nonneg α),
        Real.mul_rpow hM (Real.rpow_nonneg h1s_pos (-(1 + a))),
        ← Real.rpow_mul h1s_pos, ← Real.rpow_mul hlog_nonneg α p,
        show 1 + s - |x - t + s| = 1 + 2 * s - (t - x) by rw [habs_y]; ring,
        show -(1 + a) * p = -p * (1 + a) by ring, show α * p = p * α by ring] at h1
    have hker_ge := charKernel_backward_ray_lower a b (hA0.trans hs.1) hs.2 hs_pos
    have hexp_sum : (1 + 2 * s - (t - x)) ^ (-p * (1 + a)) *
        (1 + 2 * s - (t - x)) ^ (-(1 + b)) = (1 + 2 * s - (t - x)) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; linarith
    refine (le_of_eq (by rw [← hexp_sum]; ring)).trans (mul_le_mul hU_rpow hker_ge
      (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (abs_nonneg _) _))
  have hray := duhamel_backward_ray_subinterval_le hp hf hg hf_supp hg_supp hU hD hA0 hAB hBt
    (intervalIntegrable_ray_log_rpow (w := t - x) (R := R) (q := p * α)
      (c := cKer * M ^ p * (1 + t - x) ^ (-(1 + a))) hAB (by linarith) (by positivity)
      (by dsimp [A]; linarith)) hpt
  have hint_val := integral_ray_log_rpow (w := t - x) (v := t - x) hp hR htx hα
  rw [show (t - x + R) / 2 = A by rfl, show (t - x + (t - x)) / 2 = t - x by ring,
    show 1 + (t - x) = 1 + t - x by ring] at hint_val
  rw [intervalIntegral.integral_const_mul, hint_val] at hray
  refine (le_of_eq ?_).trans hray
  dsimp [cKer]; field_simp; ring
private lemma outer_ray_subcrit_step {p a b eps R T : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hγ : 0 < -p * (1 + a) - b)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    {U : ℝ → ℝ → ℝ} (hU : IsIntegralDerivSol p a b eps R T f g U)
    {M α : ℝ} (hM : 0 ≤ M) (hα : 0 ≤ α)
    (hind : ∀ y s : ℝ, inConeD R T y s →
      M * (1 + s - |y|) ^ (-(1 + a)) * ((1 + s - |y|) ^ (-p * (1 + a) - b)) ^ α ≤ U y s)
    {x t : ℝ} (hx : 0 ≤ x) (hD : inConeD R T x t)
    (hlarge : (2 : ℝ) ^ (1 / (-p * (1 + a) - b)) * (1 + R) ≤ 1 + t - x) :
    2 ^ (-|1 + a|) * 3 ^ (-|1 + b|) * M ^ p / (8 * (-p * (1 + a) - b) * (p * α + 1)) *
        (1 + t + x) ^ (-(1 + a)) * ((1 + t - x) ^ (-p * (1 + a) - b)) ^ (p * α + 1) ≤ U x t := by
  let γ : ℝ := -p * (1 + a) - b
  have htx : R ≤ t - x := by simpa [abs_of_nonneg hx] using hD.2
  set A : ℝ := (t + x + R) / 2
  have hA0 : 0 ≤ A := by dsimp [A]; linarith
  have hAt : A ≤ t := by dsimp [A]; linarith
  let cKer : ℝ := 2 ^ (-|1 + a|) * 3 ^ (-|1 + b|)
  have hpt : ∀ s ∈ Set.Icc A t, cKer * M ^ p * (1 + t + x) ^ (-(1 + a)) *
      ((1 + 2 * s - (t + x)) ^ (γ - 1) * ((1 + 2 * s - (t + x)) ^ γ) ^ (p * α)) ≤
      |U (x + t - s) s| ^ p * charKernel a b (x + t - s) s := by
    intro s hs
    have habs_y : |x + t - s| = x + t - s := abs_of_nonneg (by linarith [hs.2])
    have hs_cone : R ≤ s - (|x + t - s|) := by
      rw [habs_y]; have h1 : A ≤ s := hs.1; dsimp [A] at h1; linarith
    have hs_pos : 0 < 2 * s - (t + x) := by have h1 : A ≤ s := hs.1; dsimp [A] at h1; linarith
    have h1s_pos : 0 ≤ 1 + s - (|x + t - s|) := by linarith [hs_cone]
    have hU_ge := hind (x + t - s) s ⟨⟨hA0.trans hs.1, hs.2.trans hD.1.2⟩, hs_cone⟩
    have hU_rpow : M ^ p * (1 + 2 * s - (t + x)) ^ (-p * (1 + a)) *
        ((1 + 2 * s - (t + x)) ^ γ) ^ (p * α) ≤ |U (x + t - s) s| ^ p := by
      have h1 := Real.rpow_le_rpow (mul_nonneg (mul_nonneg hM
        (Real.rpow_nonneg h1s_pos (-(1 + a)))) (Real.rpow_nonneg
          (Real.rpow_nonneg h1s_pos γ) α)) (hU_ge.trans (le_abs_self _)) (by linarith : 0 ≤ p)
      rwa [Real.mul_rpow (mul_nonneg hM (Real.rpow_nonneg h1s_pos (-(1 + a))))
          (Real.rpow_nonneg (Real.rpow_nonneg h1s_pos γ) α),
        Real.mul_rpow hM (Real.rpow_nonneg h1s_pos (-(1 + a))),
        ← Real.rpow_mul h1s_pos, ← Real.rpow_mul (Real.rpow_nonneg h1s_pos γ) α p,
        show 1 + s - (|x + t - s|) = 1 + 2 * s - (t + x) by rw [habs_y]; ring,
        show -(1 + a) * p = -p * (1 + a) by ring, show α * p = p * α by ring] at h1
    have hker_ge := charKernel_forward_ray_lower a b hx (hA0.trans hs.1) hs.2 hs_pos
    have hexp_sum : (1 + 2 * s - (t + x)) ^ (-p * (1 + a)) *
        (1 + 2 * s - (t + x)) ^ (-(1 + b)) = (1 + 2 * s - (t + x)) ^ (γ - 1) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; dsimp [γ]; ring
    refine (le_of_eq (by rw [← hexp_sum]; ring)).trans (mul_le_mul hU_rpow hker_ge
      (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (abs_nonneg _) _))
  have hray := duhamel_forward_ray_subinterval_le hp hf hg hf_supp hg_supp hU hD hA0 hAt le_rfl
    (intervalIntegrable_ray_rpow (w := t + x) (γ := γ) (q := p * α)
      (c := cKer * M ^ p * (1 + t + x) ^ (-(1 + a))) hAt (by dsimp [A]; linarith)) hpt
  have hint_val := integral_ray_rpow (w := t + x) (v := t - x) (L := 1 + R) (γ := γ)
    (m := p * α + 1) (by positivity) (by linarith) hγ (by positivity)
  rw [show (t + x + (1 + R - 1)) / 2 = A by dsimp [A]; ring,
    show (t + x + (t - x)) / 2 = t by ring, add_sub_cancel_right,
    show 1 + (t - x) = 1 + t - x by ring] at hint_val
  rw [intervalIntegral.integral_const_mul, hint_val] at hray
  have hhalf : 2⁻¹ * (1 + t - x) ^ (γ * (p * α + 1)) ≤
      (1 + t - x) ^ (γ * (p * α + 1)) - (1 + R) ^ (γ * (p * α + 1)) := by
    have hp1 := Real.rpow_le_rpow (by positivity) hlarge (by positivity : 0 ≤ γ * (p * α + 1))
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      ← mul_assoc, one_div_mul_cancel hγ.ne', one_mul] at hp1
    have hp3 : (2 : ℝ) ≤ 2 ^ (p * α + 1) := (Real.rpow_one 2).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [mul_nonneg (by linarith : 0 ≤ p) hα]))
    have hp4 := mul_le_mul_of_nonneg_right hp3
      (Real.rpow_nonneg (by linarith : 0 ≤ 1 + R) (γ * (p * α + 1)))
    linarith
  calc cKer * M ^ p / (8 * γ * (p * α + 1)) * (1 + t + x) ^ (-(1 + a)) *
        ((1 + t - x) ^ γ) ^ (p * α + 1)
      = 2⁻¹ * (cKer * M ^ p * (1 + t + x) ^ (-(1 + a)) *
          ((2 * γ * (p * α + 1))⁻¹ * (2⁻¹ * (1 + t - x) ^ (γ * (p * α + 1))))) := by
        rw [← Real.rpow_mul (by linarith)]; field_simp; ring
    _ ≤ U x t := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hhalf (by positivity))
          (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))) (by norm_num)).trans
          hray
private lemma inner_ray_subcrit_step_nonneg {p a b eps R T : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hγ : 0 < -p * (1 + a) - b)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    {U : ℝ → ℝ → ℝ} (hU : IsIntegralDerivSol p a b eps R T f g U)
    {N β : ℝ} (hN : 0 ≤ N) (hβ : 0 ≤ β)
    (hind : ∀ y s : ℝ, inConeD R T y s →
      (2 : ℝ) ^ (1 / (-p * (1 + a) - b)) * (1 + R) ≤ 1 + s - |y| →
      N * (1 + s + |y|) ^ (-(1 + a)) * ((1 + s - |y|) ^ (-p * (1 + a) - b)) ^ β ≤ U y s)
    {x t : ℝ} (hx : 0 ≤ x) (hD : inConeD R T x t)
    (hlarge : 2 * max ((2 : ℝ) ^ (1 / (-p * (1 + a) - b))) 4 * (1 + R) ≤ 1 + t - x) :
    2 ^ (-|1 + a|) * 3 ^ (-|1 + b|) * min 1 (2 ^ (-p * (1 + a))) *
          min (2⁻¹) (1 - (3 * 4⁻¹ : ℝ) ^ (-p * (1 + a) - b)) * N ^ p /
          (4 * (-p * (1 + a) - b) * (p * β + 1)) *
        (1 + t - x) ^ (-(1 + a)) * ((1 + t - x) ^ (-p * (1 + a) - b)) ^ (p * β + 1) ≤ U x t := by
  let γ : ℝ := -p * (1 + a) - b; have htx : R ≤ t - x := by simpa [abs_of_nonneg hx] using hD.2
  set A : ℝ := (3 * (t - x) + R) / 4; have hA0 : 0 ≤ A := by dsimp [A]; linarith
  have hAB : A ≤ t - x := by dsimp [A]; linarith
  have hBt : t - x ≤ t := by linarith
  let cKer : ℝ := 2 ^ (-|1 + a|) * 3 ^ (-|1 + b|)
  let cShift : ℝ := min 1 (2 ^ (-p * (1 + a))); let cFrac : ℝ := min (2⁻¹) (1 - (3 * 4⁻¹ : ℝ) ^ γ)
  have hcFrac : 0 < cFrac :=
    lt_min (by norm_num) (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hγ))
  have hpt : ∀ s ∈ Set.Icc A (t - x), cKer * cShift * N ^ p * (1 + t - x) ^ (-(1 + a)) *
      ((1 + 2 * s - (t - x)) ^ (γ - 1) * ((1 + 2 * s - (t - x)) ^ γ) ^ (p * β)) ≤
      |U (x - t + s) s| ^ p * charKernel a b (x - t + s) s := by
    intro s hs
    have habs_y : |x - t + s| = t - x - s := by rw [abs_of_nonpos (by linarith [hs.2])]; ring
    have hs_cone : R ≤ s - (|x - t + s|) := by
      rw [habs_y]; have h1 : A ≤ s := hs.1; dsimp [A] at h1; linarith
    have hs_pos : 0 < 2 * s - (t - x) := by have h1 : A ≤ s := hs.1; dsimp [A] at h1; linarith
    have h1s_pos : 0 ≤ 1 + s - (|x - t + s|) := by linarith [hs_cone]
    have hu_half : 2⁻¹ * (1 + t - x) ≤ 1 + 2 * s - (t - x) := by
      have h1 : A ≤ s := hs.1; dsimp [A] at h1; linarith
    have hyl : (2 : ℝ) ^ (1 / γ) * (1 + R) ≤ 1 + s - (|x - t + s|) := by
      have h1 : (2 : ℝ) ^ (1 / γ) * (1 + R) ≤ max ((2 : ℝ) ^ (1 / γ)) 4 * (1 + R) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      dsimp [γ] at h1 hlarge; linarith
    have hshift_rpow : cShift * (1 + 2 * s - (t - x)) ^ (-p * (1 + a)) ≤
        (1 + t - x) ^ (-p * (1 + a)) := by
      rcases le_total (-p * (1 + a)) 0 with hexp | hexp
      · have h1 := Real.rpow_le_rpow_of_nonpos (x := 2⁻¹ * (1 + t - x)) (y := 1 + 2 * s - (t - x))
          (z := -p * (1 + a)) (mul_pos (by norm_num) (by linarith)) hu_half hexp
        rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ 1 + t - x), Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num)] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (a := (2 : ℝ) ^ (-p * (1 + a))) (by positivity)
        rw [← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel,
          Real.rpow_zero, one_mul] at h2
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (Real.rpow_nonneg (by linarith) _)).trans h2
      · exact (mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) (min_le_left _ _)).trans
          (Real.rpow_le_rpow (by linarith) (by linarith [hs.2]) hexp)
    have hU_ge := hind (x - t + s) s ⟨⟨hA0.trans hs.1, (hs.2.trans hBt).trans hD.1.2⟩, hs_cone⟩ hyl
    have hU_rpow : cShift * N ^ p * (1 + 2 * s - (t - x)) ^ (-p * (1 + a)) *
        ((1 + 2 * s - (t - x)) ^ γ) ^ (p * β) ≤ |U (x - t + s) s| ^ p := by
      have h1 := Real.rpow_le_rpow (mul_nonneg (mul_nonneg hN
        (Real.rpow_nonneg (by linarith) (-(1 + a)))) (Real.rpow_nonneg
          (Real.rpow_nonneg h1s_pos γ) β)) (hU_ge.trans (le_abs_self _)) (by linarith : 0 ≤ p)
      rw [Real.mul_rpow (mul_nonneg hN (Real.rpow_nonneg (by linarith) (-(1 + a))))
          (Real.rpow_nonneg (Real.rpow_nonneg h1s_pos γ) β),
        Real.mul_rpow hN (Real.rpow_nonneg (by linarith) (-(1 + a))),
        show 1 + s + |x - t + s| = 1 + t - x by rw [habs_y]; ring,
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul (Real.rpow_nonneg h1s_pos γ) β p,
        show 1 + s - (|x - t + s|) = 1 + 2 * s - (t - x) by rw [habs_y]; ring,
        show -(1 + a) * p = -p * (1 + a) by ring, show β * p = p * β by ring] at h1
      exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshift_rpow (by positivity))
          (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _)).trans_eq' (by ring)).trans h1
    have hker_ge := charKernel_backward_ray_lower a b (hA0.trans hs.1) hs.2 hs_pos
    have hexp_sum : (1 + 2 * s - (t - x)) ^ (-p * (1 + a)) *
        (1 + 2 * s - (t - x)) ^ (-(1 + b)) = (1 + 2 * s - (t - x)) ^ (γ - 1) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; dsimp [γ]; ring
    refine (le_of_eq (by rw [← hexp_sum]; ring)).trans (mul_le_mul hU_rpow hker_ge
      (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (abs_nonneg _) _))
  set Lhalf : ℝ := (1 + R + (1 + t - x)) / 2
  have hray := duhamel_backward_ray_subinterval_le (p := p) hp hf hg hf_supp hg_supp hU hD hA0
    hAB hBt (intervalIntegrable_ray_rpow (w := t - x) (γ := γ) (q := p * β)
      (c := cKer * cShift * N ^ p * (1 + t - x) ^ (-(1 + a))) hAB (by dsimp [A]; linarith)) hpt
  have hint_val := integral_ray_rpow (w := t - x) (v := t - x) (L := Lhalf) (γ := γ)
    (m := p * β + 1) (by dsimp [Lhalf]; linarith) (by dsimp [Lhalf]; linarith) hγ (by positivity)
  rw [show (t - x + (Lhalf - 1)) / 2 = A by dsimp [A, Lhalf]; ring,
    show (t - x + (t - x)) / 2 = t - x by ring, add_sub_cancel_right,
    show 1 + (t - x) = 1 + t - x by ring] at hint_val
  rw [intervalIntegral.integral_const_mul, hint_val] at hray
  have h4R : 4 * (1 + R) ≤ 1 + t - x := by
    have h1 : 4 * (1 + R) ≤ max ((2 : ℝ) ^ (1 / γ)) 4 * (1 + R) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    dsimp [γ] at h1 hlarge; linarith
  have hhalf : cFrac * (1 + t - x) ^ (γ * (p * β + 1)) ≤
      (1 + t - x) ^ (γ * (p * β + 1)) - Lhalf ^ (γ * (p * β + 1)) := by
    have hp1 := Real.rpow_le_rpow (by dsimp [Lhalf]; linarith)
      (by dsimp [Lhalf]; linarith : Lhalf ≤ (3 * 4⁻¹ : ℝ) * (1 + t - x))
      (by positivity : 0 ≤ γ * (p * β + 1))
    rw [Real.mul_rpow (by norm_num) (by linarith)] at hp1
    have hp2 : ((3 * 4⁻¹ : ℝ) ^ γ) ^ (p * β + 1) ≤ (3 * 4⁻¹ : ℝ) ^ γ :=
      Real.rpow_le_self_of_le_one (Real.rpow_nonneg (by norm_num) γ)
        (Real.rpow_le_one (by norm_num) (by norm_num) hγ.le) (by nlinarith)
    rw [← Real.rpow_mul (by norm_num)] at hp2
    have hp4 : cFrac ≤ 1 - (3 * 4⁻¹ : ℝ) ^ γ := min_le_right _ _
    nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ 1 + t - x) (γ * (p * β + 1))]
  exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhalf
    (by positivity)) (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)))
      (by norm_num)).trans hray).trans_eq' (by
        dsimp [cKer, cShift, cFrac, γ]; rw [← Real.rpow_mul (by linarith)]
        field_simp; norm_num; ring)
end IterationSteps

/-! ### 3. Recurrence sequences, series bound, and finite-time blowup theorems -/

section BlowupLifespan
private def iterExp (p d : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => p ^ 2 * iterExp p d n + d
private lemma iterExp_eq {p d : ℝ} (hp : 1 < p) (n : ℕ) :
    iterExp p d n = d * (p ^ (2 * n) - 1) / (p ^ 2 - 1) := by
  have hp2 : p ^ 2 - 1 ≠ 0 := by nlinarith
  induction n with
  | zero => simp [iterExp]
  | succ n ih =>
    simp only [iterExp, ih, show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; field_simp; ring
private lemma iterExp_nonneg (p : ℝ) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) : 0 ≤ iterExp p d n := by
  induction n with | zero => simp [iterExp] | succ n ih => simp only [iterExp]; positivity
private lemma iterExp_step_bound {p d : ℝ} (hp : 1 < p) (hd0 : 0 < d) (hd : d ≤ p + 1) (n : ℕ) :
    (p - 1) ^ (p + 1) * p ^ (-2 * (p + 1) * (n + 1)) ≤
      (p * (p * iterExp p d n + 1) + 1) ^ (-(p + 1)) := by
  have hp1 : 0 < p - 1 := by linarith
  have hden : 0 < p * (p * iterExp p d n + 1) + 1 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ p) (iterExp_nonneg p hd0.le n)]
  have h1 : p * (p * iterExp p d n + 1) + 1 ≤ p ^ (2 * (n + 1)) / (p - 1) := by
    rw [iterExp_eq hp n, show p ^ 2 - 1 = (p - 1) * (p + 1) by ring]
    have hpow1 : (1 : ℝ) ≤ p ^ (2 * n) := one_le_pow₀ (by linarith)
    have hle_d : d * (p ^ (2 * n) - 1) / ((p - 1) * (p + 1)) ≤ (p ^ (2 * n) - 1) / (p - 1) := by
      rw [div_le_div_iff₀ (by positivity) hp1]
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by linarith)) hp1.le]
    have h2 : p * (p * ((p ^ (2 * n) - 1) / (p - 1)) + 1) + 1 =
        (p ^ (2 * (n + 1)) - 1) / (p - 1) := by
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; field_simp; ring
    have h3 : (p ^ (2 * (n + 1)) - 1) / (p - 1) ≤ p ^ (2 * (n + 1)) / (p - 1) :=
      div_le_div_of_nonneg_right (by linarith) hp1.le
    calc p * (p * (d * (p ^ (2 * n) - 1) / ((p - 1) * (p + 1))) + 1) + 1
        ≤ p * (p * ((p ^ (2 * n) - 1) / (p - 1)) + 1) + 1 := by
          nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_d
            (by linarith : 0 ≤ p)) (by linarith : 0 ≤ p)]
      _ ≤ p ^ (2 * (n + 1)) / (p - 1) := by linarith
  refine (le_of_eq ?_).trans (Real.rpow_le_rpow_of_nonpos hden h1 (by linarith : -(p + 1) ≤ 0))
  rw [Real.div_rpow (by positivity) hp1.le (-(p + 1)), div_eq_inv_mul, ← Real.inv_rpow hp1.le,
    ← Real.rpow_neg_one, ← Real.rpow_mul hp1.le, neg_one_mul, neg_neg,
    ← Real.rpow_natCast p (2 * (n + 1)), ← Real.rpow_mul (by linarith)]
  push_cast; ring_nf
private def iterCoeff (p cStep m0 : ℝ) : ℕ → ℝ
  | 0 => m0
  | n + 1 => cStep * p ^ (-2 * (p + 1) * (n + 1)) * iterCoeff p cStep m0 n ^ (p ^ 2)
private lemma iterCoeff_pos (p : ℝ) {cStep m0 : ℝ} (hp : 0 < p) (hc : 0 < cStep) (hm : 0 < m0)
    (n : ℕ) : 0 < iterCoeff p cStep m0 n := by
  induction n with | zero => exact hm | succ n ih => simp only [iterCoeff]; positivity
private lemma iterCoeff_nonneg (p : ℝ) {cStep m0 : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ cStep)
    (hm : 0 ≤ m0) (n : ℕ) : 0 ≤ iterCoeff p cStep m0 n := by
  induction n with | zero => exact hm | succ n ih => simp only [iterCoeff]; positivity
private lemma iterCoeff_succ_le_double_step {p d cStep m0 cKer cExt c1 c2 : ℝ}
    (hp : 1 < p) (hd0 : 0 < d) (hd : d ≤ p + 1) (hcStep0 : 0 < cStep) (hm0 : 0 < m0)
    (hcKer : 0 < cKer) (hcExt : 0 < cExt) (hc1 : 0 < c1) (hc2 : 0 < c2) (hc12 : c2 ≤ c1)
    (hstep : cStep ≤ cKer ^ (p + 1) * (p - 1) ^ (p + 1) * cExt / c1 ^ (p + 1)) (n : ℕ) :
    iterCoeff p cStep m0 (n + 1) ≤
      cKer * cExt * (cKer * iterCoeff p cStep m0 n ^ p / (c1 * (p * iterExp p d n + 1))) ^ p /
        (c2 * (p * (p * iterExp p d n + 1) + 1)) := by
  have hMn_pos := iterCoeff_pos p (by linarith) hcStep0 hm0 n
  have hden1 : 0 < p * iterExp p d n + 1 := by nlinarith [iterExp_nonneg p hd0.le n]
  have hden2 : 0 < p * (p * iterExp p d n + 1) + 1 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ p) (iterExp_nonneg p hd0.le n)]
  have h1_ge : (p * (p * iterExp p d n + 1) + 1) ^ (-(p + 1)) ≤
      (p * iterExp p d n + 1) ^ (-p) * (p * (p * iterExp p d n + 1) + 1)⁻¹ := by
    rw [show -(p + 1) = -p + -1 by ring, Real.rpow_add hden2, Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hden1 (by nlinarith) (by linarith)) (by positivity)
  have h2 := (iterExp_step_bound hp hd0 hd n).trans h1_ge
  simp only [iterCoeff]
  have hpow_alg : (cKer * iterCoeff p cStep m0 n ^ p / (c1 * (p * iterExp p d n + 1))) ^ p =
      cKer ^ p * iterCoeff p cStep m0 n ^ (p ^ 2) *
        (c1 ^ (-p) * (p * iterExp p d n + 1) ^ (-p)) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hcKer.le (by positivity), ← Real.rpow_mul hMn_pos.le, sq, mul_inv,
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hc1.le,
      Real.inv_rpow hden1.le, ← Real.rpow_neg hc1.le, ← Real.rpow_neg hden1.le]
  rw [hpow_alg]
  calc cStep * p ^ (-2 * (p + 1) * (n + 1)) * iterCoeff p cStep m0 n ^ (p ^ 2)
      ≤ (cKer ^ (p + 1) * (p - 1) ^ (p + 1) * cExt / c1 ^ (p + 1)) *
          p ^ (-2 * (p + 1) * (n + 1)) * iterCoeff p cStep m0 n ^ (p ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hstep (by positivity)) (by positivity)
    _ = (cKer ^ (p + 1) * cExt / c1 ^ (p + 1)) * iterCoeff p cStep m0 n ^ (p ^ 2) *
          ((p - 1) ^ (p + 1) * p ^ (-2 * (p + 1) * (n + 1))) := by ring
    _ ≤ (cKer ^ (p + 1) * cExt / c1 ^ (p + 1)) * iterCoeff p cStep m0 n ^ (p ^ 2) *
          ((p * iterExp p d n + 1) ^ (-p) * (p * (p * iterExp p d n + 1) + 1)⁻¹) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ cKer * cExt * (cKer ^ p * iterCoeff p cStep m0 n ^ (p ^ 2) *
          (c1 ^ (-p) * (p * iterExp p d n + 1) ^ (-p))) /
          (c2 * (p * (p * iterExp p d n + 1) + 1)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hc1.le, show -(p + 1) = -p + -1 by ring,
          Real.rpow_add hc1, Real.rpow_neg_one, Real.rpow_add hcKer, Real.rpow_one,
          div_eq_mul_inv, mul_inv_rev]
        have hmul1 : (cKer * cKer ^ p * cExt * (c1 ^ (-p) * c1⁻¹)) *
            iterCoeff p cStep m0 n ^ (p ^ 2) *
            ((p * iterExp p d n + 1) ^ (-p) * (p * (p * iterExp p d n + 1) + 1)⁻¹) ≤
            (cKer * cKer ^ p * cExt * (c1 ^ (-p) * c2⁻¹)) * iterCoeff p cStep m0 n ^ (p ^ 2) *
            ((p * iterExp p d n + 1) ^ (-p) * (p * (p * iterExp p d n + 1) + 1)⁻¹) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (inv_anti₀ hc2 hc12) (by positivity)) (by positivity))
            (by positivity)) (by positivity)
        linarith
private def geomArithSeries (p : ℝ) : ℝ := ∑' j : ℕ, (j : ℝ) / (p ^ 2) ^ j
private lemma summable_geomArith {p : ℝ} (hp : 1 < p) :
    Summable fun j : ℕ ↦ (j : ℝ) / (p ^ 2) ^ j := by
  have hnorm : ‖(p ^ 2)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
  simpa [div_eq_mul_inv, inv_pow] using (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
private lemma log_iterCoeff_eq {p cStep m0 : ℝ} (hp : 1 < p) (hc : 0 < cStep) (hm : 0 < m0)
    (n : ℕ) : Real.log (iterCoeff p cStep m0 n) = (p ^ (2 * n) - 1) / (p ^ 2 - 1) * Real.log cStep -
      p ^ (2 * n) * (∑ j ∈ Finset.range n, ((j + 1 : ℝ) / (p ^ 2) ^ (j + 1))) *
        (2 * (p + 1) * Real.log p) + p ^ (2 * n) * Real.log m0 := by
  have hp2 : p ^ 2 - 1 ≠ 0 := by nlinarith
  induction n with
  | zero => simp [iterCoeff]
  | succ n ih =>
    have hMn := iterCoeff_pos p (by linarith) hc hm n
    simp only [iterCoeff]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hc.ne' (by positivity),
      Real.log_rpow (by linarith : 0 < p) (-2 * (p + 1) * ((n : ℝ) + 1)),
      Real.log_rpow hMn (p ^ 2), ih, Finset.sum_range_succ,
      show p ^ (2 * (n + 1)) = p ^ 2 * p ^ (2 * n) by
        rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add],
      show (p ^ 2) ^ (n + 1) = p ^ 2 * p ^ (2 * n) by rw [pow_succ', ← pow_mul]]
    field_simp; ring
private lemma log_iterCoeff_lower_bound {p cStep m0 : ℝ}
    (hp : 1 < p) (hc0 : 0 < cStep) (hc1 : cStep ≤ 1) (hm : 0 < m0) (n : ℕ) :
    p ^ (2 * n) * (Real.log cStep / (p ^ 2 - 1) - 2 * (p + 1) * geomArithSeries p * Real.log p +
        Real.log m0) ≤ Real.log (iterCoeff p cStep m0 n) := by
  rw [log_iterCoeff_eq hp hc0 hm n, mul_add, mul_sub]
  have hsum_le : ∑ j ∈ Finset.range n, ((j + 1 : ℝ) / (p ^ 2) ^ (j + 1)) ≤ geomArithSeries p := by
    rw [show ∑ j ∈ Finset.range n, ((j + 1 : ℝ) / (p ^ 2) ^ (j + 1)) =
        ∑ k ∈ Finset.Ico 1 (n + 1), ((k : ℝ) / (p ^ 2) ^ k) by
      rw [Finset.sum_Ico_eq_sum_range]; simp [add_comm], geomArithSeries]
    exact (summable_geomArith hp).sum_le_tsum (Finset.Ico 1 (n + 1)) fun k _ ↦ by positivity
  have h1 : p ^ (2 * n) * (Real.log cStep / (p ^ 2 - 1)) ≤
      (p ^ (2 * n) - 1) / (p ^ 2 - 1) * Real.log cStep := by
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonpos_right (by linarith) (Real.log_nonpos hc0.le hc1)) (by nlinarith)
  have h2 : p ^ (2 * n) * (∑ j ∈ Finset.range n, ((j + 1 : ℝ) / (p ^ 2) ^ (j + 1))) *
      (2 * (p + 1) * Real.log p) ≤
      p ^ (2 * n) * (2 * (p + 1) * geomArithSeries p * Real.log p) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      (mul_nonneg (by positivity) (Real.log_pos hp).le)).trans_eq (by ring)
  linarith
private lemma iterCoeff_mul_rpow_le_of_le_one {p d cStep m0 B : ℝ}
    (hp : 1 < p) (hc : 0 ≤ cStep) (hm0 : 0 ≤ m0) (hm1 : m0 ≤ 1)
    (hB1 : 1 ≤ B) (hcB : cStep * B ^ d ≤ 1) (n : ℕ) :
    iterCoeff p cStep m0 n * B ^ iterExp p d n ≤ m0 := by
  induction n with
  | zero => simp [iterCoeff, iterExp]
  | succ n ih =>
    have hMn0 := iterCoeff_nonneg p (by linarith) hc hm0 n; have hB0 : 0 ≤ B := by linarith
    simp only [iterCoeff, iterExp]
    have hpow_le : p ^ (-2 * (p + 1) * (n + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by nlinarith)
    have hsplit : B ^ (p ^ 2 * iterExp p d n + d) = (B ^ iterExp p d n) ^ (p ^ 2) * B ^ d := by
      rw [Real.rpow_add (by linarith), mul_comm (p ^ 2), Real.rpow_mul hB0]
    have hpow2 : (iterCoeff p cStep m0 n * B ^ iterExp p d n) ^ (p ^ 2) ≤
        iterCoeff p cStep m0 n * B ^ iterExp p d n :=
      Real.rpow_le_self_of_le_one (mul_nonneg hMn0 (Real.rpow_nonneg hB0 _))
        (ih.trans hm1) (by nlinarith)
    calc cStep * p ^ (-2 * (p + 1) * (n + 1)) * iterCoeff p cStep m0 n ^ (p ^ 2) *
          B ^ (p ^ 2 * iterExp p d n + d)
        = (cStep * B ^ d) * p ^ (-2 * (p + 1) * (n + 1)) *
            (iterCoeff p cStep m0 n * B ^ iterExp p d n) ^ (p ^ 2) := by
          rw [hsplit, Real.mul_rpow (by positivity) (by positivity)]; ring
      _ ≤ 1 * 1 * (iterCoeff p cStep m0 n * B ^ iterExp p d n) :=
          mul_le_mul (mul_le_mul hcB hpow_le (by positivity) zero_le_one) hpow2 (by positivity)
            (by norm_num)
      _ ≤ m0 := by linarith
private lemma mul_rpow_le_one_of_le_neg_inv {p Cg eps : ℝ}
    (hp : 0 < p) (hCg : 0 < Cg) (heps0 : 0 < eps) (heps1 : eps ≤ Cg ^ (-1 / p)) :
    Cg * eps ^ p ≤ 1 := by
  have h2 := Real.rpow_le_rpow heps0.le heps1 hp.le
  rw [← Real.rpow_mul hCg.le, show -1 / p * p = -1 by field_simp [hp.ne'],
    Real.rpow_neg_one] at h2
  exact (mul_le_mul_of_nonneg_left h2 hCg.le).trans_eq (mul_inv_cancel₀ hCg.ne')
private lemma blowup_contradiction_at_seven_eighths {p a d qExp cStep Cg eps R T L0 bound : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hdq : d / (p ^ 2 - 1) * (qExp / p) = 1)
    (hq_pos : 0 < qExp) (hcStep0 : 0 < cStep) (hcStep1 : cStep ≤ 1)
    (hCg : 0 < Cg) (heps : 0 < eps) (hT_ge : 64 * (1 + R) ^ 2 ≤ T)
    (hL0_gt : Real.exp (qExp / p * (-(Real.log cStep / (p ^ 2 - 1)) +
      2 * (p + 1) * geomArithSeries p * Real.log p - Real.log Cg)) * eps ^ (-qExp) < L0)
    (hiter0 : ∀ n : ℕ, iterCoeff p cStep (Cg * eps ^ p) n *
      (1 + T - |7 * T / 8|) ^ (-(1 + a)) * L0 ^ (iterExp p d n) ≤ bound) : False := by
  have hM0_pos : 0 < Cg * eps ^ p := by positivity
  have hT_pos : 0 < T := by nlinarith
  have hu_pos : 0 < 1 + T - |7 * T / 8| := by rw [abs_of_pos (by linarith)]; linarith
  have hL0_pos : 0 < L0 := (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos heps _)).trans hL0_gt
  let A0 : ℝ := -(Real.log cStep / (p ^ 2 - 1)) + 2 * (p + 1) * geomArithSeries p * Real.log p -
    Real.log Cg
  let K1 : ℝ := d / (p ^ 2 - 1) * Real.log L0 - A0 + p * Real.log eps
  have hK1_pos : 0 < K1 := by
    dsimp [K1]
    have hlogL0 : qExp / p * A0 + (-qExp) * Real.log eps < Real.log L0 := by
      rw [show qExp / p * A0 + (-qExp) * Real.log eps =
          Real.log (Real.exp (qExp / p * A0) * eps ^ (-qExp)) by
        rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos heps _).ne',
          Real.log_exp, Real.log_rpow heps]]
      exact Real.log_lt_log (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos heps _)) hL0_gt
    have hdp_pos : 0 < d / (p ^ 2 - 1) := by
      by_contra hle; push Not at hle
      have hmul0 := mul_nonpos_of_nonpos_of_nonneg hle (by positivity : 0 ≤ qExp / p); linarith
    have hmul := mul_lt_mul_of_pos_left hlogL0 hdp_pos
    have hlin : d / (p ^ 2 - 1) * (qExp / p * A0 + (-qExp) * Real.log eps) =
        A0 - p * Real.log eps := by
      have hp0 : p ≠ 0 := by linarith
      calc d / (p ^ 2 - 1) * (qExp / p * A0 + (-qExp) * Real.log eps)
          = (d / (p ^ 2 - 1) * (qExp / p)) * (A0 - p * Real.log eps) := by field_simp; ring
        _ = A0 - p * Real.log eps := by rw [hdq, one_mul]
    linarith
  let pref1 : ℝ := (1 + T - |7 * T / 8|) ^ (-(1 + a)) * L0 ^ (-d / (p ^ 2 - 1))
  have ht1 : Tendsto (fun n : ℕ ↦ p ^ (2 * n)) atTop atTop := by
    simpa [pow_mul] using tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hp (by norm_num))
  have ht2 : Tendsto (fun n : ℕ ↦ pref1 * Real.exp (p ^ (2 * n) * K1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by dsimp [pref1]; positivity)
      (Real.tendsto_exp_atTop.comp (Filter.Tendsto.atTop_mul_const hK1_pos ht1))
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp ht2 (bound + 1)).exists
  have hMn_exp : Real.exp (p ^ (2 * n) * (Real.log cStep / (p ^ 2 - 1) -
      2 * (p + 1) * geomArithSeries p * Real.log p + Real.log (Cg * eps ^ p))) ≤
      iterCoeff p cStep (Cg * eps ^ p) n :=
    (Real.exp_le_exp.mpr (log_iterCoeff_lower_bound hp hcStep0 hcStep1 hM0_pos n)).trans_eq
      (Real.exp_log (iterCoeff_pos p (by linarith) hcStep0 hM0_pos n))
  have hL0_pow : L0 ^ (iterExp p d n) =
      L0 ^ (-d / (p ^ 2 - 1)) * Real.exp (p ^ (2 * n) * (d / (p ^ 2 - 1) * Real.log L0)) := by
    have hp2 : p ^ 2 - 1 ≠ 0 := by nlinarith
    rw [iterExp_eq hp n, Real.rpow_def_of_pos hL0_pos, Real.rpow_def_of_pos hL0_pos,
      ← Real.exp_add]; congr 1; field_simp; ring
  have hprod_eq : pref1 * Real.exp (p ^ (2 * n) * K1) =
      Real.exp (p ^ (2 * n) * (Real.log cStep / (p ^ 2 - 1) -
        2 * (p + 1) * geomArithSeries p * Real.log p + Real.log (Cg * eps ^ p))) *
      (1 + T - |7 * T / 8|) ^ (-(1 + a)) * L0 ^ (iterExp p d n) := by
    dsimp [pref1, K1, A0]; rw [hL0_pow, Real.log_mul hCg.ne' (by positivity), Real.log_rpow heps p,
      show p ^ (2 * n) * (d / (p ^ 2 - 1) * Real.log L0 - (-(Real.log cStep / (p ^ 2 - 1)) +
        2 * (p + 1) * geomArithSeries p * Real.log p - Real.log Cg) + p * Real.log eps) =
        p ^ (2 * n) * (Real.log cStep / (p ^ 2 - 1) - 2 * (p + 1) * geomArithSeries p * Real.log p +
          (Real.log Cg + p * Real.log eps)) + p ^ (2 * n) * (d / (p ^ 2 - 1) * Real.log L0) by ring,
      Real.exp_add]; ring
  linarith [(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMn_exp
    (Real.rpow_nonneg hu_pos.le _)) (Real.rpow_nonneg hL0_pos.le _)).trans (hiter0 n), hprod_eq]
private lemma inConeD_seven_eighths_of_sixty_four_sq {R T : ℝ} (hR : 1 ≤ R)
    (hT : 64 * (1 + R) ^ 2 ≤ T) : inConeD R T (7 * T / 8) T ∧ T ≤ (6 / 5) * |7 * T / 8| := by
  have hT_pos : 0 < T := by nlinarith
  refine ⟨⟨⟨by linarith, le_rfl⟩, ?_⟩, ?_⟩ <;> rw [abs_of_pos (by linarith)] <;> nlinarith
private lemma base_lower_bound_of_eq_int {p a b eps R T : ℝ} (hp : 1 < p) (hR : 1 ≤ R)
    (heps : 0 < eps) {g f' g' : ℝ → ℝ} (hf' : ContDiff ℝ 1 f') (hg' : Continuous g')
    (hfs' : tsupport f' ⊆ Set.Icc (-R) R) (hgs' : tsupport g' ⊆ Set.Icc (-R) R)
    (hgi' : ∫ z in (-R)..R, g' z = ∫ z in (-R)..R, g z) (hg_pos : 0 < ∫ z in (-R)..R, g z)
    {U' : ℝ → ℝ → ℝ} (hU' : IsIntegralDerivSol p a b eps R T f' g' U')
    {x t : ℝ} (hD : inConeD R T x t) :
    baseConstCg p a b R g * eps ^ p * (1 + t - |x|) ^ (-(1 + a)) ≤ U' x t := by
  have hCg' : baseConstCg p a b R g' = baseConstCg p a b R g := by simp [baseConstCg, hgi']
  rw [← hCg']
  exact isIntegralDerivSol_base_lower_bound hp hR heps hf' hg' hfs' hgs' (by rwa [hgi']) hU' hD
private def critExp (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => p * critExp p n + 1
private lemma critExp_eq {p : ℝ} (hp : 1 < p) (n : ℕ) :
    critExp p n = (p ^ n - 1) / (p - 1) := by
  have hp1 : p - 1 ≠ 0 := by linarith
  induction n with
  | zero => simp [critExp]
  | succ n ih => simp only [critExp, ih, pow_succ']; field_simp; ring
private lemma critExp_nonneg (p : ℝ) (hp : 0 ≤ p) (n : ℕ) : 0 ≤ critExp p n := by
  induction n with | zero => simp [critExp] | succ n ih => simp only [critExp]; positivity
private lemma critExp_step_bound {p : ℝ} (hp : 1 < p) (n : ℕ) :
    (p - 1) * p ^ (-((n : ℝ) + 1)) ≤ (p * critExp p n + 1)⁻¹ := by
  have hden : 0 < p * critExp p n + 1 := by
    nlinarith [critExp_nonneg p (by linarith) n]
  have h1 : p * critExp p n + 1 ≤ p ^ (n + 1) / (p - 1) := by
    change critExp p (n + 1) ≤ p ^ (n + 1) / (p - 1)
    rw [critExp_eq hp (n + 1)]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hinv := inv_anti₀ hden h1
  rw [inv_div] at hinv
  refine le_trans (le_of_eq ?_) hinv
  rw [div_eq_mul_inv, mul_comm, ← Real.rpow_natCast p (n + 1), ← Real.rpow_neg (by linarith)]
  push_cast
  ring_nf
private def critCoeff (p cStep m0 : ℝ) : ℕ → ℝ
  | 0 => m0
  | n + 1 => cStep * p ^ (-((n : ℝ) + 1)) * critCoeff p cStep m0 n ^ p
private lemma critCoeff_pos (p : ℝ) {cStep m0 : ℝ} (hp : 0 < p) (hc : 0 < cStep) (hm : 0 < m0)
    (n : ℕ) : 0 < critCoeff p cStep m0 n := by
  induction n with | zero => exact hm | succ n ih => simp only [critCoeff]; positivity
private lemma critCoeff_step_le {p cStep m0 cKer : ℝ}
    (hp : 1 < p) (hcStep0 : 0 < cStep) (hm0 : 0 < m0) (hcKer : 0 < cKer)
    (hstep : cStep ≤ cKer * (p - 1) / 4) (n : ℕ) :
    critCoeff p cStep m0 (n + 1) ≤
      cKer * critCoeff p cStep m0 n ^ p / (4 * (p * critExp p n + 1)) := by
  have hMn_pos := critCoeff_pos p (by linarith) hcStep0 hm0 n
  have hden : 0 < p * critExp p n + 1 := by
    nlinarith [critExp_nonneg p (by linarith) n]
  simp only [critCoeff]
  calc cStep * p ^ (-((n : ℝ) + 1)) * critCoeff p cStep m0 n ^ p
      ≤ (cKer * (p - 1) / 4) * p ^ (-((n : ℝ) + 1)) * critCoeff p cStep m0 n ^ p :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hstep (by positivity)) (by positivity)
    _ = (cKer * critCoeff p cStep m0 n ^ p / 4) * ((p - 1) * p ^ (-((n : ℝ) + 1))) := by ring
    _ ≤ (cKer * critCoeff p cStep m0 n ^ p / 4) * (p * critExp p n + 1)⁻¹ :=
        mul_le_mul_of_nonneg_left (critExp_step_bound hp n) (by positivity)
    _ = cKer * critCoeff p cStep m0 n ^ p / (4 * (p * critExp p n + 1)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
private def critSeries (p : ℝ) : ℝ := ∑' j : ℕ, (j : ℝ) / p ^ j
private lemma summable_critSeries {p : ℝ} (hp : 1 < p) :
    Summable fun j : ℕ ↦ (j : ℝ) / p ^ j := by
  have hnorm : ‖p⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]; exact inv_lt_one_of_one_lt₀ hp
  simpa [div_eq_mul_inv, inv_pow] using (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
private lemma log_critCoeff_eq {p cStep m0 : ℝ} (hp : 1 < p) (hc : 0 < cStep) (hm : 0 < m0)
    (n : ℕ) : Real.log (critCoeff p cStep m0 n) = (p ^ n - 1) / (p - 1) * Real.log cStep -
      p ^ n * (∑ j ∈ Finset.range n, ((j + 1 : ℝ) / p ^ (j + 1))) * Real.log p +
        p ^ n * Real.log m0 := by
  have hp1 : p - 1 ≠ 0 := by linarith
  induction n with
  | zero => simp [critCoeff]
  | succ n ih =>
    have hMn := critCoeff_pos p (by linarith) hc hm n
    simp only [critCoeff]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hc.ne' (by positivity),
      Real.log_rpow (by linarith : 0 < p) (-((n : ℝ) + 1)),
      Real.log_rpow hMn p, ih, Finset.sum_range_succ, pow_succ' p n]
    field_simp; ring
private lemma log_critCoeff_lower_bound {p cStep m0 : ℝ}
    (hp : 1 < p) (hc0 : 0 < cStep) (hc1 : cStep ≤ 1) (hm : 0 < m0) (n : ℕ) :
    p ^ n * (Real.log cStep / (p - 1) - critSeries p * Real.log p + Real.log m0) ≤
      Real.log (critCoeff p cStep m0 n) := by
  rw [log_critCoeff_eq hp hc0 hm n, mul_add, mul_sub]
  have hsum_le : ∑ j ∈ Finset.range n, ((j + 1 : ℝ) / p ^ (j + 1)) ≤ critSeries p := by
    rw [show ∑ j ∈ Finset.range n, ((j + 1 : ℝ) / p ^ (j + 1)) =
        ∑ k ∈ Finset.Ico 1 (n + 1), ((k : ℝ) / p ^ k) by
      rw [Finset.sum_Ico_eq_sum_range]; simp [add_comm], critSeries]
    exact (summable_critSeries hp).sum_le_tsum (Finset.Ico 1 (n + 1)) fun k _ ↦ by positivity
  have h1 : p ^ n * (Real.log cStep / (p - 1)) ≤ (p ^ n - 1) / (p - 1) * Real.log cStep := by
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonpos_right (by linarith) (Real.log_nonpos hc0.le hc1)) (by linarith)
  have h2 : p ^ n * (∑ j ∈ Finset.range n, ((j + 1 : ℝ) / p ^ (j + 1))) * Real.log p ≤
      p ^ n * (critSeries p * Real.log p) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      (Real.log_pos hp).le).trans_eq (by ring)
  linarith
private lemma blowup_contradiction_crit_at_zero {p a cStep Cg eps T L0 bound : ℝ}
    (hp : 1 < p) (hcStep0 : 0 < cStep) (hcStep1 : cStep ≤ 1)
    (hCg : 0 < Cg) (heps : 0 < eps) (hT_pos : 0 < T)
    (hL0_gt : Real.exp ((p - 1) * (-(Real.log cStep / (p - 1)) +
      critSeries p * Real.log p - Real.log Cg)) * eps ^ (-p * (p - 1)) < L0)
    (hiter0 : ∀ n : ℕ, critCoeff p cStep (Cg * eps ^ p) n *
      (1 + T) ^ (-(1 + a)) * L0 ^ (critExp p n) ≤ bound) : False := by
  have hM0_pos : 0 < Cg * eps ^ p := by positivity
  have hL0_pos : 0 < L0 :=
    (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos heps _)).trans hL0_gt
  let A0 : ℝ := -(Real.log cStep / (p - 1)) + critSeries p * Real.log p - Real.log Cg
  let K1 : ℝ := (p - 1)⁻¹ * Real.log L0 - A0 + p * Real.log eps
  have hK1_pos : 0 < K1 := by
    dsimp [K1]
    have hlogL0 : (p - 1) * A0 + (-p * (p - 1)) * Real.log eps < Real.log L0 := by
      rw [show (p - 1) * A0 + (-p * (p - 1)) * Real.log eps =
          Real.log (Real.exp ((p - 1) * A0) * eps ^ (-p * (p - 1))) by
        rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos heps _).ne',
          Real.log_exp, Real.log_rpow heps]]
      exact Real.log_lt_log (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos heps _)) hL0_gt
    have hp1 : 0 < p - 1 := by linarith
    have hmul := mul_lt_mul_of_pos_left hlogL0 (inv_pos.mpr hp1)
    have hlin : (p - 1)⁻¹ * ((p - 1) * A0 + (-p * (p - 1)) * Real.log eps) =
        A0 - p * Real.log eps := by
      field_simp [hp1.ne']; ring
    linarith
  let pref1 : ℝ := (1 + T) ^ (-(1 + a)) * L0 ^ (-(p - 1)⁻¹)
  have ht1 : Tendsto (fun n : ℕ ↦ p ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hp
  have ht2 : Tendsto (fun n : ℕ ↦ pref1 * Real.exp (p ^ n * K1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by dsimp [pref1]; positivity)
      (Real.tendsto_exp_atTop.comp (Filter.Tendsto.atTop_mul_const hK1_pos ht1))
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp ht2 (bound + 1)).exists
  have hMn_exp : Real.exp (p ^ n * (Real.log cStep / (p - 1) -
      critSeries p * Real.log p + Real.log (Cg * eps ^ p))) ≤
      critCoeff p cStep (Cg * eps ^ p) n :=
    (Real.exp_le_exp.mpr (log_critCoeff_lower_bound hp hcStep0 hcStep1 hM0_pos n)).trans_eq
      (Real.exp_log (critCoeff_pos p (by linarith) hcStep0 hM0_pos n))
  have hL0_pow : L0 ^ (critExp p n) =
      L0 ^ (-(p - 1)⁻¹) * Real.exp (p ^ n * ((p - 1)⁻¹ * Real.log L0)) := by
    have hp1 : p - 1 ≠ 0 := by linarith
    rw [critExp_eq hp n, Real.rpow_def_of_pos hL0_pos, Real.rpow_def_of_pos hL0_pos,
      ← Real.exp_add]; congr 1; field_simp; ring
  have hprod_eq : pref1 * Real.exp (p ^ n * K1) =
      Real.exp (p ^ n * (Real.log cStep / (p - 1) -
        critSeries p * Real.log p + Real.log (Cg * eps ^ p))) *
      (1 + T) ^ (-(1 + a)) * L0 ^ (critExp p n) := by
    dsimp [pref1, K1, A0]
    rw [hL0_pow, Real.log_mul hCg.ne' (by positivity), Real.log_rpow heps p,
      show p ^ n * ((p - 1)⁻¹ * Real.log L0 - (-(Real.log cStep / (p - 1)) +
        critSeries p * Real.log p - Real.log Cg) + p * Real.log eps) =
        p ^ n * (Real.log cStep / (p - 1) - critSeries p * Real.log p +
          (Real.log Cg + p * Real.log eps)) + p ^ n * ((p - 1)⁻¹ * Real.log L0) by ring,
      Real.exp_add]
    ring
  linarith [(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMn_exp
    (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hL0_pos.le _)).trans (hiter0 n),
    hprod_eq]
private lemma blowup_crit_case {p a b R : ℝ} (hp : 1 < p) (hR : 1 ≤ R) (hab : p * (1 + a) + b = 0)
    {g : ℝ → ℝ} (hg : Continuous g) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hg_pos : 0 < ∫ x in (-R)..R, g x) :
    ∃ eps2 C : ℝ, 0 < eps2 ∧ 0 < C ∧
      ∀ {eps T : ℝ}, 0 < eps → eps ≤ eps2 → 0 < T →
        Real.exp (C * eps ^ (-p * (p - 1))) ≤ T →
        ∀ {f : ℝ → ℝ}, ContDiff ℝ 1 f → tsupport f ⊆ Set.Icc (-R) R →
        ∀ {U : ℝ → ℝ → ℝ}, ¬ IsIntegralDerivSol p a b eps R T f g U := by
  let cKer : ℝ := 2 ^ (-|1 + a|) * 3 ^ (-|1 + b|); let Cg : ℝ := baseConstCg p a b R g
  have hcKer : 0 < cKer := by positivity
  have hCg : 0 < Cg := baseConstCg_pos hR hg_pos
  let cStep : ℝ := min 1 (cKer * (p - 1) / 4)
  have hcStep0 : 0 < cStep :=
    lt_min zero_lt_one (div_pos (mul_pos hcKer (by linarith)) (by norm_num))
  have hcStep1 : cStep ≤ 1 := min_le_left _ _
  let A0 : ℝ := -(Real.log cStep / (p - 1)) + critSeries p * Real.log p - Real.log Cg
  let C : ℝ := 2 * (Real.exp ((p - 1) * A0) + 1); have hC : 0 < C := by positivity
  have hlog4R2 : 0 < Real.log (4 * (1 + R) ^ 2) := Real.log_pos (by nlinarith)
  let eps2 : ℝ := (Real.log (4 * (1 + R) ^ 2) / C) ^ (-1 / (p * (p - 1)))
  refine ⟨eps2, C, by positivity, hC,
    fun {eps T} heps heps2 hT hlife {f} hf hf_supp {U} hU ↦ ?_⟩
  have hM0_pos : 0 < Cg * eps ^ p := by positivity
  have hiter : ∀ n : ℕ, ∀ {f' g' : ℝ → ℝ} {U' : ℝ → ℝ → ℝ}, ContDiff ℝ 1 f' → Continuous g' →
      tsupport f' ⊆ Set.Icc (-R) R → tsupport g' ⊆ Set.Icc (-R) R →
      (∫ z in (-R)..R, g' z = ∫ z in (-R)..R, g z) →
      IsIntegralDerivSol p a b eps R T f' g' U' → ∀ {x t : ℝ}, inConeD R T x t →
        critCoeff p cStep (Cg * eps ^ p) n * (1 + t - |x|) ^ (-(1 + a)) *
          (Real.log ((1 + t - |x|) / (1 + R))) ^ (critExp p n) ≤ U' x t := by
    intro n; induction n with
    | zero =>
      intro f' g' U' hf' hg' hfs' hgs' hgi' hU' x t hD
      simpa [critCoeff, critExp] using base_lower_bound_of_eq_int hp hR heps hf' hg'
        hfs' hgs' hgi' hg_pos hU' hD
    | succ n ih =>
      intro f' g' U' hf' hg' hfs' hgs' hgi' hU' x t hD
      have hMn_pos := critCoeff_pos p (by linarith) hcStep0 hM0_pos n
      have han_nonneg := critExp_nonneg p (by linarith) n
      have hcoeff_step := critCoeff_step_le hp hcStep0 hM0_pos hcKer (min_le_right _ _) n
      refine symmetrize_cone_bound hf' hg' hfs' hgs' hU'
        (fun x t ↦ critCoeff p cStep (Cg * eps ^ p) (n + 1) * (1 + t - |x|) ^ (-(1 + a)) *
          (Real.log ((1 + t - |x|) / (1 + R))) ^ (critExp p (n + 1))) (fun x t ↦ by simp)
        (fun {f'' g'' U''} hf'' hg'' hfs'' hgs'' hgi'' hU'' {x t} hx hD' ↦ ?_) hD
      have htx' : R ≤ t - x := by simpa [abs_of_nonneg hx] using hD'.2
      have hlog0 : 0 ≤ Real.log ((1 + t - x) / (1 + R)) :=
        Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
      have hstep := backward_ray_crit_step hp hR hab hf'' hg'' hfs'' hgs'' hU''
        hMn_pos.le han_nonneg hx hD' (fun y s hDy ↦
          ih hf'' hg'' hfs'' hgs'' (hgi''.trans hgi') hU'' hDy)
      rw [abs_of_nonneg hx, show critExp p (n + 1) = p * critExp p n + 1 by rfl]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff_step
        (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hlog0 _)).trans hstep
  have hlog4R2_le : Real.log (4 * (1 + R) ^ 2) ≤ C * eps ^ (-p * (p - 1)) := by
    have hq_pos : 0 < p * (p - 1) := by nlinarith
    have h2 := Real.rpow_le_rpow_of_nonpos heps heps2 (by linarith : -p * (p - 1) ≤ 0)
    rw [← Real.rpow_mul (div_nonneg hlog4R2.le hC.le),
      show -1 / (p * (p - 1)) * (-p * (p - 1)) = 1 by field_simp [hq_pos.ne'],
      Real.rpow_one] at h2
    linarith [(div_le_iff₀ hC).mp h2,
      show eps ^ (-p * (p - 1)) * C = C * eps ^ (-p * (p - 1)) by ring]
  have hT_ge : 4 * (1 + R) ^ 2 ≤ T :=
    (Real.exp_log (by positivity)).symm.trans_le ((Real.exp_le_exp.mpr hlog4R2_le).trans hlife)
  have hD0 : inConeD R T 0 T := ⟨⟨hT.le, le_rfl⟩, by rw [abs_zero, sub_zero]; nlinarith⟩
  let L0 : ℝ := Real.log ((1 + T) / (1 + R))
  have hlog_T_zero : 2⁻¹ * (C * eps ^ (-p * (p - 1))) ≤ L0 := by
    dsimp [L0]
    have hmul := mul_le_mul_of_nonneg_left hT_ge hT.le
    have hsq : T ≤ ((1 + T) / (1 + R)) ^ 2 := by
      rw [div_pow]; refine (le_div_iff₀ (by positivity)).mpr ?_; nlinarith [sq_nonneg T]
    linarith [(Real.le_log_iff_exp_le hT).mpr hlife,
      (Real.log_le_log hT hsq).trans_eq (by rw [Real.log_pow])]
  have hL0_gt : Real.exp ((p - 1) * A0) * eps ^ (-p * (p - 1)) < L0 :=
    ((mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)).trans_eq
      (show (Real.exp ((p - 1) * A0) + 1) * eps ^ (-p * (p - 1)) =
        2⁻¹ * (C * eps ^ (-p * (p - 1))) by dsimp [C]; ring)).trans_le hlog_T_zero
  exact blowup_contradiction_crit_at_zero hp hcStep0 hcStep1 hCg heps hT hL0_gt
    (bound := |U 0 T|) fun n ↦ by
      simpa [L0] using (hiter n hf hg hf_supp hg_supp rfl hU hD0).trans (le_abs_self (U 0 T))
private lemma blowup_subcrit_case {p a b R : ℝ} (hp : 1 < p) (hR : 1 ≤ R)
    (hγ : 0 < -p * (1 + a) - b) {g : ℝ → ℝ} (hg : Continuous g)
    (hg_supp : tsupport g ⊆ Set.Icc (-R) R) (hg_pos : 0 < ∫ x in (-R)..R, g x) :
    ∃ eps2 C : ℝ, 0 < eps2 ∧ 0 < C ∧
      ∀ {eps T : ℝ}, 0 < eps → eps ≤ eps2 → 0 < T →
        C * eps ^ (-p * (p - 1) / (-p * (1 + a) - b)) ≤ T →
        ∀ {f : ℝ → ℝ}, ContDiff ℝ 1 f → tsupport f ⊆ Set.Icc (-R) R →
        ∀ {U : ℝ → ℝ → ℝ}, ¬ IsIntegralDerivSol p a b eps R T f g U := by
  let γ : ℝ := -p * (1 + a) - b; let cKer : ℝ := 2 ^ (-|1 + a|) * 3 ^ (-|1 + b|)
  let cShift : ℝ := min 1 (2 ^ (-p * (1 + a))); let cFrac : ℝ := min (2⁻¹) (1 - (3 * 4⁻¹ : ℝ) ^ γ)
  let Cg : ℝ := baseConstCg p a b R g; have hcKer : 0 < cKer := by positivity
  have hcShift : 0 < cShift := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
  have hcFrac : 0 < cFrac :=
    lt_min (by norm_num) (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hγ))
  have hCg : 0 < Cg := baseConstCg_pos hR hg_pos; let d : ℝ := p + 1
  have hd_pos : 0 < d := by dsimp [d]; linarith
  let Bsub : ℝ := 2 * max ((2 : ℝ) ^ (1 / γ)) 4 * (1 + R); let Bpow : ℝ := Bsub ^ γ
  have hBpow_gt1 : 1 < Bpow := Real.one_lt_rpow
    (by have := le_max_right ((2 : ℝ) ^ (1 / γ)) 4; dsimp [Bsub]; nlinarith) hγ
  let cBase : ℝ := cKer ^ (p + 1) * (p - 1) ^ (p + 1) * (cShift * cFrac) / (8 * γ) ^ (p + 1)
  let cStep : ℝ := min 1 (min cBase (Bpow ^ (-d)))
  have hcStep0 : 0 < cStep :=
    lt_min zero_lt_one (lt_min (div_pos (by positivity) (by positivity)) (by positivity))
  have hcStep1 : cStep ≤ 1 := min_le_left _ _
  let A0 : ℝ := -(Real.log cStep / (p ^ 2 - 1)) + 2 * (p + 1) * geomArithSeries p * Real.log p -
    Real.log Cg
  let C : ℝ := 8 * Real.exp ((p - 1) / γ * A0) + 1; have hC : 0 < C := by positivity
  let eps2 : ℝ := min (Cg ^ (-1 / p)) ((64 * (1 + R) ^ 2 / C) ^ (-γ / (p * (p - 1))))
  refine ⟨eps2, C, lt_min (by positivity) (by positivity), hC,
    fun {eps T} heps heps2 hT hlife {f} hf hf_supp {U} hU ↦ ?_⟩
  have heps_Cg : Cg * eps ^ p ≤ 1 :=
    mul_rpow_le_one_of_le_neg_inv (by linarith) hCg heps (heps2.trans (min_le_left _ _))
  have hM0_pos : 0 < Cg * eps ^ p := by positivity
  have hiter : ∀ n : ℕ, ∀ {f' g' : ℝ → ℝ} {U' : ℝ → ℝ → ℝ}, ContDiff ℝ 1 f' → Continuous g' →
      tsupport f' ⊆ Set.Icc (-R) R → tsupport g' ⊆ Set.Icc (-R) R →
      (∫ z in (-R)..R, g' z = ∫ z in (-R)..R, g z) →
      IsIntegralDerivSol p a b eps R T f' g' U' → ∀ {x t : ℝ}, inConeD R T x t →
        iterCoeff p cStep (Cg * eps ^ p) n * (1 + t - |x|) ^ (-(1 + a)) *
          ((1 + t - |x|) ^ γ) ^ (iterExp p d n) ≤ U' x t := by
    intro n; induction n with
    | zero =>
      intro f' g' U' hf' hg' hfs' hgs' hgi' hU' x t hD
      simpa [iterCoeff, iterExp] using base_lower_bound_of_eq_int hp hR heps hf' hg'
        hfs' hgs' hgi' hg_pos hU' hD
    | succ n ih =>
      intro f' g' U' hf' hg' hfs' hgs' hgi' hU' x t hD
      have hMn_pos := iterCoeff_pos p (by linarith) hcStep0 hM0_pos n
      have han_nonneg := iterExp_nonneg p hd_pos.le n
      refine symmetrize_cone_bound hf' hg' hfs' hgs' hU'
        (fun x t ↦ iterCoeff p cStep (Cg * eps ^ p) (n + 1) * (1 + t - |x|) ^ (-(1 + a)) *
          ((1 + t - |x|) ^ γ) ^ (iterExp p d (n + 1))) (fun x t ↦ by simp)
        (fun {f'' g'' U''} hf'' hg'' hfs'' hgs'' hgi'' hU'' {x t} hx hD' ↦ ?_) hD
      rcases le_total (1 + t - |x|) Bsub with hsmall | hlarge
      · have htx_pos : 0 ≤ 1 + t - |x| := by linarith [hD'.2, abs_nonneg x, hR]
        have hpow_le : ((1 + t - |x|) ^ γ) ^ (iterExp p d (n + 1)) ≤ Bpow ^ (iterExp p d (n + 1)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg htx_pos γ) (Real.rpow_le_rpow htx_pos hsmall hγ.le)
            (iterExp_nonneg p hd_pos.le (n + 1))
        have hcB : cStep * Bpow ^ d ≤ 1 :=
          (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
            (Real.rpow_nonneg (zero_le_one.trans hBpow_gt1.le) d)).trans_eq
            (by rw [← Real.rpow_add (zero_lt_one.trans hBpow_gt1), neg_add_cancel, Real.rpow_zero])
        have hcoeff_le := iterCoeff_mul_rpow_le_of_le_one hp hcStep0.le hM0_pos.le heps_Cg
          hBpow_gt1.le hcB (n + 1)
        exact (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le
          (iterCoeff_nonneg p (by linarith) hcStep0.le hM0_pos.le (n + 1)))
          (Real.rpow_nonneg htx_pos (-(1 + a)))).trans_eq' (by ring)).trans
          (mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg htx_pos (-(1 + a))))).trans
          (base_lower_bound_of_eq_int hp hR heps hf'' hg'' hfs'' hgs'' (hgi''.trans hgi')
            hg_pos hU'' hD')
      · rw [abs_of_nonneg hx] at hlarge ⊢
        have htx' : R ≤ t - x := by simpa [abs_of_nonneg hx] using hD'.2
        have hcoeff_step := iterCoeff_succ_le_double_step hp hd_pos le_rfl hcStep0 hM0_pos
          hcKer (mul_pos hcShift hcFrac) (c1 := 8 * γ) (c2 := 4 * γ) (by positivity)
          (by positivity) (by linarith) ((min_le_right _ _).trans (min_le_left _ _)) n
        rw [← mul_assoc cKer cShift cFrac] at hcoeff_step
        set N1 : ℝ :=
          cKer * iterCoeff p cStep (Cg * eps ^ p) n ^ p / (8 * γ * (p * iterExp p d n + 1))
        have hN1 : 0 ≤ N1 := div_nonneg (mul_nonneg hcKer.le (Real.rpow_nonneg hMn_pos.le _))
          (mul_nonneg (mul_nonneg (by norm_num) hγ.le) (by nlinarith))
        have hstep1_cond : ∀ y s : ℝ, inConeD R T y s →
            (2 : ℝ) ^ (1 / (-p * (1 + a) - b)) * (1 + R) ≤ 1 + s - |y| → N1 *
              (1 + s + |y|) ^ (-(1 + a)) *
              ((1 + s - |y|) ^ (-p * (1 + a) - b)) ^ (p * iterExp p d n + 1) ≤ U'' y s := by
          intro y s hDy hyl
          have hall : (if (2 : ℝ) ^ (1 / γ) * (1 + R) ≤ 1 + s - |y| then N1 *
              (1 + s + |y|) ^ (-(1 + a)) *
              ((1 + s - |y|) ^ γ) ^ (p * iterExp p d n + 1) else 0) ≤ U'' y s := by
            refine symmetrize_cone_bound hf'' hg'' hfs'' hgs'' hU''
              (fun y s ↦ if (2 : ℝ) ^ (1 / γ) * (1 + R) ≤ 1 + s - |y| then N1 *
                (1 + s + |y|) ^ (-(1 + a)) *
                ((1 + s - |y|) ^ γ) ^ (p * iterExp p d n + 1) else 0)
              (fun y s ↦ by simp) (fun {f3 g3 U3} hf3 hg3 hfs3 hgs3 hgi3 hU3 {y s} hy hD3 ↦ ?_) hDy
            rw [abs_of_nonneg hy]; split_ifs with hyl'
            · exact outer_ray_subcrit_step hp hR hγ hf3 hg3 hfs3 hgs3 hU3 hMn_pos.le han_nonneg
                (fun {y' s'} hDy' ↦ ih hf3 hg3 hfs3 hgs3 (hgi3.trans (hgi''.trans hgi')) hU3 hDy')
                hy hD3 hyl'
            · exact isIntegralDerivSol_nonneg_of_inConeD hf3 hg3 hfs3 hgs3 hU3 hD3
          dsimp [γ] at hall; split_ifs at hall; exact hall
        have hinner := inner_ray_subcrit_step_nonneg hp hR hγ hf'' hg'' hfs'' hgs'' hU''
          (N := N1) (β := p * iterExp p d n + 1) hN1 (by positivity) hstep1_cond hx hD'
          (by dsimp [Bsub, γ] at hlarge; linarith)
        rw [show iterExp p d (n + 1) = p * (p * iterExp p d n + 1) + 1 by
          simp only [iterExp, d]; ring]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff_step
          (Real.rpow_nonneg (by linarith) _))
          (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _)).trans hinner
  have h64R2_le : 64 * (1 + R) ^ 2 ≤ C * eps ^ (-p * (p - 1) / γ) := by
    have h2 := Real.rpow_le_rpow_of_nonpos heps (heps2.trans (min_le_right _ _))
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith : -p * (p - 1) ≤ 0) hγ.le)
    rw [← Real.rpow_mul (div_nonneg (by positivity) hC.le),
      show -γ / (p * (p - 1)) * (-p * (p - 1) / γ) = 1 by
        field_simp [hγ.ne', show p * (p - 1) ≠ 0 by nlinarith]; exact div_self hγ.ne',
      Real.rpow_one] at h2
    linarith [(div_le_iff₀ hC).mp h2,
      show eps ^ (-p * (p - 1) / γ) * C = C * eps ^ (-p * (p - 1) / γ) by ring]
  have hT_ge : 64 * (1 + R) ^ 2 ≤ T := h64R2_le.trans hlife
  obtain ⟨hD0, _⟩ := inConeD_seven_eighths_of_sixty_four_sq hR hT_ge
  let L0 : ℝ := (1 + T - |7 * T / 8|) ^ γ
  have hL0_ge : (8⁻¹ * C) ^ γ * eps ^ (-p * (p - 1)) ≤ L0 := by
    have hpow := Real.rpow_le_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg heps.le _))
      (show 8⁻¹ * C * eps ^ (-p * (p - 1) / γ) ≤ 1 + T - |7 * T / 8| by
        rw [abs_of_pos (by linarith)]; linarith) hγ.le
    rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg heps.le _),
      ← Real.rpow_mul heps.le (-p * (p - 1) / γ) γ, div_mul_cancel₀ _ hγ.ne'] at hpow
  have hC_gt : (p - 1) * A0 < Real.log ((8⁻¹ * C) ^ γ) := by
    rw [Real.log_rpow (by positivity),
      show (p - 1) * A0 = γ * ((p - 1) / γ * A0) by rw [← mul_assoc, mul_div_cancel₀ _ hγ.ne']]
    have hlogC : (p - 1) / γ * A0 < Real.log (8⁻¹ * C) := by
      rw [← Real.log_exp ((p - 1) / γ * A0)]
      exact Real.log_lt_log (Real.exp_pos _) (by dsimp [C]; linarith)
    exact mul_lt_mul_of_pos_left hlogC hγ
  have hL0_gt : Real.exp ((p - 1) * A0) * eps ^ (-p * (p - 1)) < L0 :=
    (mul_lt_mul_of_pos_right ((Real.lt_log_iff_exp_lt (by positivity)).mp hC_gt)
      (by positivity)).trans_le hL0_ge
  have hdq : d / (p ^ 2 - 1) * ((p * (p - 1)) / p) = 1 := by
    have hp2 : p ^ 2 - 1 ≠ 0 := by nlinarith
    have hp1 : p - 1 ≠ 0 := by linarith
    dsimp [d]; rw [show p ^ 2 - 1 = (p - 1) * (p + 1) by ring]; field_simp
  exact blowup_contradiction_at_seven_eighths hp hR hdq (by nlinarith) hcStep0 hcStep1 hCg heps
    hT_ge (by simpa [show p * (p - 1) / p = p - 1 by field_simp [show p ≠ 0 by linarith]] using
      hL0_gt)
    fun n ↦ (hiter n hf hg hf_supp hg_supp rfl hU hD0).trans (le_abs_self (U (7 * T / 8) T))
/-- Finite-time blowup in the critical and subcritical regimes `p * (1 + a) + b ≤ 0` for general
`C¹` initial displacement `f` and continuous initial velocity `g` supported in `[-R, R]` with
positive velocity integral `0 < ∫ x in (-R)..R, g x`, with constants `eps2, C` independent of `f`.
-/
theorem blowup_of_subcritical_general {p a b R : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hab : p * (1 + a) + b ≤ 0) {g : ℝ → ℝ}
    (hg : Continuous g) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hg_pos : 0 < ∫ x in (-R)..R, g x) :
    ∃ eps2 C : ℝ, 0 < eps2 ∧ 0 < C ∧
      ∀ {eps T : ℝ}, 0 < eps → eps ≤ eps2 → 0 < T →
        (if p * (1 + a) + b = 0 then Real.exp (C * eps ^ (-p * (p - 1))) ≤ T
         else C * eps ^ (-p * (p - 1) / (-p * (1 + a) - b)) ≤ T) →
        ∀ {f : ℝ → ℝ}, ContDiff ℝ 1 f → tsupport f ⊆ Set.Icc (-R) R →
        ∀ {U : ℝ → ℝ → ℝ}, ¬ IsIntegralDerivSol p a b eps R T f g U := by
  by_cases hcrit : p * (1 + a) + b = 0
  · obtain ⟨eps2, C, heps2, hC, hmain⟩ := blowup_crit_case hp hR hcrit hg hg_supp hg_pos
    exact ⟨eps2, C, heps2, hC, fun {eps T} h1 h2 hT hlife {f} hf hf_supp {U} ↦
      hmain h1 h2 hT (by simpa [hcrit] using hlife) hf hf_supp⟩
  · obtain ⟨eps2, C, heps2, hC, hmain⟩ := blowup_subcrit_case hp hR
      (lt_of_le_of_ne (a := (0 : ℝ)) (b := -p * (1 + a) - b) (by linarith)
        (fun h ↦ hcrit (by linarith))) hg hg_supp hg_pos
    exact ⟨eps2, C, heps2, hC, fun {eps T} h1 h2 hT hlife {f} hf hf_supp {U} ↦
      hmain h1 h2 hT (by simpa [hcrit] using hlife) hf hf_supp⟩
/-- Finite-time blowup in the critical and subcritical regimes `p * (1 + a) + b ≤ 0` for zero
initial displacement `f = 0` and compactly supported continuous initial velocity `g` with
`0 < ∫ x : ℝ, g x` (`Proposition 5.2` of `arXiv:2211.12295v2`). -/
theorem blowup_of_subcritical_zero_disp {p a b R : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hab : p * (1 + a) + b ≤ 0) {f g : ℝ → ℝ} (hf0 : f = 0)
    (hg : Continuous g) (hg_supp : tsupport g ⊆ Set.Icc (-R) R) (hg_pos : 0 < ∫ x : ℝ, g x) :
    ∃ eps2 C : ℝ, 0 < eps2 ∧ 0 < C ∧
      ∀ {eps T : ℝ}, 0 < eps → eps ≤ eps2 → 0 < T →
        (if p * (1 + a) + b = 0 then Real.exp (C * eps ^ (-p * (p - 1))) ≤ T
         else C * eps ^ (-p * (p - 1) / (-p * (1 + a) - b)) ≤ T) →
        ∀ {U : ℝ → ℝ → ℝ}, ¬ IsIntegralDerivSol p a b eps R T f g U := by
  subst hf0
  have hg_eq : ∫ x in (-R)..R, g x = ∫ x : ℝ, g x := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      Function.notMem_support.mp fun hmem ↦ hx (hg_supp (subset_tsupport g hmem))
  obtain ⟨eps2, C, heps2, hC, hmain⟩ :=
    blowup_of_subcritical_general hp hR hab hg hg_supp (hg_eq ▸ hg_pos)
  exact ⟨eps2, C, heps2, hC, fun h1 h2 hT hlife ↦
    hmain h1 h2 hT hlife (contDiff_const (c := (0 : ℝ))) (by simp)⟩
end BlowupLifespan
end Papers.arxiv_2211_12295
