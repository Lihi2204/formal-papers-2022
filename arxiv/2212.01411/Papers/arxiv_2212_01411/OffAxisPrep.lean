module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/


public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.BacklundZeroCount
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Off-Axis Riemann Zeta Preparative Bounds

This module establishes integrability of `log ‖ζ(σ + it)‖`, gamma/polynomial vertical-segment
bounds, and Hadamard zero-sum estimates used to prove Lemma 1 of
`arXiv:2212.01411`.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set
open scoped Interval

namespace Papers.arxiv_2212_01411

namespace RiemannZeta

open _root_.RiemannZeta

/-! ### Section 1: Interval integrability of `t ↦ log ‖ζ(σ + it)‖` -/

/-- For all `2 ≤ a ≤ b` and `1 / 2 ≤ σ`, the function
`t ↦ Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖` is interval integrable on `[a, b]`. -/
theorem intervalIntegrable_log_norm_riemannZeta {a b σ : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (_hσ : (1 / 2 : ℝ) ≤ σ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume a b := by
  have hmer : MeromorphicOn (fun t : ℝ ↦ riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) [[a, b]] := by
    intro t ht; rw [uIcc_of_le hab] at ht
    have hne1 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h ↦ by
      have him := congrArg Complex.im h; simp at him; linarith [ht.1]
    have hζ_an : AnalyticAt ℝ riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) :=
      (((DifferentiableOn.analyticOnNhd
        (fun _ hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt)
        isOpen_ne) _ hne1).restrictScalars (𝕜 := ℝ))
    have hline_an : AnalyticAt ℝ (fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * Complex.I) t :=
      analyticAt_const.add ((Complex.ofRealCLM.analyticAt t).mul analyticAt_const)
    exact (AnalyticAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * Complex.I)
      hζ_an hline_an).meromorphicAt
  exact hmer.intervalIntegrable_log_norm

/-! ### Section 2: Elementary horizontal-variation and log-ratio bounds -/

lemma hasDerivAt_log_norm_of_holo {f : ℂ → ℂ} {u t : ℝ}
    (hf : DifferentiableAt ℂ f ((u : ℂ) + (t : ℂ) * I))
    (hne : f ((u : ℂ) + (t : ℂ) * I) ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log ‖f ((x : ℂ) + (t : ℂ) * I)‖)
      (logDeriv f ((u : ℂ) + (t : ℂ) * I)).re u := by
  set z : ℂ := (u : ℂ) + (t : ℂ) * I with hz_def
  have hcomp : HasDerivAt (fun x : ℝ ↦ f ((x : ℂ) + (t : ℂ) * I)) (deriv f z) u := by
    have h1 : HasDerivAt (f ∘ fun w : ℂ ↦ w + (t : ℂ) * I) (deriv f z * 1) (u : ℂ) :=
      hf.hasDerivAt.comp (u : ℂ) ((hasDerivAt_id (u : ℂ)).add_const ((t : ℂ) * I))
    rw [mul_one] at h1; exact h1.comp_ofReal
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hcomp
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hcomp
  have hnsq_d : HasDerivAt (fun x : ℝ ↦ Complex.normSq (f ((x : ℂ) + (t : ℂ) * I)))
      (2 * ((f z).re * (deriv f z).re + (f z).im * (deriv f z).im)) u := by
    have h1 := (hre.mul hre).add (him.mul him)
    have h2 : (fun x : ℝ ↦ Complex.normSq (f ((x : ℂ) + (t : ℂ) * I))) =
        fun x : ℝ ↦ (f ((x : ℂ) + (t : ℂ) * I)).re * (f ((x : ℂ) + (t : ℂ) * I)).re +
          (f ((x : ℂ) + (t : ℂ) * I)).im * (f ((x : ℂ) + (t : ℂ) * I)).im :=
      funext fun x ↦ Complex.normSq_apply _
    rw [h2]; refine h1.congr_deriv ?_
    change (deriv f z).re * (f ((u : ℂ) + (t : ℂ) * I)).re +
        (f ((u : ℂ) + (t : ℂ) * I)).re * (deriv f z).re +
      ((deriv f z).im * (f ((u : ℂ) + (t : ℂ) * I)).im +
        (f ((u : ℂ) + (t : ℂ) * I)).im * (deriv f z).im) = _
    rw [← hz_def]; ring
  have hnsq_pos : 0 < Complex.normSq (f z) := Complex.normSq_pos.mpr hne
  have hlog_eq : (fun x : ℝ ↦ Real.log ‖f ((x : ℂ) + (t : ℂ) * I)‖) =
      fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (Complex.normSq (f ((x : ℂ) + (t : ℂ) * I))) :=
    funext fun x ↦ by rw [Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _)]; ring
  rw [hlog_eq]
  refine ((hnsq_d.log hnsq_pos.ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [logDeriv_apply, Complex.div_re, ← hz_def]; field_simp [hnsq_pos.ne']

lemma abs_log_norm_poly_sub_le {σ t : ℝ} (hσlo : (1 / 2 : ℝ) ≤ σ) (ht : 2 ≤ t) :
    |Real.log ‖((σ : ℂ) + (t : ℂ) * I) * (((σ : ℂ) + (t : ℂ) * I) - 1)‖ -
     Real.log ‖((1 / 2 : ℂ) + (t : ℂ) * I) * (((1 / 2 : ℂ) + (t : ℂ) * I) - 1)‖| ≤
      2 * (σ - 1 / 2) := by
  let g : ℂ → ℂ := fun z ↦ z * (z - 1)
  have hne0 (u : ℝ) : (u : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp at him; linarith
  have hne1 (u : ℝ) : (u : ℂ) + (t : ℂ) * I - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have him := congrArg Complex.im h; simp at him; linarith
  have hlogd (u : ℝ) : logDeriv g ((u : ℂ) + (t : ℂ) * I) =
      ((u : ℂ) + (t : ℂ) * I)⁻¹ + (((u : ℂ) + (t : ℂ) * I) - 1)⁻¹ := by
    dsimp [g]
    rw [logDeriv_fun_mul (f := fun z : ℂ ↦ z) (g := fun z : ℂ ↦ z - 1) _ (hne0 u) (hne1 u)
      differentiableAt_id (differentiableAt_id.sub (differentiableAt_const 1))]
    simp [logDeriv_apply]
  have hbound (u : ℝ) (_ : u ∈ Set.Icc (1 / 2 : ℝ) σ) :
      |(logDeriv g ((u : ℂ) + (t : ℂ) * I)).re| ≤ 2 := by
    rw [hlogd u, add_re]
    have him0 : 1 ≤ ‖(u : ℂ) + (t : ℂ) * I‖ := by
      have := Complex.abs_im_le_norm ((u : ℂ) + (t : ℂ) * I)
      simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
        zero_add] at this
      rw [abs_of_pos (by linarith)] at this; linarith
    have him1 : 1 ≤ ‖(u : ℂ) + (t : ℂ) * I - 1‖ := by
      have := Complex.abs_im_le_norm ((u : ℂ) + (t : ℂ) * I - 1)
      simp only [sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
        zero_add, one_im, sub_zero] at this
      rw [abs_of_pos (by linarith)] at this; linarith
    have h1 : |(((u : ℂ) + (t : ℂ) * I)⁻¹).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (by rw [norm_inv]; exact inv_le_one_of_one_le₀ him0)
    have h2 : |((((u : ℂ) + (t : ℂ) * I) - 1)⁻¹).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (by rw [norm_inv]; exact inv_le_one_of_one_le₀ him1)
    exact (abs_add_le _ _).trans (by linarith)
  have hcont : ContinuousOn (fun u : ℝ ↦ (logDeriv g ((u : ℂ) + (t : ℂ) * I)).re)
      (Set.Icc (1 / 2 : ℝ) σ) := by
    rw [show (fun u : ℝ ↦ (logDeriv g ((u : ℂ) + (t : ℂ) * I)).re) =
        fun u : ℝ ↦ (((u : ℂ) + (t : ℂ) * I)⁻¹ + (((u : ℂ) + (t : ℂ) * I) - 1)⁻¹).re from
      funext fun u ↦ congrArg Complex.re (hlogd u)]
    refine Complex.continuous_re.continuousOn.comp (ContinuousOn.add ?_ ?_) (Set.mapsTo_univ _ _)
    · exact (continuous_ofReal.add continuous_const).continuousOn.inv₀ fun u _ ↦ hne0 u
    · exact ((continuous_ofReal.add continuous_const).sub continuous_const).continuousOn.inv₀
        fun u _ ↦ hne1 u
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_log_norm_of_holo
      (differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1)))
      (mul_ne_zero (hne0 u) (hne1 u)))
    (hcont.intervalIntegrable_of_Icc hσlo)
  change ∫ (y : ℝ) in 1 / 2..σ, (logDeriv g ((y : ℂ) + (t : ℂ) * I)).re =
      Real.log ‖g ((σ : ℂ) + (t : ℂ) * I)‖ -
        Real.log ‖g (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ at hftc
  rw [show (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = (1 / 2 : ℂ) + (t : ℂ) * I by push_cast; rfl] at hftc
  dsimp only [g] at hftc; rw [← hftc]
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2)
    (a := (1 / 2 : ℝ)) (b := σ)
    (f := fun u : ℝ ↦ (logDeriv g ((u : ℂ) + (t : ℂ) * I)).re)
    fun u hu ↦ by
      rw [uIoc_of_le hσlo] at hu
      simpa [Real.norm_eq_abs] using hbound u (Set.Ioc_subset_Icc_self hu)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hσlo)] at hint_le; linarith

lemma abs_log_norm_Gammaℝ_sub_le {T σ t : ℝ} (hT : 2 ≤ T) (hσlo : (1 / 2 : ℝ) ≤ σ)
    (hσhi : σ ≤ 2) (htlo : 2 ≤ t) (hthi : t ≤ 2 * T) :
    |Real.log ‖Gammaℝ ((σ : ℂ) + (t : ℂ) * I)‖ -
     Real.log ‖Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I)‖| ≤
      8 * (σ - 1 / 2) * Real.log T := by
  have hG_diff (u : ℝ) : DifferentiableAt ℂ Gammaℝ ((u : ℂ) + (t : ℂ) * I) := by
    have hnp : ∀ n : ℕ, ((u : ℂ) + (t : ℂ) * I) / 2 ≠ -(n : ℂ) := fun n hn ↦ by
      have him := congrArg Complex.im hn; simp at him; linarith
    rw [show Gammaℝ = fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2) from
      funext Gammaℝ_def]
    have hp := (((hasDerivAt_id' ((u : ℂ) + (t : ℂ) * I)).neg.div_const 2).const_cpow
      (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt
    exact hp.mul ((differentiableAt_Gamma _ hnp).comp ((u : ℂ) + (t : ℂ) * I)
      (differentiableAt_id.div_const 2))
  have hnp_u (u : ℝ) : ∀ n : ℕ, (u : ℂ) + (t : ℂ) * I ≠ -(2 * n) := fun n hn ↦ by
    have him := congrArg Complex.im hn; simp at him; linarith
  have hlogG (u : ℝ) :
      (logDeriv Gammaℝ ((u : ℂ) + (t : ℂ) * I)).re =
        -Real.log Real.pi / 2 + (Complex.digamma (((u : ℂ) + (t : ℂ) * I) / 2)).re / 2 := by
    rw [Complex.logDeriv_Gammaℝ (hnp_u u)]; simp only [sub_re, div_ofNat_re, ofReal_re]; ring
  have hlogT_ge : (1 / 2 : ℝ) ≤ Real.log T := by
    have h2 : Real.exp (1 / 2 : ℝ) ≤ T := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos _) h2
  have hdig_bd (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) σ) :
      |(logDeriv Gammaℝ ((u : ℂ) + (t : ℂ) * I)).re| ≤ 8 * Real.log T := by
    set w : ℂ := ((u : ℂ) + (t : ℂ) * I) / 2 with hw_def
    have hw_re : 0 < w.re := by simp [hw_def]; linarith [hu.1]
    have hw_im : w.im = t / 2 := by simp [hw_def]
    have hw_norm_lo : 1 ≤ ‖w‖ := by
      have := Complex.abs_im_le_norm w; rw [hw_im, abs_of_pos (by linarith)] at this; linarith
    have hw_norm_hi : ‖w‖ ≤ 2 * T := by
      have h1 := Complex.norm_le_abs_re_add_abs_im w
      have hre_eq : w.re = u / 2 := by simp [hw_def]
      rw [hre_eq, hw_im, abs_of_pos (by linarith [hu.1]), abs_of_pos (by linarith)] at h1
      linarith [hu.2]
    have hdig := Complex.norm_digamma_sub_log_le_of_abs_arg_le (s := w) (δ := Real.pi / 2)
      (by positivity) (by linarith [Real.pi_pos])
      (by rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
          exact Complex.abs_arg_le_pi_div_two_iff.mpr hw_re.le)
    rw [Real.cos_pi_div_two, sub_zero, one_pow, div_one] at hdig
    have hdig_re : |(Complex.digamma w).re - Real.log ‖w‖| ≤ 5 := by
      have h1 := Complex.abs_re_le_norm (Complex.digamma w - Complex.log w)
      rw [sub_re, Complex.log_re] at h1
      exact h1.trans (hdig.trans (by rw [div_le_iff₀ (by linarith)]; linarith))
    have hlog2T : Real.log (2 * T) ≤ 2 * Real.log T := by
      rw [Real.log_mul two_ne_zero (by linarith)]; linarith [Real.log_le_log zero_lt_two hT]
    have hlogpi : 0 ≤ Real.log Real.pi ∧ Real.log Real.pi ≤ 2 := by
      refine ⟨Real.log_nonneg (by linarith [Real.pi_gt_three]), ?_⟩
      have hpi_le : Real.pi ≤ Real.exp 2 := by
        have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.pi_lt_four]
      calc Real.log Real.pi ≤ Real.log (Real.exp 2) := Real.log_le_log Real.pi_pos hpi_le
        _ = 2 := Real.log_exp 2
    rw [hlogG u, ← hw_def]
    have hdig_abs : |(Complex.digamma w).re| ≤ 5 + 2 * Real.log T := by
      have htri := abs_le.mp hdig_re; rw [abs_le]
      have hlogw_lo := Real.log_nonneg hw_norm_lo
      have hlogw_hi := Real.log_le_log (by linarith) hw_norm_hi
      constructor <;> linarith
    have htri := abs_add_le (-Real.log Real.pi / 2) ((Complex.digamma w).re / 2)
    rw [abs_div, abs_neg, abs_two, abs_of_nonneg hlogpi.1, abs_div, abs_two] at htri
    linarith [hdig_abs, hlogpi.2, hlogT_ge]
  have hcont : ContinuousOn (fun u : ℝ ↦ (logDeriv Gammaℝ ((u : ℂ) + (t : ℂ) * I)).re)
      (Set.Icc (1 / 2 : ℝ) σ) := by
    have hdig_cont : ContinuousOn Complex.digamma {z : ℂ | z ∈ slitPlane} :=
      TauCeti.analyticOnNhd_logGamma.deriv.continuousOn.congr fun z hz ↦
        (TauCeti.deriv_logGamma hz).symm
    have hmem : ∀ u ∈ Set.Icc (1 / 2 : ℝ) σ, ((u : ℂ) + (t : ℂ) * I) / 2 ∈ slitPlane :=
      fun u hu ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by
        change (((u : ℂ) + (t : ℂ) * I) / 2).re > 0
        simp only [div_ofNat_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_zero, add_zero]
        linarith [hu.1]))
    exact ContinuousOn.congr (continuousOn_const.add ((Complex.continuous_re.continuousOn.comp
      (hdig_cont.comp (((continuous_ofReal.add continuous_const).div_const 2).continuousOn) hmem)
      (Set.mapsTo_univ _ _)).div_const 2)) (fun u _ ↦ hlogG u)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ by
      rw [uIcc_of_le hσlo] at hu
      exact hasDerivAt_log_norm_of_holo (hG_diff u)
        (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith [hu.1])))
    (hcont.intervalIntegrable_of_Icc hσlo)
  rw [show (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = (1 / 2 : ℂ) + (t : ℂ) * I by push_cast; rfl] at hftc
  rw [← hftc]
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := 8 * Real.log T)
    (a := (1 / 2 : ℝ)) (b := σ)
    (f := fun u : ℝ ↦ (logDeriv Gammaℝ ((u : ℂ) + (t : ℂ) * I)).re)
    fun u hu ↦ by
      rw [uIoc_of_le hσlo] at hu
      simpa [Real.norm_eq_abs] using hdig_bd u (Set.Ioc_subset_Icc_self hu)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hσlo)] at hint_le; nlinarith

private lemma integral_poisson_kernel_le {a b u γ : ℝ} (hu : 0 < u) :
    ∫ t in a..b, (2 * u) / (u ^ 2 + (t - γ) ^ 2) ≤ 2 * Real.pi := by
  have hderiv (t : ℝ) (_ : t ∈ [[a, b]]) :
      HasDerivAt (fun x : ℝ ↦ 2 * Real.arctan ((x - γ) / u))
        ((2 * u) / (u ^ 2 + (t - γ) ^ 2)) t := by
    have h2 := (Real.hasDerivAt_arctan ((t - γ) / u)).comp t
      (by simpa using ((hasDerivAt_id t).sub_const γ).div_const u)
    refine (h2.const_mul 2).congr_deriv ?_
    have hu2 : u ^ 2 + (t - γ) ^ 2 ≠ 0 := by positivity
    have hden : 1 + ((t - γ) / u) ^ 2 ≠ 0 := by positivity
    field_simp [hu.ne', hu2, hden]
  have hcont : Continuous (fun t : ℝ ↦ (2 * u) / (u ^ 2 + (t - γ) ^ 2)) :=
    continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      fun t ↦ ne_of_gt (by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  linarith [Real.arctan_lt_pi_div_two ((b - γ) / u), Real.neg_pi_div_two_lt_arctan ((a - γ) / u)]

lemma integral_abs_log_ratio_sq_le {a b r₁ r₂ γ : ℝ} (hab : a ≤ b)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    ∫ t in a..b, |Real.log ((r₂ ^ 2 + (t - γ) ^ 2) / (r₁ ^ 2 + (t - γ) ^ 2))| ≤
      2 * Real.pi * |r₂ - r₁| := by
  set m : ℝ := min r₁ r₂ with hm_def; set M : ℝ := max r₁ r₂ with hM_def
  have hm : 0 ≤ m := le_min hr₁ hr₂; have hmM : m ≤ M := min_le_max
  have hMsub : M - m = |r₂ - r₁| := by
    rw [hM_def, hm_def]; rcases le_total r₁ r₂ with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  have hpt (t : ℝ) (ht : t ≠ γ) :
      |Real.log ((r₂ ^ 2 + (t - γ) ^ 2) / (r₁ ^ 2 + (t - γ) ^ 2))| =
        Real.log ((M ^ 2 + (t - γ) ^ 2) / (m ^ 2 + (t - γ) ^ 2)) := by
    have hy : 0 < (t - γ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht)
    have hpos1 : 0 < r₁ ^ 2 + (t - γ) ^ 2 := by positivity
    have hpos2 : 0 < r₂ ^ 2 + (t - γ) ^ 2 := by positivity
    rw [hM_def, hm_def]; rcases le_total r₁ r₂ with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (Real.log_nonneg ((one_le_div hpos1).mpr
        (by nlinarith)))]
    · rw [max_eq_left h, min_eq_right h,
        abs_of_nonpos (Real.log_nonpos (div_pos hpos2 hpos1).le ((div_le_one hpos1).mpr
          (by nlinarith))), ← Real.log_inv, inv_div]
  have hae : ∀ᵐ t ∂volume, t ∈ Ι a b →
      |Real.log ((r₂ ^ 2 + (t - γ) ^ 2) / (r₁ ^ 2 + (t - γ) ^ 2))| =
        Real.log ((M ^ 2 + (t - γ) ^ 2) / (m ^ 2 + (t - γ) ^ 2)) :=
    (by rw [ae_iff]; simp : ∀ᵐ t ∂volume, t ≠ γ).mono fun t ht _ ↦ hpt t ht
  rw [intervalIntegral.integral_congr_ae hae]
  rcases eq_or_lt_of_le hmM with heq | hlt
  · have hzero : (∫ t in a..b, Real.log ((M ^ 2 + (t - γ) ^ 2) / (m ^ 2 + (t - γ) ^ 2))) = 0 := by
      have hae0 : ∀ᵐ t ∂volume, t ∈ Ι a b →
          Real.log ((M ^ 2 + (t - γ) ^ 2) / (m ^ 2 + (t - γ) ^ 2)) = 0 := by
        refine (by rw [ae_iff]; simp : ∀ᵐ t ∂volume, t ≠ γ).mono fun t ht _ ↦ ?_
        have hpos : 0 < M ^ 2 + (t - γ) ^ 2 := by
          have := sq_pos_of_ne_zero (sub_ne_zero.mpr ht); positivity
        rw [heq, div_self hpos.ne', Real.log_one]
      rw [intervalIntegral.integral_congr_ae hae0, intervalIntegral.integral_zero]
    rw [hzero, ← hMsub, heq, sub_self, mul_zero]
  have hMpos : 0 < M := lt_of_le_of_lt hm hlt
  have h_eps (δ : ℝ) (hδpos : 0 < δ) (hδle : δ ≤ M) :
      ∫ t in a..b, Real.log ((M ^ 2 + (t - γ) ^ 2) / (δ ^ 2 + (t - γ) ^ 2)) ≤
        2 * Real.pi * (M - δ) := by
    have hftc_t (t : ℝ) :
        Real.log ((M ^ 2 + (t - γ) ^ 2) / (δ ^ 2 + (t - γ) ^ 2)) =
          ∫ u in δ..M, (2 * u) / (u ^ 2 + (t - γ) ^ 2) := by
      have hd (u : ℝ) (hu : u ∈ [[δ, M]]) :
          HasDerivAt (fun x : ℝ ↦ Real.log (x ^ 2 + (t - γ) ^ 2))
            ((2 * u) / (u ^ 2 + (t - γ) ^ 2)) u := by
        rw [uIcc_of_le hδle] at hu
        have : 0 < u := lt_of_lt_of_le hδpos hu.1
        simpa [div_eq_mul_inv] using
          (((hasDerivAt_pow 2 u).add_const ((t - γ) ^ 2)).log (by positivity))
      have hc : ContinuousOn (fun u : ℝ ↦ (2 * u) / (u ^ 2 + (t - γ) ^ 2)) (Set.Icc δ M) :=
        (continuousOn_const.mul continuousOn_id).div
          ((continuousOn_id.pow 2).add continuousOn_const) fun u hu ↦ by
            have : 0 < u := lt_of_lt_of_le hδpos hu.1; positivity
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hδle),
        ← Real.log_div (by positivity) (by positivity)]
    simp_rw [hftc_t]
    have hcont_prod : ContinuousOn
        (Function.uncurry fun t u : ℝ ↦ (2 * u) / (u ^ 2 + (t - γ) ^ 2))
        (Set.Icc a b ×ˢ Set.Icc δ M) := by
      refine (continuousOn_const.mul continuousOn_snd).div
        ((continuousOn_snd.pow 2).add ((continuousOn_fst.sub continuousOn_const).pow 2)) ?_
      rintro ⟨t, u⟩ ⟨_, hu⟩; have : 0 < u := lt_of_lt_of_le hδpos hu.1; positivity
    have hint_prod : Integrable
        (Function.uncurry fun t u : ℝ ↦ (2 * u) / (u ^ 2 + (t - γ) ^ 2))
        ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc δ M))) := by
      have h_cc : IntegrableOn
          (Function.uncurry fun t u : ℝ ↦ (2 * u) / (u ^ 2 + (t - γ) ^ 2))
          (Set.Icc a b ×ˢ Set.Icc δ M) (volume.prod volume) :=
        hcont_prod.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hsub := h_cc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rwa [IntegrableOn, ← Measure.prod_restrict] at hsub
    rw [intervalIntegral.integral_of_le hab]; simp_rw [intervalIntegral.integral_of_le hδle]
    rw [MeasureTheory.integral_integral_swap hint_prod, ← intervalIntegral.integral_of_le hδle]
    have hinner (u : ℝ) (hu : u ∈ Set.Icc δ M) :
        (∫ t in Set.Ioc a b, (2 * u) / (u ^ 2 + (t - γ) ^ 2)) ≤ 2 * Real.pi := by
      rw [← intervalIntegral.integral_of_le hab]
      exact integral_poisson_kernel_le (lt_of_lt_of_le hδpos hu.1)
    have hint_u : IntervalIntegrable
        (fun u : ℝ ↦ ∫ t in Set.Ioc a b, (2 * u) / (u ^ 2 + (t - γ) ^ 2)) volume δ M := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδle]
      exact hint_prod.swap.integral_prod_left
    calc ∫ u in δ..M, ∫ t in Set.Ioc a b, (2 * u) / (u ^ 2 + (t - γ) ^ 2)
        ≤ ∫ _ in δ..M, (2 * Real.pi) :=
          intervalIntegral.integral_mono_on hδle hint_u intervalIntegrable_const hinner
      _ = 2 * Real.pi * (M - δ) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  by_cases hmpos : 0 < m
  · rw [← hMsub]; exact h_eps m hmpos hmM
  · have hm0 : m = 0 := le_antisymm (not_lt.mp hmpos) hm; rw [← hMsub, hm0, sub_zero]
    have hlog_int : IntervalIntegrable
        (fun t : ℝ ↦ Real.log ((M ^ 2 + (t - γ) ^ 2) / (0 ^ 2 + (t - γ) ^ 2))) volume a b := by
      have h1 : IntervalIntegrable (fun t : ℝ ↦ Real.log (M ^ 2 + (t - γ) ^ 2)) volume a b := by
        have hpos : ∀ t : ℝ, 0 < M ^ 2 + (t - γ) ^ 2 := fun t ↦ by positivity
        exact (Continuous.log (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
          fun t ↦ (hpos t).ne').intervalIntegrable a b
      have h2 : IntervalIntegrable (fun t : ℝ ↦ 2 * Real.log (t - γ)) volume a b := by
        have h := (intervalIntegral.intervalIntegrable_log' (a := a - γ) (b := b - γ))
          |>.comp_sub_right γ
        rw [sub_add_cancel, sub_add_cancel] at h; exact h.const_mul 2
      refine (h1.sub h2).congr_ae (ae_restrict_of_ae
        ((by rw [ae_iff]; simp : ∀ᵐ t ∂volume, t ≠ γ).mono fun t ht ↦ ?_))
      dsimp only
      have hy : (t - γ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr ht)
      rw [zero_pow two_ne_zero, zero_add, Real.log_div (by positivity) hy, Real.log_pow]; norm_num
    let δ : ℕ → ℝ := fun n ↦ M / ((n : ℝ) + 2)
    have hδ_pos (n : ℕ) : 0 < δ n := div_pos hMpos (by positivity)
    have hδ_le (n : ℕ) : δ n ≤ M := div_le_self hMpos.le (by linarith)
    have hδ_lim : Tendsto δ atTop (𝓝 0) := by
      simpa [δ] using (tendsto_const_nhds (x := M)).div_atTop
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have hF_meas (n : ℕ) : AEStronglyMeasurable
        (fun t : ℝ ↦ Real.log ((M ^ 2 + (t - γ) ^ 2) / ((δ n) ^ 2 + (t - γ) ^ 2)))
        (volume.restrict (Set.Ioc a b)) := by
      have hpos : ∀ t : ℝ, 0 < (δ n) ^ 2 + (t - γ) ^ 2 := fun t ↦ by have := hδ_pos n; positivity
      have hne1 : ∀ t : ℝ, (δ n) ^ 2 + (t - γ) ^ 2 ≠ 0 := fun t ↦ (hpos t).ne'
      have hne2 : ∀ t : ℝ, (M ^ 2 + (t - γ) ^ 2) / ((δ n) ^ 2 + (t - γ) ^ 2) ≠ 0 := fun t ↦
        ne_of_gt (div_pos (by positivity) (hpos t))
      exact (Continuous.log
        ((continuous_const.add ((continuous_id.sub continuous_const).pow 2)).div
          (continuous_const.add ((continuous_id.sub continuous_const).pow 2)) hne1)
        hne2).aestronglyMeasurable
    have hF_bd (n : ℕ) : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)),
        ‖Real.log ((M ^ 2 + (t - γ) ^ 2) / ((δ n) ^ 2 + (t - γ) ^ 2))‖ ≤
          Real.log ((M ^ 2 + (t - γ) ^ 2) / (0 ^ 2 + (t - γ) ^ 2)) := by
      refine ae_restrict_of_ae ((by rw [ae_iff]; simp : ∀ᵐ t ∂volume, t ≠ γ).mono fun t ht ↦ ?_)
      have hy : 0 < (t - γ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht)
      have hdpos : 0 < (δ n) ^ 2 + (t - γ) ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ((one_le_div hdpos).mpr
        (by nlinarith [hδ_pos n, hδ_le n])))]
      exact Real.log_le_log (div_pos (by positivity) hdpos) (div_le_div_of_nonneg_left
        (by positivity) (by rw [zero_pow two_ne_zero, zero_add]; exact hy)
        (by rw [zero_pow two_ne_zero, zero_add]; nlinarith [sq_nonneg (δ n)]))
    have hF_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)),
        Tendsto (fun n : ℕ ↦ Real.log ((M ^ 2 + (t - γ) ^ 2) / ((δ n) ^ 2 + (t - γ) ^ 2)))
          atTop (𝓝 (Real.log ((M ^ 2 + (t - γ) ^ 2) / (0 ^ 2 + (t - γ) ^ 2)))) := by
      refine ae_restrict_of_ae ((by rw [ae_iff]; simp : ∀ᵐ t ∂volume, t ≠ γ).mono fun t ht ↦ ?_)
      have hy : 0 < (t - γ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht)
      have hden : Tendsto (fun n : ℕ ↦ (δ n) ^ 2 + (t - γ) ^ 2) atTop (𝓝 (0 ^ 2 + (t - γ) ^ 2)) :=
        (hδ_lim.pow 2).add tendsto_const_nhds
      have hdiv : Tendsto (fun n : ℕ ↦ (M ^ 2 + (t - γ) ^ 2) / ((δ n) ^ 2 + (t - γ) ^ 2))
          atTop (𝓝 ((M ^ 2 + (t - γ) ^ 2) / (0 ^ 2 + (t - γ) ^ 2))) :=
        tendsto_const_nhds.div hden (by rw [zero_pow two_ne_zero, zero_add]; exact hy.ne')
      exact (Real.continuousAt_log (div_pos (by positivity)
        (by rw [zero_pow two_ne_zero, zero_add]; exact hy)).ne').tendsto.comp hdiv
    have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun t : ℝ ↦ Real.log ((M ^ 2 + (t - γ) ^ 2) / (0 ^ 2 + (t - γ) ^ 2)))
      hF_meas (hlog_int.1) hF_bd hF_lim
    rw [intervalIntegral.integral_of_le hab]
    have hrhs : Tendsto (fun n : ℕ ↦ 2 * Real.pi * (M - δ n)) atTop (𝓝 (2 * Real.pi * M)) := by
      simpa using (tendsto_const_nhds.sub hδ_lim).const_mul (2 * Real.pi)
    refine le_of_tendsto_of_tendsto hdom hrhs (Eventually.of_forall fun n ↦ ?_)
    dsimp only; rw [← intervalIntegral.integral_of_le hab]; exact h_eps (δ n) (hδ_pos n) (hδ_le n)

/-! ### Section 3: Paired zero-sum estimates and far-zero tail sum -/

/-- Paired real-part contribution of a nontrivial zeta zero and its `1 - ρ` partner. -/
noncomputable def zeroPairRe (s : ℂ) (i : Complex.ZetaZeroIdx) : ℝ :=
  ((s - Complex.zetaZeroVal i)⁻¹).re +
    ((s - (1 - starRingEnd ℂ (Complex.zetaZeroVal i)))⁻¹).re

lemma zeroPairRe_eq_formula (u t : ℝ) (i : Complex.ZetaZeroIdx) :
    let β := (Complex.zetaZeroVal i).re; let γ := (Complex.zetaZeroVal i).im
    zeroPairRe ((u : ℂ) + (t : ℂ) * I) i =
      (u - β) / ((u - β) ^ 2 + (t - γ) ^ 2) +
        (u - (1 - β)) / ((u - (1 - β)) ^ 2 + (t - γ) ^ 2) := by
  intro β γ
  have h1 : (((u : ℂ) + (t : ℂ) * I - Complex.zetaZeroVal i)⁻¹).re =
      (u - β) / ((u - β) ^ 2 + (t - γ) ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_apply]
    rw [show ((u : ℂ) + (t : ℂ) * I - Complex.zetaZeroVal i).re = u - β by simp [β],
      show ((u : ℂ) + (t : ℂ) * I - Complex.zetaZeroVal i).im = t - γ by simp [γ], sq, sq]
  have h2 : (((u : ℂ) + (t : ℂ) * I - (1 - starRingEnd ℂ (Complex.zetaZeroVal i)))⁻¹).re =
      (u - (1 - β)) / ((u - (1 - β)) ^ 2 + (t - γ) ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_apply]
    rw [show ((u : ℂ) + (t : ℂ) * I - (1 - starRingEnd ℂ (Complex.zetaZeroVal i))).re =
        u - (1 - β) by simp [β],
      show ((u : ℂ) + (t : ℂ) * I - (1 - starRingEnd ℂ (Complex.zetaZeroVal i))).im =
        t - γ by simp [γ], sq, sq]
  exact congrArg₂ (· + ·) h1 h2

lemma zeroPairRe_nonneg_and_le {u t : ℝ} (hulo : (1 / 2 : ℝ) ≤ u) (huhi : u ≤ 2)
    (i : Complex.ZetaZeroIdx) (hy : 2 ≤ |t - (Complex.zetaZeroVal i).im|) :
    0 ≤ zeroPairRe ((u : ℂ) + (t : ℂ) * I) i ∧
      zeroPairRe ((u : ℂ) + (t : ℂ) * I) i ≤
        8 * (u - 1 / 2) / (t - (Complex.zetaZeroVal i).im) ^ 2 := by
  set β := (Complex.zetaZeroVal i).re; set γ := (Complex.zetaZeroVal i).im
  set a : ℝ := u - 1 / 2; set b : ℝ := β - 1 / 2; set y : ℝ := t - γ
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have ha32 : a ≤ 3 / 2 := by dsimp [a]; linarith
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
  have hb2 : b ^ 2 ≤ 1 / 4 := by
    have h1 : -(1 / 2 : ℝ) ≤ b ∧ b ≤ 1 / 2 := by
      dsimp [b]; constructor <;> linarith [hstrip.1, hstrip.2.1]
    nlinarith
  have hy2 : 4 ≤ y ^ 2 := by rcases le_abs.mp hy with h | h <;> nlinarith
  have hd1 : 0 < (a - b) ^ 2 + y ^ 2 := by positivity
  have hd2 : 0 < (a + b) ^ 2 + y ^ 2 := by positivity
  have hformula : zeroPairRe ((u : ℂ) + (t : ℂ) * I) i =
      2 * a * (a ^ 2 - b ^ 2 + y ^ 2) / (((a - b) ^ 2 + y ^ 2) * ((a + b) ^ 2 + y ^ 2)) := by
    rw [zeroPairRe_eq_formula]
    have h1 : u - β = a - b := by dsimp [a, b]; ring
    have h2 : u - (1 - β) = a + b := by dsimp [a, b]; ring
    change (u - β) / ((u - β) ^ 2 + (t - γ) ^ 2) +
        (u - (1 - β)) / ((u - (1 - β)) ^ 2 + (t - γ) ^ 2) = _
    rw [h1, h2]
    change (a - b) / ((a - b) ^ 2 + y ^ 2) + (a + b) / ((a + b) ^ 2 + y ^ 2) = _
    field_simp [hd1.ne', hd2.ne']; ring
  rw [hformula]
  refine ⟨div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (mul_pos hd1 hd2).le, ?_⟩
  have h1 : 2 * a * (a ^ 2 - b ^ 2 + y ^ 2) / (((a - b) ^ 2 + y ^ 2) * ((a + b) ^ 2 + y ^ 2)) ≤
      2 * a * (4 * y ^ 2) / (y ^ 2 * y ^ 2) :=
    div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg b]) (by linarith))
      (by positivity) (mul_le_mul (by nlinarith [sq_nonneg (a - b)])
        (by nlinarith [sq_nonneg (a + b)]) (by positivity) (by positivity))
  refine h1.trans (le_of_eq ?_)
  have hy2_ne : y ^ 2 ≠ 0 := by linarith
  change 2 * a * (4 * y ^ 2) / (y ^ 2 * y ^ 2) = 8 * a / y ^ 2
  field_simp [hy2_ne]; ring

lemma re_logDeriv_zetaEntireCompletion_eq_half_tsum_zeroPairRe {u t : ℝ}
    (hne : TauCeti.LFunctions.zetaEntireCompletion ((u : ℂ) + (t : ℂ) * I) ≠ 0) :
    (logDeriv TauCeti.LFunctions.zetaEntireCompletion ((u : ℂ) + (t : ℂ) * I)).re =
      (1 / 2 : ℝ) * ∑' i : Complex.ZetaZeroIdx, zeroPairRe ((u : ℂ) + (t : ℂ) * I) i := by
  set s : ℂ := (u : ℂ) + (t : ℂ) * I
  have hsum_pair : Summable (fun i : Complex.ZetaZeroIdx ↦
      ((s - Complex.zetaZeroVal i)⁻¹ + (s - (1 - Complex.zetaZeroVal i))⁻¹).re) :=
    Complex.reCLM.summable (Complex.summable_zetaZero_pair hne)
  let d : Complex.ZetaZeroIdx → ℝ := fun i ↦
    ((s - (1 - starRingEnd ℂ (Complex.zetaZeroVal i)))⁻¹).re -
      ((s - (1 - Complex.zetaZeroVal i))⁻¹).re
  have hd_summable : Summable d := by
    set R : ℝ := 4 * (|u| + |t| + 2)
    refine (Complex.summable_zetaZeroVal_inv_norm_sq.mul_left
      (128 * (|u| + 1) * (|t| + 1))).of_norm_bounded_eventually ?_
    filter_upwards [(Complex.finite_zetaZeroIdx_norm_le R).eventually_cofinite_notMem] with i hi
    have hρ_gt : R < ‖Complex.zetaZeroVal i‖ := not_le.mp hi
    set β := (Complex.zetaZeroVal i).re; set γ := (Complex.zetaZeroVal i).im
    have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
    have hβ : |β| ≤ 1 := by rw [abs_of_pos hstrip.1]; exact hstrip.2.1.le
    have hγ_ge : ‖Complex.zetaZeroVal i‖ / 2 ≤ |γ| := by
      have htri := Complex.norm_le_abs_re_add_abs_im (Complex.zetaZeroVal i)
      linarith [hρ_gt, abs_nonneg u, abs_nonneg t]
    have hγ_pos : 2 * (|t| + 1) ≤ |γ| := by dsimp [R] at hρ_gt; linarith [abs_nonneg u]
    have htg1 : |γ| / 2 ≤ |t - γ| := by
      have := abs_sub_abs_le_abs_sub γ t; rw [abs_sub_comm] at this; linarith
    have htg2 : |γ| / 2 ≤ |t + γ| := by
      have := abs_sub_abs_le_abs_sub γ (-t)
      rw [sub_neg_eq_add, add_comm, abs_neg] at this; linarith
    have hD1 : (|γ| / 2) ^ 2 ≤ (u - (1 - β)) ^ 2 + (t - γ) ^ 2 := by
      have hsq : (|γ| / 2) ^ 2 ≤ (t - γ) ^ 2 := by
        rcases le_abs.mp htg1 with h | h <;> nlinarith [abs_nonneg γ]
      nlinarith [sq_nonneg (u - (1 - β))]
    have hD2 : (|γ| / 2) ^ 2 ≤ (u - (1 - β)) ^ 2 + (t + γ) ^ 2 := by
      have hsq : (|γ| / 2) ^ 2 ≤ (t + γ) ^ 2 := by
        rcases le_abs.mp htg2 with h | h <;> nlinarith [abs_nonneg γ]
      nlinarith [sq_nonneg (u - (1 - β))]
    have hD1_pos : 0 < (u - (1 - β)) ^ 2 + (t - γ) ^ 2 := by
      have : 0 < |γ| / 2 := by linarith [abs_nonneg t]
      nlinarith
    have hD2_pos : 0 < (u - (1 - β)) ^ 2 + (t + γ) ^ 2 := by
      have : 0 < |γ| / 2 := by linarith [abs_nonneg t]
      nlinarith
    have hd_eq : d i = 4 * t * γ * (u - (1 - β)) /
        (((u - (1 - β)) ^ 2 + (t - γ) ^ 2) * ((u - (1 - β)) ^ 2 + (t + γ) ^ 2)) := by
      dsimp [d]
      have hre1 : ((s - (1 - starRingEnd ℂ (Complex.zetaZeroVal i)))⁻¹).re =
          (u - (1 - β)) / ((u - (1 - β)) ^ 2 + (t - γ) ^ 2) := by
        rw [Complex.inv_re, Complex.normSq_apply,
          show (s - (1 - starRingEnd ℂ (Complex.zetaZeroVal i))).re = u - (1 - β) by simp [s, β],
          show (s - (1 - starRingEnd ℂ (Complex.zetaZeroVal i))).im = t - γ by simp [s, γ], sq, sq]
      have hre2 : ((s - (1 - Complex.zetaZeroVal i))⁻¹).re =
          (u - (1 - β)) / ((u - (1 - β)) ^ 2 + (t + γ) ^ 2) := by
        rw [Complex.inv_re, Complex.normSq_apply,
          show (s - (1 - Complex.zetaZeroVal i)).re = u - (1 - β) by simp [s, β],
          show (s - (1 - Complex.zetaZeroVal i)).im = t + γ by simp [s, γ], sq, sq]
      rw [hre1, hre2]; field_simp [hD1_pos.ne', hD2_pos.ne']; ring
    rw [Real.norm_eq_abs, hd_eq, abs_div, abs_of_pos (mul_pos hD1_pos hD2_pos)]
    have hnum : |4 * t * γ * (u - (1 - β))| ≤ 4 * (|t| + 1) * |γ| * (|u| + 1) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hu1 : |u - (1 - β)| ≤ |u| + 1 := by
        have h1b : |1 - β| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hstrip.1, hstrip.2.1]
        exact (abs_sub u (1 - β)).trans (by linarith)
      exact mul_le_mul (by nlinarith [abs_nonneg t, abs_nonneg γ]) hu1 (abs_nonneg _)
        (by positivity)
    have hden : (|γ| / 2) ^ 4 ≤
        ((u - (1 - β)) ^ 2 + (t - γ) ^ 2) * ((u - (1 - β)) ^ 2 + (t + γ) ^ 2) := by
      rw [show (|γ| / 2) ^ 4 = (|γ| / 2) ^ 2 * (|γ| / 2) ^ 2 by ring]
      exact mul_le_mul hD1 hD2 (by positivity) hD1_pos.le
    have hγ_ne : |γ| ≠ 0 := by linarith [abs_nonneg t]
    have hstep1 := (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq
      (show 4 * (|t| + 1) * |γ| * (|u| + 1) / (|γ| / 2) ^ 4 =
        64 * (|u| + 1) * (|t| + 1) / |γ| ^ 3 by field_simp [hγ_ne]; ring)
    have hγ3 : ‖Complex.zetaZeroVal i‖ ^ 2 ≤ 2 * |γ| ^ 3 := by
      have hγ_ge2 : 2 ≤ |γ| := by linarith [abs_nonneg t]
      have hsq : ‖Complex.zetaZeroVal i‖ ^ 2 ≤ 4 * |γ| ^ 2 := by
        nlinarith [norm_nonneg (Complex.zetaZeroVal i)]
      nlinarith [sq_nonneg |γ|]
    have hρ_pos : 0 < ‖Complex.zetaZeroVal i‖ ^ 2 := by
      have : 0 < ‖Complex.zetaZeroVal i‖ := by
        dsimp [R] at hρ_gt; linarith [abs_nonneg u, abs_nonneg t]
      positivity
    calc _ ≤ 64 * (|u| + 1) * (|t| + 1) / |γ| ^ 3 := hstep1
      _ ≤ 64 * (|u| + 1) * (|t| + 1) / (‖Complex.zetaZeroVal i‖ ^ 2 / 2) := by gcongr; linarith
      _ = 128 * (|u| + 1) * (|t| + 1) * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by
          field_simp [hρ_pos.ne']; ring
  have hd_tsum : ∑' i : Complex.ZetaZeroIdx, d i = 0 := by
    have hconj := Complex.zetaZeroConj.tsum_eq d
    have hneg : ∀ i : Complex.ZetaZeroIdx, d (Complex.zetaZeroConj i) = -d i := fun i ↦ by
      dsimp [d]; rw [Complex.zetaZeroVal_zetaZeroConj, starRingEnd_self_apply]; ring
    simp_rw [hneg, tsum_neg] at hconj; linarith
  have hlog := congrArg Complex.re (Complex.logDeriv_zetaEntireCompletion_eq_half_tsum hne)
  have hrhs : ((1 / 2 : ℂ) * ∑' i : Complex.ZetaZeroIdx,
        ((s - Complex.zetaZeroVal i)⁻¹ + (s - (1 - Complex.zetaZeroVal i))⁻¹)).re =
      (1 / 2 : ℝ) * ∑' i : Complex.ZetaZeroIdx,
        ((s - Complex.zetaZeroVal i)⁻¹ + (s - (1 - Complex.zetaZeroVal i))⁻¹).re := by
    have h1 : ((1 / 2 : ℂ) * ∑' i : Complex.ZetaZeroIdx,
          ((s - Complex.zetaZeroVal i)⁻¹ + (s - (1 - Complex.zetaZeroVal i))⁻¹)).re =
        (1 / 2 : ℝ) * (∑' i : Complex.ZetaZeroIdx,
          ((s - Complex.zetaZeroVal i)⁻¹ + (s - (1 - Complex.zetaZeroVal i))⁻¹)).re := by
      simp [div_eq_mul_inv]
    rw [h1, ← Complex.reCLM_apply, Complex.reCLM.map_tsum (Complex.summable_zetaZero_pair hne)]; rfl
  rw [hrhs] at hlog; rw [hlog]; congr 1
  have hpair_eq : (fun i : Complex.ZetaZeroIdx ↦ zeroPairRe s i) =
      fun i : Complex.ZetaZeroIdx ↦
        ((s - Complex.zetaZeroVal i)⁻¹ + (s - (1 - Complex.zetaZeroVal i))⁻¹).re + d i :=
    funext fun i ↦ by simp only [zeroPairRe, d, add_re]; ring
  rw [hpair_eq, hsum_pair.tsum_add hd_summable, hd_tsum, add_zero]

/-! ### Section 4: Near-zero cardinality and far-zero `∑ 1 / γ^2` tail bound -/

lemma card_near_zeros_le {T : ℝ} (hT : 10 ≤ T) :
    ((Complex.finite_zetaZeroIdx_im_mem_Icc (-(3 * T)) (3 * T)).toFinset.card : ℝ) ≤
      60 * T * Real.log T := by
  let F := (Complex.finite_zetaZeroIdx_im_mem_Icc (-(3 * T)) (3 * T)).toFinset
  let F_pos := (Complex.finite_zetaZeroIdx_im_mem_Ioo 0 (3 * T + 1)).toFinset
  let F_neg := (Complex.finite_zetaZeroIdx_im_mem_Ioo (-(3 * T + 1)) 0).toFinset
  have hsub : F ⊆ F_pos ∪ F_neg := fun i hi ↦ by
    simp only [F, F_pos, F_neg, Finset.mem_union, Finite.mem_toFinset, Set.mem_ofPred_eq,
      Set.mem_Icc, Set.mem_Ioo] at hi ⊢
    rcases lt_or_gt_of_ne (Complex.zetaZeroVal_mem_criticalStrip i).2.2 with hneg | hpos
    · exact Or.inr ⟨by linarith [hi.1], hneg⟩
    · exact Or.inl ⟨hpos, by linarith [hi.2]⟩
  have hneg_le : F_neg.card ≤ F_pos.card := by
    refine Finset.card_le_card_of_injOn (fun i ↦ Complex.zetaZeroConj i) (fun i hi ↦ ?_)
      (fun i _ j _ hij ↦ Complex.zetaZeroConj.injective hij)
    simp only [Finset.mem_coe, F_neg, F_pos, Finite.mem_toFinset, Set.mem_ofPred_eq,
      Set.mem_Ioo, Complex.zetaZeroVal_zetaZeroConj, conj_im] at hi ⊢
    exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
  have hF_le : F.card ≤ 2 * Complex.zetaZeroCount (3 * T + 1) := by
    calc F.card ≤ (F_pos ∪ F_neg).card := Finset.card_le_card hsub
      _ ≤ F_pos.card + F_neg.card := Finset.card_union_le _ _
      _ ≤ 2 * F_pos.card := by omega
      _ = 2 * Complex.zetaZeroCount (3 * T + 1) := by rw [Complex.zetaZeroCount_eq_card]
  have hback := Complex.abs_zetaZeroCount_sub_main_le (T := 3 * T + 1) (by linarith)
  have hlogT_ge1 : 1 ≤ Real.log T := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog3T : Real.log (3 * T + 1) ≤ 2 * Real.log T := by
    calc Real.log (3 * T + 1) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
  have hmain_le : Complex.riemannVonMangoldtMain (3 * T + 1) ≤ 4 * T * Real.log T + 1 := by
    rw [Complex.riemannVonMangoldtMain_eq]
    have h2pie_ge1 : 1 ≤ 2 * Real.pi * Real.exp 1 := by
      have := Real.exp_one_gt_d9; nlinarith [Real.pi_gt_three]
    have hlog_div : Real.log ((3 * T + 1) / (2 * Real.pi * Real.exp 1)) ≤ Real.log (3 * T + 1) :=
      Real.log_le_log (by positivity) (div_le_self (by linarith) h2pie_ge1)
    have h3T_div : (3 * T + 1) / (2 * Real.pi) ≤ 2 * T := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
    have hlog_nn : 0 ≤ Real.log ((3 * T + 1) / (2 * Real.pi * Real.exp 1)) := by
      refine Real.log_nonneg ?_; rw [one_le_div (by positivity)]
      have h1 : 2 * Real.pi * Real.exp 1 ≤ 24 := by
        have h_exp : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        have h_pi : Real.pi ≤ 4 := Real.pi_lt_four.le
        calc 2 * Real.pi * Real.exp 1 ≤ 2 * 4 * 3 :=
              mul_le_mul (by linarith) h_exp (Real.exp_pos 1).le (by norm_num)
          _ = 24 := by norm_num
      linarith
    have hprod := mul_le_mul h3T_div (hlog_div.trans hlog3T) hlog_nn (by positivity)
    linarith
  have hcnt_le : (Complex.zetaZeroCount (3 * T + 1) : ℝ) ≤ 30 * T * Real.log T := by
    have h1 := (abs_le.mp hback).2; nlinarith [hlogT_ge1, hlog3T, hmain_le]
  have hcast : (F.card : ℝ) ≤ 2 * (Complex.zetaZeroCount (3 * T + 1) : ℝ) := by exact_mod_cast hF_le
  linarith

lemma tsum_far_zeros_inv_im_sq_le {T : ℝ} (hT : 10 ≤ T) :
    let F : Finset Complex.ZetaZeroIdx :=
      (Complex.finite_zetaZeroIdx_im_mem_Icc (-(3 * T)) (3 * T)).toFinset
    Summable (fun i : ↑(F : Set Complex.ZetaZeroIdx)ᶜ ↦
        ((Complex.zetaZeroVal i.1).im ^ 2)⁻¹) ∧
      ∑' i : ↑(F : Set Complex.ZetaZeroIdx)ᶜ, ((Complex.zetaZeroVal i.1).im ^ 2)⁻¹ ≤
        500 * Real.log T / T := by
  intro F
  have hsumm : Summable (fun i : ↑(F : Set Complex.ZetaZeroIdx)ᶜ ↦
      ((Complex.zetaZeroVal i.1).im ^ 2)⁻¹) := by
    have hinj : Function.Injective (Subtype.val : ↑(F : Set Complex.ZetaZeroIdx)ᶜ →
        Complex.ZetaZeroIdx) := Subtype.coe_injective
    have hsub := Complex.summable_zetaZeroVal_inv_norm_sq.comp_injective hinj
    refine (hsub.mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ ?_
    have hi : ¬((Complex.zetaZeroVal i.1).im ∈ Set.Icc (-(3 * T)) (3 * T)) := by
      have hmem : i.1 ∉ F := i.2; simpa [F, Finite.mem_toFinset] using hmem
    have hγ_gt : 3 * T < |(Complex.zetaZeroVal i.1).im| := by
      rw [Set.mem_Icc] at hi; by_contra hle; push Not at hle; exact hi (abs_le.mp hle)
    have hβ : |(Complex.zetaZeroVal i.1).re| ≤ 1 := by
      have hst := Complex.zetaZeroVal_mem_criticalStrip i.1
      rw [abs_of_pos hst.1]; exact hst.2.1.le
    have hnorm_sq : ‖Complex.zetaZeroVal i.1‖ ^ 2 ≤ 2 * (Complex.zetaZeroVal i.1).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : (Complex.zetaZeroVal i.1).re * (Complex.zetaZeroVal i.1).re ≤ 1 := by
        have := abs_le.mp hβ; nlinarith
      have h2 : 1 ≤ (Complex.zetaZeroVal i.1).im * (Complex.zetaZeroVal i.1).im := by
        rcases le_abs.mp hγ_gt.le with h | h <;> nlinarith
      nlinarith
    have hγ2_pos : 0 < (Complex.zetaZeroVal i.1).im ^ 2 := by
      rcases le_abs.mp hγ_gt.le with h | h <;> nlinarith
    have hnorm_pos : 0 < ‖Complex.zetaZeroVal i.1‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero i.1)) 2
    change ((Complex.zetaZeroVal i.1).im ^ 2)⁻¹ ≤ 2 * (‖Complex.zetaZeroVal i.1‖ ^ 2)⁻¹
    rw [← div_eq_mul_inv, show ((Complex.zetaZeroVal i.1).im ^ 2)⁻¹ =
        1 / (Complex.zetaZeroVal i.1).im ^ 2 by rw [one_div], div_le_div_iff₀ hγ2_pos hnorm_pos]
    linarith
  refine ⟨hsumm, hsumm.tsum_le_of_sum_le fun S ↦ ?_⟩
  have hS_bd : ∃ M : ℕ, ∀ i ∈ S, |(Complex.zetaZeroVal i.1).im| ≤ 3 * T + (M : ℝ) + 1 := by
    by_cases hne : S.Nonempty
    · let R := S.sup' hne fun i ↦ |(Complex.zetaZeroVal i.1).im|
      refine ⟨⌈R⌉₊, fun i hi ↦ ?_⟩
      have hle : |(Complex.zetaZeroVal i.1).im| ≤ R :=
        Finset.le_sup' (fun j : ↑(F : Set Complex.ZetaZeroIdx)ᶜ ↦ |(Complex.zetaZeroVal j.1).im|) hi
      linarith [Nat.le_ceil R]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; exact ⟨0, fun i hi ↦ by simp [hne] at hi⟩
  obtain ⟨M, hM⟩ := hS_bd
  let strip (k : ℕ) : Finset Complex.ZetaZeroIdx :=
    (Complex.finite_zetaZeroIdx_im_mem_Icc (3 * T + (k : ℝ)) (3 * T + (k : ℝ) + 1)).toFinset
  let stripNeg (k : ℕ) : Finset Complex.ZetaZeroIdx :=
    (Complex.finite_zetaZeroIdx_im_mem_Icc
      (-(3 * T + (k : ℝ) + 1)) (-(3 * T + (k : ℝ)))).toFinset
  have hcover : S.image Subtype.val ⊆
      (Finset.range (M + 1)).biUnion fun k ↦ strip k ∪ stripNeg k := by
    intro j hj; rcases Finset.mem_image.mp hj with ⟨i, hiS, rfl⟩
    have hiF : ¬((Complex.zetaZeroVal i.1).im ∈ Set.Icc (-(3 * T)) (3 * T)) := by
      have hmem : i.1 ∉ F := i.2; simpa [F, Finite.mem_toFinset] using hmem
    have hγ_gt : 3 * T < |(Complex.zetaZeroVal i.1).im| := by
      rw [Set.mem_Icc] at hiF; by_contra hle; push Not at hle; exact hiF (abs_le.mp hle)
    have hγ_le : |(Complex.zetaZeroVal i.1).im| ≤ 3 * T + (M : ℝ) + 1 := hM i hiS
    set k : ℕ := min M ⌊|(Complex.zetaZeroVal i.1).im| - 3 * T⌋₊
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)),
      Finset.mem_union.mpr ?_⟩
    have hk_bounds : 3 * T + (k : ℝ) ≤ |(Complex.zetaZeroVal i.1).im| ∧
        |(Complex.zetaZeroVal i.1).im| ≤ 3 * T + (k : ℝ) + 1 := by
      dsimp only [k]
      by_cases hfl : ⌊|(Complex.zetaZeroVal i.1).im| - 3 * T⌋₊ ≤ M
      · rw [min_eq_right hfl]
        exact ⟨by linarith [Nat.floor_le (sub_nonneg.mpr hγ_gt.le)],
          by linarith [Nat.lt_floor_add_one (|(Complex.zetaZeroVal i.1).im| - 3 * T)]⟩
      · have hM_lt : M < ⌊|(Complex.zetaZeroVal i.1).im| - 3 * T⌋₊ := not_le.mp hfl
        rw [min_eq_left hM_lt.le]
        have hM_le : (M : ℝ) ≤ (⌊|(Complex.zetaZeroVal i.1).im| - 3 * T⌋₊ : ℝ) := by
          exact_mod_cast hM_lt.le
        exact ⟨by linarith [Nat.floor_le (sub_nonneg.mpr hγ_gt.le)], hγ_le⟩
    rcases le_or_gt 0 (Complex.zetaZeroVal i.1).im with hnn | hneg
    · left; rw [abs_of_nonneg hnn] at hk_bounds; simpa [strip, Finite.mem_toFinset] using hk_bounds
    · right; rw [abs_of_neg hneg] at hk_bounds
      simp only [stripNeg, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨by linarith [hk_bounds.2], by linarith [hk_bounds.1]⟩
  have hsum_step1 : ∑ i ∈ S, ((Complex.zetaZeroVal i.1).im ^ 2)⁻¹ ≤
      ∑ k ∈ Finset.range (M + 1),
        ∑ j ∈ strip k ∪ stripNeg k, ((Complex.zetaZeroVal j).im ^ 2)⁻¹ := by
    have himg : ∑ i ∈ S, ((Complex.zetaZeroVal i.1).im ^ 2)⁻¹ =
        ∑ j ∈ S.image Subtype.val, ((Complex.zetaZeroVal j).im ^ 2)⁻¹ :=
      (Finset.sum_image (f := fun j : Complex.ZetaZeroIdx ↦ ((Complex.zetaZeroVal j).im ^ 2)⁻¹)
        fun _ _ _ _ h ↦ Subtype.ext h).symm
    have hbiunion_le : ∑ j ∈ (Finset.range (M + 1)).biUnion (fun k ↦ strip k ∪ stripNeg k),
          ((Complex.zetaZeroVal j).im ^ 2)⁻¹ ≤
        ∑ k ∈ Finset.range (M + 1),
          ∑ j ∈ strip k ∪ stripNeg k, ((Complex.zetaZeroVal j).im ^ 2)⁻¹ := by
      clear hcover himg hM S
      induction Finset.range (M + 1) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu : ∑ j ∈ (strip a ∪ stripNeg a) ∪
            s.biUnion (fun k ↦ strip k ∪ stripNeg k), ((Complex.zetaZeroVal j).im ^ 2)⁻¹ ≤
            (∑ j ∈ strip a ∪ stripNeg a, ((Complex.zetaZeroVal j).im ^ 2)⁻¹) +
            ∑ j ∈ s.biUnion (fun k ↦ strip k ∪ stripNeg k), ((Complex.zetaZeroVal j).im ^ 2)⁻¹ := by
          rw [← Finset.sdiff_union_self_eq_union (s := strip a ∪ stripNeg a)
              (t := s.biUnion (fun k ↦ strip k ∪ stripNeg k)),
            Finset.sum_union Finset.sdiff_disjoint]
          have hsub1 : ∑ j ∈ (strip a ∪ stripNeg a) \ s.biUnion (fun k ↦ strip k ∪ stripNeg k),
              ((Complex.zetaZeroVal j).im ^ 2)⁻¹ ≤
              ∑ j ∈ strip a ∪ stripNeg a, ((Complex.zetaZeroVal j).im ^ 2)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ by positivity
          linarith
        exact hu.trans (add_le_add le_rfl ih)
    rw [himg]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ by positivity).trans hbiunion_le
  have hstrip_bd (k : ℕ) :
      ∑ j ∈ strip k ∪ stripNeg k, ((Complex.zetaZeroVal j).im ^ 2)⁻¹ ≤
        (26 * Real.log (36 * (3 * T + (k : ℝ) + 7))) / (3 * T + (k : ℝ)) ^ 2 := by
    have hcard_neg : (stripNeg k).card ≤ (strip k).card := by
      refine Finset.card_le_card_of_injOn (fun i ↦ Complex.zetaZeroConj i) (fun i hi ↦ ?_)
        (fun i _ j _ hij ↦ Complex.zetaZeroConj.injective hij)
      simp only [Finset.mem_coe, stripNeg, strip, Finite.mem_toFinset, Set.mem_ofPred_eq,
        Set.mem_Icc, Complex.zetaZeroVal_zetaZeroConj, conj_im] at hi ⊢
      exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
    have hcard_tot : ((strip k ∪ stripNeg k).card : ℝ) ≤
        26 * Real.log (36 * (3 * T + (k : ℝ) + 7)) := by
      have h1 : (strip k ∪ stripNeg k).card ≤ 2 * (strip k).card :=
        (Finset.card_union_le _ _).trans (by omega)
      have h2 := Complex.zeroCount_strip_unit_le (T := 3 * T + (k : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have h3 : ((strip k ∪ stripNeg k).card : ℝ) ≤ 2 * ((strip k).card : ℝ) := by exact_mod_cast h1
      linarith
    have hterm_le : ∀ j ∈ strip k ∪ stripNeg k,
        ((Complex.zetaZeroVal j).im ^ 2)⁻¹ ≤ ((3 * T + (k : ℝ)) ^ 2)⁻¹ := by
      intro j hj
      have hge : 3 * T + (k : ℝ) ≤ |(Complex.zetaZeroVal j).im| := by
        rcases Finset.mem_union.mp hj with h1 | h2
        · simp only [strip, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at h1
          rw [abs_of_nonneg (by linarith [h1.1, Nat.cast_nonneg (α := ℝ) k])]; exact h1.1
        · simp only [stripNeg, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at h2
          rw [abs_of_nonpos (by linarith [h2.2, Nat.cast_nonneg (α := ℝ) k])]; linarith [h2.2]
      have hsq : (3 * T + (k : ℝ)) ^ 2 ≤ (Complex.zetaZeroVal j).im ^ 2 := by
        rcases le_abs.mp hge with h | h <;> nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact inv_anti₀ (by positivity) hsq
    calc ∑ j ∈ strip k ∪ stripNeg k, ((Complex.zetaZeroVal j).im ^ 2)⁻¹
        ≤ ∑ _ ∈ strip k ∪ stripNeg k, ((3 * T + (k : ℝ)) ^ 2)⁻¹ := Finset.sum_le_sum hterm_le
      _ = ((strip k ∪ stripNeg k).card : ℝ) * ((3 * T + (k : ℝ)) ^ 2)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (26 * Real.log (36 * (3 * T + (k : ℝ) + 7))) * ((3 * T + (k : ℝ)) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hcard_tot (by positivity)
      _ = (26 * Real.log (36 * (3 * T + (k : ℝ) + 7))) / (3 * T + (k : ℝ)) ^ 2 := by
          rw [div_eq_mul_inv]
  have hterm_tele (k : ℕ) :
      (26 * Real.log (36 * (3 * T + (k : ℝ) + 7))) / (3 * T + (k : ℝ)) ^ 2 ≤
        156 * Real.log T * (1 / (3 * T + (k : ℝ) - 1) - 1 / (3 * T + (k : ℝ))) +
        312 / Real.sqrt (3 * T) *
          (1 / Real.sqrt (3 * T + (k : ℝ) - 1) - 1 / Real.sqrt (3 * T + (k : ℝ))) := by
    set a : ℝ := 3 * T + (k : ℝ)
    have ha30 : 30 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have ha_pos : 0 < a := by linarith
    have ha1_pos : 0 < a - 1 := by linarith
    have hlog36 : Real.log (36 * (a + 7)) ≤ 3 * Real.log a := by
      have hcube : 36 * (a + 7) ≤ a ^ 3 := by
        have h1 : 900 ≤ a ^ 2 := by nlinarith
        nlinarith
      calc Real.log (36 * (a + 7)) ≤ Real.log (a ^ 3) := Real.log_le_log (by linarith) hcube
        _ = 3 * Real.log a := by rw [Real.log_pow]; norm_num
    have hlog3T : Real.log (3 * T) ≤ 2 * Real.log T := by
      calc Real.log (3 * T) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
        _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
    have hlog_ratio : Real.log (a / (3 * T)) ≤ 2 * (Real.sqrt a / Real.sqrt (3 * T)) := by
      have hpos : 0 < a / (3 * T) := div_pos ha_pos (by linarith)
      have h1 : Real.log (Real.sqrt (a / (3 * T))) ≤ Real.sqrt (a / (3 * T)) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)
      have h2 : Real.log (a / (3 * T)) = 2 * Real.log (Real.sqrt (a / (3 * T))) := by
        rw [Real.log_sqrt hpos.le]; ring
      have h3 : Real.sqrt (a / (3 * T)) = Real.sqrt a / Real.sqrt (3 * T) :=
        Real.sqrt_div ha_pos.le (3 * T)
      rw [h3] at h1
      have h4 : Real.log (Real.sqrt a / Real.sqrt (3 * T)) ≤
          Real.sqrt a / Real.sqrt (3 * T) - 1 := h1
      calc Real.log (a / (3 * T)) = 2 * Real.log (Real.sqrt (a / (3 * T))) := h2
        _ = 2 * Real.log (Real.sqrt a / Real.sqrt (3 * T)) := by rw [h3]
        _ ≤ 2 * (Real.sqrt a / Real.sqrt (3 * T) - 1) := by linarith
        _ ≤ 2 * (Real.sqrt a / Real.sqrt (3 * T)) := by linarith
    have hloga : Real.log a ≤ 2 * Real.log T + 2 * Real.sqrt a / Real.sqrt (3 * T) := by
      have hsplit : Real.log a = Real.log (3 * T) + Real.log (a / (3 * T)) := by
        rw [Real.log_div ha_pos.ne' (by linarith : (3 * T : ℝ) ≠ 0)]; ring
      calc Real.log a = Real.log (3 * T) + Real.log (a / (3 * T)) := hsplit
        _ ≤ 2 * Real.log T + 2 * (Real.sqrt a / Real.sqrt (3 * T)) := add_le_add hlog3T hlog_ratio
        _ = 2 * Real.log T + 2 * Real.sqrt a / Real.sqrt (3 * T) := by ring
    have hinv_sq : 1 / a ^ 2 ≤ 1 / (a - 1) - 1 / a := by
      have hdiff : 1 / (a - 1) - 1 / a = 1 / (a * (a - 1)) := by
        field_simp [ha_pos.ne', ha1_pos.ne']; ring
      rw [hdiff]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    have hinv_32 : Real.sqrt a / a ^ 2 ≤ 2 * (1 / Real.sqrt (a - 1) - 1 / Real.sqrt a) := by
      have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
      have hsa1 : 0 < Real.sqrt (a - 1) := Real.sqrt_pos.mpr ha1_pos
      have hle_s : Real.sqrt (a - 1) ≤ Real.sqrt a := Real.sqrt_le_sqrt (by linarith)
      have hdiff : 1 / Real.sqrt (a - 1) - 1 / Real.sqrt a =
          1 / (Real.sqrt (a - 1) * Real.sqrt a * (Real.sqrt a + Real.sqrt (a - 1))) := by
        have hmul : (Real.sqrt a - Real.sqrt (a - 1)) * (Real.sqrt a + Real.sqrt (a - 1)) = 1 := by
          have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_pos.le
          have h2 : Real.sqrt (a - 1) ^ 2 = a - 1 := Real.sq_sqrt ha1_pos.le
          nlinarith
        have hsum_pos : 0 < Real.sqrt a + Real.sqrt (a - 1) := by positivity
        field_simp [hsa.ne', hsa1.ne', hsum_pos.ne']; linarith
      rw [hdiff, show Real.sqrt a / a ^ 2 = 1 / (a * Real.sqrt a) by
        have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_pos.le
        field_simp [ha_pos.ne', hsa.ne']; nlinarith]
      rw [show 2 * (1 / (Real.sqrt (a - 1) * Real.sqrt a * (Real.sqrt a + Real.sqrt (a - 1)))) =
          2 / (Real.sqrt (a - 1) * Real.sqrt a * (Real.sqrt a + Real.sqrt (a - 1))) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : Real.sqrt (a - 1) * Real.sqrt a ≤ a := by
        have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha_pos.le; nlinarith
      have h2 : Real.sqrt a + Real.sqrt (a - 1) ≤ 2 * Real.sqrt a := by linarith
      nlinarith
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    calc 26 * Real.log (36 * (a + 7)) / a ^ 2
        ≤ 26 * (3 * (2 * Real.log T + 2 * Real.sqrt a / Real.sqrt (3 * T))) / a ^ 2 := by
          gcongr; linarith
      _ = 156 * Real.log T * (1 / a ^ 2) + 156 / Real.sqrt (3 * T) * (Real.sqrt a / a ^ 2) := by
          ring
      _ ≤ 156 * Real.log T * (1 / (a - 1) - 1 / a) +
            156 / Real.sqrt (3 * T) * (2 * (1 / Real.sqrt (a - 1) - 1 / Real.sqrt a)) :=
          add_le_add (mul_le_mul_of_nonneg_left hinv_sq (by positivity))
            (mul_le_mul_of_nonneg_left hinv_32 (by positivity))
      _ = 156 * Real.log T * (1 / (a - 1) - 1 / a) +
            312 / Real.sqrt (3 * T) * (1 / Real.sqrt (a - 1) - 1 / Real.sqrt a) := by ring
  have htele1_eq (N : ℕ) : ∑ k ∈ Finset.range (N + 1),
      (1 / (3 * T + (k : ℝ) - 1) - 1 / (3 * T + (k : ℝ))) =
      1 / (3 * T - 1) - 1 / (3 * T + (N : ℝ)) := by
    induction N with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring_nf
  have htele2_eq (N : ℕ) : ∑ k ∈ Finset.range (N + 1),
      (1 / Real.sqrt (3 * T + (k : ℝ) - 1) - 1 / Real.sqrt (3 * T + (k : ℝ))) =
      1 / Real.sqrt (3 * T - 1) - 1 / Real.sqrt (3 * T + (N : ℝ)) := by
    induction N with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring_nf
  have htele1 : ∑ k ∈ Finset.range (M + 1),
      (1 / (3 * T + (k : ℝ) - 1) - 1 / (3 * T + (k : ℝ))) ≤ 1 / (3 * T - 1) := by
    rw [htele1_eq M]; linarith [show (0 : ℝ) ≤ 1 / (3 * T + (M : ℝ)) by positivity]
  have htele2 : ∑ k ∈ Finset.range (M + 1),
      (1 / Real.sqrt (3 * T + (k : ℝ) - 1) - 1 / Real.sqrt (3 * T + (k : ℝ))) ≤
      1 / Real.sqrt (3 * T - 1) := by
    rw [htele2_eq M]; linarith [show (0 : ℝ) ≤ 1 / Real.sqrt (3 * T + (M : ℝ)) by positivity]
  have hlogT_ge1 : 1 ≤ Real.log T := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h3T1 : 2 * T ≤ 3 * T - 1 := by linarith
  have hsqrt_prod : 2 * T ≤ Real.sqrt (3 * T) * Real.sqrt (3 * T - 1) :=
    calc 2 * T = Real.sqrt (2 * T) * Real.sqrt (2 * T) := (Real.mul_self_sqrt (by linarith)).symm
      _ ≤ Real.sqrt (3 * T) * Real.sqrt (3 * T - 1) :=
          mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt h3T1)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc ∑ i ∈ S, ((Complex.zetaZeroVal i.1).im ^ 2)⁻¹
      ≤ ∑ k ∈ Finset.range (M + 1),
          ∑ j ∈ strip k ∪ stripNeg k, ((Complex.zetaZeroVal j).im ^ 2)⁻¹ := hsum_step1
    _ ≤ ∑ k ∈ Finset.range (M + 1),
          (26 * Real.log (36 * (3 * T + (k : ℝ) + 7))) / (3 * T + (k : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hstrip_bd k
    _ ≤ ∑ k ∈ Finset.range (M + 1),
          (156 * Real.log T * (1 / (3 * T + (k : ℝ) - 1) - 1 / (3 * T + (k : ℝ))) +
           312 / Real.sqrt (3 * T) *
             (1 / Real.sqrt (3 * T + (k : ℝ) - 1) - 1 / Real.sqrt (3 * T + (k : ℝ)))) :=
        Finset.sum_le_sum fun k _ ↦ hterm_tele k
    _ = 156 * Real.log T * ∑ k ∈ Finset.range (M + 1),
          (1 / (3 * T + (k : ℝ) - 1) - 1 / (3 * T + (k : ℝ))) +
        312 / Real.sqrt (3 * T) * ∑ k ∈ Finset.range (M + 1),
          (1 / Real.sqrt (3 * T + (k : ℝ) - 1) - 1 / Real.sqrt (3 * T + (k : ℝ))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 156 * Real.log T * (1 / (3 * T - 1)) +
        312 / Real.sqrt (3 * T) * (1 / Real.sqrt (3 * T - 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left htele1 (by positivity))
          (mul_le_mul_of_nonneg_left htele2 (by positivity))
    _ ≤ 156 * Real.log T * (1 / (2 * T)) + 312 / (2 * T) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left zero_le_one (by linarith) h3T1) (by positivity)
        · rw [div_mul_div_comm, mul_one]
          exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hsqrt_prod
    _ ≤ 500 * Real.log T / T := by
        have hpos : 0 < T := by linarith
        rw [show 156 * Real.log T * (1 / (2 * T)) + 312 / (2 * T) =
            (78 * Real.log T + 156) / T by field_simp [hpos.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith) hpos.le


end RiemannZeta

end Papers.arxiv_2212_01411
