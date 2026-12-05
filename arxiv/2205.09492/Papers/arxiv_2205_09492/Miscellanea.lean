module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -P. Allouche, "H\"older and Kurokawa
   meet Borwein--Dykshoorn and Adamchik", arXiv:2205.09492, https://arxiv.org/abs/2205.09492.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BarnesG
public import PaperLib.Analysis.SpecialFunctions.MultipleSine.KurokawaValues
public import PaperLib.NumberTheory.LSeries.DirichletBeta.Values
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 6 Miscellanea: Clausen, Barnes $G$, $\mathcal{S}_2$, Kinkelin,
# $\mathrm{Ti}_2$, and $\chi_2$

This module formalizes Section 6 ("Miscellanea") of J.-P. Allouche,
*"H\"older and Kurokawa meet Borwein--Dykshoorn and Adamchik"* (`arXiv:2205.09492`), proved
under standard Lean axioms:

* `Papers.arxiv_2205_09492.clausen_two_eq_log_barnesG_ratio`: relation between
  $\mathrm{Cl}_2(x)$ and $\log(G(1 - x / (2\pi)) / G(1 + x / (2\pi)))$ on $(0, 2\pi)$.
* `Papers.arxiv_2205_09492.kurokawaSine_two_eq_clausen`: Clausen and sine-series
  representations of $\mathcal{S}_2(x)$ on $(0, 1)$.
* `Papers.arxiv_2205_09492.log_barnesG_ratio_eq_sub_log_kurokawaSine_two`: relation $(*)$
  $\log(G(1 + t) / G(1 - t)) = t \log(2\pi) - \log \mathcal{S}_2(t)$ on $(-1, 1)$.
* `Papers.arxiv_2205_09492.kurokawaSine_two_eq_exp_integral_cot` and
  `Papers.arxiv_2205_09492.integral_mul_cot_eq_add_log_barnesG_ratio`: cotangent integral
  representations of $\mathcal{S}_2(x)$ and $\log(G(1 - x) / G(1 + x))$ on $(-1, 1)$.
* `Papers.arxiv_2205_09492.barnesG_three_halves_div_one_half` and
  `Papers.arxiv_2205_09492.barnesG_five_quarters_div_three_quarters`: evaluations at
  $t = 1/2$ and $t = 1/4$ cross-checking relation $(*)$.
* `Papers.arxiv_2205_09492.kinkelinFunction`,
  `Papers.arxiv_2205_09492.inverseTangentIntegral`,
  `Papers.arxiv_2205_09492.legendreChi`, their polylogarithm formulas and special values,
  and `Papers.arxiv_2205_09492.erratum_remark3_ti2_disproof` (Remark 3).
-/

public section

open Filter MeasureTheory Set Topology PaperLib

namespace Papers.arxiv_2205_09492

/-! ### Dilogarithm, Clausen $\mathrm{Cl}_2$, Barnes $G$, and $\mathcal{S}_2$ Identities -/

/-- Closed-disk power series of the dilogarithm $\mathrm{Li}_2(z) = \sum_{n \ge 1} z^n / n^2$
for $\|z\| \le 1$. -/
theorem polylog_two_eq_tsum {z : ℂ} (hz : ‖z‖ ≤ 1) :
    TauCeti.Polylog.polylog 2 z = ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℂ) ^ 2) :=
  (TauCeti.Polylog.hasSum_polylog_two hz).tsum_eq.symm

/-- Real sine series of the weight-$2$ Clausen function
$\mathrm{Cl}_2(\theta) = \sum_{n \ge 1} \sin(n \theta) / n^2$. -/
theorem clausen_two_eq_tsum (θ : ℝ) :
    Real.multipleClausen [2] θ =
      ∑' n : ℕ, Real.sin (((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) ^ 2 := by
  rw [Real.multipleClausen_singleton le_rfl θ]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (by decide : Even 2) h

/-- Representation of $\mathcal{S}_2(x)$ on $(0, 1)$ via $\mathrm{Cl}_2(2\pi x)$ and its
explicit sine series. -/
theorem kurokawaSine_two_eq_clausen {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (Complex.kurokawaSine 2 (x : ℂ)).re =
        (2 * Real.sin (Real.pi * x)) ^ x *
          Real.exp (Real.multipleClausen [2] (2 * Real.pi * x) / (2 * Real.pi)) ∧
      Real.multipleClausen [2] (2 * Real.pi * x) =
        ∑' n : ℕ, Real.sin (2 * Real.pi * ((n : ℝ) + 1) * x) / ((n : ℝ) + 1) ^ 2 := by
  constructor
  · have h := congrArg Complex.re (Complex.kurokawaSine_two_eq_mul_exp_clausen hx0 hx1)
    simpa only [Complex.ofReal_re] using h
  · rw [clausen_two_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    congr 1
    ring

/-- Explicit sine-series form of $\mathcal{S}_2(x)$ on $(0, 1)$:
$\mathcal{S}_2(x) = (2\sin(\pi x))^x
\exp\bigl(\frac{1}{2\pi}\sum_{n \ge 1} \frac{\sin(2\pi n x)}{n^2}\bigr)$. -/
theorem kurokawaSine_two_eq_exp_series {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (Complex.kurokawaSine 2 (x : ℂ)).re =
      (2 * Real.sin (Real.pi * x)) ^ x *
        Real.exp ((1 / (2 * Real.pi)) *
          ∑' n : ℕ, Real.sin (2 * Real.pi * ((n : ℝ) + 1) * x) / ((n : ℝ) + 1) ^ 2) := by
  obtain ⟨h1, h2⟩ := kurokawaSine_two_eq_clausen hx0 hx1
  rw [h1, h2, one_div_mul_eq_div]

private lemma kurokawaSine_two_ofReal_eq_barnesG_ratio (t : ℝ) :
    Complex.kurokawaSine 2 (t : ℂ) =
      (((2 * Real.pi) ^ t * Real.barnesG (1 - t) / Real.barnesG (1 + t) : ℝ) : ℂ) := by
  rw [Complex.kurokawaSine_two_eq_barnesG_ratio (t : ℂ),
    show 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    show 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
    show 1 + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
    ← Real.ofReal_barnesG (1 - t), ← Real.ofReal_barnesG (1 + t)]
  push_cast
  rfl

/-- For every $t \in (-1, 1)$, $\mathcal{S}_2(t)$ is real and strictly positive. -/
theorem kurokawaSine_two_ofReal_pos {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    Complex.kurokawaSine 2 (t : ℂ) = ((Complex.kurokawaSine 2 (t : ℂ)).re : ℂ) ∧
      0 < (Complex.kurokawaSine 2 (t : ℂ)).re := by
  have hEq := kurokawaSine_two_ofReal_eq_barnesG_ratio t
  have hre : (Complex.kurokawaSine 2 (t : ℂ)).re =
      (2 * Real.pi) ^ t * Real.barnesG (1 - t) / Real.barnesG (1 + t) := by
    rw [hEq, Complex.ofReal_re]
  refine ⟨by rw [hEq, Complex.ofReal_re], ?_⟩
  rw [hre]
  have hpow : 0 < (2 * Real.pi) ^ t := Real.rpow_pos_of_pos (by positivity) t
  have hG1 : 0 < Real.barnesG (1 - t) := Real.barnesG_pos (by linarith)
  have hG2 : 0 < Real.barnesG (1 + t) := Real.barnesG_pos (by linarith)
  positivity

/-- Relation $(*)$ on $(-1, 1)$:
$\log(G(1 + t) / G(1 - t)) = t \log(2\pi) - \log \mathcal{S}_2(t)$. -/
theorem log_barnesG_ratio_eq_sub_log_kurokawaSine_two {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    Real.log (Real.barnesG (1 + t) / Real.barnesG (1 - t)) =
      t * Real.log (2 * Real.pi) - Real.log (Complex.kurokawaSine 2 (t : ℂ)).re := by
  have hre : (Complex.kurokawaSine 2 (t : ℂ)).re =
      (2 * Real.pi) ^ t * Real.barnesG (1 - t) / Real.barnesG (1 + t) := by
    rw [kurokawaSine_two_ofReal_eq_barnesG_ratio, Complex.ofReal_re]
  have hG1 : 0 < Real.barnesG (1 - t) := Real.barnesG_pos (by linarith)
  have hG2 : 0 < Real.barnesG (1 + t) := Real.barnesG_pos (by linarith)
  have hpow : 0 < (2 * Real.pi) ^ t := Real.rpow_pos_of_pos (by positivity) t
  have hS_pos : 0 < (Complex.kurokawaSine 2 (t : ℂ)).re :=
    (kurokawaSine_two_ofReal_pos ht0 ht1).2
  have hratio : Real.barnesG (1 + t) / Real.barnesG (1 - t) =
      (2 * Real.pi) ^ t / (Complex.kurokawaSine 2 (t : ℂ)).re := by
    rw [hre]
    field_simp [hG1.ne', hG2.ne', hpow.ne']
  rw [hratio, Real.log_div hpow.ne' hS_pos.ne', Real.log_rpow (by positivity)]

/-- Relation between the Clausen function $\mathrm{Cl}_2(x)$ and the Barnes $G$-function ratio
on $(0, 2\pi)$:
$\mathrm{Cl}_2(x) = x \log \pi - x \log(\sin(x/2)) +
2\pi \log(G(1 - x/(2\pi)) / G(1 + x/(2\pi)))$. -/
theorem clausen_two_eq_log_barnesG_ratio {x : ℝ} (hx0 : 0 < x) (hx1 : x < 2 * Real.pi) :
    Real.multipleClausen [2] x =
      x * Real.log Real.pi - x * Real.log (Real.sin (x / 2)) +
        2 * Real.pi *
          Real.log
            (Real.barnesG (1 - x / (2 * Real.pi)) / Real.barnesG (1 + x / (2 * Real.pi))) := by
  let t : ℝ := x / (2 * Real.pi)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have ht0 : 0 < t := div_pos hx0 h2pi
  have ht1 : t < 1 := (div_lt_one h2pi).mpr hx1
  have hxt : 2 * Real.pi * t = x := mul_div_cancel₀ x h2pi.ne'
  have hsin_pos : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0) (by nlinarith [Real.pi_pos, ht1])
  have hS := (kurokawaSine_two_eq_clausen ht0 ht1).1
  have hlogS := congrArg Real.log hS
  have hpow_pos : 0 < (2 * Real.sin (Real.pi * t)) ^ t :=
    Real.rpow_pos_of_pos (mul_pos two_pos hsin_pos) t
  rw [Real.log_mul hpow_pos.ne' (Real.exp_pos _).ne',
    Real.log_rpow (mul_pos two_pos hsin_pos), Real.log_exp,
    Real.log_mul two_pos.ne' hsin_pos.ne', hxt] at hlogS
  have hstar := log_barnesG_ratio_eq_sub_log_kurokawaSine_two (by linarith) ht1
  have hG1 : 0 < Real.barnesG (1 - t) := Real.barnesG_pos (by linarith)
  have hG2 : 0 < Real.barnesG (1 + t) := Real.barnesG_pos (by linarith)
  have hinv : Real.log (Real.barnesG (1 - t) / Real.barnesG (1 + t)) =
      -Real.log (Real.barnesG (1 + t) / Real.barnesG (1 - t)) := by
    rw [Real.log_div hG1.ne' hG2.ne', Real.log_div hG2.ne' hG1.ne']
    ring
  have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_pos.ne' Real.pi_pos.ne'
  rw [hlog2pi] at hstar
  have hpit : Real.pi * t = x / 2 := by
    dsimp only [t]
    field_simp [Real.pi_pos.ne']
  rw [hpit] at hlogS
  have hdiv : Real.multipleClausen [2] x / (2 * Real.pi) =
      t * Real.log Real.pi - t * Real.log (Real.sin (x / 2)) +
        Real.log (Real.barnesG (1 - t) / Real.barnesG (1 + t)) := by
    linarith
  rw [← mul_div_cancel₀ (Real.multipleClausen [2] x) h2pi.ne', hdiv]
  calc 2 * Real.pi * (t * Real.log Real.pi - t * Real.log (Real.sin (x / 2)) +
        Real.log (Real.barnesG (1 - t) / Real.barnesG (1 + t)))
      = (2 * Real.pi * t) * Real.log Real.pi -
          (2 * Real.pi * t) * Real.log (Real.sin (x / 2)) +
          2 * Real.pi * Real.log (Real.barnesG (1 - t) / Real.barnesG (1 + t)) := by ring
    _ = _ := by rw [hxt]

/-! ### Cotangent Integral Representations of $\mathcal{S}_2$ and Barnes $G$ -/

private noncomputable def cotIntegrand (t : ℝ) : ℝ :=
  Real.pi * t * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t))

private noncomputable def cotIntegrandExt (t : ℝ) : ℝ :=
  if t = 0 then 1 else cotIntegrand t

private lemma sin_pi_mul_ne_zero_of_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) (ht0 : t ≠ 0) :
    Real.sin (Real.pi * t) ≠ 0 := by
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · have hpos' : 0 < Real.sin (Real.pi * (-t)) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, ht.1])
    have hneg' : Real.sin (Real.pi * (-t)) = -Real.sin (Real.pi * t) := by
      rw [mul_neg, Real.sin_neg]
    linarith
  · have hpos' : 0 < Real.sin (Real.pi * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hpos) (by nlinarith [Real.pi_pos, ht.2])
    exact hpos'.ne'

private lemma continuousOn_cotIntegrandExt :
    ContinuousOn cotIntegrandExt (Set.Ioo (-1 : ℝ) 1) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    have hsin_slope : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
      have hs := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)
      rw [Real.cos_zero] at hs
      refine hs.congr fun u ↦ ?_
      simp [slope_def_field]
    have hinv_sin : Tendsto (fun u : ℝ ↦ u / Real.sin u) (𝓝[≠] 0) (𝓝 1) := by
      have h := hsin_slope.inv₀ one_ne_zero
      rw [inv_one] at h
      refine h.congr fun u ↦ by rw [inv_div]
    have hpi_mul : Tendsto (fun s : ℝ ↦ Real.pi * s) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun s : ℝ ↦ Real.pi * s) := continuous_const.mul continuous_id
        convert (hc.tendsto 0).mono_left nhdsWithin_le_nhds using 2; ring
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact mul_ne_zero Real.pi_ne_zero hs
    have hratio : Tendsto (fun s : ℝ ↦ Real.pi * s / Real.sin (Real.pi * s)) (𝓝[≠] 0) (𝓝 1) :=
      hinv_sin.comp hpi_mul
    have hcos : Tendsto (fun s : ℝ ↦ Real.cos (Real.pi * s)) (𝓝[≠] 0) (𝓝 1) := by
      have hc : Continuous (fun s : ℝ ↦ Real.cos (Real.pi * s)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      convert (hc.tendsto 0).mono_left nhdsWithin_le_nhds using 2; simp
    have hlim : Tendsto cotIntegrand (𝓝[≠] 0) (𝓝 1) := by
      have hm := hratio.mul hcos
      rw [mul_one] at hm
      refine hm.congr fun s ↦ ?_
      dsimp only [cotIntegrand]; ring
    have hext0 : cotIntegrandExt 0 = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hext_lim : Tendsto cotIntegrandExt (𝓝[≠] 0) (𝓝 (cotIntegrandExt 0)) := by
      rw [hext0]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s ≠ 0 := hs
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hs').symm
    exact (continuousAt_iff_punctured_nhds.mpr hext_lim).continuousWithinAt
  · have hsin_ne : Real.sin (Real.pi * t) ≠ 0 := sin_pi_mul_ne_zero_of_Ioo ht ht0
    have hc : ContinuousAt cotIntegrand t := by
      refine (continuousAt_const.mul continuousAt_id).mul ?_
      exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.div
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt hsin_ne
    have heq : cotIntegrandExt =ᶠ[𝓝 t] cotIntegrand := by
      filter_upwards [isOpen_ne.mem_nhds ht0] with s hs
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hs
    exact (hc.congr heq.symm).continuousWithinAt

private lemma hasDerivAt_log_kurokawaSine_two {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1)
    (ht0 : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ Real.log (Complex.kurokawaSine 2 (u : ℂ)).re) (cotIntegrand t) t := by
  have hnot_int : ∀ k : ℤ, (t : ℂ) ≠ (k : ℂ) := by
    intro k hk
    have hre : t = (k : ℝ) := by exact_mod_cast congrArg Complex.re hk
    have hk0 : k ≠ 0 := by
      intro h0
      subst h0
      rw [Int.cast_zero] at hre
      exact ht0 hre
    rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
      linarith [ht.1]
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      linarith [ht.2]
  have h1t_not_int : ∀ k : ℤ, 1 - (t : ℂ) ≠ (k : ℂ) := fun k hk ↦
    hnot_int (1 - k) (by push_cast; linear_combination -hk)
  have hdiffC : DifferentiableAt ℂ (Complex.kurokawaSine 2) (t : ℂ) := by
    have heq : Complex.kurokawaSine 2 = fun z : ℂ ↦ Complex.normSineTwo (1 - z) :=
      funext Complex.kurokawaSine_two_eq_normSineTwo
    rw [heq]
    exact (Complex.differentiableAt_normSineTwo fun k ↦ Or.inl (h1t_not_int k)).comp (t : ℂ)
      ((differentiableAt_const 1).sub differentiableAt_id)
  have hnz : Complex.kurokawaSine 2 (t : ℂ) ≠ 0 := by
    rw [Complex.kurokawaSine_two_eq_normSineTwo]
    exact Complex.normSineTwo_ne_zero fun k ↦ Or.inl (h1t_not_int k)
  have hld := Complex.logDeriv_kurokawaSine_two hnot_int
  have hderivC : HasDerivAt (Complex.kurokawaSine 2)
      (Complex.kurokawaSine 2 (t : ℂ) * ((cotIntegrand t : ℝ) : ℂ)) (t : ℂ) := by
    refine hdiffC.hasDerivAt.congr_deriv ?_
    have h1 : deriv (Complex.kurokawaSine 2) (t : ℂ) =
        Complex.kurokawaSine 2 (t : ℂ) * logDeriv (Complex.kurokawaSine 2) (t : ℂ) := by
      rw [logDeriv_apply, mul_div_cancel₀ _ hnz]
    rw [h1, hld]
    congr 1
    rw [Complex.cot, show (Real.pi : ℂ) * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_div]
    dsimp only [cotIntegrand]
    push_cast
    ring
  have hofReal : HasDerivAt (fun u : ℝ ↦ Complex.kurokawaSine 2 (u : ℂ))
      (Complex.kurokawaSine 2 (t : ℂ) * ((cotIntegrand t : ℝ) : ℂ)) t :=
    hderivC.comp_ofReal
  have hre_eq := (kurokawaSine_two_ofReal_pos ht.1 ht.2).1
  have hre_pos := (kurokawaSine_two_ofReal_pos ht.1 ht.2).2
  have hre_deriv : HasDerivAt (fun u : ℝ ↦ (Complex.kurokawaSine 2 (u : ℂ)).re)
      ((Complex.kurokawaSine 2 (t : ℂ)).re * cotIntegrand t) t := by
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hofReal
    refine hr.congr_deriv ?_
    conv_lhs => rw [hre_eq]
    simp [← Complex.ofReal_mul]
  refine (hre_deriv.log hre_pos.ne').congr_deriv ?_
  field_simp [hre_pos.ne']

private lemma log_kurokawaSine_two_eq_integral_cotExt {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    Real.log (Complex.kurokawaSine 2 (x : ℂ)).re = ∫ t in (0 : ℝ)..x, cotIntegrandExt t := by
  let F : ℝ → ℝ := fun u ↦ Real.log (Complex.kurokawaSine 2 (u : ℂ)).re
  let I : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, cotIntegrandExt t
  let G : ℝ → ℝ := fun u ↦ F u - I u
  have hI_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt I (cotIntegrandExt u) u := by
    intro u hu
    have hi : IntervalIntegrable cotIntegrandExt volume 0 u := by
      refine (continuousOn_cotIntegrandExt.mono ?_).intervalIntegrable
      intro s hs
      rcases le_total 0 u with h0u | hu0
      · rw [uIcc_of_le h0u] at hs
        exact ⟨by linarith [hs.1], by linarith [hs.2, hu.2]⟩
      · rw [uIcc_of_ge hu0] at hs
        exact ⟨by linarith [hs.1, hu.1], by linarith [hs.2]⟩
    exact intervalIntegral.integral_hasDerivAt_right hi
      (continuousOn_cotIntegrandExt.stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (continuousOn_cotIntegrandExt.continuousAt (isOpen_Ioo.mem_nhds hu))
  have hF_cont : ContinuousOn F (Set.Ioo (-1 : ℝ) 1) := by
    have hre_eq : EqOn (fun u : ℝ ↦ (Complex.kurokawaSine 2 (u : ℂ)).re)
        (fun u : ℝ ↦ (2 * Real.pi) ^ u * Real.barnesG (1 - u) / Real.barnesG (1 + u))
        (Set.Ioo (-1 : ℝ) 1) := by
      intro u _
      dsimp only
      rw [kurokawaSine_two_ofReal_eq_barnesG_ratio, Complex.ofReal_re]
    have hc_base : ContinuousOn
        (fun u : ℝ ↦ (2 * Real.pi) ^ u * Real.barnesG (1 - u) / Real.barnesG (1 + u))
        (Set.Ioo (-1 : ℝ) 1) := by
      intro u hu
      have hpow : ContinuousAt (fun v : ℝ ↦ (2 * Real.pi) ^ v) u :=
        ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl (by positivity))
      have hG1 : ContinuousAt (fun v : ℝ ↦ Real.barnesG (1 - v)) u :=
        Real.continuous_barnesG.continuousAt.comp (continuousAt_const.sub continuousAt_id)
      have hG2 : ContinuousAt (fun v : ℝ ↦ Real.barnesG (1 + v)) u :=
        Real.continuous_barnesG.continuousAt.comp (continuousAt_const.add continuousAt_id)
      have hG2_ne : Real.barnesG (1 + u) ≠ 0 := (Real.barnesG_pos (by linarith [hu.1])).ne'
      exact ((hpow.mul hG1).div hG2 hG2_ne).continuousWithinAt
    have hre_cont : ContinuousOn (fun u : ℝ ↦ (Complex.kurokawaSine 2 (u : ℂ)).re)
        (Set.Ioo (-1 : ℝ) 1) :=
      hc_base.congr hre_eq
    exact hre_cont.log fun u hu ↦ (kurokawaSine_two_ofReal_pos hu.1 hu.2).2.ne'
  have hG_cont0 : ContinuousAt G 0 := by
    have hF0 : ContinuousAt F 0 :=
      hF_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
    have hI0 : ContinuousAt I 0 :=
      (hI_deriv 0 ⟨by norm_num, by norm_num⟩).continuousAt
    exact hF0.sub hI0
  have hG0 : G 0 = 0 := by
    dsimp only [G, F, I]
    rw [kurokawaSine_two_ofReal_eq_barnesG_ratio, sub_zero, add_zero,
      Real.rpow_zero, one_mul, Real.barnesG_one, div_one, Complex.ofReal_re, Real.log_one,
      intervalIntegral.integral_same, sub_zero]
  have hG_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, u ≠ 0 → HasDerivAt G 0 u := by
    intro u hu hu0
    have hF' : HasDerivAt F (cotIntegrand u) u := hasDerivAt_log_kurokawaSine_two hu hu0
    have hI' : HasDerivAt I (cotIntegrand u) u := by
      have hext : cotIntegrandExt u = cotIntegrand u :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hu0
      rw [← hext]
      exact hI_deriv u hu
    exact (hF'.sub hI').congr_deriv (sub_self _)
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hconst : ∀ u ∈ Set.Ioo (-1 : ℝ) 0, G u = G x := fun u hu ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-1) 0).isPreconnected
        (fun s hs ↦
          (hG_deriv s ⟨hs.1, by linarith [hs.2]⟩ hs.2.ne).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hG_deriv s ⟨hs.1, by linarith [hs.2]⟩ hs.2.ne).deriv)
        hu ⟨hx0, hx_neg⟩
    have hlim_const : Tendsto G (𝓝[<] 0) (𝓝 (G x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with u hu
      exact (hconst u hu).symm
    have hlim0 : Tendsto G (𝓝[<] 0) (𝓝 (G 0)) := hG_cont0.tendsto.mono_left nhdsWithin_le_nhds
    have hGx0 : G x = G 0 := tendsto_nhds_unique hlim_const hlim0
    dsimp only [G] at hGx0
    linarith [hG0]
  · dsimp only [G, F, I] at hG0
    linarith [hG0]
  · have hconst : ∀ u ∈ Set.Ioo (0 : ℝ) 1, G u = G x := fun u hu ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 1).isPreconnected
        (fun s hs ↦
          (hG_deriv s ⟨by linarith [hs.1],
            hs.2⟩ hs.1.ne').differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hG_deriv s ⟨by linarith [hs.1], hs.2⟩ hs.1.ne').deriv)
        hu ⟨hx_pos, hx1⟩
    have hlim_const : Tendsto G (𝓝[>] 0) (𝓝 (G x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      exact (hconst u hu).symm
    have hlim0 : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := hG_cont0.tendsto.mono_left nhdsWithin_le_nhds
    have hGx0 : G x = G 0 := tendsto_nhds_unique hlim_const hlim0
    dsimp only [G] at hGx0
    linarith [hG0]

private lemma integral_cotIntegrandExt_eq (x : ℝ) :
    ∫ t in (0 : ℝ)..x, cotIntegrandExt t = ∫ t in (0 : ℝ)..x, cotIntegrand t := by
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ (0 : ℝ) := by
    rw [ae_iff]
    simp
  filter_upwards [hae] with t ht _
  exact ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- Cotangent integral representation of $\mathcal{S}_2(x)$ on $(-1, 1)$:
$\mathcal{S}_2(x) = \exp\bigl(\int_0^x \pi t \cot(\pi t)\,dt\bigr)$. -/
theorem kurokawaSine_two_eq_exp_integral_cot {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    Complex.kurokawaSine 2 (x : ℂ) =
      ((Real.exp
        (∫ t in (0 : ℝ)..x, Real.pi * t * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t))) :
        ℝ) : ℂ) := by
  have hlog := log_kurokawaSine_two_eq_integral_cotExt hx0 hx1
  rw [integral_cotIntegrandExt_eq] at hlog
  have hpos := (kurokawaSine_two_ofReal_pos hx0 hx1).2
  have hexp : (Complex.kurokawaSine 2 (x : ℂ)).re =
      Real.exp (∫ t in (0 : ℝ)..x, cotIntegrand t) := by
    rw [← hlog, Real.exp_log hpos]
  rw [(kurokawaSine_two_ofReal_pos hx0 hx1).1, hexp]
  rfl

/-- Cotangent integral identity for the Barnes $G$-function ratio on $(-1, 1)$:
$\int_0^x \pi t \cot(\pi t)\,dt = x \log(2\pi) + \log(G(1 - x) / G(1 + x))$. -/
theorem integral_mul_cot_eq_add_log_barnesG_ratio {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    ∫ t in (0 : ℝ)..x, Real.pi * t * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) =
      x * Real.log (2 * Real.pi) + Real.log (Real.barnesG (1 - x) / Real.barnesG (1 + x)) := by
  have hlog := log_kurokawaSine_two_eq_integral_cotExt hx0 hx1
  rw [integral_cotIntegrandExt_eq] at hlog
  have hstar := log_barnesG_ratio_eq_sub_log_kurokawaSine_two hx0 hx1
  have hG1 : 0 < Real.barnesG (1 - x) := Real.barnesG_pos (by linarith)
  have hG2 : 0 < Real.barnesG (1 + x) := Real.barnesG_pos (by linarith)
  have hinv : Real.log (Real.barnesG (1 - x) / Real.barnesG (1 + x)) =
      -Real.log (Real.barnesG (1 + x) / Real.barnesG (1 - x)) := by
    rw [Real.log_div hG1.ne' hG2.ne', Real.log_div hG2.ne' hG1.ne']
    ring
  dsimp only [cotIntegrand] at hlog
  linarith [hlog, hstar, hinv]

/-! ### Double-Check Evaluations at $t = 1/2$ and $t = 1/4$ -/

/-- Exact evaluation $G(3/2) / G(1/2) = \Gamma(1/2)$. -/
theorem barnesG_three_halves_div_one_half_eq_gamma :
    Real.barnesG (3 / 2) / Real.barnesG (1 / 2) = Real.Gamma (1 / 2) := by
  have hrec := Real.barnesG_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hrec
  have hpos : Real.barnesG (1 / 2) ≠ 0 := (Real.barnesG_pos (by norm_num)).ne'
  rw [hrec, mul_div_cancel_right₀ _ hpos]

/-- Exact evaluation $G(3/2) / G(1/2) = \sqrt{\pi}$. -/
theorem barnesG_three_halves_div_one_half :
    Real.barnesG (3 / 2) / Real.barnesG (1 / 2) = Real.sqrt Real.pi := by
  rw [barnesG_three_halves_div_one_half_eq_gamma, Real.Gamma_one_half_eq]

/-- Exact evaluation $G(5/4) / G(3/4) = 2^{1/8} \pi^{1/4} e^{-G/(2\pi)}$. -/
theorem barnesG_five_quarters_div_three_quarters :
    Real.barnesG (5 / 4) / Real.barnesG (3 / 4) =
      (2 : ℝ) ^ (1 / 8 : ℝ) * Real.pi ^ (1 / 4 : ℝ) *
        Real.exp (-DirichletBeta.catalanConstant / (2 * Real.pi)) := by
  have hstar :=
    log_barnesG_ratio_eq_sub_log_kurokawaSine_two (t := 1 / 4) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num,
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at hstar
  have hS := congrArg Complex.re Complex.kurokawaSine_two_quarter
  have h14 : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by push_cast; rfl
  rw [h14] at hstar
  rw [Complex.ofReal_re] at hS
  have hG54 : 0 < Real.barnesG (5 / 4) := Real.barnesG_pos (by norm_num)
  have hG34 : 0 < Real.barnesG (3 / 4) := Real.barnesG_pos (by norm_num)
  have hrhs_pos : 0 < (2 : ℝ) ^ (1 / 8 : ℝ) * Real.pi ^ (1 / 4 : ℝ) *
      Real.exp (-DirichletBeta.catalanConstant / (2 * Real.pi)) := by positivity
  apply Real.log_injOn_pos (div_pos hG54 hG34) hrhs_pos
  rw [hstar, hS]
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ (1 / 8 : ℝ) := by positivity
  have hpi4 : (0 : ℝ) < Real.pi ^ (1 / 4 : ℝ) := by positivity
  rw [Real.log_mul h2pow.ne' (Real.exp_pos _).ne',
    Real.log_mul (mul_pos h2pow hpi4).ne' (Real.exp_pos _).ne',
    Real.log_mul h2pow.ne' hpi4.ne',
    Real.log_mul two_pos.ne' Real.pi_pos.ne',
    Real.log_rpow two_pos, Real.log_rpow Real.pi_pos,
    Real.log_exp, Real.log_exp]
  ring

/-- Cross-check of relation $(*)$ at $t = 1/2$ and $t = 1/4$. -/
theorem relation_star_double_check :
    Real.log (Real.barnesG (3 / 2) / Real.barnesG (1 / 2)) =
        (1 / 2 : ℝ) * Real.log (2 * Real.pi) - Real.log (Complex.kurokawaSine 2 (1 / 2)).re ∧
      Real.log (Real.barnesG (5 / 4) / Real.barnesG (3 / 4)) =
        (1 / 4 : ℝ) * Real.log (2 * Real.pi) - Real.log (Complex.kurokawaSine 2 (1 / 4)).re := by
  constructor
  · have h :=
      log_barnesG_ratio_eq_sub_log_kurokawaSine_two (t := 1 / 2) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  · have h :=
      log_barnesG_ratio_eq_sub_log_kurokawaSine_two (t := 1 / 4) (by norm_num) (by norm_num)
    norm_num at h
    exact h

/-! ### Remark 3: Kinkelin Function, Inverse Tangent Integral, and Legendre Chi-Function -/

/-- Kinkelin's function $K(x) = \Gamma(x)^{x - 1} / G(x)$ for $x \in \mathbb{R}$. -/
noncomputable def kinkelinFunction (x : ℝ) : ℝ :=
  Real.Gamma x ^ (x - 1) / Real.barnesG x

/-- Definitional unfolding of `kinkelinFunction`. -/
theorem kinkelinFunction_def (x : ℝ) :
    kinkelinFunction x = Real.Gamma x ^ (x - 1) / Real.barnesG x := by rfl

/-- Normalization at $x = 1$: $K(1) = 1$. -/
@[simp] theorem kinkelinFunction_one : kinkelinFunction 1 = 1 := by
  rw [kinkelinFunction_def, Real.Gamma_one, sub_self, Real.rpow_zero, Real.barnesG_one, div_one]

/-- Positivity of `kinkelinFunction` on $(0, \infty)$. -/
theorem kinkelinFunction_pos {x : ℝ} (hx : 0 < x) : 0 < kinkelinFunction x := by
  rw [kinkelinFunction_def]
  exact div_pos (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos hx) _) (Real.barnesG_pos hx)

/-- Nonvanishing of `kinkelinFunction` on $(0, \infty)$. -/
theorem kinkelinFunction_ne_zero {x : ℝ} (hx : 0 < x) : kinkelinFunction x ≠ 0 :=
  (kinkelinFunction_pos hx).ne'

/-- Integral formula for $\log K(x + 1)$ on $(-1, \infty)$:
$\log K(x + 1) = (1 / 2 - \log(2\pi) / 2) x + x^2 / 2 + \int_0^x \log \Gamma(t + 1)\,dt$. -/
theorem log_kinkelinFunction_add_one_eq_integral {x : ℝ} (hx : -1 < x) :
    Real.log (kinkelinFunction (x + 1)) =
      (1 / 2 - Real.log (2 * Real.pi) / 2) * x + x ^ 2 / 2 +
        ∫ t in (0 : ℝ)..x, Real.log (Real.Gamma (t + 1)) := by
  have hx1 : 0 < x + 1 := by linarith
  have hGam : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos hx1
  have hG : 0 < Real.barnesG (x + 1) := Real.barnesG_pos hx1
  have hpow : 0 < Real.Gamma (x + 1) ^ (x + 1 - 1) := Real.rpow_pos_of_pos hGam _
  rw [kinkelinFunction_def, Real.log_div hpow.ne' hG.ne', add_sub_cancel_right,
    Real.log_rpow hGam, Real.log_barnesG_add_one_eq_integral hx]
  ring

/-- Ratio identity relating Kinkelin's function and the Barnes $G$-function on $(0, 1)$:
$K(1 + x) / K(1 - x) = (\pi x / \sin(\pi x))^x \cdot G(1 - x) / G(1 + x)$. -/
theorem kinkelinFunction_ratio_eq_barnesG {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    kinkelinFunction (1 + x) / kinkelinFunction (1 - x) =
      (Real.pi * x / Real.sin (Real.pi * x)) ^ x *
        (Real.barnesG (1 - x) / Real.barnesG (1 + x)) := by
  rw [kinkelinFunction_def, kinkelinFunction_def, add_sub_cancel_left, sub_sub_cancel_left]
  have hGam_pos1 : 0 < Real.Gamma (1 + x) := Real.Gamma_pos_of_pos (by linarith)
  have hGam_pos2 : 0 < Real.Gamma (1 - x) := Real.Gamma_pos_of_pos (by linarith)
  have hG1 : Real.barnesG (1 + x) ≠ 0 := (Real.barnesG_pos (by linarith)).ne'
  have hG2 : Real.barnesG (1 - x) ≠ 0 := (Real.barnesG_pos (by linarith)).ne'
  have hrefl : Real.Gamma (1 + x) * Real.Gamma (1 - x) =
      Real.pi * x / Real.sin (Real.pi * x) := by
    rw [add_comm 1 x, Real.Gamma_add_one hx0.ne', mul_assoc, Real.Gamma_mul_Gamma_one_sub x]
    ring
  have hpow_neg : Real.Gamma (1 - x) ^ (-x) = (Real.Gamma (1 - x) ^ x)⁻¹ :=
    Real.rpow_neg hGam_pos2.le x
  have hpow_mul : Real.Gamma (1 + x) ^ x * Real.Gamma (1 - x) ^ x =
      (Real.pi * x / Real.sin (Real.pi * x)) ^ x := by
    rw [← Real.mul_rpow hGam_pos1.le hGam_pos2.le, hrefl]
  rw [hpow_neg, ← hpow_mul]
  field_simp [hG1, hG2, (Real.rpow_pos_of_pos hGam_pos2 x).ne']

/-- Kinkelin's cotangent-integral identity on $(0, 1)$:
$\log(K(1 + x) / K(1 - x)) = x \log(\pi x / \sin(\pi x)) - x \log(2\pi) +
\int_0^x \pi t \cot(\pi t)\,dt$. -/
theorem log_kinkelinFunction_ratio_eq_integral_cot {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log (kinkelinFunction (1 + x) / kinkelinFunction (1 - x)) =
      x * Real.log (Real.pi * x / Real.sin (Real.pi * x)) - x * Real.log (2 * Real.pi) +
        ∫ t in (0 : ℝ)..x, Real.pi * t * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) := by
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) (by nlinarith [Real.pi_pos, hx1])
  have hfac_pos : 0 < Real.pi * x / Real.sin (Real.pi * x) :=
    div_pos (mul_pos Real.pi_pos hx0) hsin_pos
  have hpow_pos : 0 < (Real.pi * x / Real.sin (Real.pi * x)) ^ x :=
    Real.rpow_pos_of_pos hfac_pos x
  have hG1 : 0 < Real.barnesG (1 - x) := Real.barnesG_pos (by linarith)
  have hG2 : 0 < Real.barnesG (1 + x) := Real.barnesG_pos (by linarith)
  rw [kinkelinFunction_ratio_eq_barnesG hx0 hx1,
    Real.log_mul hpow_pos.ne' (div_pos hG1 hG2).ne', Real.log_rpow hfac_pos,
    integral_mul_cot_eq_add_log_barnesG_ratio (by linarith) hx1]
  ring

/-- The inverse tangent integral
$\mathrm{Ti}_2(z) = \sum_{k=0}^{\infty} (-1)^k z^{2k+1} / (2k+1)^2$. -/
noncomputable def inverseTangentIntegral (z : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ k * z ^ (2 * k + 1) / ((2 * (k : ℂ) + 1) ^ 2)

/-- Definitional unfolding of `inverseTangentIntegral`. -/
theorem inverseTangentIntegral_def (z : ℂ) :
    inverseTangentIntegral z =
      ∑' k : ℕ, (-1 : ℂ) ^ k * z ^ (2 * k + 1) / ((2 * (k : ℂ) + 1) ^ 2) := by rfl

/-- The Legendre chi-function $\chi_2(z) = \sum_{k=0}^{\infty} z^{2k+1} / (2k+1)^2$. -/
noncomputable def legendreChi (z : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ (2 * k + 1) / ((2 * (k : ℂ) + 1) ^ 2)

/-- Definitional unfolding of `legendreChi`. -/
theorem legendreChi_def (z : ℂ) :
    legendreChi z = ∑' k : ℕ, z ^ (2 * k + 1) / ((2 * (k : ℂ) + 1) ^ 2) := by rfl

private lemma summable_one_div_add_one_sq_real :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

/-- Absolute summability of the series defining `legendreChi z` on the closed unit disk
$\|z\| \le 1$. -/
theorem summable_legendreChi {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun k : ℕ ↦ z ^ (2 * k + 1) / ((2 * (k : ℂ) + 1) ^ 2)) := by
  refine summable_one_div_add_one_sq_real.of_norm_bounded fun k ↦ ?_
  rw [norm_div, norm_pow, norm_pow,
    show (2 * (k : ℂ) + 1) = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + 1)]
  have hnum : ‖z‖ ^ (2 * k + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  have hden1 : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
  have hden2 : ((k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2 := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
    (one_div_le_one_div_of_le hden1 hden2)

/-- Absolute summability of the series defining `inverseTangentIntegral z` on the closed unit disk
$\|z\| \le 1$. -/
theorem summable_inverseTangentIntegral {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun k : ℕ ↦ (-1 : ℂ) ^ k * z ^ (2 * k + 1) / ((2 * (k : ℂ) + 1) ^ 2)) := by
  refine (summable_legendreChi hz).norm.of_norm_bounded fun k ↦ ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← norm_div]

/-- Representation of $\chi_2(z)$ in terms of the dilogarithm on $\|z\| \le 1$:
$\chi_2(z) = (\mathrm{Li}_2(z) - \mathrm{Li}_2(-z)) / 2$. -/
theorem legendreChi_eq_polylog {z : ℂ} (hz : ‖z‖ ≤ 1) :
    legendreChi z = (TauCeti.Polylog.polylog 2 z - TauCeti.Polylog.polylog 2 (-z)) / 2 := by
  have h1 := TauCeti.Polylog.hasSum_polylog_two hz
  have h2 := TauCeti.Polylog.hasSum_polylog_two (by rw [norm_neg]; exact hz : ‖-z‖ ≤ 1)
  have hsub := h1.sub h2
  let a : ℕ → ℂ := fun n ↦ z ^ (n + 1) / ((n + 1 : ℂ) ^ 2) - (-z) ^ (n + 1) / ((n + 1 : ℂ) ^ 2)
  have heven : HasSum (fun k : ℕ ↦ a (2 * k)) (2 * legendreChi z) := by
    have hs := (summable_legendreChi hz).hasSum.mul_left 2
    rw [← legendreChi_def] at hs
    refine hs.congr_fun fun k ↦ ?_
    dsimp only [a]
    have hpow : (-z) ^ (2 * k + 1) = -(z ^ (2 * k + 1)) := by
      rw [neg_pow, (show Odd (2 * k + 1) by exact ⟨k, rfl⟩).neg_one_pow, neg_one_mul]
    have hden : ((2 * k : ℕ) : ℂ) + 1 = 2 * (k : ℂ) + 1 := by push_cast; ring
    rw [hpow, hden]
    ring
  have hodd : HasSum (fun k : ℕ ↦ a (2 * k + 1)) 0 := by
    have h0 : (fun k : ℕ ↦ a (2 * k + 1)) = fun _ ↦ 0 := by
      ext k
      dsimp only [a]
      have hpow : (-z) ^ (2 * k + 1 + 1) = z ^ (2 * k + 1 + 1) := by
        rw [neg_pow, (show Even (2 * k + 1 + 1) by exact ⟨k + 1, by ring⟩).neg_one_pow, one_mul]
      rw [hpow, sub_self]
    rw [h0]
    exact hasSum_zero
  have heq : 2 * legendreChi z + 0 =
      TauCeti.Polylog.polylog 2 z - TauCeti.Polylog.polylog 2 (-z) :=
    (heven.even_add_odd hodd).unique hsub
  rw [add_zero] at heq
  rw [← heq]
  ring

/-- Representation of $\mathrm{Ti}_2(z)$ via $\chi_2$ and the dilogarithm on $\|z\| \le 1$:
$\mathrm{Ti}_2(z) = -i \chi_2(i z) = (\mathrm{Li}_2(i z) - \mathrm{Li}_2(-i z)) / (2 i)$. -/
theorem inverseTangentIntegral_eq_polylog {z : ℂ} (hz : ‖z‖ ≤ 1) :
    inverseTangentIntegral z =
      (TauCeti.Polylog.polylog 2 (Complex.I * z) -
        TauCeti.Polylog.polylog 2 (-(Complex.I * z))) / (2 * Complex.I) := by
  have hrel : inverseTangentIntegral z = -Complex.I * legendreChi (Complex.I * z) := by
    rw [inverseTangentIntegral_def, legendreChi_def, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hI : Complex.I ^ (2 * k + 1) = (-1 : ℂ) ^ k * Complex.I := by
      rw [pow_succ, pow_mul, Complex.I_sq]
    rw [mul_pow, hI]
    have hI2 : -Complex.I * Complex.I = 1 := by
      rw [neg_mul, Complex.I_mul_I, neg_neg]
    calc (-1 : ℂ) ^ k * z ^ (2 * k + 1) / (2 * (k : ℂ) + 1) ^ 2
        = (-Complex.I * Complex.I) *
            ((-1 : ℂ) ^ k * z ^ (2 * k + 1) / (2 * (k : ℂ) + 1) ^ 2) := by
            rw [hI2, one_mul]
      _ = -Complex.I *
            (((-1 : ℂ) ^ k * Complex.I * z ^ (2 * k + 1)) / (2 * (k : ℂ) + 1) ^ 2) := by
            ring
  have hIz : ‖Complex.I * z‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact hz
  rw [hrel, legendreChi_eq_polylog hIz]
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI_ne]
  rw [Complex.I_sq]
  ring

/-- Special value $\mathrm{Ti}_2(1) = G$ (Catalan's constant). -/
theorem inverseTangentIntegral_one :
    inverseTangentIntegral 1 = (DirichletBeta.catalanConstant : ℂ) := by
  rw [inverseTangentIntegral_def, DirichletBeta.catalanConstant_eq_tsum]
  have hs : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) := by
    refine summable_one_div_add_one_sq_real.of_norm_bounded fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ 2)]
    exact one_div_le_one_div_of_le (by positivity)
      (by have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith)
  rw [← Complex.ofRealCLM_apply, Complex.ofRealCLM.map_tsum hs]
  refine tsum_congr fun k ↦ ?_
  rw [Complex.ofRealCLM_apply, one_pow, mul_one]
  push_cast
  rfl

/-- Special value $\chi_2(1) = \pi^2 / 8$. -/
theorem legendreChi_one : legendreChi 1 = ((Real.pi ^ 2 / 8 : ℝ) : ℂ) := by
  rw [legendreChi_eq_polylog (by rw [norm_one]), TauCeti.Polylog.polylog_two_one,
    TauCeti.Polylog.polylog_two_neg_one]
  push_cast
  ring

/-- Special value $\mathrm{Ti}_2(i) = i \pi^2 / 8$. -/
theorem inverseTangentIntegral_I :
    inverseTangentIntegral Complex.I = Complex.I * ((Real.pi ^ 2 / 8 : ℝ) : ℂ) := by
  have h1 : inverseTangentIntegral Complex.I = Complex.I * legendreChi 1 := by
    rw [inverseTangentIntegral_def, legendreChi_def, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hI : Complex.I ^ (2 * k + 1) = (-1 : ℂ) ^ k * Complex.I := by
      rw [pow_succ, pow_mul, Complex.I_sq]
    rw [hI, one_pow]
    have hneg : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * Complex.I) / (2 * (k : ℂ) + 1) ^ 2
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * Complex.I / (2 * (k : ℂ) + 1) ^ 2 := by ring
      _ = Complex.I * (1 / (2 * (k : ℂ) + 1) ^ 2) := by rw [hneg, one_mul]; ring
  rw [h1, legendreChi_one]

/-- Special value $\chi_2(i) = i G$. -/
theorem legendreChi_I :
    legendreChi Complex.I = Complex.I * (DirichletBeta.catalanConstant : ℂ) := by
  have h1 : legendreChi Complex.I = Complex.I * inverseTangentIntegral 1 := by
    rw [legendreChi_def, inverseTangentIntegral_def, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hI : Complex.I ^ (2 * k + 1) = (-1 : ℂ) ^ k * Complex.I := by
      rw [pow_succ, pow_mul, Complex.I_sq]
    rw [hI, one_pow, mul_one]
    ring
  rw [h1, inverseTangentIntegral_one]

/-- Combined special values and dilogarithm representation for $\mathrm{Ti}_2$ and $\chi_2$
on $\|z\| \le 1$ (Remark 3). -/
theorem inverseTangentIntegral_I_and_one :
    inverseTangentIntegral 1 = (DirichletBeta.catalanConstant : ℂ) ∧
      inverseTangentIntegral Complex.I = Complex.I * ((Real.pi ^ 2 / 8 : ℝ) : ℂ) ∧
      legendreChi 1 = ((Real.pi ^ 2 / 8 : ℝ) : ℂ) ∧
      (∀ {z : ℂ}, ‖z‖ ≤ 1 →
        legendreChi z = (TauCeti.Polylog.polylog 2 z - TauCeti.Polylog.polylog 2 (-z)) / 2) :=
  ⟨inverseTangentIntegral_one, inverseTangentIntegral_I, legendreChi_one,
    fun hz ↦ legendreChi_eq_polylog hz⟩

/-- Disproof at $z = 1$ ($\|z\| \le 1$) of the Remark 3 definition
$\mathrm{Ti}_2(z) = \sum_{j \ge 1} (-1)^{j+1} z^j / j^2$ (with $y \mapsto z$): the alternating
series sums to $-\mathrm{Li}_2(-1) = \pi^2 / 12$, whereas $\mathrm{Ti}_2(1) = G \ge 8 / 9 >
\pi^2 / 12$. -/
theorem erratum_remark3_ti2_disproof :
    inverseTangentIntegral 1 ≠
      ∑' j : ℕ, (-1 : ℂ) ^ (j + 2) * (1 : ℂ) ^ (j + 1) / (((j : ℂ) + 1) ^ 2) := by
  have hrhs : (∑' j : ℕ, (-1 : ℂ) ^ (j + 2) * (1 : ℂ) ^ (j + 1) / (((j : ℂ) + 1) ^ 2)) =
      ((Real.pi ^ 2 / 12 : ℝ) : ℂ) := by
    have hs := (TauCeti.Polylog.hasSum_polylog_two (z := (-1 : ℂ)) (by norm_num)).neg
    have hts := hs.tsum_eq
    rw [TauCeti.Polylog.polylog_two_neg_one, neg_neg] at hts
    push_cast
    rw [← hts]
    refine tsum_congr fun j ↦ ?_
    rw [one_pow, mul_one, pow_succ (-1 : ℂ) (j + 1), mul_neg_one, neg_div]
  have hsum_pair : Summable (fun k : ℕ ↦ (DirichletBeta.dirichletBetaPairTerm 2 k).re) :=
    (DirichletBeta.summable_dirichletBetaPairTerm (by norm_num : (0 : ℝ) < (2 : ℂ).re)).map
      Complex.reCLM Complex.continuous_re
  have hnonneg : ∀ k : ℕ, 0 ≤ (DirichletBeta.dirichletBetaPairTerm 2 k).re := fun k ↦ by
    rw [DirichletBeta.dirichletBetaPairTerm_def]
    have h41 : (0 : ℝ) < 4 * (k : ℝ) + 1 := by positivity
    have h43 : 4 * (k : ℝ) + 1 ≤ 4 * (k : ℝ) + 3 := by linarith
    have h1 : (1 / (4 * (k : ℂ) + 1) ^ (2 : ℂ)).re = 1 / (4 * (k : ℝ) + 1) ^ 2 := by
      rw [show (4 * (k : ℂ) + 1) = ((4 * (k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, ← Complex.ofReal_pow,
        one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    have h3 : (1 / (4 * (k : ℂ) + 3) ^ (2 : ℂ)).re = 1 / (4 * (k : ℝ) + 3) ^ 2 := by
      rw [show (4 * (k : ℂ) + 3) = ((4 * (k : ℝ) + 3 : ℝ) : ℂ) by push_cast; rfl,
        show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, ← Complex.ofReal_pow,
        one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    rw [Complex.sub_re, h1, h3, sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have h0_le : (8 / 9 : ℝ) ≤ DirichletBeta.catalanConstant := by
    have hle := hsum_pair.le_tsum 0 fun k _ ↦ hnonneg k
    have h0 : (DirichletBeta.dirichletBetaPairTerm 2 0).re = 8 / 9 := by
      rw [DirichletBeta.dirichletBetaPairTerm_zero]
      norm_num
    rw [h0] at hle
    rw [DirichletBeta.catalanConstant_def,
      ← DirichletBeta.tsum_dirichletBetaPairTerm_eq_dirichletBeta (by norm_num)]
    change (8 / 9 : ℝ) ≤ Complex.reCLM (∑' k : ℕ, DirichletBeta.dirichletBetaPairTerm 2 k)
    rw [Complex.reCLM.map_tsum (DirichletBeta.summable_dirichletBetaPairTerm (by norm_num))]
    exact hle
  have hpi_lt : Real.pi ^ 2 / 12 < 8 / 9 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  intro h
  rw [inverseTangentIntegral_one, hrhs] at h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re] at hre
  linarith

end Papers.arxiv_2205_09492
