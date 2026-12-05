module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07961.ExplicitFormulaMain
public import TauCeti.Analysis.Complex.Rectangle
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Conditional (RH/GRH/ERH) and Unconditional Truncated Riesz Explicit Formula Bounds

From the exact Riesz-smoothed explicit formula (`StandardLData.rieszPsi1C_exact_explicit_formula`),
this module derives the two main analytic estimates used in `arXiv:2202.07961`:

1. `StandardLData.exists_rieszPsi1_diff_bound_of_re_eq_half`: assuming all nontrivial zeros of
   `L.data.entireCompletion` lie on `Re s = 1/2`, both the backward and forward finite differences
   of `rieszPsi1C` with step `h = √x` satisfy
   `‖(ψ₁(u) - ψ₁(y)) / √x - m₁ * x‖ ≤ C * √x * log x * (log N + d * log x)` for all `x ≥ 4`.
2. `StandardLData.exists_rieszPsi1C_truncated_explicit_formula`: unconditionally, for `x ≥ 2` and
   `T ≥ 2`, `rieszPsi1C` equals `m₁ * x² / 2 - ∑_{|γ| ≤ T, ‖ρ‖ ≥ 1/2} m_ρ * x^(ρ+1)/(ρ(ρ+1))`
   up to `O(x^(3/2) * log(x + 2) * (log N + d) + x² * (log N + d * log(T + 2)) / T)`.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Complex MeasureTheory Filter Topology Real
open scoped BigOperators Interval

namespace Papers.arxiv_2202_07961

namespace StandardLData

/-! ### 1. Elementary FTC bounds and small-box residue estimate at `s = 0` -/

private lemma cpow_sub_div_eq_integral {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) {z : ℂ}
    (hz1 : z + 1 ≠ 0) :
    ((x : ℂ) ^ (z + 1) - (y : ℂ) ^ (z + 1)) / (z + 1) =
      ∫ u in y..x, (u : ℂ) ^ z := by
  have hderiv : ∀ u ∈ Set.uIcc y x,
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ (z + 1) / (z + 1)) ((u : ℂ) ^ z) u := by
    intro u hu
    rw [Set.uIcc_of_le hyx] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hy hu.1
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (z + 1))
        ((z + 1) * (u : ℂ) ^ ((z + 1) - 1)) u := by
      simpa using ((hasDerivAt_id (u : ℂ)).cpow_const (c := z + 1)
        (Or.inl (by simp [hu_pos]))).comp_ofReal
    have h3 := h2.div_const (z + 1)
    convert h3 using 1
    have : (z + 1) - 1 = z := by ring
    rw [this, mul_div_cancel_left₀ _ hz1]
  have hint : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ z) volume y x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hyx]
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hy hu.1
    exact ((hasDerivAt_id (u : ℂ)).cpow_const (c := z)
      (Or.inl (by simp [hu_pos]))).comp_ofReal.continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc, sub_div]

private lemma norm_rieszDiff_le {x y : ℝ} (hy : 0 < y) (hyx : y < x) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z + 1 ≠ 0) :
    ‖((x : ℂ) ^ (z + 1) - (y : ℂ) ^ (z + 1)) / (((x - y : ℝ) : ℂ) * z * (z + 1))‖ ≤
      max (y ^ z.re) (x ^ z.re) / ‖z‖ := by
  have hrewrite :
      ((x : ℂ) ^ (z + 1) - (y : ℂ) ^ (z + 1)) / (((x - y : ℝ) : ℂ) * z * (z + 1)) =
      (∫ u in y..x, (u : ℂ) ^ z) / (((x - y : ℝ) : ℂ) * z) := by
    rw [← cpow_sub_div_eq_integral hy hyx.le hz1]
    field_simp [hz1]
  rw [hrewrite, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hyx)]
  have hbd : ∀ u ∈ Set.uIoc y x, ‖(u : ℂ) ^ z‖ ≤ max (y ^ z.re) (x ^ z.re) := by
    intro u hu
    rw [Set.uIoc_of_le hyx.le] at hu
    have hu_pos : 0 < u := lt_trans hy hu.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    rcases le_total 0 z.re with hre | hre
    · exact (Real.rpow_le_rpow hu_pos.le hu.2 hre).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hy hu.1.le hre).trans (le_max_left _ _)
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [abs_of_pos (sub_pos.mpr hyx)] at hint_le
  have hpos : 0 < (x - y) * ‖z‖ := mul_pos (sub_pos.mpr hyx) (norm_pos_iff.mpr hz0)
  rw [div_le_div_iff₀ hpos (norm_pos_iff.mpr hz0)]
  nlinarith [norm_nonneg z]

/-- Integral bound for `(x^z - 1) / z` for `x ≥ 1` and `z ≠ 0` with `0 ≤ z.re`. -/
lemma norm_cpow_sub_one_div_le {x : ℝ} (hx : 1 ≤ x) {z : ℂ} (hz : z ≠ 0)
    (hre : 0 ≤ z.re) :
    ‖((x : ℂ) ^ z - 1) / z‖ ≤ x ^ z.re * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (Real.log x),
      HasDerivAt (fun t : ℝ => Complex.exp (z * (t : ℂ)))
        (z * Complex.exp (z * (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => z * (t : ℂ)) (z * 1) u :=
      (Complex.ofRealCLM.hasDerivAt).const_mul z
    simpa [mul_comm] using h1.cexp
  have hint : IntervalIntegrable (fun u : ℝ => z * Complex.exp (z * (u : ℂ))) volume 0
      (Real.log x) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hcpow : (x : ℂ) ^ z = Complex.exp (z * (Real.log x : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx0.ne'), Complex.ofReal_log hx0.le,
      mul_comm]
  have h0 : Complex.exp (z * ((0 : ℝ) : ℂ)) = 1 := by simp
  have hdiv : ((x : ℂ) ^ z - 1) / z =
      ∫ u in (0 : ℝ)..(Real.log x), Complex.exp (z * (u : ℂ)) := by
    rw [hcpow, ← h0, ← hftc, intervalIntegral.integral_const_mul, mul_div_cancel_left₀ _ hz]
  rw [hdiv]
  have hbd : ∀ u ∈ Set.uIoc (0 : ℝ) (Real.log x), ‖Complex.exp (z * (u : ℂ))‖ ≤ x ^ z.re := by
    intro u hu
    rw [Set.uIoc_of_le hlog_nn] at hu
    rw [Complex.norm_exp]
    have hre_zu : (z * (u : ℂ)).re = z.re * u := by simp
    rw [hre_zu, Real.rpow_def_of_pos hx0]
    exact Real.exp_le_exp.mpr (by
      rw [mul_comm (Real.log x)]; exact mul_le_mul_of_nonneg_left hu.2 hre)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simpa [sub_zero, abs_of_nonneg hlog_nn] using hle

/-- Small-box Cauchy integral bound for `residue (fun z => gammaPolarPart L z * g z) 0`. -/
theorem exists_norm_residue_gammaPolarPart_mul_zero_le :
    ∃ C_G : ℝ, 0 < C_G ∧ ∀ (L : StandardLData) (g : ℂ → ℂ) (M : ℝ), 0 ≤ M →
      (∀ z ∈ Rectangle (-(1 / 4 : ℝ) - (1 / 4 : ℝ) * I) ((1 / 4 : ℝ) + (1 / 4 : ℝ) * I),
        z ≠ 0 → AnalyticAt ℂ g z) →
      MeromorphicAt g 0 →
      (∀ z ∈ frontier (Rectangle (-(1 / 4 : ℝ) - (1 / 4 : ℝ) * I)
        ((1 / 4 : ℝ) + (1 / 4 : ℝ) * I)), ‖g z‖ ≤ M) →
      ‖TauCeti.Contour.residue (fun z => gammaPolarPart L z * g z) 0‖ ≤
        C_G * M * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ)) := by
  obtain ⟨C_γ, hCγ_pos, hCγ⟩ := exists_norm_logDeriv_gammaFactor_le
  let C_G : ℝ := (1 / Real.pi) * (C_γ * Real.log 3 + 1 + 8)
  refine ⟨C_G, by positivity, fun L g M hM hgan hgm hgM => ?_⟩
  set z₀ : ℂ := -(1 / 4 : ℝ) - (1 / 4 : ℝ) * I
  set w₀ : ℂ := (1 / 4 : ℝ) + (1 / 4 : ℝ) * I
  have hz₀_re : z₀.re = -(1 / 4 : ℝ) := by simp [z₀]
  have hz₀_im : z₀.im = -(1 / 4 : ℝ) := by simp [z₀]
  have hw₀_re : w₀.re = (1 / 4 : ℝ) := by simp [w₀]
  have hw₀_im : w₀.im = (1 / 4 : ℝ) := by simp [w₀]
  have hfr_info : ∀ s ∈ frontier (Rectangle z₀ w₀),
      s.re ∈ Set.Icc (-(1 / 2 : ℝ)) 2 ∧ (1 / 4 : ℝ) ≤ ‖s‖ ∧ (3 / 4 : ℝ) ≤ ‖s - 1‖ ∧
        |s.im| ≤ 1 / 4 := by
    intro s hs
    have hmem_rect : s ∈ Rectangle z₀ w₀ :=
      (Complex.isClosed_rectangle z₀ w₀).frontier_subset hs
    rw [Complex.mem_rectangle_iff (by rw [hz₀_re, hw₀_re]; norm_num)
      (by rw [hz₀_im, hw₀_im]; norm_num)] at hmem_rect
    rw [hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hmem_rect
    have hnorm : (1 / 4 : ℝ) ≤ ‖s‖ := by
      rw [Complex.frontier_rectangle, Set.mem_union] at hs
      rcases hs with ⟨_, him⟩ | ⟨hre, _⟩
      · simp only [hz₀_im, hw₀_im] at him
        have habs : |s.im| = 1 / 4 := by
          rcases him with h | h <;> rw [h] <;> norm_num
        linarith [Complex.abs_im_le_norm s]
      · simp only [hz₀_re, hw₀_re] at hre
        have habs : |s.re| = 1 / 4 := by
          rcases hre with h | h <;> rw [h] <;> norm_num
        linarith [Complex.abs_re_le_norm s]
    have hnorm1 : (3 / 4 : ℝ) ≤ ‖s - 1‖ := by
      have := Complex.abs_re_le_norm (s - 1)
      have hre1 : (s - 1).re = s.re - 1 := by simp
      rw [hre1, abs_of_neg (by linarith [hmem_rect.1.2])] at this
      linarith [hmem_rect.1.2]
    exact ⟨⟨by linarith [hmem_rect.1.1], by linarith [hmem_rect.1.2]⟩, hnorm, hnorm1,
      abs_le.mpr ⟨hmem_rect.2.1, hmem_rect.2.2⟩⟩
  have hGP_fr : ∀ s ∈ frontier (Rectangle z₀ w₀),
      ‖gammaPolarPart L s‖ ≤ (C_γ * Real.log 3 + 1 + 8) *
        (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ)) := by
    intro s hs
    obtain ⟨hre, hns, hns1, him⟩ := hfr_info s hs
    have hs0 : s ≠ 0 := fun h => by subst h; simp at hns; linarith
    have hs1 : s ≠ 1 := fun h => by subst h; simp at hns1; linarith
    have hpol : ‖logDeriv (fun w => L.data.polarPolynomial.eval w) s‖ ≤ 8 := by
      rw [L.logDeriv_polarPolynomial_eq hs0 hs1, norm_mul, Complex.norm_natCast]
      have hpo : (L.poleOrderAtOne : ℝ) ≤ 1 := by
        rcases L.polarOrder_cases with h | h <;> simp [poleOrderAtOne_eq, h]
      calc (L.poleOrderAtOne : ℝ) * ‖s⁻¹ + (s - 1)⁻¹‖
          ≤ 1 * (‖s‖⁻¹ + ‖s - 1‖⁻¹) :=
            mul_le_mul hpo (by simpa [norm_inv] using norm_add_le s⁻¹ (s - 1)⁻¹)
              (norm_nonneg _) zero_le_one
        _ ≤ (1 / 4 : ℝ)⁻¹ + (3 / 4 : ℝ)⁻¹ := by rw [one_mul]; gcongr
        _ ≤ 8 := by norm_num
    have hgam : ‖logDeriv L.data.gammaFactor s‖ ≤ C_γ * Real.log 3 * (L.data.degree : ℝ) := by
      have h1 := hCγ L s hre hns
      have hlog3 : Real.log (|s.im| + 2) ≤ Real.log 3 :=
        Real.log_le_log (by positivity) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left hlog3
        (mul_nonneg hCγ_pos.le (Nat.cast_nonneg L.data.degree))
      linarith
    have hcond : ‖(Real.log (L.data.conductor : ℕ) : ℂ) / 2‖ ≤
        Real.log (L.data.conductor : ℕ) := by
      have hnn := Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn, Complex.norm_ofNat]
      linarith
    have hdeg1 : (1 : ℝ) ≤ L.data.degree := Nat.one_le_cast.mpr L.hasDirichlet.degree_pos
    have hlogN_nn : 0 ≤ Real.log (L.data.conductor : ℕ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
    rw [gammaPolarPart_eq]
    have htri := norm_add_le (logDeriv (fun w => L.data.polarPolynomial.eval w) s +
      (Real.log (L.data.conductor : ℕ) : ℂ) / 2) (logDeriv L.data.gammaFactor s)
    have htri2 := norm_add_le (logDeriv (fun w => L.data.polarPolynomial.eval w) s)
      ((Real.log (L.data.conductor : ℕ) : ℂ) / 2)
    have hlog3_nn : 0 ≤ C_γ * Real.log 3 :=
      mul_nonneg hCγ_pos.le (Real.log_nonneg (by norm_num))
    nlinarith
  have hexU : ∃ U : Set ℂ, IsOpen U ∧ Rectangle z₀ w₀ ⊆ U ∧
      (∀ z ∈ U, -(3 / 4 : ℝ) < z.re ∧ z ≠ 1) ∧
      DifferentiableOn ℂ (fun z => gammaPolarPart L z * g z) (U \ {0}) := by
    have hloc : ∀ z ∈ Rectangle z₀ w₀, ∃ r > 0,
        Metric.ball z r ⊆ {w : ℂ | -(3 / 4 : ℝ) < w.re ∧ w ≠ 1} ∧
        ∀ w ∈ Metric.ball z r, w ≠ 0 → DifferentiableAt ℂ g w := by
      intro z hz
      rw [Complex.mem_rectangle_iff (by rw [hz₀_re, hw₀_re]; norm_num)
        (by rw [hz₀_im, hw₀_im]; norm_num)] at hz
      rw [hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hz
      by_cases hz0 : z = 0
      · subst hz0
        have hev_an : ∀ᶠ w in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ g w := hgm.eventually_analyticAt
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev_an
        refine ⟨min r (1 / 4), lt_min hr (by norm_num), fun w hw => ?_, fun w hw hw0 => ?_⟩
        · rw [Metric.mem_ball, dist_zero_right] at hw
          have hre_w : |w.re| < 1 / 4 :=
            (Complex.abs_re_le_norm w).trans_lt (hw.trans_le (min_le_right _ _))
          rw [abs_lt] at hre_w
          exact ⟨by linarith, fun h1 => by subst h1; norm_num at hre_w⟩
        · rw [Metric.mem_ball] at hw
          exact (hball ⟨hw.trans_le (min_le_left _ _), hw0⟩).differentiableAt
      · have han_z : AnalyticAt ℂ g z := hgan z (by
          rw [Complex.mem_rectangle_iff (by rw [hz₀_re, hw₀_re]; norm_num)
            (by rw [hz₀_im, hw₀_im]; norm_num), hz₀_re, hw₀_re, hz₀_im, hw₀_im]; exact hz) hz0
        have hev_an : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ g w := han_z.eventually_analyticAt
        rw [Metric.eventually_nhds_iff] at hev_an
        obtain ⟨r, hr, hball⟩ := hev_an
        refine ⟨min r (1 / 4), lt_min hr (by norm_num), fun w hw => ?_, fun w hw _ => ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm] at hw
          have hre_d : |(w - z).re| < 1 / 4 :=
            (Complex.abs_re_le_norm (w - z)).trans_lt (hw.trans_le (min_le_right _ _))
          simp only [sub_re, abs_lt] at hre_d
          exact ⟨by linarith [hz.1.1], fun h1 => by subst h1; simp at hre_d; linarith [hz.1.2]⟩
        · rw [Metric.mem_ball] at hw
          exact (hball (hw.trans_le (min_le_left _ _))).differentiableAt
    choose r hr hsub hdiff using hloc
    let U : Set ℂ := ⋃ (z : ℂ) (hz : z ∈ Rectangle z₀ w₀), Metric.ball z (r z hz)
    refine ⟨U, isOpen_iUnion fun z => isOpen_iUnion fun _ => Metric.isOpen_ball, fun z hz =>
        Set.mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball_self (hr z hz)⟩,
      fun w hw => by
        rcases Set.mem_iUnion₂.mp hw with ⟨z, hz, hwz⟩
        exact hsub z hz hwz,
      fun w hw => ?_⟩
    rcases Set.mem_iUnion₂.mp hw.1 with ⟨z, hz, hwz⟩
    have hw0 : w ≠ 0 := Set.notMem_singleton_iff.mp hw.2
    have hre1 := hsub z hz hwz
    exact ((L.analyticAt_gammaPolarPart_of_re_gt hre1.1 hw0 hre1.2).differentiableAt.mul
      (hdiff z hz w hwz hw0)).differentiableWithinAt
  obtain ⟨U, hU_open, hU_sub, _, hU_diff⟩ := hexU
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous (U := U)
    (S := ({0} : Finset ℂ)) hU_open (by simpa using hU_diff)
    (fun s hs _ => by
      rw [Finset.mem_singleton.mp hs]
      exact L.meromorphicAt_gammaPolarPart_zero.mul hgm)
    (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
    (fun t _ => hU_sub (Complex.rectBoundary_mem_rectangle t))
    (by rw [Complex.rectBoundary_zero, Complex.rectBoundary_four])
    (fun t _ hmem => by
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hmem
      have hfr := Complex.rectBoundary_mem_frontier (z := z₀) (w := w₀) t
      have := (hfr_info _ hfr).2.1
      rw [hmem, norm_zero] at this; linarith)
    (TauCeti.Contour.isNullHomologous_rectBoundary hU_sub)
  have hw0_1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 0 = 1 :=
    TauCeti.Contour.windingNumber_rectBoundary_eq_one
      ⟨by rw [hz₀_re, hw₀_re]; constructor <;> norm_num,
       by rw [hz₀_im, hw₀_im]; constructor <;> norm_num⟩
  have hcont_fr : ContinuousOn (fun z => gammaPolarPart L z * g z)
      (frontier (Rectangle z₀ w₀)) := by
    intro s hs
    have hs_mem : s ∈ U \ {0} :=
      ⟨hU_sub ((Complex.isClosed_rectangle z₀ w₀).frontier_subset hs), by
        intro h0; rw [Set.mem_singleton_iff.mp h0] at hs
        have := (hfr_info 0 hs).2.1; simp at this; linarith⟩
    exact (hU_diff.continuousOn s hs_mem).mono fun w hw =>
      ⟨hU_sub ((Complex.isClosed_rectangle z₀ w₀).frontier_subset hw), by
        intro h0; rw [Set.mem_singleton_iff.mp h0] at hw
        have := (hfr_info 0 hw).2.1; simp at this; linarith⟩
  rw [Complex.integral_rectBoundary hcont_fr] at hres
  simp only [Finset.sum_singleton, hw0_1, one_mul, hz₀_re, hz₀_im, hw₀_re, hw₀_im,
    smul_eq_mul] at hres
  set K : ℝ := (C_γ * Real.log 3 + 1 + 8) *
    (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ)) * M
  have hbd_fr : ∀ s ∈ frontier (Rectangle z₀ w₀), ‖gammaPolarPart L s * g s‖ ≤ K := fun s hs => by
    rw [norm_mul]
    exact mul_le_mul (hGP_fr s hs) (hgM s hs) (norm_nonneg _) (by positivity)
  have h_edge_h : ∀ y : ℝ, (y = -(1 / 4 : ℝ) ∨ y = (1 / 4 : ℝ)) →
      ‖∫ σ in (-(1 / 4 : ℝ))..(1 / 4 : ℝ),
        gammaPolarPart L ((σ : ℂ) + y * I) * g ((σ : ℂ) + y * I)‖ ≤ (1 / 2 : ℝ) * K := by
    intro y hy
    have h1 : ‖∫ σ in (-(1 / 4 : ℝ))..(1 / 4 : ℝ),
        gammaPolarPart L ((σ : ℂ) + y * I) * g ((σ : ℂ) + y * I)‖ ≤
        K * |(1 / 4 : ℝ) - -(1 / 4 : ℝ)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => by
        rw [Set.uIoc_of_le (by norm_num : -(1 / 4 : ℝ) ≤ 1 / 4)] at hσ
        refine hbd_fr _ ?_
        rw [Complex.frontier_rectangle]
        left
        rw [Complex.mem_reProdIm]
        refine ⟨?_, ?_⟩
        · rw [hz₀_re, hw₀_re, Set.uIcc_of_le (by norm_num)]
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero]
          exact ⟨hσ.1.le, hσ.2⟩
        · simp only [hz₀_im, hw₀_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
            mul_zero, add_zero, zero_add, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact hy
    have habs : |(1 / 4 : ℝ) - -(1 / 4 : ℝ)| = 1 / 2 := by norm_num
    rw [habs] at h1; linarith
  have h_edge_v : ∀ x : ℝ, (x = -(1 / 4 : ℝ) ∨ x = (1 / 4 : ℝ)) →
      ‖∫ t in (-(1 / 4 : ℝ))..(1 / 4 : ℝ),
        gammaPolarPart L ((x : ℂ) + t * I) * g ((x : ℂ) + t * I)‖ ≤ (1 / 2 : ℝ) * K := by
    intro x hx
    have h1 : ‖∫ t in (-(1 / 4 : ℝ))..(1 / 4 : ℝ),
        gammaPolarPart L ((x : ℂ) + t * I) * g ((x : ℂ) + t * I)‖ ≤
        K * |(1 / 4 : ℝ) - -(1 / 4 : ℝ)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
        rw [Set.uIoc_of_le (by norm_num : -(1 / 4 : ℝ) ≤ 1 / 4)] at ht
        refine hbd_fr _ ?_
        rw [Complex.frontier_rectangle]
        right
        rw [Complex.mem_reProdIm]
        refine ⟨?_, ?_⟩
        · simp only [hz₀_re, hw₀_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_zero, add_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact hx
        · rw [hz₀_im, hw₀_im, Set.uIcc_of_le (by norm_num)]
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add]
          exact ⟨ht.1.le, ht.2⟩
    have habs : |(1 / 4 : ℝ) - -(1 / 4 : ℝ)| = 1 / 2 := by norm_num
    rw [habs] at h1; linarith
  have h2piI : ‖(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hres_norm :
      2 * Real.pi * ‖TauCeti.Contour.residue (fun z => gammaPolarPart L z * g z) 0‖ ≤ 2 * K := by
    rw [← h2piI, ← norm_mul, ← hres]
    have h1 := h_edge_h (-(1 / 4)) (Or.inl rfl)
    have h2 := h_edge_h (1 / 4) (Or.inr rfl)
    have h3 := h_edge_v (1 / 4) (Or.inr rfl)
    have h4 := h_edge_v (-(1 / 4)) (Or.inl rfl)
    have htri1 := norm_sub_le ((∫ x in (-(1 / 4 : ℝ))..(1 / 4),
        gammaPolarPart L ((x : ℂ) + (-(1 / 4 : ℝ) : ℝ) * I) *
          g ((x : ℂ) + (-(1 / 4 : ℝ) : ℝ) * I)) -
      (∫ x in (-(1 / 4 : ℝ))..(1 / 4),
        gammaPolarPart L ((x : ℂ) + (1 / 4 : ℝ) * I) * g ((x : ℂ) + (1 / 4 : ℝ) * I)) +
      I * (∫ y in (-(1 / 4 : ℝ))..(1 / 4),
        gammaPolarPart L ((1 / 4 : ℝ) + y * I) * g ((1 / 4 : ℝ) + y * I)))
      (I * (∫ y in (-(1 / 4 : ℝ))..(1 / 4),
        gammaPolarPart L ((-(1 / 4 : ℝ) : ℂ) + y * I) * g ((-(1 / 4 : ℝ) : ℂ) + y * I)))
    have htri2 := norm_add_le ((∫ x in (-(1 / 4 : ℝ))..(1 / 4),
        gammaPolarPart L ((x : ℂ) + (-(1 / 4 : ℝ) : ℝ) * I) *
          g ((x : ℂ) + (-(1 / 4 : ℝ) : ℝ) * I)) -
      (∫ x in (-(1 / 4 : ℝ))..(1 / 4),
        gammaPolarPart L ((x : ℂ) + (1 / 4 : ℝ) * I) * g ((x : ℂ) + (1 / 4 : ℝ) * I)))
      (I * (∫ y in (-(1 / 4 : ℝ))..(1 / 4),
        gammaPolarPart L ((1 / 4 : ℝ) + y * I) * g ((1 / 4 : ℝ) + y * I)))
    have htri3 := norm_sub_le (∫ x in (-(1 / 4 : ℝ))..(1 / 4),
        gammaPolarPart L ((x : ℂ) + (-(1 / 4 : ℝ) : ℝ) * I) *
          g ((x : ℂ) + (-(1 / 4 : ℝ) : ℝ) * I))
      (∫ x in (-(1 / 4 : ℝ))..(1 / 4),
        gammaPolarPart L ((x : ℂ) + (1 / 4 : ℝ) * I) * g ((x : ℂ) + (1 / 4 : ℝ) * I))
    simp only [norm_mul, Complex.norm_I, one_mul, ofReal_neg, ofReal_div, ofReal_one,
      ofReal_ofNat] at htri1 htri2 htri3 h1 h2 h3 h4 ⊢
    linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  calc ‖TauCeti.Contour.residue (fun z => gammaPolarPart L z * g z) 0‖
      ≤ (2 * K) / (2 * Real.pi) := (le_div_iff₀' hpi).mpr hres_norm
    _ = C_G * M * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ)) := by
        dsimp only [C_G, K]; field_simp [Real.pi_ne_zero]

/-! ### 2. Band-summation helpers for zero sums -/

/-- Sum of `m_ρ / (1 + |ρ.im|)` over `|ρ.im| ≤ T` (for `T ≥ 1`). -/
theorem exists_sum_zeroOrder_div_one_add_abs_le :
    ∃ C_B1 : ℝ, 0 < C_B1 ∧ ∀ (L : StandardLData) {T : ℝ}, 1 ≤ T →
      ∑ ρ ∈ L.zeroFinset T, (L.zeroOrder ρ : ℝ) / (1 + |ρ.im|) ≤
        C_B1 * Real.log (T + 2) *
          (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (T + 2)) := by
  obtain ⟨C_Z, hCZ_pos, hCZ⟩ := exists_sum_zeroOrder_div_one_add_sq_le
  refine ⟨16 * C_Z, by positivity, fun L T hT => ?_⟩
  set N : ℕ := ⌊T⌋₊ + 1
  have hpart : ∑ ρ ∈ L.zeroFinset T, (L.zeroOrder ρ : ℝ) / (1 + |ρ.im|) =
      ∑ k ∈ Finset.range N, ∑ ρ ∈ (L.zeroFinset T).filter (fun ρ => ⌊|ρ.im|⌋₊ = k),
        (L.zeroOrder ρ : ℝ) / (1 + |ρ.im|) := by
    rw [Finset.sum_fiberwise_of_maps_to]
    intro ρ hρ
    rw [Finset.mem_range]
    have hle := ((L.mem_zeroFinset_iff T ρ).mp hρ).2
    exact Nat.lt_succ_of_le (Nat.floor_mono hle)
  rw [hpart]
  set B : ℝ := Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (T + 2)
  have hB_nn : 0 ≤ B := add_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith)))
  have hband : ∀ k ∈ Finset.range N,
      ∑ ρ ∈ (L.zeroFinset T).filter (fun ρ => ⌊|ρ.im|⌋₊ = k),
        (L.zeroOrder ρ : ℝ) / (1 + |ρ.im|) ≤
      4 * C_Z * B / ((k : ℝ) + 1) := by
    intro k hk
    set Bk := (L.zeroFinset T).filter (fun ρ => ⌊|ρ.im|⌋₊ = k)
    have hsum_ord : ∑ ρ ∈ Bk, (L.zeroOrder ρ : ℝ) ≤ 4 * C_Z * B := by
      have hsplit : Bk = (Bk.filter fun ρ => 0 ≤ ρ.im) ∪ (Bk.filter fun ρ => ρ.im < 0) := by
        ext ρ; simp only [Finset.mem_union, Finset.mem_filter]
        by_cases h : 0 ≤ ρ.im
        · simp [h, not_lt.mpr h]
        · simp [h, lt_of_not_ge h]
      have hdisj : Disjoint (Bk.filter fun ρ => 0 ≤ ρ.im) (Bk.filter fun ρ => ρ.im < 0) := by
        rw [Finset.disjoint_left]; intro ρ h1 h2; simp only [Finset.mem_filter] at h1 h2; linarith
      rw [hsplit, Finset.sum_union hdisj]
      have hk_le : (k : ℝ) ≤ T := by
        have hlt : k < ⌊T⌋₊ + 1 := Finset.mem_range.mp hk
        exact (Nat.cast_le.mpr (Nat.le_of_lt_succ hlt)).trans (Nat.floor_le (by linarith))
      have hlogk : Real.log ((k : ℝ) + 2) ≤ Real.log (T + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      have hpos_part : ∑ ρ ∈ Bk.filter (fun ρ => 0 ≤ ρ.im), (L.zeroOrder ρ : ℝ) ≤ 2 * C_Z * B := by
        have h1 := hCZ L (k : ℝ) (Bk.filter fun ρ => 0 ≤ ρ.im)
        have hle : ∑ ρ ∈ Bk.filter (fun ρ => 0 ≤ ρ.im), (L.zeroOrder ρ : ℝ) ≤
            2 * ∑ ρ ∈ Bk.filter (fun ρ => 0 ≤ ρ.im),
              (L.zeroOrder ρ : ℝ) / (1 + ((k : ℝ) - ρ.im) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ρ hρ => ?_
          simp only [Finset.mem_filter, Bk] at hρ
          have hlo : (k : ℝ) ≤ ρ.im := by
            have := Nat.floor_le (abs_nonneg ρ.im)
            rw [hρ.1.2, abs_of_nonneg hρ.2] at this; exact this
          have hhi : ρ.im < (k : ℝ) + 1 := by
            have := Nat.lt_floor_add_one |ρ.im|
            rw [hρ.1.2, abs_of_nonneg hρ.2] at this; exact this
          have hsq : 1 + ((k : ℝ) - ρ.im) ^ 2 ≤ 2 := by nlinarith
          rw [mul_div_assoc', le_div_iff₀ (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) (L.zeroOrder ρ)]
        rw [abs_of_nonneg (Nat.cast_nonneg k)] at h1
        have hB_k : Real.log (L.data.conductor : ℕ) +
            (L.data.degree : ℝ) * Real.log ((k : ℝ) + 2) ≤ B := by
          dsimp only [B]; gcongr
        nlinarith
      have hneg_part : ∑ ρ ∈ Bk.filter (fun ρ => ρ.im < 0), (L.zeroOrder ρ : ℝ) ≤ 2 * C_Z * B := by
        have h1 := hCZ L (-(k : ℝ)) (Bk.filter fun ρ => ρ.im < 0)
        have hle : ∑ ρ ∈ Bk.filter (fun ρ => ρ.im < 0), (L.zeroOrder ρ : ℝ) ≤
            2 * ∑ ρ ∈ Bk.filter (fun ρ => ρ.im < 0),
              (L.zeroOrder ρ : ℝ) / (1 + (-(k : ℝ) - ρ.im) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ρ hρ => ?_
          simp only [Finset.mem_filter, Bk] at hρ
          have hlo : (k : ℝ) ≤ -ρ.im := by
            have := Nat.floor_le (abs_nonneg ρ.im)
            rw [hρ.1.2, abs_of_neg hρ.2] at this; exact this
          have hhi : -ρ.im < (k : ℝ) + 1 := by
            have := Nat.lt_floor_add_one |ρ.im|
            rw [hρ.1.2, abs_of_neg hρ.2] at this; exact this
          have hsq : 1 + (-(k : ℝ) - ρ.im) ^ 2 ≤ 2 := by nlinarith
          rw [mul_div_assoc', le_div_iff₀ (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) (L.zeroOrder ρ)]
        rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)] at h1
        have hB_k : Real.log (L.data.conductor : ℕ) +
            (L.data.degree : ℝ) * Real.log ((k : ℝ) + 2) ≤ B := by
          dsimp only [B]; gcongr
        nlinarith
      linarith
    calc ∑ ρ ∈ Bk, (L.zeroOrder ρ : ℝ) / (1 + |ρ.im|)
        ≤ ∑ ρ ∈ Bk, (L.zeroOrder ρ : ℝ) / ((k : ℝ) + 1) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          have hfl : ⌊|ρ.im|⌋₊ = k := (Finset.mem_filter.mp hρ).2
          have hle : (k : ℝ) ≤ |ρ.im| := by rw [← hfl]; exact Nat.floor_le (abs_nonneg _)
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
      _ = (∑ ρ ∈ Bk, (L.zeroOrder ρ : ℝ)) / ((k : ℝ) + 1) := (Finset.sum_div _ _ _).symm
      _ ≤ 4 * C_Z * B / ((k : ℝ) + 1) := div_le_div_of_nonneg_right hsum_ord (by positivity)
  have hharm : ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ ≤ 4 * Real.log (T + 2) := by
    have h1 : ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ ≤ 1 + Real.log N := by
      induction N with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ]
          rcases m with _ | m
          · simp
          · have hstep : ((m + 1 : ℕ) + 1 : ℝ)⁻¹ ≤
                Real.log ((m + 1 : ℕ) + 1 : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
              have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
              have hm2 : (0 : ℝ) < (m + 1 : ℕ) + 1 := by positivity
              rw [← Real.log_div hm2.ne' hm1.ne']
              have hinv := Real.one_sub_inv_le_log_of_pos (div_pos hm2 hm1)
              have heq : 1 - (((m + 1 : ℕ) + 1 : ℝ) / (m + 1 : ℕ))⁻¹ =
                  ((m + 1 : ℕ) + 1 : ℝ)⁻¹ := by
                field_simp [hm1.ne', hm2.ne']; ring
              rwa [heq] at hinv
            have ih' := ih
            push_cast at ih' hstep ⊢
            linarith
    have hN_le : (N : ℝ) ≤ T + 2 := by
      have : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le (by linarith)
      simp only [N, Nat.cast_add, Nat.cast_one]; linarith
    have hlogN : Real.log N ≤ Real.log (T + 2) :=
      Real.log_le_log (by positivity) hN_le
    have h1_le : (1 : ℝ) ≤ Real.log (T + 2) := by
      have : Real.exp 1 ≤ T + 2 := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (T + 2) := Real.log_le_log (Real.exp_pos 1) this
    linarith
  calc ∑ k ∈ Finset.range N, ∑ ρ ∈ (L.zeroFinset T).filter (fun ρ => ⌊|ρ.im|⌋₊ = k),
          (L.zeroOrder ρ : ℝ) / (1 + |ρ.im|)
      ≤ ∑ k ∈ Finset.range N, 4 * C_Z * B / ((k : ℝ) + 1) := Finset.sum_le_sum hband
    _ = 4 * C_Z * B * ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ := by
        simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    _ ≤ 4 * C_Z * B * (4 * Real.log (T + 2)) := mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = 16 * C_Z * Real.log (T + 2) * B := by ring

/-- Tail sum of `m_ρ / (ρ.im)^2` over `|ρ.im| > T` (for `T ≥ 1`). -/
theorem exists_tsum_zeroOrder_div_im_sq_tail_le :
    ∃ C_B2 : ℝ, 0 < C_B2 ∧ ∀ (L : StandardLData) {T : ℝ}, 1 ≤ T →
      (∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        if T < |(ρ : ℂ).im| then (L.zeroOrder ρ : ℝ) / (ρ : ℂ).im ^ 2 else 0) ≤
        C_B2 * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (T + 2)) / T := by
  obtain ⟨C_Z, hCZ_pos, hCZ⟩ := exists_sum_zeroOrder_div_one_add_sq_le
  obtain ⟨_, _, hCZ_tsum⟩ := exists_tsum_zeroOrder_div_one_add_sq_le
  refine ⟨128 * C_Z, by positivity, fun L T hT => ?_⟩
  have hsum_full : Summable
      (fun ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
        if T < |(ρ : ℂ).im| then (L.zeroOrder ρ : ℝ) / (ρ : ℂ).im ^ 2 else 0) := by
    obtain ⟨hsum0, _⟩ := hCZ_tsum L 0
    refine Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun ρ => ?_)
      (hsum0.mul_left 2)
    split_ifs with h
    · have him1 : (1 : ℝ) < |(ρ : ℂ).im| := lt_of_le_of_lt hT h
      have hsq1 : (1 : ℝ) ≤ (ρ : ℂ).im ^ 2 := by rw [← sq_abs]; nlinarith
      have hsq : 1 + (0 - (ρ : ℂ).im) ^ 2 ≤ 2 * (ρ : ℂ).im ^ 2 := by linarith
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (L.zeroOrder ρ)]
    · positivity
  refine hsum_full.tsum_le_of_sum_le fun F => ?_
  set S : Finset ℂ := (F.map ⟨Subtype.val, Subtype.val_injective⟩).filter fun ρ => T < |ρ.im|
  have hF_eq : ∑ ρ ∈ F, (if T < |(ρ : ℂ).im| then (L.zeroOrder ρ : ℝ) / (ρ : ℂ).im ^ 2 else 0) =
      ∑ ρ ∈ S, (L.zeroOrder ρ : ℝ) / ρ.im ^ 2 := by
    rw [Finset.sum_filter, Finset.sum_map]; rfl
  rw [hF_eq]
  by_cases hS : S.Nonempty
  · set K_max : ℕ := S.sup' hS (fun ρ => ⌊|ρ.im|⌋₊) + 1
    set K_min : ℕ := ⌊T⌋₊
    have hKmin_pos : 1 ≤ K_min := Nat.le_floor (by simpa using hT)
    have hKmin_r : (1 : ℝ) ≤ K_min := Nat.one_le_cast.mpr hKmin_pos
    have hpart : ∑ ρ ∈ S, (L.zeroOrder ρ : ℝ) / ρ.im ^ 2 =
        ∑ k ∈ Finset.Ico K_min K_max, ∑ ρ ∈ S.filter (fun ρ => ⌊|ρ.im|⌋₊ = k),
          (L.zeroOrder ρ : ℝ) / ρ.im ^ 2 := by
      rw [Finset.sum_fiberwise_of_maps_to]
      intro ρ hρ
      rw [Finset.mem_Ico]
      have hT_lt : T < |ρ.im| := (Finset.mem_filter.mp hρ).2
      exact ⟨Nat.floor_mono hT_lt.le,
        Nat.lt_succ_of_le (Finset.le_sup' (fun u => ⌊|u.im|⌋₊) hρ)⟩
    rw [hpart]
    have hband : ∀ k ∈ Finset.Ico K_min K_max,
        ∑ ρ ∈ S.filter (fun ρ => ⌊|ρ.im|⌋₊ = k), (L.zeroOrder ρ : ℝ) / ρ.im ^ 2 ≤
          4 * C_Z * (Real.log (L.data.conductor : ℕ) +
            (L.data.degree : ℝ) * Real.log ((k : ℝ) + 2)) / (k : ℝ) ^ 2 := by
      intro k hk
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (le_trans hKmin_pos (Finset.mem_Ico.mp hk).1)
      set Bk := S.filter (fun ρ => ⌊|ρ.im|⌋₊ = k)
      have hsum_ord : ∑ ρ ∈ Bk, (L.zeroOrder ρ : ℝ) ≤
          4 * C_Z * (Real.log (L.data.conductor : ℕ) +
            (L.data.degree : ℝ) * Real.log ((k : ℝ) + 2)) := by
        have hsplit : Bk = (Bk.filter fun ρ => 0 ≤ ρ.im) ∪ (Bk.filter fun ρ => ρ.im < 0) := by
          ext ρ; simp only [Finset.mem_union, Finset.mem_filter]
          by_cases h : 0 ≤ ρ.im
          · simp [h, not_lt.mpr h]
          · simp [h, lt_of_not_ge h]
        have hdisj : Disjoint (Bk.filter fun ρ => 0 ≤ ρ.im) (Bk.filter fun ρ => ρ.im < 0) := by
          rw [Finset.disjoint_left]; intro ρ h1 h2; simp only [Finset.mem_filter] at h1 h2; linarith
        rw [hsplit, Finset.sum_union hdisj]
        have hpos_p : ∑ ρ ∈ Bk.filter (fun ρ => 0 ≤ ρ.im), (L.zeroOrder ρ : ℝ) ≤
            2 * C_Z * (Real.log (L.data.conductor : ℕ) +
              (L.data.degree : ℝ) * Real.log ((k : ℝ) + 2)) := by
          have h1 := hCZ L (k : ℝ) (Bk.filter fun ρ => 0 ≤ ρ.im)
          rw [abs_of_nonneg (Nat.cast_nonneg k)] at h1
          have hle : ∑ ρ ∈ Bk.filter (fun ρ => 0 ≤ ρ.im), (L.zeroOrder ρ : ℝ) ≤
              2 * ∑ ρ ∈ Bk.filter (fun ρ => 0 ≤ ρ.im),
                (L.zeroOrder ρ : ℝ) / (1 + ((k : ℝ) - ρ.im) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ρ hρ => ?_
            simp only [Finset.mem_filter, Bk] at hρ
            have hlo : (k : ℝ) ≤ ρ.im := by
              have := Nat.floor_le (abs_nonneg ρ.im)
              rw [hρ.1.2, abs_of_nonneg hρ.2] at this; exact this
            have hhi : ρ.im < (k : ℝ) + 1 := by
              have := Nat.lt_floor_add_one |ρ.im|
              rw [hρ.1.2, abs_of_nonneg hρ.2] at this; exact this
            have hsq : 1 + ((k : ℝ) - ρ.im) ^ 2 ≤ 2 := by nlinarith
            rw [mul_div_assoc', le_div_iff₀ (by positivity)]
            nlinarith [Nat.cast_nonneg (α := ℝ) (L.zeroOrder ρ)]
          linarith
        have hneg_p : ∑ ρ ∈ Bk.filter (fun ρ => ρ.im < 0), (L.zeroOrder ρ : ℝ) ≤
            2 * C_Z * (Real.log (L.data.conductor : ℕ) +
              (L.data.degree : ℝ) * Real.log ((k : ℝ) + 2)) := by
          have h1 := hCZ L (-(k : ℝ)) (Bk.filter fun ρ => ρ.im < 0)
          rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)] at h1
          have hle : ∑ ρ ∈ Bk.filter (fun ρ => ρ.im < 0), (L.zeroOrder ρ : ℝ) ≤
              2 * ∑ ρ ∈ Bk.filter (fun ρ => ρ.im < 0),
                (L.zeroOrder ρ : ℝ) / (1 + (-(k : ℝ) - ρ.im) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ρ hρ => ?_
            simp only [Finset.mem_filter, Bk] at hρ
            have hlo : (k : ℝ) ≤ -ρ.im := by
              have := Nat.floor_le (abs_nonneg ρ.im)
              rw [hρ.1.2, abs_of_neg hρ.2] at this; exact this
            have hhi : -ρ.im < (k : ℝ) + 1 := by
              have := Nat.lt_floor_add_one |ρ.im|
              rw [hρ.1.2, abs_of_neg hρ.2] at this; exact this
            have hsq : 1 + (-(k : ℝ) - ρ.im) ^ 2 ≤ 2 := by nlinarith
            rw [mul_div_assoc', le_div_iff₀ (by positivity)]
            nlinarith [Nat.cast_nonneg (α := ℝ) (L.zeroOrder ρ)]
          linarith
        linarith
      calc ∑ ρ ∈ Bk, (L.zeroOrder ρ : ℝ) / ρ.im ^ 2
          ≤ ∑ ρ ∈ Bk, (L.zeroOrder ρ : ℝ) / (k : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            have hfl : ⌊|ρ.im|⌋₊ = k := (Finset.mem_filter.mp hρ).2
            have hle : (k : ℝ) ≤ |ρ.im| := by rw [← hfl]; exact Nat.floor_le (abs_nonneg _)
            have hsq : (k : ℝ) ^ 2 ≤ ρ.im ^ 2 := by
              rw [← sq_abs ρ.im]; exact sq_le_sq' (by linarith) hle
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hsq
        _ = (∑ ρ ∈ Bk, (L.zeroOrder ρ : ℝ)) / (k : ℝ) ^ 2 := (Finset.sum_div _ _ _).symm
        _ ≤ _ := div_le_div_of_nonneg_right hsum_ord (by positivity)
    have hT_le_2K : T ≤ 2 * (K_min : ℝ) := by
      have := Nat.lt_floor_add_one T; linarith
    have htail_1 : ∑ k ∈ Finset.Ico K_min K_max, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 4 / T := by
      have htel : ∀ k : ℕ, 1 ≤ k →
          (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
        intro k hk1
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        have hk1_ge : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
        rw [div_sub_div _ _ hk_pos.ne' (by positivity), mul_div_assoc',
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hsum_tel : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
          ∑ k ∈ Finset.Ico a b, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) = 1 / (a : ℝ) - 1 / (b : ℝ) := by
        intro a b _ hab
        induction b with
        | zero =>
            have ha0 : a = 0 := by omega
            subst ha0; simp
        | succ m ih =>
            by_cases h : a = m + 1
            · subst h; simp
            · have ham : a ≤ m := by omega
              rw [Finset.sum_Ico_succ_top ham, ih ham]; push_cast; ring
      by_cases hle : K_min ≤ K_max
      · calc ∑ k ∈ Finset.Ico K_min K_max, (1 : ℝ) / (k : ℝ) ^ 2
            ≤ ∑ k ∈ Finset.Ico K_min K_max, 2 * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) :=
              Finset.sum_le_sum fun k hk => htel k (le_trans hKmin_pos (Finset.mem_Ico.mp hk).1)
          _ = 2 * (1 / (K_min : ℝ) - 1 / (K_max : ℝ)) := by
              rw [← Finset.mul_sum, hsum_tel K_min K_max hKmin_pos hle]
          _ ≤ 2 / (K_min : ℝ) := by
              have hnn : (0 : ℝ) ≤ 1 / (K_max : ℝ) := by positivity
              have heq : 2 / (K_min : ℝ) = 2 * (1 / (K_min : ℝ)) := by ring
              linarith
          _ ≤ 4 / T := by
              rw [div_le_div_iff₀ (Nat.cast_pos.mpr hKmin_pos) (by linarith)]; linarith
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
    have htail_log : ∑ k ∈ Finset.Ico K_min K_max, Real.log ((k : ℝ) + 2) / (k : ℝ) ^ 2 ≤
        32 * Real.log (T + 2) / T := by
      have htel_half : ∀ k : ℕ, 1 ≤ k →
          (1 : ℝ) / ((k : ℝ) * Real.sqrt k) ≤
            4 * (1 / Real.sqrt k - 1 / Real.sqrt ((k : ℝ) + 1)) := by
        intro k hk1
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        have hk1_ge : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
        have hsq1 : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
        have hsq2 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
        have hdiff : Real.sqrt ((k : ℝ) + 1) - Real.sqrt k =
            1 / (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k) := by
          have hne : Real.sqrt ((k : ℝ) + 1) + Real.sqrt k ≠ 0 := by positivity
          rw [eq_div_iff hne]
          have h1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
          have h2 := Real.sq_sqrt hk_pos.le
          nlinarith
        have hsub_eq : 1 / Real.sqrt k - 1 / Real.sqrt ((k : ℝ) + 1) =
            1 / (Real.sqrt k * Real.sqrt ((k : ℝ) + 1) *
              (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k)) := by
          rw [div_sub_div _ _ hsq1.ne' hsq2.ne', one_mul, mul_one, hdiff]
          field_simp [hsq1.ne', hsq2.ne',
            show Real.sqrt ((k : ℝ) + 1) + Real.sqrt k ≠ 0 by positivity]
        rw [hsub_eq, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hle_rt : Real.sqrt ((k : ℝ) + 1) ≤ 2 * Real.sqrt k := by
          calc Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt (4 * (k : ℝ)) := Real.sqrt_le_sqrt (by linarith)
            _ = Real.sqrt 4 * Real.sqrt k := Real.sqrt_mul (by norm_num) _
            _ = 2 * Real.sqrt k := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hprod : Real.sqrt ((k : ℝ) + 1) * Real.sqrt k ≤ 2 * (k : ℝ) := by
          calc Real.sqrt ((k : ℝ) + 1) * Real.sqrt k
              ≤ (2 * Real.sqrt k) * Real.sqrt k := mul_le_mul_of_nonneg_right hle_rt hsq1.le
            _ = 2 * (Real.sqrt k * Real.sqrt k) := by ring
            _ = 2 * k := by rw [Real.mul_self_sqrt hk_pos.le]
        have h1 : Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k) ≤
            4 * (k : ℝ) := by
          have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
          nlinarith
        nlinarith [hsq1]
      have hsum_half : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
          ∑ k ∈ Finset.Ico a b, (1 / Real.sqrt k - 1 / Real.sqrt ((k : ℝ) + 1)) =
            1 / Real.sqrt a - 1 / Real.sqrt b := by
        intro a b _ hab
        induction b with
        | zero =>
            have ha0 : a = 0 := by omega
            subst ha0; simp
        | succ m ih =>
            by_cases h : a = m + 1
            · subst h; simp
            · have ham : a ≤ m := by omega
              rw [Finset.sum_Ico_succ_top ham, ih ham]; push_cast; ring
      have hsum_32 : ∑ k ∈ Finset.Ico K_min K_max, (1 : ℝ) / ((k : ℝ) * Real.sqrt k) ≤
          4 / Real.sqrt K_min := by
        by_cases hle : K_min ≤ K_max
        · calc ∑ k ∈ Finset.Ico K_min K_max, (1 : ℝ) / ((k : ℝ) * Real.sqrt k)
              ≤ ∑ k ∈ Finset.Ico K_min K_max,
                  4 * (1 / Real.sqrt k - 1 / Real.sqrt ((k : ℝ) + 1)) :=
                Finset.sum_le_sum fun k hk =>
                  htel_half k (le_trans hKmin_pos (Finset.mem_Ico.mp hk).1)
            _ = 4 * (1 / Real.sqrt K_min - 1 / Real.sqrt K_max) := by
                rw [← Finset.mul_sum, hsum_half K_min K_max hKmin_pos hle]
            _ ≤ 4 / Real.sqrt K_min := by
                have hnn : (0 : ℝ) ≤ 1 / Real.sqrt K_max := by positivity
                have heq : 4 / Real.sqrt K_min = 4 * (1 / Real.sqrt K_min) := by ring
                linarith
        · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
      have hlog_split : ∀ k ∈ Finset.Ico K_min K_max,
          Real.log ((k : ℝ) + 2) / (k : ℝ) ^ 2 ≤
            Real.log (T + 2) * (1 / (k : ℝ) ^ 2) +
              (2 / Real.sqrt K_min) * (1 / ((k : ℝ) * Real.sqrt k)) := by
        intro k hk
        have hk_ge : (K_min : ℝ) ≤ k := Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1
        have hk_pos : (0 : ℝ) < k := by linarith
        have hK_pos : (0 : ℝ) < K_min := by linarith
        have hratio : ((k : ℝ) + 2) / ((K_min : ℝ) + 2) ≤ (k : ℝ) / (K_min : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hK_pos]; nlinarith
        have hlog_diff : Real.log ((k : ℝ) + 2) ≤
            Real.log ((K_min : ℝ) + 2) + 2 * Real.sqrt ((k : ℝ) / (K_min : ℝ)) := by
          have h1 : Real.log ((k : ℝ) + 2) - Real.log ((K_min : ℝ) + 2) =
              Real.log (((k : ℝ) + 2) / ((K_min : ℝ) + 2)) :=
            (Real.log_div (by positivity) (by positivity)).symm
          have h2 : Real.log (((k : ℝ) + 2) / ((K_min : ℝ) + 2)) ≤
              Real.log ((k : ℝ) / (K_min : ℝ)) :=
            Real.log_le_log (by positivity) hratio
          have h3 : Real.log ((k : ℝ) / (K_min : ℝ)) ≤ 2 * Real.sqrt ((k : ℝ) / (K_min : ℝ)) := by
            have hsq := Real.log_le_sub_one_of_pos
              (by positivity : 0 < Real.sqrt ((k : ℝ) / (K_min : ℝ)))
            have hsq2 : Real.log ((k : ℝ) / (K_min : ℝ)) =
                2 * Real.log (Real.sqrt ((k : ℝ) / (K_min : ℝ))) := by
              rw [Real.log_sqrt (by positivity)]; ring
            linarith
          linarith
        have hK_le_T : Real.log ((K_min : ℝ) + 2) ≤ Real.log (T + 2) :=
          Real.log_le_log (by positivity) (by linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ T)])
        have hrt_eq : Real.sqrt ((k : ℝ) / (K_min : ℝ)) / (k : ℝ) ^ 2 =
            (1 / Real.sqrt K_min) * (1 / ((k : ℝ) * Real.sqrt k)) := by
          rw [Real.sqrt_div hk_pos.le]
          have hsqk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk_pos.le
          have hne1 : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
          have hne2 : Real.sqrt K_min ≠ 0 := (Real.sqrt_pos.mpr hK_pos).ne'
          field_simp [hk_pos.ne', hne1, hne2]
          nlinarith [hsqk]
        calc Real.log ((k : ℝ) + 2) / (k : ℝ) ^ 2
            ≤ (Real.log (T + 2) + 2 * Real.sqrt ((k : ℝ) / (K_min : ℝ))) / (k : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = Real.log (T + 2) * (1 / (k : ℝ) ^ 2) +
                2 * (Real.sqrt ((k : ℝ) / (K_min : ℝ)) / (k : ℝ) ^ 2) := by ring
          _ = Real.log (T + 2) * (1 / (k : ℝ) ^ 2) +
                (2 / Real.sqrt K_min) * (1 / ((k : ℝ) * Real.sqrt k)) := by rw [hrt_eq]; ring
      have h1_le_log : (1 : ℝ) ≤ Real.log (T + 2) := by
        have : Real.exp 1 ≤ T + 2 := by linarith [Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (T + 2) := Real.log_le_log (Real.exp_pos 1) this
      have hK_inv : 1 / (K_min : ℝ) ≤ 2 / T := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]; linarith
      calc ∑ k ∈ Finset.Ico K_min K_max, Real.log ((k : ℝ) + 2) / (k : ℝ) ^ 2
          ≤ ∑ k ∈ Finset.Ico K_min K_max, (Real.log (T + 2) * (1 / (k : ℝ) ^ 2) +
              (2 / Real.sqrt K_min) * (1 / ((k : ℝ) * Real.sqrt k))) :=
            Finset.sum_le_sum hlog_split
        _ = Real.log (T + 2) * (∑ k ∈ Finset.Ico K_min K_max, (1 : ℝ) / (k : ℝ) ^ 2) +
              (2 / Real.sqrt K_min) *
                (∑ k ∈ Finset.Ico K_min K_max, (1 : ℝ) / ((k : ℝ) * Real.sqrt k)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ Real.log (T + 2) * (4 / T) + (2 / Real.sqrt K_min) * (4 / Real.sqrt K_min) := by
            have hlog_nn : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
            exact add_le_add (mul_le_mul_of_nonneg_left htail_1 hlog_nn)
              (mul_le_mul_of_nonneg_left hsum_32 (by positivity))
        _ = 4 * Real.log (T + 2) / T + 8 / (K_min : ℝ) := by
            have hsqK : Real.sqrt K_min * Real.sqrt K_min = K_min :=
              Real.mul_self_sqrt (by positivity)
            have hneK : Real.sqrt K_min ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            have hmul : (2 / Real.sqrt K_min) * (4 / Real.sqrt K_min) = 8 / (K_min : ℝ) := by
              rw [div_mul_div_comm, hsqK]; ring
            rw [hmul]; ring
        _ ≤ 4 * Real.log (T + 2) / T + 16 / T := by
            have h8 : 8 / (K_min : ℝ) ≤ 16 / T := by
              have h1 : 8 / (K_min : ℝ) = 8 * (1 / (K_min : ℝ)) := by ring
              have h2 : 16 / T = 8 * (2 / T) := by ring
              linarith
            linarith
        _ ≤ 32 * Real.log (T + 2) / T := by
            have h16 : 16 / T ≤ 16 * Real.log (T + 2) / T :=
              div_le_div_of_nonneg_right (by linarith) (by linarith)
            have hnn : 0 ≤ Real.log (T + 2) / T := div_nonneg (Real.log_nonneg (by linarith))
              (by linarith)
            have h4 : 4 * Real.log (T + 2) / T = 4 * (Real.log (T + 2) / T) := by ring
            have h16e : 16 * Real.log (T + 2) / T = 16 * (Real.log (T + 2) / T) := by ring
            have h32e : 32 * Real.log (T + 2) / T = 32 * (Real.log (T + 2) / T) := by ring
            linarith
    have hlogN_nn : 0 ≤ Real.log (L.data.conductor : ℕ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
    have hdeg_nn : 0 ≤ (L.data.degree : ℝ) := Nat.cast_nonneg _
    calc ∑ k ∈ Finset.Ico K_min K_max, ∑ ρ ∈ S.filter (fun ρ => ⌊|ρ.im|⌋₊ = k),
            (L.zeroOrder ρ : ℝ) / ρ.im ^ 2
        ≤ ∑ k ∈ Finset.Ico K_min K_max,
            4 * C_Z * (Real.log (L.data.conductor : ℕ) +
              (L.data.degree : ℝ) * Real.log ((k : ℝ) + 2)) / (k : ℝ) ^ 2 :=
          Finset.sum_le_sum hband
      _ = 4 * C_Z * Real.log (L.data.conductor : ℕ) *
            (∑ k ∈ Finset.Ico K_min K_max, (1 : ℝ) / (k : ℝ) ^ 2) +
          4 * C_Z * (L.data.degree : ℝ) *
            (∑ k ∈ Finset.Ico K_min K_max, Real.log ((k : ℝ) + 2) / (k : ℝ) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_; ring
      _ ≤ 4 * C_Z * Real.log (L.data.conductor : ℕ) * (4 / T) +
          4 * C_Z * (L.data.degree : ℝ) * (32 * Real.log (T + 2) / T) := by
          exact add_le_add (mul_le_mul_of_nonneg_left htail_1 (by positivity))
            (mul_le_mul_of_nonneg_left htail_log (by positivity))
      _ ≤ 128 * C_Z * (Real.log (L.data.conductor : ℕ) +
            (L.data.degree : ℝ) * Real.log (T + 2)) / T := by
          have hTpos : 0 < T := by linarith
          rw [le_div_iff₀ hTpos]
          have hmul : (4 * C_Z * Real.log (L.data.conductor : ℕ) * (4 / T) +
              4 * C_Z * (L.data.degree : ℝ) * (32 * Real.log (T + 2) / T)) * T =
              16 * C_Z * Real.log (L.data.conductor : ℕ) +
              128 * C_Z * (L.data.degree : ℝ) * Real.log (T + 2) := by
            field_simp [hTpos.ne']; ring
          rw [hmul]
          nlinarith [hCZ_pos, hlogN_nn, hdeg_nn, Real.log_nonneg (by linarith : (1 : ℝ) ≤ T + 2)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    have hlogN_nn : 0 ≤ Real.log (L.data.conductor : ℕ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
    have hlogT_nn : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    positivity

/-! ### 3. Conditional RH/GRH/ERH finite-difference bound (`h = √x`) -/

private lemma norm_residue_gammaPolarPart_rieszDiff_le {C_G : ℝ}
    (hCG : ∀ (L : StandardLData) (g : ℂ → ℂ) (M : ℝ), 0 ≤ M →
      (∀ z ∈ Rectangle (-(1 / 4 : ℝ) - (1 / 4 : ℝ) * I) ((1 / 4 : ℝ) + (1 / 4 : ℝ) * I),
        z ≠ 0 → AnalyticAt ℂ g z) →
      MeromorphicAt g 0 →
      (∀ z ∈ frontier (Rectangle (-(1 / 4 : ℝ) - (1 / 4 : ℝ) * I)
        ((1 / 4 : ℝ) + (1 / 4 : ℝ) * I)), ‖g z‖ ≤ M) →
      ‖TauCeti.Contour.residue (fun z => gammaPolarPart L z * g z) 0‖ ≤
        C_G * M * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ)))
    (L : StandardLData) {x y u : ℝ} (hx : 4 ≤ x) (hy1 : 1 ≤ y) (hu1 : 1 ≤ u) (hyu : y < u)
    (hu_hi : u ≤ 2 * x) (hdiff : u - y = Real.sqrt x) :
    ‖TauCeti.Contour.residue (fun z => gammaPolarPart L z *
        (((u : ℂ) ^ (z + 1) - (y : ℂ) ^ (z + 1)) / ((Real.sqrt x : ℂ) * z * (z + 1)))) 0‖ ≤
      C_G * (16 * Real.sqrt x) * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ)) := by
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hsqx_ne : (Real.sqrt x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsqx_pos.ne'
  have h1r : (-(1 / 4 : ℝ) - (1 / 4 : ℝ) * I : ℂ).re = -(1 / 4 : ℝ) := by simp
  have h2r : ((1 / 4 : ℝ) + (1 / 4 : ℝ) * I : ℂ).re = 1 / 4 := by simp
  have h1i : (-(1 / 4 : ℝ) - (1 / 4 : ℝ) * I : ℂ).im = -(1 / 4 : ℝ) := by simp
  have h2i : ((1 / 4 : ℝ) + (1 / 4 : ℝ) * I : ℂ).im = 1 / 4 := by simp
  have hrect_info : ∀ z ∈ Rectangle (-(1 / 4 : ℝ) - (1 / 4 : ℝ) * I)
      ((1 / 4 : ℝ) + (1 / 4 : ℝ) * I), -(1 / 4 : ℝ) ≤ z.re ∧ z.re ≤ 1 / 4 := by
    intro z hz
    rw [Complex.mem_rectangle_iff (by rw [h1r, h2r]; norm_num) (by rw [h1i, h2i]; norm_num),
      h1r, h2r] at hz
    exact hz.1
  have hfr_norm : ∀ z ∈ frontier (Rectangle (-(1 / 4 : ℝ) - (1 / 4 : ℝ) * I)
      ((1 / 4 : ℝ) + (1 / 4 : ℝ) * I)), (1 / 4 : ℝ) ≤ ‖z‖ := by
    intro z hz
    rw [Complex.frontier_rectangle, Set.mem_union, Complex.mem_reProdIm,
      Complex.mem_reProdIm] at hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h1r, h2r, h1i, h2i] at hz
    rcases hz with ⟨_, him⟩ | ⟨hre, _⟩
    · have : |z.im| = 1 / 4 := by rcases him with h | h <;> rw [h] <;> norm_num
      linarith [Complex.abs_im_le_norm z]
    · have : |z.re| = 1 / 4 := by rcases hre with h | h <;> rw [h] <;> norm_num
      linarith [Complex.abs_re_le_norm z]
  have hg_eq : (fun z => ((u : ℂ) ^ (z + 1) - (y : ℂ) ^ (z + 1)) /
      ((Real.sqrt x : ℂ) * z * (z + 1))) = fun w =>
      ((u : ℂ) ^ (w + 1) / (w * (w + 1)) - (y : ℂ) ^ (w + 1) / (w * (w + 1))) /
        (Real.sqrt x : ℂ) := by
    funext w; simp only [div_eq_mul_inv, mul_inv]; ring
  refine hCG L _ (16 * Real.sqrt x) (by positivity) (fun z hz hz0 => ?_) ?_ (fun z hz => ?_)
  · have hre_z := hrect_info z hz
    have hz_m1 : z ≠ -1 := fun h => by subst h; norm_num at hre_z
    rw [hg_eq]
    exact ((rieszFactor_analyticAt (x := u) (by linarith) hz0 hz_m1).sub
      (rieszFactor_analyticAt (x := y) (by linarith) hz0 hz_m1)).div analyticAt_const hsqx_ne
  · rw [hg_eq]
    exact ((meromorphicAt_rieszFactor (x := u) (by linarith) 0).sub
      (meromorphicAt_rieszFactor (x := y) (by linarith) 0)).div analyticAt_const.meromorphicAt
  · have hre_z := hrect_info z ((Complex.isClosed_rectangle _ _).frontier_subset hz)
    have hnorm := hfr_norm z hz
    have hz0 : z ≠ 0 := fun h => by subst h; simp at hnorm; linarith
    have hz1 : z + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; rw [add_re, one_re, zero_re] at this; linarith [hre_z.1]
    have hdiff_eq : ((u : ℂ) ^ (z + 1) - (y : ℂ) ^ (z + 1)) / ((Real.sqrt x : ℂ) * z * (z + 1)) =
        ((u : ℂ) ^ (z + 1) - (y : ℂ) ^ (z + 1)) / (((u - y : ℝ) : ℂ) * z * (z + 1)) := by
      rw [hdiff]
    rw [hdiff_eq]
    have h1 := norm_rieszDiff_le (by linarith : 0 < y) hyu hz0 hz1
    have hmax : max (y ^ z.re) (u ^ z.re) ≤ 4 * Real.sqrt x := by
      have hpow_le : ∀ w : ℝ, 1 ≤ w → w ≤ 2 * x → w ^ z.re ≤ 4 * Real.sqrt x := by
        intro w hw1 hwx
        have hle1 : w ^ z.re ≤ w ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hw1 (by linarith [hre_z.2])
        have hle2 : w ^ (1 / 2 : ℝ) ≤ (2 * x) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hwx (by norm_num)
        have hle3 : (2 * x) ^ (1 / 2 : ℝ) ≤ 4 * Real.sqrt x := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
          have hrt2 : Real.sqrt 2 ≤ 4 := by
            calc Real.sqrt 2 ≤ Real.sqrt 16 := Real.sqrt_le_sqrt (by norm_num)
              _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          exact mul_le_mul_of_nonneg_right hrt2 hsqx_pos.le
        linarith
      exact max_le (hpow_le y hy1 (by linarith)) (hpow_le u hu1 hu_hi)
    calc ‖((u : ℂ) ^ (z + 1) - (y : ℂ) ^ (z + 1)) / (((u - y : ℝ) : ℂ) * z * (z + 1))‖
        ≤ max (y ^ z.re) (u ^ z.re) / ‖z‖ := h1
      _ ≤ (4 * Real.sqrt x) / (1 / 4 : ℝ) :=
          div_le_div₀ (by positivity) hmax (by norm_num) hnorm
      _ = 16 * Real.sqrt x := by ring

private lemma norm_logDeriv_entireCompletion_zero_le_of_re_eq_half {C_2 C_Z : ℝ}
    (hC2 : ∀ (L : StandardLData) (t : ℝ), ‖logDeriv L.data.entireCompletion ((2 : ℂ) + t * I)‖ ≤
      C_2 * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2)))
    (hCZ_tsum : ∀ (L : StandardLData) (t : ℝ),
      (Summable fun ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
        (L.zeroOrder ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)) ∧
      (∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        (L.zeroOrder ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)) ≤
        C_Z * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2)))
    (L : StandardLData) (hRH : ∀ ρ : ℂ, L.data.entireCompletion ρ = 0 → ρ.re = 1 / 2) :
    ‖logDeriv L.data.entireCompletion 0‖ ≤ (C_2 + 8 * C_Z) *
      (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|(0 : ℝ)| + 2)) := by
  have hsub := L.logDeriv_entireCompletion_sub_eq_tsum L.entireCompletion_zero_ne_zero
    (L.nonvanishing_re_ge_one 2 (by simp))
  obtain ⟨hsum_Z, htsum_Z⟩ := hCZ_tsum L 0
  have hpt : ∀ ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
      ‖(L.zeroOrder ρ : ℂ) * (1 / (0 - (ρ : ℂ)) - 1 / ((2 : ℂ) - ρ))‖ ≤
        8 * ((L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2)) := by
    intro ρ
    by_cases hord : L.zeroOrder ρ = 0
    · simp [hord]
    · have hρ0 := (L.zeroOrder_ne_zero_iff ρ).mp hord
      have hre_half : (ρ : ℂ).re = 1 / 2 := hRH ρ hρ0
      have hne0 : (0 : ℂ) - ρ ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp [hre_half] at this
      have hne2 : (2 : ℂ) - ρ ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp [hre_half] at this; linarith
      have hfrac : 1 / ((0 : ℂ) - ρ) - 1 / ((2 : ℂ) - ρ) =
          (2 : ℂ) / (((0 : ℂ) - ρ) * ((2 : ℂ) - ρ)) := by field_simp [hne0, hne2]; ring
      rw [hfrac, norm_mul, Complex.norm_natCast, norm_div, norm_mul, Complex.norm_ofNat]
      have hn_half : ∀ w : ℂ, (1 / 2 : ℝ) ≤ |w.re| → w.im = -(ρ : ℂ).im →
          (1 / 2 : ℝ) * Real.sqrt (1 + (0 - (ρ : ℂ).im) ^ 2) ≤ ‖w‖ := by
        intro w hre_w him_w
        rw [Complex.norm_def, Complex.normSq_apply, him_w]
        have hsq4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hre_sq : (1 / 4 : ℝ) ≤ w.re * w.re := by
          have := sq_abs w.re; nlinarith [sq_nonneg (|w.re| - 1 / 2)]
        calc (1 / 2 : ℝ) * Real.sqrt (1 + (0 - (ρ : ℂ).im) ^ 2)
            = Real.sqrt ((1 / 4 : ℝ) * (1 + (0 - (ρ : ℂ).im) ^ 2)) := by
              rw [Real.sqrt_mul (by norm_num), hsq4]
          _ ≤ Real.sqrt (w.re * w.re + -(ρ : ℂ).im * -(ρ : ℂ).im) :=
              Real.sqrt_le_sqrt (by nlinarith)
      have hn1 := hn_half ((0 : ℂ) - ρ) (by simp [hre_half]) (by simp)
      have hn2 := hn_half ((2 : ℂ) - ρ) (by simp [hre_half]; norm_num) (by simp)
      have hprod : (1 / 4 : ℝ) * (1 + (0 - (ρ : ℂ).im) ^ 2) ≤ ‖(0 : ℂ) - ρ‖ * ‖(2 : ℂ) - ρ‖ := by
        calc (1 / 4 : ℝ) * (1 + (0 - (ρ : ℂ).im) ^ 2)
            = ((1 / 2 : ℝ) * Real.sqrt (1 + (0 - (ρ : ℂ).im) ^ 2)) *
                ((1 / 2 : ℝ) * Real.sqrt (1 + (0 - (ρ : ℂ).im) ^ 2)) := by
              have := Real.mul_self_sqrt (by positivity : 0 ≤ 1 + (0 - (ρ : ℂ).im) ^ 2); nlinarith
          _ ≤ _ := mul_le_mul hn1 hn2 (by positivity) (norm_nonneg _)
      have hdiv : 2 / (‖(0 : ℂ) - ρ‖ * ‖(2 : ℂ) - ρ‖) ≤ 8 / (1 + (0 - (ρ : ℂ).im) ^ 2) := by
        rw [div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr hne0) (norm_pos_iff.mpr hne2))
          (by positivity)]; linarith
      calc (L.zeroOrder ρ : ℝ) * (2 / (‖(0 : ℂ) - ρ‖ * ‖(2 : ℂ) - ρ‖))
          ≤ (L.zeroOrder ρ : ℝ) * (8 / (1 + (0 - (ρ : ℂ).im) ^ 2)) :=
            mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
        _ = _ := by ring
  have hsn : Summable fun ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
      ‖(L.zeroOrder ρ : ℂ) * (1 / (0 - (ρ : ℂ)) - 1 / ((2 : ℂ) - ρ))‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt (hsum_Z.mul_left 8)
  have hsub_le : ‖logDeriv L.data.entireCompletion 0 - logDeriv L.data.entireCompletion 2‖ ≤
      8 * C_Z * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|(0 : ℝ)| +
        2)) := by
    rw [hsub]
    calc ‖∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
            (L.zeroOrder ρ : ℂ) * (1 / (0 - (ρ : ℂ)) - 1 / ((2 : ℂ) - ρ))‖
        ≤ ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
            ‖(L.zeroOrder ρ : ℂ) * (1 / (0 - (ρ : ℂ)) - 1 / ((2 : ℂ) - ρ))‖ :=
          norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
            8 * ((L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2)) :=
          Summable.tsum_le_tsum hpt hsn (hsum_Z.mul_left 8)
      _ = 8 * ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
            (L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2) := tsum_mul_left
      _ ≤ 8 * (C_Z * (Real.log (L.data.conductor : ℕ) +
            (L.data.degree : ℝ) * Real.log (|(0 : ℝ)| + 2))) :=
          mul_le_mul_of_nonneg_left htsum_Z (by norm_num)
      _ = 8 * C_Z * (Real.log (L.data.conductor : ℕ) +
            (L.data.degree : ℝ) * Real.log (|(0 : ℝ)| + 2)) := by ring
  have h2_le := hC2 L 0
  simp only [ofReal_zero, zero_mul, add_zero] at h2_le
  have htri := norm_le_norm_sub_add (logDeriv L.data.entireCompletion 0)
    (logDeriv L.data.entireCompletion 2)
  linarith

private lemma norm_tsum_zero_rieszDiff_le_of_re_eq_half {C_Z C_B1 C_B2 : ℝ}
    (hCZ_tsum : ∀ (L : StandardLData) (t : ℝ),
      (Summable fun ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
        (L.zeroOrder ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)) ∧
      (∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        (L.zeroOrder ρ : ℝ) / (1 + (t - (ρ : ℂ).im) ^ 2)) ≤
        C_Z * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2)))
    (hCB1_pos : 0 < C_B1)
    (hCB1 : ∀ (L : StandardLData) {T : ℝ}, 1 ≤ T →
      ∑ ρ ∈ L.zeroFinset T, (L.zeroOrder ρ : ℝ) / (1 + |ρ.im|) ≤
        C_B1 * Real.log (T + 2) *
          (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (T + 2)))
    (hCB2_pos : 0 < C_B2)
    (hCB2 : ∀ (L : StandardLData) {T : ℝ}, 1 ≤ T →
      (∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        if T < |(ρ : ℂ).im| then (L.zeroOrder ρ : ℝ) / (ρ : ℂ).im ^ 2 else 0) ≤
        C_B2 * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (T + 2)) / T)
    (L : StandardLData) (hRH : ∀ ρ : ℂ, L.data.entireCompletion ρ = 0 → ρ.re = 1 / 2)
    {x y u : ℝ} (hx : 4 ≤ x) (hyx : y ≤ x) (hy1 : 1 ≤ y) (hu1 : 1 ≤ u) (hyu : y < u)
    (hu_hi : u ≤ 2 * x) (hdiff : u - y = Real.sqrt x) :
    ‖∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        (L.zeroOrder ρ : ℂ) * (((u : ℂ) ^ ((ρ : ℂ) + 1) - (y : ℂ) ^ ((ρ : ℂ) + 1)) /
          ((Real.sqrt x : ℂ) * (ρ : ℂ) * ((ρ : ℂ) + 1)))‖ ≤
      (32 * C_B1 + 16 * C_B2) * Real.sqrt x * Real.log x *
        (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hsqx_ge2 : (2 : ℝ) ≤ Real.sqrt x := by
    calc (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have hsqx_pos : 0 < Real.sqrt x := by linarith
  have hlogx_ge1 : (1 : ℝ) ≤ Real.log x := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog_sqx : Real.log (Real.sqrt x + 2) ≤ 2 * Real.log x := by
    have hsq_le : Real.sqrt x ≤ x := by
      have := Real.sq_sqrt hx0.le; nlinarith
    calc Real.log (Real.sqrt x + 2) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity)
          (by nlinarith)
      _ = 2 * Real.log x := by rw [Real.log_pow]; ring
  set logN : ℝ := Real.log (L.data.conductor : ℕ)
  set deg : ℝ := (L.data.degree : ℝ)
  have hlogN_nn : 0 ≤ logN := Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
  have hdeg_ge1 : (1 : ℝ) ≤ deg := Nat.one_le_cast.mpr L.hasDirichlet.degree_pos
  have hB_le : logN + deg * Real.log (Real.sqrt x + 2) ≤ 2 * (logN + deg * Real.log x) := by
    nlinarith [hlogN_nn, hdeg_ge1]
  have hsq_u : Real.sqrt u ≤ 2 * Real.sqrt x := by
    calc Real.sqrt u ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 4 * Real.sqrt x := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt x := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set g_diff : ℂ → ℂ := fun z =>
    ((u : ℂ) ^ (z + 1) - (y : ℂ) ^ (z + 1)) / ((Real.sqrt x : ℂ) * z * (z + 1))
  have hsum_g : Summable fun ρ :
      (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
      ‖(L.zeroOrder ρ : ℂ) * g_diff ρ‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => ?_)
      (((L.summable_zero_rieszTerm hu1).norm.add (L.summable_zero_rieszTerm hy1).norm).mul_left
        (Real.sqrt x)⁻¹)
    have hsplit : (L.zeroOrder ρ : ℂ) * g_diff ρ = (Real.sqrt x : ℂ)⁻¹ *
        ((L.zeroOrder ρ : ℂ) * ((u : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))) -
         (L.zeroOrder ρ : ℂ) * ((y : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))) := by
      dsimp only [g_diff]; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hsplit, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqx_pos]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
  set lowFn : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support → ℝ := fun ρ =>
    if |(ρ : ℂ).im| ≤ Real.sqrt x then
      8 * Real.sqrt x * ((L.zeroOrder ρ : ℝ) / (1 + |(ρ : ℂ).im|)) else 0
  set highFn : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support → ℝ := fun ρ =>
    if Real.sqrt x < |(ρ : ℂ).im| then 8 * x * ((L.zeroOrder ρ : ℝ) / (ρ : ℂ).im ^ 2) else 0
  have hlow_sum : Summable lowFn := by
    have hfin : ({ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support |
        |(ρ : ℂ).im| ≤ Real.sqrt x}).Finite :=
      ((L.finite_zeros_im_le (Real.sqrt x)).preimage Subtype.val_injective.injOn).subset
        fun ρ hρ => ⟨(L.zeroOrder_ne_zero_iff ρ).mp (fun h0 => by
          have := L.divisor_nonneg ρ
          exact Function.mem_support.mp ρ.2 (by rw [zeroOrder_eq_toNat] at h0; omega)), hρ⟩
    exact summable_of_ne_finset_zero (s := hfin.toFinset) fun ρ hρ => by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hρ; simp [lowFn, hρ]
  have hhigh_sum : Summable highFn := by
    obtain ⟨hsum0, _⟩ := hCZ_tsum L 0
    refine Summable.of_nonneg_of_le (fun _ => by dsimp only [highFn]; split_ifs <;> positivity)
      (fun ρ => ?_) (hsum0.mul_left (16 * x))
    dsimp only [highFn]
    split_ifs with h
    · have him_pos : 0 < (ρ : ℂ).im ^ 2 := by
        rw [← sq_abs]; exact sq_pos_of_pos (lt_trans hsqx_pos h)
      have hsq : 1 + (0 - (ρ : ℂ).im) ^ 2 ≤ 2 * (ρ : ℂ).im ^ 2 := by
        have : (1 : ℝ) ≤ (ρ : ℂ).im ^ 2 := by rw [← sq_abs]; nlinarith
        linarith
      have hdiv : (L.zeroOrder ρ : ℝ) / (ρ : ℂ).im ^ 2 ≤
          2 * ((L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2)) := by
        rw [mul_div_assoc', div_le_div_iff₀ him_pos (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) (L.zeroOrder ρ)]
      nlinarith [hx0]
    · positivity
  have hpt_g : ∀ ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
      ‖(L.zeroOrder ρ : ℂ) * g_diff ρ‖ ≤ lowFn ρ + highFn ρ := by
    intro ρ
    by_cases hord : L.zeroOrder ρ = 0
    · simp [hord, lowFn, highFn]
    · have hre_half : (ρ : ℂ).re = 1 / 2 := hRH ρ ((L.zeroOrder_ne_zero_iff ρ).mp hord)
      have hρ_ne0 : (ρ : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp [hre_half] at this
      have hρ_ne1 : (ρ : ℂ) + 1 ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp [hre_half] at this; linarith
      by_cases hle : |(ρ : ℂ).im| ≤ Real.sqrt x
      · have hnot : ¬ Real.sqrt x < |(ρ : ℂ).im| := not_lt.mpr hle
        simp only [lowFn, highFn, hle, hnot, ↓reduceIte, add_zero]
        have hgeq : g_diff ρ = ((u : ℂ) ^ ((ρ : ℂ) + 1) - (y : ℂ) ^ ((ρ : ℂ) + 1)) /
            (((u - y : ℝ) : ℂ) * (ρ : ℂ) * ((ρ : ℂ) + 1)) := by dsimp only [g_diff]; rw [hdiff]
        rw [hgeq, norm_mul, Complex.norm_natCast]
        have hftc := norm_rieszDiff_le (by linarith : 0 < y) hyu hρ_ne0 hρ_ne1
        rw [hre_half, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hftc
        have hmax : max (Real.sqrt y) (Real.sqrt u) ≤ 2 * Real.sqrt x :=
          max_le ((Real.sqrt_le_sqrt hyx).trans (by linarith)) hsq_u
        have hnorm_lo : (1 + |(ρ : ℂ).im|) / 4 ≤ ‖(ρ : ℂ)‖ := by
          have h1 : (1 / 2 : ℝ) ≤ ‖(ρ : ℂ)‖ := by
            have := Complex.abs_re_le_norm (ρ : ℂ)
            rw [hre_half] at this; norm_num at this; exact this
          linarith [Complex.abs_im_le_norm (ρ : ℂ)]
        have hdiv : max (Real.sqrt y) (Real.sqrt u) / ‖(ρ : ℂ)‖ ≤
            8 * Real.sqrt x / (1 + |(ρ : ℂ).im|) := by
          rw [div_le_div_iff₀ (norm_pos_iff.mpr hρ_ne0) (by positivity)]
          calc max (Real.sqrt y) (Real.sqrt u) * (1 + |(ρ : ℂ).im|)
              ≤ (2 * Real.sqrt x) * (4 * ‖(ρ : ℂ)‖) :=
                mul_le_mul hmax (by linarith) (by positivity) (by positivity)
            _ = 8 * Real.sqrt x * ‖(ρ : ℂ)‖ := by ring
        calc (L.zeroOrder ρ : ℝ) * ‖((u : ℂ) ^ ((ρ : ℂ) + 1) - (y : ℂ) ^ ((ρ : ℂ) + 1)) /
              (((u - y : ℝ) : ℂ) * (ρ : ℂ) * ((ρ : ℂ) + 1))‖
            ≤ (L.zeroOrder ρ : ℝ) * (max (Real.sqrt y) (Real.sqrt u) / ‖(ρ : ℂ)‖) :=
              mul_le_mul_of_nonneg_left hftc (Nat.cast_nonneg _)
          _ ≤ (L.zeroOrder ρ : ℝ) * (8 * Real.sqrt x / (1 + |(ρ : ℂ).im|)) :=
              mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
          _ = _ := by ring
      · have hgt : Real.sqrt x < |(ρ : ℂ).im| := lt_of_not_ge hle
        simp only [lowFn, highFn, hle, hgt, ↓reduceIte, zero_add]
        dsimp only [g_diff]
        rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqx_pos]
        have hpow32 : ∀ w : ℝ, 0 < w → w ≤ 2 * x → w ^ (3 / 2 : ℝ) ≤ 4 * x * Real.sqrt x := by
          intro w hw0 hwx
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hw0, Real.rpow_one,
            ← Real.sqrt_eq_rpow]
          have hsqw : Real.sqrt w ≤ 2 * Real.sqrt x := by
            calc Real.sqrt w ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
              _ = Real.sqrt 4 * Real.sqrt x := Real.sqrt_mul (by norm_num) _
              _ = 2 * Real.sqrt x := by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          nlinarith
        have hnum_le : ‖(u : ℂ) ^ ((ρ : ℂ) + 1) - (y : ℂ) ^ ((ρ : ℂ) + 1)‖ ≤
            8 * x * Real.sqrt x := by
          have htri := norm_sub_le ((u : ℂ) ^ ((ρ : ℂ) + 1)) ((y : ℂ) ^ ((ρ : ℂ) + 1))
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
            Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
            show ((ρ : ℂ) + 1).re = 3 / 2 by simp [hre_half]; norm_num] at htri
          linarith [hpow32 u (by linarith) hu_hi, hpow32 y (by linarith) (by linarith)]
        have hden_ge : Real.sqrt x * (ρ : ℂ).im ^ 2 ≤ Real.sqrt x * ‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖ := by
          have hsq : (ρ : ℂ).im ^ 2 ≤ ‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖ := by
            rw [← sq_abs, sq]
            exact mul_le_mul (Complex.abs_im_le_norm ρ)
              (by simpa using Complex.abs_im_le_norm ((ρ : ℂ) + 1)) (abs_nonneg _) (norm_nonneg _)
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq hsqx_pos.le
        have hfrac : ‖(u : ℂ) ^ ((ρ : ℂ) + 1) - (y : ℂ) ^ ((ρ : ℂ) + 1)‖ /
            (Real.sqrt x * ‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖) ≤ 8 * x / (ρ : ℂ).im ^ 2 := by
          have him_pos : 0 < (ρ : ℂ).im ^ 2 := by
            rw [← sq_abs]; exact sq_pos_of_pos (lt_trans hsqx_pos hgt)
          calc ‖(u : ℂ) ^ ((ρ : ℂ) + 1) - (y : ℂ) ^ ((ρ : ℂ) + 1)‖ /
                (Real.sqrt x * ‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖)
              ≤ (8 * x * Real.sqrt x) / (Real.sqrt x * (ρ : ℂ).im ^ 2) :=
                div_le_div₀ (by positivity) hnum_le (mul_pos hsqx_pos him_pos) hden_ge
            _ = 8 * x / (ρ : ℂ).im ^ 2 := by field_simp [hsqx_pos.ne', him_pos.ne']
        calc (L.zeroOrder ρ : ℝ) * (‖(u : ℂ) ^ ((ρ : ℂ) + 1) - (y : ℂ) ^ ((ρ : ℂ) + 1)‖ /
              (Real.sqrt x * ‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖))
            ≤ (L.zeroOrder ρ : ℝ) * (8 * x / (ρ : ℂ).im ^ 2) :=
              mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
          _ = _ := by ring
  have htsum_low : ∑' ρ, lowFn ρ ≤
      32 * C_B1 * Real.sqrt x * Real.log x * (logN + deg * Real.log x) := by
    have hmem_supp : ∀ ρ : ℂ, L.data.entireCompletion ρ = 0 →
        ρ ∈ (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support := by
      intro ρ hρ0
      have hord := (L.zeroOrder_ne_zero_iff ρ).mpr hρ0
      rw [Function.mem_support]; intro hd
      exact hord (by simp [zeroOrder_eq_toNat, hd])
    let emb : {ρ // ρ ∈ L.zeroFinset (Real.sqrt x)} →
        (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support :=
      fun ρ => ⟨ρ.1, hmem_supp ρ.1 ((L.mem_zeroFinset_iff _ _).mp ρ.2).1⟩
    let F : Finset (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support :=
      (L.zeroFinset (Real.sqrt x)).attach.image emb
    have htsum_eq : ∑' ρ, lowFn ρ = 8 * Real.sqrt x *
        ∑ ρ ∈ L.zeroFinset (Real.sqrt x), (L.zeroOrder ρ : ℝ) / (1 + |ρ.im|) := by
      rw [tsum_eq_sum (s := F) (fun ρ hρ => by
        dsimp only [lowFn]; split_ifs with hle
        · by_cases hord : L.zeroOrder ρ = 0
          · simp [hord]
          · exfalso; apply hρ
            exact Finset.mem_image.mpr ⟨⟨ρ.1, (L.mem_zeroFinset_iff _ _).mpr
              ⟨(L.zeroOrder_ne_zero_iff ρ).mp hord, hle⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
        · rfl)]
      dsimp only [F]
      rw [Finset.sum_image (g := emb) (fun a _ b _ h => Subtype.ext (congrArg
        (fun p : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support => p.1) h)),
        Finset.mul_sum]
      have hsum_att : ∑ ρ ∈ (L.zeroFinset (Real.sqrt x)).attach, lowFn (emb ρ) =
          ∑ ρ ∈ (L.zeroFinset (Real.sqrt x)).attach,
            8 * Real.sqrt x * ((L.zeroOrder ρ.1 : ℝ) / (1 + |ρ.1.im|)) :=
        Finset.sum_congr rfl fun ⟨_, hρ⟩ _ => by
          have hle := ((L.mem_zeroFinset_iff _ _).mp hρ).2; simp [lowFn, emb, hle]
      rw [hsum_att, Finset.sum_attach (L.zeroFinset (Real.sqrt x))
        (fun ρ => 8 * Real.sqrt x * ((L.zeroOrder ρ : ℝ) / (1 + |ρ.im|)))]
    rw [htsum_eq]
    calc 8 * Real.sqrt x * ∑ ρ ∈ L.zeroFinset (Real.sqrt x), (L.zeroOrder ρ : ℝ) / (1 + |ρ.im|)
        ≤ 8 * Real.sqrt x * (C_B1 * Real.log (Real.sqrt x + 2) *
            (logN + deg * Real.log (Real.sqrt x + 2))) :=
          mul_le_mul_of_nonneg_left (hCB1 L (by linarith)) (by positivity)
      _ ≤ 8 * Real.sqrt x * (C_B1 * (2 * Real.log x) * (2 * (logN + deg * Real.log x))) := by
          have : 0 ≤ Real.log (Real.sqrt x + 2) := Real.log_nonneg (by linarith)
          gcongr
      _ = 32 * C_B1 * Real.sqrt x * Real.log x * (logN + deg * Real.log x) := by ring
  have htsum_high : ∑' ρ, highFn ρ ≤
      16 * C_B2 * Real.sqrt x * Real.log x * (logN + deg * Real.log x) := by
    have heq : ∑' ρ, highFn ρ = 8 * x *
        ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
          if Real.sqrt x < |(ρ : ℂ).im| then (L.zeroOrder ρ : ℝ) / (ρ : ℂ).im ^ 2 else 0 := by
      rw [← tsum_mul_left]; congr 1; funext ρ; dsimp only [highFn]; split_ifs <;> ring
    rw [heq]
    have hsqx_eq : x / Real.sqrt x = Real.sqrt x := by
      rw [div_eq_iff hsqx_pos.ne', Real.mul_self_sqrt hx0.le]
    calc 8 * x * (∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
            if Real.sqrt x < |(ρ : ℂ).im| then (L.zeroOrder ρ : ℝ) / (ρ : ℂ).im ^ 2 else 0)
        ≤ 8 * x * (C_B2 * (logN + deg * Real.log (Real.sqrt x + 2)) / Real.sqrt x) :=
          mul_le_mul_of_nonneg_left (hCB2 L (by linarith)) (by positivity)
      _ = 8 * C_B2 * (x / Real.sqrt x) * (logN + deg * Real.log (Real.sqrt x + 2)) := by ring
      _ = 8 * C_B2 * Real.sqrt x * (logN + deg * Real.log (Real.sqrt x + 2)) := by rw [hsqx_eq]
      _ ≤ 8 * C_B2 * Real.sqrt x * (2 * (logN + deg * Real.log x)) := by gcongr
      _ = 16 * C_B2 * Real.sqrt x * 1 * (logN + deg * Real.log x) := by ring
      _ ≤ 16 * C_B2 * Real.sqrt x * Real.log x * (logN + deg * Real.log x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogx_ge1 (by positivity))
            (by positivity)
  calc ‖∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
          (L.zeroOrder ρ : ℂ) * g_diff ρ‖
      ≤ ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
          ‖(L.zeroOrder ρ : ℂ) * g_diff ρ‖ := norm_tsum_le_tsum_norm hsum_g
    _ ≤ ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
          (lowFn ρ + highFn ρ) := Summable.tsum_le_tsum hpt_g hsum_g (hlow_sum.add hhigh_sum)
    _ = (∑' ρ, lowFn ρ) + (∑' ρ, highFn ρ) := hlow_sum.tsum_add hhigh_sum
    _ ≤ (32 * C_B1 + 16 * C_B2) * Real.sqrt x * Real.log x * (logN + deg * Real.log x) := by
        linarith

/-- Under the Generalized/Extended Riemann Hypothesis (`∀ ρ, Λ₀ ρ = 0 → ρ.re = 1/2`), both the
backward difference `(ψ₁(x) - ψ₁(x - √x)) / √x` and the forward difference
`(ψ₁(x + √x) - ψ₁(x)) / √x` equal `m₁ * x + O(√x * log x * (log N + d * log x))` for all `x ≥ 4`,
with a single universal absolute constant `C > 0`. -/
theorem exists_rieszPsi1_diff_bound_of_re_eq_half :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : StandardLData),
      (∀ ρ : ℂ, L.data.entireCompletion ρ = 0 → ρ.re = 1 / 2) →
      ∀ {x y u : ℝ}, 4 ≤ x → y ≤ x → x ≤ u → u - y = Real.sqrt x →
        ‖(rieszPsi1C L.vonMangoldtCoeff u - rieszPsi1C L.vonMangoldtCoeff y) /
            (Real.sqrt x : ℂ) - (L.poleOrderAtOne : ℂ) * (x : ℂ)‖ ≤
          C * Real.sqrt x * Real.log x *
            (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log x) := by
  obtain ⟨C_2, hC2_pos, hC2⟩ := exists_norm_logDeriv_entireCompletion_two_le
  obtain ⟨C_Z, hCZ_pos, hCZ_tsum⟩ := exists_tsum_zeroOrder_div_one_add_sq_le
  obtain ⟨C_G, hCG_pos, hCG⟩ := exists_norm_residue_gammaPolarPart_mul_zero_le
  obtain ⟨C_V, hCV_pos, hCV⟩ := exists_left_vertical_integrable_and_bound
  obtain ⟨C_B1, hCB1_pos, hCB1⟩ := exists_sum_zeroOrder_div_one_add_abs_le
  obtain ⟨C_B2, hCB2_pos, hCB2⟩ := exists_tsum_zeroOrder_div_im_sq_tail_le
  let C : ℝ := 2 + 2 * (C_2 + 8 * C_Z) + 16 * C_G + 4 * C_V + 32 * C_B1 + 16 * C_B2
  refine ⟨C, by positivity, fun L hRH x y u hx hyx hxu hdiff => ?_⟩
  have hx0 : 0 < x := by linarith
  have hsqx_ge2 : (2 : ℝ) ≤ Real.sqrt x := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]
    exact Real.sqrt_le_sqrt hx
  have hsqx_pos : 0 < Real.sqrt x := by linarith
  have hsqx_le_half : Real.sqrt x ≤ x / 2 := by
    have := Real.sq_sqrt hx0.le; nlinarith
  have hy_lo : x / 2 ≤ y := by linarith
  have hu_hi : u ≤ 2 * x := by linarith
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hyu : y < u := by linarith
  have hlogx_ge1 : (1 : ℝ) ≤ Real.log x := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  set logN : ℝ := Real.log (L.data.conductor : ℕ)
  set deg : ℝ := (L.data.degree : ℝ)
  have hlogN_nn : 0 ≤ logN := Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
  have hdeg_ge1 : (1 : ℝ) ≤ deg := Nat.one_le_cast.mpr L.hasDirichlet.degree_pos
  have hB_ge1 : (1 : ℝ) ≤ logN + deg * Real.log x := by nlinarith
  have hlog2_le : Real.log (|(0 : ℝ)| + 2) ≤ Real.log x := by
    simp only [abs_zero, zero_add]; exact Real.log_le_log (by norm_num) (by linarith)
  have hEu := L.rieszPsi1C_exact_explicit_formula hu1
  have hEy := L.rieszPsi1C_exact_explicit_formula hy1
  have hsum_u := L.summable_zero_rieszTerm hu1
  have hsum_y := L.summable_zero_rieszTerm hy1
  have hsqx_ne : (Real.sqrt x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsqx_pos.ne'
  set g_diff : ℂ → ℂ := fun z =>
    ((u : ℂ) ^ (z + 1) - (y : ℂ) ^ (z + 1)) / ((Real.sqrt x : ℂ) * z * (z + 1))
  set Lu : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ,
    negLogDerivL L.data ((-(1 / 2 : ℝ) : ℂ) + t * I) *
      ((u : ℂ) ^ (((-(1 / 2 : ℝ) : ℂ) + t * I) + 1) /
        (((-(1 / 2 : ℝ) : ℂ) + t * I) * (((-(1 / 2 : ℝ) : ℂ) + t * I) + 1)))
  set Ly : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ,
    negLogDerivL L.data ((-(1 / 2 : ℝ) : ℂ) + t * I) *
      ((y : ℂ) ^ (((-(1 / 2 : ℝ) : ℂ) + t * I) + 1) /
        (((-(1 / 2 : ℝ) : ℂ) + t * I) * (((-(1 / 2 : ℝ) : ℂ) + t * I) + 1)))
  have hres0_diff :
      (TauCeti.Contour.residue
        (fun z => gammaPolarPart L z * ((u : ℂ) ^ (z + 1) / (z * (z + 1)))) 0 -
       TauCeti.Contour.residue
        (fun z => gammaPolarPart L z * ((y : ℂ) ^ (z + 1) / (z * (z + 1)))) 0) /
        (Real.sqrt x : ℂ) =
      TauCeti.Contour.residue (fun z => gammaPolarPart L z * g_diff z) 0 := by
    have hmu : MeromorphicAt
        (fun z => gammaPolarPart L z * ((u : ℂ) ^ (z + 1) / (z * (z + 1)))) 0 :=
      L.meromorphicAt_gammaPolarPart_zero.mul (meromorphicAt_rieszFactor (x := u) (by linarith) 0)
    have hmy : MeromorphicAt
        (fun z => gammaPolarPart L z * ((y : ℂ) ^ (z + 1) / (z * (z + 1)))) 0 :=
      L.meromorphicAt_gammaPolarPart_zero.mul (meromorphicAt_rieszFactor (x := y) (by linarith) 0)
    rw [div_eq_mul_inv, mul_comm, ← TauCeti.Contour.residue_sub hmu hmy,
      ← TauCeti.Contour.residue_const_mul (Real.sqrt x : ℂ)⁻¹]
    congr 1; funext z; dsimp only [g_diff, Pi.sub_apply]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have halg :
      (rieszPsi1C L.vonMangoldtCoeff u - rieszPsi1C L.vonMangoldtCoeff y) / (Real.sqrt x : ℂ) -
        (L.poleOrderAtOne : ℂ) * (x : ℂ) =
      (L.poleOrderAtOne : ℂ) * (((u + y : ℝ) / 2 - x : ℝ) : ℂ) -
      (∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        (L.zeroOrder ρ : ℂ) * g_diff ρ) -
      logDeriv L.data.entireCompletion 0 +
      TauCeti.Contour.residue (fun z => gammaPolarPart L z * g_diff z) 0 +
      (Lu - Ly) / (Real.sqrt x : ℂ) := by
    rw [hEu, hEy]
    have hmain : ((L.poleOrderAtOne : ℂ) * ((u : ℂ) ^ 2 / 2) -
        (L.poleOrderAtOne : ℂ) * ((y : ℂ) ^ 2 / 2)) / (Real.sqrt x : ℂ) -
        (L.poleOrderAtOne : ℂ) * (x : ℂ) =
        (L.poleOrderAtOne : ℂ) * (((u + y : ℝ) / 2 - x : ℝ) : ℂ) := by
      have huysq : (u : ℂ) ^ 2 - (y : ℂ) ^ 2 = (Real.sqrt x : ℂ) * ((u : ℂ) + (y : ℂ)) := by
        have hsub : (u : ℂ) - (y : ℂ) = (Real.sqrt x : ℂ) := by rw [← ofReal_sub, hdiff]
        linear_combination ((u : ℂ) + (y : ℂ)) * hsub
      push_cast; field_simp [hsqx_ne]
      linear_combination (L.poleOrderAtOne : ℂ) * huysq
    have hlin : (logDeriv L.data.entireCompletion 0 * (u : ℂ) -
        logDeriv L.data.entireCompletion 0 * (y : ℂ)) / (Real.sqrt x : ℂ) =
        logDeriv L.data.entireCompletion 0 := by
      have hsub : (u : ℂ) - (y : ℂ) = (Real.sqrt x : ℂ) := by rw [← ofReal_sub, hdiff]
      rw [← mul_sub, hsub, mul_div_cancel_right₀ _ hsqx_ne]
    have hzeros :
        ((∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
            (L.zeroOrder ρ : ℂ) * ((u : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))) -
         (∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
            (L.zeroOrder ρ : ℂ) * ((y : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))))) /
          (Real.sqrt x : ℂ) =
        ∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
          (L.zeroOrder ρ : ℂ) * g_diff ρ := by
      rw [← hsum_u.tsum_sub hsum_y, div_eq_mul_inv, mul_comm, ← tsum_mul_left]
      congr 1; funext ρ; dsimp only [g_diff]; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [← hres0_diff]
    linear_combination hmain - hzeros - hlin
  rw [halg]
  -- Bound 1: main-term shift `|m₁ * ((u + y)/2 - x)| ≤ √x`.
  have hbd1 : ‖(L.poleOrderAtOne : ℂ) * (((u + y : ℝ) / 2 - x : ℝ) : ℂ)‖ ≤
      2 * Real.sqrt x * Real.log x * (logN + deg * Real.log x) := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    have hm1 : (L.poleOrderAtOne : ℝ) ≤ 1 := by
      rcases L.polarOrder_cases with h | h <;> simp [poleOrderAtOne_eq, h]
    have habs : |(u + y) / 2 - x| ≤ Real.sqrt x := by
      rw [abs_le]; constructor <;> linarith
    have h1 : (L.poleOrderAtOne : ℝ) * |(u + y) / 2 - x| ≤ Real.sqrt x :=
      (mul_le_mul hm1 habs (abs_nonneg _) zero_le_one).trans (by linarith)
    have hprod_ge1 : (1 : ℝ) ≤ 2 * Real.log x * (logN + deg * Real.log x) := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (2 * Real.log x) * (logN + deg * Real.log x) :=
            mul_le_mul (by linarith) hB_ge1 zero_le_one (by linarith)
    calc (L.poleOrderAtOne : ℝ) * |(u + y) / 2 - x|
        ≤ Real.sqrt x := h1
      _ = Real.sqrt x * 1 := by ring
      _ ≤ Real.sqrt x * (2 * Real.log x * (logN + deg * Real.log x)) :=
          mul_le_mul_of_nonneg_left hprod_ge1 hsqx_pos.le
      _ = 2 * Real.sqrt x * Real.log x * (logN + deg * Real.log x) := by ring
  -- Bound 2: `‖logDeriv Λ₀ 0‖ ≤ (C_2 + 8 * C_Z) * (logN + deg * log x)` under RH.
  have hbd2 : ‖logDeriv L.data.entireCompletion 0‖ ≤
      2 * (C_2 + 8 * C_Z) * Real.sqrt x * Real.log x * (logN + deg * Real.log x) := by
    have h0_le : ‖logDeriv L.data.entireCompletion 0‖ ≤
        (C_2 + 8 * C_Z) * (logN + deg * Real.log x) :=
      (norm_logDeriv_entireCompletion_zero_le_of_re_eq_half hC2 hCZ_tsum L hRH).trans
        (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
    have hscale : (1 : ℝ) ≤ 2 * Real.sqrt x * Real.log x := by
      simpa using mul_le_mul (by linarith : (1 : ℝ) ≤ 2 * Real.sqrt x) hlogx_ge1 zero_le_one
        (by linarith)
    calc ‖logDeriv L.data.entireCompletion 0‖
        ≤ 1 * ((C_2 + 8 * C_Z) * (logN + deg * Real.log x)) := by linarith
      _ ≤ (2 * Real.sqrt x * Real.log x) * ((C_2 + 8 * C_Z) * (logN + deg * Real.log x)) :=
          mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = 2 * (C_2 + 8 * C_Z) * Real.sqrt x * Real.log x * (logN + deg * Real.log x) := by ring
  have hmono_b : logN + deg ≤ Real.log x * (logN + deg * Real.log x) := by
    have hle_b : logN + deg ≤ logN + deg * Real.log x := by
      have : deg ≤ deg * Real.log x := le_mul_of_one_le_right (by linarith) hlogx_ge1
      linarith
    calc logN + deg ≤ 1 * (logN + deg * Real.log x) := by linarith
      _ ≤ Real.log x * (logN + deg * Real.log x) :=
        mul_le_mul_of_nonneg_right hlogx_ge1 (by linarith)
  -- Bound 3: small-box residue `‖Res₀(gammaPolarPart * g_diff)‖ ≤ 16 * C_G * √x * (logN + deg)`.
  have hbd3 : ‖TauCeti.Contour.residue (fun z => gammaPolarPart L z * g_diff z) 0‖ ≤
      16 * C_G * Real.sqrt x * Real.log x * (logN + deg * Real.log x) := by
    calc ‖TauCeti.Contour.residue (fun z => gammaPolarPart L z * g_diff z) 0‖
        ≤ C_G * (16 * Real.sqrt x) * (logN + deg) :=
          norm_residue_gammaPolarPart_rieszDiff_le hCG L hx hy1 hu1 hyu hu_hi hdiff
      _ ≤ C_G * (16 * Real.sqrt x) * (Real.log x * (logN + deg * Real.log x)) :=
          mul_le_mul_of_nonneg_left hmono_b (by positivity)
      _ = 16 * C_G * Real.sqrt x * Real.log x * (logN + deg * Real.log x) := by ring
  -- Bound 4: left vertical integral difference `‖(Lu - Ly) / √x‖ ≤ 4 * C_V * (logN + deg)`.
  have hbd4 : ‖(Lu - Ly) / (Real.sqrt x : ℂ)‖ ≤
      4 * C_V * Real.sqrt x * Real.log x * (logN + deg * Real.log x) := by
    have hsq_u : Real.sqrt u ≤ 2 * Real.sqrt x := by
      calc Real.sqrt u ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 4 * Real.sqrt x := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt x := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqx_pos]
    have hnum : ‖Lu - Ly‖ ≤ 3 * C_V * Real.sqrt x * (logN + deg) := by
      have h1 : C_V * Real.sqrt u * (logN + deg) ≤ 2 * C_V * Real.sqrt x * (logN + deg) := by
        calc C_V * Real.sqrt u * (logN + deg)
            ≤ C_V * (2 * Real.sqrt x) * (logN + deg) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_u hCV_pos.le) (by linarith)
          _ = 2 * C_V * Real.sqrt x * (logN + deg) := by ring
      have h2 : C_V * Real.sqrt y * (logN + deg) ≤ C_V * Real.sqrt x * (logN + deg) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hyx) hCV_pos.le)
          (by linarith)
      linarith [norm_sub_le Lu Ly, (hCV L hu1).2, (hCV L hy1).2]
    have hdiv : ‖Lu - Ly‖ / Real.sqrt x ≤ 3 * C_V * (logN + deg) := by
      rw [div_le_iff₀ hsqx_pos]; linarith
    calc ‖Lu - Ly‖ / Real.sqrt x ≤ 4 * C_V * 1 * (logN + deg) := by
          have : 0 ≤ C_V * (logN + deg) := by positivity
          linarith
      _ ≤ 4 * C_V * Real.sqrt x * (Real.log x * (logN + deg * Real.log x)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith)
            (by positivity)) hmono_b (by positivity)
            (by positivity)
      _ = 4 * C_V * Real.sqrt x * Real.log x * (logN + deg * Real.log x) := by ring
  -- Bound 5: zero sum `‖∑' ρ, m_ρ * g_diff ρ‖`.
  have hbd5 : ‖∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        (L.zeroOrder ρ : ℂ) * g_diff ρ‖ ≤
      (32 * C_B1 + 16 * C_B2) * Real.sqrt x * Real.log x * (logN + deg * Real.log x) :=
    norm_tsum_zero_rieszDiff_le_of_re_eq_half hCZ_tsum hCB1_pos hCB1 hCB2_pos hCB2 L hRH
      hx hyx hy1 hu1 hyu hu_hi hdiff
  -- Combine all 5 bounds via the triangle inequality.
  have htri : ∀ a b c d e : ℂ, ‖a - b - c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := fun a b c d e =>
    by linarith [norm_add_le (a - b - c + d) e, norm_add_le (a - b - c) d,
      norm_sub_le (a - b) c, norm_sub_le a b]
  refine (htri _ _ _ _ _).trans ?_; dsimp only [C]; linarith

end StandardLData

end Papers.arxiv_2202_07961

end
