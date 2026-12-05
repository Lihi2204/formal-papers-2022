module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Wang, Zheng Chen, Han Wang, Jun Li,
   "Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target",
   arXiv:2201.02021v1, https://arxiv.org/abs/2201.02021, DOI: https://doi.org/10.2514/1.G006666.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02021.Kinematics
public import Papers.arxiv_2201_02021.Symmetries

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Existence of Feasible and Optimal Controls for Problem 1

This module proves existence of feasible and globally optimal $L^2([0, t_f])$ controls for
Problem 1 and characterizes the exact feasibility and optimality region in
both Cartesian and polar coordinates, resolving the boundary condition of $\mathcal{F}_P$ in
Section 3.3 (`main.tex:365`) of Kun Wang, Zheng Chen, Han Wang, and Jun Li,
*Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target* (`arXiv:2201.02021v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_02021.exists_isFeasibleControl_of_dist_lt`: explicit constructive
  steering from any strict interior initial condition `polarRadius x₀ y₀ < t_f` (`0 < t_f`) via a
  constant-turn alignment arc followed by a symmetric four-arc zig-zag (or a full circle from
  `(0, 0)`).
* `Papers.arxiv_2201_02021.exists_isOptimalControl_of_dist_lt`: direct-method existence of an
  optimal control when `polarRadius x₀ y₀ < t_f` (`0 < t_f`) via weak sequential compactness in
  $L^2([0, t_f])$, weak lower semicontinuity of the $L^2$ norm, and dominated convergence.
* `Papers.arxiv_2201_02021.exists_isFeasibleControl_iff`,
  `Papers.arxiv_2201_02021.exists_isOptimalControl_iff`: complete Cartesian existence
  characterizations (`0 < t_f` and either `r₀ < t_f` or the straight-line boundary
  `(x₀, y₀) = (-t_f cos θ₀, -t_f sin θ₀)`).
* `Papers.arxiv_2201_02021.IsPolarFeasible.exists_isOptimalControl`,
  `Papers.arxiv_2201_02021.IsPolarFeasible.exists_cartesian_isOptimalControl`,
  `Papers.arxiv_2201_02021.isPolarFeasible_iff_exists_isFeasibleControl`,
  `Papers.arxiv_2201_02021.isPolarFeasible_iff_exists_isOptimalControl`: polar-coordinate
  existence and equivalence with the repaired polar feasible set `IsPolarFeasible`.

## Source correspondence

* `main.tex`:
  * Section 2 (Problem 1, lines 170--177): `exists_isFeasibleControl_of_dist_lt`,
    `exists_isOptimalControl_of_dist_lt`, `exists_isOptimalControl_iff`.
  * Section 3.3 ($\mathcal{F}_P$, Eq. (15), lines 363--367):
    `IsPolarFeasible.exists_isOptimalControl`,
    `isPolarFeasible_iff_exists_isFeasibleControl`, `isPolarFeasible_iff_exists_isOptimalControl`.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2201_02021

/-! ### Constructive Feasibility on `r₀ < t_f` -/

private lemma abs_cos_sub_cos_le_abs (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  rw [← Real.sin_add_pi_div_two x, ← Real.sin_add_pi_div_two y]
  simpa only [add_sub_add_right_eq_sub] using
    Real.abs_sin_sub_sin_le (x + Real.pi / 2) (y + Real.pi / 2)

private lemma exists_cos_sin_eq {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ φ : ℝ, Real.cos φ = a ∧ Real.sin φ = b := by
  have ha : a ∈ Icc (-1 : ℝ) 1 := by
    have hsq : a ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg b]
    exact abs_le_of_sq_le_sq' hsq zero_le_one
  have h1a : 1 - a ^ 2 = b ^ 2 := by linarith
  by_cases hb : 0 ≤ b
  · refine ⟨Real.arccos a, Real.cos_arccos ha.1 ha.2, ?_⟩
    rw [Real.sin_arccos, h1a, Real.sqrt_sq hb]
  · refine ⟨-Real.arccos a, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos ha.1 ha.2]
    · rw [Real.sin_neg, Real.sin_arccos, h1a, Real.sqrt_sq_eq_abs,
        abs_of_neg (lt_of_not_ge hb), neg_neg]

private lemma norm_integral_cos_sin_le {a b : ℝ} (hab : a ≤ b) (θ : ℝ → ℝ)
    (hθ : ContinuousOn θ (Icc a b)) :
    (∫ s in a..b, Real.cos (θ s)) ^ 2 + (∫ s in a..b, Real.sin (θ s)) ^ 2 ≤ (b - a) ^ 2 := by
  let dx := ∫ s in a..b, Real.cos (θ s)
  let dy := ∫ s in a..b, Real.sin (θ s)
  let d := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hd_sq : d ^ 2 = dx ^ 2 + dy ^ 2 := Real.sq_sqrt (by positivity)
  rcases eq_or_ne d 0 with hd0 | hd0
  · rw [← hd_sq, hd0, zero_pow two_ne_zero]; positivity
  · have hc_int : IntervalIntegrable (fun s ↦ Real.cos (θ s)) volume a b :=
      (Real.continuous_cos.comp_continuousOn hθ).intervalIntegrable_of_Icc hab
    have hs_int : IntervalIntegrable (fun s ↦ Real.sin (θ s)) volume a b :=
      (Real.continuous_sin.comp_continuousOn hθ).intervalIntegrable_of_Icc hab
    have hlin : d = ∫ s in a..b, (dx / d) * Real.cos (θ s) + (dy / d) * Real.sin (θ s) := by
      rw [intervalIntegral.integral_add (hc_int.const_mul _) (hs_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      change d = (dx / d) * dx + (dy / d) * dy
      field_simp [hd0]; exact hd_sq
    have hle : d ≤ ∫ _ in a..b, (1 : ℝ) := by
      rw [hlin]
      refine intervalIntegral.integral_mono_on hab
        ((hc_int.const_mul _).add (hs_int.const_mul _)) intervalIntegrable_const fun s _ ↦ ?_
      have hsq : (dx / d) ^ 2 + (dy / d) ^ 2 = 1 := by field_simp [hd0]; exact hd_sq.symm
      have hcs := Real.cos_sq_add_sin_sq (θ s)
      have hb : ((dx / d) * Real.cos (θ s) + (dy / d) * Real.sin (θ s)) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg ((dx / d) * Real.sin (θ s) - (dy / d) * Real.cos (θ s))]
      nlinarith [sq_nonneg (((dx / d) * Real.cos (θ s) + (dy / d) * Real.sin (θ s)) - 1)]
    have hrhs : ∫ _ in a..b, (1 : ℝ) = b - a := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hd_le : d ≤ b - a := hle.trans_eq hrhs
    have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
    rw [← hd_sq]
    exact pow_le_pow_left₀ hd_nn hd_le 2

private lemma feasible_from_origin {t_f θ₀ : ℝ} (htf : 0 < t_f) :
    ∃ u : ℝ → ℝ, IsFeasibleControl t_f 0 0 θ₀ u := by
  let ω : ℝ := 2 * Real.pi / t_f
  let u : ℝ → ℝ := fun _ ↦ ω
  have hω : ω ≠ 0 := (div_pos Real.two_pi_pos htf).ne'
  have hθ (s : ℝ) : headingOf θ₀ u s = θ₀ + ω * s := by
    rw [headingOf_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  have hx : posXOf 0 θ₀ u t_f = 0 := by
    rw [posXOf_def, zero_add]
    have hcongr : ∫ s in (0 : ℝ)..t_f, Real.cos (headingOf θ₀ u s) =
        ∫ s in (0 : ℝ)..t_f, Real.cos (θ₀ + ω * s) :=
      intervalIntegral.integral_congr fun s _ ↦ congrArg Real.cos (hθ s)
    rw [hcongr]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t_f,
        HasDerivAt (fun r ↦ Real.sin (θ₀ + ω * r) / ω) (Real.cos (θ₀ + ω * s)) s := fun s _ ↦ by
      have h1 := (((hasDerivAt_id s).const_mul ω).const_add θ₀).sin.div_const ω
      refine h1.congr_deriv ?_
      change Real.cos (θ₀ + ω * s) * (ω * 1) / ω = Real.cos (θ₀ + ω * s)
      field_simp [hω]
    have hint : IntervalIntegrable (fun s ↦ Real.cos (θ₀ + ω * s)) volume 0 t_f :=
      (Real.continuous_cos.comp
        (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable 0 t_f
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, add_zero,
      show θ₀ + ω * t_f = θ₀ + 2 * Real.pi by simp only [ω]; field_simp [htf.ne'],
      Real.sin_add_two_pi, sub_self]
  have hy : posYOf 0 θ₀ u t_f = 0 := by
    rw [posYOf_def, zero_add]
    have hcongr : ∫ s in (0 : ℝ)..t_f, Real.sin (headingOf θ₀ u s) =
        ∫ s in (0 : ℝ)..t_f, Real.sin (θ₀ + ω * s) :=
      intervalIntegral.integral_congr fun s _ ↦ congrArg Real.sin (hθ s)
    rw [hcongr]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t_f,
        HasDerivAt (fun r ↦ -Real.cos (θ₀ + ω * r) / ω) (Real.sin (θ₀ + ω * s)) s := fun s _ ↦ by
      have h1 := (((hasDerivAt_id s).const_mul ω).const_add θ₀).cos.neg.div_const ω
      refine h1.congr_deriv ?_
      change -(-Real.sin (θ₀ + ω * s) * (ω * 1)) / ω = Real.sin (θ₀ + ω * s)
      field_simp [hω]
    have hint : IntervalIntegrable (fun s ↦ Real.sin (θ₀ + ω * s)) volume 0 t_f :=
      (Real.continuous_sin.comp
        (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable 0 t_f
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, add_zero,
      show θ₀ + ω * t_f = θ₀ + 2 * Real.pi by simp only [ω]; field_simp [htf.ne'],
      Real.cos_add_two_pi, sub_self]
  exact ⟨u, isFeasibleControl_mk htf (isL2Control_of_continuousOn continuousOn_const) hx hy⟩

private lemma continuous_integral_cos_arc (θ d : ℝ) (hd : 0 < d) :
    Continuous (fun α ↦ ∫ s in (0 : ℝ)..d, Real.cos (θ + α * (s / d))) := by
  rw [Metric.continuous_iff]
  intro α γ hγ
  refine ⟨γ / (d + 1), div_pos hγ (by positivity), fun α' hα' ↦ ?_⟩
  rw [Real.dist_eq] at hα' ⊢
  have h1 : IntervalIntegrable (fun s ↦ Real.cos (θ + α' * (s / d))) volume 0 d :=
    (Real.continuous_cos.comp
      (continuous_const.add (continuous_const.mul (continuous_id.div_const d)))).intervalIntegrable
      0 d
  have h2 : IntervalIntegrable (fun s ↦ Real.cos (θ + α * (s / d))) volume 0 d :=
    (Real.continuous_cos.comp
      (continuous_const.add (continuous_const.mul (continuous_id.div_const d)))).intervalIntegrable
      0 d
  rw [← intervalIntegral.integral_sub h1 h2]
  have hle1 : |∫ s in (0 : ℝ)..d, (Real.cos (θ + α' * (s / d)) - Real.cos (θ + α * (s / d)))| ≤
      ∫ s in (0 : ℝ)..d, |Real.cos (θ + α' * (s / d)) - Real.cos (θ + α * (s / d))| :=
    intervalIntegral.abs_integral_le_integral_abs hd.le
  have hint_abs : IntervalIntegrable
      (fun s ↦ |Real.cos (θ + α' * (s / d)) - Real.cos (θ + α * (s / d))|) volume 0 d :=
    ((Real.continuous_cos.comp (continuous_const.add
        (continuous_const.mul (continuous_id.div_const d)))).sub
      (Real.continuous_cos.comp (continuous_const.add
        (continuous_const.mul (continuous_id.div_const d))))).abs.intervalIntegrable 0 d
  have hle2 : ∫ s in (0 : ℝ)..d,
        |Real.cos (θ + α' * (s / d)) - Real.cos (θ + α * (s / d))| ≤
      ∫ _ in (0 : ℝ)..d, |α' - α| := by
    refine intervalIntegral.integral_mono_on hd.le hint_abs intervalIntegrable_const fun s hs ↦ ?_
    refine (abs_cos_sub_cos_le_abs _ _).trans ?_
    rw [show θ + α' * (s / d) - (θ + α * (s / d)) = (α' - α) * (s / d) by ring, abs_mul]
    have hsd : |s / d| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg hs.1 hd.le), div_le_one hd]
      exact hs.2
    nlinarith [abs_nonneg (α' - α)]
  have hle3 : ∫ _ in (0 : ℝ)..d, |α' - α| = d * |α' - α| := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hfin : d * |α' - α| < γ := by
    have hlt : (d + 1) * |α' - α| < γ := by rwa [← lt_div_iff₀' (by positivity : 0 < d + 1)]
    nlinarith [abs_nonneg (α' - α)]
  linarith

private noncomputable def zigzagControl (c₀ ω ε L t : ℝ) : ℝ :=
  if t ≤ ε then c₀
  else if t ≤ ε + L then ω
  else if t ≤ ε + 2 * L then -ω
  else if t ≤ ε + 3 * L then -ω
  else ω

private lemma isL2Control_zigzagControl (c₀ ω ε L t_f : ℝ) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (ht_eq : ε + 4 * L = t_f) : IsL2Control t_f (zigzagControl c₀ ω ε L) := by
  have hc₀ : IsL2Control t_f (fun _ ↦ c₀) := isL2Control_of_continuousOn continuousOn_const
  have hωp : IsL2Control t_f (fun _ ↦ ω) := isL2Control_of_continuousOn continuousOn_const
  have hωn : IsL2Control t_f (fun _ ↦ -ω) := isL2Control_of_continuousOn continuousOn_const
  have h4 := hωn.piecewise (t_bar := ε + 3 * L) (by linarith) (by linarith) hωp
  have h3 := hωn.piecewise (t_bar := ε + 2 * L) (by linarith) (by linarith) h4
  have h2 := hωp.piecewise (t_bar := ε + L) (by linarith) (by linarith) h3
  exact hc₀.piecewise (t_bar := ε) hε (by linarith) h2

private lemma zigzag_pos_eq (x₀ y₀ θ₀ c₀ ω ε L t_f : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (ht_eq : ε + 4 * L = t_f) :
    let u := zigzagControl c₀ ω ε L
    let θ₁ := θ₀ + c₀ * ε
    posXOf x₀ θ₀ u t_f =
        x₀ + (∫ s in (0 : ℝ)..ε, Real.cos (θ₀ + c₀ * s)) +
          Real.cos θ₁ * (4 * ∫ r in (0 : ℝ)..L, Real.cos (ω * r)) ∧
      posYOf y₀ θ₀ u t_f =
        y₀ + (∫ s in (0 : ℝ)..ε, Real.sin (θ₀ + c₀ * s)) +
          Real.sin θ₁ * (4 * ∫ r in (0 : ℝ)..L, Real.cos (ω * r)) := by
  intro u θ₁
  have huL2 : IsL2Control t_f u := isL2Control_zigzagControl c₀ ω ε L t_f hε.le hL.le ht_eq
  have hu_int {a b : ℝ} (ha : a ∈ Icc 0 t_f) (hb : b ∈ Icc 0 t_f) :
      IntervalIntegrable u volume a b :=
    huL2.intervalIntegrable ha hb
  have ha0 : (0 : ℝ) ∈ Icc 0 t_f := ⟨le_rfl, by linarith⟩
  have ha1 : ε ∈ Icc 0 t_f := ⟨hε.le, by linarith⟩
  have ha2 : ε + L ∈ Icc 0 t_f := ⟨by linarith, by linarith⟩
  have ha3 : ε + 2 * L ∈ Icc 0 t_f := ⟨by linarith, by linarith⟩
  have ha4 : ε + 3 * L ∈ Icc 0 t_f := ⟨by linarith, by linarith⟩
  have ha5 : t_f ∈ Icc 0 t_f := ⟨by linarith, le_rfl⟩
  have hint_piece {a b : ℝ} (c : ℝ) (hab : a ≤ b)
      (hfun : ∀ s ∈ Ioc a b, u s = c) : ∫ s in a..b, u s = c * (b - a) := by
    rw [intervalIntegral.integral_of_le hab,
      setIntegral_congr_fun measurableSet_Ioc hfun, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]
  have hθ_p0 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ ε) : headingOf θ₀ u t = θ₀ + c₀ * t := by
    rw [headingOf_def, hint_piece c₀ ht0 fun s hs ↦ by simp [u, zigzagControl, hs.2.trans ht1]]
    ring
  have hθ_ε : headingOf θ₀ u ε = θ₁ := by rw [hθ_p0 hε.le le_rfl]
  have hθ_p1 {t : ℝ} (ht1 : ε ≤ t) (ht2 : t ≤ ε + L) :
      headingOf θ₀ u t = θ₁ + ω * (t - ε) := by
    rw [headingOf_def, ← intervalIntegral.integral_add_adjacent_intervals
      (hu_int ha0 ha1) (hu_int ha1 ⟨by linarith, by linarith⟩),
      ← add_assoc, ← headingOf_def, hθ_ε,
      hint_piece ω ht1 fun s hs ↦ by simp [u, zigzagControl, not_le.mpr hs.1, hs.2.trans ht2]]
  have hθ_ε1 : headingOf θ₀ u (ε + L) = θ₁ + ω * L := by
    rw [hθ_p1 (by linarith) le_rfl, add_sub_cancel_left]
  have hθ_p2 {t : ℝ} (ht2 : ε + L ≤ t) (ht3 : t ≤ ε + 2 * L) :
      headingOf θ₀ u t = θ₁ + ω * (ε + 2 * L - t) := by
    rw [headingOf_def, ← intervalIntegral.integral_add_adjacent_intervals
      (hu_int ha0 ha2) (hu_int ha2 ⟨by linarith, by linarith⟩),
      ← add_assoc, ← headingOf_def, hθ_ε1,
      hint_piece (-ω) ht2 fun s hs ↦ by
        simp [u, zigzagControl, not_le.mpr (by linarith [hs.1] : ε < s),
          not_le.mpr hs.1, hs.2.trans ht3]]
    ring
  have hθ_ε2 : headingOf θ₀ u (ε + 2 * L) = θ₁ := by
    rw [hθ_p2 (by linarith) le_rfl, sub_self, mul_zero, add_zero]
  have hθ_p3 {t : ℝ} (ht3 : ε + 2 * L ≤ t) (ht4 : t ≤ ε + 3 * L) :
      headingOf θ₀ u t = θ₁ - ω * (t - (ε + 2 * L)) := by
    rw [headingOf_def, ← intervalIntegral.integral_add_adjacent_intervals
      (hu_int ha0 ha3) (hu_int ha3 ⟨by linarith, by linarith⟩),
      ← add_assoc, ← headingOf_def, hθ_ε2,
      hint_piece (-ω) ht3 fun s hs ↦ by
        simp [u, zigzagControl, not_le.mpr (by linarith [hs.1] : ε < s),
          not_le.mpr (by linarith [hs.1] : ε + L < s), not_le.mpr hs.1, hs.2.trans ht4]]
    ring
  have hθ_ε3 : headingOf θ₀ u (ε + 3 * L) = θ₁ - ω * L := by
    rw [hθ_p3 (by linarith) le_rfl]
    ring
  have hθ_p4 {t : ℝ} (ht4 : ε + 3 * L ≤ t) (ht5 : t ≤ t_f) :
      headingOf θ₀ u t = θ₁ - ω * (t_f - t) := by
    rw [headingOf_def, ← intervalIntegral.integral_add_adjacent_intervals
      (hu_int ha0 ha4) (hu_int ha4 ⟨by linarith, ht5⟩),
      ← add_assoc, ← headingOf_def, hθ_ε3,
      hint_piece ω ht4 fun s hs ↦ by
        simp [u, zigzagControl, not_le.mpr (by linarith [hs.1] : ε < s),
          not_le.mpr (by linarith [hs.1] : ε + L < s),
          not_le.mpr (by linarith [hs.1] : ε + 2 * L < s), not_le.mpr hs.1]]
    rw [← ht_eq]; ring
  have hsplit (F : ℝ → ℝ) (hF : ContinuousOn F (Icc 0 t_f)) :
      ∫ s in (0 : ℝ)..t_f, F s =
        (∫ s in (0 : ℝ)..ε, F s) + (∫ s in ε..(ε + L), F s) +
        (∫ s in (ε + L)..(ε + 2 * L), F s) + (∫ s in (ε + 2 * L)..(ε + 3 * L), F s) +
        (∫ s in (ε + 3 * L)..t_f, F s) := by
    have hi {a b : ℝ} (ha : a ∈ Icc 0 t_f) (hb : b ∈ Icc 0 t_f) (hab : a ≤ b) :
        IntervalIntegrable F volume a b :=
      (hF.mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hi ha0 ha4 (by linarith)) (hi ha4 ha5 (by linarith)),
      ← intervalIntegral.integral_add_adjacent_intervals
          (hi ha0 ha3 (by linarith)) (hi ha3 ha4 (by linarith)),
      ← intervalIntegral.integral_add_adjacent_intervals
          (hi ha0 ha2 (by linarith)) (hi ha2 ha3 (by linarith)),
      ← intervalIntegral.integral_add_adjacent_intervals
          (hi ha0 ha1 hε.le) (hi ha1 ha2 (by linarith))]
  have hc_cont : ContinuousOn (fun s ↦ Real.cos (headingOf θ₀ u s)) (Icc 0 t_f) :=
    Real.continuous_cos.comp_continuousOn (continuousOn_headingOf (by linarith) θ₀ huL2)
  have hs_cont : ContinuousOn (fun s ↦ Real.sin (headingOf θ₀ u s)) (Icc 0 t_f) :=
    Real.continuous_sin.comp_continuousOn (continuousOn_headingOf (by linarith) θ₀ huL2)
  have hint_cos_L : IntervalIntegrable (fun r ↦ Real.cos (θ₁ + ω * r)) volume 0 L :=
    (Real.continuous_cos.comp
      (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable 0 L
  have hint_cos_Ln : IntervalIntegrable (fun r ↦ Real.cos (θ₁ - ω * r)) volume 0 L :=
    (Real.continuous_cos.comp
      (continuous_const.sub (continuous_const.mul continuous_id))).intervalIntegrable 0 L
  have hint_sin_L : IntervalIntegrable (fun r ↦ Real.sin (θ₁ + ω * r)) volume 0 L :=
    (Real.continuous_sin.comp
      (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable 0 L
  have hint_sin_Ln : IntervalIntegrable (fun r ↦ Real.sin (θ₁ - ω * r)) volume 0 L :=
    (Real.continuous_sin.comp
      (continuous_const.sub (continuous_const.mul continuous_id))).intervalIntegrable 0 L
  constructor
  · rw [posXOf_def, hsplit _ hc_cont]
    have h0 : ∫ s in (0 : ℝ)..ε, Real.cos (headingOf θ₀ u s) =
        ∫ s in (0 : ℝ)..ε, Real.cos (θ₀ + c₀ * s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hε.le] at hs; rw [hθ_p0 hs.1 hs.2]
    have h1 : ∫ s in ε..(ε + L), Real.cos (headingOf θ₀ u s) =
        ∫ r in (0 : ℝ)..L, Real.cos (θ₁ + ω * r) := by
      rw [intervalIntegral.integral_congr (g := fun s ↦ Real.cos (θ₁ + ω * (s - ε)))
          fun s hs ↦ by rw [uIcc_of_le (by linarith)] at hs; rw [hθ_p1 hs.1 hs.2],
        intervalIntegral.integral_comp_sub_right (fun r ↦ Real.cos (θ₁ + ω * r)) ε]
      simp
    have h2 : ∫ s in (ε + L)..(ε + 2 * L), Real.cos (headingOf θ₀ u s) =
        ∫ r in (0 : ℝ)..L, Real.cos (θ₁ + ω * r) := by
      rw [intervalIntegral.integral_congr (g := fun s ↦ Real.cos (θ₁ + ω * (ε + 2 * L - s)))
          fun s hs ↦ by rw [uIcc_of_le (by linarith)] at hs; rw [hθ_p2 hs.1 hs.2],
        intervalIntegral.integral_comp_sub_left (fun r ↦ Real.cos (θ₁ + ω * r)) (ε + 2 * L)]
      simp [show ε + 2 * L - (ε + L) = L by ring]
    have h3 : ∫ s in (ε + 2 * L)..(ε + 3 * L), Real.cos (headingOf θ₀ u s) =
        ∫ r in (0 : ℝ)..L, Real.cos (θ₁ - ω * r) := by
      rw [intervalIntegral.integral_congr (g := fun s ↦ Real.cos (θ₁ - ω * (s - (ε + 2 * L))))
          fun s hs ↦ by rw [uIcc_of_le (by linarith)] at hs; rw [hθ_p3 hs.1 hs.2],
        intervalIntegral.integral_comp_sub_right (fun r ↦ Real.cos (θ₁ - ω * r)) (ε + 2 * L)]
      simp [show ε + 3 * L - (ε + 2 * L) = L by ring]
    have h4 : ∫ s in (ε + 3 * L)..t_f, Real.cos (headingOf θ₀ u s) =
        ∫ r in (0 : ℝ)..L, Real.cos (θ₁ - ω * r) := by
      rw [intervalIntegral.integral_congr (g := fun s ↦ Real.cos (θ₁ - ω * (t_f - s)))
          fun s hs ↦ by rw [uIcc_of_le (by linarith)] at hs; rw [hθ_p4 hs.1 hs.2],
        intervalIntegral.integral_comp_sub_left (fun r ↦ Real.cos (θ₁ - ω * r)) t_f]
      simp [show t_f - (ε + 3 * L) = L by linarith [ht_eq]]
    have hpair : (∫ r in (0 : ℝ)..L, Real.cos (θ₁ + ω * r)) +
        (∫ r in (0 : ℝ)..L, Real.cos (θ₁ - ω * r)) =
        (2 * Real.cos θ₁) * ∫ r in (0 : ℝ)..L, Real.cos (ω * r) := by
      rw [← intervalIntegral.integral_add hint_cos_L hint_cos_Ln,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [Real.cos_add, Real.cos_sub]; ring
    rw [h0, h1, h2, h3, h4]
    linear_combination 2 * hpair
  · rw [posYOf_def, hsplit _ hs_cont]
    have h0 : ∫ s in (0 : ℝ)..ε, Real.sin (headingOf θ₀ u s) =
        ∫ s in (0 : ℝ)..ε, Real.sin (θ₀ + c₀ * s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hε.le] at hs; rw [hθ_p0 hs.1 hs.2]
    have h1 : ∫ s in ε..(ε + L), Real.sin (headingOf θ₀ u s) =
        ∫ r in (0 : ℝ)..L, Real.sin (θ₁ + ω * r) := by
      rw [intervalIntegral.integral_congr (g := fun s ↦ Real.sin (θ₁ + ω * (s - ε)))
          fun s hs ↦ by rw [uIcc_of_le (by linarith)] at hs; rw [hθ_p1 hs.1 hs.2],
        intervalIntegral.integral_comp_sub_right (fun r ↦ Real.sin (θ₁ + ω * r)) ε]
      simp
    have h2 : ∫ s in (ε + L)..(ε + 2 * L), Real.sin (headingOf θ₀ u s) =
        ∫ r in (0 : ℝ)..L, Real.sin (θ₁ + ω * r) := by
      rw [intervalIntegral.integral_congr (g := fun s ↦ Real.sin (θ₁ + ω * (ε + 2 * L - s)))
          fun s hs ↦ by rw [uIcc_of_le (by linarith)] at hs; rw [hθ_p2 hs.1 hs.2],
        intervalIntegral.integral_comp_sub_left (fun r ↦ Real.sin (θ₁ + ω * r)) (ε + 2 * L)]
      simp [show ε + 2 * L - (ε + L) = L by ring]
    have h3 : ∫ s in (ε + 2 * L)..(ε + 3 * L), Real.sin (headingOf θ₀ u s) =
        ∫ r in (0 : ℝ)..L, Real.sin (θ₁ - ω * r) := by
      rw [intervalIntegral.integral_congr (g := fun s ↦ Real.sin (θ₁ - ω * (s - (ε + 2 * L))))
          fun s hs ↦ by rw [uIcc_of_le (by linarith)] at hs; rw [hθ_p3 hs.1 hs.2],
        intervalIntegral.integral_comp_sub_right (fun r ↦ Real.sin (θ₁ - ω * r)) (ε + 2 * L)]
      simp [show ε + 3 * L - (ε + 2 * L) = L by ring]
    have h4 : ∫ s in (ε + 3 * L)..t_f, Real.sin (headingOf θ₀ u s) =
        ∫ r in (0 : ℝ)..L, Real.sin (θ₁ - ω * r) := by
      rw [intervalIntegral.integral_congr (g := fun s ↦ Real.sin (θ₁ - ω * (t_f - s)))
          fun s hs ↦ by rw [uIcc_of_le (by linarith)] at hs; rw [hθ_p4 hs.1 hs.2],
        intervalIntegral.integral_comp_sub_left (fun r ↦ Real.sin (θ₁ - ω * r)) t_f]
      simp [show t_f - (ε + 3 * L) = L by linarith [ht_eq]]
    have hpair : (∫ r in (0 : ℝ)..L, Real.sin (θ₁ + ω * r)) +
        (∫ r in (0 : ℝ)..L, Real.sin (θ₁ - ω * r)) =
        (2 * Real.sin θ₁) * ∫ r in (0 : ℝ)..L, Real.cos (ω * r) := by
      rw [← intervalIntegral.integral_add hint_sin_L hint_sin_Ln,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [Real.sin_add, Real.sin_sub]; ring
    rw [h0, h1, h2, h3, h4]
    linear_combination 2 * hpair

private lemma feasible_neg_radius {r₀ t_f : ℝ} (hr0 : 0 < r₀) (hrt : r₀ < t_f) (θ₀ : ℝ) :
    ∃ u : ℝ → ℝ, IsFeasibleControl t_f (-r₀) 0 θ₀ u := by
  let ε : ℝ := min (r₀ / 4) ((t_f - r₀) / 4)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_r : ε ≤ r₀ / 4 := min_le_left _ _
  have hε_t : ε ≤ (t_f - r₀) / 4 := min_le_right _ _
  let X₁ : ℝ → ℝ := fun α ↦ -r₀ + ∫ s in (0 : ℝ)..ε, Real.cos (θ₀ + (α / ε) * s)
  let Y₁ : ℝ → ℝ := fun α ↦ ∫ s in (0 : ℝ)..ε, Real.sin (θ₀ + (α / ε) * s)
  have hX₁_cont : Continuous X₁ := by
    have heq : X₁ = fun α ↦ -r₀ + ∫ s in (0 : ℝ)..ε, Real.cos (θ₀ + α * (s / ε)) := by
      ext α
      simp only [X₁]
      congr 1
      exact intervalIntegral.integral_congr fun s _ ↦ by ring_nf
    rw [heq]
    exact continuous_const.add (continuous_integral_cos_arc θ₀ ε hε)
  have hY₁_cont : Continuous Y₁ := by
    have heq : Y₁ = fun α ↦ ∫ s in (0 : ℝ)..ε, Real.cos ((θ₀ - Real.pi / 2) + α * (s / ε)) := by
      ext α
      simp only [Y₁]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [show (θ₀ - Real.pi / 2) + α * (s / ε) = (θ₀ + (α / ε) * s) - Real.pi / 2 by ring,
        Real.cos_sub_pi_div_two]
    rw [heq]
    exact continuous_integral_cos_arc (θ₀ - Real.pi / 2) ε hε
  have hX₁_upper (α : ℝ) : X₁ α ≤ -(3 / 4) * r₀ := by
    have hint : IntervalIntegrable (fun s ↦ Real.cos (θ₀ + (α / ε) * s)) volume 0 ε :=
      (Real.continuous_cos.comp
        (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable 0 ε
    have hmono : ∫ s in (0 : ℝ)..ε, Real.cos (θ₀ + (α / ε) * s) ≤ ∫ _ in (0 : ℝ)..ε, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hε.le hint intervalIntegrable_const
        fun s _ ↦ Real.cos_le_one _
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hmono
    dsimp only [X₁]; linarith
  let k : ℤ := ⌊(θ₀ + Real.pi) / (2 * Real.pi)⌋
  let ψ₀ : ℝ := θ₀ - (k : ℝ) * (2 * Real.pi)
  have hψ₀_mem : ψ₀ ∈ Ico (-Real.pi) Real.pi := by
    have hle : (k : ℝ) ≤ (θ₀ + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have hlt : (θ₀ + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (k : ℝ) * (2 * Real.pi) ≤ θ₀ + Real.pi := (le_div_iff₀ Real.two_pi_pos).mp hle
    have h2 : θ₀ + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ Real.two_pi_pos).mp hlt
    exact ⟨by linarith, by linarith⟩
  let g : ℝ → ℝ := fun α ↦ ψ₀ + α - Real.arctan (Y₁ α / X₁ α)
  have hg_cont : Continuous g :=
    (continuous_const.add continuous_id).sub
      (Real.continuous_arctan.comp (hY₁_cont.div hX₁_cont fun α ↦ by linarith [hX₁_upper α]))
  have hg_neg : g (-3 * Real.pi / 2) ≤ 0 := by
    have ha := Real.neg_pi_div_two_lt_arctan (Y₁ (-3 * Real.pi / 2) / X₁ (-3 * Real.pi / 2))
    dsimp only [g]; linarith [hψ₀_mem.2]
  have hg_pos : 0 ≤ g (3 * Real.pi / 2) := by
    have ha := Real.arctan_lt_pi_div_two (Y₁ (3 * Real.pi / 2) / X₁ (3 * Real.pi / 2))
    dsimp only [g]; linarith [hψ₀_mem.1]
  have ha_le : -3 * Real.pi / 2 ≤ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨α_star, _, hα_star⟩ := intermediate_value_Icc ha_le hg_cont.continuousOn ⟨hg_neg, hg_pos⟩
  change g α_star = 0 at hα_star
  let x₁ : ℝ := X₁ α_star
  let y₁ : ℝ := Y₁ α_star
  let r₁ : ℝ := polarRadius x₁ y₁
  let θ₁ : ℝ := θ₀ + α_star
  have hx₁_neg : x₁ < 0 := by linarith [hX₁_upper α_star]
  have hr₁_pos : 0 < r₁ := (polarRadius_pos_iff x₁ y₁).mpr (Or.inl hx₁_neg.ne)
  have hr₁_le : r₁ ≤ r₀ + ε := by
    let dx : ℝ := ∫ s in (0 : ℝ)..ε, Real.cos (θ₀ + (α_star / ε) * s)
    let dy : ℝ := ∫ s in (0 : ℝ)..ε, Real.sin (θ₀ + (α_star / ε) * s)
    have hnorm : dx ^ 2 + dy ^ 2 ≤ ε ^ 2 := by
      simpa only [sub_zero, dx, dy] using
        norm_integral_cos_sin_le hε.le (fun s ↦ θ₀ + (α_star / ε) * s)
          (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    have hdx_bound : -dx ≤ ε := by
      have hsq : dx ^ 2 ≤ ε ^ 2 := by linarith [sq_nonneg dy]
      have habs := abs_le_of_sq_le_sq' hsq hε.le
      linarith [habs.1]
    have hx₁_eq : x₁ = -r₀ + dx := rfl
    have hy₁_eq : y₁ = dy := rfl
    have hsq_le : x₁ ^ 2 + y₁ ^ 2 ≤ (r₀ + ε) ^ 2 := by rw [hx₁_eq, hy₁_eq]; nlinarith
    rw [show r₁ = polarRadius x₁ y₁ from rfl, polarRadius_def]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩
  have hr₁_lt : r₁ < t_f - ε := by linarith
  have hθ₁_align : x₁ + r₁ * Real.cos θ₁ = 0 ∧ y₁ + r₁ * Real.sin θ₁ = 0 := by
    have hψ_eq : ψ₀ + α_star = Real.arctan (y₁ / x₁) := by dsimp only [g] at hα_star; linarith
    have hθ_eq : θ₁ = ψ₀ + α_star + (k : ℝ) * (2 * Real.pi) := by simp only [θ₁, ψ₀]; ring
    have hcos : Real.cos θ₁ = Real.cos (Real.arctan (y₁ / x₁)) := by
      rw [hθ_eq, Real.cos_add_int_mul_two_pi, hψ_eq]
    have hsin : Real.sin θ₁ = Real.sin (Real.arctan (y₁ / x₁)) := by
      rw [hθ_eq, Real.sin_add_int_mul_two_pi, hψ_eq]
    have hsqrt_id : Real.sqrt (1 + (y₁ / x₁) ^ 2) = r₁ / (-x₁) := by
      have hneg_pos : 0 < -x₁ := by linarith
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (div_nonneg hr₁_pos.le hneg_pos.le)]
      have hsq : r₁ ^ 2 = x₁ ^ 2 + y₁ ^ 2 := polarRadius_sq x₁ y₁
      field_simp [hx₁_neg.ne]
      linarith
    rw [hcos, Real.cos_arctan, hsqrt_id, hsin, Real.sin_arctan, hsqrt_id]
    constructor
    · field_simp [hx₁_neg.ne, hr₁_pos.ne']; linarith
    · field_simp [hx₁_neg.ne, hr₁_pos.ne']; linarith
  let T : ℝ := t_f - ε
  let L : ℝ := T / 4
  have hT : 0 < T := by linarith
  have hL : 0 < L := by positivity
  let f : ℝ → ℝ := fun φ ↦ 4 * ∫ s in (0 : ℝ)..L, Real.cos (φ * (s / L))
  have hf_cont : Continuous f := by
    simpa only [zero_add] using (continuous_integral_cos_arc 0 L hL).const_mul 4
  have hf0 : f 0 = T := by
    simp only [f, zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      mul_one, L]
    ring
  have hf_pi : f Real.pi = 0 := by
    dsimp only [f]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) L,
        HasDerivAt (fun r ↦ (L / Real.pi) * Real.sin (Real.pi * (r / L)))
          (Real.cos (Real.pi * (s / L))) s := fun s _ ↦ by
      have h1 := (((hasDerivAt_id s).div_const L).const_mul Real.pi).sin.const_mul (L / Real.pi)
      refine h1.congr_deriv ?_
      change (L / Real.pi) * (Real.cos (Real.pi * (s / L)) * (Real.pi * (1 / L))) =
        Real.cos (Real.pi * (s / L))
      field_simp [hL.ne', Real.pi_ne_zero]
    have hint : IntervalIntegrable (fun s ↦ Real.cos (Real.pi * (s / L))) volume 0 L :=
      (Real.continuous_cos.comp
        (continuous_const.mul (continuous_id.div_const L))).intervalIntegrable 0 L
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, div_self hL.ne', mul_one,
      zero_div, mul_zero, Real.sin_pi, Real.sin_zero]
    ring
  have hr₁_mem : r₁ ∈ Icc (f Real.pi) (f 0) := ⟨by linarith [hf_pi], by linarith [hf0]⟩
  obtain ⟨φ_star, _, hφ_star⟩ :=
    intermediate_value_Icc' Real.pi_pos.le hf_cont.continuousOn hr₁_mem
  let c₀ : ℝ := α_star / ε
  let ω : ℝ := φ_star / L
  have ht_eq : ε + 4 * L = t_f := by simp only [L, T]; ring
  have hc₀_eq : θ₀ + c₀ * ε = θ₁ := by simp only [c₀, θ₁]; field_simp [hε.ne']
  have hω_eq : 4 * ∫ r in (0 : ℝ)..L, Real.cos (ω * r) = r₁ := by
    have hcongr : ∫ r in (0 : ℝ)..L, Real.cos (ω * r) =
        ∫ s in (0 : ℝ)..L, Real.cos (φ_star * (s / L)) :=
      intervalIntegral.integral_congr fun s _ ↦ by simp only [ω]; ring_nf
    rw [hcongr]
    exact hφ_star
  obtain ⟨hx_pos, hy_pos⟩ := zigzag_pos_eq (-r₀) 0 θ₀ c₀ ω ε L t_f hε hL ht_eq
  have hx_eq : posXOf (-r₀) θ₀ (zigzagControl c₀ ω ε L) t_f = 0 := by
    rw [hx_pos, hc₀_eq, hω_eq]
    have hx₁' : -r₀ + ∫ s in (0 : ℝ)..ε, Real.cos (θ₀ + c₀ * s) = x₁ := rfl
    linarith [hθ₁_align.1]
  have hy_eq : posYOf 0 θ₀ (zigzagControl c₀ ω ε L) t_f = 0 := by
    rw [hy_pos, hc₀_eq, hω_eq]
    have hy₁' : (0 : ℝ) + ∫ s in (0 : ℝ)..ε, Real.sin (θ₀ + c₀ * s) = y₁ := by
      simp only [zero_add]; rfl
    linarith [hθ₁_align.2]
  exact ⟨zigzagControl c₀ ω ε L, isFeasibleControl_mk (by linarith)
    (isL2Control_zigzagControl c₀ ω ε L t_f hε.le hL.le ht_eq) hx_eq hy_eq⟩

/-- Constructive feasibility on `r₀ < t_f`: whenever `0 < t_f` and
`polarRadius x₀ y₀ < t_f`, there exists an admissible $L^2([0, t_f])$ control steering
`(x₀, y₀, θ₀)` to `(0, 0)` at time `t_f`. -/
theorem exists_isFeasibleControl_of_dist_lt {t_f x₀ y₀ θ₀ : ℝ} (htf : 0 < t_f)
    (hr : polarRadius x₀ y₀ < t_f) : ∃ u : ℝ → ℝ, IsFeasibleControl t_f x₀ y₀ θ₀ u := by
  let r₀ := polarRadius x₀ y₀
  rcases eq_or_lt_of_le (polarRadius_nonneg x₀ y₀) with hr0 | hr0
  · have hsq : x₀ ^ 2 + y₀ ^ 2 = 0 := by
      rw [← polarRadius_sq x₀ y₀, ← hr0, sq_eq_zero_iff]
    have hx0 : x₀ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg y₀])
    have hy0 : y₀ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x₀])
    subst hx0; subst hy0
    exact feasible_from_origin htf
  · have hunit : (-x₀ / r₀) ^ 2 + (y₀ / r₀) ^ 2 = 1 := by
      have hsq : r₀ ^ 2 = x₀ ^ 2 + y₀ ^ 2 := polarRadius_sq x₀ y₀
      rw [div_pow, div_pow, ← add_div, neg_sq, ← hsq, div_self (pow_ne_zero 2 hr0.ne')]
    obtain ⟨φ, hcos, hsin⟩ := exists_cos_sin_eq hunit
    have hrot_x : x₀ * Real.cos φ - y₀ * Real.sin φ = -r₀ := by
      rw [hcos, hsin]
      have hsq : r₀ ^ 2 = x₀ ^ 2 + y₀ ^ 2 := polarRadius_sq x₀ y₀
      calc x₀ * (-x₀ / r₀) - y₀ * (y₀ / r₀) = -(x₀ ^ 2 + y₀ ^ 2) / r₀ := by ring
        _ = -(r₀ ^ 2) / r₀ := by rw [hsq]
        _ = -r₀ := by field_simp [hr0.ne']
    have hrot_y : x₀ * Real.sin φ + y₀ * Real.cos φ = 0 := by
      rw [hcos, hsin]; ring
    obtain ⟨u, hu⟩ := feasible_neg_radius hr0 hr (θ₀ + φ)
    rw [← hrot_x, ← hrot_y, isFeasibleControl_rotate_iff] at hu
    exact ⟨u, hu⟩

/-! ### Direct-Method Existence of Optimal Controls on `r₀ < t_f` -/

private lemma memLp_of_isL2Control {t_f : ℝ} {f : ℝ → ℝ} (hf : IsL2Control t_f f) :
    MemLp f 2 (volume.restrict (Icc 0 t_f)) := by
  refine (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr ?_
  have hsq : Integrable (fun t ↦ (f t) ^ 2) (volume.restrict (Icc 0 t_f)) := hf.integrableOn_sq
  simpa only [Real.norm_eq_abs, sq_abs] using hsq

private lemma lp_norm_sq_eq_two_mul_controlEffort {t_f : ℝ} (htf : 0 ≤ t_f)
    (w : Lp ℝ 2 (volume.restrict (Icc 0 t_f))) :
    ‖w‖ ^ 2 = 2 * controlEffort t_f (w : ℝ → ℝ) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, controlEffort_def]
  have hcongr :
      ∫ t, ⟪(w : ℝ → ℝ) t, (w : ℝ → ℝ) t⟫_ℝ ∂(volume.restrict (Icc 0 t_f)) =
        ∫ t in Icc 0 t_f, ((w : ℝ → ℝ) t) ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [Real.inner_apply, sq]
  rw [hcongr, intervalIntegral.integral_of_le htf, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← MeasureTheory.integral_const_mul]
  congr 1; ext t; ring

/-- Direct-method existence of a globally optimal control for Problem 1
whenever `0 < t_f` and `polarRadius x₀ y₀ < t_f`. -/
theorem exists_isOptimalControl_of_dist_lt {t_f x₀ y₀ θ₀ : ℝ} (htf : 0 < t_f)
    (hr : polarRadius x₀ y₀ < t_f) : ∃ u : ℝ → ℝ, IsOptimalControl t_f x₀ y₀ θ₀ u := by
  let S : Set ℝ := {J : ℝ | ∃ u : ℝ → ℝ, IsFeasibleControl t_f x₀ y₀ θ₀ u ∧ controlEffort t_f u = J}
  have hS_ne : S.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := exists_isFeasibleControl_of_dist_lt htf hr
    exact ⟨controlEffort t_f u₀, u₀, hu₀, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨u, _, hu⟩ ↦ hu ▸ controlEffort_nonneg htf.le u⟩
  let J_star : ℝ := sInf S
  have hmin_seq : ∀ n : ℕ, ∃ u_n : ℝ → ℝ,
      IsFeasibleControl t_f x₀ y₀ θ₀ u_n ∧ controlEffort t_f u_n < J_star + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : J_star < J_star + 1 / ((n : ℝ) + 1) := by
      linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    obtain ⟨J, ⟨u_n, hu_n, rfl⟩, hJlt⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨u_n, hu_n, hJlt⟩
  choose u hu_feas hu_lt using hmin_seq
  have hJ_le (n : ℕ) : J_star ≤ controlEffort t_f (u n) :=
    csInf_le hS_bdd ⟨u n, hu_feas n, rfl⟩
  have hJ_tend : Tendsto (fun n ↦ controlEffort t_f (u n)) atTop (𝓝 J_star) := by
    have hup : Tendsto (fun n : ℕ ↦ J_star + 1 / ((n : ℝ) + 1)) atTop (𝓝 (J_star + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n ↦ hJ_le n) (fun n ↦ (hu_lt n).le)
  set μ : Measure ℝ := volume.restrict (Icc 0 t_f)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hu_memLp : ∀ n : ℕ, MemLp (u n) 2 μ := fun n ↦ memLp_of_isL2Control (hu_feas n).l2
  let v : ℕ → Lp ℝ 2 μ := fun n ↦ (hu_memLp n).toLp (u n)
  have hv_norm_sq (n : ℕ) : ‖v n‖ ^ 2 = 2 * controlEffort t_f (u n) := by
    rw [lp_norm_sq_eq_two_mul_controlEffort htf.le (v n)]
    congr 1
    exact controlEffort_congr_ae htf.le (hu_memLp n).coeFn_toLp
  have hJ_nn : 0 ≤ J_star :=
    le_csInf hS_ne fun _ ⟨v', _, hv'⟩ ↦ hv' ▸ controlEffort_nonneg htf.le v'
  let R : ℝ := Real.sqrt (2 * (J_star + 1))
  have hv_ball : ∀ n : ℕ, v n ∈ Metric.closedBall (0 : Lp ℝ 2 μ) R := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    have hlt1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hsq : ‖v n‖ ^ 2 ≤ R ^ 2 := by
      rw [hv_norm_sq n, Real.sq_sqrt (by positivity)]
      linarith [hu_lt n]
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  have h_comp := TauCeti.isCompact_toWeakSpace_closedBall
    (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
      (𝕜 := ℝ) (E := Lp ℝ 2 μ)) 0 R
  obtain ⟨_, ⟨w, _, hw_eq⟩, φ, hφ_mono, hφ_lim⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact h_comp
      (x := fun n ↦ toWeakSpace ℝ (Lp ℝ 2 μ) (v n))
      (fun n ↦ mem_image_of_mem _ (hv_ball n))
  rw [← hw_eq] at hφ_lim
  let u_lim : ℝ → ℝ := (w : ℝ → ℝ)
  have hu_lim_l2 : IsL2Control t_f u_lim := by
    rw [isL2Control_iff]
    refine ⟨Lp.aestronglyMeasurable w, ?_⟩
    change Integrable (fun t ↦ (u_lim t) ^ 2) μ
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  have hweak_inner (g : Lp ℝ 2 μ) :
      Tendsto (fun r ↦ ⟪g, v (φ r)⟫_ℝ) atTop (𝓝 ⟪g, w⟫_ℝ) := by
    let f : StrongDual ℝ (Lp ℝ 2 μ) := InnerProductSpace.toDual ℝ _ g
    exact ((WeakBilin.eval_continuous (topDualPairing ℝ _).flip f).tendsto _).comp hφ_lim
  have hw_lsc : ‖w‖ ^ 2 ≤ 2 * J_star := by
    have h_ineq (r : ℕ) : 2 * ⟪w, v (φ r)⟫_ℝ - ‖w‖ ^ 2 ≤ ‖v (φ r)‖ ^ 2 := by
      have h0 : 0 ≤ ‖v (φ r) - w‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, real_inner_comm w (v (φ r))] at h0
      linarith
    have h_lhs : Tendsto (fun r ↦ 2 * ⟪w, v (φ r)⟫_ℝ - ‖w‖ ^ 2) atTop (𝓝 (‖w‖ ^ 2)) := by
      have h1 := ((hweak_inner w).const_mul 2).sub_const (‖w‖ ^ 2)
      rw [real_inner_self_eq_norm_sq, show 2 * ‖w‖ ^ 2 - ‖w‖ ^ 2 = ‖w‖ ^ 2 by ring] at h1
      exact h1
    have h_rhs : Tendsto (fun r ↦ ‖v (φ r)‖ ^ 2) atTop (𝓝 (2 * J_star)) := by
      simp_rw [hv_norm_sq]
      exact (hJ_tend.comp hφ_mono.tendsto_atTop).const_mul 2
    exact le_of_tendsto_of_tendsto' h_lhs h_rhs h_ineq
  have hu_lim_effort : controlEffort t_f u_lim ≤ J_star := by
    have hnorm := lp_norm_sq_eq_two_mul_controlEffort htf.le w
    change ‖w‖ ^ 2 = 2 * controlEffort t_f u_lim at hnorm
    linarith
  have hθ_tend : ∀ t ∈ Icc 0 t_f,
      Tendsto (fun r ↦ headingOf θ₀ (u (φ r)) t) atTop (𝓝 (headingOf θ₀ u_lim t)) := by
    intro t ht
    let χ : ℝ → ℝ := (Ioc 0 t).indicator (fun _ : ℝ ↦ (1 : ℝ))
    have hχ_memLp : MemLp χ 2 μ :=
      MemLp.of_bound (aestronglyMeasurable_const.indicator measurableSet_Ioc) 1
        (Eventually.of_forall fun s ↦ by by_cases hs : s ∈ Ioc 0 t <;> simp [χ, hs])
    let g : Lp ℝ 2 μ := hχ_memLp.toLp χ
    have hsub : Ioc 0 t ⊆ Icc 0 t_f := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have h_eval_lp (x : Lp ℝ 2 μ) : ⟪g, x⟫_ℝ = ∫ s in (0 : ℝ)..t, (x : ℝ → ℝ) s := by
      rw [L2.inner_def]
      have hcongr : ∫ s, ⟪(g : ℝ → ℝ) s, (x : ℝ → ℝ) s⟫_ℝ ∂μ =
          ∫ s in Icc 0 t_f, (Ioc 0 t).indicator (x : ℝ → ℝ) s := by
        refine integral_congr_ae ?_
        filter_upwards [hχ_memLp.coeFn_toLp] with s hs
        rw [hs, Real.inner_apply]
        by_cases hmem : s ∈ Ioc 0 t <;> simp [χ, hmem]
      rw [hcongr, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub,
        intervalIntegral.integral_of_le ht.1]
    have h_eq_u (r : ℕ) : ⟪g, v (φ r)⟫_ℝ = ∫ s in (0 : ℝ)..t, u (φ r) s := by
      rw [h_eval_lp (v (φ r))]
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht.1]
      have hres : volume.restrict (Ioc 0 t) ≤ μ := Measure.restrict_mono hsub le_rfl
      have hae : ∀ᵐ s ∂volume.restrict (Ioc 0 t), (v (φ r) : ℝ → ℝ) s = u (φ r) s :=
        ae_mono hres (hu_memLp (φ r)).coeFn_toLp
      rw [ae_restrict_iff' measurableSet_Ioc] at hae
      exact hae
    have h_int_tend : Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t, u (φ r) s) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, u_lim s)) := by
      simp_rw [← h_eq_u]
      rw [show ∫ s in (0 : ℝ)..t, u_lim s = ⟪g, w⟫_ℝ from (h_eval_lp w).symm]
      exact hweak_inner g
    simpa only [headingOf_def] using tendsto_const_nhds.add h_int_tend
  have hx_lim : posXOf x₀ θ₀ u_lim t_f = 0 := by
    have h_int_tend :
        Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t_f, Real.cos (headingOf θ₀ (u (φ r)) s))
          atTop (𝓝 (∫ s in (0 : ℝ)..t_f, Real.cos (headingOf θ₀ u_lim s))) := by
      simp_rw [intervalIntegral.integral_of_le htf.le]
      refine tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
        (fun r ↦ ((Real.continuous_cos.comp_continuousOn
          (continuousOn_headingOf htf.le θ₀ (hu_feas (φ r)).l2)).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun _ ↦ Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
        (by
          rw [ae_restrict_iff' measurableSet_Ioc]
          filter_upwards with s hs
          exact Real.continuous_cos.continuousAt.tendsto.comp
            (hθ_tend s (Ioc_subset_Icc_self hs)))
    have h_pos_tend :
        Tendsto (fun r ↦ posXOf x₀ θ₀ (u (φ r)) t_f) atTop
          (𝓝 (posXOf x₀ θ₀ u_lim t_f)) := by
      simpa only [posXOf_def] using tendsto_const_nhds.add h_int_tend
    have h_zero : Tendsto (fun r ↦ posXOf x₀ θ₀ (u (φ r)) t_f) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun r ↦ ((hu_feas (φ r)).posX).symm
    exact tendsto_nhds_unique h_pos_tend h_zero
  have hy_lim : posYOf y₀ θ₀ u_lim t_f = 0 := by
    have h_int_tend :
        Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t_f, Real.sin (headingOf θ₀ (u (φ r)) s))
          atTop (𝓝 (∫ s in (0 : ℝ)..t_f, Real.sin (headingOf θ₀ u_lim s))) := by
      simp_rw [intervalIntegral.integral_of_le htf.le]
      refine tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
        (fun r ↦ ((Real.continuous_sin.comp_continuousOn
          (continuousOn_headingOf htf.le θ₀ (hu_feas (φ r)).l2)).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun _ ↦ Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
        (by
          rw [ae_restrict_iff' measurableSet_Ioc]
          filter_upwards with s hs
          exact Real.continuous_sin.continuousAt.tendsto.comp
            (hθ_tend s (Ioc_subset_Icc_self hs)))
    have h_pos_tend :
        Tendsto (fun r ↦ posYOf y₀ θ₀ (u (φ r)) t_f) atTop
          (𝓝 (posYOf y₀ θ₀ u_lim t_f)) := by
      simpa only [posYOf_def] using tendsto_const_nhds.add h_int_tend
    have h_zero : Tendsto (fun r ↦ posYOf y₀ θ₀ (u (φ r)) t_f) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun r ↦ ((hu_feas (φ r)).posY).symm
    exact tendsto_nhds_unique h_pos_tend h_zero
  refine ⟨u_lim, isOptimalControl_mk (isFeasibleControl_mk htf hu_lim_l2 hx_lim hy_lim)
    fun v' hv' ↦ ?_⟩
  exact hu_lim_effort.trans (csInf_le hS_bdd ⟨v', hv', rfl⟩)

/-! ### Cartesian and Polar Feasibility / Optimality Characterizations -/

/-- Exact Cartesian feasibility characterization for Problem 1. -/
theorem exists_isFeasibleControl_iff (t_f x₀ y₀ θ₀ : ℝ) :
    (∃ u : ℝ → ℝ, IsFeasibleControl t_f x₀ y₀ θ₀ u) ↔
      0 < t_f ∧
        (polarRadius x₀ y₀ < t_f ∨
          (x₀ = -t_f * Real.cos θ₀ ∧ y₀ = -t_f * Real.sin θ₀)) := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨hu.pos, ?_⟩
    rcases lt_or_eq_of_le (dist_le_time_of_isFeasibleControl hu) with hlt | heq
    · rw [← polarRadius_def] at hlt
      exact Or.inl hlt
    · obtain ⟨_, hx, hy⟩ := straight_line_of_feasible_eq hu heq
      exact Or.inr ⟨hx, hy⟩
  · rintro ⟨htf, hr | ⟨rfl, rfl⟩⟩
    · exact exists_isFeasibleControl_of_dist_lt htf hr
    · exact ⟨fun _ ↦ 0, (isOptimalControl_zero_of_collinear htf).feasible⟩

/-- Exact Cartesian existence characterization for optimal controls of Problem 1. -/
theorem exists_isOptimalControl_iff (t_f x₀ y₀ θ₀ : ℝ) :
    (∃ u : ℝ → ℝ, IsOptimalControl t_f x₀ y₀ θ₀ u) ↔
      0 < t_f ∧
        (polarRadius x₀ y₀ < t_f ∨
          (x₀ = -t_f * Real.cos θ₀ ∧ y₀ = -t_f * Real.sin θ₀)) := by
  constructor
  · rintro ⟨u, hu⟩
    exact (exists_isFeasibleControl_iff t_f x₀ y₀ θ₀).mp ⟨u, hu.feasible⟩
  · rintro ⟨htf, hr | ⟨rfl, rfl⟩⟩
    · exact exists_isOptimalControl_of_dist_lt htf hr
    · exact ⟨fun _ ↦ 0, isOptimalControl_zero_of_collinear htf⟩

@[simp]
lemma polarRadius_neg_left_zero {r_c : ℝ} (hr : 0 ≤ r_c) : polarRadius (-r_c) 0 = r_c := by
  rw [polarRadius_def, neg_sq, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr]

lemma cosLookAngle_neg_left_zero {r_c : ℝ} (hr : 0 < r_c) (σ_c : ℝ) :
    cosLookAngle (-r_c) 0 (-σ_c) = Real.cos σ_c := by
  rw [cosLookAngle_def, polarRadius_neg_left_zero hr.le, Real.cos_neg]
  field_simp [hr.ne']
  ring

lemma sinLookAngle_neg_left_zero {r_c : ℝ} (hr : 0 < r_c) (σ_c : ℝ) :
    sinLookAngle (-r_c) 0 (-σ_c) = Real.sin σ_c := by
  rw [sinLookAngle_def, polarRadius_neg_left_zero hr.le, Real.sin_neg]
  field_simp [hr.ne']
  ring

lemma lookAngle_neg_left_zero {r_c : ℝ} (hr : 0 < r_c) {σ_c : ℝ} (hσ : σ_c ∈ Icc 0 Real.pi) :
    lookAngle (-r_c) 0 (-σ_c) = σ_c := by
  rw [lookAngle_def, cosLookAngle_neg_left_zero hr σ_c, Real.arccos_cos hσ.1 hσ.2]

lemma signedLookAngle_neg_left_zero {r_c : ℝ} (hr : 0 < r_c) {σ_c : ℝ}
    (hσ : σ_c ∈ Icc 0 Real.pi) : signedLookAngle (-r_c) 0 (-σ_c) = σ_c := by
  simp [signedLookAngle_def, sinLookAngle_neg_left_zero hr σ_c, lookAngle_neg_left_zero hr hσ,
    Real.sin_nonneg_of_mem_Icc hσ]

/-- Any polar state `(r_c, σ_c, t_g)` in the repaired polar feasible set `IsPolarFeasible`
admits an optimal control from the canonical negative-`x` placement `(-r_c, 0, -σ_c)`. -/
theorem IsPolarFeasible.exists_isOptimalControl {r_c σ_c t_g : ℝ}
    (h : IsPolarFeasible r_c σ_c t_g) :
    ∃ u : ℝ → ℝ, IsOptimalControl t_g (-r_c) 0 (-σ_c) u := by
  rcases lt_or_eq_of_le h.r_le with hlt | heq
  · exact exists_isOptimalControl_of_dist_lt h.tg_pos (by
      rw [polarRadius_neg_left_zero h.r_pos.le]; exact hlt)
  · have hσ : σ_c = 0 := h.sigma_eq_zero_of_eq heq
    rw [heq, hσ, neg_zero]
    refine ⟨fun _ ↦ 0, ?_⟩
    simpa only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, neg_zero] using
      isOptimalControl_zero_of_collinear (θ₀ := 0) h.tg_pos

/-- Cartesian witness form of `IsPolarFeasible.exists_isOptimalControl`. -/
theorem IsPolarFeasible.exists_cartesian_isOptimalControl {r_c σ_c t_g : ℝ}
    (h : IsPolarFeasible r_c σ_c t_g) :
    ∃ x₀ y₀ θ₀ : ℝ, ∃ u : ℝ → ℝ,
      polarRadius x₀ y₀ = r_c ∧
        cosLookAngle x₀ y₀ θ₀ = Real.cos σ_c ∧
        sinLookAngle x₀ y₀ θ₀ = Real.sin σ_c ∧
        lookAngle x₀ y₀ θ₀ = σ_c ∧
        IsOptimalControl t_g x₀ y₀ θ₀ u := by
  obtain ⟨u, hu⟩ := h.exists_isOptimalControl
  exact ⟨-r_c, 0, -σ_c, u,
    polarRadius_neg_left_zero h.r_pos.le,
    cosLookAngle_neg_left_zero h.r_pos σ_c,
    sinLookAngle_neg_left_zero h.r_pos σ_c,
    lookAngle_neg_left_zero h.r_pos h.sigma_mem,
    hu⟩

/-- Exact equivalence between the repaired polar feasible set `IsPolarFeasible` and existence of
a feasible trajectory from polar state `(r_c, σ_c)` in time `t_g`. -/
theorem isPolarFeasible_iff_exists_isFeasibleControl (r_c σ_c t_g : ℝ) :
    IsPolarFeasible r_c σ_c t_g ↔
      0 < r_c ∧ σ_c ∈ Icc 0 Real.pi ∧
        ∃ x₀ y₀ θ₀ : ℝ, ∃ u : ℝ → ℝ,
          polarRadius x₀ y₀ = r_c ∧
            cosLookAngle x₀ y₀ θ₀ = Real.cos σ_c ∧
            sinLookAngle x₀ y₀ θ₀ = Real.sin σ_c ∧
            lookAngle x₀ y₀ θ₀ = σ_c ∧
            IsFeasibleControl t_g x₀ y₀ θ₀ u := by
  constructor
  · intro h
    obtain ⟨x₀, y₀, θ₀, u, hr, hcos, hsin, hlook, hu⟩ := h.exists_cartesian_isOptimalControl
    exact ⟨h.r_pos, h.sigma_mem, x₀, y₀, θ₀, u, hr, hcos, hsin, hlook, hu.feasible⟩
  · rintro ⟨hr_pos, _, x₀, y₀, θ₀, u, hr, _, _, hlook, hu⟩
    rw [← hr, ← hlook]
    exact isPolarFeasible_of_isFeasibleControl hu (hr.symm ▸ hr_pos)

/-- Exact equivalence between `IsPolarFeasible` and existence of an optimal trajectory from polar
state `(r_c, σ_c)` in time `t_g`. -/
theorem isPolarFeasible_iff_exists_isOptimalControl (r_c σ_c t_g : ℝ) :
    IsPolarFeasible r_c σ_c t_g ↔
      0 < r_c ∧ σ_c ∈ Icc 0 Real.pi ∧
        ∃ x₀ y₀ θ₀ : ℝ, ∃ u : ℝ → ℝ,
          polarRadius x₀ y₀ = r_c ∧
            cosLookAngle x₀ y₀ θ₀ = Real.cos σ_c ∧
            sinLookAngle x₀ y₀ θ₀ = Real.sin σ_c ∧
            lookAngle x₀ y₀ θ₀ = σ_c ∧
            IsOptimalControl t_g x₀ y₀ θ₀ u := by
  constructor
  · intro h
    exact ⟨h.r_pos, h.sigma_mem, h.exists_cartesian_isOptimalControl⟩
  · rintro ⟨hr_pos, _, x₀, y₀, θ₀, u, hr, _, _, hlook, hu⟩
    rw [← hr, ← hlook]
    exact isPolarFeasible_of_isFeasibleControl hu.feasible (hr.symm ▸ hr_pos)

end Papers.arxiv_2201_02021
