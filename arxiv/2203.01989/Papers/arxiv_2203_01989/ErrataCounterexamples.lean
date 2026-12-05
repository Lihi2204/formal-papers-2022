module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xh. Z. Krasniqi, P. Kórus, B. Szal,
   "Approximation by double second type delayed arithmetic mean of periodic functions in
   $H_{p}^{(\omega, \omega)}$ space", arXiv:2203.01989, https://arxiv.org/abs/2203.01989.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01989.ShiftApproxBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Singular Profile `f₀` and Failure of Weighted Shift-Invariance

This module constructs the explicit `1D` singular profile
`g₀ x = if sin (x / 2) = 0 then 0 else |sin (x / 2)| ^ (-1 / 2)` lifted to `T2` as `f₀`, proves
that `f₀` belongs to the weighted generalized Hölder space `H_{1; 2, 2}^{(t, t)}` (`p = 1`,
`β₁ = 2`, `β₂ = 2`), and refutes shift-invariance of `weightedLpNorm2D`:

* `memWeightedGeneralizedHolder_f₀`: `f₀ ∈ H_{1; 2, 2}^{(t, t)}`, with `g₀` evaluated via
  `g₀_def`, `g₀_zero`, and `g₀_pi`.
* `weightedLpNorm2D_not_shift_invariant`: `weightedLpNorm2D (shift2D π 0 f₀) 1 2 2 ≠
  weightedLpNorm2D f₀ 1 2 2` (specifically `‖shift2D π 0 f₀‖_{1; 2, 2} = 2 ‖f₀‖_{1; 2, 2}`).

These facts drive the Case-2 counterexample to Theorem 2 in
`WeightedTheoremCounterexample.lean`.

## Source correspondence

Corresponds to Section 5 (weighted space definition and Theorem 2, ,
lines 1894–1951) of `arXiv:2203.01989`.

## Formalization Notes

See `README.md#formalization-notes`: `weightedLpNorm2D` fails translation invariance for
positive weights `β₁, β₂ > 0`, invalidating Theorem 2.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2203_01989

open scoped Papers.arxiv_2203_01989

/-! ### 1. The Singular Profile `g₀` and Lifted Torus Function `f₀` -/

/-- Explicit 1D singular profile `|sin(x/2)|^(-1/2)` (with `0` at multiples of `2π`). -/
def g₀ (x : ℝ) : ℝ :=
  if Real.sin (x / 2) = 0 then 0 else |Real.sin (x / 2)| ^ (-(1 / 2 : ℝ))

/-- Definitional equation for `g₀`. -/
theorem g₀_def (x : ℝ) :
    g₀ x = if Real.sin (x / 2) = 0 then 0 else |Real.sin (x / 2)| ^ (-(1 / 2 : ℝ)) := by rfl

/-- Nonnegativity of `g₀`. -/
theorem g₀_nonneg (x : ℝ) : 0 ≤ g₀ x := by
  dsimp [g₀]
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (abs_nonneg _) _

/-- Evenness of `g₀`. -/
theorem g₀_neg (x : ℝ) : g₀ (-x) = g₀ x := by
  have h : (-x) / 2 = -(x / 2) := by ring
  simp only [g₀, h, Real.sin_neg, neg_eq_zero, abs_neg]

/-- `2π`-periodicity of `g₀`. -/
theorem g₀_periodic : Function.Periodic g₀ (2 * Real.pi) := fun x ↦ by
  have h : (x + 2 * Real.pi) / 2 = x / 2 + Real.pi := by ring
  simp only [g₀, h, Real.sin_add_pi, neg_eq_zero, abs_neg]

/-- Value of `g₀` at `0`. -/
theorem g₀_zero : g₀ 0 = 0 := by simp [g₀]

/-- Value of `g₀` at `π`. -/
theorem g₀_pi : g₀ Real.pi = 1 := by simp [g₀, Real.sin_pi_div_two]

private lemma measurable_g₀ : Measurable g₀ := by
  have hs : Measurable (fun x : ℝ ↦ Real.sin (x / 2)) :=
    (Real.continuous_sin.comp (continuous_id.div_const 2)).measurable
  have ha : Measurable (fun x : ℝ ↦ |Real.sin (x / 2)|) :=
    (Real.continuous_sin.comp (continuous_id.div_const 2)).abs.measurable
  exact Measurable.ite (measurableSet_eq_fun hs measurable_const) measurable_const
    (ha.pow_const _)

/-- Every point on `T2` is represented as `mkT2 x y` for real coordinates `x, y`. -/
theorem exists_mkT2_eq (z : T2) : ∃ x y : ℝ, z = mkT2 x y := by
  rcases QuotientAddGroup.mk_surjective z.1 with ⟨x, hx⟩
  rcases QuotientAddGroup.mk_surjective z.2 with ⟨y, hy⟩
  exact ⟨x, y, by rw [mkT2_def]; exact Prod.ext hx.symm hy.symm⟩

/-- Periodic lift of `(x, y) ↦ g₀ x` to the 2-torus `T2`. -/
def f₀ : T2 → ℝ :=
  periodicLift2D (fun x _ ↦ g₀ x) (fun x _ ↦ g₀_periodic x) (fun _ _ ↦ rfl)

/-- Coordinate evaluation of `f₀` on `mkT2 x y`. -/
theorem f₀_mkT2 (x y : ℝ) : f₀ (mkT2 x y) = g₀ x :=
  periodicLift2D_mkT2 _ _ _ x y

/-- Nonnegativity of `f₀` on `T2`. -/
theorem f₀_nonneg (z : T2) : 0 ≤ f₀ z := by
  obtain ⟨x, y, rfl⟩ := exists_mkT2_eq z
  rw [f₀_mkT2]
  exact g₀_nonneg x

private lemma continuous_absSinHalf : Continuous absSinHalf := by
  have hq := QuotientAddGroup.isOpenQuotientMap_mk (G := ℝ)
    (N := AddSubgroup.zmultiples (2 * Real.pi))
  rw [← hq.continuous_comp_iff]
  have hcomp : absSinHalf ∘ (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) =
      fun t ↦ |Real.sin (t / 2)| := by
    ext t; exact absSinHalf_coe t
  rw [hcomp]
  fun_prop

/-- Continuity of the weight function `weight2D 2 2` on `T2`. -/
theorem continuous_weight2D_two : Continuous (weight2D 2 2) := by
  have heq : weight2D 2 2 = fun z : T2 ↦ absSinHalf z.1 ^ (2 : ℝ) * absSinHalf z.2 ^ (2 : ℝ) :=
    funext (weight2D_def 2 2)
  rw [heq]
  exact ((continuous_absSinHalf.comp continuous_fst).rpow_const fun _ ↦ Or.inr (by norm_num)).mul
    ((continuous_absSinHalf.comp continuous_snd).rpow_const fun _ ↦ Or.inr (by norm_num))

private lemma f₀_eq_absSinHalf (z : T2) :
    f₀ z = if absSinHalf z.1 = 0 then 0 else absSinHalf z.1 ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨x, y, rfl⟩ := exists_mkT2_eq z
  rw [f₀_mkT2, mkT2_fst, absSinHalf_coe]
  simp [g₀, abs_eq_zero]

private lemma measurable_f₀ : Measurable f₀ := by
  have heq : f₀ = fun z : T2 ↦
      if absSinHalf z.1 = 0 then 0 else absSinHalf z.1 ^ (-(1 / 2 : ℝ)) :=
    funext f₀_eq_absSinHalf
  rw [heq]
  have h1 : Measurable (fun z : T2 ↦ absSinHalf z.1) :=
    continuous_absSinHalf.measurable.comp measurable_fst
  exact Measurable.ite (measurableSet_eq_fun h1 measurable_const) measurable_const
    (h1.pow_const _)

private lemma abs_sin_ge_two_div_pi_mul {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2) :
    (2 / Real.pi) * |θ| ≤ |Real.sin θ| := by
  rcases le_total 0 θ with h0 | h0
  · rw [abs_of_nonneg h0] at hθ ⊢
    exact (sin_ge_two_div_pi_mul h0 hθ).trans (le_abs_self _)
  · rw [abs_of_nonpos h0] at hθ ⊢
    have h := sin_ge_two_div_pi_mul (neg_nonneg.mpr h0) hθ
    rw [Real.sin_neg] at h
    exact h.trans (neg_le_abs _)

private lemma g₀_le_inv_sqrt_on_Icc {x : ℝ} (hx : x ∈ Icc (-Real.pi) Real.pi) :
    g₀ x ≤ Real.sqrt Real.pi * |x| ^ (-(1 / 2 : ℝ)) := by
  have hpi := Real.pi_pos
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [g₀_zero]
  · have h2 : |(2 : ℝ)| = 2 := by norm_num
    have hhalf : |x / 2| ≤ Real.pi / 2 := by
      rw [abs_div, h2]
      linarith [abs_le.mpr hx]
    have hsin : |x| / Real.pi ≤ |Real.sin (x / 2)| := by
      have h := abs_sin_ge_two_div_pi_mul hhalf
      rw [abs_div, h2] at h
      calc
        |x| / Real.pi = (2 / Real.pi) * (|x| / 2) := by ring
        _ ≤ |Real.sin (x / 2)| := h
    have hxp : 0 < |x| / Real.pi := div_pos (abs_pos.mpr hx0) hpi
    have hsin_ne : Real.sin (x / 2) ≠ 0 :=
      fun hs ↦ by rw [hs, abs_zero] at hsin; linarith
    simp only [g₀, ite_eq_right_iff.mpr fun h ↦ absurd h hsin_ne]
    have hpow : |Real.sin (x / 2)| ^ (-(1 / 2 : ℝ)) ≤ (|x| / Real.pi) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hxp hsin (by norm_num)
    have hsplit : (|x| / Real.pi) ^ (-(1 / 2 : ℝ)) =
        Real.sqrt Real.pi * |x| ^ (-(1 / 2 : ℝ)) := by
      rw [Real.div_rpow (abs_nonneg x) hpi.le, div_eq_mul_inv,
        ← Real.rpow_neg hpi.le, neg_neg, Real.sqrt_eq_rpow, mul_comm]
    linarith

private lemma g₀_le_two_sing_on_Icc {u : ℝ} (hu : u ∈ Icc (-Real.pi) (2 * Real.pi)) :
    g₀ u ≤ Real.sqrt Real.pi *
      (|u| ^ (-(1 / 2 : ℝ)) + |u - 2 * Real.pi| ^ (-(1 / 2 : ℝ))) := by
  rcases le_or_gt u Real.pi with h1 | h1
  · have hle := g₀_le_inv_sqrt_on_Icc ⟨hu.1, h1⟩
    have hnn : 0 ≤ Real.sqrt Real.pi * |u - 2 * Real.pi| ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
    linarith [mul_add (Real.sqrt Real.pi) (|u| ^ (-(1 / 2 : ℝ)))
      (|u - 2 * Real.pi| ^ (-(1 / 2 : ℝ)))]
  · have hsub : u - 2 * Real.pi ∈ Icc (-Real.pi) Real.pi :=
      ⟨by linarith, by linarith [hu.2, Real.pi_pos]⟩
    have hper : g₀ u = g₀ (u - 2 * Real.pi) := by
      have hu_eq : u = (u - 2 * Real.pi) + 2 * Real.pi := by ring
      conv_lhs => rw [hu_eq, g₀_periodic]
    rw [hper]
    have hle := g₀_le_inv_sqrt_on_Icc hsub
    have hnn : 0 ≤ Real.sqrt Real.pi * |u| ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
    linarith [mul_add (Real.sqrt Real.pi) (|u| ^ (-(1 / 2 : ℝ)))
      (|u - 2 * Real.pi| ^ (-(1 / 2 : ℝ)))]

private lemma intervalIntegrable_abs_sub_rpow_neg_half (a b c : ℝ) :
    IntervalIntegrable (fun u ↦ |u - c| ^ (-(1 / 2 : ℝ))) volume a b := by
  have h0q : ∀ q : ℝ, 0 ≤ q →
      IntervalIntegrable (fun v : ℝ ↦ |v| ^ (-(1 / 2 : ℝ))) volume 0 q := by
    intro q hq
    have hr : IntervalIntegrable (fun v : ℝ ↦ v ^ (-(1 / 2 : ℝ))) volume 0 q :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine hr.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun v hv ↦ ?_)
    rw [uIoc_of_le hq] at hv
    dsimp only
    rw [abs_of_nonneg hv.1.le]
  have h0 : ∀ p : ℝ, IntervalIntegrable (fun v : ℝ ↦ |v| ^ (-(1 / 2 : ℝ))) volume 0 p := by
    intro p
    rcases le_total 0 p with hp | hp
    · exact h0q p hp
    · have hneg : IntervalIntegrable (fun v : ℝ ↦ |0 - v| ^ (-(1 / 2 : ℝ))) volume
          (0 - 0) (0 - (-p)) :=
        (h0q (-p) (neg_nonneg.mpr hp)).comp_sub_left 0
      rw [sub_zero, sub_neg_eq_add, zero_add] at hneg
      exact hneg.congr_ae (Eventually.of_forall fun v ↦ by dsimp only; rw [zero_sub, abs_neg])
  have hpow := ((h0 (a - c)).symm.trans (h0 (b - c))).comp_sub_right c
  simpa only [sub_add_cancel] using hpow

private lemma integral_abs_rpow_neg_half_nonneg_le {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    ∫ v in p..q, |v| ^ (-(1 / 2 : ℝ)) ≤ 2 * (q - p) ^ (1 / 2 : ℝ) := by
  have heq : ∫ v in p..q, |v| ^ (-(1 / 2 : ℝ)) = ∫ v in p..q, v ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun v hv ↦ ?_)
    rw [uIoc_of_le hpq] at hv
    rw [abs_of_nonneg (hp.trans hv.1.le)]
  rw [heq, integral_rpow (Or.inl (by norm_num))]
  have hsub : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hsub]
  have hsqrt : q ^ (1 / 2 : ℝ) - p ^ (1 / 2 : ℝ) ≤ (q - p) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, sub_le_iff_le_add]
    have hsq : Real.sqrt q ^ 2 ≤ (Real.sqrt p + Real.sqrt (q - p)) ^ 2 := by
      have h1 := Real.sq_sqrt (hp.trans hpq)
      have h2 := Real.sq_sqrt hp
      have h3 := Real.sq_sqrt (sub_nonneg.mpr hpq)
      nlinarith [Real.sqrt_nonneg p, Real.sqrt_nonneg (q - p)]
    have hle := (abs_le_of_sq_le_sq' hsq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
    linarith
  linarith

private lemma integral_abs_sub_rpow_neg_half_le {p q : ℝ} (hpq : p ≤ q) (c : ℝ) :
    ∫ u in p..q, |u - c| ^ (-(1 / 2 : ℝ)) ≤ 4 * (q - p) ^ (1 / 2 : ℝ) := by
  have hshift : ∫ u in p..q, |u - c| ^ (-(1 / 2 : ℝ)) =
      ∫ v in (p - c)..(q - c), |v| ^ (-(1 / 2 : ℝ)) := by
    simpa only [sub_eq_add_neg] using
      intervalIntegral.integral_comp_sub_right (fun v ↦ |v| ^ (-(1 / 2 : ℝ))) c (a := p) (b := q)
  rw [hshift, show q - p = (q - c) - (p - c) by ring]
  have hneg : ∀ {a : ℝ}, a ≤ 0 →
      ∫ v in a..0, |v| ^ (-(1 / 2 : ℝ)) ≤ 2 * (0 - a) ^ (1 / 2 : ℝ) := fun {a} ha ↦ by
    have hc :=
      intervalIntegral.integral_comp_neg (fun w ↦ |w| ^ (-(1 / 2 : ℝ))) (a := a) (b := 0)
    simp only [abs_neg, neg_zero] at hc
    rw [hc, zero_sub]
    exact (integral_abs_rpow_neg_half_nonneg_le le_rfl (neg_nonneg.mpr ha)).trans_eq
      (by rw [sub_zero])
  rcases le_total 0 (p - c) with hp0 | hp0
  · have := integral_abs_rpow_neg_half_nonneg_le hp0 (sub_le_sub_right hpq c)
    have hnn : 0 ≤ ((q - c) - (p - c)) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  · rcases le_total (q - c) 0 with hq0 | hq0
    · have hc := intervalIntegral.integral_comp_neg
        (fun w ↦ |w| ^ (-(1 / 2 : ℝ))) (a := p - c) (b := q - c)
      simp only [abs_neg] at hc
      have h1 := integral_abs_rpow_neg_half_nonneg_le
        (neg_nonneg.mpr hq0) (neg_le_neg (sub_le_sub_right hpq c))
      rw [← hc, show -(p - c) - -(q - c) = (q - c) - (p - c) by ring] at h1
      have hnn : 0 ≤ ((q - c) - (p - c)) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
      linarith
    · have hsp := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_abs_sub_rpow_neg_half (p - c) 0 0)
        (intervalIntegrable_abs_sub_rpow_neg_half 0 (q - c) 0)
      simp only [sub_zero] at hsp
      have hp_le : (0 - (p - c)) ^ (1 / 2 : ℝ) ≤ ((q - c) - (p - c)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have hq_le : ((q - c) - 0) ^ (1 / 2 : ℝ) ≤ ((q - c) - (p - c)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      linarith [hneg hp0, integral_abs_rpow_neg_half_nonneg_le le_rfl hq0]

private lemma g₀_intervalIntegrable_pi : IntervalIntegrable g₀ volume (-Real.pi) Real.pi := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hdom : IntervalIntegrable
      (fun u ↦ Real.sqrt Real.pi * |u| ^ (-(1 / 2 : ℝ))) volume (-Real.pi) Real.pi := by
    have hr := (intervalIntegrable_abs_sub_rpow_neg_half (-Real.pi) Real.pi 0).const_mul
      (Real.sqrt Real.pi)
    simpa only [sub_zero] using hr
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at hdom ⊢
  refine hdom.mono' measurable_g₀.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun u hu ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (g₀_nonneg u)]
  exact g₀_le_inv_sqrt_on_Icc ⟨hu.1.le, hu.2⟩

/-- `g₀` is interval integrable on every real interval `[a, b]`. -/
theorem g₀_intervalIntegrable (a b : ℝ) : IntervalIntegrable g₀ volume a b := by
  have h1 : IntervalIntegrable g₀ volume (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    rw [show (-Real.pi + 2 * Real.pi) = Real.pi by ring]
    exact g₀_intervalIntegrable_pi
  exact Function.Periodic.intervalIntegrable g₀_periodic Real.two_pi_pos.ne' h1 a b

/-- Local integral bound for shifted `g₀ (a + t)` on `[0, s]` (`0 ≤ s ≤ π`). -/
theorem g₀_intervalIntegral_add_le (a : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi) :
    ∫ t in (0)..s, g₀ (a + t) ≤ 8 * Real.sqrt Real.pi * s ^ (1 / 2 : ℝ) := by
  let a' : ℝ :=
    (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (a : AddCircle (2 * Real.pi))).1
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have ha'_mem : a' ∈ Ioc (-Real.pi) Real.pi := by
    simpa only [hpi] using
      (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (a : AddCircle (2 * Real.pi))).2
  have ha'_coe : (a' : AddCircle (2 * Real.pi)) = (a : AddCircle (2 * Real.pi)) :=
    AddCircle.coe_equivIoc
  have hg_eq : ∀ t : ℝ, g₀ (a + t) = g₀ (a' + t) := fun t ↦ by
    have hmk : mkT2 (a + t) 0 = mkT2 (a' + t) 0 := by
      ext <;> simp [mkT2_def, QuotientAddGroup.mk_add, ha'_coe]
    rw [← f₀_mkT2 (a + t) 0, hmk, f₀_mkT2]
  simp_rw [hg_eq]
  rw [intervalIntegral.integral_comp_add_left g₀ a' (a := 0) (b := s), add_zero]
  have hi1 : IntervalIntegrable (fun u ↦ |u| ^ (-(1 / 2 : ℝ))) volume a' (a' + s) := by
    simpa only [sub_zero] using intervalIntegrable_abs_sub_rpow_neg_half a' (a' + s) 0
  have hi2 := intervalIntegrable_abs_sub_rpow_neg_half a' (a' + s) (2 * Real.pi)
  have hle_dom : ∫ u in a'..(a' + s), g₀ u ≤
      ∫ u in a'..(a' + s), Real.sqrt Real.pi *
        (|u| ^ (-(1 / 2 : ℝ)) + |u - 2 * Real.pi| ^ (-(1 / 2 : ℝ))) := by
    refine intervalIntegral.integral_mono_on (by linarith) (g₀_intervalIntegrable _ _)
      ((hi1.add hi2).const_mul (Real.sqrt Real.pi)) ?_
    intro u hu
    exact g₀_le_two_sing_on_Icc ⟨ha'_mem.1.le.trans hu.1, hu.2.trans (by linarith [ha'_mem.2])⟩
  have hdom_eval : ∫ u in a'..(a' + s), Real.sqrt Real.pi *
      (|u| ^ (-(1 / 2 : ℝ)) + |u - 2 * Real.pi| ^ (-(1 / 2 : ℝ))) =
      Real.sqrt Real.pi * ((∫ u in a'..(a' + s), |u| ^ (-(1 / 2 : ℝ))) +
        (∫ u in a'..(a' + s), |u - 2 * Real.pi| ^ (-(1 / 2 : ℝ)))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2]
  have hI1 : ∫ u in a'..(a' + s), |u| ^ (-(1 / 2 : ℝ)) ≤ 4 * s ^ (1 / 2 : ℝ) := by
    simpa only [sub_zero, add_sub_cancel_left] using
      integral_abs_sub_rpow_neg_half_le (p := a') (q := a' + s) (by linarith) 0
  have hI2 : ∫ u in a'..(a' + s), |u - 2 * Real.pi| ^ (-(1 / 2 : ℝ)) ≤ 4 * s ^ (1 / 2 : ℝ) := by
    simpa only [add_sub_cancel_left] using
      integral_abs_sub_rpow_neg_half_le (p := a') (q := a' + s) (by linarith) (2 * Real.pi)
  calc
    ∫ u in a'..(a' + s), g₀ u ≤ Real.sqrt Real.pi *
        ((∫ u in a'..(a' + s), |u| ^ (-(1 / 2 : ℝ))) +
          (∫ u in a'..(a' + s), |u - 2 * Real.pi| ^ (-(1 / 2 : ℝ)))) :=
      hle_dom.trans_eq hdom_eval
    _ ≤ Real.sqrt Real.pi * (4 * s ^ (1 / 2 : ℝ) + 4 * s ^ (1 / 2 : ℝ)) := by gcongr
    _ = 8 * Real.sqrt Real.pi * s ^ (1 / 2 : ℝ) := by ring

/-- Local integral bound for shifted `g₀ (a - t)` on `[0, s]` (`0 ≤ s ≤ π`). -/
theorem g₀_intervalIntegral_sub_le (a : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi) :
    ∫ t in (0)..s, g₀ (a - t) ≤ 8 * Real.sqrt Real.pi * s ^ (1 / 2 : ℝ) := by
  have heq : ∀ t : ℝ, g₀ (a - t) = g₀ (-a + t) := fun t ↦ by
    rw [← g₀_neg (a - t)]; congr 1; ring
  simp_rw [heq]
  exact g₀_intervalIntegral_add_le (-a) hs0 hspi

/-- `f₀` is integrable on `T2` with respect to normalized Haar measure `haarT2`. -/
theorem integrable_f₀ : Integrable f₀ haarT2 := by
  rw [integrable_haarT2_iff]
  have hint1 : IntegrableOn g₀ (Ioc (-Real.pi) Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mp
      (g₀_intervalIntegrable (-Real.pi) Real.pi)
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hvol2 : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [IntegrableOn, hvol2, ← Measure.prod_restrict]
  have hprod := hint1.integrable.comp_fst (volume.restrict (Ioc (-Real.pi) Real.pi))
  exact hprod.congr (Eventually.of_forall fun p ↦ (f₀_mkT2 p.1 p.2).symm)

/-- `weight2D 2 2 * f₀` belongs to `L^p(T2)` for every `p : ℝ≥0∞`. -/
theorem memLp_weight2D_mul_f₀ (p : ℝ≥0∞) :
    MemLp (fun z ↦ weight2D 2 2 z * f₀ z) p haarT2 := by
  have hmeas : AEStronglyMeasurable (fun z ↦ weight2D 2 2 z * f₀ z) haarT2 :=
    continuous_weight2D_two.aestronglyMeasurable.mul measurable_f₀.aestronglyMeasurable
  refine MemLp.of_bound hmeas 1 (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight2D_nonneg 2 2 z),
    abs_of_nonneg (f₀_nonneg z), weight2D_def, f₀_eq_absSinHalf]
  have h1 : absSinHalf z.1 ^ (2 : ℝ) *
      (if absSinHalf z.1 = 0 then 0 else absSinHalf z.1 ^ (-(1 / 2 : ℝ))) ≤ 1 := by
    by_cases hz : absSinHalf z.1 = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      have hpos : 0 < absSinHalf z.1 := lt_of_le_of_ne (absSinHalf_nonneg z.1) (Ne.symm hz)
      rw [← Real.rpow_add hpos]
      norm_num
      exact Real.rpow_le_one (absSinHalf_nonneg z.1) (absSinHalf_le_one z.1) (by norm_num)
  have h2 : absSinHalf z.2 ^ (2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (absSinHalf_nonneg z.2) (absSinHalf_le_one z.2) (by norm_num)
  have h2_nn : 0 ≤ absSinHalf z.2 ^ (2 : ℝ) := Real.rpow_nonneg (absSinHalf_nonneg z.2) _
  calc
    absSinHalf z.1 ^ (2 : ℝ) * absSinHalf z.2 ^ (2 : ℝ) *
        (if absSinHalf z.1 = 0 then 0 else absSinHalf z.1 ^ (-(1 / 2 : ℝ))) =
      (absSinHalf z.1 ^ (2 : ℝ) *
        (if absSinHalf z.1 = 0 then 0 else absSinHalf z.1 ^ (-(1 / 2 : ℝ)))) *
      absSinHalf z.2 ^ (2 : ℝ) := by ring
    _ ≤ 1 * 1 := mul_le_mul h1 h2 h2_nn zero_le_one
    _ = 1 := one_mul 1

private lemma abs_sin_sq_mul_abs_g₀_sub_le (x t₁ : ℝ) :
    |Real.sin (x / 2)| ^ 2 * |g₀ (x + t₁) - g₀ x| ≤ (|t₁| / 2) * (1 + g₀ (x + t₁)) := by
  set a := |Real.sin (x / 2)|
  set b := |Real.sin ((x + t₁) / 2)|
  have ha0 : 0 ≤ a := abs_nonneg _
  have hb0 : 0 ≤ b := abs_nonneg _
  have ha1 : a ≤ 1 := Real.abs_sin_le_one _
  have hdiff : |a - b| ≤ |t₁| / 2 := by
    calc
      |a - b| ≤ |Real.sin (x / 2) - Real.sin ((x + t₁) / 2)| :=
        abs_abs_sub_abs_le_abs_sub _ _
      _ ≤ |x / 2 - (x + t₁) / 2| := Real.abs_sin_sub_sin_le _ _
      _ = |t₁| / 2 := by
        have : x / 2 - (x + t₁) / 2 = -(t₁ / 2) := by ring
        rw [this, abs_neg, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  by_cases ha_z : a = 0
  · simp only [ha_z, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact mul_nonneg (div_nonneg (abs_nonneg t₁) zero_le_two) (by linarith [g₀_nonneg (x + t₁)])
  · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_z)
    have hsin_x : Real.sin (x / 2) ≠ 0 := fun h ↦ ha_z (by simp [a, h])
    have hgx : g₀ x = a ^ (-(1 / 2 : ℝ)) := by simp [g₀, hsin_x, a]
    by_cases hb_z : b = 0
    · have hsin_xt : Real.sin ((x + t₁) / 2) = 0 := abs_eq_zero.mp hb_z
      have hgxt : g₀ (x + t₁) = 0 := by simp [g₀, hsin_xt]
      rw [hgx, hgxt, zero_sub, abs_neg, abs_of_nonneg (Real.rpow_nonneg ha0 _), add_zero,
        mul_one]
      have hpow_eq : a ^ 2 * a ^ (-(1 / 2 : ℝ)) = a ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha_pos]; norm_num
      rw [hpow_eq]
      have hpow_le : a ^ (3 / 2 : ℝ) ≤ a := by
        simpa using Real.rpow_le_rpow_of_exponent_ge ha_pos ha1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
      have ha_eq : a = |a - b| := by simp [hb_z, abs_of_nonneg ha0]
      exact hpow_le.trans (ha_eq ▸ hdiff)
    · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_z)
      have hsin_xt : Real.sin ((x + t₁) / 2) ≠ 0 := fun h ↦ hb_z (by simp [b, h])
      have hgxt : g₀ (x + t₁) = b ^ (-(1 / 2 : ℝ)) := by simp [g₀, hsin_xt, b]
      have hsq_a : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0
      have hsq_b : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0
      have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
      have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
      have hsum_pos : 0 < Real.sqrt a + Real.sqrt b := add_pos hsa_pos hsb_pos
      have hga_eq : a ^ (-(1 / 2 : ℝ)) = (Real.sqrt a)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha0]
      have hgb_eq : b ^ (-(1 / 2 : ℝ)) = (Real.sqrt b)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hb0]
      rw [hgx, hgxt, hga_eq, hgb_eq]
      have hdiff_id : (Real.sqrt b)⁻¹ - (Real.sqrt a)⁻¹ =
          (Real.sqrt a - Real.sqrt b) / (Real.sqrt a * Real.sqrt b) := by field_simp
      have hprod_sqrt : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
        rw [← abs_of_pos hsum_pos, ← abs_mul]
        congr 1; nlinarith [hsq_a, hsq_b]
      have ha_sq_eq : a ^ 2 = Real.sqrt a * a * Real.sqrt a := by nlinarith [hsq_a]
      have hstep : a ^ 2 * |(Real.sqrt b)⁻¹ - (Real.sqrt a)⁻¹| * (Real.sqrt a + Real.sqrt b) =
          (a * Real.sqrt a) * |a - b| * (Real.sqrt b)⁻¹ := by
        rw [hdiff_id, abs_div, abs_of_pos (mul_pos hsa_pos hsb_pos)]
        calc
          a ^ 2 * (|Real.sqrt a - Real.sqrt b| / (Real.sqrt a * Real.sqrt b)) *
              (Real.sqrt a + Real.sqrt b)
            = (Real.sqrt a * a * Real.sqrt a) * (|Real.sqrt a - Real.sqrt b| /
                (Real.sqrt a * Real.sqrt b)) * (Real.sqrt a + Real.sqrt b) := by rw [ha_sq_eq]
          _ = (a * Real.sqrt a) * (|Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b)) *
                (Real.sqrt b)⁻¹ := by field_simp
          _ = (a * Real.sqrt a) * |a - b| * (Real.sqrt b)⁻¹ := by rw [hprod_sqrt]
      have hle_sum : a * Real.sqrt a ≤ Real.sqrt a + Real.sqrt b := by
        nlinarith [ha1, hsa_pos.le, hsb_pos.le]
      have hmul_le : a ^ 2 * |(Real.sqrt b)⁻¹ - (Real.sqrt a)⁻¹| * (Real.sqrt a + Real.sqrt b) ≤
          ((|t₁| / 2) * (1 + (Real.sqrt b)⁻¹)) * (Real.sqrt a + Real.sqrt b) := by
        rw [hstep]
        calc
          (a * Real.sqrt a) * |a - b| * (Real.sqrt b)⁻¹ ≤
              (Real.sqrt a + Real.sqrt b) * |a - b| * (Real.sqrt b)⁻¹ := by gcongr
          _ ≤ (Real.sqrt a + Real.sqrt b) * (|t₁| / 2) * (Real.sqrt b)⁻¹ := by gcongr
          _ ≤ ((|t₁| / 2) * (1 + (Real.sqrt b)⁻¹)) * (Real.sqrt a + Real.sqrt b) := by
            have hnn : 0 ≤ (|t₁| / 2) * (Real.sqrt a + Real.sqrt b) := by positivity
            linarith
      exact le_of_mul_le_mul_right hmul_le hsum_pos

/-- Weighted `(p=1, β₁=2, β₂=2)` shift-difference bound for `f₀`. -/
theorem weightedLpNorm2D_shiftDiff2D_f₀_le (t₁ t₂ : ℝ) :
    weightedLpNorm2D (shiftDiff2D t₁ t₂ f₀) 1 2 2 ≤
      (|t₁| / 2) * (1 + ∫ z, f₀ z ∂haarT2) := by
  have hf_int := integrable_f₀
  have hshift_int : Integrable (shift2D t₁ t₂ f₀) haarT2 := by
    rw [shift2D_def]
    exact ((measurePreserving_add_right haarT2 (mkT2 t₁ t₂)).integrable_comp_emb
      (MeasurableEquiv.addRight (mkT2 t₁ t₂)).measurableEmbedding).mpr hf_int
  have hdiff_memLp : MemLp (fun z ↦ weight2D 2 2 z * shiftDiff2D t₁ t₂ f₀ z) 1 haarT2 := by
    have heq : (fun z ↦ weight2D 2 2 z * shiftDiff2D t₁ t₂ f₀ z) =
        fun z ↦ weight2D 2 2 z * shift2D t₁ t₂ f₀ z - weight2D 2 2 z * f₀ z := by
      ext z; simp [shiftDiff2D_apply, shift2D_apply]; ring
    rw [heq]
    have h1 : MemLp (fun z ↦ weight2D 2 2 z * shift2D t₁ t₂ f₀ z) 1 haarT2 := by
      refine (memLp_one_iff_integrable.mpr hshift_int).mono
        (continuous_weight2D_two.aestronglyMeasurable.mul hshift_int.aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (weight2D_nonneg 2 2 z)]
      exact mul_le_of_le_one_left (abs_nonneg _) (weight2D_le_one (by norm_num) (by norm_num) z)
    exact h1.sub (memLp_weight2D_mul_f₀ 1)
  have h1_int : Integrable (fun z ↦ (|t₁| / 2) * (1 + shift2D t₁ t₂ f₀ z)) haarT2 :=
    ((integrable_const (1 : ℝ)).add hshift_int).const_mul _
  have hpt : ∀ z : T2, ‖weight2D 2 2 z * shiftDiff2D t₁ t₂ f₀ z‖ ≤
      (|t₁| / 2) * (1 + shift2D t₁ t₂ f₀ z) := by
    intro z
    obtain ⟨x, y, rfl⟩ := exists_mkT2_eq z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight2D_nonneg 2 2 _),
      weight2D_def, mkT2_fst, mkT2_snd, absSinHalf_coe, absSinHalf_coe,
      shiftDiff2D_apply, shift2D_apply, ← mkT2_add, f₀_mkT2, f₀_mkT2]
    have hsy : |Real.sin (y / 2)| ^ (2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) (Real.abs_sin_le_one _) (by norm_num)
    have hmul : |Real.sin (x / 2)| ^ (2 : ℝ) * |Real.sin (y / 2)| ^ (2 : ℝ) ≤
        |Real.sin (x / 2)| ^ 2 := by
      rw [← Real.rpow_two]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _) hsy
    calc
      |Real.sin (x / 2)| ^ (2 : ℝ) * |Real.sin (y / 2)| ^ (2 : ℝ) * |g₀ (x + t₁) - g₀ x| ≤
          |Real.sin (x / 2)| ^ 2 * |g₀ (x + t₁) - g₀ x| :=
        mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
      _ ≤ (|t₁| / 2) * (1 + g₀ (x + t₁)) := abs_sin_sq_mul_abs_g₀_sub_le x t₁
  rw [weightedLpNorm2D_def, lpNorm2D_def,
    eLpNorm_one_eq_lintegral_eNorm hdiff_memLp.aestronglyMeasurable]
  have hle_lint : ∫⁻ z, ‖weight2D 2 2 z * shiftDiff2D t₁ t₂ f₀ z‖ₑ ∂haarT2 ≤
      ENNReal.ofReal (∫ z, (|t₁| / 2) * (1 + shift2D t₁ t₂ f₀ z) ∂haarT2) := by
    rw [ofReal_integral_eq_lintegral_ofReal h1_int (Eventually.of_forall fun z ↦ by
      simp only [shift2D_apply]
      exact mul_nonneg (div_nonneg (abs_nonneg t₁) zero_le_two)
        (by linarith [f₀_nonneg (z + mkT2 t₁ t₂)]))]
    refine lintegral_mono fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hpt z)
  have hint_shift : ∫ z, shift2D t₁ t₂ f₀ z ∂haarT2 = ∫ z, f₀ z ∂haarT2 := by
    rw [shift2D_def]
    exact integral_add_right_eq_self f₀ (mkT2 t₁ t₂)
  have heval : ∫ z, (|t₁| / 2) * (1 + shift2D t₁ t₂ f₀ z) ∂haarT2 =
      (|t₁| / 2) * (1 + ∫ z, f₀ z ∂haarT2) := by
    rw [integral_const_mul, integral_add (integrable_const 1) hshift_int, integral_const,
      probReal_univ, smul_eq_mul, one_mul, hint_shift]
  rw [heval] at hle_lint
  have hrhs_nn : 0 ≤ (|t₁| / 2) * (1 + ∫ z, f₀ z ∂haarT2) :=
    mul_nonneg (div_nonneg (abs_nonneg t₁) zero_le_two)
      (by linarith [integral_nonneg (μ := haarT2) (f := f₀) f₀_nonneg])
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_lint).trans
    (ENNReal.toReal_ofReal hrhs_nn).le

/-- `f₀` belongs to the weighted generalized Hölder space `H_{1; 2, 2}^{(t, t)}`. -/
theorem memWeightedGeneralizedHolder_f₀ :
    MemWeightedGeneralizedHolder f₀ 1
      (ModulusOfContinuity.pow 1 zero_lt_one le_rfl)
      (ModulusOfContinuity.pow 1 zero_lt_one le_rfl) 2 2 := by
  rw [memWeightedGeneralizedHolder_def]
  refine ⟨integrable_f₀, memLp_weight2D_mul_f₀ 1, (1 / 2) * (1 + ∫ z, f₀ z ∂haarT2), ?_⟩
  intro r hr
  rw [weightedHolderQuotientSet_def] at hr
  rcases hr with ⟨t₁, t₂, ht₁, ht₂, rfl⟩
  have hden : 0 < ModulusOfContinuity.pow 1 zero_lt_one le_rfl |t₁| +
      ModulusOfContinuity.pow 1 zero_lt_one le_rfl |t₂| :=
    add_pos ((ModulusOfContinuity.pow 1 zero_lt_one le_rfl).pos_of_pos (abs_pos.mpr ht₁))
      ((ModulusOfContinuity.pow 1 zero_lt_one le_rfl).pos_of_pos (abs_pos.mpr ht₂))
  rw [div_le_iff₀ hden]
  have hle := weightedLpNorm2D_shiftDiff2D_f₀_le t₁ t₂
  have hc_nn : 0 ≤ 1 + ∫ z, f₀ z ∂haarT2 := by
    linarith [integral_nonneg (μ := haarT2) (f := f₀) f₀_nonneg]
  have hsum : |t₁| ≤ ModulusOfContinuity.pow 1 zero_lt_one le_rfl |t₁| +
      ModulusOfContinuity.pow 1 zero_lt_one le_rfl |t₂| := by
    simp only [ModulusOfContinuity.pow_apply, Real.rpow_one]
    linarith [abs_nonneg t₂]
  calc
    weightedLpNorm2D (shiftDiff2D t₁ t₂ f₀) 1 2 2 ≤
        (|t₁| / 2) * (1 + ∫ z, f₀ z ∂haarT2) := hle
    _ = (1 / 2) * (1 + ∫ z, f₀ z ∂haarT2) * |t₁| := by ring
    _ ≤ (1 / 2) * (1 + ∫ z, f₀ z ∂haarT2) *
          (ModulusOfContinuity.pow 1 zero_lt_one le_rfl |t₁| +
            ModulusOfContinuity.pow 1 zero_lt_one le_rfl |t₂|) := by gcongr

/-! ### 2. Failure of Shift-Invariance for `weightedLpNorm2D` -/

private lemma integral_absSinHalf_sq :
    ∫ y in (-Real.pi)..Real.pi, |Real.sin (y / 2)| ^ (2 : ℝ) = Real.pi := by
  have heq : ∀ y : ℝ, |Real.sin (y / 2)| ^ (2 : ℝ) = Real.sin (y / 2) ^ 2 := fun y ↦ by
    rw [Real.rpow_two, sq_abs]
  simp_rw [heq]
  have hcomp : ∫ y in (-Real.pi)..Real.pi, Real.sin (y / 2) ^ 2 =
      2 * ∫ u in (-Real.pi / 2)..(Real.pi / 2), Real.sin u ^ 2 := by
    rw [intervalIntegral.integral_comp_div (fun u ↦ Real.sin u ^ 2) two_ne_zero]
    simp only [smul_eq_mul]
  rw [hcomp, integral_sin_sq]
  have h1 : Real.sin (-Real.pi / 2) = -1 := by
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
  have h2 : Real.cos (-Real.pi / 2) = 0 := by
    rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
  rw [h1, h2, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

/-- `L^1(T2)` norm expressed directly as `∫ z, |h z| ∂haarT2`. -/
theorem lpNorm2D_one_eq_integral_abs {h : T2 → ℝ} (hh : Integrable h haarT2) :
    lpNorm2D h 1 = ∫ z, |h z| ∂haarT2 := by
  rw [lpNorm2D_def, eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable]
  have heq : ∫⁻ z, ‖h z‖ₑ ∂haarT2 = ENNReal.ofReal (∫ z, |h z| ∂haarT2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hh.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    refine lintegral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [Real.eNorm_eq_ofReal_abs]
  rw [heq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

/-- Weighted `(p=1, β₁=2, β₂=2)` norm reduction for functions depending only on `x`. -/
theorem weightedLpNorm2D_one_two_of_x_only {g : T2 → ℝ} {φ : ℝ → ℝ}
    (hg : ∀ x y : ℝ, g (mkT2 x y) = φ x)
    (hint : Integrable (fun z ↦ weight2D 2 2 z * g z) haarT2) :
    weightedLpNorm2D g 1 2 2 =
      (1 / (4 * Real.pi)) * ∫ x in (-Real.pi)..Real.pi, |Real.sin (x / 2)| ^ 2 * |φ x| := by
  rw [weightedLpNorm2D_def, lpNorm2D_one_eq_integral_abs hint,
    integral_haarT2_eq_intervalIntegral hint.abs]
  have hinner : ∀ x : ℝ, (∫ y in (-Real.pi)..Real.pi,
      |weight2D 2 2 (mkT2 x y) * g (mkT2 x y)|) =
      (|Real.sin (x / 2)| ^ 2 * |φ x|) *
        ∫ y in (-Real.pi)..Real.pi, |Real.sin (y / 2)| ^ (2 : ℝ) := fun x ↦ by
    have h1 : ∀ y : ℝ, |weight2D 2 2 (mkT2 x y) * g (mkT2 x y)| =
        (|Real.sin (x / 2)| ^ 2 * |φ x|) * |Real.sin (y / 2)| ^ (2 : ℝ) := fun y ↦ by
      rw [weight2D_def, mkT2_fst, mkT2_snd, absSinHalf_coe, absSinHalf_coe, hg,
        abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.rpow_two]
      ring
    simp_rw [h1, intervalIntegral.integral_const_mul]
  simp_rw [hinner, intervalIntegral.integral_mul_const, integral_absSinHalf_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Interval integrability on `[-π, π]` of `|sin (x / 2)|^2 * |φ x|` for `x`-only functions. -/
theorem intervalIntegrable_abs_sin_sq_mul_of_x_only {g : T2 → ℝ} {φ : ℝ → ℝ}
    (hg : ∀ x y : ℝ, g (mkT2 x y) = φ x)
    (hint : Integrable (fun z ↦ weight2D 2 2 z * g z) haarT2) :
    IntervalIntegrable (fun x ↦ |Real.sin (x / 2)| ^ 2 * |φ x|) volume (-Real.pi) Real.pi := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  have hOn := integrable_haarT2_iff.mp hint.abs
  have hvol2 : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [IntegrableOn, hvol2, ← Measure.prod_restrict] at hOn
  have hprod := hOn.integral_prod_left
  have heq : (fun x ↦ ∫ y in Ioc (-Real.pi) Real.pi,
      |weight2D 2 2 (mkT2 x y) * g (mkT2 x y)|) =
      fun x ↦ (|Real.sin (x / 2)| ^ 2 * |φ x|) * Real.pi := by
    ext x
    have h1 : ∀ y : ℝ, |weight2D 2 2 (mkT2 x y) * g (mkT2 x y)| =
        (|Real.sin (x / 2)| ^ 2 * |φ x|) * |Real.sin (y / 2)| ^ (2 : ℝ) := fun y ↦ by
      rw [weight2D_def, mkT2_fst, mkT2_snd, absSinHalf_coe, absSinHalf_coe, hg,
        abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.rpow_two]
      ring
    simp_rw [h1, integral_const_mul, ← intervalIntegral.integral_of_le hle, integral_absSinHalf_sq]
  rw [heq] at hprod
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  exact (hprod.mul_const (Real.pi)⁻¹).congr (Eventually.of_forall fun x ↦ by
    dsimp only; field_simp [hpi])

private lemma weightedLpNorm2D_f₀_eq :
    weightedLpNorm2D f₀ 1 2 2 =
      (1 / Real.pi) * ∫ u in (0)..(Real.pi / 2), Real.sin u ^ (3 / 2 : ℝ) := by
  have hint := (memLp_weight2D_mul_f₀ 1).integrable le_rfl
  rw [weightedLpNorm2D_one_two_of_x_only (fun x y ↦ f₀_mkT2 x y) hint]
  have hx_eq : ∫ x in (-Real.pi)..Real.pi, |Real.sin (x / 2)| ^ 2 * |g₀ x| =
      ∫ x in (-Real.pi)..Real.pi, |Real.sin (x / 2)| ^ (3 / 2 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x _ ↦ ?_)
    rw [abs_of_nonneg (g₀_nonneg x)]
    by_cases hs : Real.sin (x / 2) = 0
    · simp [g₀, hs]
    · have hpos : 0 < |Real.sin (x / 2)| := abs_pos.mpr hs
      simp only [g₀, hs, ↓reduceIte]
      rw [← Real.rpow_two, ← Real.rpow_add hpos]
      norm_num
  have hx_fold : ∫ x in (-Real.pi)..Real.pi, |Real.sin (x / 2)| ^ (3 / 2 : ℝ) =
      4 * ∫ u in (0)..(Real.pi / 2), Real.sin u ^ (3 / 2 : ℝ) := by
    have hcomp : ∫ x in (-Real.pi)..Real.pi, |Real.sin (x / 2)| ^ (3 / 2 : ℝ) =
        2 * ∫ u in (-Real.pi / 2)..(Real.pi / 2), |Real.sin u| ^ (3 / 2 : ℝ) := by
      rw [intervalIntegral.integral_comp_div (fun u ↦ |Real.sin u| ^ (3 / 2 : ℝ)) two_ne_zero]
      simp only [smul_eq_mul]
    have hi_left : IntervalIntegrable (fun u ↦ |Real.sin u| ^ (3 / 2 : ℝ)) volume
        (-Real.pi / 2) 0 :=
      (Real.continuous_sin.abs.rpow_const fun _ ↦ Or.inr (by norm_num)).intervalIntegrable _ _
    have hi_right : IntervalIntegrable (fun u ↦ |Real.sin u| ^ (3 / 2 : ℝ)) volume
        0 (Real.pi / 2) :=
      (Real.continuous_sin.abs.rpow_const fun _ ↦ Or.inr (by norm_num)).intervalIntegrable _ _
    have heven : ∫ u in (-Real.pi / 2)..0, |Real.sin u| ^ (3 / 2 : ℝ) =
        ∫ u in (0)..(Real.pi / 2), |Real.sin u| ^ (3 / 2 : ℝ) := by
      have h := intervalIntegral.integral_comp_neg (fun u ↦ |Real.sin u| ^ (3 / 2 : ℝ))
        (a := -Real.pi / 2) (b := 0)
      rw [neg_zero, show -(-Real.pi / 2) = Real.pi / 2 by ring] at h
      rw [← h]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u _ ↦ ?_)
      simp [Real.sin_neg, abs_neg]
    have hpos_part : ∫ u in (0)..(Real.pi / 2), |Real.sin u| ^ (3 / 2 : ℝ) =
        ∫ u in (0)..(Real.pi / 2), Real.sin u ^ (3 / 2 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
      rw [uIoc_of_le (by positivity)] at hu
      rw [abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (by linarith [hu.2, Real.pi_pos]))]
    rw [hcomp, ← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right,
      heven, hpos_part]
    ring
  rw [hx_eq, hx_fold]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

private lemma intervalIntegrable_cos_sq_mul_sin_neg_half :
    IntervalIntegrable (fun v ↦ Real.cos v ^ 2 * Real.sin v ^ (-(1 / 2 : ℝ))) volume
      0 (Real.pi / 2) := by
  have hmeas : AEStronglyMeasurable
      (fun v ↦ Real.cos v ^ 2 * Real.sin v ^ (-(1 / 2 : ℝ)))
      (volume.restrict (Ioc 0 (Real.pi / 2))) :=
    ((Real.continuous_cos.pow 2).measurable.mul
      (Real.continuous_sin.measurable.pow_const _)).aestronglyMeasurable
  have hdom : IntervalIntegrable (fun v ↦ Real.sqrt (Real.pi / 2) * v ^ (-(1 / 2 : ℝ)))
      volume 0 (Real.pi / 2) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at hdom ⊢
  refine hdom.mono' hmeas ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun v hv ↦ ?_
  have hv0 : 0 < v := hv.1
  have h2pi : 0 < (2 : ℝ) / Real.pi := div_pos two_pos Real.pi_pos
  have hsin_low : (2 / Real.pi) * v ≤ Real.sin v := sin_ge_two_div_pi_mul hv0.le hv.2.le
  have hsin_pos : 0 < Real.sin v := lt_of_lt_of_le (mul_pos h2pi hv0) hsin_low
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hsin_pos.le _))]
  have h1 : Real.cos v ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (Real.abs_cos_le_one v)
  have h2 : Real.sin v ^ (-(1 / 2 : ℝ)) ≤ ((2 / Real.pi) * v) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos h2pi hv0) hsin_low (by norm_num)
  have hsplit : ((2 / Real.pi) * v) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt (Real.pi / 2) * v ^ (-(1 / 2 : ℝ)) := by
    rw [Real.mul_rpow h2pi.le hv0.le, Real.rpow_neg h2pi.le, ← Real.inv_rpow h2pi.le,
      inv_div, ← Real.sqrt_eq_rpow]
  calc
    Real.cos v ^ 2 * Real.sin v ^ (-(1 / 2 : ℝ)) ≤ 1 * Real.sin v ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hsin_pos.le _)
    _ = Real.sin v ^ (-(1 / 2 : ℝ)) := one_mul _
    _ ≤ Real.sqrt (Real.pi / 2) * v ^ (-(1 / 2 : ℝ)) := hsplit ▸ h2

private lemma weightedLpNorm2D_shift_f₀_eq :
    weightedLpNorm2D (shift2D Real.pi 0 f₀) 1 2 2 =
      (1 / Real.pi) * ∫ v in (0)..(Real.pi / 2),
        Real.cos v ^ 2 * Real.sin v ^ (-(1 / 2 : ℝ)) := by
  have hshift : Integrable (shift2D Real.pi 0 f₀) haarT2 := by
    rw [shift2D_def]
    exact ((measurePreserving_add_right haarT2 (mkT2 Real.pi 0)).integrable_comp_emb
      (MeasurableEquiv.addRight (mkT2 Real.pi 0)).measurableEmbedding).mpr integrable_f₀
  have hint_shift : Integrable (fun z ↦ weight2D 2 2 z * shift2D Real.pi 0 f₀ z) haarT2 := by
    refine hshift.norm.mono'
      (continuous_weight2D_two.aestronglyMeasurable.mul hshift.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (weight2D_nonneg 2 2 z)]
    exact mul_le_of_le_one_left (abs_nonneg _) (weight2D_le_one (by norm_num) (by norm_num) z)
  have hφ : ∀ x y : ℝ, shift2D Real.pi 0 f₀ (mkT2 x y) = g₀ (x + Real.pi) := fun x y ↦ by
    rw [shift2D_apply, ← mkT2_add, add_zero, f₀_mkT2]
  rw [weightedLpNorm2D_one_two_of_x_only hφ hint_shift]
  have hx_fold : ∫ x in (-Real.pi)..Real.pi, |Real.sin (x / 2)| ^ 2 * |g₀ (x + Real.pi)| =
      4 * ∫ v in (0)..(Real.pi / 2), Real.cos v ^ 2 * Real.sin v ^ (-(1 / 2 : ℝ)) := by
    have h1 : ∫ x in (-Real.pi)..Real.pi, |Real.sin (x / 2)| ^ 2 * |g₀ (x + Real.pi)| =
        ∫ x in (-Real.pi)..Real.pi, Real.sin (x / 2) ^ 2 * |Real.cos (x / 2)| ^ (-(1 / 2 : ℝ)) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hcos : 0 < Real.cos (x / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hs : Real.sin ((x + Real.pi) / 2) = Real.cos (x / 2) := by
        rw [show (x + Real.pi) / 2 = x / 2 + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
      rw [abs_of_nonneg (g₀_nonneg _)]
      simp [g₀, hs, hcos.ne']
    have hcomp : ∫ x in (-Real.pi)..Real.pi,
          Real.sin (x / 2) ^ 2 * |Real.cos (x / 2)| ^ (-(1 / 2 : ℝ)) =
        2 * ∫ u in (-Real.pi / 2)..(Real.pi / 2),
          Real.sin u ^ 2 * |Real.cos u| ^ (-(1 / 2 : ℝ)) := by
      simpa using intervalIntegral.integral_comp_div
        (fun u ↦ Real.sin u ^ 2 * |Real.cos u| ^ (-(1 / 2 : ℝ))) two_ne_zero
    have hi_sub : IntervalIntegrable
        (fun u ↦ Real.sin u ^ 2 * Real.cos u ^ (-(1 / 2 : ℝ))) volume 0 (Real.pi / 2) := by
      have h := intervalIntegrable_cos_sq_mul_sin_neg_half.comp_sub_left (Real.pi / 2)
      rw [sub_zero, sub_self] at h
      exact h.symm.congr_ae (Eventually.of_forall fun u ↦ by
        simp [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub])
    have hi_right : IntervalIntegrable
        (fun u ↦ Real.sin u ^ 2 * |Real.cos u| ^ (-(1 / 2 : ℝ))) volume 0 (Real.pi / 2) := by
      refine hi_sub.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun u hu ↦ ?_)
      rw [uIoc_of_le (by positivity)] at hu
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · simp [Real.cos_pi_div_two]
      · dsimp only; rw [abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hlt⟩)]
    have hi_left : IntervalIntegrable
        (fun u ↦ Real.sin u ^ 2 * |Real.cos u| ^ (-(1 / 2 : ℝ))) volume (-Real.pi / 2) 0 := by
      have hneg := hi_right.comp_sub_left 0
      rw [sub_zero, show (0 : ℝ) - Real.pi / 2 = -Real.pi / 2 by ring] at hneg
      exact hneg.symm.congr_ae (Eventually.of_forall fun u ↦ by
        simp [Real.sin_neg, Real.cos_neg])
    have heven : ∫ u in (-Real.pi / 2)..0, Real.sin u ^ 2 * |Real.cos u| ^ (-(1 / 2 : ℝ)) =
        ∫ u in (0)..(Real.pi / 2), Real.sin u ^ 2 * |Real.cos u| ^ (-(1 / 2 : ℝ)) := by
      have h := intervalIntegral.integral_comp_neg
        (fun u ↦ Real.sin u ^ 2 * |Real.cos u| ^ (-(1 / 2 : ℝ))) (a := -Real.pi / 2) (b := 0)
      rw [neg_zero, show -(-Real.pi / 2) = Real.pi / 2 by ring] at h
      rw [← h]
      exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun u _ ↦ by
        simp [Real.sin_neg, Real.cos_neg])
    have hpos_part : ∫ u in (0)..(Real.pi / 2), Real.sin u ^ 2 * |Real.cos u| ^ (-(1 / 2 : ℝ)) =
        ∫ v in (0)..(Real.pi / 2), Real.cos v ^ 2 * Real.sin v ^ (-(1 / 2 : ℝ)) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun v ↦ Real.cos v ^ 2 * Real.sin v ^ (-(1 / 2 : ℝ))) (Real.pi / 2)
        (a := 0) (b := Real.pi / 2)
      simp only [sub_zero, sub_self] at hsub
      rw [← hsub, intervalIntegral.integral_of_le (by positivity),
        intervalIntegral.integral_of_le (by positivity),
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      rw [abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩),
        Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    rw [h1, hcomp, ← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right,
      heven, hpos_part]
    ring
  rw [hx_fold]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

private lemma integral_cos_sq_mul_sin_neg_half :
    ∫ v in (0)..(Real.pi / 2), Real.cos v ^ 2 * Real.sin v ^ (-(1 / 2 : ℝ)) =
      2 * ∫ v in (0)..(Real.pi / 2), Real.sin v ^ (3 / 2 : ℝ) := by
  let F : ℝ → ℝ := fun v ↦ Real.sin v ^ (1 / 2 : ℝ) * Real.cos v
  let f' : ℝ → ℝ := fun v ↦
    (1 / 2 : ℝ) * Real.cos v ^ 2 * Real.sin v ^ (-(1 / 2 : ℝ)) - Real.sin v ^ (3 / 2 : ℝ)
  have hcontF : Continuous F :=
    (Real.continuous_sin.rpow_const fun _ ↦ Or.inr (by norm_num)).mul Real.continuous_cos
  have hderiv : ∀ v ∈ Ioo 0 (Real.pi / 2), HasDerivAt F (f' v) v := by
    intro v hv
    have hsin_pos : 0 < Real.sin v :=
      Real.sin_pos_of_pos_of_lt_pi hv.1 (by linarith [hv.2, Real.pi_pos])
    have hd1 : HasDerivAt (fun x ↦ Real.sin x ^ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) * Real.sin v ^ ((1 / 2 : ℝ) - 1) * Real.cos v) v :=
      (Real.hasDerivAt_rpow_const (Or.inl hsin_pos.ne')).comp v (Real.hasDerivAt_sin v)
    convert hd1.mul (Real.hasDerivAt_cos v) using 1
    dsimp [f']
    have hexp1 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    have hexp2 : Real.sin v ^ (1 / 2 : ℝ) * (-Real.sin v) = -Real.sin v ^ (3 / 2 : ℝ) := by
      rw [mul_neg]
      congr 1
      nth_rw 2 [← Real.rpow_one (Real.sin v)]
      rw [← Real.rpow_add hsin_pos]
      norm_num
    rw [hexp1, hexp2, sq]
    ring
  have hi_sin32 : IntervalIntegrable (fun v ↦ Real.sin v ^ (3 / 2 : ℝ)) volume 0 (Real.pi / 2) :=
    (Real.continuous_sin.rpow_const fun _ ↦ Or.inr (by norm_num)).intervalIntegrable _ _
  have hi_half : IntervalIntegrable
      (fun v ↦ (1 / 2 : ℝ) * Real.cos v ^ 2 * Real.sin v ^ (-(1 / 2 : ℝ))) volume
      0 (Real.pi / 2) := by
    have h := intervalIntegrable_cos_sq_mul_sin_neg_half.const_mul (1 / 2 : ℝ)
    exact h.congr_ae (Eventually.of_forall fun v ↦ by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by positivity) hderiv (hi_half.sub hi_sin32)
    (hcontF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hcontF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hF0 : F 0 = 0 := by simp [F]
  have hFpi2 : F (Real.pi / 2) = 0 := by simp [F]
  rw [hF0, hFpi2, sub_zero] at hftc
  have hsplit : ∫ v in (0)..(Real.pi / 2), f' v =
      (1 / 2 : ℝ) * (∫ v in (0)..(Real.pi / 2), Real.cos v ^ 2 * Real.sin v ^ (-(1 / 2 : ℝ))) -
        ∫ v in (0)..(Real.pi / 2), Real.sin v ^ (3 / 2 : ℝ) := by
    dsimp [f']
    rw [intervalIntegral.integral_sub hi_half hi_sin32, ← intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun v _ ↦ by ring)
  rw [hsplit] at hftc
  linarith

private lemma integral_sin_rpow_pos :
    0 < ∫ v in (0)..(Real.pi / 2), Real.sin v ^ (3 / 2 : ℝ) := by
  have hpi := Real.pi_pos
  have hi1 : IntervalIntegrable (fun v ↦ Real.sin v ^ (3 / 2 : ℝ)) volume 0 (Real.pi / 4) :=
    (Real.continuous_sin.rpow_const fun _ ↦ Or.inr (by norm_num)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun v ↦ Real.sin v ^ (3 / 2 : ℝ)) volume
      (Real.pi / 4) (Real.pi / 2) :=
    (Real.continuous_sin.rpow_const fun _ ↦ Or.inr (by norm_num)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have h1 : 0 ≤ ∫ v in (0)..(Real.pi / 4), Real.sin v ^ (3 / 2 : ℝ) :=
    intervalIntegral.integral_nonneg (by positivity) fun v hv ↦
      Real.rpow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hv.1 (by linarith [hv.2, hpi])) _
  have h2 : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) * (Real.pi / 4) ≤
      ∫ v in (Real.pi / 4)..(Real.pi / 2), Real.sin v ^ (3 / 2 : ℝ) := by
    have hconst : ∫ _ in (Real.pi / 4)..(Real.pi / 2), (1 / 2 : ℝ) ^ (3 / 2 : ℝ) =
        (1 / 2 : ℝ) ^ (3 / 2 : ℝ) * (Real.pi / 4) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hi2 ?_
    intro v hv
    have hsin : (1 / 2 : ℝ) ≤ Real.sin v := by
      have h := sin_ge_two_div_pi_mul (by linarith [hv.1] : 0 ≤ v) hv.2
      calc
        (1 / 2 : ℝ) = (2 / Real.pi) * (Real.pi / 4) := by field_simp; norm_num
        _ ≤ (2 / Real.pi) * v := by gcongr; exact hv.1
        _ ≤ Real.sin v := h
    exact Real.rpow_le_rpow (by norm_num) hsin (by norm_num)
  have hpos : 0 < (1 / 2 : ℝ) ^ (3 / 2 : ℝ) * (Real.pi / 4) := by positivity
  linarith

/-- Explicit example demonstrating that `weightedLpNorm2D` is not shift-invariant when
`0 < β₁, β₂`: for `f(x, y) = g₀(x)` with `g₀(x) = |sin(x/2)|^(-1/2)`, translating by `(π, 0)`
doubles the weighted `L^1` norm `‖shift2D π 0 f‖_{1; 2, 2} = 2 ‖f‖_{1; 2, 2} ≠ ‖f‖_{1; 2, 2}`. -/
theorem weightedLpNorm2D_not_shift_invariant :
    ∃ f : T2 → ℝ,
      (∀ x y : ℝ, f (mkT2 x y) =
        if Real.sin (x / 2) = 0 then 0 else |Real.sin (x / 2)| ^ (-(1 / 2 : ℝ))) ∧
      Integrable f haarT2 ∧
      MemLp (fun z ↦ weight2D 2 2 z * f z) 1 haarT2 ∧
      weightedLpNorm2D (shift2D Real.pi 0 f) 1 2 2 ≠ weightedLpNorm2D f 1 2 2 := by
  refine ⟨f₀, fun x y ↦ f₀_mkT2 x y, integrable_f₀, memLp_weight2D_mul_f₀ 1, ?_⟩
  rw [weightedLpNorm2D_shift_f₀_eq, weightedLpNorm2D_f₀_eq, integral_cos_sq_mul_sin_neg_half]
  have hpos : 0 < (1 / Real.pi) * ∫ v in (0)..(Real.pi / 2), Real.sin v ^ (3 / 2 : ℝ) :=
    mul_pos (one_div_pos.mpr Real.pi_pos) integral_sin_rpow_pos
  linarith

end Papers.arxiv_2203_01989
