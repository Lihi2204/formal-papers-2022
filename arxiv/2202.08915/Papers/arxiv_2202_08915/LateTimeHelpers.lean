module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott W McCue, Bronwyn H Bradshaw-Hajek,
   Matthew J Simpson, "Exact time-dependent solutions of a Fisher-KPP-like equation obtained
   with nonclassical symmetry analysis", arXiv:2202.08915 (v1),
   https://arxiv.org/abs/2202.08915. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08915.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Papers.arxiv_2202_08915.FourierCosineHelpers
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Analytical Helpers for General Late-Time Asymptotics

Internal helper module for `Papers.arxiv_2202_08915.LinearAndFisherKPP`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_08915

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

/-! ### 1. Trigonometric, Agmon, and monotonicity helpers -/

/-- Jordan lower bound `(L - x) / L ≤ cos(π x / (2 L))` on `[0, L]` (`0 < L`). -/
theorem cos_pi_div_two_L_ge_sub_div {L x : ℝ} (hL : 0 < L) (hx : x ∈ Icc 0 L) :
    (L - x) / L ≤ Real.cos (Real.pi * x / (2 * L)) := by
  set θ : ℝ := Real.pi * (L - x) / (2 * L)
  have hθ0 : 0 ≤ θ := by dsimp [θ]; have := sub_nonneg.mpr hx.2; positivity
  have hθpi : θ ≤ Real.pi / 2 := by
    dsimp [θ]
    have : L - x ≤ L := sub_le_self L hx.1
    calc Real.pi * (L - x) / (2 * L) ≤ Real.pi * L / (2 * L) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this Real.pi_pos.le) (by positivity)
      _ = Real.pi / 2 := by field_simp [hL.ne']
  have hcos_eq : Real.cos (Real.pi * x / (2 * L)) = Real.sin θ := by
    rw [← Real.cos_pi_div_two_sub]
    congr 1; dsimp [θ]; field_simp [hL.ne']; ring
  rw [hcos_eq]
  have hsin := Real.mul_le_sin hθ0 hθpi
  have heq : 2 / Real.pi * θ = (L - x) / L := by
    dsimp [θ]; field_simp [hL.ne', Real.pi_ne_zero]
  linarith

private theorem abs_sin_nat_mul_le (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi / 2) :
    |Real.sin ((m : ℝ) * α)| ≤ (m : ℝ) * Real.sin α := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsin_nonneg : 0 ≤ Real.sin α :=
      Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    calc |Real.sin ((m : ℝ) * α) * Real.cos α + Real.cos ((m : ℝ) * α) * Real.sin α|
        ≤ |Real.sin ((m : ℝ) * α) * Real.cos α| + |Real.cos ((m : ℝ) * α) * Real.sin α| :=
          abs_add_le _ _
      _ = |Real.sin ((m : ℝ) * α)| * |Real.cos α| +
            |Real.cos ((m : ℝ) * α)| * |Real.sin α| := by
          rw [abs_mul, abs_mul]
      _ ≤ ((m : ℝ) * Real.sin α) * 1 + 1 * Real.sin α := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul ih (Real.abs_cos_le_one α) (abs_nonneg _) (by positivity)
          · rw [abs_of_nonneg hsin_nonneg]
            exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hsin_nonneg
      _ = ((m : ℝ) + 1) * Real.sin α := by ring

private theorem cos_odd_pi_div_two_sub (n : ℕ) (α : ℝ) :
    Real.cos ((2 * (n : ℝ) + 1) * (Real.pi / 2) - α) = (-1 : ℝ) ^ n * Real.sin α := by
  induction n with
  | zero => simp [Real.cos_pi_div_two_sub]
  | succ n ih =>
    have heq : (2 * ((n + 1 : ℕ) : ℝ) + 1) * (Real.pi / 2) - α =
        ((2 * (n : ℝ) + 1) * (Real.pi / 2) - α) + Real.pi := by push_cast; ring
    rw [heq, Real.cos_add_pi, ih, pow_succ]; ring

/-- Pointwise eigenmode ratio bound: `|cos((2n+1) θ)| ≤ (2n+1) cos θ` for `θ ∈ [0, π/2]`. -/
theorem abs_cos_odd_mul_le_mul_cos (n : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2) :
    |Real.cos ((2 * (n : ℝ) + 1) * θ)| ≤ (2 * (n : ℝ) + 1) * Real.cos θ := by
  set δ : ℝ := Real.pi / 2 - θ
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr hθpi
  have hδpi : δ ≤ Real.pi / 2 := sub_le_self _ hθ0
  have harg : (2 * (n : ℝ) + 1) * θ =
      (2 * (n : ℝ) + 1) * (Real.pi / 2) - (2 * (n : ℝ) + 1) * δ := by
    dsimp [δ]; ring
  rw [harg, cos_odd_pi_div_two_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hcos_eq : Real.cos θ = Real.sin δ := by
    dsimp [δ]; rw [Real.sin_pi_div_two_sub]
  rw [hcos_eq]
  have h := abs_sin_nat_mul_le (2 * n + 1) hδ0 hδpi
  push_cast at h
  exact h

/-- `cos(π * x / (2 * L)) > 0` for `x ∈ [0, L)` when `0 < L`. -/
theorem cos_pi_div_two_L_pos {L x : ℝ} (hL : 0 < L) (hx : x ∈ Ico 0 L) :
    0 < Real.cos (Real.pi * x / (2 * L)) := by
  have hx0 : 0 ≤ x := hx.1
  exact Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, show 0 ≤ Real.pi * x / (2 * L) by positivity],
    by calc Real.pi * x / (2 * L) < Real.pi * L / (2 * L) :=
              div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hx.2 Real.pi_pos) (by positivity)
          _ = Real.pi / 2 := by field_simp [hL.ne']⟩

/-! ### 2. Cosine supersolution barrier & positivity of `U₁` for 1D Fisher–KPP -/

private theorem hasDerivAt_cos_pi_div_two_L (L x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cos (Real.pi * y / (2 * L)))
      (-(Real.pi / (2 * L)) * Real.sin (Real.pi * x / (2 * L))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.pi * y / (2 * L)) (Real.pi / (2 * L)) x := by
    have hmul := (hasDerivAt_id x).const_mul (Real.pi / (2 * L))
    simpa [mul_div_assoc, mul_comm, mul_one] using hmul
  simpa [mul_comm, mul_neg] using h1.cos

private theorem hasDerivAt_sin_pi_div_two_L (L x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -(Real.pi / (2 * L)) * Real.sin (Real.pi * y / (2 * L)))
      (-(Real.pi / (2 * L)) ^ 2 * Real.cos (Real.pi * x / (2 * L))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.pi * y / (2 * L)) (Real.pi / (2 * L)) x := by
    have hmul := (hasDerivAt_id x).const_mul (Real.pi / (2 * L))
    simpa [mul_div_assoc, mul_comm, mul_one] using hmul
  have h2 := h1.sin.const_mul (-(Real.pi / (2 * L)))
  refine h2.congr_deriv ?_
  ring

private theorem ibp_zero_right_local {L : ℝ} (hL : 0 ≤ L) {f f' g g' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L))
    (hdf : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x) (hdg : ∀ x ∈ Ioo 0 L, HasDerivAt g (g' x) x)
    (hf' : ContinuousOn f' (Icc 0 L)) (hg' : ContinuousOn g' (Icc 0 L))
    (h0 : f 0 * g 0 = 0) (hL_eq : f L * g L = 0) :
    ∫ x in (0 : ℝ)..L, f x * g' x = -∫ x in (0 : ℝ)..L, f' x * g x := by
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := f) (u' := f') (v := g) (v' := g') (a := 0) (b := L)
    (by rw [uIcc_of_le hL]; exact hf) (by rw [uIcc_of_le hL]; exact hg)
    (by simpa [min_eq_left hL, max_eq_right hL] using hdf)
    (by simpa [min_eq_left hL, max_eq_right hL] using hdg)
    (hf'.intervalIntegrable_of_Icc hL) (hg'.intervalIntegrable_of_Icc hL)
  rw [h0, hL_eq, sub_zero] at h1; linarith

/-- Global cosine supersolution bound for nonnegative classical solutions of 1D Fisher–KPP
on `[0, L] × [0, ∞)` (`0 < L < π / 2`):
`∃ C₀ ≥ 0, ∀ x ∈ Icc 0 L, ∀ t ≥ 0, u x t ≤ C₀ * exp(-(π²/(4L²) - 1) * t) * cos(π x / (2L))`. -/
theorem fisherKPP_cos_barrier {L : ℝ} (hL0 : 0 < L) (hL : L < Real.pi / 2)
    {u : ℝ → ℝ → ℝ}
    (_hu_nonneg : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, 0 ≤ u x t)
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, SatisfiesFisherKPP1D u x t)
    (hu_bc0 : ∀ t ≥ 0, deriv (fun y ↦ u y t) 0 = 0) (hu_bcL : ∀ t ≥ 0, u L t = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Ici 0)) :
    let lam : ℝ := Real.pi ^ 2 / (4 * L ^ 2) - 1
    ∃ C₀ ≥ 0, ∀ x ∈ Icc 0 L, ∀ t ≥ 0,
      u x t ≤ C₀ * Real.exp (-lam * t) * Real.cos (Real.pi * x / (2 * L)) := by
  intro lam
  have hlam : 0 < lam := by dsimp [lam]; rw [sub_pos, one_lt_div (by positivity)]; nlinarith
  have hux0_cont : ContinuousOn (fun x ↦ |deriv (fun y ↦ u y 0) x|) (Icc 0 L) :=
    (hux_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, le_rfl⟩).abs
  obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hL0.le⟩ hux0_cont
  set M₁ : ℝ := |deriv (fun y ↦ u y 0) xm|
  have hM₁ : 0 ≤ M₁ := abs_nonneg _
  set C₀ : ℝ := M₁ * L
  have hC₀ : 0 ≤ C₀ := mul_nonneg hM₁ hL0.le
  refine ⟨C₀, hC₀, fun x hx t ht ↦ ?_⟩
  set T : ℝ := max t 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  have htT : t ∈ Icc 0 T := ⟨ht, le_max_left t 1⟩
  let φ : ℝ → ℝ := fun y ↦ Real.cos (Real.pi * y / (2 * L))
  let ubar : ℝ → ℝ → ℝ := fun y s ↦ C₀ * Real.exp (-lam * s) * φ y
  have hubar_init : ∀ y ∈ Icc 0 L, u y 0 ≤ ubar y 0 := by
    intro y hy
    rcases eq_or_lt_of_le hy.2 with hy_eq | hyL
    · rw [hy_eq, hu_bcL 0 le_rfl]
      dsimp [ubar, φ]
      have harg : Real.pi * L / (2 * L) = Real.pi / 2 := by field_simp [hL0.ne']
      rw [harg, Real.cos_pi_div_two, mul_zero]
    · have hu_diff0 : ∀ z ∈ Icc y L, DifferentiableAt ℝ (fun w ↦ u w 0) z := fun z hz ↦
        ((satisfiesFisherKPP1D_iff _ _ _).mp
          (hu_pde z ⟨le_trans hy.1 hz.1, hz.2⟩ 0 le_rfl)).2.1
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun w ↦ u w 0)
        (fun w ↦ deriv (fun z ↦ u z 0) w) hyL
        (ContinuousOn.mono (hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun z hz ↦ ⟨hz, le_rfl⟩) (Icc_subset_Icc hy.1 le_rfl))
        fun z hz ↦ (hu_diff0 z (Ioo_subset_Icc_self hz)).hasDerivAt
      have hslope : u L 0 - u y 0 = deriv (fun z ↦ u z 0) c * (L - y) := by
        rw [hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hyL.ne')]
      have hbd_c : |deriv (fun z ↦ u z 0) c| ≤ M₁ :=
        hmax ⟨le_trans hy.1 hc.1.le, hc.2.le⟩
      have huy_le : u y 0 ≤ M₁ * (L - y) := by
        have huL0 : u L 0 = 0 := hu_bcL 0 le_rfl
        have hsub : u y 0 = -deriv (fun z ↦ u z 0) c * (L - y) := by linarith
        calc u y 0 ≤ |u y 0| := le_abs_self _
          _ = |deriv (fun z ↦ u z 0) c| * (L - y) := by
              rw [hsub, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hy.2)]
          _ ≤ M₁ * (L - y) := mul_le_mul_of_nonneg_right hbd_c (sub_nonneg.mpr hy.2)
      have hcos_ge := cos_pi_div_two_L_ge_sub_div hL0 hy
      calc u y 0 ≤ M₁ * (L - y) := huy_le
        _ = (M₁ * L) * ((L - y) / L) := by field_simp [hL0.ne']
        _ ≤ C₀ * φ y := mul_le_mul_of_nonneg_left hcos_ge hC₀
        _ = ubar y 0 := by dsimp [ubar]; simp
  suffices hle : ∀ y ∈ Icc 0 L, ∀ s ∈ Icc 0 T, u y s ≤ ubar y s from hle x hx t htT
  by_contra! hnot
  rcases hnot with ⟨y₁, hy₁, s₁, hs₁, hgt₁⟩
  set δ : ℝ := Real.exp (-2 * s₁) * (u y₁ s₁ - ubar y₁ s₁)
  have hδ_pos : 0 < δ := mul_pos (Real.exp_pos _) (sub_pos.mpr hgt₁)
  set ε : ℝ := δ / (2 * ((L - y₁) ^ 2 + 3))
  have hε_pos : 0 < ε := by positivity
  let d : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (-2 * p.2) * (u p.1 p.2 - ubar p.1 p.2) - ε * ((L - p.1) ^ 2 + 3)
  have hubar_cont : Continuous (Function.uncurry ubar) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_snd))).mul
      (Real.continuous_cos.comp ((continuous_const.mul continuous_fst).div_const (2 * L)))
  have hd_cont : ContinuousOn d (Icc 0 L ×ˢ Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul
      ((hu_cont.mono (prod_mono_right Icc_subset_Ici_self)).sub hubar_cont.continuousOn)).sub
      (continuous_const.mul
        (((continuous_const.sub continuous_fst).pow 2).add continuous_const)).continuousOn
  have hd_y1 : 0 < d (y₁, s₁) := by
    dsimp [d, ε]
    have hdenom : 0 < (L - y₁) ^ 2 + 3 := by positivity
    have heq : δ / (2 * ((L - y₁) ^ 2 + 3)) * ((L - y₁) ^ 2 + 3) = δ / 2 := by
      field_simp [hdenom.ne']
    change δ - δ / (2 * ((L - y₁) ^ 2 + 3)) * ((L - y₁) ^ 2 + 3) > 0
    rw [heq]; linarith
  obtain ⟨⟨x₀, s₀⟩, hxs₀, hmax_d⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨(y₁, s₁), ⟨hy₁, hs₁⟩⟩ hd_cont
  have hd_pos : 0 < d (x₀, s₀) := lt_of_lt_of_le hd_y1 (hmax_d ⟨hy₁, hs₁⟩)
  have hx₀ : x₀ ∈ Icc 0 L := hxs₀.1
  have hs₀ : s₀ ∈ Icc 0 T := hxs₀.2
  have hs₀_ne : s₀ ≠ 0 := by
    intro hs₀_eq
    have hle0 : u x₀ 0 - ubar x₀ 0 ≤ 0 := sub_nonpos.mpr (hubar_init x₀ hx₀)
    have h1 : d (x₀, 0) ≤ -ε * ((L - x₀) ^ 2 + 3) := by
      dsimp [d]; simp only [mul_zero, Real.exp_zero, one_mul]; linarith
    have h2 : 0 < ε * ((L - x₀) ^ 2 + 3) := by positivity
    rw [hs₀_eq] at hd_pos
    linarith
  have hx₀_ne_L : x₀ ≠ L := by
    intro hx₀_eq
    have huL : u L s₀ = 0 := hu_bcL s₀ hs₀.1
    have hubarL : ubar L s₀ = 0 := by
      dsimp [ubar, φ]
      have harg : Real.pi * L / (2 * L) = Real.pi / 2 := by field_simp [hL0.ne']
      rw [harg, Real.cos_pi_div_two, mul_zero]
    have h1 : d (L, s₀) = -ε * ((L - L) ^ 2 + 3) := by dsimp [d]; rw [huL, hubarL]; simp
    have h2 : 0 < ε * ((L - L) ^ 2 + 3) := by positivity
    rw [hx₀_eq] at hd_pos
    linarith
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀.1 hs₀_ne.symm
  have hx₀_lt_L : x₀ < L := lt_of_le_of_ne hx₀.2 hx₀_ne_L
  have hx₀_ne_0 : x₀ ≠ 0 := by
    intro hx₀_eq
    have hu_dx : HasDerivAt (fun y ↦ u y s₀) 0 0 := by
      have hd := ((satisfiesFisherKPP1D_iff _ _ _).mp
        (hu_pde 0 (left_mem_Icc.mpr hL0.le) s₀ hs₀.1)).2.1.hasDerivAt
      rwa [hu_bc0 s₀ hs₀.1] at hd
    have hubar_dx : HasDerivAt (fun y ↦ ubar y s₀) 0 0 := by
      have hcos := hasDerivAt_cos_pi_div_two_L L 0
      simp only [mul_zero, zero_div, Real.sin_zero, mul_zero] at hcos
      simpa [ubar, φ] using hcos.const_mul (C₀ * Real.exp (-lam * s₀))
    have hpen_dx : HasDerivAt (fun y ↦ ε * ((L - y) ^ 2 + 3)) (-2 * ε * L) 0 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ L - y) (-1) 0 := (hasDerivAt_id 0).const_sub L
      have h2 := ((h1.pow 2).add_const (3 : ℝ)).const_mul ε
      refine h2.congr_deriv ?_; ring
    have hd_x : HasDerivAt (fun y ↦ d (y, s₀)) (2 * ε * L) 0 := by
      have h := (((hu_dx.sub hubar_dx).const_mul (Real.exp (-2 * s₀))).sub hpen_dx)
      refine h.congr_deriv ?_; ring
    rw [hx₀_eq] at hmax_d
    have hmax_Ici : IsLocalMaxOn (fun y ↦ d (y, s₀)) (Ici 0) 0 :=
      Filter.Eventually.mono (Icc_mem_nhdsGE hL0) fun y hy ↦ hmax_d ⟨hy, hs₀⟩
    have hnonpos := hmax_Ici.hasDerivWithinAt_Ici_nonpos hd_x.hasDerivWithinAt
    have h2eL : 0 < 2 * ε * L := by positivity
    linarith
  have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀.1 hx₀_ne_0.symm
  have hx₀_ioo : x₀ ∈ Ioo 0 L := ⟨hx₀_pos, hx₀_lt_L⟩
  have hmax_t : IsLocalMaxOn (fun r ↦ d (x₀, r)) (Iic s₀) s₀ :=
    Filter.Eventually.mono (Icc_mem_nhdsLE hs₀_pos) fun r hr ↦
      hmax_d ⟨hx₀, ⟨hr.1, le_trans hr.2 hs₀.2⟩⟩
  have hmax_x : IsLocalMax (fun y ↦ d (y, s₀)) x₀ :=
    Filter.Eventually.mono (Ioo_mem_nhds hx₀_pos hx₀_lt_L) fun y hy ↦
      hmax_d ⟨Ioo_subset_Icc_self hy, hs₀⟩
  have hpde0 := (satisfiesFisherKPP1D_iff _ _ _).mp (hu_pde x₀ hx₀ s₀ hs₀.1)
  have hubar_dt : HasDerivAt (fun r ↦ ubar x₀ r) (-lam * ubar x₀ s₀) s₀ := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -lam * r) (-lam) s₀ := by
      simpa using (hasDerivAt_id s₀).const_mul (-lam)
    have h2 := (h1.exp.const_mul C₀).mul_const (φ x₀)
    refine h2.congr_deriv ?_; dsimp [ubar]; ring
  have hd_dt : HasDerivAt (fun r ↦ d (x₀, r))
      (Real.exp (-2 * s₀) * (deriv (fun r ↦ u x₀ r) s₀ - (-lam * ubar x₀ s₀) -
        2 * (u x₀ s₀ - ubar x₀ s₀))) s₀ := by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * r)) (-2 * Real.exp (-2 * s₀)) s₀ :=
      (((hasDerivAt_id s₀).const_mul (-2 : ℝ)).exp).congr_deriv (by simp [id]; ring)
    have hmul := hexp.mul (hpde0.1.hasDerivAt.sub hubar_dt)
    have hsub := hmul.sub_const (ε * ((L - x₀) ^ 2 + 3))
    refine hsub.congr_deriv ?_; dsimp; ring
  have hdt_nonneg : 0 ≤ Real.exp (-2 * s₀) * (deriv (fun r ↦ u x₀ r) s₀ - (-lam * ubar x₀ s₀) -
      2 * (u x₀ s₀ - ubar x₀ s₀)) :=
    hmax_t.hasDerivWithinAt_Iic_nonneg hd_dt.hasDerivWithinAt
  have hd_slice_cont : ContinuousOn (fun y ↦ d (y, s₀)) (Icc 0 L) :=
    hd_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun y hy ↦ ⟨hy, hs₀⟩
  have hd_x_cont : ContinuousAt (fun y ↦ d (y, s₀)) x₀ :=
    hd_slice_cont.continuousAt (Icc_mem_nhds hx₀_pos hx₀_lt_L)
  have hdxx_nonpos : deriv (deriv (fun y ↦ d (y, s₀))) x₀ ≤ 0 :=
    TauCeti.deriv_deriv_nonpos_of_isLocalMax hd_x_cont hmax_x
  have hderiv_d_eq : deriv (fun y ↦ d (y, s₀)) =ᶠ[𝓝 x₀] fun y ↦
      Real.exp (-2 * s₀) * (deriv (fun z ↦ u z s₀) y -
        (-(Real.pi / (2 * L)) * C₀ * Real.exp (-lam * s₀) * Real.sin (Real.pi * y / (2 * L)))) +
        2 * ε * (L - y) := by
    filter_upwards [Ioo_mem_nhds hx₀_pos hx₀_lt_L] with y hy
    have hy_icc : y ∈ Icc 0 L := Ioo_subset_Icc_self hy
    have huy := ((satisfiesFisherKPP1D_iff _ _ _).mp (hu_pde y hy_icc s₀ hs₀.1)).2.1.hasDerivAt
    have hubar_y : HasDerivAt (fun z ↦ ubar z s₀)
        (-(Real.pi / (2 * L)) * C₀ * Real.exp (-lam * s₀) *
          Real.sin (Real.pi * y / (2 * L))) y := by
      have h := (hasDerivAt_cos_pi_div_two_L L y).const_mul (C₀ * Real.exp (-lam * s₀))
      refine h.congr_deriv ?_; ring
    have hpen_y : HasDerivAt (fun z ↦ ε * ((L - z) ^ 2 + 3)) (-2 * ε * (L - y)) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ L - z) (-1) y := (hasDerivAt_id y).const_sub L
      refine (((h1.pow 2).add_const (3 : ℝ)).const_mul ε).congr_deriv ?_; ring
    have hdy : HasDerivAt (fun z ↦ d (z, s₀))
        (Real.exp (-2 * s₀) * (deriv (fun z ↦ u z s₀) y -
          (-(Real.pi / (2 * L)) * C₀ * Real.exp (-lam * s₀) * Real.sin (Real.pi * y / (2 * L)))) +
          2 * ε * (L - y)) y :=
      (((huy.sub hubar_y).const_mul (Real.exp (-2 * s₀))).sub hpen_y).congr_deriv (by ring)
    exact hdy.deriv
  have hdxx_at : deriv (deriv (fun y ↦ d (y, s₀))) x₀ =
      Real.exp (-2 * s₀) * (deriv (deriv (fun z ↦ u z s₀)) x₀ -
        (-(Real.pi / (2 * L)) ^ 2 * ubar x₀ s₀)) - 2 * ε := by
    rw [hderiv_d_eq.deriv_eq]
    have huxx := hpde0.2.2.1.hasDerivAt
    have hsin : HasDerivAt (fun y ↦ -(Real.pi / (2 * L)) * Real.sin (Real.pi * y / (2 * L)))
        (-(Real.pi / (2 * L)) ^ 2 * Real.cos (Real.pi * x₀ / (2 * L))) x₀ :=
      hasDerivAt_sin_pi_div_two_L L x₀
    have hubar_xx : HasDerivAt (fun y ↦
        -(Real.pi / (2 * L)) * C₀ * Real.exp (-lam * s₀) * Real.sin (Real.pi * y / (2 * L)))
        (-(Real.pi / (2 * L)) ^ 2 * ubar x₀ s₀) x₀ := by
      have h := hsin.const_mul (C₀ * Real.exp (-lam * s₀))
      have heq : (fun y ↦ C₀ * Real.exp (-lam * s₀) *
          (-(Real.pi / (2 * L)) * Real.sin (Real.pi * y / (2 * L)))) =
          fun y ↦ -(Real.pi / (2 * L)) * C₀ * Real.exp (-lam * s₀) *
            Real.sin (Real.pi * y / (2 * L)) := by funext y; ring
      rw [heq] at h
      refine h.congr_deriv ?_; dsimp [ubar, φ]; ring
    have hpen_xx : HasDerivAt (fun y ↦ 2 * ε * (L - y)) (-2 * ε) x₀ := by
      have h1 : HasDerivAt (fun y : ℝ ↦ L - y) (-1) x₀ := (hasDerivAt_id x₀).const_sub L
      refine (h1.const_mul (2 * ε)).congr_deriv ?_; ring
    have hd2 : HasDerivAt (fun y ↦
        Real.exp (-2 * s₀) * (deriv (fun z ↦ u z s₀) y -
          (-(Real.pi / (2 * L)) * C₀ * Real.exp (-lam * s₀) * Real.sin (Real.pi * y / (2 * L)))) +
          2 * ε * (L - y))
        (Real.exp (-2 * s₀) * (deriv (deriv (fun z ↦ u z s₀)) x₀ -
          (-(Real.pi / (2 * L)) ^ 2 * ubar x₀ s₀)) - 2 * ε) x₀ :=
      (((huxx.sub hubar_xx).const_mul (Real.exp (-2 * s₀))).add hpen_xx).congr_deriv (by ring)
    exact hd2.deriv
  rw [hdxx_at] at hdxx_nonpos
  have hlam_eq : (Real.pi / (2 * L)) ^ 2 - 1 = lam := by dsimp [lam]; ring
  have hdiff_le : deriv (fun r ↦ u x₀ r) s₀ - (-lam * ubar x₀ s₀) - 2 * (u x₀ s₀ - ubar x₀ s₀) ≤
      deriv (deriv (fun z ↦ u z s₀)) x₀ - (-(Real.pi / (2 * L)) ^ 2 * ubar x₀ s₀) -
        (u x₀ s₀ - ubar x₀ s₀) := by
    have hpde_eq := hpde0.2.2.2
    have hu_sq : 0 ≤ u x₀ s₀ ^ 2 := sq_nonneg _
    have hubar_eq : -lam * ubar x₀ s₀ = -(Real.pi / (2 * L)) ^ 2 * ubar x₀ s₀ + ubar x₀ s₀ := by
      rw [← hlam_eq]; ring
    linarith [show u x₀ s₀ * (1 - u x₀ s₀) = u x₀ s₀ - u x₀ s₀ ^ 2 by ring]
  have hexp_pos : 0 < Real.exp (-2 * s₀) := Real.exp_pos _
  have hcomb : 0 ≤ Real.exp (-2 * s₀) * (-(u x₀ s₀ - ubar x₀ s₀)) + 2 * ε := by
    have hmul := mul_le_mul_of_nonneg_left hdiff_le hexp_pos.le
    linarith
  have hd_eq : Real.exp (-2 * s₀) * (u x₀ s₀ - ubar x₀ s₀) =
      d (x₀, s₀) + ε * ((L - x₀) ^ 2 + 3) := by dsimp [d]; ring
  have hpen_ge : 3 * ε ≤ ε * ((L - x₀) ^ 2 + 3) := by
    have hsq : 0 ≤ (L - x₀) ^ 2 := sq_nonneg _
    nlinarith
  linarith

/-- Strict positivity of the late-time fundamental-mode amplitude `U₁ > 0` for any nontrivial
nonnegative classical solution of 1D Fisher–KPP on `[0, L] × [0, ∞)` (`0 < L < π / 2`). -/
theorem fisherKPP_U1_pos {L C₀ U1 : ℝ} (hL0 : 0 < L) (hL : L < Real.pi / 2) (hC₀ : 0 ≤ C₀)
    {u : ℝ → ℝ → ℝ}
    (hu_nonneg : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, 0 ≤ u x t)
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, SatisfiesFisherKPP1D u x t)
    (hu_bc0 : ∀ t ≥ 0, deriv (fun y ↦ u y t) 0 = 0) (hu_bcL : ∀ t ≥ 0, u L t = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Ici 0))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Ici 0))
    (hbarrier : ∀ x ∈ Icc 0 L, ∀ t ≥ 0,
      u x t ≤ C₀ * Real.exp (-(Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) *
        Real.cos (Real.pi * x / (2 * L)))
    (hx_pos : ∃ x₀ ∈ Ico 0 L, 0 < u x₀ 0)
    (htend : Tendsto (fun t ↦ Real.exp ((Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) *
      ((2 / L) * ∫ x in (0 : ℝ)..L, u x t * Real.cos (Real.pi * x / (2 * L)))) atTop (𝓝 U1)) :
    0 < U1 := by
  set lam : ℝ := Real.pi ^ 2 / (4 * L ^ 2) - 1
  have hlam : 0 < lam := by dsimp [lam]; rw [sub_pos, one_lt_div (by positivity)]; nlinarith
  set φ : ℝ → ℝ := fun x ↦ Real.cos (Real.pi * x / (2 * L))
  have hφ_cont : Continuous φ :=
    Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const (2 * L))
  have hφ_nonneg : ∀ x ∈ Icc 0 L, 0 ≤ φ x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.2 with hx_eq | hxlt
    · have harg : Real.pi * L / (2 * L) = Real.pi / 2 := by field_simp [hL0.ne']
      dsimp [φ]; rw [hx_eq, harg, Real.cos_pi_div_two]
    · exact (cos_pi_div_two_L_pos hL0 ⟨hx.1, hxlt⟩).le
  set a₀ : ℝ → ℝ := fun t ↦ (2 / L) * ∫ x in (0 : ℝ)..L, u x t * φ x
  set w : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * a₀ t
  have ha0_pos : 0 < a₀ 0 := by
    rcases hx_pos with ⟨x₀, hx₀, hux₀⟩
    have hu0_slice : ContinuousOn (fun x ↦ u x 0) (Icc 0 L) :=
      hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, le_rfl⟩
    have hprod_cont : ContinuousOn (fun x ↦ u x 0 * φ x) (Icc 0 L) :=
      hu0_slice.mul hφ_cont.continuousOn
    have hprod_nonneg : ∀ x ∈ Icc 0 L, 0 ≤ u x 0 * φ x := fun x hx ↦
      mul_nonneg (hu_nonneg x hx 0 le_rfl) (hφ_nonneg x hx)
    have hprod_pos : 0 < u x₀ 0 * φ x₀ := mul_pos hux₀ (cos_pi_div_two_L_pos hL0 hx₀)
    have hint_pos : 0 < ∫ x in (0 : ℝ)..L, u x 0 * φ x :=
      intervalIntegral.integral_pos hL0 hprod_cont
        (fun x hx ↦ hprod_nonneg x (Ioc_subset_Icc_self hx))
        ⟨x₀, Ico_subset_Icc_self hx₀, hprod_pos⟩
    dsimp [a₀]; positivity
  have hw_cont : ContinuousOn w (Ici 0) := by
    intro t ht
    have hF_T : ContinuousOn (Function.uncurry fun x s ↦ u x s * φ x) (Icc 0 L ×ˢ Icc 0 (t + 1)) :=
      (hu_cont.mono (prod_mono_right Icc_subset_Ici_self)).mul
        (hφ_cont.comp continuous_fst).continuousOn
    have ha_c : ContinuousOn a₀ (Icc 0 (t + 1)) :=
      continuousOn_const.mul (intervalIntegral.continuousOn_integral_of_continuousOn hF_T
        continuousOn_const continuousOn_const (fun _ _ ↦ left_mem_Icc.mpr hL0.le)
        (fun _ _ ↦ right_mem_Icc.mpr hL0.le))
    have hexp_c : ContinuousOn (fun s : ℝ ↦ Real.exp (lam * s)) (Icc 0 (t + 1)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hw_icc : ContinuousOn w (Icc 0 (t + 1)) := hexp_c.mul ha_c
    have hnhds : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici 0] t :=
      mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, by simp, fun r hr ↦ ⟨hr.2, hr.1.le⟩⟩
    exact (hw_icc t ⟨ht, by linarith⟩).mono_left (nhdsWithin_le_iff.mpr hnhds)
  have hw_deriv : ∀ s > 0, HasDerivAt w
      (-Real.exp (lam * s) * ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * φ x)) s := by
    intro s hs; set T : ℝ := s + 1
    have hut_eq : ∀ x ∈ Icc 0 L, ∀ r ∈ Icc 0 T,
        deriv (fun q ↦ u x q) r = deriv (deriv (fun y ↦ u y r)) x + u x r * (1 - u x r) :=
      fun x hx r hr ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp (hu_pde x hx r hr.1)).2.2.2
    have hF_T : ContinuousOn (Function.uncurry fun x r ↦ u x r * φ x) (Icc 0 L ×ˢ Icc 0 T) :=
      (hu_cont.mono (prod_mono_right Icc_subset_Ici_self)).mul
        (hφ_cont.comp continuous_fst).continuousOn
    have hut_T : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun q ↦ u p.1 q) p.2)
        (Icc 0 L ×ˢ Icc 0 T) :=
      ((huxx_cont.mono (prod_mono_right Icc_subset_Ici_self)).add
        ((hu_cont.mono (prod_mono_right Icc_subset_Ici_self)).mul
          (continuousOn_const.sub (hu_cont.mono (prod_mono_right Icc_subset_Ici_self))))).congr
        fun p hp ↦ hut_eq p.1 hp.1 p.2 hp.2
    have hFt_T : ContinuousOn (Function.uncurry fun x r ↦ deriv (fun q ↦ u x q) r * φ x)
        (Icc 0 L ×ˢ Icc 0 T) :=
      hut_T.mul (hφ_cont.comp continuous_fst).continuousOn
    have ha_diff : HasDerivAt a₀
        ((2 / L) * ∫ x in (0 : ℝ)..L, deriv (fun q ↦ u x q) s * φ x) s := by
      have hdw := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn hF_T hFt_T
        (fun x hx r hr ↦ ((((satisfiesFisherKPP1D_iff _ _ _).mp
          (hu_pde x hx r hr.1)).1.hasDerivAt).mul_const (φ x)).hasDerivWithinAt)
        ⟨hs.le, by linarith⟩
        (Eventually.of_forall fun _ ↦ left_mem_Icc.mpr hL0.le)
        (Eventually.of_forall fun _ ↦ right_mem_Icc.mpr hL0.le)
        (hasDerivWithinAt_const s (Icc 0 T) 0) (hasDerivWithinAt_const s (Icc 0 T) L)
      have hd : HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..L, u x t * φ x)
          (∫ x in (0 : ℝ)..L, deriv (fun q ↦ u x q) s * φ x) s :=
        (hdw.congr_deriv (by simp only [mul_zero, sub_self, zero_add])).hasDerivAt
          (Icc_mem_nhds hs (by linarith))
      simpa [a₀] using hd.const_mul (2 / L)
    have hs_ici : s ∈ Ici (0 : ℝ) := hs.le
    have hu_slice := intervalIntegral.continuousOn_slice_left hu_cont hs_ici
    have hux_slice := intervalIntegral.continuousOn_slice_left
      (F := fun x r ↦ deriv (fun y ↦ u y r) x) hux_cont hs_ici
    have huxx_slice := intervalIntegral.continuousOn_slice_left
      (F := fun x r ↦ deriv (deriv (fun y ↦ u y r)) x) huxx_cont hs_ici
    have hibp1 : ∫ x in (0 : ℝ)..L, deriv (deriv (fun y ↦ u y s)) x * φ x =
        -∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y s) x *
          (-(Real.pi / (2 * L)) * Real.sin (Real.pi * x / (2 * L))) := by
      have hbc_L : φ L = 0 := by
        dsimp [φ]; rw [show Real.pi * L / (2 * L) = Real.pi / 2 by field_simp [hL0.ne'],
          Real.cos_pi_div_two]
      have hcont_sin : ContinuousOn
          (fun x ↦ -(Real.pi / (2 * L)) * Real.sin (Real.pi * x / (2 * L))) (Icc 0 L) :=
        (continuous_const.mul (Real.continuous_sin.comp
          ((continuous_const.mul continuous_id).div_const (2 * L)))).continuousOn
      have hibp := ibp_zero_right_local hL0.le hux_slice hφ_cont.continuousOn
        (fun x hx ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp
          (hu_pde x (Ioo_subset_Icc_self hx) s hs_ici)).2.2.1.hasDerivAt)
        (fun x _ ↦ hasDerivAt_cos_pi_div_two_L L x)
        huxx_slice hcont_sin
        (by rw [hu_bc0 s hs_ici, zero_mul]) (by rw [hbc_L, mul_zero])
      have hcomm : ∫ x in (0 : ℝ)..L, deriv (deriv (fun y ↦ u y s)) x * φ x =
          ∫ x in (0 : ℝ)..L, φ x * deriv (deriv (fun y ↦ u y s)) x :=
        intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
      linarith
    have hibp2 : ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y s) x *
        (-(Real.pi / (2 * L)) * Real.sin (Real.pi * x / (2 * L))) =
        (Real.pi / (2 * L)) ^ 2 * ∫ x in (0 : ℝ)..L, u x s * φ x := by
      have hcont_sin : ContinuousOn
          (fun x ↦ -(Real.pi / (2 * L)) * Real.sin (Real.pi * x / (2 * L))) (Icc 0 L) :=
        (continuous_const.mul (Real.continuous_sin.comp
          ((continuous_const.mul continuous_id).div_const (2 * L)))).continuousOn
      have hcont_dd : ContinuousOn (fun x ↦ -(Real.pi / (2 * L)) ^ 2 * φ x) (Icc 0 L) :=
        (continuous_const.mul hφ_cont).continuousOn
      have hibp := ibp_zero_right_local hL0.le hu_slice hcont_sin
        (fun x hx ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp
          (hu_pde x (Ioo_subset_Icc_self hx) s hs_ici)).2.1.hasDerivAt)
        (fun x _ ↦ hasDerivAt_sin_pi_div_two_L L x)
        hux_slice hcont_dd
        (by simp) (by rw [hu_bcL s hs_ici, zero_mul])
      have hrhs : ∫ x in (0 : ℝ)..L, u x s * (-(Real.pi / (2 * L)) ^ 2 * φ x) =
          -(Real.pi / (2 * L)) ^ 2 * ∫ x in (0 : ℝ)..L, u x s * φ x := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ by ring
      rw [hrhs] at hibp; linarith
    have hibp_tot : ∫ x in (0 : ℝ)..L, deriv (deriv (fun y ↦ u y s)) x * φ x =
        -(Real.pi / (2 * L)) ^ 2 * ∫ x in (0 : ℝ)..L, u x s * φ x := by
      rw [hibp1, hibp2]; ring
    have hsplit : ∫ x in (0 : ℝ)..L, deriv (fun q ↦ u x q) s * φ x =
        -lam * (∫ x in (0 : ℝ)..L, u x s * φ x) - ∫ x in (0 : ℝ)..L, u x s ^ 2 * φ x := by
      have hi1 :=
        (huxx_slice.mul hφ_cont.continuousOn).intervalIntegrable_of_Icc (μ := volume) hL0.le
      have hi2 := (hu_slice.mul hφ_cont.continuousOn).intervalIntegrable_of_Icc (μ := volume) hL0.le
      have hi3 := ((hu_slice.pow 2).mul hφ_cont.continuousOn).intervalIntegrable_of_Icc
        (μ := volume) hL0.le
      have hcongr : ∫ x in (0 : ℝ)..L, deriv (fun q ↦ u x q) s * φ x =
          ∫ x in (0 : ℝ)..L, (deriv (deriv (fun y ↦ u y s)) x * φ x + u x s * φ x -
            u x s ^ 2 * φ x) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le hL0.le] at hx; rw [hut_eq x hx s ⟨hs.le, by linarith⟩]; ring
      have hsub := intervalIntegral.integral_sub (hi1.add hi2) hi3
      have hadd := intervalIntegral.integral_add hi1 hi2
      dsimp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, Pi.mul_apply] at hsub hadd
      rw [hcongr, hsub, hadd, hibp_tot]
      have hlam_eq : (Real.pi / (2 * L)) ^ 2 - 1 = lam := by dsimp [lam]; ring
      rw [← hlam_eq]; ring
    have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (lam * r)) (lam * Real.exp (lam * s)) s :=
      (((hasDerivAt_id s).const_mul lam).exp).congr_deriv (by simp [id]; ring)
    refine (hexp_d.mul ha_diff).congr_deriv ?_
    dsimp [a₀]; rw [hsplit]; ring
  let g : ℝ → ℝ := fun s ↦ Real.exp (-(C₀ / lam) * Real.exp (-lam * s)) * w s
  have hg_cont : ContinuousOn g (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn).mul hw_cont
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg_cont
      (f' := fun s ↦ C₀ * Real.exp (-lam * s) * Real.exp (-(C₀ / lam) * Real.exp (-lam * s)) * w s +
        Real.exp (-(C₀ / lam) * Real.exp (-lam * s)) *
          (-Real.exp (lam * s) * ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * φ x))) ?_ ?_
    · intro s hs; rw [interior_Ici] at hs
      have h1 : HasDerivAt (fun r : ℝ ↦ -(C₀ / lam) * Real.exp (-lam * r))
          (C₀ * Real.exp (-lam * s)) s := by
        have h := (((hasDerivAt_id s).const_mul (-lam)).exp).const_mul (-(C₀ / lam))
        refine h.congr_deriv ?_; dsimp; field_simp [hlam.ne']
      exact ((h1.exp.mul (hw_deriv s hs)).congr_deriv (by ring)).hasDerivWithinAt
    · intro s hs; rw [interior_Ici] at hs
      have hu_slice := intervalIntegral.continuousOn_slice_left hu_cont hs.le
      have hint_le : ∫ x in (0 : ℝ)..L, u x s ^ 2 * φ x ≤
          C₀ * Real.exp (-lam * s) * ∫ x in (0 : ℝ)..L, u x s * φ x := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hL0.le
          (((hu_slice.pow 2).mul hφ_cont.continuousOn).intervalIntegrable_of_Icc hL0.le)
          (((hu_slice.mul hφ_cont.continuousOn).const_mul _).intervalIntegrable_of_Icc hL0.le)
          fun x hx ↦ ?_
        have hub := hbarrier x hx s hs.le
        have hu_nn := hu_nonneg x hx s hs.le
        have hφ_nn := hφ_nonneg x hx
        have hcos1 : φ x ≤ 1 := Real.cos_le_one _
        calc u x s ^ 2 * φ x = u x s * (u x s * φ x) := by ring
          _ ≤ (C₀ * Real.exp (-lam * s) * φ x) * (u x s * φ x) :=
              mul_le_mul_of_nonneg_right hub (mul_nonneg hu_nn hφ_nn)
          _ ≤ (C₀ * Real.exp (-lam * s) * 1) * (u x s * φ x) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcos1 (mul_nonneg hC₀ (Real.exp_pos _).le))
                (mul_nonneg hu_nn hφ_nn)
          _ = C₀ * Real.exp (-lam * s) * (u x s * φ x) := by ring
      have hw_ineq : C₀ * Real.exp (-lam * s) * w s -
          Real.exp (lam * s) * ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * φ x) ≥ 0 := by
        dsimp [w, a₀]
        have hpos : 0 ≤ Real.exp (lam * s) * (2 / L) := by positivity
        have := mul_le_mul_of_nonneg_left hint_le hpos
        linarith [show Real.exp (lam * s) * (2 / L) *
            (C₀ * Real.exp (-lam * s) * ∫ x in (0 : ℝ)..L, u x s * φ x) =
            C₀ * Real.exp (-lam * s) * (Real.exp (lam * s) *
              ((2 / L) * ∫ x in (0 : ℝ)..L, u x s * φ x)) by ring]
      have hexp_pos : 0 < Real.exp (-(C₀ / lam) * Real.exp (-lam * s)) := Real.exp_pos _
      calc 0 ≤ Real.exp (-(C₀ / lam) * Real.exp (-lam * s)) *
            (C₀ * Real.exp (-lam * s) * w s -
              Real.exp (lam * s) * ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * φ x)) :=
            mul_nonneg hexp_pos.le hw_ineq
        _ = C₀ * Real.exp (-lam * s) * Real.exp (-(C₀ / lam) * Real.exp (-lam * s)) * w s +
              Real.exp (-(C₀ / lam) * Real.exp (-lam * s)) *
                (-Real.exp (lam * s) * ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * φ x)) := by
            ring
  have hw_lb : ∀ t ≥ 0, Real.exp (-(C₀ / lam)) * a₀ 0 ≤ w t := fun t ht ↦ by
    have h0t := hg_mono (mem_Ici.mpr le_rfl) ht ht
    dsimp [g] at h0t
    have hw0 : w 0 = a₀ 0 := by simp [w]
    rw [mul_zero, Real.exp_zero, mul_one, hw0] at h0t
    have hexp_le : Real.exp (-(C₀ / lam) * Real.exp (-lam * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg hC₀ hlam.le)) (Real.exp_pos _).le)
    have hw_nn : 0 ≤ w t := mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hL0.le fun x hx ↦
        mul_nonneg (hu_nonneg x hx t ht) (hφ_nonneg x hx)))
    calc Real.exp (-(C₀ / lam)) * a₀ 0 ≤ Real.exp (-(C₀ / lam) * Real.exp (-lam * t)) * w t := h0t
      _ ≤ 1 * w t := mul_le_mul_of_nonneg_right hexp_le hw_nn
      _ = w t := one_mul _
  have hlb_pos : 0 < Real.exp (-(C₀ / lam)) * a₀ 0 := mul_pos (Real.exp_pos _) ha0_pos
  have hle_U1 : Real.exp (-(C₀ / lam)) * a₀ 0 ≤ U1 :=
    ge_of_tendsto htend ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hw_lb t ht)
  exact lt_of_lt_of_le hlb_pos hle_U1

/-! ### 3. Boundary `u_xx(L, s) = 0`, linear `H¹` decay, and general linear late-time asymptotic -/

/-- If `f` vanishes on `Ici 0` and is differentiable at `s ≥ 0`, then `deriv f s = 0`. -/
theorem deriv_eq_zero_of_eq_zero_Ici {f : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hf : ∀ r ≥ 0, f r = 0) (hd : DifferentiableAt ℝ f s) : deriv f s = 0 := by
  have hwithin : HasDerivWithinAt f 0 (Ici 0) s :=
    (hasDerivWithinAt_const s (Ici 0) (0 : ℝ)).congr (fun r hr ↦ hf r hr) (hf s hs)
  simpa using congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1)
    ((uniqueDiffOn_Ici 0 s hs).eq hd.hasDerivAt.hasDerivWithinAt hwithin)

/-- If `0 < t`, `f` vanishes on `Icc 0 t`, and is differentiable at `s ∈ Icc 0 t`, then
`deriv f s = 0`. -/
theorem deriv_eq_zero_of_eq_zero_Icc {f : ℝ → ℝ} {t s : ℝ} (ht : 0 < t) (hs : s ∈ Icc 0 t)
    (hf : ∀ r ∈ Icc 0 t, f r = 0) (hd : DifferentiableAt ℝ f s) : deriv f s = 0 := by
  have hwithin : HasDerivWithinAt f 0 (Icc 0 t) s :=
    (hasDerivWithinAt_const s (Icc 0 t) (0 : ℝ)).congr (fun r hr ↦ hf r hr) (hf s hs)
  simpa using congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1)
    ((uniqueDiffOn_Icc ht s hs).eq hd.hasDerivAt.hasDerivWithinAt hwithin)

/-- At `x = L`, `u_xx(L, s) = 0` for any solution of `SatisfiesLinearGrowth1D` with `u(L, ·) = 0`
on `Icc 0 t` (`t > 0`). -/
theorem linear_uxx_right_eq_zero_Icc {L t s : ℝ} (ht : 0 < t) (hs : s ∈ Icc 0 t)
    {u : ℝ → ℝ → ℝ} (hu_pde : SatisfiesLinearGrowth1D u L s)
    (hu_bcL : ∀ r ∈ Icc 0 t, u L r = 0) :
    deriv (deriv (fun y ↦ u y s)) L = 0 := by
  have hpde := (satisfiesLinearGrowth1D_iff _ _ _).mp hu_pde
  have hdt := deriv_eq_zero_of_eq_zero_Icc ht hs hu_bcL hpde.1
  have hut := hpde.2.2.2
  rw [hdt, hu_bcL s hs, add_zero] at hut
  exact hut.symm

/-- At `x = L`, `u_xx(L, s) = 0` for any solution of `SatisfiesLinearGrowth1D` with `u(L, ·) = 0`
on `Ici 0`. -/
theorem linear_uxx_right_eq_zero_Ici {L s : ℝ} (hs : 0 ≤ s) {u : ℝ → ℝ → ℝ}
    (hu_pde : SatisfiesLinearGrowth1D u L s) (hu_bcL : ∀ r ≥ 0, u L r = 0) :
    deriv (deriv (fun y ↦ u y s)) L = 0 := by
  have hpde := (satisfiesLinearGrowth1D_iff _ _ _).mp hu_pde
  have hdt := deriv_eq_zero_of_eq_zero_Ici hs hu_bcL hpde.1
  have hut := hpde.2.2.2
  rw [hdt, hu_bcL s hs, add_zero] at hut
  exact hut.symm

/-- At `x = L`, `u_xx(L, s) = 0` for any solution of `SatisfiesFisherKPP1D` with `u(L, ·) = 0`
on `Ici 0`. -/
theorem fisherKPP_uxx_right_eq_zero_Ici {L s : ℝ} (hs : 0 ≤ s) {u : ℝ → ℝ → ℝ}
    (hu_pde : SatisfiesFisherKPP1D u L s) (hu_bcL : ∀ r ≥ 0, u L r = 0) :
    deriv (deriv (fun y ↦ u y s)) L = 0 := by
  have hpde := (satisfiesFisherKPP1D_iff _ _ _).mp hu_pde
  have hdt := deriv_eq_zero_of_eq_zero_Ici hs hu_bcL hpde.1
  have hut := hpde.2.2.2
  rw [hdt, hu_bcL s hs, zero_mul, add_zero] at hut
  exact hut.symm

private def eigenFreqH (L : ℝ) (n : ℕ) : ℝ := (2 * (n : ℝ) + 1) * Real.pi / (2 * L)

private theorem eigenFreqH_mul_eq (L : ℝ) (n : ℕ) (x : ℝ) :
    eigenFreqH L n * x = (2 * (n : ℝ) + 1) * Real.pi * x / (2 * L) := by
  dsimp [eigenFreqH]; ring

private theorem cos_eigenFreqH_right {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    Real.cos (eigenFreqH L n * L) = 0 := by
  have heq : eigenFreqH L n * L = Real.pi / 2 + (n : ℝ) * Real.pi := by
    dsimp [eigenFreqH]; field_simp [hL]; ring
  rw [heq, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two]
  simp

private theorem hasDerivAt_cos_eigenFreqH (L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cos (eigenFreqH L n * y))
      (-eigenFreqH L n * Real.sin (eigenFreqH L n * x)) x :=
  (((hasDerivAt_id x).const_mul (eigenFreqH L n)).congr_deriv (mul_one _)).cos.congr_deriv
    (by dsimp; ring)

private theorem hasDerivAt_sin_eigenFreqH (L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -eigenFreqH L n * Real.sin (eigenFreqH L n * y))
      (-(eigenFreqH L n) ^ 2 * Real.cos (eigenFreqH L n * x)) x :=
  ((((((hasDerivAt_id x).const_mul (eigenFreqH L n)).congr_deriv (mul_one _)).sin).const_mul
    (-eigenFreqH L n))).congr_deriv (by dsimp; ring)

private theorem ibp_second_deriv_cos_eigenFreqH {L : ℝ} (hL : 0 < L) (n : ℕ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 L)) (hv' : ContinuousOn (deriv v) (Icc 0 L))
    (hv'' : ContinuousOn (deriv (deriv v)) (Icc 0 L))
    (hd1 : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ v x)
    (hd2 : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (deriv v) x)
    (hbc0 : deriv v 0 = 0) (hbcL : v L = 0) :
    ∫ x in (0 : ℝ)..L, deriv (deriv v) x * Real.cos (eigenFreqH L n * x) =
      -(eigenFreqH L n) ^ 2 * ∫ x in (0 : ℝ)..L, v x * Real.cos (eigenFreqH L n * x) := by
  set k : ℝ := eigenFreqH L n
  set φ : ℝ → ℝ := fun x ↦ Real.cos (k * x)
  have hφ_cont : Continuous φ := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin_cont : Continuous (fun x ↦ -k * Real.sin (k * x)) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hibp1 := ibp_zero_right_local hL.le hv' hφ_cont.continuousOn
    (fun x hx ↦ (hd2 x hx).hasDerivAt) (fun x _ ↦ hasDerivAt_cos_eigenFreqH L n x)
    hv'' hsin_cont.continuousOn (by rw [hbc0, zero_mul])
    (by dsimp [φ, k]; rw [cos_eigenFreqH_right hL.ne', mul_zero])
  have hibp2 := ibp_zero_right_local hL.le hv hsin_cont.continuousOn
    (fun x hx ↦ (hd1 x hx).hasDerivAt) (fun x _ ↦ hasDerivAt_sin_eigenFreqH L n x)
    hv' (continuous_const.mul hφ_cont).continuousOn (by simp) (by rw [hbcL, zero_mul])
  have hcomm : ∫ x in (0 : ℝ)..L, deriv (deriv v) x * φ x =
      ∫ x in (0 : ℝ)..L, φ x * deriv (deriv v) x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hrhs : ∫ x in (0 : ℝ)..L, v x * (-(k ^ 2) * φ x) =
      -(k ^ 2) * ∫ x in (0 : ℝ)..L, v x * φ x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hrhs] at hibp2
  linarith

private theorem linear_modal_ode_helper {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) {u : ℝ → ℝ → ℝ}
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 t, SatisfiesLinearGrowth1D u x s)
    (hu_bc0 : ∀ s ∈ Icc 0 t, deriv (fun y ↦ u y s) 0 = 0)
    (hu_bcL : ∀ s ∈ Icc 0 t, u L s = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Icc 0 t))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Icc 0 t))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Icc 0 t))
    (n : ℕ) :
    (2 / L) * ∫ x in (0 : ℝ)..L, u x t * Real.cos (eigenFreqH L n * x) =
      Real.exp ((1 - eigenFreqH L n ^ 2) * t) *
        ((2 / L) * ∫ x in (0 : ℝ)..L, u x 0 * Real.cos (eigenFreqH L n * x)) := by
  rcases eq_or_lt_of_le ht with rfl | _
  · simp
  set k : ℝ := eigenFreqH L n
  set φ : ℝ → ℝ := fun x ↦ Real.cos (k * x)
  have hφ_cont : Continuous φ := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  let a : ℝ → ℝ := fun s ↦ (2 / L) * ∫ x in (0 : ℝ)..L, u x s * φ x
  let g : ℝ → ℝ := fun s ↦ Real.exp (-(1 - k ^ 2) * s) * a s
  have hut_eq : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 t,
      deriv (fun r ↦ u x r) s = deriv (deriv (fun y ↦ u y s)) x + u x s := fun x hx s hs ↦
    ((satisfiesLinearGrowth1D_iff _ _ _).mp (hu_pde x hx s hs)).2.2.2
  have ha_cont : ContinuousOn a (Icc 0 t) :=
    continuousOn_const.mul (intervalIntegral.continuousOn_integral_of_continuousOn
      (hu_cont.mul (hφ_cont.comp continuous_fst).continuousOn) continuousOn_const
      continuousOn_const (fun _ _ ↦ left_mem_Icc.mpr hL.le)
      (fun _ _ ↦ right_mem_Icc.mpr hL.le))
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ha_cont
  have hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ u p.1 r) p.2) (Icc 0 L ×ˢ Icc 0 t) :=
    (huxx_cont.add hu_cont).congr fun p hp ↦ hut_eq p.1 hp.1 p.2 hp.2
  have ha_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt a ((1 - k ^ 2) * a s) s := by
    intro s hs
    have hs_mem := Ioo_subset_Icc_self hs
    have hF_cont : ContinuousOn (Function.uncurry (fun x r ↦ u x r * φ x)) (Icc 0 L ×ˢ Icc 0 t) :=
      hu_cont.mul (hφ_cont.comp continuous_fst).continuousOn
    have hF'_cont : ContinuousOn (Function.uncurry (fun x r ↦ deriv (fun q ↦ u x q) r * φ x))
        (Icc 0 L ×ˢ Icc 0 t) :=
      hut_cont.mul (hφ_cont.comp continuous_fst).continuousOn
    have hdw := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn
      hF_cont hF'_cont
      (fun x hx r hr ↦ ((((satisfiesLinearGrowth1D_iff _ _ _).mp
        (hu_pde x hx r hr)).1.hasDerivAt).mul_const (φ x)).hasDerivWithinAt)
      hs_mem (Eventually.of_forall fun _ ↦ left_mem_Icc.mpr hL.le)
      (Eventually.of_forall fun _ ↦ right_mem_Icc.mpr hL.le)
      (hasDerivWithinAt_const s (Icc 0 t) 0) (hasDerivWithinAt_const s (Icc 0 t) L)
    have hd_int : HasDerivAt (fun r ↦ ∫ x in (0 : ℝ)..L, u x r * φ x)
        (∫ x in (0 : ℝ)..L, deriv (fun q ↦ u x q) s * φ x) s :=
      (hdw.congr_deriv (by simp only [mul_zero, sub_self, zero_add])).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)
    have hu_slice := intervalIntegral.continuousOn_slice_left hu_cont hs_mem
    have hux_slice := intervalIntegral.continuousOn_slice_left
      (F := fun x r ↦ deriv (fun y ↦ u y r) x) hux_cont hs_mem
    have huxx_slice := intervalIntegral.continuousOn_slice_left
      (F := fun x r ↦ deriv (deriv (fun y ↦ u y r)) x) huxx_cont hs_mem
    have hibp := ibp_second_deriv_cos_eigenFreqH hL n hu_slice hux_slice huxx_slice
      (fun x hx ↦ ((satisfiesLinearGrowth1D_iff _ _ _).mp
        (hu_pde x (Ioo_subset_Icc_self hx) s hs_mem)).2.1)
      (fun x hx ↦ ((satisfiesLinearGrowth1D_iff _ _ _).mp
        (hu_pde x (Ioo_subset_Icc_self hx) s hs_mem)).2.2.1)
      (hu_bc0 s hs_mem) (hu_bcL s hs_mem)
    have hi1 : IntervalIntegrable (fun x ↦ deriv (deriv (fun y ↦ u y s)) x * φ x) volume 0 L :=
      ((huxx_slice.mul hφ_cont.continuousOn).mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
    have hi2 : IntervalIntegrable (fun x ↦ u x s * φ x) volume 0 L :=
      ((hu_slice.mul hφ_cont.continuousOn).mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
    have hcongr : ∫ x in (0 : ℝ)..L, deriv (fun q ↦ u x q) s * φ x =
        ∫ x in (0 : ℝ)..L, (deriv (deriv (fun y ↦ u y s)) x * φ x + u x s * φ x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hL.le] at hx; rw [hut_eq x hx s hs_mem]; ring
    have hsplit : ∫ x in (0 : ℝ)..L, deriv (fun q ↦ u x q) s * φ x =
        (1 - k ^ 2) * ∫ x in (0 : ℝ)..L, u x s * φ x := by
      rw [hcongr, intervalIntegral.integral_add hi1 hi2]; dsimp [φ, k] at hibp ⊢; linarith
    refine (hd_int.const_mul (2 / L)).congr_deriv ?_
    dsimp [a]; rw [hsplit]; ring
  have hgt : g t = g 0 := by
    have hgd : ∀ r ∈ Ioo 0 t, HasDerivAt g 0 r := fun r hr ↦ by
      have h1 : HasDerivAt (fun q : ℝ ↦ Real.exp (-(1 - k ^ 2) * q))
          (-(1 - k ^ 2) * Real.exp (-(1 - k ^ 2) * r)) r :=
        (((hasDerivAt_id r).const_mul (-(1 - k ^ 2))).exp).congr_deriv (by dsimp; ring)
      exact (h1.mul (ha_deriv r hr)).congr_deriv (by ring)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hgd
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hint
    linarith
  dsimp [g] at hgt
  simp only [mul_zero, Real.exp_zero, one_mul] at hgt
  calc a t = Real.exp ((1 - k ^ 2) * t) * g t := by
        dsimp [g]; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ = Real.exp ((1 - k ^ 2) * t) * a 0 := by dsimp [g]; rw [hgt]

/-- Subcritical exponential `H¹` decay (`0 < L < π / 2`) for general classical solutions of
`u_t = u_xx + u` with `u_x(0, s) = 0` and `u(L, s) = 0`. -/
theorem linear_h1_decay_helper {L t : ℝ} (hL0 : 0 < L) (hL : L < Real.pi / 2) (ht : 0 ≤ t)
    {u : ℝ → ℝ → ℝ}
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 t, SatisfiesLinearGrowth1D u x s)
    (hu_bc0 : ∀ s ∈ Icc 0 t, deriv (fun y ↦ u y s) 0 = 0) (hu_bcL : ∀ s ∈ Icc 0 t, u L s = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Icc 0 t))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Icc 0 t))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Icc 0 t)) :
    0 < Real.pi ^ 2 / (4 * L ^ 2) - 1 ∧
    ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y t) x ^ 2 ≤
      Real.exp (-2 * (Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) *
        ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y 0) x ^ 2 := by
  set lam : ℝ := Real.pi ^ 2 / (4 * L ^ 2) - 1
  have hlam : 0 < lam := by dsimp [lam]; rw [sub_pos, one_lt_div (by positivity)]; nlinarith
  refine ⟨hlam, ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  have huxx0 : deriv (deriv (fun y ↦ u y 0)) L = 0 :=
    linear_uxx_right_eq_zero_Icc ht_pos (left_mem_Icc.mpr ht)
      (hu_pde L (right_mem_Icc.mpr hL0.le) 0 (left_mem_Icc.mpr ht)) hu_bcL
  have huxxt : deriv (deriv (fun y ↦ u y t)) L = 0 :=
    linear_uxx_right_eq_zero_Icc ht_pos (right_mem_Icc.mpr ht)
      (hu_pde L (right_mem_Icc.mpr hL0.le) t (right_mem_Icc.mpr ht)) hu_bcL
  have hpar0 := (fourierCosine_hasSum_and_parseval hL0
    (intervalIntegral.continuousOn_slice_left (F := fun x s ↦ deriv (deriv (fun y ↦ u y s)) x)
      huxx_cont (left_mem_Icc.mpr ht))
    (fun x hx ↦ ((satisfiesLinearGrowth1D_iff _ _ _).mp
      (hu_pde x hx 0 (left_mem_Icc.mpr ht))).2.1)
    (fun x hx ↦ ((satisfiesLinearGrowth1D_iff _ _ _).mp
      (hu_pde x hx 0 (left_mem_Icc.mpr ht))).2.2.1)
    (hu_bc0 0 (left_mem_Icc.mpr ht)) (hu_bcL 0 (left_mem_Icc.mpr ht)) huxx0).2
  have hpart := (fourierCosine_hasSum_and_parseval hL0
    (intervalIntegral.continuousOn_slice_left (F := fun x s ↦ deriv (deriv (fun y ↦ u y s)) x)
      huxx_cont (right_mem_Icc.mpr ht))
    (fun x hx ↦ ((satisfiesLinearGrowth1D_iff _ _ _).mp
      (hu_pde x hx t (right_mem_Icc.mpr ht))).2.1)
    (fun x hx ↦ ((satisfiesLinearGrowth1D_iff _ _ _).mp
      (hu_pde x hx t (right_mem_Icc.mpr ht))).2.2.1)
    (hu_bc0 t (right_mem_Icc.mpr ht)) (hu_bcL t (right_mem_Icc.mpr ht)) huxxt).2
  set a0 : ℕ → ℝ := fun n ↦ (2 / L) * ∫ x in (0 : ℝ)..L, u x 0 * Real.cos (eigenFreqH L n * x)
  set at_ : ℕ → ℝ := fun n ↦ (2 / L) * ∫ x in (0 : ℝ)..L, u x t * Real.cos (eigenFreqH L n * x)
  have hmode : ∀ n : ℕ, at_ n = Real.exp ((1 - eigenFreqH L n ^ 2) * t) * a0 n := fun n ↦
    linear_modal_ode_helper hL0 ht hu_pde hu_bc0 hu_bcL hu_cont hux_cont huxx_cont n
  have hterm_le : ∀ n : ℕ,
      ((2 * (n : ℝ) + 1) * Real.pi / (2 * L)) ^ 2 * at_ n ^ 2 ≤
        Real.exp (-2 * lam * t) *
          (((2 * (n : ℝ) + 1) * Real.pi / (2 * L)) ^ 2 * a0 n ^ 2) := by
    intro n
    have hfreq_ge : eigenFreqH L 0 ≤ eigenFreqH L n := by
      dsimp [eigenFreqH]
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le) (by positivity)
      simp only [Nat.cast_zero, mul_zero, zero_add]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlam_le : lam ≤ eigenFreqH L n ^ 2 - 1 := by
      have h0 : eigenFreqH L 0 ^ 2 - 1 = lam := by
        dsimp [eigenFreqH, lam]; field_simp [hL0.ne']; ring
      rw [← h0]
      nlinarith [show 0 ≤ eigenFreqH L 0 by dsimp [eigenFreqH]; positivity]
    have hexp_le : Real.exp ((1 - eigenFreqH L n ^ 2) * t) ^ 2 ≤ Real.exp (-2 * lam * t) := by
      rw [← Real.exp_nat_mul]
      push_cast
      exact Real.exp_le_exp.mpr (by nlinarith)
    rw [hmode n, mul_pow]
    calc ((2 * (n : ℝ) + 1) * Real.pi / (2 * L)) ^ 2 *
          (Real.exp ((1 - eigenFreqH L n ^ 2) * t) ^ 2 * a0 n ^ 2)
        = Real.exp ((1 - eigenFreqH L n ^ 2) * t) ^ 2 *
            (((2 * (n : ℝ) + 1) * Real.pi / (2 * L)) ^ 2 * a0 n ^ 2) := by ring
      _ ≤ Real.exp (-2 * lam * t) *
            (((2 * (n : ℝ) + 1) * Real.pi / (2 * L)) ^ 2 * a0 n ^ 2) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
  have hpar0_mul : HasSum
      (fun n : ℕ ↦ Real.exp (-2 * lam * t) *
        (((2 * (n : ℝ) + 1) * Real.pi / (2 * L)) ^ 2 * a0 n ^ 2))
      (Real.exp (-2 * lam * t) * ((2 / L) * ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y 0) x ^ 2)) :=
    (hpar0.mul_left (Real.exp (-2 * lam * t))).congr_fun fun n ↦ by
      dsimp [a0]; simp_rw [eigenFreqH_mul_eq]
  have hpart' : HasSum
      (fun n : ℕ ↦ ((2 * (n : ℝ) + 1) * Real.pi / (2 * L)) ^ 2 * at_ n ^ 2)
      ((2 / L) * ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y t) x ^ 2) :=
    hpart.congr_fun fun n ↦ by dsimp [at_]; simp_rw [eigenFreqH_mul_eq]
  have hineq := hasSum_le hterm_le hpart' hpar0_mul
  have h2L : 0 < 2 / L := by positivity
  calc ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y t) x ^ 2
      = (2 / L)⁻¹ * ((2 / L) * ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y t) x ^ 2) := by
        field_simp [hL0.ne']
    _ ≤ (2 / L)⁻¹ * (Real.exp (-2 * lam * t) *
          ((2 / L) * ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y 0) x ^ 2)) :=
        mul_le_mul_of_nonneg_left hineq (by positivity)
    _ = Real.exp (-2 * lam * t) * ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y 0) x ^ 2 := by
        field_simp [hL0.ne']

private theorem pow_three_div_six_le_exp {y : ℝ} (hy : 0 ≤ y) : y ^ 3 / 6 ≤ Real.exp y := by
  have h0 : ∀ x ≥ 0, (1 : ℝ) ≤ Real.exp x := fun x hx ↦ Real.one_le_exp hx
  have h1 : ∀ x ≥ 0, x ≤ Real.exp x - 1 := fun x hx ↦ by
    have hmono : MonotoneOn (fun z : ℝ ↦ Real.exp z - 1 - z) (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (((Real.continuous_exp.sub continuous_const).sub continuous_id).continuousOn)
        (f' := fun z ↦ Real.exp z - 1)
        (fun z _ ↦ (((Real.hasDerivAt_exp z).sub_const 1).sub (hasDerivAt_id z)).hasDerivWithinAt)
        fun z hz ↦ by
          have hz' : 0 ≤ z := (show 0 < z by simpa [interior_Ici] using hz).le
          exact sub_nonneg.mpr (h0 z hz')
    have hle := hmono (mem_Ici.mpr le_rfl) hx hx
    simp only [Real.exp_zero, sub_self] at hle
    linarith
  have h2 : ∀ x ≥ 0, x ^ 2 / 2 ≤ Real.exp x - 1 - x := fun x hx ↦ by
    have hmono : MonotoneOn (fun z : ℝ ↦ Real.exp z - 1 - z - z ^ 2 / 2) (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        ((((Real.continuous_exp.sub continuous_const).sub continuous_id).sub
          ((continuous_pow 2).div_const 2)).continuousOn)
        (f' := fun z ↦ Real.exp z - 1 - z)
        (fun z _ ↦ by
          have hz2 : HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2) z z :=
            ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by ring)
          exact ((((Real.hasDerivAt_exp z).sub_const 1).sub
            (hasDerivAt_id z)).sub hz2).hasDerivWithinAt)
        fun z hz ↦ by
          have hz' : 0 ≤ z := (show 0 < z by simpa [interior_Ici] using hz).le
          exact sub_nonneg.mpr (h1 z hz')
    have hle := hmono (mem_Ici.mpr le_rfl) hx hx
    simp only [Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_self] at hle
    linarith
  have h3 : ∀ x ≥ 0, x ^ 3 / 6 ≤ Real.exp x - 1 - x - x ^ 2 / 2 := fun x hx ↦ by
    have hmono : MonotoneOn (fun z : ℝ ↦ Real.exp z - 1 - z - z ^ 2 / 2 - z ^ 3 / 6) (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (((((Real.continuous_exp.sub continuous_const).sub continuous_id).sub
          ((continuous_pow 2).div_const 2)).sub ((continuous_pow 3).div_const 6)).continuousOn)
        (f' := fun z ↦ Real.exp z - 1 - z - z ^ 2 / 2)
        (fun z _ ↦ by
          have hz2 : HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2) z z :=
            ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by ring)
          have hz3 : HasDerivAt (fun w : ℝ ↦ w ^ 3 / 6) (z ^ 2 / 2) z :=
            ((hasDerivAt_pow 3 z).div_const 6).congr_deriv (by ring)
          exact (((((Real.hasDerivAt_exp z).sub_const 1).sub (hasDerivAt_id z)).sub hz2).sub
            hz3).hasDerivWithinAt)
        fun z hz ↦ by
          have hz' : 0 ≤ z := (show 0 < z by simpa [interior_Ici] using hz).le
          exact sub_nonneg.mpr (h2 z hz')
    have hle := hmono (mem_Ici.mpr le_rfl) hx hx
    simp only [Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_self] at hle
    linarith
  have h4 := h3 y hy
  have h5 : 0 ≤ 1 + y + y ^ 2 / 2 := by positivity
  linarith

private theorem summable_odd_exp_decay {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℕ ↦ (2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * (m : ℝ) * c)) := by
  have hnat : Summable (fun m : ℕ ↦ (5 * 6 / (27 * c ^ 3)) * ((m : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : (1 : ℕ) < 2)).mul_left _
  have hshift : Summable (fun m : ℕ ↦
      (2 * ((m + 1 + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * ((m + 1 : ℕ) : ℝ) * c)) := by
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
      ((summable_nat_add_iff 1).mpr hnat)
    have h3 : 0 ≤ 3 * ((m + 1 : ℕ) : ℝ) * c := by positivity
    have hexp_ge := pow_three_div_six_le_exp h3
    have hexp_pos : 0 < Real.exp (3 * ((m + 1 : ℕ) : ℝ) * c) := Real.exp_pos _
    have hneg : Real.exp (-3 * ((m + 1 : ℕ) : ℝ) * c) ≤
        6 / (3 * ((m + 1 : ℕ) : ℝ) * c) ^ 3 := by
      rw [show -3 * ((m + 1 : ℕ) : ℝ) * c = -(3 * ((m + 1 : ℕ) : ℝ) * c) by ring, Real.exp_neg,
        inv_eq_one_div, div_le_div_iff₀ hexp_pos (by positivity)]
      linarith
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlin : 2 * ((m + 1 + 1 : ℕ) : ℝ) + 1 ≤ 5 * ((m + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    calc (2 * ((m + 1 + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * ((m + 1 : ℕ) : ℝ) * c)
        ≤ (5 * ((m + 1 : ℕ) : ℝ)) * (6 / (3 * ((m + 1 : ℕ) : ℝ) * c) ^ 3) :=
          mul_le_mul hlin hneg (Real.exp_pos _).le (by positivity)
      _ = (5 * 6 / (27 * c ^ 3)) * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          field_simp [hm1_pos.ne', hc.ne']; ring
  exact (summable_nat_add_iff 1).mp hshift

/-- Uniform late-time fundamental-mode asymptotic on `x ∈ [0, L)` (`t → ∞`) for any general
classical solution of `u_t = u_xx + u` with `u_x(0, t) = 0`, `u(L, t) = 0`, and `a₀(0) ≠ 0`. -/
theorem linear_latetime_uniform_helper {L : ℝ} (hL0 : 0 < L) {u : ℝ → ℝ → ℝ}
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, SatisfiesLinearGrowth1D u x t)
    (hu_bc0 : ∀ t ≥ 0, deriv (fun y ↦ u y t) 0 = 0) (hu_bcL : ∀ t ≥ 0, u L t = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Ici 0))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Ici 0))
    (ha0 : (2 / L) * ∫ x in (0 : ℝ)..L, u x 0 * Real.cos (Real.pi * x / (2 * L)) ≠ 0) :
    let a0_init : ℝ := (2 / L) * ∫ x in (0 : ℝ)..L, u x 0 * Real.cos (Real.pi * x / (2 * L))
    ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ Ico 0 L,
      |u x t / (a0_init * Real.exp (-(Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) *
        Real.cos (Real.pi * x / (2 * L))) - 1| < ε := by
  intro a0_init ε hε
  set lam0 : ℝ := Real.pi ^ 2 / (4 * L ^ 2) - 1
  set c : ℝ := Real.pi ^ 2 / L ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hu0_cont : ContinuousOn (fun x ↦ |u x 0|) (Icc 0 L) :=
    (hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, le_rfl⟩).abs
  obtain ⟨xm, _, hmax0⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hL0.le⟩ hu0_cont
  set M₀ : ℝ := |u xm 0|
  have hM₀ : 0 ≤ M₀ := abs_nonneg _
  have ha_init_bd : ∀ n : ℕ,
      |(2 / L) * ∫ x in (0 : ℝ)..L, u x 0 * Real.cos (eigenFreqH L n * x)| ≤ 2 * M₀ := by
    intro n
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / L)]
    have hi : ‖∫ x in (0 : ℝ)..L, u x 0 * Real.cos (eigenFreqH L n * x)‖ ≤ M₀ * |L - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [uIoc_of_le hL0.le] at hx
      have hmem : x ∈ Icc 0 L := Ioc_subset_Icc_self hx
      rw [Real.norm_eq_abs, abs_mul]
      calc |u x 0| * |Real.cos (eigenFreqH L n * x)|
          ≤ M₀ * 1 := mul_le_mul (hmax0 hmem) (Real.abs_cos_le_one _) (abs_nonneg _) hM₀
        _ = M₀ := mul_one _
    rw [sub_zero, abs_of_pos hL0, Real.norm_eq_abs] at hi
    calc (2 / L) * |∫ x in (0 : ℝ)..L, u x 0 * Real.cos (eigenFreqH L n * x)|
        ≤ (2 / L) * (M₀ * L) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = 2 * M₀ := by field_simp [hL0.ne']
  have hS_sum : Summable (fun m : ℕ ↦ (2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * (m : ℝ) * c)) :=
    summable_odd_exp_decay hc
  set S : ℝ := ∑' m : ℕ, (2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * (m : ℝ) * c)
  have hS_nn : 0 ≤ S := tsum_nonneg fun m ↦ by positivity
  set K : ℝ := 2 * M₀ * S / |a0_init|
  have hK_nn : 0 ≤ K := div_nonneg (mul_nonneg (by positivity) hS_nn) (abs_nonneg _)
  have htend : Tendsto (fun t : ℝ ↦ K * Real.exp (-2 * c * t)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := K)).mul
      (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith : -2 * c < 0) tendsto_id))
    simpa using h
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨T₀, hT₀⟩ := htend ε hε
  refine ⟨max T₀ 1, le_trans zero_le_one (le_max_right _ _), fun t ht x hx ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 ≤ t := by linarith
  have huxxt : deriv (deriv (fun y ↦ u y t)) L = 0 :=
    linear_uxx_right_eq_zero_Ici ht0 (hu_pde L (right_mem_Icc.mpr hL0.le) t ht0) hu_bcL
  have hfs := (fourierCosine_hasSum_and_parseval hL0
    (intervalIntegral.continuousOn_slice_left (F := fun x s ↦ deriv (deriv (fun y ↦ u y s)) x)
      huxx_cont ht0)
    (fun y hy ↦ ((satisfiesLinearGrowth1D_iff _ _ _).mp (hu_pde y hy t ht0)).2.1)
    (fun y hy ↦ ((satisfiesLinearGrowth1D_iff _ _ _).mp (hu_pde y hy t ht0)).2.2.1)
    (hu_bc0 t ht0) (hu_bcL t ht0) huxxt).1 x (Ico_subset_Icc_self hx)
  set a_t : ℕ → ℝ := fun n ↦ (2 / L) * ∫ y in (0 : ℝ)..L, u y t * Real.cos (eigenFreqH L n * y)
  have hfs' : HasSum (fun n : ℕ ↦ a_t n * Real.cos (eigenFreqH L n * x)) (u x t) :=
    hfs.congr_fun fun n ↦ by dsimp [a_t]; simp_rw [eigenFreqH_mul_eq]
  have htail := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ a_t n * Real.cos (eigenFreqH L n * x))
    1).mpr hfs'
  rw [Finset.sum_range_one] at htail
  have ha_evol : ∀ n : ℕ, a_t n = Real.exp ((1 - eigenFreqH L n ^ 2) * t) *
      ((2 / L) * ∫ y in (0 : ℝ)..L, u y 0 * Real.cos (eigenFreqH L n * y)) := fun n ↦
    linear_modal_ode_helper hL0 ht0
      (fun y hy s hs ↦ hu_pde y hy s hs.1) (fun s hs ↦ hu_bc0 s hs.1)
      (fun s hs ↦ hu_bcL s hs.1) (hu_cont.mono (prod_mono_right Icc_subset_Ici_self))
      (hux_cont.mono (prod_mono_right Icc_subset_Ici_self))
      (huxx_cont.mono (prod_mono_right Icc_subset_Ici_self)) n
  have ha0_eq : a_t 0 = Real.exp (-lam0 * t) * a0_init := by
    rw [ha_evol 0]; dsimp [eigenFreqH, lam0, a0_init]; congr 2
    · congr 1; field_simp [hL0.ne']; ring
    · congr 2; ext y; ring_nf
  have hcos0_eq : Real.cos (eigenFreqH L 0 * x) = Real.cos (Real.pi * x / (2 * L)) := by
    dsimp [eigenFreqH]; ring_nf
  have hcos_pos : 0 < Real.cos (Real.pi * x / (2 * L)) := cos_pi_div_two_L_pos hL0 hx
  have hθ0 : 0 ≤ Real.pi * x / (2 * L) := by
    have := hx.1; positivity
  have hθpi : Real.pi * x / (2 * L) ≤ Real.pi / 2 := by
    calc Real.pi * x / (2 * L) ≤ Real.pi * L / (2 * L) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2.le Real.pi_pos.le)
            (by positivity)
      _ = Real.pi / 2 := by field_simp [hL0.ne']
  have hterm_bd : ∀ m : ℕ,
      |a_t (m + 1) * Real.cos (eigenFreqH L (m + 1) * x)| ≤
        (2 * M₀ * Real.exp (-lam0 * t) * Real.exp (-2 * c * t) * Real.cos (Real.pi * x / (2 * L))) *
          ((2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * (m : ℝ) * c)) := by
    intro m
    have hdiff_eq : (1 - eigenFreqH L (m + 1) ^ 2) * t =
        -lam0 * t - ((m : ℝ) + 1) * ((m : ℝ) + 2) * c * t := by
      dsimp [eigenFreqH, lam0, c]; field_simp [hL0.ne']; push_cast; ring
    have hexp_ge : 2 * t + 3 * (m : ℝ) ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) * t := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith [mul_nonneg hm0 (sub_nonneg.mpr ht1)]
    have hexp_le : Real.exp ((1 - eigenFreqH L (m + 1) ^ 2) * t) ≤
        Real.exp (-lam0 * t) * Real.exp (-2 * c * t) * Real.exp (-3 * (m : ℝ) * c) := by
      rw [hdiff_eq, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hcos_bd : |Real.cos (eigenFreqH L (m + 1) * x)| ≤
        (2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.cos (Real.pi * x / (2 * L)) := by
      rw [eigenFreqH_mul_eq, show (2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.pi * x / (2 * L) =
        (2 * ((m + 1 : ℕ) : ℝ) + 1) * (Real.pi * x / (2 * L)) by ring]
      exact abs_cos_odd_mul_le_mul_cos (m + 1) hθ0 hθpi
    rw [abs_mul, ha_evol (m + 1), abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp ((1 - eigenFreqH L (m + 1) ^ 2) * t) *
          |(2 / L) * ∫ y in (0 : ℝ)..L, u y 0 * Real.cos (eigenFreqH L (m + 1) * y)| *
          |Real.cos (eigenFreqH L (m + 1) * x)|
        ≤ (Real.exp (-lam0 * t) * Real.exp (-2 * c * t) * Real.exp (-3 * (m : ℝ) * c)) *
            (2 * M₀) * ((2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.cos (Real.pi * x / (2 * L))) := by
          refine mul_le_mul (mul_le_mul hexp_le (ha_init_bd (m + 1)) (abs_nonneg _)
            (by positivity)) hcos_bd (abs_nonneg _) (by positivity)
      _ = (2 * M₀ * Real.exp (-lam0 * t) * Real.exp (-2 * c * t) *
              Real.cos (Real.pi * x / (2 * L))) *
            ((2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * (m : ℝ) * c)) := by ring
  have hsum_bd : Summable (fun m : ℕ ↦
      (2 * M₀ * Real.exp (-lam0 * t) * Real.exp (-2 * c * t) * Real.cos (Real.pi * x / (2 * L))) *
        ((2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * (m : ℝ) * c))) :=
    hS_sum.mul_left _
  have hnorm_le : |u x t - a0_init * Real.exp (-lam0 * t) * Real.cos (Real.pi * x / (2 * L))| ≤
      (2 * M₀ * Real.exp (-lam0 * t) * Real.exp (-2 * c * t) * Real.cos (Real.pi * x / (2 * L))) *
        S := by
    have hsub_eq : u x t - a_t 0 * Real.cos (eigenFreqH L 0 * x) =
        u x t - a0_init * Real.exp (-lam0 * t) * Real.cos (Real.pi * x / (2 * L)) := by
      rw [ha0_eq, hcos0_eq]; ring
    have hsumm_norm : Summable (fun m : ℕ ↦ ‖a_t (m + 1) * Real.cos (eigenFreqH L (m + 1) * x)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun m ↦ by simpa only [Real.norm_eq_abs] using hterm_bd m) hsum_bd
    rw [← hsub_eq, ← htail.tsum_eq]
    calc |∑' m : ℕ, a_t (m + 1) * Real.cos (eigenFreqH L (m + 1) * x)|
        ≤ ∑' m : ℕ, |a_t (m + 1) * Real.cos (eigenFreqH L (m + 1) * x)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' m : ℕ, (2 * M₀ * Real.exp (-lam0 * t) * Real.exp (-2 * c * t) *
            Real.cos (Real.pi * x / (2 * L))) *
              ((2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.exp (-3 * (m : ℝ) * c)) :=
          Summable.tsum_le_tsum hterm_bd
            (by simpa only [Real.norm_eq_abs] using hsumm_norm) hsum_bd
      _ = (2 * M₀ * Real.exp (-lam0 * t) * Real.exp (-2 * c * t) *
            Real.cos (Real.pi * x / (2 * L))) * S := tsum_mul_left
  have hden_pos : 0 < |a0_init| * Real.exp (-lam0 * t) * Real.cos (Real.pi * x / (2 * L)) :=
    mul_pos (mul_pos (abs_pos.mpr ha0) (Real.exp_pos _)) hcos_pos
  have hdiv_eq : |u x t / (a0_init * Real.exp (-lam0 * t) * Real.cos (Real.pi * x / (2 * L))) - 1| =
      |u x t - a0_init * Real.exp (-lam0 * t) * Real.cos (Real.pi * x / (2 * L))| /
        (|a0_init| * Real.exp (-lam0 * t) * Real.cos (Real.pi * x / (2 * L))) := by
    have h1 : u x t / (a0_init * Real.exp (-lam0 * t) * Real.cos (Real.pi * x / (2 * L))) - 1 =
        (u x t - a0_init * Real.exp (-lam0 * t) * Real.cos (Real.pi * x / (2 * L))) /
          (a0_init * Real.exp (-lam0 * t) * Real.cos (Real.pi * x / (2 * L))) := by
      have hne1 : a0_init ≠ 0 := ha0
      have hne2 : Real.exp (-lam0 * t) ≠ 0 := (Real.exp_pos _).ne'
      have hne3 : Real.cos (Real.pi * x / (2 * L)) ≠ 0 := hcos_pos.ne'
      field_simp [hne1, hne2, hne3]
    rw [h1, abs_div, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hcos_pos]
  have hK_lt : K * Real.exp (-2 * c * t) < ε := by
    have hb := hT₀ t ((le_max_left _ _).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK_nn (Real.exp_pos _).le)] at hb
    exact hb
  rw [hdiv_eq]
  calc |u x t - a0_init * Real.exp (-lam0 * t) * Real.cos (Real.pi * x / (2 * L))| /
        (|a0_init| * Real.exp (-lam0 * t) * Real.cos (Real.pi * x / (2 * L)))
      ≤ (2 * M₀ * Real.exp (-lam0 * t) * Real.exp (-2 * c * t) *
            Real.cos (Real.pi * x / (2 * L)) * S) /
          (|a0_init| * Real.exp (-lam0 * t) * Real.cos (Real.pi * x / (2 * L))) :=
        div_le_div_of_nonneg_right hnorm_le hden_pos.le
    _ = K * Real.exp (-2 * c * t) := by
        dsimp [K]; field_simp [(abs_pos.mpr ha0).ne', (Real.exp_pos _).ne', hcos_pos.ne']
    _ < ε := hK_lt

/-- Pointwise late-time fundamental-mode limit (`t → ∞`) at each `x ∈ [0, L)` for any general
classical solution of `u_t = u_xx + u` with `u_x(0, t) = 0`, `u(L, t) = 0`, and `a₀(0) ≠ 0`. -/
theorem linear_latetime_tendsto_helper {L x : ℝ} (hL0 : 0 < L) (hx : x ∈ Ico 0 L)
    {u : ℝ → ℝ → ℝ}
    (hu_pde : ∀ y ∈ Icc 0 L, ∀ t ≥ 0, SatisfiesLinearGrowth1D u y t)
    (hu_bc0 : ∀ t ≥ 0, deriv (fun y ↦ u y t) 0 = 0) (hu_bcL : ∀ t ≥ 0, u L t = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Ici 0))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Ici 0))
    (ha0 : (2 / L) * ∫ y in (0 : ℝ)..L, u y 0 * Real.cos (Real.pi * y / (2 * L)) ≠ 0) :
    Tendsto (fun t ↦ u x t /
      (((2 / L) * ∫ y in (0 : ℝ)..L, u y 0 * Real.cos (Real.pi * y / (2 * L))) *
        Real.exp (-(Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) *
        Real.cos (Real.pi * x / (2 * L)))) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T, _, hT⟩ :=
    linear_latetime_uniform_helper hL0 hu_pde hu_bc0 hu_bcL hu_cont hux_cont huxx_cont ha0 ε hε
  exact ⟨T, fun t ht ↦ by simpa [Real.dist_eq] using hT t ht x hx⟩

/-- Concrete non-constant Fisher–KPP travelling-wave witness (`Ablowitz1979`, line 60):
`u(x, t) = (1 + exp(x / √6 - 5 t / 6))⁻²` solves `SatisfiesFisherKPP1D` everywhere on `ℝ × ℝ`. -/
theorem ablowitzZeppetella_satisfies_fisherKPP1D_helper (x t : ℝ) :
    SatisfiesFisherKPP1D
      (fun y s ↦ (1 + Real.exp (y / Real.sqrt 6 - 5 * s / 6))⁻¹ ^ 2) x t := by
  have hs6_ne : Real.sqrt 6 ≠ 0 := by positivity
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hex : ∀ y s,
      HasDerivAt (fun r ↦ Real.exp (r / Real.sqrt 6 - 5 * s / 6))
        (Real.exp (y / Real.sqrt 6 - 5 * s / 6) / Real.sqrt 6) y := fun y s ↦ by
    have hz : HasDerivAt (fun r ↦ r / Real.sqrt 6 - 5 * s / 6) (1 / Real.sqrt 6) y := by
      simpa using ((hasDerivAt_id y).div_const (Real.sqrt 6)).sub_const (5 * s / 6)
    simpa [div_eq_mul_inv, mul_comm] using hz.exp
  have het : HasDerivAt (fun r ↦ Real.exp (x / Real.sqrt 6 - 5 * r / 6))
      ((-5 / 6) * Real.exp (x / Real.sqrt 6 - 5 * t / 6)) t := by
    have hz : HasDerivAt (fun r ↦ x / Real.sqrt 6 - 5 * r / 6) (-5 / 6) t := by
      have h1 : HasDerivAt (fun r : ℝ ↦ 5 * r / 6) (5 / 6) t := by
        simpa using ((hasDerivAt_id t).const_mul 5).div_const 6
      exact ((hasDerivAt_const t (x / Real.sqrt 6)).fun_sub h1).congr_deriv (by ring)
    simpa [mul_comm] using hz.exp
  have hg_pos : ∀ y s, 0 < 1 + Real.exp (y / Real.sqrt 6 - 5 * s / 6) := fun y s ↦ by positivity
  have hux : ∀ y s, HasDerivAt (fun r ↦ (1 + Real.exp (r / Real.sqrt 6 - 5 * s / 6))⁻¹ ^ 2)
      ((-2 / Real.sqrt 6) * Real.exp (y / Real.sqrt 6 - 5 * s / 6) *
        (1 + Real.exp (y / Real.sqrt 6 - 5 * s / 6))⁻¹ ^ 3) y := fun y s ↦ by
    have hinv := ((hasDerivAt_const y 1).fun_add (hex y s)).fun_inv (hg_pos y s).ne'
    refine (hinv.fun_pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_add, inv_pow]
    field_simp [(hg_pos y s).ne', hs6_ne]
  have hut : HasDerivAt (fun r ↦ (1 + Real.exp (x / Real.sqrt 6 - 5 * r / 6))⁻¹ ^ 2)
      ((5 / 3) * Real.exp (x / Real.sqrt 6 - 5 * t / 6) *
        (1 + Real.exp (x / Real.sqrt 6 - 5 * t / 6))⁻¹ ^ 3) t := by
    have hinv := ((hasDerivAt_const t 1).fun_add het).fun_inv (hg_pos x t).ne'
    refine (hinv.fun_pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_add, inv_pow]
    field_simp [(hg_pos x t).ne']
    ring
  have hdx_eq : deriv (fun r ↦ (1 + Real.exp (r / Real.sqrt 6 - 5 * t / 6))⁻¹ ^ 2) =
      fun y ↦ (-2 / Real.sqrt 6) * Real.exp (y / Real.sqrt 6 - 5 * t / 6) *
        (1 + Real.exp (y / Real.sqrt 6 - 5 * t / 6))⁻¹ ^ 3 :=
    funext fun y ↦ (hux y t).deriv
  have huxx : HasDerivAt
      (fun y ↦ (-2 / Real.sqrt 6) * Real.exp (y / Real.sqrt 6 - 5 * t / 6) *
        (1 + Real.exp (y / Real.sqrt 6 - 5 * t / 6))⁻¹ ^ 3)
      (-(1 / 3) * Real.exp (x / Real.sqrt 6 - 5 * t / 6) *
        (1 - 2 * Real.exp (x / Real.sqrt 6 - 5 * t / 6)) *
        (1 + Real.exp (x / Real.sqrt 6 - 5 * t / 6))⁻¹ ^ 4) x := by
    have hg_inv3 : HasDerivAt (fun y ↦ (1 + Real.exp (y / Real.sqrt 6 - 5 * t / 6))⁻¹ ^ 3)
        ((-3 / Real.sqrt 6) * Real.exp (x / Real.sqrt 6 - 5 * t / 6) *
          (1 + Real.exp (x / Real.sqrt 6 - 5 * t / 6))⁻¹ ^ 4) x := by
      have hinv := ((hasDerivAt_const x 1).fun_add (hex x t)).fun_inv (hg_pos x t).ne'
      refine (hinv.fun_pow 3).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, zero_add, inv_pow]
      field_simp [(hg_pos x t).ne', hs6_ne]
    refine (((hex x t).const_mul (-2 / Real.sqrt 6)).fun_mul hg_inv3).congr_deriv ?_
    field_simp [(hg_pos x t).ne', hs6_ne]
    rw [hs6_sq]
    ring
  rw [satisfiesFisherKPP1D_iff]
  refine ⟨hut.differentiableAt, (hux x t).differentiableAt, ?_, ?_⟩
  · rw [hdx_eq]; exact huxx.differentiableAt
  · rw [hut.deriv, hdx_eq, huxx.deriv]
    field_simp [(hg_pos x t).ne']
    ring

end Papers.arxiv_2202_08915

end
