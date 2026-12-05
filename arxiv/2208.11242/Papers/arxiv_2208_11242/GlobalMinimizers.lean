module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Bor, Connor Jackman, Serge Tabachnikov,
   "Bicycling geodesics are Kirchhoff rods", arXiv:2208.11242, https://arxiv.org/abs/2208.11242,
   DOI: https://doi.org/10.1088/1361-6544/acd613. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11242.Defs
public import Papers.arxiv_2208_11242.SubRiemannian
public import Papers.arxiv_2208_11242.Monodromy
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Global Minimizers and Shortcut Construction (§3.7 of `arXiv:2208.11242`)

This module formalizes Section 3.7 of Gil Bor, Connor Jackman, and Serge Tabachnikov,
*"Bicycling geodesics are Kirchhoff rods"* (`arXiv:2208.11242`, `main.tex:1330-1363`):

* `prop_global` — **Proposition `prop:global`** (`main.tex:1337-1363`): no quasi-periodic
  non-linear unit-speed bicycle path in `ℝ^n` (`2 ≤ n`) is a global minimizer (`IsGlobalMinimizer`).
  The proof constructs an explicit global `C^∞` 3-stage shortcut (reorient around fixed back wheel,
  ride straight along the chord between back wheels, reorient to the terminal front wheel) using
  `Real.smoothTransition`, bounding its front-track length by `m L + 2 + 2 π < m T` for large `m`.
* `not_isGlobalMinimizer_of_bikeGeodesic_periodic` — corollary (`main.tex:288`, `1333-1336`):
  every non-linear unit-speed bicycling geodesic in `ℝ³` with `a > 0` and `(a, b) ≠ (1, 0)`
  (i.e. not a straight line and not an Euler soliton) fails to be a global minimizer.
-/

namespace Papers.arxiv_2208_11242

open Set Filter Topology MeasureTheory InnerProductGeometry
open scoped RealInnerProductSpace

public section

/-! ### 1. Orthogonal unit complements and smooth 3-stage shortcut -/

private lemma exists_unit_orth {n : ℕ} (hn : 2 ≤ n) (e₁ : BikeSpace n) (he₁ : ‖e₁‖ = 1) :
    ∃ e₂ : BikeSpace n, ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 := by
  let u₀ : BikeSpace n := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let u₁ : BikeSpace n := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  let p₀ : BikeSpace n := u₀ - ⟪u₀, e₁⟫ • e₁
  let p₁ : BikeSpace n := u₁ - ⟪u₁, e₁⟫ • e₁
  have hp_orth : ∀ u : BikeSpace n, ⟪e₁, u - ⟪u, e₁⟫ • e₁⟫ = 0 := fun u ↦ by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one,
      real_inner_comm, sub_self]
  by_cases h0 : p₀ ≠ 0
  · refine ⟨‖p₀‖⁻¹ • p₀, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_pos_iff.mpr h0).ne']
    · rw [real_inner_smul_right, hp_orth u₀, mul_zero]
  · push Not at h0
    have h1 : p₁ ≠ 0 := fun hp1 ↦ by
      have hu0 : u₀ = ⟪u₀, e₁⟫ • e₁ := sub_eq_zero.mp h0
      have hu1 : u₁ = ⟪u₁, e₁⟫ • e₁ := sub_eq_zero.mp hp1
      have h01 : ⟪u₀, u₁⟫ = 0 := by
        simp [u₀, u₁, EuclideanSpace.inner_single_left]
      rw [hu0, hu1, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁,
        one_pow, mul_one] at h01
      rcases mul_eq_zero.mp h01 with hc0 | hc1
      · rw [hc0, zero_smul] at hu0
        have := congrArg (‖·‖) hu0
        simp [u₀] at this
      · rw [hc1, zero_smul] at hu1
        have := congrArg (‖·‖) hu1
        simp [u₁] at this
    refine ⟨‖p₁‖⁻¹ • p₁, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_pos_iff.mpr h1).ne']
    · rw [real_inner_smul_right, hp_orth u₁, mul_zero]

private lemma exists_unit_plane_angle {n : ℕ} (hn : 2 ≤ n) {e₁ w : BikeSpace n}
    (he₁ : ‖e₁‖ = 1) (hw : ‖w‖ = 1) :
    ∃ (e₂ : BikeSpace n) (α : ℝ),
      ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ 0 ≤ α ∧ α ≤ Real.pi ∧
      w = Real.cos α • e₁ + Real.sin α • e₂ := by
  let c : ℝ := ⟪e₁, w⟫
  have hc_abs : |c| ≤ 1 := by
    have h := abs_real_inner_le_norm e₁ w
    rw [he₁, hw, mul_one] at h
    exact h
  have hc_lo : -1 ≤ c := (abs_le.mp hc_abs).1
  have hc_hi : c ≤ 1 := (abs_le.mp hc_abs).2
  let α : ℝ := Real.arccos c
  have hα0 : 0 ≤ α := Real.arccos_nonneg c
  have hαpi : α ≤ Real.pi := Real.arccos_le_pi c
  have hcos : Real.cos α = c := Real.cos_arccos hc_lo hc_hi
  have hsin : Real.sin α = √(1 - c ^ 2) := Real.sin_arccos c
  let w_perp : BikeSpace n := w - c • e₁
  have hwp_orth : ⟪e₁, w_perp⟫ = 0 := by
    dsimp [w_perp, c]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one,
      sub_self]
  have hwp_norm : ‖w_perp‖ = Real.sin α := by
    have hsq : ‖w_perp‖ ^ 2 = 1 - c ^ 2 := by
      have hwe : ⟪w, e₁⟫ = c := by rw [real_inner_comm]
      dsimp [w_perp]
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw, he₁, one_pow, hwe]
      dsimp [c]; ring
    rw [hsin, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  by_cases hwp0 : w_perp = 0
  · obtain ⟨e₂, he₂_n, he₂_o⟩ := exists_unit_orth hn e₁ he₁
    have hsin0 : Real.sin α = 0 := by rw [← hwp_norm, hwp0, norm_zero]
    refine ⟨e₂, α, he₂_n, he₂_o, hα0, hαpi, ?_⟩
    rw [hcos, hsin0, zero_smul, add_zero]
    exact sub_eq_zero.mp hwp0
  · refine ⟨‖w_perp‖⁻¹ • w_perp, α, ?_, ?_, hα0, hαpi, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_pos_iff.mpr hwp0).ne']
    · rw [real_inner_smul_right, hwp_orth, mul_zero]
    · rw [hcos, ← hwp_norm, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hwp0).ne', one_smul]
      dsimp [w_perp]; abel

private lemma deriv_smoothTransition_nonneg (x : ℝ) : 0 ≤ deriv Real.smoothTransition x := by
  have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x |>.hasDerivAt
  have hlim := hasDerivAt_iff_tendsto_slope.mp hd
  have hge : ∀ᶠ y in 𝓝[>] x, (0 : ℝ) ≤ slope Real.smoothTransition x y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Set.mem_Ioi] at hy
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (Real.smoothTransition.monotone hy.le)) (sub_pos.mpr hy).le
  have hlim' : Tendsto (slope Real.smoothTransition x) (𝓝[>] x)
      (𝓝 (deriv Real.smoothTransition x)) :=
    hlim.mono_left (nhdsWithin_mono x fun _ hy ↦ ne_of_gt hy)
  exact ge_of_tendsto hlim' hge

private lemma exists_smooth_shortcut {n : ℕ} (hn : 2 ≤ n) (q₀ q₁ : BikeConfig n) :
    ∃ (γx : ℝ → BikeSpace n) (γv : ℝ → BikeSphere n),
      IsBicyclePathOn γx γv (Icc 0 1) ∧
      γx 0 = q₀.1 ∧ γv 0 = q₀.2 ∧ γx 1 = q₁.1 ∧ γv 1 = q₁.2 ∧
      frontLength γx 0 1 ≤ ‖backTrack q₁ - backTrack q₀‖ + 2 * Real.pi := by
  let y₀ : BikeSpace n := backTrack q₀
  let y₁ : BikeSpace n := backTrack q₁
  let e₁ : BikeSpace n := q₀.2
  let v₁ : BikeSpace n := q₁.2
  have he₁ : ‖e₁‖ = 1 := norm_bikeSphere_coe q₀.2
  have hv₁ : ‖v₁‖ = 1 := norm_bikeSphere_coe q₁.2
  let L : ℝ := ‖y₁ - y₀‖
  have hL_nn : 0 ≤ L := norm_nonneg _
  obtain ⟨w, hw_n, hw_eq⟩ : ∃ w : BikeSpace n, ‖w‖ = 1 ∧ y₁ - y₀ = L • w := by
    by_cases hdy : y₁ - y₀ = 0
    · refine ⟨e₁, he₁, ?_⟩
      dsimp [L]; rw [hdy, norm_zero, zero_smul]
    · refine ⟨L⁻¹ • (y₁ - y₀), ?_, ?_⟩
      · dsimp [L]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_pos_iff.mpr hdy).ne']
      · rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hdy).ne', one_smul]
  obtain ⟨e₂, α₁, he₂_n, he₁₂, hα₁0, hα₁pi, hw_form⟩ := exists_unit_plane_angle hn he₁ hw_n
  obtain ⟨e₃, α₃, he₃_n, hw₃, hα₃0, hα₃pi, hv₁_form⟩ := exists_unit_plane_angle hn hw_n hv₁
  have he₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁₂
  have he₃w : ⟪e₃, w⟫ = 0 := by rw [real_inner_comm]; exact hw₃
  let s₁ : ℝ → ℝ := fun t ↦ Real.smoothTransition (3 * t)
  let s₂ : ℝ → ℝ := fun t ↦ Real.smoothTransition (3 * t - 1)
  let s₃ : ℝ → ℝ := fun t ↦ Real.smoothTransition (3 * t - 2)
  let g₁ : ℝ → BikeSpace n := fun t ↦
    Real.cos (α₁ * s₁ t) • e₁ + Real.sin (α₁ * s₁ t) • e₂
  let γv_raw : ℝ → BikeSpace n := fun t ↦
    Real.cos (α₃ * s₃ t) • g₁ t + Real.sin (α₃ * s₃ t) • e₃
  let γy : ℝ → BikeSpace n := fun t ↦ y₀ + (L * s₂ t) • w
  let γx : ℝ → BikeSpace n := fun t ↦ γy t + γv_raw t
  have hs₁_cd : ContDiff ℝ 2 s₁ :=
    (Real.smoothTransition.contDiff (n := 2)).comp (contDiff_const.mul contDiff_id)
  have hs₂_cd : ContDiff ℝ 2 s₂ :=
    (Real.smoothTransition.contDiff (n := 2)).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hs₃_cd : ContDiff ℝ 2 s₃ :=
    (Real.smoothTransition.contDiff (n := 2)).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hg₁_cd : ContDiff ℝ 2 g₁ :=
    ((Real.contDiff_cos.comp (contDiff_const.mul hs₁_cd)).smul contDiff_const).add
      ((Real.contDiff_sin.comp (contDiff_const.mul hs₁_cd)).smul contDiff_const)
  have hγv_cd : ContDiff ℝ 2 γv_raw :=
    ((Real.contDiff_cos.comp (contDiff_const.mul hs₃_cd)).smul hg₁_cd).add
      ((Real.contDiff_sin.comp (contDiff_const.mul hs₃_cd)).smul contDiff_const)
  have hγy_cd : ContDiff ℝ 2 γy :=
    contDiff_const.add ((contDiff_const.mul hs₂_cd).smul contDiff_const)
  have hγx_cd : ContDiff ℝ 2 γx := hγy_cd.add hγv_cd
  have hγv_norm : ∀ t : ℝ, ‖γv_raw t‖ = 1 := fun t ↦ by
    have hsq : ‖γv_raw t‖ ^ 2 = 1 := by
      by_cases ht : t ≤ 2 / 3
      · have hs30 : s₃ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        have hv_eq : γv_raw t = g₁ t := by
          dsimp [γv_raw]; rw [hs30, mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
            add_zero]
        rw [hv_eq, ← real_inner_self_eq_norm_sq]
        dsimp [g₁]
        rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          he₁, he₂_n, one_pow, he₁₂, he₂₁]
        linarith [Real.sin_sq_add_cos_sq (α₁ * s₁ t)]
      · push Not at ht
        have hs11 : s₁ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        have hg1w : g₁ t = w := by dsimp [g₁]; rw [hs11, mul_one, ← hw_form]
        rw [← real_inner_self_eq_norm_sq]
        dsimp [γv_raw]
        rw [hg1w, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          hw_n, he₃_n, one_pow, hw₃, he₃w]
        linarith [Real.sin_sq_add_cos_sq (α₃ * s₃ t)]
    nlinarith [norm_nonneg (γv_raw t)]
  let γv : ℝ → BikeSphere n := fun t ↦ ⟨γv_raw t, by
    rw [Metric.mem_sphere, dist_zero_right]; exact hγv_norm t⟩
  -- Explicit derivatives on the three open stages `(0, 1/3)`, `(1/3, 2/3)`, `(2/3, 1)`
  have hs_d : ∀ (a c t : ℝ),
      HasDerivAt (fun u ↦ Real.smoothTransition (a * u - c))
        (a * deriv Real.smoothTransition (a * t - c)) t := fun a c t ↦ by
    have hst := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (a * t - c)
      |>.hasDerivAt
    have hlin : HasDerivAt (fun u : ℝ ↦ a * u - c) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).sub_const c
    exact (hst.comp t hlin).congr_deriv (mul_comm _ _)
  have hst1 : ∀ t < (1 / 3 : ℝ),
      deriv γx t = (α₁ * (3 * deriv Real.smoothTransition (3 * t))) •
        (-Real.sin (α₁ * s₁ t) • e₁ + Real.cos (α₁ * s₁ t) • e₂) ∧
      deriv γv_raw t = deriv γx t ∧
      ⟪deriv γx t, γv_raw t⟫ = 0 ∧
      ‖deriv γx t‖ = α₁ * (3 * deriv Real.smoothTransition (3 * t)) := fun t ht ↦ by
    have hev_v : γv_raw =ᶠ[𝓝 t] g₁ := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      rw [Set.mem_Iio] at hu
      have hs30 : s₃ u = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      dsimp [γv_raw]; rw [hs30, mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
        add_zero]
    have hev_x : γx =ᶠ[𝓝 t] fun u ↦ y₀ + g₁ u := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      rw [Set.mem_Iio] at hu
      have hs20 : s₂ u = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      have hs30 : s₃ u = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      dsimp [γx, γy, γv_raw]
      rw [hs20, hs30, mul_zero, mul_zero, zero_smul, add_zero, Real.cos_zero, Real.sin_zero,
        one_smul, zero_smul, add_zero]
    have hs1_d : HasDerivAt s₁ (3 * deriv Real.smoothTransition (3 * t)) t := by
      simpa [s₁] using hs_d 3 0 t
    have hg1_d : HasDerivAt g₁
        ((α₁ * (3 * deriv Real.smoothTransition (3 * t))) •
          (-Real.sin (α₁ * s₁ t) • e₁ + Real.cos (α₁ * s₁ t) • e₂)) t := by
      have hc := (Real.hasDerivAt_cos (α₁ * s₁ t)).comp t (hs1_d.const_mul α₁)
      have hs := (Real.hasDerivAt_sin (α₁ * s₁ t)).comp t (hs1_d.const_mul α₁)
      refine ((hc.smul_const e₁).add (hs.smul_const e₂)).congr_deriv ?_
      rw [smul_add, smul_smul, smul_smul]
      congr 1 <;> congr 1 <;> ring
    have hdv : deriv γv_raw t = (α₁ * (3 * deriv Real.smoothTransition (3 * t))) •
        (-Real.sin (α₁ * s₁ t) • e₁ + Real.cos (α₁ * s₁ t) • e₂) :=
      (hg1_d.congr_of_eventuallyEq hev_v).deriv
    have hdx : deriv γx t = (α₁ * (3 * deriv Real.smoothTransition (3 * t))) •
        (-Real.sin (α₁ * s₁ t) • e₁ + Real.cos (α₁ * s₁ t) • e₂) := by
      have h0 : HasDerivAt (fun u ↦ y₀ + g₁ u)
          ((α₁ * (3 * deriv Real.smoothTransition (3 * t))) •
            (-Real.sin (α₁ * s₁ t) • e₁ + Real.cos (α₁ * s₁ t) • e₂)) t :=
        hg1_d.const_add y₀
      exact (h0.congr_of_eventuallyEq hev_x).deriv
    have hgv : γv_raw t = g₁ t := hev_v.eq_of_nhds
    have horth : ⟪deriv γx t, γv_raw t⟫ = 0 := by
      rw [hdx, hgv, real_inner_smul_left]
      dsimp [g₁]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁, he₂_n, one_pow, he₁₂, he₂₁]
      ring
    have hnorm : ‖deriv γx t‖ = α₁ * (3 * deriv Real.smoothTransition (3 * t)) := by
      have hu_n : ‖-Real.sin (α₁ * s₁ t) • e₁ + Real.cos (α₁ * s₁ t) • e₂‖ = 1 := by
        have hsq : ‖-Real.sin (α₁ * s₁ t) • e₁ + Real.cos (α₁ * s₁ t) • e₂‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
            real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
            real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
            real_inner_self_eq_norm_sq, he₁, he₂_n, one_pow, he₁₂, he₂₁]
          linarith [Real.sin_sq_add_cos_sq (α₁ * s₁ t)]
        nlinarith [norm_nonneg (-Real.sin (α₁ * s₁ t) • e₁ + Real.cos (α₁ * s₁ t) • e₂)]
      rw [hdx, norm_smul, hu_n, mul_one, Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg hα₁0 (mul_nonneg (by norm_num) (deriv_smoothTransition_nonneg _))
    exact ⟨hdx, hdv.trans hdx.symm, horth, hnorm⟩
  have hst2 : ∀ t ∈ Ioo (1 / 3 : ℝ) (2 / 3 : ℝ),
      deriv γx t = (L * (3 * deriv Real.smoothTransition (3 * t - 1))) • w ∧
      deriv γv_raw t = 0 ∧
      γv_raw t = w ∧
      ‖deriv γx t‖ = L * (3 * deriv Real.smoothTransition (3 * t - 1)) := fun t ht ↦ by
    have hev_v : γv_raw =ᶠ[𝓝 t] fun _ ↦ w := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      have hs11 : s₁ u = 1 := Real.smoothTransition.one_of_one_le (by linarith [hu.1])
      have hs30 : s₃ u = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [hu.2])
      dsimp [γv_raw, g₁]
      rw [hs11, hs30, mul_one, mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
        add_zero, ← hw_form]
    have hev_x : γx =ᶠ[𝓝 t] fun u ↦ (y₀ + w) + (L * s₂ u) • w := by
      filter_upwards [hev_v] with u hu
      dsimp [γx, γy]; rw [hu]; abel
    have hdv : deriv γv_raw t = 0 := ((hasDerivAt_const t w).congr_of_eventuallyEq hev_v).deriv
    have hs2_d : HasDerivAt s₂ (3 * deriv Real.smoothTransition (3 * t - 1)) t := hs_d 3 1 t
    have hdx : deriv γx t = (L * (3 * deriv Real.smoothTransition (3 * t - 1))) • w := by
      have h0 : HasDerivAt (fun u ↦ (y₀ + w) + (L * s₂ u) • w)
          ((L * (3 * deriv Real.smoothTransition (3 * t - 1))) • w) t :=
        ((hs2_d.const_mul L).smul_const w).const_add (y₀ + w)
      exact (h0.congr_of_eventuallyEq hev_x).deriv
    have hnorm : ‖deriv γx t‖ = L * (3 * deriv Real.smoothTransition (3 * t - 1)) := by
      rw [hdx, norm_smul, hw_n, mul_one, Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg hL_nn (mul_nonneg (by norm_num) (deriv_smoothTransition_nonneg _))
    exact ⟨hdx, hdv, hev_v.eq_of_nhds, hnorm⟩
  have hst3 : ∀ t : ℝ, (2 / 3 : ℝ) < t →
      deriv γx t = (α₃ * (3 * deriv Real.smoothTransition (3 * t - 2))) •
        (-Real.sin (α₃ * s₃ t) • w + Real.cos (α₃ * s₃ t) • e₃) ∧
      deriv γv_raw t = deriv γx t ∧
      ⟪deriv γx t, γv_raw t⟫ = 0 ∧
      ‖deriv γx t‖ = α₃ * (3 * deriv Real.smoothTransition (3 * t - 2)) := fun t ht ↦ by
    let g₃ : ℝ → BikeSpace n := fun u ↦
      Real.cos (α₃ * s₃ u) • w + Real.sin (α₃ * s₃ u) • e₃
    have hev_v : γv_raw =ᶠ[𝓝 t] g₃ := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      rw [Set.mem_Ioi] at hu
      have hs11 : s₁ u = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      dsimp [γv_raw, g₁, g₃]; rw [hs11, mul_one, ← hw_form]
    have hev_x : γx =ᶠ[𝓝 t] fun u ↦ y₁ + g₃ u := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      rw [Set.mem_Ioi] at hu
      have hs11 : s₁ u = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have hs21 : s₂ u = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      dsimp [γx, γy, γv_raw, g₁, g₃]
      rw [hs11, hs21, mul_one, mul_one, ← hw_form, ← hw_eq]
      abel
    have hs3_d : HasDerivAt s₃ (3 * deriv Real.smoothTransition (3 * t - 2)) t := hs_d 3 2 t
    have hg3_d : HasDerivAt g₃
        ((α₃ * (3 * deriv Real.smoothTransition (3 * t - 2))) •
          (-Real.sin (α₃ * s₃ t) • w + Real.cos (α₃ * s₃ t) • e₃)) t := by
      have hc := (Real.hasDerivAt_cos (α₃ * s₃ t)).comp t (hs3_d.const_mul α₃)
      have hs := (Real.hasDerivAt_sin (α₃ * s₃ t)).comp t (hs3_d.const_mul α₃)
      refine ((hc.smul_const w).add (hs.smul_const e₃)).congr_deriv ?_
      rw [smul_add, smul_smul, smul_smul]
      congr 1 <;> congr 1 <;> ring
    have hdv : deriv γv_raw t = (α₃ * (3 * deriv Real.smoothTransition (3 * t - 2))) •
        (-Real.sin (α₃ * s₃ t) • w + Real.cos (α₃ * s₃ t) • e₃) :=
      (hg3_d.congr_of_eventuallyEq hev_v).deriv
    have hdx : deriv γx t = (α₃ * (3 * deriv Real.smoothTransition (3 * t - 2))) •
        (-Real.sin (α₃ * s₃ t) • w + Real.cos (α₃ * s₃ t) • e₃) := by
      have h0 : HasDerivAt (fun u ↦ y₁ + g₃ u)
          ((α₃ * (3 * deriv Real.smoothTransition (3 * t - 2))) •
            (-Real.sin (α₃ * s₃ t) • w + Real.cos (α₃ * s₃ t) • e₃)) t :=
        hg3_d.const_add y₁
      exact (h0.congr_of_eventuallyEq hev_x).deriv
    have hgv : γv_raw t = g₃ t := hev_v.eq_of_nhds
    have horth : ⟪deriv γx t, γv_raw t⟫ = 0 := by
      rw [hdx, hgv, real_inner_smul_left]
      dsimp [g₃]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw_n, he₃_n, one_pow, hw₃, he₃w]
      ring
    have hnorm : ‖deriv γx t‖ = α₃ * (3 * deriv Real.smoothTransition (3 * t - 2)) := by
      have hu_n : ‖-Real.sin (α₃ * s₃ t) • w + Real.cos (α₃ * s₃ t) • e₃‖ = 1 := by
        have hsq : ‖-Real.sin (α₃ * s₃ t) • w + Real.cos (α₃ * s₃ t) • e₃‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
            real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
            real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
            real_inner_self_eq_norm_sq, hw_n, he₃_n, one_pow, hw₃, he₃w]
          linarith [Real.sin_sq_add_cos_sq (α₃ * s₃ t)]
        nlinarith [norm_nonneg (-Real.sin (α₃ * s₃ t) • w + Real.cos (α₃ * s₃ t) • e₃)]
      rw [hdx, norm_smul, hu_n, mul_one, Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg hα₃0 (mul_nonneg (by norm_num) (deriv_smoothTransition_nonneg _))
    exact ⟨hdx, hdv.trans hdx.symm, horth, hnorm⟩
  -- No-skid holds everywhere by density of `ℝ \ {1/3, 2/3}` and continuity of the derivatives
  have hnoskid : ∀ t : ℝ,
      deriv γv_raw t = deriv γx t - ⟪deriv γx t, γv_raw t⟫ • γv_raw t := by
    let F : ℝ → BikeSpace n := fun t ↦
      deriv γv_raw t - (deriv γx t - ⟪deriv γx t, γv_raw t⟫ • γv_raw t)
    have hF_c : Continuous F := by
      have hdx_c : Continuous (deriv γx) := (ContDiff.deriv' (n := 1) hγx_cd).continuous
      have hdv_c : Continuous (deriv γv_raw) := (ContDiff.deriv' (n := 1) hγv_cd).continuous
      have hinn_c : Continuous (fun t ↦ ⟪deriv γx t, γv_raw t⟫) :=
        Continuous.inner hdx_c hγv_cd.continuous
      exact hdv_c.sub (hdx_c.sub (hinn_c.smul hγv_cd.continuous))
    have hF_off : ∀ t : ℝ, t ≠ (1 / 3 : ℝ) → t ≠ (2 / 3 : ℝ) → F t = 0 := fun t h1 h2 ↦ by
      dsimp [F]
      rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
      · obtain ⟨_, hdv, horth, _⟩ := hst1 t hlt1
        rw [hdv, horth, zero_smul, sub_zero, sub_self]
      · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
        · obtain ⟨hdx, hdv, hgv, _⟩ := hst2 t ⟨hgt1, hlt2⟩
          rw [hdv, hdx, hgv, real_inner_smul_left, real_inner_self_eq_norm_sq, hw_n, one_pow,
            mul_one, sub_self, sub_self]
        · obtain ⟨_, hdv, horth, _⟩ := hst3 t hgt2
          rw [hdv, horth, zero_smul, sub_zero, sub_self]
    have hdense : Dense ({t : ℝ | t ≠ (1 / 3 : ℝ) ∧ t ≠ (2 / 3 : ℝ)}) := by
      rw [Metric.dense_iff]
      intro t r hr
      let δ := min (r / 4) (1 / 12 : ℝ)
      have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
      by_cases h1 : t + δ ≠ 1 / 3 ∧ t + δ ≠ 2 / 3
      · refine ⟨t + δ, ?_, h1⟩
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
        linarith [min_le_left (r / 4) (1 / 12 : ℝ)]
      · refine ⟨t - δ, ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
          linarith [min_le_left (r / 4) (1 / 12 : ℝ)]
        · have hδ_le : δ ≤ 1 / 12 := min_le_right _ _
          constructor <;> intro heq <;>
            (rcases not_and_or.mp h1 with h' | h' <;> (rw [not_not] at h'; linarith))
    intro t
    have hFt0 : F t = 0 := by
      by_contra hne
      have hev := hF_c.continuousAt.eventually_ne hne
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨r, hr, hball⟩ := hev
      obtain ⟨u, huB, huS⟩ := Metric.dense_iff.mp hdense t r hr
      exact hball huB (hF_off u huS.1 huS.2)
    exact sub_eq_zero.mp hFt0
  have hpath : IsBicyclePathOn γx γv (Icc 0 1) := by
    rw [isBicyclePathOn_iff]
    refine ⟨(hγx_cd.of_le (by norm_num)).contDiffOn, (hγv_cd.of_le (by norm_num)).contDiffOn,
      fun t ht ↦ ?_⟩
    have hdx_w : derivWithin γx (Icc 0 1) t = deriv γx t :=
      ((hγx_cd.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht)
    have hdv_w : derivWithin (fun u ↦ (γv u : BikeSpace n)) (Icc 0 1) t = deriv γv_raw t :=
      ((hγv_cd.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [hdx_w, hdv_w]
    exact hnoskid t
  -- Endpoint checks
  have hγv0 : γv 0 = q₀.2 := by
    apply Subtype.ext
    change γv_raw 0 = (q₀.2 : BikeSpace n)
    have hs10 : s₁ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hs30 : s₃ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    dsimp [γv_raw, g₁]; rw [hs10, hs30]; simp [e₁]
  have hγx0 : γx 0 = q₀.1 := by
    have hs20 : s₂ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hv0 : γv_raw 0 = e₁ := congrArg Subtype.val hγv0
    dsimp [γx, γy]; rw [hs20, mul_zero, zero_smul, add_zero, hv0]
    dsimp [y₀, e₁]; rw [backTrack_def]; abel
  have hγv1 : γv 1 = q₁.2 := by
    apply Subtype.ext
    change γv_raw 1 = (q₁.2 : BikeSpace n)
    have hs11 : s₁ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hs31 : s₃ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    dsimp [γv_raw, g₁]; rw [hs11, hs31, mul_one, mul_one, ← hw_form, ← hv₁_form]
  have hγx1 : γx 1 = q₁.1 := by
    have hs21 : s₂ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hv1 : γv_raw 1 = v₁ := congrArg Subtype.val hγv1
    dsimp [γx, γy]; rw [hs21, mul_one, ← hw_eq, hv1]
    dsimp [y₀, y₁, v₁]; rw [backTrack_def, backTrack_def]; abel
  -- Front length bound: `frontLength γx 0 1 = α₁ + L + α₃ ≤ L + 2 π`
  have hlen : frontLength γx 0 1 = α₁ + L + α₃ := by
    rw [frontLength_def]
    have hnorm_c : Continuous (fun t ↦ ‖deriv γx t‖) :=
      (ContDiff.deriv' (n := 1) hγx_cd).continuous.norm
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hnorm_c.intervalIntegrable (μ := volume) (a := 0) (b := 1 / 3))
      (hnorm_c.intervalIntegrable (μ := volume) (a := 1 / 3) (b := 2 / 3))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hnorm_c.intervalIntegrable (μ := volume) (a := 0) (b := 2 / 3))
      (hnorm_c.intervalIntegrable (μ := volume) (a := 2 / 3) (b := 1))
    rw [← hsplit2, ← hsplit1]
    have hI1 : ∫ t in (0 : ℝ)..(1 / 3 : ℝ), ‖deriv γx t‖ = α₁ := by
      have hcongr : ∫ t in (0 : ℝ)..(1 / 3 : ℝ), ‖deriv γx t‖ =
          ∫ t in (0 : ℝ)..(1 / 3 : ℝ), α₁ * (3 * deriv Real.smoothTransition (3 * t)) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne_pt : ∀ᵐ t ∂volume, t ≠ (1 / 3 : ℝ) := ae_iff.mpr (by simp)
        filter_upwards [hne_pt] with t hne ht
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at ht
        exact (hst1 t (lt_of_le_of_ne ht.2 hne)).2.2.2
      rw [hcongr]
      have hder : ∀ t ∈ uIcc (0 : ℝ) (1 / 3 : ℝ),
          HasDerivAt (fun u ↦ α₁ * s₁ u) (α₁ * (3 * deriv Real.smoothTransition (3 * t))) t :=
        fun t _ ↦ by simpa [s₁] using (hs_d 3 0 t).const_mul α₁
      have hcont : Continuous (fun t ↦ α₁ * (3 * deriv Real.smoothTransition (3 * t))) :=
        continuous_const.mul (continuous_const.mul
          (((ContDiff.deriv' (n := 1) (Real.smoothTransition.contDiff (n := 2))).continuous).comp
            (continuous_const.mul continuous_id)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 (1 / 3))]
      have hs1_13 : s₁ (1 / 3) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      have hs1_0 : s₁ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      rw [hs1_13, hs1_0]; ring
    have hI2 : ∫ t in (1 / 3 : ℝ)..(2 / 3 : ℝ), ‖deriv γx t‖ = L := by
      have hcongr : ∫ t in (1 / 3 : ℝ)..(2 / 3 : ℝ), ‖deriv γx t‖ =
          ∫ t in (1 / 3 : ℝ)..(2 / 3 : ℝ), L * (3 * deriv Real.smoothTransition (3 * t - 1)) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne_pt : ∀ᵐ t ∂volume, t ≠ (2 / 3 : ℝ) := ae_iff.mpr (by simp)
        filter_upwards [hne_pt] with t hne ht
        rw [Set.uIoc_of_le (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)] at ht
        exact (hst2 t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩).2.2.2
      rw [hcongr]
      have hder : ∀ t ∈ uIcc (1 / 3 : ℝ) (2 / 3 : ℝ),
          HasDerivAt (fun u ↦ L * s₂ u) (L * (3 * deriv Real.smoothTransition (3 * t - 1))) t :=
        fun t _ ↦ (hs_d 3 1 t).const_mul L
      have hcont : Continuous (fun t ↦ L * (3 * deriv Real.smoothTransition (3 * t - 1))) :=
        continuous_const.mul (continuous_const.mul
          (((ContDiff.deriv' (n := 1) (Real.smoothTransition.contDiff (n := 2))).continuous).comp
            ((continuous_const.mul continuous_id).sub continuous_const)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        (hcont.intervalIntegrable (1 / 3) (2 / 3))]
      have hs2_23 : s₂ (2 / 3) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      have hs2_13 : s₂ (1 / 3) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      rw [hs2_23, hs2_13]; ring
    have hI3 : ∫ t in (2 / 3 : ℝ)..(1 : ℝ), ‖deriv γx t‖ = α₃ := by
      have hcongr : ∫ t in (2 / 3 : ℝ)..(1 : ℝ), ‖deriv γx t‖ =
          ∫ t in (2 / 3 : ℝ)..(1 : ℝ), α₃ * (3 * deriv Real.smoothTransition (3 * t - 2)) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with t ht
        rw [Set.uIoc_of_le (by norm_num : (2 / 3 : ℝ) ≤ 1)] at ht
        exact (hst3 t ht.1).2.2.2
      rw [hcongr]
      have hder : ∀ t ∈ uIcc (2 / 3 : ℝ) (1 : ℝ),
          HasDerivAt (fun u ↦ α₃ * s₃ u) (α₃ * (3 * deriv Real.smoothTransition (3 * t - 2))) t :=
        fun t _ ↦ (hs_d 3 2 t).const_mul α₃
      have hcont : Continuous (fun t ↦ α₃ * (3 * deriv Real.smoothTransition (3 * t - 2))) :=
        continuous_const.mul (continuous_const.mul
          (((ContDiff.deriv' (n := 1) (Real.smoothTransition.contDiff (n := 2))).continuous).comp
            ((continuous_const.mul continuous_id).sub continuous_const)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable (2 / 3) 1)]
      have hs3_1 : s₃ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      have hs3_23 : s₃ (2 / 3) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      rw [hs3_1, hs3_23]; ring
    rw [hI1, hI2, hI3]
  exact ⟨γx, γv, hpath, hγx0, hγv0, hγx1, hγv1, by linarith⟩

/-! ### 2. Proposition `prop:global` (`main.tex:1337-1363`) -/

/-- **Proposition `prop:global` (`main.tex:1337-1363`)**: a quasi-periodic non-linear unit-speed
bicycle path `(x, v)` in `ℝ^n` (`2 ≤ n`) — satisfying `x(t + T) = M(x(t))` for some `T > 0` and
some Euclidean isometry `M` — is **not** a global minimizer (`IsGlobalMinimizer`). -/
theorem prop_global {n : ℕ} (hn : 2 ≤ n) {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    (hunit : IsUnitSpeedBicyclePath x v) (hnl : IsNonLinearCurve x)
    {T : ℝ} (hT : 0 < T) (M : BikeSpace n ≃ᵃⁱ[ℝ] BikeSpace n)
    (hqp : ∀ t : ℝ, x (t + T) = M (x t)) :
    ¬ IsGlobalMinimizer x v := by
  intro hmin
  have hbp := (isUnitSpeedBicyclePath_iff.mp hunit).1
  have hspd := (isUnitSpeedBicyclePath_iff.mp hunit).2
  have hx_cd : ContDiff ℝ 1 x := (isBicyclePath_iff.mp hbp).1
  have hdx_c : Continuous (deriv x) := (ContDiff.deriv' (n := 0) hx_cd).continuous
  -- Step 1: find `t₀ : ℝ` such that `‖x (t₀ + T) - x t₀‖ < T`
  have hstrict : ∃ t₀ : ℝ, ‖x (t₀ + T) - x t₀‖ < T := by
    by_contra hall
    push Not at hall
    have hconst_on : ∀ t : ℝ, ∃ u : BikeSpace n, ∀ s ∈ Icc t (t + T), deriv x s = u := fun t ↦ by
      have hle_T : ‖x (t + T) - x t‖ ≤ T := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := t + T)
          (fun s _ ↦ (hx_cd.differentiable one_ne_zero s).hasDerivAt)
          (hdx_c.intervalIntegrable t (t + T))
        rw [← hftc]
        calc ‖∫ s in t..(t + T), deriv x s‖
            ≤ ∫ s in t..(t + T), ‖deriv x s‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ = ∫ _ in t..(t + T), (1 : ℝ) :=
              intervalIntegral.integral_congr fun s _ ↦ hspd s
          _ = T := by simp
      have heq_T : ‖x (t + T) - x t‖ = T := le_antisymm hle_T (hall t)
      let u : BikeSpace n := T⁻¹ • (x (t + T) - x t)
      have hu_n : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hT, heq_T, inv_mul_cancel₀ hT.ne']
      have hint0 : ∫ s in t..(t + T), (1 - ⟪deriv x s, u⟫) = 0 := by
        have hcont : Continuous (fun s ↦ ⟪deriv x s, u⟫) := hdx_c.inner continuous_const
        have hftc : ∫ s in t..(t + T), ⟪deriv x s, u⟫ = ⟪x (t + T) - x t, u⟫ := by
          have hd : ∀ s ∈ uIcc t (t + T), HasDerivAt (fun r ↦ ⟪x r, u⟫) ⟪deriv x s, u⟫ s :=
            fun s _ ↦ by
              simpa using ((hx_cd.differentiable one_ne_zero s).hasDerivAt).inner ℝ
                (hasDerivAt_const s u)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              (hcont.intervalIntegrable t (t + T)), inner_sub_left]
        rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable t (t + T))
            (hcont.intervalIntegrable t (t + T)), hftc]
        have hu_dot : ⟪x (t + T) - x t, u⟫ = T := by
          dsimp [u]
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, heq_T]
          field_simp [hT.ne']
        simp [hu_dot]
      have hnn : ∀ s : ℝ, 0 ≤ 1 - ⟪deriv x s, u⟫ := fun s ↦ by
        have h := real_inner_le_norm (deriv x s) u
        rw [hspd s, hu_n, mul_one] at h; linarith
      have hzero_on : ∀ s ∈ Icc t (t + T), 1 - ⟪deriv x s, u⟫ = 0 := fun s hs ↦ by
        by_contra hne
        have hpos : 0 < 1 - ⟪deriv x s, u⟫ := lt_of_le_of_ne (hnn s) (Ne.symm hne)
        have hcont_sub : Continuous (fun r ↦ 1 - ⟪deriv x r, u⟫) :=
          continuous_const.sub (hdx_c.inner continuous_const)
        have hipos : 0 < ∫ r in t..(t + T), (1 - ⟪deriv x r, u⟫) :=
          intervalIntegral.integral_pos (by linarith) hcont_sub.continuousOn
            (fun r _ ↦ hnn r) ⟨s, hs, hpos⟩
        linarith
      refine ⟨u, fun s hs ↦ ?_⟩
      have hdot : ⟪deriv x s, u⟫ = 1 := by linarith [hzero_on s hs]
      have hsq0 : ‖deriv x s - u‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hspd s, hu_n, hdot]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    -- Overlapping `[kT, (k+1)T]` intervals force `deriv x s = deriv x 0`, contradicting `hnl`
    have hdx_const : ∀ s : ℝ, deriv x s = deriv x 0 := by
      have hstep : ∀ k : ℤ, ∀ s ∈ Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T),
          deriv x s = deriv x ((k : ℝ) * T) := fun k s hs ↦ by
        obtain ⟨u, hu⟩ := hconst_on ((k : ℝ) * T)
        have h1 := hu s (by simpa [add_mul, one_mul] using hs)
        have h0 := hu ((k : ℝ) * T) ⟨le_rfl, by linarith⟩
        exact h1.trans h0.symm
      have hgrid : ∀ k : ℤ, deriv x ((k : ℝ) * T) = deriv x 0 := fun k ↦ by
        induction k using Int.induction_on with
        | zero => simp
        | succ m ih =>
          have h1 := hstep (m : ℤ) (((m : ℝ) + 1) * T)
            ⟨by push_cast; nlinarith, by push_cast; linarith⟩
          have harg : (((m : ℤ) + 1 : ℤ) : ℝ) * T = ((m : ℝ) + 1) * T := by push_cast; ring
          rw [harg]
          exact h1.trans ih
        | pred m ih =>
          have h1 := hstep (-(m : ℤ) - 1) (-(m : ℝ) * T)
            ⟨by push_cast; nlinarith, by push_cast; linarith⟩
          have h2 : deriv x ((-(m : ℤ) - 1 : ℤ) * T) = deriv x (-(m : ℝ) * T) := by
            push_cast at h1 ⊢; exact h1.symm
          exact h2.trans (by push_cast at ih ⊢; exact ih)
      intro s
      let k : ℤ := ⌊s / T⌋
      have hk1 : (k : ℝ) * T ≤ s := (le_div_iff₀ hT).mp (Int.floor_le (s / T))
      have hk2 : s ≤ ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (s / T)) |>.le
      exact (hstep k s ⟨hk1, hk2⟩).trans (hgrid k)
    apply (isNonLinearCurve_iff.mp hnl)
    refine ⟨x 0, deriv x 0, fun t ↦ ⟨t, ?_⟩⟩
    have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ x r - (x 0 + r • deriv x 0)) 0 s := fun s ↦ by
      have h1 := (hx_cd.differentiable one_ne_zero s).hasDerivAt
      rw [hdx_const s] at h1
      have h2 := (hasDerivAt_const s (x 0)).add ((hasDerivAt_id s).smul_const (deriv x 0))
      exact (h1.sub h2).congr_deriv (by simp)
    have hc := is_const_of_deriv_eq_zero
      (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
    simp only [zero_smul, add_zero, sub_self] at hc
    exact sub_eq_zero.mp hc
  obtain ⟨t₀, ht₀⟩ := hstrict
  let L : ℝ := ‖x (t₀ + T) - x t₀‖
  have hL_lt : L < T := ht₀
  -- Step 2: by quasi-periodicity, `‖x (t₀ + m * T) - x t₀‖ ≤ m * L` for all `m : ℕ`
  have hchord : ∀ m : ℕ, ‖x (t₀ + (m : ℝ) * T) - x t₀‖ ≤ (m : ℝ) * L := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      have hstep : ‖x (t₀ + ((k + 1 : ℕ) : ℝ) * T) - x (t₀ + (k : ℝ) * T)‖ = L := by
        have hstep_eq : ∀ j : ℕ, ‖x (t₀ + (j : ℝ) * T + T) - x (t₀ + (j : ℝ) * T)‖ = L := fun j ↦ by
          induction j with
          | zero => simp [L]
          | succ r ihr =>
            have h1 : t₀ + ((r + 1 : ℕ) : ℝ) * T + T = (t₀ + (r : ℝ) * T + T) + T := by
              push_cast; ring
            have h2 : t₀ + ((r + 1 : ℕ) : ℝ) * T = (t₀ + (r : ℝ) * T) + T := by
              push_cast; ring
            have hx1 : x (t₀ + ((r + 1 : ℕ) : ℝ) * T + T) = M (x (t₀ + (r : ℝ) * T + T)) := by
              rw [h1, hqp]
            have hx2 : x (t₀ + ((r + 1 : ℕ) : ℝ) * T) = M (x (t₀ + (r : ℝ) * T)) := by
              rw [h2, hqp]
            rw [hx1, hx2, ← dist_eq_norm, M.isometry.dist_eq, dist_eq_norm]
            exact ihr
        have harg : t₀ + ((k + 1 : ℕ) : ℝ) * T = t₀ + (k : ℝ) * T + T := by push_cast; ring
        rw [harg]; exact hstep_eq k
      calc ‖x (t₀ + ((k + 1 : ℕ) : ℝ) * T) - x t₀‖
          = ‖(x (t₀ + ((k + 1 : ℕ) : ℝ) * T) - x (t₀ + (k : ℝ) * T)) +
              (x (t₀ + (k : ℝ) * T) - x t₀)‖ := by abel_nf
        _ ≤ ‖x (t₀ + ((k + 1 : ℕ) : ℝ) * T) - x (t₀ + (k : ℝ) * T)‖ +
              ‖x (t₀ + (k : ℝ) * T) - x t₀‖ := norm_add_le _ _
        _ ≤ L + (k : ℝ) * L := by rw [hstep]; linarith
        _ = ((k + 1 : ℕ) : ℝ) * L := by push_cast; ring
  -- Step 3: pick `m : ℕ` large enough that `m * L + 2 + 2 * π < m * T`
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 + 2 * Real.pi) / (T - L))
  have hm_ineq : (m : ℝ) * L + 2 + 2 * Real.pi < (m : ℝ) * T := by
    have h1 := (div_lt_iff₀ (sub_pos.mpr hL_lt)).mp hm
    linarith
  let t₁ := t₀ + (m : ℝ) * T
  have ht01 : t₀ ≤ t₁ := by dsimp [t₁]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨γx, γv, hγ_path, hγx0, hγv0, hγx1, hγv1, hγ_len⟩ :=
    exists_smooth_shortcut hn (x t₀, v t₀) (x t₁, v t₁)
  -- Bound `‖backTrack (x t₁, v t₁) - backTrack (x t₀, v t₀)‖ ≤ m * L + 2`
  have hback_le : ‖backTrack (x t₁, v t₁) - backTrack (x t₀, v t₀)‖ ≤ (m : ℝ) * L + 2 := by
    have hde : backTrack (x t₁, v t₁) - backTrack (x t₀, v t₀) =
        (x t₁ - x t₀) + ((v t₀ : BikeSpace n) - (v t₁ : BikeSpace n)) := by
      simp only [backTrack_def]; abel
    rw [hde]
    calc ‖(x t₁ - x t₀) + ((v t₀ : BikeSpace n) - (v t₁ : BikeSpace n))‖
        ≤ ‖x t₁ - x t₀‖ + ‖(v t₀ : BikeSpace n) - (v t₁ : BikeSpace n)‖ := norm_add_le _ _
      _ ≤ (m : ℝ) * L + (‖(v t₀ : BikeSpace n)‖ + ‖(v t₁ : BikeSpace n)‖) := by
          linarith [hchord m, norm_sub_le (v t₀ : BikeSpace n) (v t₁ : BikeSpace n)]
      _ = (m : ℝ) * L + 2 := by rw [norm_bikeSphere_coe, norm_bikeSphere_coe]; ring
  have hlen_lt : frontLength γx 0 1 < frontLength x t₀ t₁ := by
    have hfx : frontLength x t₀ t₁ = (m : ℝ) * T := by
      rw [frontLength_def]
      have h1 : ∫ t in t₀..t₁, ‖deriv x t‖ = ∫ _ in t₀..t₁, (1 : ℝ) :=
        intervalIntegral.integral_congr fun t _ ↦ hspd t
      rw [h1]; dsimp [t₁]; simp
    linarith
  -- Contradict `IsGlobalMinimizer`: `bikeCCDist ≤ frontLength γx 0 1 < frontLength x t₀ t₁`
  have hcc_le : bikeCCDist (x t₀, v t₀) (x t₁, v t₁) ≤ ENNReal.ofReal (frontLength γx 0 1) := by
    rw [bikeCCDist_def]
    exact iInf_le_of_le γx <| iInf_le_of_le γv <| iInf_le_of_le hγ_path <|
      iInf_le_of_le hγx0 <| iInf_le_of_le hγv0 <| iInf_le_of_le hγx1 <| iInf_le_of_le hγv1 le_rfl
  have hcc_eq : ENNReal.ofReal (frontLength x t₀ t₁) = bikeCCDist (x t₀, v t₀) (x t₁, v t₁) :=
    (isGlobalMinimizer_iff.mp hmin).2 t₀ t₁ ht01
  have hle_enn : ENNReal.ofReal (frontLength x t₀ t₁) ≤ ENNReal.ofReal (frontLength γx 0 1) :=
    hcc_eq ▸ hcc_le
  have hle_real : frontLength x t₀ t₁ ≤ frontLength γx 0 1 :=
    (ENNReal.ofReal_le_ofReal_iff (frontLength_nonneg γx zero_le_one)).mp hle_enn
  linarith

/-- **Global-minimizer exclusion for periodic/antiperiodic bicycling geodesics**
(`main.tex:288`, `1333-1336`): every non-linear unit-speed normal bicycling geodesic in `ℝ³` with
`a > 0` and `(a, b) ≠ (1, 0)` (that is, neither a straight line nor an Euler soliton) is **not**
a global minimizer. -/
theorem not_isGlobalMinimizer_of_bikeGeodesic_periodic {x v p r N B : ℝ → EuclideanR3}
    {κ τ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hne : a ≠ 1 ∨ b ≠ 0)
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hnl : IsNonLinearCurve x) (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    (ha_eq : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2)
    (hb_eq : b = tripleProduct3 (p 0) (v 0) (deriv x 0)) :
    let vS : ℝ → BikeSphere 3 := fun t ↦ ⟨v t, by
      rw [Metric.mem_sphere, dist_zero_right]; exact ((isNormalBikeHam_iff.mp h).2.2.2.2 t).1⟩
    ¬ IsGlobalMinimizer x vS := by
  intro vS
  obtain ⟨M, ⟨_, hMx, _, _⟩, _⟩ := prop_mono ha hne h hspd hnl hf ha_eq hb_eq
  let T := 2 * TauCeti.Real.legendreK (monodromyModulus a b) / monodromyOmega a b
  have hT_pos : 0 < T := div_pos
    (mul_pos two_pos (TauCeti.Real.legendreK_pos (monodromyModulus_sq_lt_one ha.le hne)))
    (monodromyOmega_pos ha.le b)
  have hunit : IsUnitSpeedBicyclePath x vS :=
    isUnitSpeedBicyclePath_iff.mpr ⟨(isNormalBikeHam_implies_isBicyclePath h).1, hspd⟩
  exact prop_global (by omega : 2 ≤ 3) hunit hnl hT_pos M (fun t ↦ (hMx t).symm)

end

end Papers.arxiv_2208_11242
