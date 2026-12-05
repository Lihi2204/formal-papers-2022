module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. A. Nauryz, "Nonlinear Stefan Problem for
   one-phase generalized heat equation with heat flux and convective boundary condition",
   arXiv:2207.09104 (2022-07-19), https://arxiv.org/abs/2207.09104. Original paper copyright (c)
   2022 T. A. Nauryz, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original author is implied. See
   README.md.
-/

public import Papers.arxiv_2207_09104.Defs

/-!
# Nonlinear One-Phase Generalized Stefan Problem: Kernel Bounds and Contraction Thresholds

Analytic upper and lower bounds, Lipschitz estimates, monotonicity, asymptotic limits,
contraction thresholds, and melting-front root bounds for the Tirskii kernels and auxiliary
functions introduced in `Papers.arxiv_2207_09104.Defs`.

## Main declarations

- **Interval extension**: `Papers.arxiv_2207_09104.clampExtend`,
  `Papers.arxiv_2207_09104.clampExtend_def`,
  `Papers.arxiv_2207_09104.clampExtend_apply_mem`,
  `Papers.arxiv_2207_09104.continuous_clampExtend`,
  `Papers.arxiv_2207_09104.abs_clampExtend_sub_le`.
- **Gaussian-weighted incomplete gamma integral**:
  `Papers.arxiv_2207_09104.integral_exp_neg_mul_sq_div_rpow`.
- **Tirskii kernel bounds**: `Papers.arxiv_2207_09104.le_tirskiiE`,
  `Papers.arxiv_2207_09104.tirskiiE_le`,
  `Papers.arxiv_2207_09104.le_tirskiiPhi`, `Papers.arxiv_2207_09104.tirskiiPhi_le`.
- **Kernel Lipschitz bounds**: `Papers.arxiv_2207_09104.abs_tirskiiE_sub_le`,
  `Papers.arxiv_2207_09104.abs_tirskiiE_sub_le_C`,
  `Papers.arxiv_2207_09104.abs_tirskiiPhi_sub_le`,
  `Papers.arxiv_2207_09104.abs_tirskiiPhi_sub_le_C`, `Papers.arxiv_2207_09104.phiTilde_nonneg`,
  `Papers.arxiv_2207_09104.phiTilde_mono`.
- **Contraction threshold analysis**: `Papers.arxiv_2207_09104.continuousOn_phiTilde`,
  `Papers.arxiv_2207_09104.strictMonoOn_phiTilde`,
  `Papers.arxiv_2207_09104.tendsto_phiTilde_atTop`,
  `Papers.arxiv_2207_09104.phiTilde_eq_zero_of_const`,
  `Papers.arxiv_2207_09104.epsHeatFlux_nonneg`,
  `Papers.arxiv_2207_09104.continuousOn_epsHeatFlux`,
  `Papers.arxiv_2207_09104.strictMonoOn_epsHeatFlux`,
  `Papers.arxiv_2207_09104.tendsto_epsHeatFlux_atTop`,
  `Papers.arxiv_2207_09104.epsHeatFlux_eq_zero_of_const`,
  `Papers.arxiv_2207_09104.existsUnique_xiStar_heatFlux`,
  `Papers.arxiv_2207_09104.epsHeatFlux_lt_one_of_lt_xiStar`,
  `Papers.arxiv_2207_09104.epsConvective_denom_ge_one`,
  `Papers.arxiv_2207_09104.epsConvective_nonneg`,
  `Papers.arxiv_2207_09104.continuousOn_epsConvective`,
  `Papers.arxiv_2207_09104.tendsto_epsConvective_atTop`,
  `Papers.arxiv_2207_09104.epsConvective_eq_zero_of_const`,
  `Papers.arxiv_2207_09104.exists_xiStar_convective`.
- **Envelope functions and melting-front roots**: `Papers.arxiv_2207_09104.phiLower_pos`,
  `Papers.arxiv_2207_09104.phiUpper_pos`, `Papers.arxiv_2207_09104.continuous_phiLower`,
  `Papers.arxiv_2207_09104.continuous_phiUpper`,
  `Papers.arxiv_2207_09104.strictAntiOn_phiLower`,
  `Papers.arxiv_2207_09104.strictAntiOn_phiUpper`,
  `Papers.arxiv_2207_09104.tendsto_phiLower_atTop`,
  `Papers.arxiv_2207_09104.tendsto_phiUpper_atTop`,
  `Papers.arxiv_2207_09104.phiLower_le_phiUpper`,
  `Papers.arxiv_2207_09104.existsUnique_root_phiLower`,
  `Papers.arxiv_2207_09104.existsUnique_root_phiUpper`,
  `Papers.arxiv_2207_09104.root_phiLower_le_root_phiUpper`,
  `Papers.arxiv_2207_09104.exists_roots_phiLower_phiUpper`.

## Source correspondence

- Section 3 (`\label{lem1}`, `\eqref{36}`): `le_tirskiiE`, `tirskiiE_le`.
- Section 3: `integral_exp_neg_mul_sq_div_rpow`, `le_tirskiiPhi`,
  `tirskiiPhi_le`.
- Section 3: `abs_tirskiiE_sub_le`, `abs_tirskiiE_sub_le_C`.
- Section 3 (`\label{lem4}`, `\eqref{37}`): `abs_tirskiiPhi_sub_le`, `phiTilde_mono`,
  `abs_tirskiiPhi_sub_le_C`.
- Section 3: `existsUnique_xiStar_heatFlux`,
  `epsHeatFlux_lt_one_of_lt_xiStar`, `exists_xiStar_convective`.
- Section 3 (`\label{lem5}`, `\eqref{40}`–`\eqref{44}`, `\eqref{eq1}`):
  `phiLower_le_phiUpper`, `existsUnique_root_phiLower`, `existsUnique_root_phiUpper`,
  `root_phiLower_le_root_phiUpper`, `exists_roots_phiLower_phiUpper`.

## Formalization Notes

- `\label{lem2}` (`main.tex`): omits the `\alpha_0^\nu` prefactor and keeps `a` with exponent
  `-1/2` instead of `(\nu - 1)/2` (`le_tirskiiPhi`, `tirskiiPhi_le`).
- `\label{lem3}` and `\label{lem4}` (`main.tex`): the proof of `\label{lem3}` omits a `1/a`
  factor in an intermediate bound, and the proof of `\label{lem4}` writes `E(\eta, u)` in place of
  `E(s, u)` inside the integral (`abs_tirskiiE_sub_le`, `abs_tirskiiPhi_sub_le`).
- `\label{th4}` (`main.tex`): asserts uniqueness of `\xi_c^*` from monotonicity of
  `\widehat{\varepsilon}` without proving monotonicity of the ratio; `exists_xiStar_convective`
  instead extracts the first threshold `sInf {z | α₀ < z ∧ 1 ≤ epsConvective ... z}`.
- `\label{lem6}` / `\eqref{eq1}` (`main.tex`): writes `\phi_2(\xi^*) < \xi^*` instead of
  `\phi_2(\xi^*) < (\xi^*)^{\nu + 1}`, omits the lower-endpoint hypothesis
  `\alpha_0^{\nu + 1} < \phi_1(\alpha_0) = C_0`, and states strict `\xi_1 < \xi_2` even when
  `L_m = L_M` and `N_m = N_M` (`existsUnique_root_phiLower`, `existsUnique_root_phiUpper`,
  `root_phiLower_le_root_phiUpper`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09104

open Filter MeasureTheory Set

open scoped Topology

/-! ### 1. Clamped Interval Extensions and Calculus Helpers -/

section ClampAndHelpers

/-- Continuous extension of `f ∈ C(Icc a b, ℝ)` to `ℝ` obtained by clamping the argument to
`[a, b]`. -/
def clampExtend {a b : ℝ} (hab : a ≤ b) (f : C(Icc a b, ℝ)) (x : ℝ) : ℝ :=
  f ⟨min (max x a) b, le_min (le_max_right x a) hab, min_le_right _ b⟩

/-- Definitional formula for `clampExtend`. -/
theorem clampExtend_def {a b : ℝ} (hab : a ≤ b) (f : C(Icc a b, ℝ)) (x : ℝ) :
    clampExtend hab f x =
      f ⟨min (max x a) b, le_min (le_max_right x a) hab, min_le_right _ b⟩ := rfl

@[simp, grind =]
theorem clampExtend_apply_mem {a b : ℝ} (hab : a ≤ b) (f : C(Icc a b, ℝ)) {x : ℝ}
    (hx : x ∈ Icc a b) : clampExtend hab f x = f ⟨x, hx⟩ := by
  rw [clampExtend_def]
  congr 1
  ext
  simp [max_eq_left hx.1, min_eq_left hx.2]

/-- Global continuity of `clampExtend hab f`. -/
theorem continuous_clampExtend {a b : ℝ} (hab : a ≤ b) (f : C(Icc a b, ℝ)) :
    Continuous (clampExtend hab f) := by
  have hmap : Continuous
      (fun x : ℝ ↦ (⟨min (max x a) b, le_min (le_max_right x a) hab,
        min_le_right _ b⟩ : Icc a b)) :=
    ((continuous_id.max continuous_const).min continuous_const).subtype_mk _
  exact f.continuous.comp hmap

/-- Pointwise bound `|clampExtend hab f x - clampExtend hab g x| ≤ ‖f - g‖`. -/
theorem abs_clampExtend_sub_le {a b : ℝ} (hab : a ≤ b) (f g : C(Icc a b, ℝ)) (x : ℝ) :
    |clampExtend hab f x - clampExtend hab g x| ≤ ‖f - g‖ := by
  let pt : Icc a b := ⟨min (max x a) b, le_min (le_max_right x a) hab, min_le_right _ b⟩
  simpa only [clampExtend_def, ← ContinuousMap.sub_apply, Real.norm_eq_abs] using
    (f - g).norm_coe_le_norm pt

private theorem abs_exp_neg_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) (Ici 0) t :=
    fun t _ ↦ ((hasDerivAt_neg t).exp.congr_deriv (by ring)).hasDerivWithinAt
  have hbound : ∀ t ∈ Ici (0 : ℝ), ‖-Real.exp (-t)‖ ≤ (1 : ℝ) := fun t ht ↦ by
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr ht
  have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (mem_Ici.mpr hy) (mem_Ici.mpr hx)
  simpa only [Real.norm_eq_abs, one_mul] using hmvt

private theorem continuousOn_tirskiiE_integrand' {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar α₀ b : ℝ} {u : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hu : ContinuousOn u (Icc α₀ b)) :
    ContinuousOn (fun s ↦ s * (N_star (u s) / L_star (u s))) (Icc α₀ b) :=
  continuousOn_id.mul <|
    (hcoeff.continuous_N.comp_continuousOn hu).div
      (hcoeff.continuous_L.comp_continuousOn hu) fun s _ ↦ (hcoeff.L_pos (u s)).ne'

private theorem continuousOn_tirskiiPhi_integrand' {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar : ℝ} (a ν : ℝ) {α₀ b : ℝ} {u : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (hα₀ : 0 < α₀) (hab : α₀ ≤ b) (hu : ContinuousOn u (Icc α₀ b)) :
    ContinuousOn (fun s ↦ tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s)))
      (Icc α₀ b) := by
  have hE := continuousOn_tirskiiE (a := a) hcoeff hab hu
  have hrpow : ContinuousOn (fun s : ℝ ↦ s ^ ν) (Icc α₀ b) :=
    continuousOn_id.rpow_const fun s hs ↦ Or.inl (hα₀.trans_le hs.1).ne'
  refine hE.div (hrpow.mul (hcoeff.continuous_L.comp_continuousOn hu)) fun s hs ↦ ?_
  exact mul_ne_zero (Real.rpow_pos_of_pos (hα₀.trans_le hs.1) ν).ne' (hcoeff.L_pos (u s)).ne'

private theorem continuousOn_exp_neg_mul_sq_div_rpow {c a b ν : ℝ} (ha : 0 < a) :
    ContinuousOn (fun s : ℝ ↦ Real.exp (-c * s ^ 2) / s ^ ν) (Icc a b) := by
  have hexp : ContinuousOn (fun s : ℝ ↦ Real.exp (-c * s ^ 2)) (Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn
  have hrpow : ContinuousOn (fun s : ℝ ↦ s ^ ν) (Icc a b) :=
    continuousOn_id.rpow_const fun s hs ↦ Or.inl (ha.trans_le hs.1).ne'
  exact hexp.div hrpow fun s hs ↦ (Real.rpow_pos_of_pos (ha.trans_le hs.1) ν).ne'

end ClampAndHelpers

/-! ### 2. Gaussian-Weighted Incomplete Gamma Integral -/

section IncompleteGammaIntegral

/-- Exact evaluation of `∫ s in a..b, exp (-c s^2) / s^ν` via the lower incomplete gamma
function `\gamma((1 - \nu)/2, \cdot)` when `0 < c`, `0 < a ≤ b`, and `\nu < 1`. -/
theorem integral_exp_neg_mul_sq_div_rpow {c a b ν : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) (hν : ν < 1) :
    ∫ s in a..b, Real.exp (-c * s ^ 2) / s ^ ν =
      (1 / 2) * c ^ ((ν - 1) / 2) *
        (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (c * b ^ 2) -
          TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (c * a ^ 2)) := by
  let p : ℝ := (1 - ν) / 2
  have hp : 0 < p := by dsimp [p]; linarith
  let F : ℝ → ℝ := fun s ↦ (1 / 2) * c ^ ((ν - 1) / 2) * TauCeti.lowerIncompleteGamma p (c * s ^ 2)
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt F (Real.exp (-c * s ^ 2) / s ^ ν) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have hs_pos : 0 < s := ha.trans_le hs.1
    have hx_pos : 0 < c * s ^ 2 := mul_pos hc (sq_pos_of_pos hs_pos)
    have hgamma := TauCeti.hasDerivAt_lowerIncompleteGamma hp hx_pos
    have hinner : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (c * (2 * s)) s := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
        (hasDerivAt_pow 2 s).const_mul c
    have hcomp := (hgamma.comp s hinner).const_mul ((1 / 2) * c ^ ((ν - 1) / 2))
    refine hcomp.congr_deriv ?_
    have hpow : (c * s ^ 2) ^ (p - 1) = c ^ (p - 1) * s ^ (2 * (p - 1)) := by
      rw [Real.mul_rpow hc.le (sq_nonneg s), ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]
      simp
    have hc_pow : c ^ ((ν - 1) / 2) * c ^ (p - 1) * c = 1 := by
      nth_rw 3 [← Real.rpow_one c]
      rw [← Real.rpow_add hc, ← Real.rpow_add hc]
      have hexp : (ν - 1) / 2 + (p - 1) + 1 = 0 := by dsimp [p]; ring
      rw [hexp, Real.rpow_zero]
    have hs_pow : s ^ (2 * (p - 1)) * s = (s ^ ν)⁻¹ := by
      nth_rw 2 [← Real.rpow_one s]
      rw [← Real.rpow_add hs_pos]
      have hexp : 2 * (p - 1) + 1 = -ν := by dsimp [p]; ring
      rw [hexp, Real.rpow_neg hs_pos.le]
    rw [hpow]
    calc
      (1 / 2) * c ^ ((ν - 1) / 2) *
          (c ^ (p - 1) * s ^ (2 * (p - 1)) * Real.exp (-(c * s ^ 2)) * (c * (2 * s)))
          = ((1 / 2) * 2) * (c ^ ((ν - 1) / 2) * c ^ (p - 1) * c) *
              (s ^ (2 * (p - 1)) * s) * Real.exp (-c * s ^ 2) := by
            rw [show -(c * s ^ 2) = -c * s ^ 2 by ring]
            ring
      _ = 1 * 1 * (s ^ ν)⁻¹ * Real.exp (-c * s ^ 2) := by
            rw [hc_pow, hs_pow]
            ring
      _ = Real.exp (-c * s ^ 2) / s ^ ν := by
            rw [div_eq_mul_inv]
            ring
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-c * s ^ 2) / s ^ ν) volume a b :=
    (continuousOn_exp_neg_mul_sq_div_rpow ha).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  ring

end IncompleteGammaIntegral

/-! ### 3. Bounds and Lipschitz Estimates for Tirskii Kernels -/

section KernelEstimates

/-- Lower bound for the Tirskii exponential integrating factor `tirskiiE` (`\eqref{36}`). -/
theorem le_tirskiiE {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar a α₀ η : ℝ}
    {u : ℝ → ℝ} (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hα₀ : 0 ≤ α₀) (hη : α₀ ≤ η) :
    Real.exp (-(N_M / (a * L_m)) * (η ^ 2 - α₀ ^ 2)) ≤
      tirskiiE L_star N_star a α₀ η u := by
  rw [tirskiiE_def, Real.exp_le_exp]
  by_cases hint : IntervalIntegrable (fun s ↦ s * (N_star (u s) / L_star (u s))) volume α₀ η
  · have hint_hi : IntervalIntegrable (fun s : ℝ ↦ s * (N_M / L_m)) volume α₀ η :=
      (continuousOn_id.mul continuousOn_const).intervalIntegrable_of_Icc hη
    have hmono : ∫ s in α₀..η, s * (N_star (u s) / L_star (u s)) ≤
        ∫ s in α₀..η, s * (N_M / L_m) := by
      refine intervalIntegral.integral_mono_on hη hint hint_hi fun s hs ↦ ?_
      have hs0 : 0 ≤ s := hα₀.trans hs.1
      have hrat : N_star (u s) / L_star (u s) ≤ N_M / L_m :=
        div_le_div₀ hcoeff.N_M_pos.le (hcoeff.N_le (u s)) hcoeff.L_m_pos (hcoeff.le_L (u s))
      exact mul_le_mul_of_nonneg_left hrat hs0
    have hcalc : ∫ s in α₀..η, s * (N_M / L_m) = (N_M / L_m) * ((η ^ 2 - α₀ ^ 2) / 2) := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      ring
    have hmul : -(2 / a) * ((N_M / L_m) * ((η ^ 2 - α₀ ^ 2) / 2)) ≤
        -(2 / a) * ∫ s in α₀..η, s * (N_star (u s) / L_star (u s)) :=
      mul_le_mul_of_nonpos_left (hmono.trans_eq hcalc)
        (neg_nonpos.mpr (div_nonneg zero_le_two ha.le))
    refine le_trans (le_of_eq ?_) hmul
    field_simp [ha.ne', hcoeff.L_m_pos.ne']
  · rw [intervalIntegral.integral_undef hint, mul_zero, neg_mul, neg_nonpos]
    have hsq : 0 ≤ η ^ 2 - α₀ ^ 2 := by nlinarith
    exact mul_nonneg (div_nonneg hcoeff.N_M_pos.le (mul_pos ha hcoeff.L_m_pos).le) hsq

/-- Upper bound for the Tirskii exponential integrating factor `tirskiiE` (`\eqref{36}`). -/
theorem tirskiiE_le {L_star N_star : ℝ → ℝ} {L_m L_M L_bar N_m N_M N_bar a α₀ η : ℝ}
    {u : ℝ → ℝ} (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hα₀ : 0 ≤ α₀) (hη : α₀ ≤ η) (hu : ContinuousOn u (Icc α₀ η)) :
    tirskiiE L_star N_star a α₀ η u ≤
      Real.exp (-(N_m / (a * L_M)) * (η ^ 2 - α₀ ^ 2)) := by
  rw [tirskiiE_def, Real.exp_le_exp]
  have hint : IntervalIntegrable (fun s ↦ s * (N_star (u s) / L_star (u s))) volume α₀ η :=
    (continuousOn_tirskiiE_integrand' hcoeff hu).intervalIntegrable_of_Icc hη
  have hint_lo : IntervalIntegrable (fun s : ℝ ↦ s * (N_m / L_M)) volume α₀ η :=
    (continuousOn_id.mul continuousOn_const).intervalIntegrable_of_Icc hη
  have hmono : ∫ s in α₀..η, s * (N_m / L_M) ≤
      ∫ s in α₀..η, s * (N_star (u s) / L_star (u s)) := by
    refine intervalIntegral.integral_mono_on hη hint_lo hint fun s hs ↦ ?_
    have hs0 : 0 ≤ s := hα₀.trans hs.1
    have hrat : N_m / L_M ≤ N_star (u s) / L_star (u s) :=
      div_le_div₀ (hcoeff.N_pos (u s)).le (hcoeff.le_N (u s))
        (hcoeff.L_pos (u s)) (hcoeff.L_le (u s))
    exact mul_le_mul_of_nonneg_left hrat hs0
  have hcalc : ∫ s in α₀..η, s * (N_m / L_M) = (N_m / L_M) * ((η ^ 2 - α₀ ^ 2) / 2) := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  have hmul : -(2 / a) * ∫ s in α₀..η, s * (N_star (u s) / L_star (u s)) ≤
      -(2 / a) * ((N_m / L_M) * ((η ^ 2 - α₀ ^ 2) / 2)) :=
    mul_le_mul_of_nonpos_left (hcalc.symm.trans_le hmono)
      (neg_nonpos.mpr (div_nonneg zero_le_two ha.le))
  refine hmul.trans (le_of_eq ?_)
  field_simp [ha.ne', hcoeff.L_M_pos.ne']

private theorem integral_tirskiiPhi_envelope {L_b c ν α₀ η : ℝ}
    (hc : 0 < c) (hα₀ : 0 < α₀) (hη : α₀ ≤ η) (hν : ν < 1) :
    α₀ ^ ν * ∫ s in α₀..η, (Real.exp (α₀ ^ 2 * c) / L_b) * (Real.exp (-c * s ^ 2) / s ^ ν) =
      α₀ ^ ν / (2 * L_b) * Real.exp (α₀ ^ 2 * c) * c ^ ((ν - 1) / 2) *
        (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (η ^ 2 * c) -
          TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * c)) := by
  rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul_sq_div_rpow hc hα₀ hη hν,
    mul_comm c (η ^ 2), mul_comm c (α₀ ^ 2)]
  ring

/-- Lower bound for the Tirskii integral kernel `tirskiiPhi` in terms of the lower incomplete
gamma function. -/
theorem le_tirskiiPhi {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ η : ℝ} {u : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hη : α₀ ≤ η)
    (hu : ContinuousOn u (Icc α₀ η)) :
    α₀ ^ ν / (2 * L_M) * Real.exp (α₀ ^ 2 * N_M / (a * L_m)) *
        (N_M / (a * L_m)) ^ ((ν - 1) / 2) *
        (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (η ^ 2 * N_M / (a * L_m)) -
          TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * N_M / (a * L_m))) ≤
      tirskiiPhi L_star N_star a ν α₀ η u := by
  let c : ℝ := N_M / (a * L_m)
  have hc : 0 < c := div_pos hcoeff.N_M_pos (mul_pos ha hcoeff.L_m_pos)
  have hint : IntervalIntegrable
      (fun s ↦ tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s))) volume α₀ η :=
    (continuousOn_tirskiiPhi_integrand' a ν hcoeff hα₀ hη hu).intervalIntegrable_of_Icc hη
  have hint_lo : IntervalIntegrable
      (fun s ↦ (Real.exp (α₀ ^ 2 * c) / L_M) * (Real.exp (-c * s ^ 2) / s ^ ν)) volume α₀ η :=
    (continuousOn_const.mul (continuousOn_exp_neg_mul_sq_div_rpow hα₀)).intervalIntegrable_of_Icc hη
  have hmono : ∫ s in α₀..η, (Real.exp (α₀ ^ 2 * c) / L_M) * (Real.exp (-c * s ^ 2) / s ^ ν) ≤
      ∫ s in α₀..η, tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s)) := by
    refine intervalIntegral.integral_mono_on hη hint_lo hint fun s hs ↦ ?_
    have hs_pos : 0 < s := hα₀.trans_le hs.1
    have hE := le_tirskiiE hcoeff ha hα₀.le hs.1 (u := u)
    have hnum : Real.exp (α₀ ^ 2 * c) * Real.exp (-c * s ^ 2) ≤
        tirskiiE L_star N_star a α₀ s u := by
      rw [← Real.exp_add, show α₀ ^ 2 * c + -c * s ^ 2 = -c * (s ^ 2 - α₀ ^ 2) by ring]
      exact hE
    have hden : 0 < s ^ ν * L_star (u s) := mul_pos (Real.rpow_pos_of_pos hs_pos ν) (hcoeff.L_pos _)
    have hden_le : s ^ ν * L_star (u s) ≤ s ^ ν * L_M :=
      mul_le_mul_of_nonneg_left (hcoeff.L_le (u s)) (Real.rpow_nonneg hs_pos.le ν)
    calc
      (Real.exp (α₀ ^ 2 * c) / L_M) * (Real.exp (-c * s ^ 2) / s ^ ν)
          = (Real.exp (α₀ ^ 2 * c) * Real.exp (-c * s ^ 2)) / (s ^ ν * L_M) := by ring
      _ ≤ tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s)) :=
          div_le_div₀ (tirskiiE_pos _ _ _ _ _ _).le hnum hden hden_le
  rw [tirskiiPhi_def]
  have hmul := mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hα₀.le ν)
  refine le_trans (le_of_eq ?_) hmul
  simpa only [c, mul_div_assoc] using (integral_tirskiiPhi_envelope (L_b := L_M) hc hα₀ hη hν).symm

/-- Upper bound for the Tirskii integral kernel `tirskiiPhi` in terms of the lower incomplete
gamma function. -/
theorem tirskiiPhi_le {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ η : ℝ} {u : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hη : α₀ ≤ η)
    (hu : ContinuousOn u (Icc α₀ η)) :
    tirskiiPhi L_star N_star a ν α₀ η u ≤
      α₀ ^ ν / (2 * L_m) * Real.exp (α₀ ^ 2 * N_m / (a * L_M)) *
        (N_m / (a * L_M)) ^ ((ν - 1) / 2) *
        (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (η ^ 2 * N_m / (a * L_M)) -
          TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * N_m / (a * L_M))) := by
  let c : ℝ := N_m / (a * L_M)
  have hc : 0 < c := div_pos hcoeff.N_m_pos (mul_pos ha hcoeff.L_M_pos)
  have hint : IntervalIntegrable
      (fun s ↦ tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s))) volume α₀ η :=
    (continuousOn_tirskiiPhi_integrand' a ν hcoeff hα₀ hη hu).intervalIntegrable_of_Icc hη
  have hint_hi : IntervalIntegrable
      (fun s ↦ (Real.exp (α₀ ^ 2 * c) / L_m) * (Real.exp (-c * s ^ 2) / s ^ ν)) volume α₀ η :=
    (continuousOn_const.mul (continuousOn_exp_neg_mul_sq_div_rpow hα₀)).intervalIntegrable_of_Icc hη
  have hmono : ∫ s in α₀..η, tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s)) ≤
      ∫ s in α₀..η, (Real.exp (α₀ ^ 2 * c) / L_m) * (Real.exp (-c * s ^ 2) / s ^ ν) := by
    refine intervalIntegral.integral_mono_on hη hint hint_hi fun s hs ↦ ?_
    have hs_pos : 0 < s := hα₀.trans_le hs.1
    have hE := tirskiiE_le hcoeff ha hα₀.le hs.1 (hu.mono (Icc_subset_Icc le_rfl hs.2))
    have hnum : tirskiiE L_star N_star a α₀ s u ≤
        Real.exp (α₀ ^ 2 * c) * Real.exp (-c * s ^ 2) := by
      rw [← Real.exp_add, show α₀ ^ 2 * c + -c * s ^ 2 = -c * (s ^ 2 - α₀ ^ 2) by ring]
      exact hE
    have hden : 0 < s ^ ν * L_m := mul_pos (Real.rpow_pos_of_pos hs_pos ν) hcoeff.L_m_pos
    have hden_le : s ^ ν * L_m ≤ s ^ ν * L_star (u s) :=
      mul_le_mul_of_nonneg_left (hcoeff.le_L (u s)) (Real.rpow_nonneg hs_pos.le ν)
    calc
      tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s))
          ≤ (Real.exp (α₀ ^ 2 * c) * Real.exp (-c * s ^ 2)) / (s ^ ν * L_m) :=
          div_le_div₀ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hnum hden hden_le
      _ = (Real.exp (α₀ ^ 2 * c) / L_m) * (Real.exp (-c * s ^ 2) / s ^ ν) := by ring
  rw [tirskiiPhi_def]
  have hmul := mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hα₀.le ν)
  refine hmul.trans (le_of_eq ?_)
  simpa only [c, mul_div_assoc] using integral_tirskiiPhi_envelope (L_b := L_m) hc hα₀ hη hν

/-- Lipschitz estimate for `tirskiiE` in `u` on `[α₀, η]`. -/
theorem abs_tirskiiE_sub_le {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a α₀ η D : ℝ} {u v : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hα₀ : 0 ≤ α₀) (hη : α₀ ≤ η)
    (hu : ContinuousOn u (Icc α₀ η)) (hv : ContinuousOn v (Icc α₀ η))
    (huv : ∀ s ∈ Icc α₀ η, |u s - v s| ≤ D) :
    |tirskiiE L_star N_star a α₀ η u - tirskiiE L_star N_star a α₀ η v| ≤
      1 / (a * L_m) * (N_bar + N_M * L_bar / L_m) * (η ^ 2 - α₀ ^ 2) * D := by
  have hint_u : IntervalIntegrable (fun s ↦ s * (N_star (u s) / L_star (u s))) volume α₀ η :=
    (continuousOn_tirskiiE_integrand' hcoeff hu).intervalIntegrable_of_Icc hη
  have hint_v : IntervalIntegrable (fun s ↦ s * (N_star (v s) / L_star (v s))) volume α₀ η :=
    (continuousOn_tirskiiE_integrand' hcoeff hv).intervalIntegrable_of_Icc hη
  have hIu_nonneg : 0 ≤ (2 / a) * ∫ s in α₀..η, s * (N_star (u s) / L_star (u s)) := by
    refine mul_nonneg (div_nonneg zero_le_two ha.le) ?_
    exact intervalIntegral.integral_nonneg hη fun s hs ↦
      mul_nonneg (hα₀.trans hs.1) (div_nonneg (hcoeff.N_pos _).le (hcoeff.L_pos _).le)
  have hIv_nonneg : 0 ≤ (2 / a) * ∫ s in α₀..η, s * (N_star (v s) / L_star (v s)) := by
    refine mul_nonneg (div_nonneg zero_le_two ha.le) ?_
    exact intervalIntegral.integral_nonneg hη fun s hs ↦
      mul_nonneg (hα₀.trans hs.1) (div_nonneg (hcoeff.N_pos _).le (hcoeff.L_pos _).le)
  rw [tirskiiE_def, tirskiiE_def]
  simp only [neg_mul]
  have hmvt := abs_exp_neg_sub_le hIu_nonneg hIv_nonneg
  have hsub : |(2 / a * ∫ s in α₀..η, s * (N_star (u s) / L_star (u s))) -
      (2 / a * ∫ s in α₀..η, s * (N_star (v s) / L_star (v s)))| =
      (2 / a) * |∫ s in α₀..η,
        (s * (N_star (u s) / L_star (u s)) - s * (N_star (v s) / L_star (v s)))| := by
    rw [← mul_sub, abs_mul, abs_of_pos (div_pos zero_lt_two ha),
      intervalIntegral.integral_sub hint_u hint_v]
  have hdiff_int : IntervalIntegrable
      (fun s ↦ |s * (N_star (u s) / L_star (u s)) - s * (N_star (v s) / L_star (v s))|)
      volume α₀ η :=
    ((continuousOn_tirskiiE_integrand' hcoeff hu).sub
      (continuousOn_tirskiiE_integrand' hcoeff hv)).abs.intervalIntegrable_of_Icc hη
  have hconst_int : IntervalIntegrable
      (fun s : ℝ ↦ s * ((1 / L_m) * (N_bar + N_M * L_bar / L_m) * D)) volume α₀ η :=
    (continuousOn_id.mul continuousOn_const).intervalIntegrable_of_Icc hη
  have hpoint : ∫ s in α₀..η,
        |s * (N_star (u s) / L_star (u s)) - s * (N_star (v s) / L_star (v s))| ≤
      ∫ s in α₀..η, s * ((1 / L_m) * (N_bar + N_M * L_bar / L_m) * D) := by
    refine intervalIntegral.integral_mono_on hη hdiff_int hconst_int fun s hs ↦ ?_
    have hs0 : 0 ≤ s := hα₀.trans hs.1
    have hsplit : s * (N_star (u s) / L_star (u s)) - s * (N_star (v s) / L_star (v s)) =
        s * ((N_star (u s) - N_star (v s)) / L_star (u s) +
          N_star (v s) * (L_star (v s) - L_star (u s)) / (L_star (u s) * L_star (v s))) := by
      have hLu : L_star (u s) ≠ 0 := (hcoeff.L_pos (u s)).ne'
      have hLv : L_star (v s) ≠ 0 := (hcoeff.L_pos (v s)).ne'
      field_simp [hLu, hLv]
      ring
    rw [hsplit, abs_mul, abs_of_nonneg hs0]
    refine mul_le_mul_of_nonneg_left ?_ hs0
    have h1 : |(N_star (u s) - N_star (v s)) / L_star (u s)| ≤ N_bar * D / L_m := by
      rw [abs_div, abs_of_pos (hcoeff.L_pos _)]
      refine div_le_div₀ (mul_nonneg hcoeff.N_bar_nonneg ?_) ?_ hcoeff.L_m_pos (hcoeff.le_L _)
      · exact (abs_nonneg _).trans (huv s hs)
      · exact (hcoeff.N_lipschitz (u s) (v s)).trans
          (mul_le_mul_of_nonneg_left (huv s hs) hcoeff.N_bar_nonneg)
    have h2 : |N_star (v s) * (L_star (v s) - L_star (u s)) / (L_star (u s) * L_star (v s))| ≤
        N_M * (L_bar * D) / (L_m * L_m) := by
      rw [abs_div, abs_mul, abs_of_pos (hcoeff.N_pos _),
        abs_of_pos (mul_pos (hcoeff.L_pos _) (hcoeff.L_pos _))]
      have hLuv : |L_star (v s) - L_star (u s)| ≤ L_bar * D := by
        refine (hcoeff.L_lipschitz (v s) (u s)).trans ?_
        rw [abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (huv s hs) hcoeff.L_bar_nonneg
      have hnum : N_star (v s) * |L_star (v s) - L_star (u s)| ≤ N_M * (L_bar * D) :=
        mul_le_mul (hcoeff.N_le (v s)) hLuv (abs_nonneg _) hcoeff.N_M_pos.le
      refine div_le_div₀ (mul_nonneg hcoeff.N_M_pos.le (mul_nonneg hcoeff.L_bar_nonneg ?_))
        hnum (mul_pos hcoeff.L_m_pos hcoeff.L_m_pos) ?_
      · exact (abs_nonneg _).trans (huv s hs)
      · exact mul_le_mul (hcoeff.le_L _) (hcoeff.le_L _) hcoeff.L_m_pos.le (hcoeff.L_pos _).le
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    field_simp [hcoeff.L_m_pos.ne']
  calc
    |Real.exp (-((2 / a) * ∫ s in α₀..η, s * (N_star (u s) / L_star (u s)))) -
        Real.exp (-((2 / a) * ∫ s in α₀..η, s * (N_star (v s) / L_star (v s))))|
        ≤ (2 / a) * |∫ s in α₀..η,
            (s * (N_star (u s) / L_star (u s)) - s * (N_star (v s) / L_star (v s)))| :=
          hmvt.trans_eq hsub
    _ ≤ (2 / a) * ∫ s in α₀..η,
            |s * (N_star (u s) / L_star (u s)) - s * (N_star (v s) / L_star (v s))| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hη)
            (div_nonneg zero_le_two ha.le)
    _ ≤ (2 / a) * ∫ s in α₀..η, s * ((1 / L_m) * (N_bar + N_M * L_bar / L_m) * D) :=
          mul_le_mul_of_nonneg_left hpoint (div_nonneg zero_le_two ha.le)
    _ = 1 / (a * L_m) * (N_bar + N_M * L_bar / L_m) * (η ^ 2 - α₀ ^ 2) * D := by
          rw [intervalIntegral.integral_mul_const, integral_id]
          ring

/-- Specialized Lipschitz estimate for `tirskiiE` on `C(Icc α₀ ξ, ℝ)` via `clampExtend`. -/
theorem abs_tirskiiE_sub_le_C {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a α₀ ξ η : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hα₀ : 0 ≤ α₀) (hξ : α₀ ≤ ξ) (hη : η ∈ Icc α₀ ξ)
    (u v : C(Icc α₀ ξ, ℝ)) :
    |tirskiiE L_star N_star a α₀ η (clampExtend hξ u) -
        tirskiiE L_star N_star a α₀ η (clampExtend hξ v)| ≤
      1 / (a * L_m) * (N_bar + N_M * L_bar / L_m) * (η ^ 2 - α₀ ^ 2) * ‖u - v‖ :=
  abs_tirskiiE_sub_le hcoeff ha hα₀ hη.1 (continuous_clampExtend hξ u).continuousOn
    (continuous_clampExtend hξ v).continuousOn fun s _ ↦ abs_clampExtend_sub_le hξ u v s

private theorem continuousOn_phiTilde_integrand {a ν L_m L_bar N_M N_bar α₀ b : ℝ}
    (hα₀ : 0 < α₀) :
    ContinuousOn
      (fun s : ℝ ↦
        ((1 / a) * (N_bar + N_M * L_bar / L_m) * (s ^ 2 - α₀ ^ 2) + L_bar) * s ^ (-ν))
      (Icc α₀ b) := by
  have hpoly : ContinuousOn
      (fun s : ℝ ↦ (1 / a) * (N_bar + N_M * L_bar / L_m) * (s ^ 2 - α₀ ^ 2) + L_bar)
      (Icc α₀ b) :=
    ((continuousOn_const.mul ((continuousOn_id.pow 2).sub continuousOn_const)).add
      continuousOn_const)
  have hrpow : ContinuousOn (fun s : ℝ ↦ s ^ (-ν)) (Icc α₀ b) :=
    continuousOn_id.rpow_const fun s hs ↦ Or.inl (hα₀.trans_le hs.1).ne'
  exact hpoly.mul hrpow

private theorem phiTilde_eq_integral {a ν L_m L_bar N_M N_bar α₀ η : ℝ}
    (hα₀ : 0 < α₀) (hη : α₀ ≤ η) (hν : ν < 1) :
    phiTilde a ν L_m L_bar N_M N_bar α₀ η =
      α₀ ^ ν / L_m ^ 2 * ∫ s in α₀..η,
        ((1 / a) * (N_bar + N_M * L_bar / L_m) * (s ^ 2 - α₀ ^ 2) + L_bar) * s ^ (-ν) := by
  have h1 : 1 - ν ≠ 0 := by linarith
  have h3 : 3 - ν ≠ 0 := by linarith
  have h_pow1 : -1 < -ν := by linarith
  have h_pow2 : -1 < 2 - ν := by linarith
  have h_int1 : IntervalIntegrable (fun s : ℝ ↦ s ^ (-ν)) volume α₀ η :=
    intervalIntegral.intervalIntegrable_rpow' h_pow1
  have h_int2 : IntervalIntegrable (fun s : ℝ ↦ s ^ (2 - ν)) volume α₀ η :=
    intervalIntegral.intervalIntegrable_rpow' h_pow2
  have h_int_sq : ∫ s in α₀..η, (s ^ 2 - α₀ ^ 2) * s ^ (-ν) =
      η ^ (3 - ν) / (3 - ν) - α₀ ^ 2 * (η ^ (1 - ν) / (1 - ν)) +
        2 * α₀ ^ (3 - ν) / ((3 - ν) * (1 - ν)) := by
    have hcongr : ∫ s in α₀..η, (s ^ 2 - α₀ ^ 2) * s ^ (-ν) =
        ∫ s in α₀..η, (s ^ (2 - ν) - α₀ ^ 2 * s ^ (-ν)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hη] at hs
      have hpos : 0 < s := hα₀.trans_le hs.1
      rw [sub_mul, ← Real.rpow_natCast s 2, ← Real.rpow_add hpos,
        show ((2 : ℕ) : ℝ) + -ν = 2 - ν by push_cast; ring]
    rw [hcongr, intervalIntegral.integral_sub h_int2 (h_int1.const_mul (α₀ ^ 2)),
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl h_pow2),
      integral_rpow (Or.inl h_pow1)]
    have h_exp1 : -ν + 1 = 1 - ν := by ring
    have h_exp2 : 2 - ν + 1 = 3 - ν := by ring
    have hpow_α : α₀ ^ 2 * α₀ ^ (1 - ν) = α₀ ^ (3 - ν) := by
      rw [← Real.rpow_natCast α₀ 2, ← Real.rpow_add hα₀]
      congr 1
      ring
    rw [h_exp1, h_exp2]
    calc
      (η ^ (3 - ν) - α₀ ^ (3 - ν)) / (3 - ν) -
          α₀ ^ 2 * ((η ^ (1 - ν) - α₀ ^ (1 - ν)) / (1 - ν))
          = (η ^ (3 - ν) - α₀ ^ (3 - ν)) / (3 - ν) -
              (α₀ ^ 2 * η ^ (1 - ν) - α₀ ^ 2 * α₀ ^ (1 - ν)) / (1 - ν) := by ring
      _ = (η ^ (3 - ν) - α₀ ^ (3 - ν)) / (3 - ν) -
            (α₀ ^ 2 * η ^ (1 - ν) - α₀ ^ (3 - ν)) / (1 - ν) := by rw [hpow_α]
      _ = η ^ (3 - ν) / (3 - ν) - α₀ ^ 2 * (η ^ (1 - ν) / (1 - ν)) +
            2 * α₀ ^ (3 - ν) / ((3 - ν) * (1 - ν)) := by
          field_simp [h1, h3]
          ring
  have h_int_const : ∫ s in α₀..η, L_bar * s ^ (-ν) =
      L_bar * ((η ^ (1 - ν) - α₀ ^ (1 - ν)) / (1 - ν)) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl h_pow1),
      show -ν + 1 = 1 - ν by ring]
  have h_int_sq_mul : IntervalIntegrable
      (fun s : ℝ ↦ (1 / a) * (N_bar + N_M * L_bar / L_m) * ((s ^ 2 - α₀ ^ 2) * s ^ (-ν)))
      volume α₀ η := by
    have hbase : IntervalIntegrable (fun s : ℝ ↦ (s ^ 2 - α₀ ^ 2) * s ^ (-ν)) volume α₀ η := by
      have hcont : ContinuousOn (fun s : ℝ ↦ (s ^ 2 - α₀ ^ 2) * s ^ (-ν)) (Icc α₀ η) :=
        ((continuousOn_id.pow 2).sub continuousOn_const).mul
          (continuousOn_id.rpow_const fun s hs ↦ Or.inl (hα₀.trans_le hs.1).ne')
      exact hcont.intervalIntegrable_of_Icc hη
    exact hbase.const_mul _
  have hcongr2 : ∫ s in α₀..η,
        ((1 / a) * (N_bar + N_M * L_bar / L_m) * (s ^ 2 - α₀ ^ 2) + L_bar) * s ^ (-ν) =
      ∫ s in α₀..η,
        ((1 / a) * (N_bar + N_M * L_bar / L_m) * ((s ^ 2 - α₀ ^ 2) * s ^ (-ν)) +
          L_bar * s ^ (-ν)) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  rw [phiTilde_def, hcongr2, intervalIntegral.integral_add h_int_sq_mul (h_int1.const_mul L_bar),
    intervalIntegral.integral_const_mul, h_int_sq, h_int_const]

/-- Nonnegativity of `phiTilde` on `[α₀, ∞)` when `0 < α₀` and `ν < 1`. -/
theorem phiTilde_nonneg {a ν L_m L_bar N_M N_bar α₀ η : ℝ}
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hη : α₀ ≤ η)
    (hL_m : 0 < L_m) (hL_bar : 0 ≤ L_bar) (hN_M : 0 ≤ N_M) (hN_bar : 0 ≤ N_bar) :
    0 ≤ phiTilde a ν L_m L_bar N_M N_bar α₀ η := by
  rw [phiTilde_eq_integral hα₀ hη hν]
  refine mul_nonneg (div_nonneg (Real.rpow_nonneg hα₀.le ν) (sq_nonneg L_m)) ?_
  refine intervalIntegral.integral_nonneg hη fun s hs ↦ ?_
  have hs_pos : 0 < s := hα₀.trans_le hs.1
  have hsq : 0 ≤ s ^ 2 - α₀ ^ 2 := by nlinarith [hs.1]
  have hK : 0 ≤ (1 / a) * (N_bar + N_M * L_bar / L_m) :=
    mul_nonneg (div_nonneg zero_le_one ha.le)
      (add_nonneg hN_bar (div_nonneg (mul_nonneg hN_M hL_bar) hL_m.le))
  exact mul_nonneg (add_nonneg (mul_nonneg hK hsq) hL_bar) (Real.rpow_nonneg hs_pos.le (-ν))

/-- Monotonicity of `phiTilde` in `η` on `[α₀, ∞)`. -/
theorem phiTilde_mono {a ν L_m L_bar N_M N_bar α₀ η₁ η₂ : ℝ}
    (h₁ : α₀ ≤ η₁) (h₁₂ : η₁ ≤ η₂) (hα₀ : 0 < α₀) (hν : ν < 1) (ha : 0 < a)
    (hL_m : 0 < L_m) (hL_bar : 0 ≤ L_bar) (hN_M : 0 < N_M) (hN_bar : 0 ≤ N_bar) :
    phiTilde a ν L_m L_bar N_M N_bar α₀ η₁ ≤ phiTilde a ν L_m L_bar N_M N_bar α₀ η₂ := by
  rw [phiTilde_eq_integral hα₀ h₁ hν, phiTilde_eq_integral hα₀ (h₁.trans h₁₂) hν]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.rpow_nonneg hα₀.le ν) (sq_nonneg L_m))
  have hint : IntervalIntegrable
      (fun s : ℝ ↦
        ((1 / a) * (N_bar + N_M * L_bar / L_m) * (s ^ 2 - α₀ ^ 2) + L_bar) * s ^ (-ν))
      volume α₀ η₂ :=
    (continuousOn_phiTilde_integrand hα₀).intervalIntegrable_of_Icc (h₁.trans h₁₂)
  refine intervalIntegral.integral_mono_interval le_rfl h₁ h₁₂ ?_ hint
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs_pos : 0 < s := hα₀.trans hs.1
  have hsq : 0 ≤ s ^ 2 - α₀ ^ 2 := by nlinarith [hs.1]
  have hK : 0 ≤ (1 / a) * (N_bar + N_M * L_bar / L_m) :=
    mul_nonneg (div_nonneg zero_le_one ha.le)
      (add_nonneg hN_bar (div_nonneg (mul_nonneg hN_M.le hL_bar) hL_m.le))
  exact mul_nonneg (add_nonneg (mul_nonneg hK hsq) hL_bar) (Real.rpow_nonneg hs_pos.le (-ν))

/-- Lipschitz estimate for `tirskiiPhi` in `u` on `[α₀, η]` (`\eqref{37}`). -/
theorem abs_tirskiiPhi_sub_le {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ η D : ℝ} {u v : ℝ → ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hη : α₀ ≤ η)
    (hu : ContinuousOn u (Icc α₀ η)) (hv : ContinuousOn v (Icc α₀ η))
    (huv : ∀ s ∈ Icc α₀ η, |u s - v s| ≤ D) :
    |tirskiiPhi L_star N_star a ν α₀ η u - tirskiiPhi L_star N_star a ν α₀ η v| ≤
      phiTilde a ν L_m L_bar N_M N_bar α₀ η * D := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (huv α₀ ⟨le_rfl, hη⟩)
  have hint_u : IntervalIntegrable
      (fun s ↦ tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s))) volume α₀ η :=
    (continuousOn_tirskiiPhi_integrand' a ν hcoeff hα₀ hη hu).intervalIntegrable_of_Icc hη
  have hint_v : IntervalIntegrable
      (fun s ↦ tirskiiE L_star N_star a α₀ s v / (s ^ ν * L_star (v s))) volume α₀ η :=
    (continuousOn_tirskiiPhi_integrand' a ν hcoeff hα₀ hη hv).intervalIntegrable_of_Icc hη
  have hdiff_int : IntervalIntegrable
      (fun s ↦ |tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s)) -
          tirskiiE L_star N_star a α₀ s v / (s ^ ν * L_star (v s))|) volume α₀ η :=
    ((continuousOn_tirskiiPhi_integrand' a ν hcoeff hα₀ hη hu).sub
      (continuousOn_tirskiiPhi_integrand' a ν hcoeff hα₀ hη hv)).abs.intervalIntegrable_of_Icc hη
  have hbound_int : IntervalIntegrable
      (fun s : ℝ ↦
        (((1 / a) * (N_bar + N_M * L_bar / L_m) * (s ^ 2 - α₀ ^ 2) + L_bar) * s ^ (-ν)) *
          (D / L_m ^ 2)) volume α₀ η :=
    ((continuousOn_phiTilde_integrand hα₀).mul continuousOn_const).intervalIntegrable_of_Icc hη
  have hpoint : ∫ s in α₀..η,
        |tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s)) -
          tirskiiE L_star N_star a α₀ s v / (s ^ ν * L_star (v s))| ≤
      ∫ s in α₀..η,
        (((1 / a) * (N_bar + N_M * L_bar / L_m) * (s ^ 2 - α₀ ^ 2) + L_bar) * s ^ (-ν)) *
          (D / L_m ^ 2) := by
    refine intervalIntegral.integral_mono_on hη hdiff_int hbound_int fun s hs ↦ ?_
    have hs_pos : 0 < s := hα₀.trans_le hs.1
    have hLu : L_star (u s) ≠ 0 := (hcoeff.L_pos (u s)).ne'
    have hLv : L_star (v s) ≠ 0 := (hcoeff.L_pos (v s)).ne'
    have hsn : s ^ ν ≠ 0 := (Real.rpow_pos_of_pos hs_pos ν).ne'
    have hsplit : tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s)) -
        tirskiiE L_star N_star a α₀ s v / (s ^ ν * L_star (v s)) =
        s ^ (-ν) * ((tirskiiE L_star N_star a α₀ s u - tirskiiE L_star N_star a α₀ s v) /
            L_star (u s) +
          tirskiiE L_star N_star a α₀ s v * (L_star (v s) - L_star (u s)) /
            (L_star (u s) * L_star (v s))) := by
      rw [Real.rpow_neg hs_pos.le]
      field_simp [hLu, hLv, hsn]
      ring
    have hsub_icc : Icc α₀ s ⊆ Icc α₀ η := Icc_subset_Icc le_rfl hs.2
    have hE_diff := abs_tirskiiE_sub_le hcoeff ha hα₀.le hs.1 (hu.mono hsub_icc) (hv.mono hsub_icc)
      fun t ht ↦ huv t (hsub_icc ht)
    have h1 : |(tirskiiE L_star N_star a α₀ s u - tirskiiE L_star N_star a α₀ s v) /
        L_star (u s)| ≤
        (1 / a) * (N_bar + N_M * L_bar / L_m) * (s ^ 2 - α₀ ^ 2) * (D / L_m ^ 2) := by
      rw [abs_div, abs_of_pos (hcoeff.L_pos _)]
      have hnum_nonneg : 0 ≤ 1 / (a * L_m) * (N_bar + N_M * L_bar / L_m) * (s ^ 2 - α₀ ^ 2) * D :=
        mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg zero_le_one (mul_pos ha hcoeff.L_m_pos).le)
          (add_nonneg hcoeff.N_bar_nonneg
            (div_nonneg (mul_nonneg hcoeff.N_M_pos.le hcoeff.L_bar_nonneg) hcoeff.L_m_pos.le)))
          (by nlinarith [hs.1])) hD
      refine (div_le_div₀ hnum_nonneg hE_diff hcoeff.L_m_pos (hcoeff.le_L _)).trans (le_of_eq ?_)
      field_simp [ha.ne', hcoeff.L_m_pos.ne']
    have h2 : |tirskiiE L_star N_star a α₀ s v * (L_star (v s) - L_star (u s)) /
        (L_star (u s) * L_star (v s))| ≤ L_bar * (D / L_m ^ 2) := by
      rw [abs_div, abs_mul, abs_of_pos (tirskiiE_pos _ _ _ _ _ _),
        abs_of_pos (mul_pos (hcoeff.L_pos _) (hcoeff.L_pos _))]
      have hEv_le := tirskiiE_le_one hcoeff ha hα₀.le hs.1 (u := v)
      have hLuv : |L_star (v s) - L_star (u s)| ≤ L_bar * D := by
        refine (hcoeff.L_lipschitz (v s) (u s)).trans ?_
        rw [abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (huv s hs) hcoeff.L_bar_nonneg
      have hnum : tirskiiE L_star N_star a α₀ s v * |L_star (v s) - L_star (u s)| ≤
          1 * (L_bar * D) :=
        mul_le_mul hEv_le hLuv (abs_nonneg _) zero_le_one
      refine (div_le_div₀ (mul_nonneg zero_le_one (mul_nonneg hcoeff.L_bar_nonneg hD)) hnum
        (mul_pos hcoeff.L_m_pos hcoeff.L_m_pos) ?_).trans (le_of_eq ?_)
      · exact mul_le_mul (hcoeff.le_L _) (hcoeff.le_L _) hcoeff.L_m_pos.le (hcoeff.L_pos _).le
      · ring
    rw [hsplit, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos (-ν))]
    calc
      s ^ (-ν) * |(tirskiiE L_star N_star a α₀ s u - tirskiiE L_star N_star a α₀ s v) /
            L_star (u s) +
          tirskiiE L_star N_star a α₀ s v * (L_star (v s) - L_star (u s)) /
            (L_star (u s) * L_star (v s))|
          ≤ s ^ (-ν) * (((1 / a) * (N_bar + N_M * L_bar / L_m) * (s ^ 2 - α₀ ^ 2) *
              (D / L_m ^ 2)) + L_bar * (D / L_m ^ 2)) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2))
              (Real.rpow_nonneg hs_pos.le (-ν))
      _ = (((1 / a) * (N_bar + N_M * L_bar / L_m) * (s ^ 2 - α₀ ^ 2) + L_bar) * s ^ (-ν)) *
            (D / L_m ^ 2) := by ring
  rw [tirskiiPhi_def, tirskiiPhi_def, ← mul_sub, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hα₀ ν), ← intervalIntegral.integral_sub hint_u hint_v]
  calc
    α₀ ^ ν * |∫ s in α₀..η,
        (tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s)) -
          tirskiiE L_star N_star a α₀ s v / (s ^ ν * L_star (v s)))|
        ≤ α₀ ^ ν * ∫ s in α₀..η,
            |tirskiiE L_star N_star a α₀ s u / (s ^ ν * L_star (u s)) -
              tirskiiE L_star N_star a α₀ s v / (s ^ ν * L_star (v s))| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hη)
            (Real.rpow_nonneg hα₀.le ν)
    _ ≤ α₀ ^ ν * ∫ s in α₀..η,
            (((1 / a) * (N_bar + N_M * L_bar / L_m) * (s ^ 2 - α₀ ^ 2) + L_bar) * s ^ (-ν)) *
              (D / L_m ^ 2) :=
          mul_le_mul_of_nonneg_left hpoint (Real.rpow_nonneg hα₀.le ν)
    _ = phiTilde a ν L_m L_bar N_M N_bar α₀ η * D := by
          rw [intervalIntegral.integral_mul_const, phiTilde_eq_integral hα₀ hη hν]
          ring

/-- Specialized Lipschitz estimate for `tirskiiPhi` on `C(Icc α₀ ξ, ℝ)` via `clampExtend`. -/
theorem abs_tirskiiPhi_sub_le_C {L_star N_star : ℝ → ℝ}
    {L_m L_M L_bar N_m N_M N_bar a ν α₀ ξ η : ℝ}
    (hcoeff : IsCoeffBoundedLipschitz L_star N_star L_m L_M L_bar N_m N_M N_bar)
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hξ : α₀ ≤ ξ) (hη : η ∈ Icc α₀ ξ)
    (u v : C(Icc α₀ ξ, ℝ)) :
    |tirskiiPhi L_star N_star a ν α₀ η (clampExtend hξ u) -
        tirskiiPhi L_star N_star a ν α₀ η (clampExtend hξ v)| ≤
      phiTilde a ν L_m L_bar N_M N_bar α₀ ξ * ‖u - v‖ := by
  have h1 := abs_tirskiiPhi_sub_le hcoeff ha hν hα₀ hη.1
    (continuous_clampExtend hξ u).continuousOn (continuous_clampExtend hξ v).continuousOn
    fun s _ ↦ abs_clampExtend_sub_le hξ u v s
  have hmono := phiTilde_mono hη.1 hη.2 hα₀ hν ha hcoeff.L_m_pos hcoeff.L_bar_nonneg
    hcoeff.N_M_pos hcoeff.N_bar_nonneg
  exact h1.trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg _))

end KernelEstimates

/-! ### 4. Monotonicity, Limits, and Contraction Thresholds -/

section ContractionThresholds

private theorem existsUnique_root_of_strictAntiOn {f : ℝ → ℝ} {α₀ ξ_star ν : ℝ}
    (hα₀ : 0 < α₀) (hν : -1 < ν) (hξ_star : α₀ < ξ_star)
    (hf_cont : Continuous f) (hf_anti : StrictAntiOn f (Ici 0))
    (h_low : α₀ ^ (ν + 1) < f α₀) (h_high : f ξ_star < ξ_star ^ (ν + 1)) :
    ∃! ξ, α₀ < ξ ∧ ξ < ξ_star ∧ f ξ = ξ ^ (ν + 1) := by
  let g : ℝ → ℝ := fun ξ ↦ f ξ - ξ ^ (ν + 1)
  have hg_cont : ContinuousOn g (Icc α₀ ξ_star) :=
    hf_cont.continuousOn.sub
      (continuousOn_id.rpow_const fun ξ hξ ↦ Or.inl (hα₀.trans_le hξ.1).ne')
  have hg_anti : StrictAntiOn g (Ici 0) := fun x hx y hy hxy ↦
    sub_lt_sub (hf_anti hx hy hxy) (Real.rpow_lt_rpow hx hxy (by linarith))
  have hg0 : g ξ_star < 0 := sub_lt_zero.mpr h_high
  have hg1 : 0 < g α₀ := sub_pos.mpr h_low
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_Ioo' hξ_star.le hg_cont ⟨hg0, hg1⟩
  refine ⟨ξ, ⟨hξ_mem.1, hξ_mem.2, sub_eq_zero.mp hξ_eq⟩, ?_⟩
  rintro ξ' ⟨hξ'_lo, _, hξ'_eq⟩
  have h1 : g ξ' = 0 := sub_eq_zero.mpr hξ'_eq
  have h2 : g ξ = 0 := hξ_eq
  exact hg_anti.injOn (hα₀.le.trans hξ'_lo.le) (hα₀.le.trans hξ_mem.1.le) (h1.trans h2.symm)

/-- Continuity of `η ↦ phiTilde ... α₀ η` on `[α₀, ∞)` when `0 < α₀`. -/
theorem continuousOn_phiTilde {a ν L_m L_bar N_M N_bar α₀ : ℝ} (hα₀ : 0 < α₀) :
    ContinuousOn (fun η ↦ phiTilde a ν L_m L_bar N_M N_bar α₀ η) (Ici α₀) := by
  have h_eq : EqOn (fun η ↦ phiTilde a ν L_m L_bar N_M N_bar α₀ η)
      (fun η ↦ α₀ ^ ν / L_m ^ 2 *
        ((1 / a) * (N_bar + N_M * L_bar / L_m) *
            (η ^ (3 - ν) / (3 - ν) - α₀ ^ 2 * (η ^ (1 - ν) / (1 - ν)) +
              2 * α₀ ^ (3 - ν) / ((3 - ν) * (1 - ν))) +
          L_bar * ((η ^ (1 - ν) - α₀ ^ (1 - ν)) / (1 - ν)))) (Ici α₀) :=
    fun η _ ↦ phiTilde_def a ν L_m L_bar N_M N_bar α₀ η
  have h1 : ContinuousOn (fun η : ℝ ↦ η ^ (1 - ν)) (Ici α₀) :=
    continuousOn_id.rpow_const fun η hη ↦ Or.inl (hα₀.trans_le hη).ne'
  have h3 : ContinuousOn (fun η : ℝ ↦ η ^ (3 - ν)) (Ici α₀) :=
    continuousOn_id.rpow_const fun η hη ↦ Or.inl (hα₀.trans_le hη).ne'
  have hcont : ContinuousOn (fun η : ℝ ↦ α₀ ^ ν / L_m ^ 2 *
      ((1 / a) * (N_bar + N_M * L_bar / L_m) *
          (η ^ (3 - ν) / (3 - ν) - α₀ ^ 2 * (η ^ (1 - ν) / (1 - ν)) +
            2 * α₀ ^ (3 - ν) / ((3 - ν) * (1 - ν))) +
        L_bar * ((η ^ (1 - ν) - α₀ ^ (1 - ν)) / (1 - ν)))) (Ici α₀) := by
    refine continuousOn_const.mul ?_
    refine (continuousOn_const.mul ?_).add
      (continuousOn_const.mul ((h1.sub continuousOn_const).div_const _))
    exact ((h3.div_const _).sub (continuousOn_const.mul (h1.div_const _))).add continuousOn_const
  exact hcont.congr h_eq

/-- Strict monotonicity of `η ↦ phiTilde ... α₀ η` on `[α₀, ∞)` when `0 < L_bar ∨ 0 < N_bar`. -/
theorem strictMonoOn_phiTilde {a ν L_m L_bar N_M N_bar α₀ : ℝ}
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hL_m : 0 < L_m) (hL_bar : 0 ≤ L_bar)
    (hN_M : 0 < N_M) (hN_bar : 0 ≤ N_bar) (h_pos : 0 < L_bar ∨ 0 < N_bar) :
    StrictMonoOn (fun η ↦ phiTilde a ν L_m L_bar N_M N_bar α₀ η) (Ici α₀) := by
  intro η₁ h₁ η₂ h₂ h₁₂
  dsimp only
  rw [phiTilde_eq_integral hα₀ h₁ hν, phiTilde_eq_integral hα₀ h₂ hν]
  refine mul_lt_mul_of_pos_left ?_ (div_pos (Real.rpow_pos_of_pos hα₀ ν) (sq_pos_of_pos hL_m))
  let g : ℝ → ℝ := fun s ↦
    ((1 / a) * (N_bar + N_M * L_bar / L_m) * (s ^ 2 - α₀ ^ 2) + L_bar) * s ^ (-ν)
  have hint1 : IntervalIntegrable g volume α₀ η₁ :=
    (continuousOn_phiTilde_integrand hα₀).intervalIntegrable_of_Icc h₁
  have hint12 : IntervalIntegrable g volume η₁ η₂ :=
    ((continuousOn_phiTilde_integrand hα₀).mono
      (Icc_subset_Icc h₁ le_rfl)).intervalIntegrable_of_Icc h₁₂.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint12, lt_add_iff_pos_right]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hint12 (fun s hs ↦ ?_) h₁₂
  have hs_gt : α₀ < s := lt_of_le_of_lt h₁ hs.1
  have hs_pos : 0 < s := hα₀.trans hs_gt
  have hsq : 0 < s ^ 2 - α₀ ^ 2 := by nlinarith
  have hK : 0 < N_bar + N_M * L_bar / L_m := by
    rcases h_pos with hL | hN
    · exact add_pos_of_nonneg_of_pos hN_bar (div_pos (mul_pos hN_M hL) hL_m)
    · exact add_pos_of_pos_of_nonneg hN (div_nonneg (mul_nonneg hN_M.le hL_bar) hL_m.le)
  have hcoeff_pos : 0 < (1 / a) * (N_bar + N_M * L_bar / L_m) * (s ^ 2 - α₀ ^ 2) + L_bar :=
    add_pos_of_pos_of_nonneg (mul_pos (mul_pos (div_pos zero_lt_one ha) hK) hsq) hL_bar
  exact mul_pos hcoeff_pos (Real.rpow_pos_of_pos hs_pos (-ν))

/-- `phiTilde ... α₀ η → +∞` as `η → +∞` when `0 < L_bar ∨ 0 < N_bar`. -/
theorem tendsto_phiTilde_atTop {a ν L_m L_bar N_M N_bar α₀ : ℝ}
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hL_m : 0 < L_m) (hL_bar : 0 ≤ L_bar)
    (hN_M : 0 < N_M) (hN_bar : 0 ≤ N_bar) (h_pos : 0 < L_bar ∨ 0 < N_bar) :
    Tendsto (fun η ↦ phiTilde a ν L_m L_bar N_M N_bar α₀ η) atTop atTop := by
  have h1 : 0 < 1 - ν := by linarith
  have h3 : 0 < 3 - ν := by linarith
  have hK : 0 < (1 / a) * (N_bar + N_M * L_bar / L_m) := by
    refine mul_pos (div_pos zero_lt_one ha) ?_
    rcases h_pos with hL | hN
    · exact add_pos_of_nonneg_of_pos hN_bar (div_pos (mul_pos hN_M hL) hL_m)
    · exact add_pos_of_pos_of_nonneg hN (div_nonneg (mul_nonneg hN_M.le hL_bar) hL_m.le)
  have hC : 0 < α₀ ^ ν / L_m ^ 2 := div_pos (Real.rpow_pos_of_pos hα₀ ν) (sq_pos_of_pos hL_m)
  have ht_rpow : Tendsto (fun η : ℝ ↦ η ^ (1 - ν)) atTop atTop := tendsto_rpow_atTop h1
  have ht_quad : Tendsto (fun η : ℝ ↦ η ^ 2 / (3 - ν) - α₀ ^ 2 / (1 - ν)) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-(α₀ ^ 2 / (1 - ν)))
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const h3)
  have ht_prod :
      Tendsto (fun η : ℝ ↦ η ^ (1 - ν) * (η ^ 2 / (3 - ν) - α₀ ^ 2 / (1 - ν))) atTop atTop :=
    ht_rpow.atTop_mul_atTop₀ ht_quad
  have ht_main : Tendsto
      (fun η : ℝ ↦ α₀ ^ ν / L_m ^ 2 *
        ((1 / a) * (N_bar + N_M * L_bar / L_m) *
          (η ^ (1 - ν) * (η ^ 2 / (3 - ν) - α₀ ^ 2 / (1 - ν))))) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hC).mpr ((tendsto_const_mul_atTop_of_pos hK).mpr ht_prod)
  refine tendsto_atTop_mono' atTop ?_ ht_main
  filter_upwards [eventually_ge_atTop α₀] with η hη
  have hη_pos : 0 < η := hα₀.trans_le hη
  have hpow : η ^ (3 - ν) = η ^ (1 - ν) * η ^ 2 := by
    rw [← Real.rpow_natCast η 2, ← Real.rpow_add hη_pos]
    congr 1
    ring
  have hrem1 : 0 ≤ 2 * α₀ ^ (3 - ν) / ((3 - ν) * (1 - ν)) :=
    div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hα₀.le _)) (mul_pos h3 h1).le
  have hrem2 : 0 ≤ L_bar * ((η ^ (1 - ν) - α₀ ^ (1 - ν)) / (1 - ν)) := by
    refine mul_nonneg hL_bar (div_nonneg (sub_nonneg.mpr ?_) h1.le)
    exact Real.rpow_le_rpow hα₀.le hη h1.le
  rw [phiTilde_def]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have hle_inner : η ^ (1 - ν) * (η ^ 2 / (3 - ν) - α₀ ^ 2 / (1 - ν)) ≤
      η ^ (3 - ν) / (3 - ν) - α₀ ^ 2 * (η ^ (1 - ν) / (1 - ν)) +
        2 * α₀ ^ (3 - ν) / ((3 - ν) * (1 - ν)) := by
    rw [hpow, show η ^ (1 - ν) * (η ^ 2 / (3 - ν) - α₀ ^ 2 / (1 - ν)) =
      η ^ (1 - ν) * η ^ 2 / (3 - ν) - α₀ ^ 2 * (η ^ (1 - ν) / (1 - ν)) by ring]
    linarith [hrem1]
  exact le_trans (mul_le_mul_of_nonneg_left hle_inner hK.le) (le_add_of_nonneg_right hrem2)

/-- `phiTilde` vanishes identically for constant thermal coefficients (`L_bar = 0`, `N_bar = 0`). -/
@[simp]
theorem phiTilde_eq_zero_of_const (a ν L_m N_M α₀ η : ℝ) :
    phiTilde a ν L_m 0 N_M 0 α₀ η = 0 := by
  simp [phiTilde_def]

/-- Nonnegativity of `epsHeatFlux` on `[α₀, ∞)`. -/
theorem epsHeatFlux_nonneg {a ν L_m L_bar N_M N_bar q_star α₀ z : ℝ}
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hz : α₀ ≤ z)
    (hL_m : 0 < L_m) (hL_bar : 0 ≤ L_bar) (hN_M : 0 ≤ N_M) (hN_bar : 0 ≤ N_bar)
    (hq : 0 ≤ q_star) :
    0 ≤ epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ z := by
  rw [epsHeatFlux_def]
  exact mul_nonneg (mul_nonneg zero_le_two hq)
    (phiTilde_nonneg ha hν hα₀ hz hL_m hL_bar hN_M hN_bar)

/-- Continuity of `z ↦ epsHeatFlux ... α₀ z` on `[α₀, ∞)` when `0 < α₀`. -/
theorem continuousOn_epsHeatFlux {a ν L_m L_bar N_M N_bar q_star α₀ : ℝ} (hα₀ : 0 < α₀) :
    ContinuousOn (fun z ↦ epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ z) (Ici α₀) :=
  (continuousOn_const.mul (continuousOn_phiTilde hα₀)).congr fun _ _ ↦ epsHeatFlux_def ..

/-- Strict monotonicity of `z ↦ epsHeatFlux ... α₀ z` on `[α₀, ∞)` when `0 < q_star` and
`0 < L_bar ∨ 0 < N_bar`. -/
theorem strictMonoOn_epsHeatFlux {a ν L_m L_bar N_M N_bar q_star α₀ : ℝ}
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hL_m : 0 < L_m) (hL_bar : 0 ≤ L_bar)
    (hN_M : 0 < N_M) (hN_bar : 0 ≤ N_bar) (h_pos : 0 < L_bar ∨ 0 < N_bar) (hq : 0 < q_star) :
    StrictMonoOn (fun z ↦ epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ z) (Ici α₀) :=
  fun _ h₁ _ h₂ h₁₂ ↦ by
    dsimp only
    rw [epsHeatFlux_def, epsHeatFlux_def]
    exact mul_lt_mul_of_pos_left
      (strictMonoOn_phiTilde ha hν hα₀ hL_m hL_bar hN_M hN_bar h_pos h₁ h₂ h₁₂)
      (mul_pos zero_lt_two hq)

/-- `epsHeatFlux ... α₀ z → +∞` as `z → +∞` when `0 < q_star` and `0 < L_bar ∨ 0 < N_bar`. -/
theorem tendsto_epsHeatFlux_atTop {a ν L_m L_bar N_M N_bar q_star α₀ : ℝ}
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hL_m : 0 < L_m) (hL_bar : 0 ≤ L_bar)
    (hN_M : 0 < N_M) (hN_bar : 0 ≤ N_bar) (h_pos : 0 < L_bar ∨ 0 < N_bar) (hq : 0 < q_star) :
    Tendsto (fun z ↦ epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ z) atTop atTop := by
  simp_rw [epsHeatFlux_def]
  exact (tendsto_const_mul_atTop_of_pos (mul_pos zero_lt_two hq)).mpr
    (tendsto_phiTilde_atTop ha hν hα₀ hL_m hL_bar hN_M hN_bar h_pos)

/-- `epsHeatFlux` vanishes identically for constant thermal coefficients (`L_bar = 0`,
`N_bar = 0`). -/
@[simp]
theorem epsHeatFlux_eq_zero_of_const (a ν L_m N_M q_star α₀ z : ℝ) :
    epsHeatFlux a ν L_m 0 N_M 0 q_star α₀ z = 0 := by
  rw [epsHeatFlux_def, phiTilde_eq_zero_of_const, mul_zero]

/-- Existence and uniqueness of the heat-flux contraction threshold `ξ_star > α₀` satisfying
`epsHeatFlux ... α₀ ξ_star = 1`. -/
theorem existsUnique_xiStar_heatFlux {a ν L_m L_bar N_M N_bar q_star α₀ : ℝ}
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hL_m : 0 < L_m) (hN_M : 0 < N_M)
    (hL_bar : 0 ≤ L_bar) (hN_bar : 0 ≤ N_bar) (h_pos : 0 < L_bar ∨ 0 < N_bar) (hq : 0 < q_star) :
    ∃! ξ_star, α₀ < ξ_star ∧ epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_star = 1 := by
  let f : ℝ → ℝ := fun z ↦ epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ z
  have hcont := continuousOn_epsHeatFlux (a := a) (ν := ν) (L_m := L_m) (L_bar := L_bar)
    (N_M := N_M) (N_bar := N_bar) (q_star := q_star) hα₀
  have htop := tendsto_epsHeatFlux_atTop ha hν hα₀ hL_m hL_bar hN_M hN_bar h_pos hq
  have hmono := strictMonoOn_epsHeatFlux ha hν hα₀ hL_m hL_bar hN_M hN_bar h_pos hq
  have hf0 : f α₀ = 0 := epsHeatFlux_self hα₀ hν
  have h1_mem : (1 : ℝ) ∈ Ioi (f α₀) := by rw [hf0]; exact zero_lt_one
  obtain ⟨ξ_star, hξ_gt, hξ_eq⟩ := intermediate_value_Ioi hcont htop h1_mem
  refine ⟨ξ_star, ⟨hξ_gt, hξ_eq⟩, ?_⟩
  rintro ξ' ⟨hξ'_gt, hξ'_eq⟩
  exact hmono.injOn hξ'_gt.le hξ_gt.le (hξ'_eq.trans hξ_eq.symm)

/-- Contraction factor `epsHeatFlux ... α₀ ξ < 1` for all `ξ ∈ [α₀, ξ_star)`. -/
theorem epsHeatFlux_lt_one_of_lt_xiStar {a ν L_m L_bar N_M N_bar q_star α₀ ξ_star ξ : ℝ}
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hL_m : 0 < L_m) (hL_bar : 0 ≤ L_bar)
    (hN_M : 0 < N_M) (hN_bar : 0 ≤ N_bar) (h_pos : 0 < L_bar ∨ 0 < N_bar) (hq : 0 < q_star)
    (hξ_star : α₀ < ξ_star)
    (heq : epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ_star = 1)
    (hξ₀ : α₀ ≤ ξ) (hξ : ξ < ξ_star) :
    epsHeatFlux a ν L_m L_bar N_M N_bar q_star α₀ ξ < 1 := by
  rw [← heq]
  exact strictMonoOn_epsHeatFlux ha hν hα₀ hL_m hL_bar hN_M hN_bar h_pos hq hξ₀ hξ_star.le hξ

/-- The denominator in `epsConvective` is at least `1` for `α₀ ≤ z`. -/
theorem epsConvective_denom_ge_one {a ν L_m L_M N_M p_star α₀ z : ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (hz : α₀ ≤ z) (hL_m : 0 < L_m) (hL_M : 0 < L_M)
    (hN_M : 0 ≤ N_M) (hp : 0 ≤ p_star) :
    1 ≤ 1 + α₀ ^ ν * p_star / (2 * L_M) * Real.exp (α₀ ^ 2 * N_M / (a * L_m)) *
      (N_M / (a * L_m)) ^ ((ν - 1) / 2) *
      (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (z ^ 2 * N_M / (a * L_m)) -
        TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * N_M / (a * L_m))) := by
  have harg : α₀ ^ 2 * N_M / (a * L_m) ≤ z ^ 2 * N_M / (a * L_m) := by
    have hsq : α₀ ^ 2 ≤ z ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hN_M)
      (mul_pos ha hL_m).le
  have hdiff : 0 ≤ TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (z ^ 2 * N_M / (a * L_m)) -
      TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * N_M / (a * L_m)) :=
    sub_nonneg.mpr (TauCeti.lowerIncompleteGamma_monotone ((1 - ν) / 2) harg)
  have hpref : 0 ≤ α₀ ^ ν * p_star / (2 * L_M) * Real.exp (α₀ ^ 2 * N_M / (a * L_m)) *
      (N_M / (a * L_m)) ^ ((ν - 1) / 2) := by
    refine mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg hα₀.le ν) hp)
      (mul_pos zero_lt_two hL_M).le) (Real.exp_pos _).le) ?_
    exact Real.rpow_nonneg (div_nonneg hN_M (mul_pos ha hL_m).le) _
  exact le_add_of_nonneg_right (mul_nonneg hpref hdiff)

/-- Nonnegativity of `epsConvective` on `[α₀, ∞)`. -/
theorem epsConvective_nonneg {a ν L_m L_M L_bar N_M N_bar p_star α₀ z : ℝ}
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hz : α₀ ≤ z)
    (hL_m : 0 < L_m) (hL_M : 0 < L_M) (hL_bar : 0 ≤ L_bar) (hN_M : 0 ≤ N_M) (hN_bar : 0 ≤ N_bar)
    (hp : 0 ≤ p_star) :
    0 ≤ epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ z := by
  rw [epsConvective_def]
  have hnum : 0 ≤ 2 * p_star * phiTilde a ν L_m L_bar N_M N_bar α₀ z :=
    mul_nonneg (mul_nonneg zero_le_two hp) (phiTilde_nonneg ha hν hα₀ hz hL_m hL_bar hN_M hN_bar)
  have hden : 0 ≤ 1 + α₀ ^ ν * p_star / (2 * L_M) * Real.exp (α₀ ^ 2 * N_M / (a * L_m)) *
      (N_M / (a * L_m)) ^ ((ν - 1) / 2) *
      (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (z ^ 2 * N_M / (a * L_m)) -
        TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * N_M / (a * L_m))) :=
    zero_le_one.trans (epsConvective_denom_ge_one ha hα₀ hz hL_m hL_M hN_M hp)
  exact div_nonneg hnum hden

/-- Continuity of `z ↦ epsConvective ... α₀ z` on `[α₀, ∞)`. -/
theorem continuousOn_epsConvective {a ν L_m L_M L_bar N_M N_bar p_star α₀ : ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (hL_m : 0 < L_m) (hL_M : 0 < L_M)
    (hN_M : 0 ≤ N_M) (hp : 0 ≤ p_star) :
    ContinuousOn (fun z ↦ epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ z) (Ici α₀) := by
  have hnum : ContinuousOn
      (fun z ↦ 2 * p_star * phiTilde a ν L_m L_bar N_M N_bar α₀ z) (Ici α₀) :=
    continuousOn_const.mul (continuousOn_phiTilde hα₀)
  have hgamma : ContinuousOn
      (fun z ↦ TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (z ^ 2 * N_M / (a * L_m))) (Ici α₀) :=
    (TauCeti.continuous_lowerIncompleteGamma ((1 - ν) / 2)).comp_continuousOn
      (((continuousOn_id.pow 2).mul continuousOn_const).div_const _)
  have hden : ContinuousOn (fun z ↦ 1 + α₀ ^ ν * p_star / (2 * L_M) *
      Real.exp (α₀ ^ 2 * N_M / (a * L_m)) * (N_M / (a * L_m)) ^ ((ν - 1) / 2) *
      (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (z ^ 2 * N_M / (a * L_m)) -
        TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * N_M / (a * L_m)))) (Ici α₀) :=
    continuousOn_const.add (continuousOn_const.mul (hgamma.sub continuousOn_const))
  have hdiv : ContinuousOn (fun z ↦ 2 * p_star * phiTilde a ν L_m L_bar N_M N_bar α₀ z /
      (1 + α₀ ^ ν * p_star / (2 * L_M) * Real.exp (α₀ ^ 2 * N_M / (a * L_m)) *
        (N_M / (a * L_m)) ^ ((ν - 1) / 2) *
        (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (z ^ 2 * N_M / (a * L_m)) -
          TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * N_M / (a * L_m))))) (Ici α₀) :=
    hnum.div hden fun z hz ↦
      (zero_lt_one.trans_le (epsConvective_denom_ge_one ha hα₀ hz hL_m hL_M hN_M hp)).ne'
  exact hdiv.congr fun _ _ ↦ epsConvective_def ..

/-- `epsConvective ... α₀ z → +∞` as `z → +∞` when `0 < p_star` and `0 < L_bar ∨ 0 < N_bar`. -/
theorem tendsto_epsConvective_atTop {a ν L_m L_M L_bar N_M N_bar p_star α₀ : ℝ}
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hL_m : 0 < L_m) (hL_M : 0 < L_M)
    (hL_bar : 0 ≤ L_bar) (hN_M : 0 < N_M) (hN_bar : 0 ≤ N_bar)
    (h_pos : 0 < L_bar ∨ 0 < N_bar) (hp : 0 < p_star) :
    Tendsto (fun z ↦ epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ z) atTop atTop := by
  have hshape : 0 < (1 - ν) / 2 := by linarith
  let Cpref : ℝ := α₀ ^ ν * p_star / (2 * L_M) * Real.exp (α₀ ^ 2 * N_M / (a * L_m)) *
    (N_M / (a * L_m)) ^ ((ν - 1) / 2)
  have hCpref : 0 ≤ Cpref := by
    refine mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg hα₀.le ν) hp.le)
      (mul_pos zero_lt_two hL_M).le) (Real.exp_pos _).le) ?_
    exact Real.rpow_nonneg (div_nonneg hN_M.le (mul_pos ha hL_m).le) _
  let Dmax : ℝ := 1 + Cpref * Real.Gamma ((1 - ν) / 2)
  have hDmax : 0 < Dmax := by
    have hG : 0 ≤ Real.Gamma ((1 - ν) / 2) := (Real.Gamma_pos_of_pos hshape).le
    dsimp [Dmax]
    linarith [mul_nonneg hCpref hG]
  have ht_low : Tendsto
      (fun z ↦ (2 * p_star / Dmax) * phiTilde a ν L_m L_bar N_M N_bar α₀ z) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (div_pos (mul_pos zero_lt_two hp) hDmax)).mpr
      (tendsto_phiTilde_atTop ha hν hα₀ hL_m hL_bar hN_M hN_bar h_pos)
  refine tendsto_atTop_mono' atTop ?_ ht_low
  filter_upwards [eventually_ge_atTop α₀] with z hz
  have hnum_nonneg : 0 ≤ 2 * p_star * phiTilde a ν L_m L_bar N_M N_bar α₀ z :=
    mul_nonneg (mul_nonneg zero_le_two hp.le)
      (phiTilde_nonneg ha hν hα₀ hz hL_m hL_bar hN_M.le hN_bar)
  have hden_pos : 0 < 1 + Cpref *
      (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (z ^ 2 * N_M / (a * L_m)) -
        TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * N_M / (a * L_m))) :=
    zero_lt_one.trans_le (epsConvective_denom_ge_one ha hα₀ hz hL_m hL_M hN_M.le hp.le)
  have hden_le : 1 + Cpref *
      (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (z ^ 2 * N_M / (a * L_m)) -
        TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * N_M / (a * L_m))) ≤ Dmax := by
    have hg_le := TauCeti.lowerIncompleteGamma_le_Gamma hshape (z ^ 2 * N_M / (a * L_m))
    have hg_nonneg := TauCeti.lowerIncompleteGamma_nonneg ((1 - ν) / 2)
      (α₀ ^ 2 * N_M / (a * L_m))
    dsimp [Dmax]
    gcongr
    linarith
  rw [epsConvective_def]
  calc
    (2 * p_star / Dmax) * phiTilde a ν L_m L_bar N_M N_bar α₀ z
        = 2 * p_star * phiTilde a ν L_m L_bar N_M N_bar α₀ z / Dmax := by ring
    _ ≤ 2 * p_star * phiTilde a ν L_m L_bar N_M N_bar α₀ z /
          (1 + Cpref *
            (TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (z ^ 2 * N_M / (a * L_m)) -
              TauCeti.lowerIncompleteGamma ((1 - ν) / 2) (α₀ ^ 2 * N_M / (a * L_m)))) :=
        div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le

/-- `epsConvective` vanishes identically for constant thermal coefficients (`L_bar = 0`,
`N_bar = 0`). -/
@[simp]
theorem epsConvective_eq_zero_of_const (a ν L_m L_M N_M p_star α₀ z : ℝ) :
    epsConvective a ν L_m L_M 0 N_M 0 p_star α₀ z = 0 := by
  rw [epsConvective_def, phiTilde_eq_zero_of_const, mul_zero, zero_div]

/-- Existence of the first convective contraction threshold `ξ_c_star > α₀` satisfying
`epsConvective ... α₀ ξ_c_star = 1` and `epsConvective ... α₀ ξ < 1` on `[α₀, ξ_c_star)`. -/
theorem exists_xiStar_convective {a ν L_m L_M L_bar N_M N_bar p_star α₀ : ℝ}
    (ha : 0 < a) (hν : ν < 1) (hα₀ : 0 < α₀) (hL_m : 0 < L_m) (hLM : L_m ≤ L_M)
    (hN_M : 0 < N_M) (hL_bar : 0 ≤ L_bar) (hN_bar : 0 ≤ N_bar)
    (h_pos : 0 < L_bar ∨ 0 < N_bar) (hp : 0 < p_star) :
    ∃ ξ_c_star, α₀ < ξ_c_star ∧
      epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ_c_star = 1 ∧
      ∀ ξ ∈ Ico α₀ ξ_c_star, epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ ξ < 1 := by
  have hL_M : 0 < L_M := lt_of_lt_of_le hL_m hLM
  let f : ℝ → ℝ := fun z ↦ epsConvective a ν L_m L_M L_bar N_M N_bar p_star α₀ z
  have hcont : ContinuousOn f (Ici α₀) :=
    continuousOn_epsConvective ha hα₀ hL_m hL_M hN_M.le hp.le
  have htop : Tendsto f atTop atTop :=
    tendsto_epsConvective_atTop ha hν hα₀ hL_m hL_M hL_bar hN_M hN_bar h_pos hp
  let T : Set ℝ := {z : ℝ | α₀ ≤ z ∧ 1 ≤ f z}
  have hT_nonempty : T.Nonempty := by
    obtain ⟨M, hM⟩ := (tendsto_atTop.mp htop 1).exists_forall_of_atTop
    exact ⟨max M α₀, le_max_right M α₀, hM (max M α₀) (le_max_left M α₀)⟩
  have hT_bdd : BddBelow T := ⟨α₀, fun _ hz ↦ hz.1⟩
  have hT_closed : IsClosed T := by
    have hpre : Ici α₀ ∩ f ⁻¹' Ici 1 = T := rfl
    rw [← hpre]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  let ξ_c_star : ℝ := sInf T
  have hmem : ξ_c_star ∈ T := hT_closed.csInf_mem hT_nonempty hT_bdd
  have hf0 : f α₀ = 0 := epsConvective_self hα₀ hν
  have h_gt : α₀ < ξ_c_star := by
    refine lt_of_le_of_ne hmem.1 ?_
    intro heq
    have hmem2 : 1 ≤ f ξ_c_star := hmem.2
    rw [← heq, hf0] at hmem2
    linarith
  have h_eq : f ξ_c_star = 1 := by
    refine le_antisymm ?_ hmem.2
    by_contra! hgt
    have hcont_cc : ContinuousOn f (Icc α₀ ξ_c_star) := hcont.mono Icc_subset_Ici_self
    have h1_mem : (1 : ℝ) ∈ Ioo (f α₀) (f ξ_c_star) := by rw [hf0]; exact ⟨zero_lt_one, hgt⟩
    obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Ioo h_gt.le hcont_cc h1_mem
    have hw_T : w ∈ T := ⟨hw_mem.1.le, hw_eq.ge⟩
    exact (not_le_of_gt hw_mem.2) (csInf_le hT_bdd hw_T)
  refine ⟨ξ_c_star, h_gt, h_eq, fun ξ hξ ↦ ?_⟩
  by_contra! hge
  have hξ_T : ξ ∈ T := ⟨hξ.1, hge⟩
  exact (not_le_of_gt hξ.2) (csInf_le hT_bdd hξ_T)

end ContractionThresholds

/-! ### 5. Envelope Bounds and Melting-Front Root Existence -/

section EnvelopeRoots

/-- Strict positivity of `phiLower` when `0 < C₀`. -/
theorem phiLower_pos {C₀ : ℝ} (a N_M L_m α₀ ξ : ℝ) (hC₀ : 0 < C₀) :
    0 < phiLower C₀ a N_M L_m α₀ ξ := by
  rw [phiLower_def]
  exact mul_pos hC₀ (Real.exp_pos _)

/-- Strict positivity of `phiUpper` when `0 < C₀`. -/
theorem phiUpper_pos {C₀ : ℝ} (a N_m L_M α₀ ξ : ℝ) (hC₀ : 0 < C₀) :
    0 < phiUpper C₀ a N_m L_M α₀ ξ := by
  rw [phiUpper_def]
  exact mul_pos hC₀ (Real.exp_pos _)

private theorem continuous_exp_neg_sq (C₀ r α₀ : ℝ) :
    Continuous (fun ξ : ℝ ↦ C₀ * Real.exp (-r * (ξ ^ 2 - α₀ ^ 2))) :=
  continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_pow 2).sub continuous_const)))

private theorem strictAntiOn_exp_neg_sq {C₀ r α₀ : ℝ} (hC₀ : 0 < C₀) (hr : 0 < r) :
    StrictAntiOn (fun ξ : ℝ ↦ C₀ * Real.exp (-r * (ξ ^ 2 - α₀ ^ 2))) (Ici 0) :=
  fun x hx y hy hxy ↦ by
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hC₀
    have hsq : x ^ 2 - α₀ ^ 2 < y ^ 2 - α₀ ^ 2 := by nlinarith [mem_Ici.mp hx, mem_Ici.mp hy]
    nlinarith

private theorem tendsto_exp_neg_sq_atTop {C₀ r α₀ : ℝ} (hr : 0 < r) :
    Tendsto (fun ξ : ℝ ↦ C₀ * Real.exp (-r * (ξ ^ 2 - α₀ ^ 2))) atTop (𝓝 0) := by
  have hsq : Tendsto (fun ξ : ℝ ↦ ξ ^ 2 - α₀ ^ 2) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-(α₀ ^ 2)) (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hexp : Tendsto (fun ξ : ℝ ↦ Real.exp (-r * (ξ ^ 2 - α₀ ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hr)).mpr hsq)
  simpa only [mul_zero] using hexp.const_mul C₀

/-- Global continuity of `phiLower C₀ a N_M L_m α₀`. -/
theorem continuous_phiLower (C₀ a N_M L_m α₀ : ℝ) :
    Continuous (phiLower C₀ a N_M L_m α₀) := by
  rw [show phiLower C₀ a N_M L_m α₀ =
      fun ξ ↦ C₀ * Real.exp (-(N_M / (a * L_m)) * (ξ ^ 2 - α₀ ^ 2)) from
    funext (phiLower_def C₀ a N_M L_m α₀)]
  exact continuous_exp_neg_sq C₀ (N_M / (a * L_m)) α₀

/-- Global continuity of `phiUpper C₀ a N_m L_M α₀`. -/
theorem continuous_phiUpper (C₀ a N_m L_M α₀ : ℝ) :
    Continuous (phiUpper C₀ a N_m L_M α₀) := by
  rw [show phiUpper C₀ a N_m L_M α₀ =
      fun ξ ↦ C₀ * Real.exp (-(N_m / (a * L_M)) * (ξ ^ 2 - α₀ ^ 2)) from
    funext (phiUpper_def C₀ a N_m L_M α₀)]
  exact continuous_exp_neg_sq C₀ (N_m / (a * L_M)) α₀

/-- Strict antitonicity of `phiLower C₀ a N_M L_m α₀` on `[0, ∞)`. -/
theorem strictAntiOn_phiLower {C₀ a N_M L_m α₀ : ℝ}
    (hC₀ : 0 < C₀) (ha : 0 < a) (hN_M : 0 < N_M) (hL_m : 0 < L_m) :
    StrictAntiOn (phiLower C₀ a N_M L_m α₀) (Ici 0) := by
  rw [show phiLower C₀ a N_M L_m α₀ =
      fun ξ ↦ C₀ * Real.exp (-(N_M / (a * L_m)) * (ξ ^ 2 - α₀ ^ 2)) from
    funext (phiLower_def C₀ a N_M L_m α₀)]
  exact strictAntiOn_exp_neg_sq hC₀ (div_pos hN_M (mul_pos ha hL_m))

/-- Strict antitonicity of `phiUpper C₀ a N_m L_M α₀` on `[0, ∞)`. -/
theorem strictAntiOn_phiUpper {C₀ a N_m L_M α₀ : ℝ}
    (hC₀ : 0 < C₀) (ha : 0 < a) (hN_m : 0 < N_m) (hL_M : 0 < L_M) :
    StrictAntiOn (phiUpper C₀ a N_m L_M α₀) (Ici 0) := by
  rw [show phiUpper C₀ a N_m L_M α₀ =
      fun ξ ↦ C₀ * Real.exp (-(N_m / (a * L_M)) * (ξ ^ 2 - α₀ ^ 2)) from
    funext (phiUpper_def C₀ a N_m L_M α₀)]
  exact strictAntiOn_exp_neg_sq hC₀ (div_pos hN_m (mul_pos ha hL_M))

/-- `phiLower C₀ a N_M L_m α₀ ξ → 0` as `ξ → +∞`. -/
theorem tendsto_phiLower_atTop {C₀ a N_M L_m α₀ : ℝ}
    (ha : 0 < a) (hN_M : 0 < N_M) (hL_m : 0 < L_m) :
    Tendsto (phiLower C₀ a N_M L_m α₀) atTop (𝓝 0) := by
  rw [show phiLower C₀ a N_M L_m α₀ =
      fun ξ ↦ C₀ * Real.exp (-(N_M / (a * L_m)) * (ξ ^ 2 - α₀ ^ 2)) from
    funext (phiLower_def C₀ a N_M L_m α₀)]
  exact tendsto_exp_neg_sq_atTop (div_pos hN_M (mul_pos ha hL_m))

/-- `phiUpper C₀ a N_m L_M α₀ ξ → 0` as `ξ → +∞`. -/
theorem tendsto_phiUpper_atTop {C₀ a N_m L_M α₀ : ℝ}
    (ha : 0 < a) (hN_m : 0 < N_m) (hL_M : 0 < L_M) :
    Tendsto (phiUpper C₀ a N_m L_M α₀) atTop (𝓝 0) := by
  rw [show phiUpper C₀ a N_m L_M α₀ =
      fun ξ ↦ C₀ * Real.exp (-(N_m / (a * L_M)) * (ξ ^ 2 - α₀ ^ 2)) from
    funext (phiUpper_def C₀ a N_m L_M α₀)]
  exact tendsto_exp_neg_sq_atTop (div_pos hN_m (mul_pos ha hL_M))

/-- Envelope ordering `phiLower ≤ phiUpper` on `[α₀, ∞)` (`\eqref{40}`). -/
theorem phiLower_le_phiUpper {C₀ a N_m N_M L_m L_M α₀ ξ : ℝ}
    (hC₀ : 0 ≤ C₀) (ha : 0 < a) (hN_m : 0 < N_m) (hN : N_m ≤ N_M)
    (hL_m : 0 < L_m) (hL : L_m ≤ L_M) (hα₀ : 0 ≤ α₀) (hξ : α₀ ≤ ξ) :
    phiLower C₀ a N_M L_m α₀ ξ ≤ phiUpper C₀ a N_m L_M α₀ ξ := by
  rw [phiLower_def, phiUpper_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀
  have hrate : N_m / (a * L_M) ≤ N_M / (a * L_m) :=
    div_le_div₀ (hN_m.le.trans hN) hN (mul_pos ha hL_m) (mul_le_mul_of_nonneg_left hL ha.le)
  have hsq : 0 ≤ ξ ^ 2 - α₀ ^ 2 := by nlinarith
  nlinarith

/-- Existence and uniqueness of `ξ₁ ∈ (α₀, ξ_star)` solving `phiLower ... ξ₁ = ξ₁ ^ (ν + 1)`
(`\eqref{43}`). -/
theorem existsUnique_root_phiLower {C₀ a N_M L_m α₀ ν ξ_star : ℝ}
    (hC₀ : 0 < C₀) (ha : 0 < a) (hN_M : 0 < N_M) (hL_m : 0 < L_m)
    (hα₀ : 0 < α₀) (hν : -1 < ν) (hξ_star : α₀ < ξ_star)
    (h_low : α₀ ^ (ν + 1) < C₀)
    (h_high : phiLower C₀ a N_M L_m α₀ ξ_star < ξ_star ^ (ν + 1)) :
    ∃! ξ₁, α₀ < ξ₁ ∧ ξ₁ < ξ_star ∧ phiLower C₀ a N_M L_m α₀ ξ₁ = ξ₁ ^ (ν + 1) :=
  existsUnique_root_of_strictAntiOn hα₀ hν hξ_star (continuous_phiLower C₀ a N_M L_m α₀)
    (strictAntiOn_phiLower hC₀ ha hN_M hL_m) (by simpa only [phiLower_self] using h_low) h_high

/-- Existence and uniqueness of `ξ₂ ∈ (α₀, ξ_star)` solving `phiUpper ... ξ₂ = ξ₂ ^ (ν + 1)`
(`\eqref{44}`). -/
theorem existsUnique_root_phiUpper {C₀ a N_m L_M α₀ ν ξ_star : ℝ}
    (hC₀ : 0 < C₀) (ha : 0 < a) (hN_m : 0 < N_m) (hL_M : 0 < L_M)
    (hα₀ : 0 < α₀) (hν : -1 < ν) (hξ_star : α₀ < ξ_star)
    (h_low : α₀ ^ (ν + 1) < C₀)
    (h_high : phiUpper C₀ a N_m L_M α₀ ξ_star < ξ_star ^ (ν + 1)) :
    ∃! ξ₂, α₀ < ξ₂ ∧ ξ₂ < ξ_star ∧ phiUpper C₀ a N_m L_M α₀ ξ₂ = ξ₂ ^ (ν + 1) :=
  existsUnique_root_of_strictAntiOn hα₀ hν hξ_star (continuous_phiUpper C₀ a N_m L_M α₀)
    (strictAntiOn_phiUpper hC₀ ha hN_m hL_M) (by simpa only [phiUpper_self] using h_low) h_high

/-- Ordering `ξ₁ ≤ ξ₂` between the melting-front envelope roots `phiLower ... ξ₁ = ξ₁ ^ (ν + 1)`
and `phiUpper ... ξ₂ = ξ₂ ^ (ν + 1)` (`\eqref{43}`–`\eqref{44}`). -/
theorem root_phiLower_le_root_phiUpper {C₀ a N_m N_M L_m L_M α₀ ν ξ₁ ξ₂ : ℝ}
    (hC₀ : 0 < C₀) (ha : 0 < a) (hN_m : 0 < N_m) (hN : N_m ≤ N_M)
    (hL_m : 0 < L_m) (hL : L_m ≤ L_M) (hα₀ : 0 < α₀) (hν : -1 < ν)
    (hξ₁ : α₀ ≤ ξ₁) (hξ₂ : α₀ ≤ ξ₂)
    (heq₁ : phiLower C₀ a N_M L_m α₀ ξ₁ = ξ₁ ^ (ν + 1))
    (heq₂ : phiUpper C₀ a N_m L_M α₀ ξ₂ = ξ₂ ^ (ν + 1)) :
    ξ₁ ≤ ξ₂ := by
  by_contra! hlt
  have h1 : phiLower C₀ a N_M L_m α₀ ξ₁ < phiLower C₀ a N_M L_m α₀ ξ₂ :=
    strictAntiOn_phiLower hC₀ ha (lt_of_lt_of_le hN_m hN) hL_m (hα₀.le.trans hξ₂)
      (hα₀.le.trans hξ₁) hlt
  have h2 : phiLower C₀ a N_M L_m α₀ ξ₂ ≤ phiUpper C₀ a N_m L_M α₀ ξ₂ :=
    phiLower_le_phiUpper hC₀.le ha hN_m hN hL_m hL hα₀.le hξ₂
  have h3 : ξ₂ ^ (ν + 1) < ξ₁ ^ (ν + 1) :=
    Real.rpow_lt_rpow (hα₀.le.trans hξ₂) hlt (by linarith)
  linarith

/-- Joint existence and ordering `α₀ < ξ₁ ≤ ξ₂ < ξ_star` of the envelope roots solving
`phiLower ... ξ₁ = ξ₁ ^ (ν + 1)` and `phiUpper ... ξ₂ = ξ₂ ^ (ν + 1)` (`\eqref{eq1}`,
`\eqref{43}`–`\eqref{44}`). -/
theorem exists_roots_phiLower_phiUpper {C₀ a N_m N_M L_m L_M α₀ ν ξ_star : ℝ}
    (hC₀ : 0 < C₀) (ha : 0 < a) (hN_m : 0 < N_m) (hN : N_m ≤ N_M)
    (hL_m : 0 < L_m) (hL : L_m ≤ L_M) (hα₀ : 0 < α₀) (hν : -1 < ν)
    (hξ_star : α₀ < ξ_star) (h_low : α₀ ^ (ν + 1) < C₀)
    (h_high : phiUpper C₀ a N_m L_M α₀ ξ_star < ξ_star ^ (ν + 1)) :
    ∃ ξ₁ ξ₂, α₀ < ξ₁ ∧ ξ₁ ≤ ξ₂ ∧ ξ₂ < ξ_star ∧
      phiLower C₀ a N_M L_m α₀ ξ₁ = ξ₁ ^ (ν + 1) ∧
      phiUpper C₀ a N_m L_M α₀ ξ₂ = ξ₂ ^ (ν + 1) := by
  have h_high_low : phiLower C₀ a N_M L_m α₀ ξ_star < ξ_star ^ (ν + 1) :=
    (phiLower_le_phiUpper hC₀.le ha hN_m hN hL_m hL hα₀.le hξ_star.le).trans_lt h_high
  obtain ⟨ξ₁, ⟨h1_lo, _, h1_eq⟩, _⟩ :=
    existsUnique_root_phiLower hC₀ ha (lt_of_lt_of_le hN_m hN) hL_m hα₀ hν hξ_star h_low h_high_low
  obtain ⟨ξ₂, ⟨h2_lo, h2_hi, h2_eq⟩, _⟩ :=
    existsUnique_root_phiUpper hC₀ ha hN_m (lt_of_lt_of_le hL_m hL) hα₀ hν hξ_star h_low h_high
  have h12 : ξ₁ ≤ ξ₂ :=
    root_phiLower_le_root_phiUpper hC₀ ha hN_m hN hL_m hL hα₀ hν h1_lo.le h2_lo.le h1_eq h2_eq
  exact ⟨ξ₁, ξ₂, h1_lo, h12, h2_hi, h1_eq, h2_eq⟩

end EnvelopeRoots

end Papers.arxiv_2207_09104

end
