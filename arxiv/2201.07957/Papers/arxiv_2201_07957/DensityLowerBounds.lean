module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Sui, Weiqiang Wang, Huimin Yu, "Vacuum
   and singularity formation for compressible Euler equations with time-dependent damping",
   arXiv:2201.07957 (v1), https://arxiv.org/abs/2201.07957, DOI:
   https://doi.org/10.3934/dcds.2022184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2201_07957.UniformBoundsAndRiccati

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Dependent and Time-Independent Density Lower Bounds

Establishes unified characteristic differential inequalities for any `C¹` primitive `h` of
`√(c(τ))` across both `0 ≤ λ` and `λ < 0`, and deduces explicit positive density lower bounds
(absence of vacuum formation) for classical `C¹` solutions of the 1D damped compressible Euler
equations for `1 < γ < 3` and `γ = 3`, including sharper time-independent lower bounds when
`λ = 0` and `α > 0`. All results are proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2201_07957.IsEulerSolution.contDiff_τ₀`,
  `Papers.arxiv_2201_07957.IsEulerSolution.px_riemannW_zero`,
  `Papers.arxiv_2201_07957.IsEulerSolution.px_riemannZ_zero`: Initial-time regularity and
  spatial derivative bridges at `t = 0`.
- `Papers.arxiv_2201_07957.step2_char_bound_nonneg`, `step2_pt_bound_nonneg`,
  `step2_primitive_bound_nonneg`, `step2_primitive_bound_lam_zero`: Characteristic differential
  inequalities and primitive upper bounds for `0 ≤ λ` (including the time-independent `λ = 0`
  bound).
- `Papers.arxiv_2201_07957.step4_char_bound_neg`, `step4_pt_bound_neg`,
  `step4_primitive_bound_neg`: Characteristic differential inequalities and primitive upper bounds
  for `λ < 0`.
- `Papers.arxiv_2201_07957.densityBoundLt3`, `densityConstLt3`,
  `density_lower_bound_lt_three_oneSided_explicit`, `density_lower_bound_lt_three_oneSided`,
  `density_lower_bound_lt_three`, `density_lower_bound_lt_three_lam_zero`: Explicit positive
  density lower bounds for `1 < γ < 3`.
- `Papers.arxiv_2201_07957.densityBoundEq3`, `density_lower_bound_eq_three_oneSided`,
  `density_lower_bound_eq_three`, `density_lower_bound_eq_three_lam_zero`: Explicit positive
  density lower bounds for `γ = 3`.

## Source correspondence
- `main.tex` (`arXiv:2201.07957v1`): Section 2 Theorem 2.3
  (`\ref{thm1.4}`, eq. `\eqref{1.20}`), Theorem 2.6 (`\ref{thm9.1}`, eq. `\eqref{1.200}`),
  Remarks 2.5, 2.7, and 2.8 (`main.tex:305-307, 384-391`), Section 3.1 Steps 2–4 eqs.
  `\eqref{4.1}`–`\eqref{4.2}`, `\eqref{4.11}`–`\eqref{4.16}`, `\eqref{520}`, `\eqref{521}`,
  and Section 3.3 Steps 2–3.

## Formalization Notes
- None in the density lower bound estimates; the `γ = 3` primitive `eulerH3` uses the repaired
  uniform threshold `repairedC0Tilde` from `UniformBoundsAndRiccati.lean`.
-/

public section

namespace Papers.arxiv_2201_07957

open Set

/-! ### Initial-time bridges and shared calculus helpers -/

/-- Any classical `C¹` Euler solution has `C¹` initial specific volume `τ₀`. -/
theorem IsEulerSolution.contDiff_τ₀ {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) : ContDiff ℝ 1 τ₀ := by
  have hcomp : ContDiff ℝ 1 (fun ξ : ℝ ↦ τ (ξ, 0)) :=
    h.contDiff_τ.comp_contDiff (contDiff_id.prodMk contDiff_const) fun _ ↦
      mem_strip_iff.mpr ⟨le_rfl, h.pos_T⟩
  simpa only [show (fun ξ : ℝ ↦ τ (ξ, 0)) = τ₀ from funext h.init_τ] using hcomp

/-- Spatial derivative of the forward Riemann invariant `w` at `t = 0`. -/
theorem IsEulerSolution.px_riemannW_zero {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) (x : ℝ) :
    px (riemannW K γ τ u) x 0 = deriv u₀ x + deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x := by
  rw [h.px_riemannW ⟨le_rfl, h.pos_T⟩, px_def, px_def,
    show (fun ξ ↦ u (ξ, 0)) = u₀ from funext h.init_u,
    show (fun ξ ↦ phiFun K γ (τ (ξ, 0))) = fun ξ ↦ phiFun K γ (τ₀ ξ) from
      funext fun ξ ↦ congrArg (phiFun K γ) (h.init_τ ξ)]

/-- Spatial derivative of the backward Riemann invariant `z` at `t = 0`. -/
theorem IsEulerSolution.px_riemannZ_zero {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) (x : ℝ) :
    px (riemannZ K γ τ u) x 0 = deriv u₀ x - deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x := by
  rw [h.px_riemannZ ⟨le_rfl, h.pos_T⟩, px_def, px_def,
    show (fun ξ ↦ u (ξ, 0)) = u₀ from funext h.init_u,
    show (fun ξ ↦ phiFun K γ (τ (ξ, 0))) = fun ξ ↦ phiFun K γ (τ₀ ξ) from
      funext fun ξ ↦ congrArg (phiFun K γ) (h.init_τ ξ)]

/-- Any initial data satisfying `InitOneSided` satisfies `InitBound17`. -/
theorem InitOneSided.toInitBound17 {K γ C₀ C₁ : ℝ} {τ₀ u₀ : ℝ → ℝ}
    (h : InitOneSided K γ C₀ C₁ τ₀ u₀) : InitBound17 C₀ τ₀ u₀ where
  pos_C₀ := h.pos_C₀
  abs_u₀_le := h.abs_u₀_le
  inv_lt_τ₀ := h.inv_lt_τ₀

/-- Sum of spatial derivatives of `w` and `z` equals `2 τ_t`. -/
private lemma px_riemannW_add_px_riemannZ {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) (x : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    px (riemannW K γ τ u) x t + px (riemannZ K γ τ u) x t = 2 * pt τ x t := by
  rw [h.px_riemannW ht, h.px_riemannZ ht]; linarith [h.eq_mass x t ht]

/-- Nonpositive derivative on `[0, t]` implies `g t ≤ g 0`. -/
private lemma le_of_hasDerivWithinAt_nonpos {t : ℝ} {g g' : ℝ → ℝ} (ht : 0 ≤ t)
    (hg : ∀ s ∈ Icc 0 t, HasDerivWithinAt g (g' s) (Icc 0 t) s)
    (hnonpos : ∀ s ∈ Icc 0 t, g' s ≤ 0) : g t ≤ g 0 := by
  have hanti : AntitoneOn g (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hg s hs).continuousWithinAt)
      (fun s hs ↦ ((hg s (interior_subset hs)).mono interior_subset).differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [((hg s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv]
        exact hnonpos s (Ioo_subset_Icc_self hs)
  exact hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht

/-- Derivative of `s ↦ (1 + s) ^ r` at any `t > -1`. -/
private lemma hasDerivAt_one_add_rpow {r t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s : ℝ ↦ (1 + s) ^ r) (r * (1 + t) ^ (r - 1)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
    simpa using (hasDerivAt_id t).const_add (1 : ℝ)
  simpa only [Function.comp_def, mul_one] using
    (Real.hasDerivAt_rpow_const (p := r) (Or.inl (by linarith : (1 + t : ℝ) ≠ 0))).comp t hlin

/-- Derivative of `s ↦ c / (1 + s) ^ lam` at any `t > -1`. -/
private lemma hasDerivAt_const_div_one_add_rpow {c lam t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s : ℝ ↦ c / (1 + s) ^ lam) (-(c * lam) / (1 + t) ^ (lam + 1)) t := by
  have h1t : 0 < 1 + t := by linarith
  have hL : 0 < (1 + t) ^ lam := Real.rpow_pos_of_pos h1t lam
  have hd : HasDerivAt (fun s : ℝ ↦ c / (1 + s) ^ lam)
      (-(c * (lam * (1 + t) ^ (lam - 1))) / ((1 + t) ^ lam) ^ 2) t := by
    simpa [zero_mul, zero_sub] using
      (hasDerivAt_const t c).fun_div (hasDerivAt_one_add_rpow (r := lam) ht) hL.ne'
  refine hd.congr_deriv ?_
  rw [Real.rpow_sub h1t, Real.rpow_add h1t, Real.rpow_one, div_eq_mul_inv]
  field_simp [h1t.ne', hL.ne']

/-- Continuity of `s ↦ c / (1 + s) ^ lam` on `Ioi (-1)`. -/
private lemma continuousOn_const_div_one_add_rpow (c lam : ℝ) :
    ContinuousOn (fun t : ℝ ↦ c / (1 + t) ^ lam) (Ioi (-1 : ℝ)) := by
  have hadd : ContinuousOn (fun t : ℝ ↦ 1 + t) (Ioi (-1 : ℝ)) :=
    (continuous_const.add continuous_id).continuousOn
  exact continuousOn_const.div
    (hadd.rpow_const fun t ht ↦ Or.inl (by linarith [mem_Ioi.mp ht]))
    fun t ht ↦ (Real.rpow_pos_of_pos (by linarith [mem_Ioi.mp ht]) lam).ne'

/-- Derivative of `t ↦ exp (∫ s in 0..t, c / (1 + s) ^ lam)` on `Ioi (-1)`. -/
private lemma hasDerivAt_exp_integral_const_div {c lam t : ℝ} (ht : t ∈ Ioi (-1 : ℝ)) :
    HasDerivAt (fun r : ℝ ↦ Real.exp (∫ s in (0 : ℝ)..r, c / (1 + s) ^ lam))
      ((c / (1 + t) ^ lam) * Real.exp (∫ s in (0 : ℝ)..t, c / (1 + s) ^ lam)) t := by
  have hcont := continuousOn_const_div_one_add_rpow c lam
  have huIcc : uIcc 0 t ⊆ Ioi (-1 : ℝ) := fun s hs ↦ by
    rw [mem_Ioi]; exact (lt_min (by norm_num : (-1 : ℝ) < 0) (mem_Ioi.mp ht)).trans_le hs.1
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.mono huIcc).intervalIntegrable
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hcont.continuousAt (isOpen_Ioi.mem_nhds ht))).exp.congr_deriv (by ring)

/-- Derivative of `s ↦ exp (c * (1 + s) ^ (1 - lam) / (1 - lam))` for `lam ≠ 1` and `t > -1`. -/
private lemma hasDerivAt_exp_one_add_rpow {c lam t : ℝ} (hlam : lam ≠ 1) (ht : -1 < t) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * (1 + s) ^ (1 - lam) / (1 - lam)))
      ((c / (1 + t) ^ lam) * Real.exp (c * (1 + t) ^ (1 - lam) / (1 - lam))) t := by
  have h1t : 0 < 1 + t := by linarith
  have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  have hL : 0 < (1 + t) ^ lam := Real.rpow_pos_of_pos h1t lam
  refine (((hasDerivAt_one_add_rpow (r := 1 - lam) ht).const_mul c).div_const
    (1 - lam)).exp.congr_deriv ?_
  rw [show 1 - lam - 1 = -lam by ring, Real.rpow_neg h1t.le]
  field_simp [h1lam, hL.ne']

/-- Continuity of `p ↦ h_prim (τ p)` on `strip T` for any differentiable primitive on `(0, ∞)`. -/
private lemma continuousOn_h_prim_strip {K γ α lam T : ℝ} {τ₀ u₀ h_prim : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (hh_deriv : ∀ s > 0, HasDerivAt h_prim (Real.sqrt (soundSpeed K γ s)) s) :
    ContinuousOn (fun p ↦ h_prim (τ p)) (strip T) :=
  (show ContinuousOn h_prim (Ioi 0) from fun s hs ↦
    (hh_deriv s hs).continuousAt.continuousWithinAt).comp
    h.contDiff_τ.continuousOn fun p hp ↦ h.pos_τ p.1 p.2 (mem_strip_iff.mp hp)

/-- Temporal derivative of `r ↦ h_prim (τ (x, r))` on `[0, t] ⊆ [0, T)`. -/
private lemma hasDerivWithinAt_h_prim_t {K γ α lam T x t s : ℝ} {τ₀ u₀ h_prim : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (hh_deriv : ∀ r > 0, HasDerivAt h_prim (Real.sqrt (soundSpeed K γ r)) r)
    (ht : t ∈ Ico 0 T) (hs : s ∈ Icc 0 t) :
    HasDerivWithinAt (fun r ↦ h_prim (τ (x, r)))
      (Real.sqrt (soundSpeed K γ (τ (x, s))) * pt τ x s) (Icc 0 t) s := by
  have hs_ico : s ∈ Ico 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  exact (hh_deriv _ (h.pos_τ x s hs_ico)).comp_hasDerivWithinAt s
    ((contDiffOn_strip_hasDerivWithinAt_pt h.contDiff_τ hs_ico).mono fun r hr ↦
      ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩)

/-- Integrating-factor comparison for `h_prim (τ (x, s))` on `[0, t]`. -/
private lemma primitive_le_of_integrating_factor {K γ α lam T x t R : ℝ}
    {τ₀ u₀ h_prim E a : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (hh_deriv : ∀ s > 0, HasDerivAt h_prim (Real.sqrt (soundSpeed K γ s)) s)
    (hh0 : 0 ≤ h_prim (τ₀ x)) (ht : t ∈ Ico 0 T) (hE_le : E 0 ≤ E t)
    (hE_d : ∀ s ∈ Icc 0 t, HasDerivWithinAt E (a s * E s) (Icc 0 t) s)
    (hineq : ∀ s ∈ Icc 0 t,
      E s * (Real.sqrt (soundSpeed K γ (τ (x, s))) * pt τ x s +
        a s * h_prim (τ (x, s))) ≤ R) :
    E t * h_prim (τ (x, t)) ≤ E t * h_prim (τ₀ x) + R * t := by
  set g : ℝ → ℝ := fun s ↦ E s * h_prim (τ (x, s)) - R * s
  have hg_d : ∀ s ∈ Icc 0 t, HasDerivWithinAt g
      (E s * (Real.sqrt (soundSpeed K γ (τ (x, s))) * pt τ x s +
        a s * h_prim (τ (x, s))) - R) (Icc 0 t) s := fun s hs ↦ by
    have hlin : HasDerivWithinAt (fun r : ℝ ↦ R * r) R (Icc 0 t) s := by
      simpa using ((hasDerivAt_id s).const_mul R).hasDerivWithinAt
    exact (((hE_d s hs).fun_mul (hasDerivWithinAt_h_prim_t h hh_deriv ht hs)).fun_sub
      hlin).congr_deriv (by ring)
  have hgt : g t ≤ g 0 :=
    le_of_hasDerivWithinAt_nonpos ht.1 hg_d fun s hs ↦ by linarith [hineq s hs]
  simp only [g, mul_zero, sub_zero, h.init_τ x] at hgt
  linarith [mul_le_mul_of_nonneg_right hE_le hh0]

/-- Monotonicity of `√(c(τ))` in `τ`: if `C₀⁻¹ < τ` then `√(c(τ)) ≤ √(c(C₀⁻¹))`. -/
private lemma sqrt_soundSpeed_le_of_inv_lt {K γ C₀ τ : ℝ} (hγ : 1 < γ)
    (hC₀ : 0 < C₀) (hτ : C₀⁻¹ < τ) :
    Real.sqrt (soundSpeed K γ τ) ≤ Real.sqrt (soundSpeed K γ C₀⁻¹) := by
  have hτpos : 0 < τ := lt_trans (inv_pos.mpr hC₀) hτ
  apply Real.sqrt_le_sqrt
  rw [soundSpeed_apply, soundSpeed_apply]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hinv : τ⁻¹ ≤ C₀ := (inv_le_comm₀ hτpos hC₀).mpr hτ.le
  calc τ ^ (-(γ + 1) / 2) = (τ⁻¹) ^ ((γ + 1) / 2) := by
        rw [Real.inv_rpow hτpos.le, ← Real.rpow_neg hτpos.le]; congr 1; ring
    _ ≤ C₀ ^ ((γ + 1) / 2) := Real.rpow_le_rpow (inv_nonneg.mpr hτpos.le) hinv (by linarith)
    _ = (C₀⁻¹) ^ (-(γ + 1) / 2) := by
        rw [Real.inv_rpow hC₀.le, ← Real.rpow_neg hC₀.le, neg_div, neg_neg]

/-- Uniform initial-time upper bounds on `√c w_x + c h(τ)` and `√c z_x + c h(τ)`. -/
private lemma init_char_bounds_of_oneSided {K γ α lam T C₀ C₁ c H₀ : ℝ}
    {τ₀ u₀ h_prim : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hγ : 1 < γ) (hC₀ : 0 < C₀) (hc : 0 ≤ c)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) (hinit : InitOneSided K γ C₀ C₁ τ₀ u₀)
    (hH : ∀ ξ, h_prim (τ₀ ξ) ≤ H₀) :
    (∀ ξ, Real.sqrt (soundSpeed K γ (τ (ξ, 0))) * px (riemannW K γ τ u) ξ 0 +
        c * h_prim (τ (ξ, 0)) ≤ Real.sqrt (soundSpeed K γ C₀⁻¹) * max C₁ 0 + c * H₀) ∧
    (∀ ξ, Real.sqrt (soundSpeed K γ (τ (ξ, 0))) * px (riemannZ K γ τ u) ξ 0 +
        c * h_prim (τ (ξ, 0)) ≤ Real.sqrt (soundSpeed K γ C₀⁻¹) * max C₁ 0 + c * H₀) := by
  have hstep : ∀ ξ D, D ≤ C₁ → Real.sqrt (soundSpeed K γ (τ₀ ξ)) * D + c * h_prim (τ₀ ξ) ≤
      Real.sqrt (soundSpeed K γ C₀⁻¹) * max C₁ 0 + c * H₀ := fun ξ D hD ↦ by
    have h1 : Real.sqrt (soundSpeed K γ (τ₀ ξ)) * D ≤
        Real.sqrt (soundSpeed K γ C₀⁻¹) * max C₁ 0 :=
      (mul_le_mul_of_nonneg_left (hD.trans (le_max_left _ _)) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (sqrt_soundSpeed_le_of_inv_lt hγ hC₀ (hinit.inv_lt_τ₀ ξ))
          (le_max_right _ _))
    linarith [mul_le_mul_of_nonneg_left (hH ξ) hc]
  exact ⟨fun ξ ↦ by rw [h.init_τ ξ, h.px_riemannW_zero ξ]; exact hstep ξ _ (hinit.w_deriv_le ξ),
    fun ξ ↦ by rw [h.init_τ ξ, h.px_riemannZ_zero ξ]; exact hstep ξ _ (hinit.z_deriv_le ξ)⟩

/-! ### Unified Step 2–3 characteristic bounds and primitive integration (`0 ≤ λ`) -/

/-- Weighted characteristic inequality `U' ≤ (damping/2) V` for `U = E (√c A + damping h - M)`
when `0 ≤ λ`. -/
private lemma hasDerivWithinAt_U_nonneg {K γ α lam t₁ t M : ℝ} {h_prim τc A B E : ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hα : 0 ≤ α) (hlam : 0 ≤ lam) (ht0 : 0 ≤ t)
    (hh_deriv : ∀ s > 0, HasDerivAt h_prim (Real.sqrt (soundSpeed K γ s)) s)
    (hh_nonneg : 0 ≤ h_prim (τc t)) (hτ_pos : 0 < τc t) (hE_pos : 0 < E t)
    (hE_d : HasDerivWithinAt E ((damping α lam t / 2) * E t) (Icc 0 t₁) t)
    (hτ_d : HasDerivWithinAt τc (B t) (Icc 0 t₁) t)
    (hA_d : HasDerivWithinAt (fun s ↦ Real.sqrt (soundSpeed K γ (τc s)) * A s)
      (-(damping α lam t / 2) * Real.sqrt (soundSpeed K γ (τc t)) * (B t + A t) -
        Real.sqrt (soundSpeed K γ (τc t)) * kD K γ (phiFun K γ (τc t)) * (A t) ^ 2)
      (Icc 0 t₁) t) :
    ∃ d, HasDerivWithinAt
      (fun s ↦ E s * (Real.sqrt (soundSpeed K γ (τc s)) * A s + damping α lam s * h_prim (τc s) -
        M)) d (Icc 0 t₁) t ∧
      d ≤ (damping α lam t / 2) * (E t * (Real.sqrt (soundSpeed K γ (τc t)) * B t +
        damping α lam t * h_prim (τc t) - M)) := by
  have hdamp_d : HasDerivWithinAt (damping α lam)
      (-(α * lam) / (1 + t) ^ (lam + 1)) (Icc 0 t₁) t := by
    simpa only [damping_def] using
      (hasDerivAt_const_div_one_add_rpow (c := α) (lam := lam) (t := t)
        (by linarith)).hasDerivWithinAt (s := Icc 0 t₁)
  have hh_d : HasDerivWithinAt (fun s ↦ h_prim (τc s))
      (Real.sqrt (soundSpeed K γ (τc t)) * B t) (Icc 0 t₁) t :=
    (hh_deriv (τc t) hτ_pos).comp_hasDerivWithinAt t hτ_d
  have hG_d := (hA_d.fun_add (hdamp_d.fun_mul hh_d)).sub_const M
  refine ⟨_, hE_d.fun_mul hG_d, ?_⟩
  have hquad : 0 ≤ Real.sqrt (soundSpeed K γ (τc t)) *
      kD K γ (phiFun K γ (τc t)) * (A t) ^ 2 :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (kD_pos hK hγ (phiFun_pos hK hγ hτ_pos)).le) (sq_nonneg _)
  have hrem : 0 ≤ (α * lam / (1 + t) ^ (lam + 1)) * h_prim (τc t) :=
    mul_nonneg (div_nonneg (mul_nonneg hα hlam)
      (Real.rpow_pos_of_pos (by linarith) _).le) hh_nonneg
  have hG_le :
      (-(damping α lam t / 2) * Real.sqrt (soundSpeed K γ (τc t)) * (B t + A t) -
          Real.sqrt (soundSpeed K γ (τc t)) * kD K γ (phiFun K γ (τc t)) * (A t) ^ 2) +
        (-(α * lam) / (1 + t) ^ (lam + 1) * h_prim (τc t) +
          damping α lam t * (Real.sqrt (soundSpeed K γ (τc t)) * B t)) ≤
      (damping α lam t / 2) *
        (Real.sqrt (soundSpeed K γ (τc t)) * B t - Real.sqrt (soundSpeed K γ (τc t)) * A t) := by
    linarith [show (-(damping α lam t / 2) * Real.sqrt (soundSpeed K γ (τc t)) * (B t + A t) -
          Real.sqrt (soundSpeed K γ (τc t)) * kD K γ (phiFun K γ (τc t)) * (A t) ^ 2) +
        (-(α * lam) / (1 + t) ^ (lam + 1) * h_prim (τc t) +
          damping α lam t * (Real.sqrt (soundSpeed K γ (τc t)) * B t)) =
        (damping α lam t / 2) *
          (Real.sqrt (soundSpeed K γ (τc t)) * B t - Real.sqrt (soundSpeed K γ (τc t)) * A t) -
        Real.sqrt (soundSpeed K γ (τc t)) * kD K γ (phiFun K γ (τc t)) * (A t) ^ 2 -
        (α * lam / (1 + t) ^ (lam + 1)) * h_prim (τc t) by ring]
  linarith [mul_le_mul_of_nonneg_left hG_le hE_pos.le]

/-- Unified characteristic maximum-principle bound for `G` and `H` when `0 ≤ λ`. -/
theorem step2_char_bound_nonneg {K γ α lam T M : ℝ} {τ₀ u₀ h_prim : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (hh_deriv : ∀ s > 0, HasDerivAt h_prim (Real.sqrt (soundSpeed K γ s)) s)
    (hh_nonneg : ∀ x, ∀ t ∈ Ico 0 T, 0 ≤ h_prim (τ (x, t)))
    (hG0 : ∀ x, Real.sqrt (soundSpeed K γ (τ (x, 0))) * px (riemannW K γ τ u) x 0 +
      damping α lam 0 * h_prim (τ (x, 0)) ≤ M)
    (hH0 : ∀ x, Real.sqrt (soundSpeed K γ (τ (x, 0))) * px (riemannZ K γ τ u) x 0 +
      damping α lam 0 * h_prim (τ (x, 0)) ≤ M) :
    ∀ x, ∀ t ∈ Ico 0 T,
      Real.sqrt (soundSpeed K γ (τ (x, t))) * px (riemannW K γ τ u) x t +
        damping α lam t * h_prim (τ (x, t)) ≤ M ∧
      Real.sqrt (soundSpeed K γ (τ (x, t))) * px (riemannZ K γ τ u) x t +
        damping α lam t * h_prim (τ (x, t)) ≤ M := by
  set b : ℝ → ℝ := fun t ↦ damping α lam t / 2
  set E : ℝ → ℝ := fun t ↦ Real.exp (∫ s in (0 : ℝ)..t, (α / 2) / (1 + s) ^ lam)
  set U : ℝ × ℝ → ℝ := fun p ↦
    E p.2 * (Real.sqrt (soundSpeed K γ (τ p)) * px (riemannW K γ τ u) p.1 p.2 +
      damping α lam p.2 * h_prim (τ p) - M)
  set V : ℝ × ℝ → ℝ := fun p ↦
    E p.2 * (Real.sqrt (soundSpeed K γ (τ p)) * px (riemannZ K γ τ u) p.1 p.2 +
      damping α lam p.2 * h_prim (τ p) - M)
  have hdamp_cont : ContinuousOn (damping α lam) (Ioi (-1 : ℝ)) :=
    (continuousOn_const_div_one_add_rpow α lam).congr fun t _ ↦ damping_apply α lam t
  have hsub_open : Ico 0 T ⊆ Ioi (-1 : ℝ) := fun t ht ↦ by rw [mem_Ioi]; linarith [ht.1]
  have hE_deriv : ∀ t ∈ Ioi (-1 : ℝ), HasDerivAt E (b t * E t) t := fun t ht ↦
    (hasDerivAt_exp_integral_const_div (c := α / 2) (lam := lam) ht).congr_deriv (by
      simp only [b, damping_apply]; ring)
  have hE_strip : ContinuousOn (fun p : ℝ × ℝ ↦ E p.2) (strip T) :=
    (show ContinuousOn E (Ico 0 T) from fun t ht ↦
      (hE_deriv t (hsub_open ht)).continuousAt.continuousWithinAt).comp
      continuousOn_snd fun p hp ↦ mem_strip_iff.mp hp
  have hsqrt_cont : ContinuousOn (fun p ↦ Real.sqrt (soundSpeed K γ (τ p))) (strip T) :=
    Real.continuous_sqrt.comp_continuousOn h.contDiffOn_soundSpeed.continuousOn
  have hdamp_strip : ContinuousOn (fun p : ℝ × ℝ ↦ damping α lam p.2) (strip T) :=
    (hdamp_cont.mono hsub_open).comp continuousOn_snd fun p hp ↦ mem_strip_iff.mp hp
  have hh_cont := continuousOn_h_prim_strip h hh_deriv
  have hUV := hyperbolic_nonpos_of_le (U := U) (V := V) (b := b) hK hγ h
    (hE_strip.mul (((hsqrt_cont.mul (continuousOn_px_strip h.contDiffOn_riemannW)).add
      (hdamp_strip.mul hh_cont)).sub continuousOn_const))
    (hE_strip.mul (((hsqrt_cont.mul (continuousOn_px_strip h.contDiffOn_riemannZ)).add
      (hdamp_strip.mul hh_cont)).sub continuousOn_const))
    ((hdamp_cont.div_const 2).mono hsub_open)
    (fun t ht ↦ div_nonneg (damping_nonneg hα ht.1) two_pos.le)
    (fun x ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hG0 x]))
    (fun x ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hH0 x]))
    (fun t₁ ht₁ γ_f hγ_cont hγ_deriv t ht ↦ by
      have hsub : Icc 0 t₁ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht₁.2⟩
      have ht_icc : t ∈ Icc 0 t₁ := Ioc_subset_Icc_self ht
      have hτ_d := hasDerivWithinAt_comp_curve_strip h.contDiff_τ hsub ht_icc (hγ_deriv t ht_icc)
      rw [h.tau_fwd_eq hγ (hsub ht_icc)] at hτ_d
      exact hasDerivWithinAt_U_nonneg hK hγ hα hlam ht_icc.1 hh_deriv
        (hh_nonneg _ _ (hsub ht_icc)) (h.pos_τ _ _ (hsub ht_icc)) (Real.exp_pos _)
        (hE_deriv t (hsub_open (hsub ht_icc))).hasDerivWithinAt hτ_d
        (step1_sqrt_soundSpeed_wx hK hγ h ht₁ hγ_cont hγ_deriv t ht_icc))
    (fun t₁ ht₁ γ_b hγ_cont hγ_deriv t ht ↦ by
      have hsub : Icc 0 t₁ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht₁.2⟩
      have ht_icc : t ∈ Icc 0 t₁ := Ioc_subset_Icc_self ht
      have hτ_d : HasDerivWithinAt (fun s ↦ τ (γ_b s, s)) (px (riemannW K γ τ u) (γ_b t) t)
          (Icc 0 t₁) t :=
        (hasDerivWithinAt_comp_curve_strip h.contDiff_τ hsub ht_icc
          (hγ_deriv t ht_icc)).congr_deriv
            (by linarith [h.tau_bwd_eq hγ (x := γ_b t) (hsub ht_icc)])
      exact hasDerivWithinAt_U_nonneg hK hγ hα hlam ht_icc.1 hh_deriv
        (hh_nonneg _ _ (hsub ht_icc)) (h.pos_τ _ _ (hsub ht_icc)) (Real.exp_pos _)
        (hE_deriv t (hsub_open (hsub ht_icc))).hasDerivWithinAt hτ_d
        ((step1_sqrt_soundSpeed_zx hK hγ h ht₁ hγ_cont hγ_deriv t ht_icc).congr_deriv (by ring)))
  intro x t ht
  obtain ⟨hU_le, hV_le⟩ := hUV x t ht
  exact ⟨by linarith [nonpos_of_mul_nonpos_right hU_le (Real.exp_pos _)],
    by linarith [nonpos_of_mul_nonpos_right hV_le (Real.exp_pos _)]⟩

/-- Differential inequality `√(c(τ)) τ_t + damping(t) h(τ) ≤ M` on `strip T` when `0 ≤ λ`. -/
theorem step2_pt_bound_nonneg {K γ α lam T M : ℝ} {τ₀ u₀ h_prim : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (hh_deriv : ∀ s > 0, HasDerivAt h_prim (Real.sqrt (soundSpeed K γ s)) s)
    (hh_nonneg : ∀ x, ∀ t ∈ Ico 0 T, 0 ≤ h_prim (τ (x, t)))
    (hG0 : ∀ x, Real.sqrt (soundSpeed K γ (τ (x, 0))) * px (riemannW K γ τ u) x 0 +
      damping α lam 0 * h_prim (τ (x, 0)) ≤ M)
    (hH0 : ∀ x, Real.sqrt (soundSpeed K γ (τ (x, 0))) * px (riemannZ K γ τ u) x 0 +
      damping α lam 0 * h_prim (τ (x, 0)) ≤ M) :
    ∀ x, ∀ t ∈ Ico 0 T,
      Real.sqrt (soundSpeed K γ (τ (x, t))) * pt τ x t +
        damping α lam t * h_prim (τ (x, t)) ≤ M := by
  have hGH := step2_char_bound_nonneg hK hγ hα hlam h hh_deriv hh_nonneg hG0 hH0
  intro x t ht
  obtain ⟨hG, hH⟩ := hGH x t ht
  have hcomb : Real.sqrt (soundSpeed K γ (τ (x, t))) *
        (px (riemannW K γ τ u) x t + px (riemannZ K γ τ u) x t) +
      2 * (damping α lam t * h_prim (τ (x, t))) ≤ 2 * M := by linarith
  rw [px_riemannW_add_px_riemannZ h x ht] at hcomb; linarith

/-- Integrated primitive upper bound `h(τ(x, t)) ≤ h(τ₀(x)) + M t` for `0 ≤ λ`. -/
theorem step2_primitive_bound_nonneg {K γ α lam T M : ℝ} {τ₀ u₀ h_prim : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (hK : 0 < K) (hγ : 1 < γ) (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hM : 0 ≤ M)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (hh_deriv : ∀ s > 0, HasDerivAt h_prim (Real.sqrt (soundSpeed K γ s)) s)
    (hh_nonneg : ∀ x, ∀ t ∈ Ico 0 T, 0 ≤ h_prim (τ (x, t)))
    (hG0 : ∀ x, Real.sqrt (soundSpeed K γ (τ (x, 0))) * px (riemannW K γ τ u) x 0 +
      damping α lam 0 * h_prim (τ (x, 0)) ≤ M)
    (hH0 : ∀ x, Real.sqrt (soundSpeed K γ (τ (x, 0))) * px (riemannZ K γ τ u) x 0 +
      damping α lam 0 * h_prim (τ (x, 0)) ≤ M) :
    ∀ x, ∀ t ∈ Ico 0 T, h_prim (τ (x, t)) ≤ h_prim (τ₀ x) + M * t := by
  have hpt := step2_pt_bound_nonneg hK hγ hα hlam h hh_deriv hh_nonneg hG0 hH0
  set E₂ : ℝ → ℝ := fun t ↦ Real.exp (∫ s in (0 : ℝ)..t, α / (1 + s) ^ lam)
  have hE₂_d : ∀ t ∈ Ioi (-1 : ℝ), HasDerivAt E₂ (damping α lam t * E₂ t) t := fun t ht ↦
    (hasDerivAt_exp_integral_const_div (c := α) (lam := lam) ht).congr_deriv
      (by rw [damping_apply])
  have hE₂_mono : MonotoneOn E₂ (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs ↦ (hE₂_d s (by rw [mem_Ioi]; linarith [mem_Ici.mp hs])).continuousAt
        |>.continuousWithinAt)
      (fun s hs ↦ (hE₂_d s (by rw [mem_Ioi]; linarith [mem_Ici.mp (interior_subset hs)]))
        |>.differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hs0 : 0 ≤ s := mem_Ici.mp (interior_subset hs)
        rw [(hE₂_d s (by rw [mem_Ioi]; linarith)).deriv]
        exact mul_nonneg (damping_nonneg hα hs0) (Real.exp_pos _).le
  intro x t ht
  have hint := primitive_le_of_integrating_factor (E := E₂) (a := damping α lam) (R := M * E₂ t)
    h hh_deriv (by rw [← h.init_τ x]; exact hh_nonneg x 0 ⟨le_rfl, h.pos_T⟩) ht
    (hE₂_mono le_rfl ht.1 ht.1)
    (fun s hs ↦ (hE₂_d s (by rw [mem_Ioi]; linarith [hs.1])).hasDerivWithinAt)
    fun s hs ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hpt x s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩)
        (Real.exp_pos _ : 0 < E₂ s).le
      have h2 := mul_le_mul_of_nonneg_right (hE₂_mono hs.1 ht.1 hs.2) hM
      linarith
  exact le_of_mul_le_mul_left (by linarith : E₂ t * h_prim (τ (x, t)) ≤
    E₂ t * (h_prim (τ₀ x) + M * t)) (Real.exp_pos _)

/-- Time-independent primitive upper bound `h(τ(x, t)) ≤ h(τ₀(x)) + M / α` for `λ = 0, α > 0`. -/
theorem step2_primitive_bound_lam_zero {K γ α T M : ℝ} {τ₀ u₀ h_prim : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hα : 0 < α) (hM : 0 ≤ M)
    (h : IsEulerSolution K γ α 0 T τ₀ u₀ τ u)
    (hh_deriv : ∀ s > 0, HasDerivAt h_prim (Real.sqrt (soundSpeed K γ s)) s)
    (hh_nonneg : ∀ x, ∀ t ∈ Ico 0 T, 0 ≤ h_prim (τ (x, t)))
    (hG0 : ∀ x, Real.sqrt (soundSpeed K γ (τ (x, 0))) * px (riemannW K γ τ u) x 0 +
      damping α 0 0 * h_prim (τ (x, 0)) ≤ M)
    (hH0 : ∀ x, Real.sqrt (soundSpeed K γ (τ (x, 0))) * px (riemannZ K γ τ u) x 0 +
      damping α 0 0 * h_prim (τ (x, 0)) ≤ M) :
    ∀ x, ∀ t ∈ Ico 0 T, h_prim (τ (x, t)) ≤ h_prim (τ₀ x) + M / α := by
  have hpt := step2_pt_bound_nonneg hK hγ hα.le le_rfl h hh_deriv hh_nonneg hG0 hH0
  intro x t ht
  set g : ℝ → ℝ := fun s ↦ Real.exp (α * s) * (h_prim (τ (x, s)) - M / α)
  have hgt : g t ≤ g 0 := le_of_hasDerivWithinAt_nonpos
    (g' := fun s ↦ Real.exp (α * s) * (Real.sqrt (soundSpeed K γ (τ (x, s))) * pt τ x s +
      α * h_prim (τ (x, s)) - M)) ht.1
    (fun s hs ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ α * r) α s := by
        simpa using (hasDerivAt_id s).const_mul α
      refine (hlin.exp.hasDerivWithinAt.fun_mul
        ((hasDerivWithinAt_h_prim_t h hh_deriv ht hs).sub_const (M / α))).congr_deriv ?_
      field_simp [hα.ne']; ring)
    fun s hs ↦ by
      have h1 := hpt x s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      simp only [damping_apply, Real.rpow_zero, div_one] at h1
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  simp only [g, mul_zero, Real.exp_zero, one_mul, h.init_τ x] at hgt
  have hh0 : 0 ≤ h_prim (τ₀ x) := by rw [← h.init_τ x]; exact hh_nonneg x 0 ⟨le_rfl, h.pos_T⟩
  have h0 : h_prim (τ₀ x) ≤ Real.exp (α * t) * h_prim (τ₀ x) := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (Real.one_le_exp (mul_nonneg hα.le ht.1)) hh0
  have hMα : 0 ≤ M / α := div_nonneg hM hα.le
  exact le_of_mul_le_mul_left (by linarith : Real.exp (α * t) * h_prim (τ (x, t)) ≤
    Real.exp (α * t) * (h_prim (τ₀ x) + M / α)) (Real.exp_pos _)

/-! ### Unified Step 4 characteristic bounds and primitive integration (`λ < 0`) -/

/-- Weighted characteristic inequality `U' ≤ ((α - 2λ)/(2(1+t)^λ)) V` for `λ < 0`. -/
private lemma hasDerivWithinAt_U_neg {K γ α lam t₁ t M : ℝ} {h_prim τc X Y A ψ : ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hα : 0 ≤ α) (hlam : lam < 0) (ht0 : 0 ≤ t)
    (hh_deriv : ∀ s > 0, HasDerivAt h_prim (Real.sqrt (soundSpeed K γ s)) s)
    (hh_nonneg : 0 ≤ h_prim (τc t)) (hτ_pos : 0 < τc t) (hA_pos : 0 < A t)
    (hA_d : HasDerivWithinAt A ((α / (2 * (1 + t) ^ lam)) * A t) (Icc 0 t₁) t)
    (hψ_d : HasDerivWithinAt ψ ((-lam / (1 + t) ^ lam) * ψ t) (Icc 0 t₁) t)
    (hτ_d : HasDerivWithinAt τc (Y t) (Icc 0 t₁) t)
    (hX_d : HasDerivWithinAt (fun s ↦ Real.sqrt (soundSpeed K γ (τc s)) * X s)
      (-(damping α lam t / 2) * Real.sqrt (soundSpeed K γ (τc t)) * (Y t + X t) -
        Real.sqrt (soundSpeed K γ (τc t)) * kD K γ (phiFun K γ (τc t)) * (X t) ^ 2)
      (Icc 0 t₁) t) :
    ∃ d, HasDerivWithinAt
      (fun s ↦ A s * (Real.sqrt (soundSpeed K γ (τc s)) * X s +
        ((α - lam) / (1 + s) ^ lam) * h_prim (τc s) - ψ s * M)) d (Icc 0 t₁) t ∧
      d ≤ ((α - 2 * lam) / (2 * (1 + t) ^ lam)) *
        (A t * (Real.sqrt (soundSpeed K γ (τc t)) * Y t +
          ((α - lam) / (1 + t) ^ lam) * h_prim (τc t) - ψ t * M)) := by
  have h1t : 0 < 1 + t := by linarith
  have hL : 0 < (1 + t) ^ lam := Real.rpow_pos_of_pos h1t lam
  have hcHat_d := (hasDerivAt_const_div_one_add_rpow (c := α - lam) (lam := lam) (t := t)
    (by linarith)).hasDerivWithinAt (s := Icc 0 t₁)
  have hh_d : HasDerivWithinAt (fun s ↦ h_prim (τc s))
      (Real.sqrt (soundSpeed K γ (τc t)) * Y t) (Icc 0 t₁) t :=
    (hh_deriv (τc t) hτ_pos).comp_hasDerivWithinAt t hτ_d
  refine ⟨_, hA_d.fun_mul ((hX_d.fun_add (hcHat_d.fun_mul hh_d)).fun_sub (hψ_d.mul_const M)), ?_⟩
  have hquad : 0 ≤ Real.sqrt (soundSpeed K γ (τc t)) *
      kD K γ (phiFun K γ (τc t)) * (X t) ^ 2 :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (kD_pos hK hγ (phiFun_pos hK hγ hτ_pos)).le) (sq_nonneg _)
  have hrpow_le : (1 + t) ^ (lam - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hrem : lam * (α - lam) * (1 - (1 + t) ^ (lam - 1)) / (1 + t) ^ (2 * lam) *
      h_prim (τc t) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hlam.le (by linarith))
        (by linarith)) (Real.rpow_pos_of_pos h1t _).le) hh_nonneg
  have hG_le :
      (-(damping α lam t / 2) * Real.sqrt (soundSpeed K γ (τc t)) * (Y t + X t) -
          Real.sqrt (soundSpeed K γ (τc t)) * kD K γ (phiFun K γ (τc t)) * (X t) ^ 2) +
        (-((α - lam) * lam) / (1 + t) ^ (lam + 1) * h_prim (τc t) +
          (α - lam) / (1 + t) ^ lam * (Real.sqrt (soundSpeed K γ (τc t)) * Y t)) ≤
      ((α - 2 * lam) / (2 * (1 + t) ^ lam)) *
          (Real.sqrt (soundSpeed K γ (τc t)) * Y t +
            ((α - lam) / (1 + t) ^ lam) * h_prim (τc t)) -
        (α / (2 * (1 + t) ^ lam)) *
          (Real.sqrt (soundSpeed K γ (τc t)) * X t +
            ((α - lam) / (1 + t) ^ lam) * h_prim (τc t)) := by
    have hident :
        (-(damping α lam t / 2) * Real.sqrt (soundSpeed K γ (τc t)) * (Y t + X t) -
            Real.sqrt (soundSpeed K γ (τc t)) * kD K γ (phiFun K γ (τc t)) * (X t) ^ 2) +
          (-((α - lam) * lam) / (1 + t) ^ (lam + 1) * h_prim (τc t) +
            (α - lam) / (1 + t) ^ lam * (Real.sqrt (soundSpeed K γ (τc t)) * Y t)) =
        ((α - 2 * lam) / (2 * (1 + t) ^ lam)) *
            (Real.sqrt (soundSpeed K γ (τc t)) * Y t +
              ((α - lam) / (1 + t) ^ lam) * h_prim (τc t)) -
          (α / (2 * (1 + t) ^ lam)) *
            (Real.sqrt (soundSpeed K γ (τc t)) * X t +
              ((α - lam) / (1 + t) ^ lam) * h_prim (τc t)) -
          Real.sqrt (soundSpeed K γ (τc t)) * kD K γ (phiFun K γ (τc t)) * (X t) ^ 2 +
          lam * (α - lam) * (1 - (1 + t) ^ (lam - 1)) / (1 + t) ^ (2 * lam) * h_prim (τc t) := by
      rw [damping_apply, Real.rpow_add h1t, Real.rpow_sub h1t, Real.rpow_one, div_eq_mul_inv,
        show (1 + t) ^ (2 * lam) = ((1 + t) ^ lam) ^ 2 by
          rw [mul_comm, Real.rpow_mul h1t.le, Real.rpow_two]]
      field_simp [h1t.ne', hL.ne']; ring
    linarith
  have hcancel :
      (α / (2 * (1 + t) ^ lam)) * A t * (Real.sqrt (soundSpeed K γ (τc t)) * X t +
          ((α - lam) / (1 + t) ^ lam) * h_prim (τc t) - ψ t * M) +
        A t * (((α - 2 * lam) / (2 * (1 + t) ^ lam)) *
            (Real.sqrt (soundSpeed K γ (τc t)) * Y t +
              ((α - lam) / (1 + t) ^ lam) * h_prim (τc t)) -
          (α / (2 * (1 + t) ^ lam)) *
            (Real.sqrt (soundSpeed K γ (τc t)) * X t +
              ((α - lam) / (1 + t) ^ lam) * h_prim (τc t)) -
          (-lam / (1 + t) ^ lam) * ψ t * M) =
      ((α - 2 * lam) / (2 * (1 + t) ^ lam)) *
        (A t * (Real.sqrt (soundSpeed K γ (τc t)) * Y t +
          ((α - lam) / (1 + t) ^ lam) * h_prim (τc t) - ψ t * M)) := by
    field_simp [hL.ne']; ring
  linarith [mul_le_mul_of_nonneg_left hG_le hA_pos.le]

/-- Unified characteristic maximum-principle bound for `Ghat` and `Hhat` when `λ < 0`. -/
theorem step4_char_bound_neg {K γ α lam T M : ℝ} {τ₀ u₀ h_prim : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hα : 0 ≤ α) (hlam : lam < 0)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (hh_deriv : ∀ s > 0, HasDerivAt h_prim (Real.sqrt (soundSpeed K γ s)) s)
    (hh_nonneg : ∀ x, ∀ t ∈ Ico 0 T, 0 ≤ h_prim (τ (x, t)))
    (hG0 : ∀ x, Real.sqrt (soundSpeed K γ (τ (x, 0))) * px (riemannW K γ τ u) x 0 +
      (α - lam) * h_prim (τ (x, 0)) ≤ Real.exp (-lam / (1 - lam)) * M)
    (hH0 : ∀ x, Real.sqrt (soundSpeed K γ (τ (x, 0))) * px (riemannZ K γ τ u) x 0 +
      (α - lam) * h_prim (τ (x, 0)) ≤ Real.exp (-lam / (1 - lam)) * M) :
    ∀ x, ∀ t ∈ Ico 0 T,
      Real.sqrt (soundSpeed K γ (τ (x, t))) * px (riemannW K γ τ u) x t +
        ((α - lam) / (1 + t) ^ lam) * h_prim (τ (x, t)) ≤
          Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam)) * M ∧
      Real.sqrt (soundSpeed K γ (τ (x, t))) * px (riemannZ K γ τ u) x t +
        ((α - lam) / (1 + t) ^ lam) * h_prim (τ (x, t)) ≤
          Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam)) * M := by
  have hlam1 : lam ≠ 1 := by linarith
  set ψ : ℝ → ℝ := fun t ↦ Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam))
  set A : ℝ → ℝ := fun t ↦ Real.exp ((α / 2) * (1 + t) ^ (1 - lam) / (1 - lam))
  set b : ℝ → ℝ := fun t ↦ (α - 2 * lam) / (2 * (1 + t) ^ lam)
  set U : ℝ × ℝ → ℝ := fun p ↦
    A p.2 * (Real.sqrt (soundSpeed K γ (τ p)) * px (riemannW K γ τ u) p.1 p.2 +
      ((α - lam) / (1 + p.2) ^ lam) * h_prim (τ p) - ψ p.2 * M)
  set V : ℝ × ℝ → ℝ := fun p ↦
    A p.2 * (Real.sqrt (soundSpeed K γ (τ p)) * px (riemannZ K γ τ u) p.1 p.2 +
      ((α - lam) / (1 + p.2) ^ lam) * h_prim (τ p) - ψ p.2 * M)
  have hsub_open : Ico 0 T ⊆ Ioi (-1 : ℝ) := fun t ht ↦ by rw [mem_Ioi]; linarith [ht.1]
  have hψ_d : ∀ t ∈ Ioi (-1 : ℝ), HasDerivAt ψ ((-lam / (1 + t) ^ lam) * ψ t) t := fun t ht ↦
    hasDerivAt_exp_one_add_rpow (c := -lam) hlam1 (mem_Ioi.mp ht)
  have hA_d : ∀ t ∈ Ioi (-1 : ℝ), HasDerivAt A ((α / (2 * (1 + t) ^ lam)) * A t) t := fun t ht ↦
    (hasDerivAt_exp_one_add_rpow (c := α / 2) hlam1 (mem_Ioi.mp ht)).congr_deriv (by ring)
  have hA_strip : ContinuousOn (fun p : ℝ × ℝ ↦ A p.2) (strip T) :=
    (show ContinuousOn A (Ico 0 T) from fun t ht ↦
      (hA_d t (hsub_open ht)).continuousAt.continuousWithinAt).comp
      continuousOn_snd fun p hp ↦ mem_strip_iff.mp hp
  have hψ_strip : ContinuousOn (fun p : ℝ × ℝ ↦ ψ p.2) (strip T) :=
    (show ContinuousOn ψ (Ico 0 T) from fun t ht ↦
      (hψ_d t (hsub_open ht)).continuousAt.continuousWithinAt).comp
      continuousOn_snd fun p hp ↦ mem_strip_iff.mp hp
  have hsqrt_cont : ContinuousOn (fun p ↦ Real.sqrt (soundSpeed K γ (τ p))) (strip T) :=
    Real.continuous_sqrt.comp_continuousOn h.contDiffOn_soundSpeed.continuousOn
  have hcHat_strip : ContinuousOn (fun p : ℝ × ℝ ↦ (α - lam) / (1 + p.2) ^ lam) (strip T) :=
    ((continuousOn_const_div_one_add_rpow (α - lam) lam).mono hsub_open).comp
      continuousOn_snd fun p hp ↦ mem_strip_iff.mp hp
  have hh_cont := continuousOn_h_prim_strip h hh_deriv
  have hUV := hyperbolic_nonpos_of_le (U := U) (V := V) (b := b) hK hγ h
    (hA_strip.mul (((hsqrt_cont.mul (continuousOn_px_strip h.contDiffOn_riemannW)).add
      (hcHat_strip.mul hh_cont)).sub (hψ_strip.mul continuousOn_const)))
    (hA_strip.mul (((hsqrt_cont.mul (continuousOn_px_strip h.contDiffOn_riemannZ)).add
      (hcHat_strip.mul hh_cont)).sub (hψ_strip.mul continuousOn_const)))
    (((continuousOn_const_div_one_add_rpow ((α - 2 * lam) / 2) lam).mono hsub_open).congr
      fun t _ ↦ by simp only [b]; ring)
    (fun t ht ↦ div_nonneg (by linarith)
      (mul_nonneg two_pos.le (Real.rpow_pos_of_pos (by linarith [ht.1]) _).le))
    (fun x ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
      have h0 := hG0 x; simp only [ψ, add_zero, Real.one_rpow, div_one, mul_one]; linarith))
    (fun x ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
      have h0 := hH0 x; simp only [ψ, add_zero, Real.one_rpow, div_one, mul_one]; linarith))
    (fun t₁ ht₁ γ_f hγ_cont hγ_deriv t ht ↦ by
      have hsub : Icc 0 t₁ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht₁.2⟩
      have ht_icc : t ∈ Icc 0 t₁ := Ioc_subset_Icc_self ht
      have hτ_d := hasDerivWithinAt_comp_curve_strip h.contDiff_τ hsub ht_icc (hγ_deriv t ht_icc)
      rw [h.tau_fwd_eq hγ (hsub ht_icc)] at hτ_d
      exact hasDerivWithinAt_U_neg hK hγ hα hlam ht_icc.1 hh_deriv
        (hh_nonneg _ _ (hsub ht_icc)) (h.pos_τ _ _ (hsub ht_icc)) (Real.exp_pos _)
        (hA_d t (hsub_open (hsub ht_icc))).hasDerivWithinAt
        (hψ_d t (hsub_open (hsub ht_icc))).hasDerivWithinAt hτ_d
        (step1_sqrt_soundSpeed_wx hK hγ h ht₁ hγ_cont hγ_deriv t ht_icc))
    (fun t₁ ht₁ γ_b hγ_cont hγ_deriv t ht ↦ by
      have hsub : Icc 0 t₁ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht₁.2⟩
      have ht_icc : t ∈ Icc 0 t₁ := Ioc_subset_Icc_self ht
      have hτ_d : HasDerivWithinAt (fun s ↦ τ (γ_b s, s)) (px (riemannW K γ τ u) (γ_b t) t)
          (Icc 0 t₁) t :=
        (hasDerivWithinAt_comp_curve_strip h.contDiff_τ hsub ht_icc
          (hγ_deriv t ht_icc)).congr_deriv
            (by linarith [h.tau_bwd_eq hγ (x := γ_b t) (hsub ht_icc)])
      exact hasDerivWithinAt_U_neg hK hγ hα hlam ht_icc.1 hh_deriv
        (hh_nonneg _ _ (hsub ht_icc)) (h.pos_τ _ _ (hsub ht_icc)) (Real.exp_pos _)
        (hA_d t (hsub_open (hsub ht_icc))).hasDerivWithinAt
        (hψ_d t (hsub_open (hsub ht_icc))).hasDerivWithinAt hτ_d
        ((step1_sqrt_soundSpeed_zx hK hγ h ht₁ hγ_cont hγ_deriv t ht_icc).congr_deriv (by ring)))
  intro x t ht
  obtain ⟨hU_le, hV_le⟩ := hUV x t ht
  exact ⟨by linarith [nonpos_of_mul_nonpos_right hU_le (Real.exp_pos _)],
    by linarith [nonpos_of_mul_nonpos_right hV_le (Real.exp_pos _)]⟩

/-- Differential inequality `√(c(τ)) τ_t + ((α - λ)/(1 + t)^λ) h(τ) ≤ ψ(t) M` when `λ < 0`. -/
theorem step4_pt_bound_neg {K γ α lam T M : ℝ} {τ₀ u₀ h_prim : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hα : 0 ≤ α) (hlam : lam < 0)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (hh_deriv : ∀ s > 0, HasDerivAt h_prim (Real.sqrt (soundSpeed K γ s)) s)
    (hh_nonneg : ∀ x, ∀ t ∈ Ico 0 T, 0 ≤ h_prim (τ (x, t)))
    (hG0 : ∀ x, Real.sqrt (soundSpeed K γ (τ (x, 0))) * px (riemannW K γ τ u) x 0 +
      (α - lam) * h_prim (τ (x, 0)) ≤ Real.exp (-lam / (1 - lam)) * M)
    (hH0 : ∀ x, Real.sqrt (soundSpeed K γ (τ (x, 0))) * px (riemannZ K γ τ u) x 0 +
      (α - lam) * h_prim (τ (x, 0)) ≤ Real.exp (-lam / (1 - lam)) * M) :
    ∀ x, ∀ t ∈ Ico 0 T,
      Real.sqrt (soundSpeed K γ (τ (x, t))) * pt τ x t +
        ((α - lam) / (1 + t) ^ lam) * h_prim (τ (x, t)) ≤
          Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam)) * M := by
  have hGH := step4_char_bound_neg hK hγ hα hlam h hh_deriv hh_nonneg hG0 hH0
  intro x t ht
  obtain ⟨hG, hH⟩ := hGH x t ht
  have hcomb : Real.sqrt (soundSpeed K γ (τ (x, t))) *
        (px (riemannW K γ τ u) x t + px (riemannZ K γ τ u) x t) +
      2 * (((α - lam) / (1 + t) ^ lam) * h_prim (τ (x, t))) ≤
        2 * (Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam)) * M) := by linarith
  rw [px_riemannW_add_px_riemannZ h x ht] at hcomb; linarith

/-- Integrated primitive upper bound for `λ < 0`:
`h(τ(x, t)) ≤ h(τ₀(x)) + M t exp(-λ (1 + t)^(1 - λ) / (1 - λ))`. -/
theorem step4_primitive_bound_neg {K γ α lam T M : ℝ} {τ₀ u₀ h_prim : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hα : 0 ≤ α) (hlam : lam < 0) (hM : 0 ≤ M)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u)
    (hh_deriv : ∀ s > 0, HasDerivAt h_prim (Real.sqrt (soundSpeed K γ s)) s)
    (hh_nonneg : ∀ x, ∀ t ∈ Ico 0 T, 0 ≤ h_prim (τ (x, t)))
    (hG0 : ∀ x, Real.sqrt (soundSpeed K γ (τ (x, 0))) * px (riemannW K γ τ u) x 0 +
      (α - lam) * h_prim (τ (x, 0)) ≤ Real.exp (-lam / (1 - lam)) * M)
    (hH0 : ∀ x, Real.sqrt (soundSpeed K γ (τ (x, 0))) * px (riemannZ K γ τ u) x 0 +
      (α - lam) * h_prim (τ (x, 0)) ≤ Real.exp (-lam / (1 - lam)) * M) :
    ∀ x, ∀ t ∈ Ico 0 T,
      h_prim (τ (x, t)) ≤
        h_prim (τ₀ x) + M * t * Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam)) := by
  have hpt := step4_pt_bound_neg hK hγ hα hlam h hh_deriv hh_nonneg hG0 hH0
  have hlam1 : lam ≠ 1 := by linarith
  set Eα : ℝ → ℝ := fun s ↦ Real.exp (α * (1 + s) ^ (1 - lam) / (1 - lam))
  set ψ : ℝ → ℝ := fun s ↦ Real.exp (-lam * (1 + s) ^ (1 - lam) / (1 - lam))
  intro x t ht
  have hint := primitive_le_of_integrating_factor (E := Eα) (a := fun s ↦ α / (1 + s) ^ lam)
    (R := M * (Eα t * ψ t)) h hh_deriv
    (by rw [← h.init_τ x]; exact hh_nonneg x 0 ⟨le_rfl, h.pos_T⟩) ht
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) (by linarith [ht.1]) (by linarith)) hα) (by linarith)))
    (fun s hs ↦
      (hasDerivAt_exp_one_add_rpow (c := α) hlam1 (by linarith [hs.1])).hasDerivWithinAt)
    fun s hs ↦ by
      have hs_ico : s ∈ Ico 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      have hdrop : 0 ≤ (-lam / (1 + s) ^ lam) * h_prim (τ (x, s)) :=
        mul_nonneg (div_nonneg (by linarith) (Real.rpow_pos_of_pos (by linarith [hs.1]) lam).le)
          (hh_nonneg x s hs_ico)
      have h0 := hpt x s hs_ico
      rw [show (α - lam) / (1 + s) ^ lam = α / (1 + s) ^ lam + (-lam / (1 + s) ^ lam) by ring]
        at h0
      have h1 := mul_le_mul_of_nonneg_left (by linarith :
        Real.sqrt (soundSpeed K γ (τ (x, s))) * pt τ x s +
          (α / (1 + s) ^ lam) * h_prim (τ (x, s)) ≤ ψ s * M) (Real.exp_pos _ : 0 < Eα s).le
      have hprod_le : Eα s * ψ s ≤ Eα t * ψ t := by
        simp only [Eα, ψ, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have heq : ∀ r : ℝ, α * r / (1 - lam) + -lam * r / (1 - lam) =
            (α - lam) / (1 - lam) * r := fun r ↦ by ring
        rw [heq, heq]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith [hs.1]) (by linarith [hs.2]) (by linarith))
          (div_nonneg (by linarith) (by linarith))
      linarith [mul_le_mul_of_nonneg_left hprod_le hM]
  exact le_of_mul_le_mul_left (by linarith : Eα t * h_prim (τ (x, t)) ≤
    Eα t * (h_prim (τ₀ x) + M * t * ψ t)) (Real.exp_pos _)

/-! ### Explicit positive density lower bounds (`1 < γ < 3` and `γ = 3`) -/

/-- Explicit time-dependent density lower bound function for `1 < γ < 3`. -/
noncomputable def densityBoundLt3 (γ lam C t : ℝ) : ℝ :=
  if 0 ≤ lam then C * (1 + t) ^ (4 / (γ - 3))
  else C * (1 + Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam)) * t) ^ (4 / (γ - 3))

theorem densityBoundLt3_def (γ lam C : ℝ) :
    densityBoundLt3 γ lam C = fun t ↦
      if 0 ≤ lam then C * (1 + t) ^ (4 / (γ - 3))
      else C * (1 + Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam)) * t) ^ (4 / (γ - 3)) := by
  rfl

@[simp]
theorem densityBoundLt3_apply (γ lam C t : ℝ) :
    densityBoundLt3 γ lam C t =
      if 0 ≤ lam then C * (1 + t) ^ (4 / (γ - 3))
      else C * (1 + Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam)) * t) ^ (4 / (γ - 3)) := by
  rfl

theorem densityBoundLt3_pos {γ lam C t : ℝ} (hC : 0 < C) (ht : 0 ≤ t) :
    0 < densityBoundLt3 γ lam C t := by
  rw [densityBoundLt3_apply]
  split_ifs
  · exact mul_pos hC (Real.rpow_pos_of_pos (by linarith) _)
  · exact mul_pos hC (Real.rpow_pos_of_pos
      (by linarith [mul_nonneg (Real.exp_pos (-lam * (1 + t) ^ (1 - lam) / (1 - lam))).le ht]) _)

/-- Initial-time bounds for `eulerH` under `InitOneSided`. -/
private lemma eulerH_init_char_bounds {K γ α lam T C₀ C₁ c : ℝ} {τ₀ u₀ : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hC₀ : 0 < C₀) (hc : 0 ≤ c)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) (hinit : InitOneSided K γ C₀ C₁ τ₀ u₀) :
    (∀ ξ, eulerH K γ (τ₀ ξ) ≤ eulerH K γ C₀) ∧
    (∀ ξ, Real.sqrt (soundSpeed K γ (τ (ξ, 0))) * px (riemannW K γ τ u) ξ 0 +
        c * eulerH K γ (τ (ξ, 0)) ≤
      Real.sqrt (soundSpeed K γ C₀⁻¹) * max C₁ 0 + c * eulerH K γ C₀) ∧
    (∀ ξ, Real.sqrt (soundSpeed K γ (τ (ξ, 0))) * px (riemannZ K γ τ u) ξ 0 +
        c * eulerH K γ (τ (ξ, 0)) ≤
      Real.sqrt (soundSpeed K γ C₀⁻¹) * max C₁ 0 + c * eulerH K γ C₀) := by
  have hH : ∀ ξ, eulerH K γ (τ₀ ξ) ≤ eulerH K γ C₀ := fun ξ ↦ by
    rw [eulerH_apply, eulerH_apply]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (lt_trans (inv_pos.mpr hC₀) (hinit.inv_lt_τ₀ ξ)).le
        (hinit.τ₀_le ξ) (by linarith))
      (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_pos hK (by linarith)).le _))
        (by linarith))
  exact ⟨hH, init_char_bounds_of_oneSided hγ1 hC₀ hc h hinit hH⟩

/-- Algebraic inversion of an upper bound on `eulerH K γ τ` into a lower bound on `τ⁻¹`. -/
private lemma inv_le_of_eulerH_le {K γ τ B f : ℝ} (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3)
    (hτ : 0 < τ) (hB : 0 < B) (hf : 0 < f) (hle : eulerH K γ τ ≤ B * f) :
    let Aγ := 4 * (K * γ) ^ ((1 : ℝ) / 4) / (3 - γ)
    ((B / Aγ) ^ (4 / (3 - γ)))⁻¹ * f ^ (4 / (γ - 3)) ≤ τ⁻¹ := by
  intro Aγ
  have h3γ : 3 - γ ≠ 0 := by linarith
  have hAγ : 0 < Aγ :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos hK (by linarith)) _))
      (by linarith)
  rw [eulerH_apply] at hle
  have hpow : τ ^ ((3 - γ) / 4) ≤ (B / Aγ) * f :=
    le_of_mul_le_mul_left (by linarith [show Aγ * ((B / Aγ) * f) = B * f by field_simp [hAγ.ne']])
      hAγ
  have hτ_le : τ ≤ (B / Aγ) ^ (4 / (3 - γ)) * f ^ (4 / (3 - γ)) := by
    have h1 := Real.rpow_le_rpow (z := 4 / (3 - γ)) (Real.rpow_nonneg hτ.le _) hpow
      (div_nonneg (by norm_num) (by linarith))
    rwa [← Real.rpow_mul hτ.le,
      show (3 - γ) / 4 * (4 / (3 - γ)) = 1 by field_simp [h3γ], Real.rpow_one,
      Real.mul_rpow (div_nonneg hB.le hAγ.le) hf.le] at h1
  have hinv := inv_anti₀ hτ hτ_le
  rwa [mul_inv, ← Real.rpow_neg hf.le,
    show -(4 / (3 - γ)) = 4 / (γ - 3) by
      field_simp [h3γ, show γ - 3 ≠ 0 by linarith]; ring] at hinv

/-- Explicit positive density-bound prefactor `C` for `1 < γ < 3` under one-sided initial data
`InitOneSided K γ C₀ C₁`. -/
noncomputable def densityConstLt3 (K γ α lam C₀ C₁ : ℝ) : ℝ :=
  let H₀ := eulerH K γ C₀
  let Aγ := 4 * (K * γ) ^ ((1 : ℝ) / 4) / (3 - γ)
  let M := Real.sqrt (soundSpeed K γ C₀⁻¹) * max C₁ 0 +
    (if 0 ≤ lam then α else α - lam) * H₀
  ((max H₀ M / Aγ) ^ (4 / (3 - γ)))⁻¹

theorem densityConstLt3_def (K γ α lam C₀ : ℝ) :
    densityConstLt3 K γ α lam C₀ = fun C₁ ↦
      let H₀ := eulerH K γ C₀
      let Aγ := 4 * (K * γ) ^ ((1 : ℝ) / 4) / (3 - γ)
      let M := Real.sqrt (soundSpeed K γ C₀⁻¹) * max C₁ 0 +
        (if 0 ≤ lam then α else α - lam) * H₀
      ((max H₀ M / Aγ) ^ (4 / (3 - γ)))⁻¹ := by rfl

@[simp]
theorem densityConstLt3_apply (K γ α lam C₀ C₁ : ℝ) :
    densityConstLt3 K γ α lam C₀ C₁ =
      ((max (eulerH K γ C₀)
          (Real.sqrt (soundSpeed K γ C₀⁻¹) * max C₁ 0 +
            (if 0 ≤ lam then α else α - lam) * eulerH K γ C₀) /
        (4 * (K * γ) ^ ((1 : ℝ) / 4) / (3 - γ))) ^ (4 / (3 - γ)))⁻¹ := by rfl

theorem densityConstLt3_pos {K γ α C₀ : ℝ} (lam C₁ : ℝ)
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hC₀ : 0 < C₀) :
    0 < densityConstLt3 K γ α lam C₀ C₁ := by
  rw [densityConstLt3_apply]
  have hH₀ : 0 < eulerH K γ C₀ := eulerH_pos hK hγ1 hγ3 hC₀
  have hAγ : 0 < 4 * (K * γ) ^ ((1 : ℝ) / 4) / (3 - γ) :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos hK (by linarith)) _))
      (by linarith)
  exact inv_pos.mpr (Real.rpow_pos_of_pos
    (div_pos (lt_of_lt_of_le hH₀ (le_max_left _ _)) hAγ) _)

/-- Explicit-constant density lower bound for `1 < γ < 3` and arbitrary `λ ∈ ℝ` under one-sided
initial data `InitOneSided`. -/
theorem density_lower_bound_lt_three_oneSided_explicit {K γ α lam T C₀ C₁ : ℝ}
    {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α) (hC₀ : 0 < C₀)
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) (hinit : InitOneSided K γ C₀ C₁ τ₀ u₀) :
    ∀ x, ∀ t ∈ Ico 0 T,
      densityBoundLt3 γ lam (densityConstLt3 K γ α lam C₀ C₁) t ≤ (τ (x, t))⁻¹ := by
  set H₀ : ℝ := eulerH K γ C₀
  have hH₀_pos : 0 < H₀ := eulerH_pos hK hγ1 hγ3 hC₀
  intro x t ht
  by_cases hlam : 0 ≤ lam
  · set M : ℝ := Real.sqrt (soundSpeed K γ C₀⁻¹) * max C₁ 0 + α * H₀
    set B : ℝ := max H₀ M
    have hM : 0 ≤ M := add_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)) (mul_nonneg hα hH₀_pos.le)
    have hB : 0 < B := lt_of_lt_of_le hH₀_pos (le_max_left _ _)
    obtain ⟨hinit_H, hG0, hH0⟩ := eulerH_init_char_bounds hK hγ1 hγ3 hC₀ hα h hinit
    have hd0 : damping α lam 0 = α := by rw [damping_apply, add_zero, Real.one_rpow, div_one]
    have hprim := step2_primitive_bound_nonneg hK hγ1 hα hlam hM h
      (fun s hs ↦ hasDerivAt_eulerH hK hγ1 hγ3 hs)
      (fun ξ s hs ↦ (eulerH_pos hK hγ1 hγ3 (h.pos_τ ξ s hs)).le)
      (by simpa only [hd0] using hG0) (by simpa only [hd0] using hH0) x t ht
    have hle : eulerH K γ (τ (x, t)) ≤ B * (1 + t) := by
      linarith [(hinit_H x).trans (le_max_left H₀ M),
        mul_le_mul_of_nonneg_right (le_max_right H₀ M) ht.1]
    have hinv := inv_le_of_eulerH_le hK hγ1 hγ3 (h.pos_τ x t ht) hB (by linarith [ht.1]) hle
    rw [densityBoundLt3_apply, densityConstLt3_apply]
    simp only [hlam, ↓reduceIte]
    exact hinv
  · push Not at hlam
    set M : ℝ := Real.sqrt (soundSpeed K γ C₀⁻¹) * max C₁ 0 + (α - lam) * H₀
    set B : ℝ := max H₀ M
    have hM : 0 ≤ M := add_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)) (mul_nonneg (by linarith) hH₀_pos.le)
    have hB : 0 < B := lt_of_lt_of_le hH₀_pos (le_max_left _ _)
    obtain ⟨hinit_H, hG0, hH0⟩ :=
      eulerH_init_char_bounds (c := α - lam) hK hγ1 hγ3 hC₀ (by linarith) h hinit
    have hψ0 : M ≤ Real.exp (-lam / (1 - lam)) * M := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (Real.one_le_exp (div_nonneg (by linarith) (by linarith))) hM
    have hprim := step4_primitive_bound_neg hK hγ1 hα hlam hM h
      (fun s hs ↦ hasDerivAt_eulerH hK hγ1 hγ3 hs)
      (fun ξ s hs ↦ (eulerH_pos hK hγ1 hγ3 (h.pos_τ ξ s hs)).le)
      (fun ξ ↦ (hG0 ξ).trans hψ0) (fun ξ ↦ (hH0 ξ).trans hψ0) x t ht
    set f : ℝ := 1 + Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam)) * t
    have hle : eulerH K γ (τ (x, t)) ≤ B * f := by
      have hMt := mul_le_mul_of_nonneg_right (le_max_right H₀ M)
        (mul_nonneg (Real.exp_pos (-lam * (1 + t) ^ (1 - lam) / (1 - lam))).le ht.1)
      linarith [(hinit_H x).trans (le_max_left H₀ M),
        show M * t * Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam)) =
          M * (Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam)) * t) by ring]
    have hf : 0 < f := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Real.exp_pos _).le ht.1)
    have hinv := inv_le_of_eulerH_le hK hγ1 hγ3 (h.pos_τ x t ht) hB hf hle
    have hnot : ¬ 0 ≤ lam := not_le.mpr hlam
    rw [densityBoundLt3_apply, densityConstLt3_apply]
    simp only [hnot, ↓reduceIte]
    exact hinv

/-- Density lower bound for `1 < γ < 3` and arbitrary `λ ∈ ℝ` under one-sided initial data. -/
theorem density_lower_bound_lt_three_oneSided {K γ α C₀ : ℝ} (lam C₁ : ℝ)
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α) (hC₀ : 0 < C₀) :
    ∃ C > 0, ∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
      IsEulerSolution K γ α lam T τ₀ u₀ τ u →
      InitOneSided K γ C₀ C₁ τ₀ u₀ →
      ∀ x, ∀ t ∈ Ico 0 T, densityBoundLt3 γ lam C t ≤ (τ (x, t))⁻¹ :=
  ⟨densityConstLt3 K γ α lam C₀ C₁, densityConstLt3_pos lam C₁ hK hγ1 hγ3 hC₀,
    fun h hinit ↦ density_lower_bound_lt_three_oneSided_explicit hK hγ1 hγ3 hα hC₀ h hinit⟩

/-- Density lower bound for `1 < γ < 3` and arbitrary `λ ∈ ℝ` under `InitBound110`. -/
theorem density_lower_bound_lt_three {K γ α C₀ : ℝ} (lam : ℝ)
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 ≤ α) (hC₀ : 0 < C₀) :
    ∃ C > 0, ∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
      IsEulerSolution K γ α lam T τ₀ u₀ τ u →
      InitBound110 C₀ τ₀ u₀ →
      ∀ x, ∀ t ∈ Ico 0 T, densityBoundLt3 γ lam C t ≤ (τ (x, t))⁻¹ := by
  obtain ⟨C, hC, hbd⟩ := density_lower_bound_lt_three_oneSided (K := K) (γ := γ) (α := α)
    (C₀ := C₀) lam (C₀ + Real.sqrt (K * γ) * C₀ ^ ((γ + 1) / 2) * C₀) hK hγ1 hγ3 hα hC₀
  exact ⟨C, hC, fun h hinit ↦ hbd h (hinit.toInitOneSided hK hγ1 h.contDiff_τ₀)⟩

/-- Explicit time-dependent density lower bound function for `γ = 3`. -/
noncomputable def densityBoundEq3 (lam C₀ Mhat t : ℝ) : ℝ :=
  if 0 ≤ lam then C₀⁻¹ * Real.exp (-Mhat * t)
  else C₀⁻¹ * Real.exp (-Mhat * t * Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam)))

theorem densityBoundEq3_def (lam C₀ Mhat : ℝ) :
    densityBoundEq3 lam C₀ Mhat = fun t ↦
      if 0 ≤ lam then C₀⁻¹ * Real.exp (-Mhat * t)
      else C₀⁻¹ * Real.exp (-Mhat * t * Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam))) := by
  rfl

@[simp]
theorem densityBoundEq3_apply (lam C₀ Mhat t : ℝ) :
    densityBoundEq3 lam C₀ Mhat t =
      if 0 ≤ lam then C₀⁻¹ * Real.exp (-Mhat * t)
      else C₀⁻¹ * Real.exp (-Mhat * t * Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam))) := by
  rfl

theorem densityBoundEq3_pos {lam C₀ Mhat t : ℝ} (hC₀ : 0 < C₀) :
    0 < densityBoundEq3 lam C₀ Mhat t := by
  rw [densityBoundEq3_apply]; split_ifs <;> exact mul_pos (inv_pos.mpr hC₀) (Real.exp_pos _)

/-- Initial-time and strip nonnegativity bounds for `eulerH3` under `InitOneSided`. -/
private lemma eulerH3_init_char_bounds {K α lam T C₀ C₁ c : ℝ} {τ₀ u₀ : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (hK : 0 < K) (hα : 0 ≤ α) (hC₀ : 0 < C₀) (hc : 0 ≤ c)
    (h : IsEulerSolution K 3 α lam T τ₀ u₀ τ u) (hinit : InitOneSided K 3 C₀ C₁ τ₀ u₀) :
    let Ctilde := repairedC0Tilde K 3 C₀
    let H₀ := max (eulerH3 K Ctilde C₀) 0
    (∀ ξ, ∀ s ∈ Ico 0 T, 0 ≤ eulerH3 K Ctilde (τ (ξ, s))) ∧
    (∀ ξ, Real.sqrt (soundSpeed K 3 (τ (ξ, 0))) * px (riemannW K 3 τ u) ξ 0 +
        c * eulerH3 K Ctilde (τ (ξ, 0)) ≤
      Real.sqrt (soundSpeed K 3 C₀⁻¹) * max C₁ 0 + c * H₀) ∧
    (∀ ξ, Real.sqrt (soundSpeed K 3 (τ (ξ, 0))) * px (riemannZ K 3 τ u) ξ 0 +
        c * eulerH3 K Ctilde (τ (ξ, 0)) ≤
      Real.sqrt (soundSpeed K 3 C₀⁻¹) * max C₁ 0 + c * H₀) := by
  intro Ctilde H₀
  have hγ3 : (1 : ℝ) < 3 := by norm_num
  have hCt : 0 < Ctilde := repairedC0Tilde_pos hK hγ3 hC₀
  have hub := lem1_1_uniform_bound hK hγ3 hα h hinit.toInitBound17 le_rfl
  have hH : ∀ ξ, eulerH3 K Ctilde (τ₀ ξ) ≤ H₀ := fun ξ ↦ by
    refine le_trans ?_ (le_max_left _ _)
    rw [eulerH3_apply, eulerH3_apply]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (mul_pos hCt (lt_trans (inv_pos.mpr hC₀) (hinit.inv_lt_τ₀ ξ)))
        (mul_le_mul_of_nonneg_left (hinit.τ₀_le ξ) hCt.le)) (Real.rpow_nonneg (by linarith) _)
  exact ⟨fun ξ s hs ↦ eulerH3_nonneg hK hCt (hub.2 ξ s hs).2.1,
    init_char_bounds_of_oneSided hγ3 hC₀ hc h hinit hH⟩

/-- Algebraic inversion of an upper bound on `eulerH3 K Ctilde τ` into a lower bound on `τ⁻¹`. -/
private lemma inv_le_of_eulerH3_le {K Ctilde C₀ τ₀_val τ R : ℝ}
    (hK : 0 < K) (hCt : 0 < Ctilde) (hτ₀_pos : 0 < τ₀_val) (hτ₀_le : τ₀_val ≤ C₀) (hτ : 0 < τ)
    (hle : eulerH3 K Ctilde τ ≤ eulerH3 K Ctilde τ₀_val + (3 * K) ^ ((1 : ℝ) / 4) * R) :
    C₀⁻¹ * Real.exp (-R) ≤ τ⁻¹ := by
  set A₃ : ℝ := (3 * K) ^ ((1 : ℝ) / 4)
  have hA₃ : 0 < A₃ := Real.rpow_pos_of_pos (by linarith) _
  rw [eulerH3_apply, eulerH3_apply] at hle
  have hlog : Real.log (Ctilde * τ) ≤ Real.log (Ctilde * τ₀_val) + R :=
    le_of_mul_le_mul_left (by linarith : A₃ * Real.log (Ctilde * τ) ≤
      A₃ * (Real.log (Ctilde * τ₀_val) + R)) hA₃
  have hdiv : Real.log (τ / τ₀_val) ≤ R := by
    have hsub : Real.log (Ctilde * τ) - Real.log (Ctilde * τ₀_val) = Real.log (τ / τ₀_val) := by
      rw [← Real.log_div (mul_pos hCt hτ).ne' (mul_pos hCt hτ₀_pos).ne',
        mul_div_mul_left τ τ₀_val hCt.ne']
    linarith
  have hexp : τ / τ₀_val ≤ Real.exp R := by
    have h1 := Real.exp_le_exp.mpr hdiv; rwa [Real.exp_log (div_pos hτ hτ₀_pos)] at h1
  have hτ_le : τ ≤ C₀ * Real.exp R :=
    (by simpa only [mul_comm] using (div_le_iff₀ hτ₀_pos).mp hexp : τ ≤ τ₀_val * Real.exp R).trans
      (mul_le_mul_of_nonneg_right hτ₀_le (Real.exp_pos _).le)
  have hinv := inv_anti₀ hτ hτ_le
  rwa [mul_inv, ← Real.exp_neg] at hinv

/-- Density lower bound for `γ = 3` and arbitrary `λ ∈ ℝ` under one-sided initial data. -/
theorem density_lower_bound_eq_three_oneSided {K α C₀ : ℝ} (lam C₁ : ℝ)
    (hK : 0 < K) (hα : 0 ≤ α) (hC₀ : 0 < C₀) :
    ∃ Mhat > 0, ∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
      IsEulerSolution K 3 α lam T τ₀ u₀ τ u →
      InitOneSided K 3 C₀ C₁ τ₀ u₀ →
      ∀ x, ∀ t ∈ Ico 0 T, densityBoundEq3 lam C₀ Mhat t ≤ (τ (x, t))⁻¹ := by
  have hγ3 : (1 : ℝ) < 3 := by norm_num
  set Ctilde : ℝ := repairedC0Tilde K 3 C₀
  have hCt_pos : 0 < Ctilde := repairedC0Tilde_pos hK hγ3 hC₀
  set H₀ : ℝ := max (eulerH3 K Ctilde C₀) 0
  set A₃ : ℝ := (3 * K) ^ ((1 : ℝ) / 4)
  have hA₃_pos : 0 < A₃ := Real.rpow_pos_of_pos (by linarith) _
  by_cases hlam : 0 ≤ lam
  · set M : ℝ := Real.sqrt (soundSpeed K 3 C₀⁻¹) * max C₁ 0 + α * H₀ + 1
    have hM_pos : 0 < M := by
      linarith [add_nonneg (mul_nonneg (Real.sqrt_nonneg (soundSpeed K 3 C₀⁻¹))
        (le_max_right C₁ 0)) (mul_nonneg hα (le_max_right (eulerH3 K Ctilde C₀) 0))]
    set Mhat : ℝ := M / A₃
    refine ⟨Mhat, div_pos hM_pos hA₃_pos, fun {T τ₀ u₀ τ u} h hinit x t ht ↦ ?_⟩
    obtain ⟨hh_nn, hG0, hH0⟩ := eulerH3_init_char_bounds hK hα hC₀ hα h hinit
    have hd0 : damping α lam 0 = α := by rw [damping_apply, add_zero, Real.one_rpow, div_one]
    have hprim := step2_primitive_bound_nonneg hK hγ3 hα hlam hM_pos.le h
      (fun s hs ↦ hasDerivAt_eulerH3 hK hCt_pos hs) hh_nn
      (fun ξ ↦ by rw [hd0]; linarith [hG0 ξ]) (fun ξ ↦ by rw [hd0]; linarith [hH0 ξ]) x t ht
    have hinv := inv_le_of_eulerH3_le (R := Mhat * t) hK hCt_pos
      (lt_trans (inv_pos.mpr hC₀) (hinit.inv_lt_τ₀ x)) (hinit.τ₀_le x) (h.pos_τ x t ht) (by
        linarith [show (3 * K) ^ ((1 : ℝ) / 4) * (Mhat * t) = M * t by
          simp only [Mhat, A₃]; field_simp [hA₃_pos.ne']])
    rw [densityBoundEq3_apply]; split_ifs; simpa only [neg_mul] using hinv
  · push Not at hlam
    set M : ℝ := Real.sqrt (soundSpeed K 3 C₀⁻¹) * max C₁ 0 + (α - lam) * H₀ + 1
    have hM_pos : 0 < M := by
      linarith [add_nonneg (mul_nonneg (Real.sqrt_nonneg (soundSpeed K 3 C₀⁻¹))
        (le_max_right C₁ 0)) (mul_nonneg (by linarith : 0 ≤ α - lam)
          (le_max_right (eulerH3 K Ctilde C₀) 0))]
    set Mhat : ℝ := M / A₃
    refine ⟨Mhat, div_pos hM_pos hA₃_pos, fun {T τ₀ u₀ τ u} h hinit x t ht ↦ ?_⟩
    obtain ⟨hh_nn, hG0, hH0⟩ :=
      eulerH3_init_char_bounds (c := α - lam) hK hα hC₀ (by linarith) h hinit
    have hψ0 : M ≤ Real.exp (-lam / (1 - lam)) * M := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (Real.one_le_exp (div_nonneg (by linarith) (by linarith))) hM_pos.le
    have hprim := step4_primitive_bound_neg hK hγ3 hα hlam hM_pos.le h
      (fun s hs ↦ hasDerivAt_eulerH3 hK hCt_pos hs) hh_nn
      (fun ξ ↦ (hG0 ξ).trans (by linarith)) (fun ξ ↦ (hH0 ξ).trans (by linarith)) x t ht
    set R : ℝ := Mhat * t * Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam))
    have hinv := inv_le_of_eulerH3_le (R := R) hK hCt_pos
      (lt_trans (inv_pos.mpr hC₀) (hinit.inv_lt_τ₀ x)) (hinit.τ₀_le x) (h.pos_τ x t ht) (by
        linarith [show (3 * K) ^ ((1 : ℝ) / 4) * R =
          M * t * Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam)) by
            simp only [R, Mhat, A₃]; field_simp [hA₃_pos.ne']])
    rw [densityBoundEq3_apply]; split_ifs
    · linarith
    · simpa only [show -R = -Mhat * t * Real.exp (-lam * (1 + t) ^ (1 - lam) / (1 - lam)) by
        simp only [R]; ring] using hinv

/-- Density lower bound for `γ = 3` and arbitrary `λ ∈ ℝ` under `InitBound110`. -/
theorem density_lower_bound_eq_three {K α C₀ : ℝ} (lam : ℝ)
    (hK : 0 < K) (hα : 0 ≤ α) (hC₀ : 0 < C₀) :
    ∃ Mhat > 0, ∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
      IsEulerSolution K 3 α lam T τ₀ u₀ τ u →
      InitBound110 C₀ τ₀ u₀ →
      ∀ x, ∀ t ∈ Ico 0 T, densityBoundEq3 lam C₀ Mhat t ≤ (τ (x, t))⁻¹ := by
  obtain ⟨Mhat, hMhat, hbd⟩ := density_lower_bound_eq_three_oneSided (K := K) (α := α) (C₀ := C₀)
    lam (C₀ + Real.sqrt (K * 3) * C₀ ^ (((3 : ℝ) + 1) / 2) * C₀) hK hα hC₀
  exact ⟨Mhat, hMhat, fun h hinit ↦ hbd h (hinit.toInitOneSided hK (by norm_num) h.contDiff_τ₀)⟩

/-- Time-independent positive density lower bound for `1 < γ < 3`, `λ = 0`, and `α > 0`. -/
theorem density_lower_bound_lt_three_lam_zero {K γ α C₀ : ℝ}
    (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hα : 0 < α) (hC₀ : 0 < C₀) :
    ∃ C > 0, ∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
      IsEulerSolution K γ α 0 T τ₀ u₀ τ u →
      InitBound110 C₀ τ₀ u₀ →
      ∀ x, ∀ t ∈ Ico 0 T, C ≤ (τ (x, t))⁻¹ := by
  set C₁ : ℝ := C₀ + Real.sqrt (K * γ) * C₀ ^ ((γ + 1) / 2) * C₀
  set H₀ : ℝ := eulerH K γ C₀
  set Aγ : ℝ := 4 * (K * γ) ^ ((1 : ℝ) / 4) / (3 - γ)
  have hH₀_pos : 0 < H₀ := eulerH_pos hK hγ1 hγ3 hC₀
  have hAγ_pos : 0 < Aγ :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos hK (by linarith)) _))
      (by linarith)
  set M : ℝ := Real.sqrt (soundSpeed K γ C₀⁻¹) * max C₁ 0 + α * H₀
  have hM : 0 ≤ M := add_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)) (mul_nonneg hα.le hH₀_pos.le)
  set B : ℝ := H₀ + M / α
  have hB : 0 < B := add_pos_of_pos_of_nonneg hH₀_pos (div_nonneg hM hα.le)
  refine ⟨((B / Aγ) ^ (4 / (3 - γ)))⁻¹, inv_pos.mpr (Real.rpow_pos_of_pos (div_pos hB hAγ_pos) _),
    fun {T τ₀ u₀ τ u} h hinit110 x t ht ↦ ?_⟩
  obtain ⟨hinit_H, hG0, hH0⟩ :=
    eulerH_init_char_bounds hK hγ1 hγ3 hC₀ hα.le h (hinit110.toInitOneSided hK hγ1 h.contDiff_τ₀)
  have hd0 : damping α 0 0 = α := by rw [damping_apply, add_zero, Real.one_rpow, div_one]
  have hprim := step2_primitive_bound_lam_zero hK hγ1 hα hM h
    (fun s hs ↦ hasDerivAt_eulerH hK hγ1 hγ3 hs)
    (fun ξ s hs ↦ (eulerH_pos hK hγ1 hγ3 (h.pos_τ ξ s hs)).le)
    (by simpa only [hd0] using hG0) (by simpa only [hd0] using hH0) x t ht
  simpa only [Real.one_rpow, mul_one] using
    inv_le_of_eulerH_le hK hγ1 hγ3 (h.pos_τ x t ht) hB one_pos (by linarith [hinit_H x])

/-- Time-independent positive density lower bound for `γ = 3`, `λ = 0`, and `α > 0`. -/
theorem density_lower_bound_eq_three_lam_zero {K α C₀ : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hC₀ : 0 < C₀) :
    ∃ C > 0, ∀ {T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ},
      IsEulerSolution K 3 α 0 T τ₀ u₀ τ u →
      InitBound110 C₀ τ₀ u₀ →
      ∀ x, ∀ t ∈ Ico 0 T, C ≤ (τ (x, t))⁻¹ := by
  have hγ3 : (1 : ℝ) < 3 := by norm_num
  set C₁ : ℝ := C₀ + Real.sqrt (K * 3) * C₀ ^ (((3 : ℝ) + 1) / 2) * C₀
  set Ctilde : ℝ := repairedC0Tilde K 3 C₀
  have hCt_pos : 0 < Ctilde := repairedC0Tilde_pos hK hγ3 hC₀
  set H₀ : ℝ := max (eulerH3 K Ctilde C₀) 0
  set A₃ : ℝ := (3 * K) ^ ((1 : ℝ) / 4)
  have hA₃_pos : 0 < A₃ := Real.rpow_pos_of_pos (by linarith) _
  set M : ℝ := Real.sqrt (soundSpeed K 3 C₀⁻¹) * max C₁ 0 + α * H₀ + 1
  have hM_pos : 0 < M := by
    linarith [add_nonneg (mul_nonneg (Real.sqrt_nonneg (soundSpeed K 3 C₀⁻¹))
      (le_max_right C₁ 0)) (mul_nonneg hα.le (le_max_right (eulerH3 K Ctilde C₀) 0))]
  set R : ℝ := M / (α * A₃)
  refine ⟨C₀⁻¹ * Real.exp (-R), mul_pos (inv_pos.mpr hC₀) (Real.exp_pos _),
    fun {T τ₀ u₀ τ u} h hinit110 x t ht ↦ ?_⟩
  have hinit := hinit110.toInitOneSided hK hγ3 h.contDiff_τ₀
  obtain ⟨hh_nn, hG0, hH0⟩ := eulerH3_init_char_bounds hK hα.le hC₀ hα.le h hinit
  have hd0 : damping α 0 0 = α := by rw [damping_apply, add_zero, Real.one_rpow, div_one]
  have hprim := step2_primitive_bound_lam_zero hK hγ3 hα hM_pos.le h
    (fun s hs ↦ hasDerivAt_eulerH3 hK hCt_pos hs) hh_nn
    (fun ξ ↦ by rw [hd0]; exact (hG0 ξ).trans (by linarith :
      Real.sqrt (soundSpeed K 3 C₀⁻¹) * max C₁ 0 + α * H₀ ≤ M))
    (fun ξ ↦ by rw [hd0]; exact (hH0 ξ).trans (by linarith :
      Real.sqrt (soundSpeed K 3 C₀⁻¹) * max C₁ 0 + α * H₀ ≤ M)) x t ht
  exact inv_le_of_eulerH3_le hK hCt_pos (lt_trans (inv_pos.mpr hC₀) (hinit.inv_lt_τ₀ x))
    (hinit.τ₀_le x) (h.pos_τ x t ht) (by
      linarith [show (3 * K) ^ ((1 : ℝ) / 4) * R = M / α by
        simp only [R, A₃]; field_simp [hα.ne', hA₃_pos.ne']])

end Papers.arxiv_2201_07957

end
