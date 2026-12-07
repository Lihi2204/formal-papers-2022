module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v2), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02110.ShellSmallDimBound

import PaperLib.Geometry.Sphere.CapVolume
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Molavian-Jazi–Laneman Single-Shell Output Density Upper Bound (`1 ≤ n`)

This module proves the non-asymptotic Molavian-Jazi–Laneman single-shell output density upper bound
(`main.tex:670`, citing `[MolavianJazi.2015, Appendix B]`) for large blocklengths `4 ≤ n` and
combines it with `ShellSmallDimBound` for all `1 ≤ n` with sharpened constant `12 < 27 √(π / 8)`
(`shellOutputDensity_le_pOutShellWithConst`) and the paper's stated constant $c = 27\sqrt{\pi/8}$
(`shellOutputDensity_le_pOutShell`).

## Main declarations

- `shellOutputDensity_ge_four_le`: upper bound in dimensions `4 ≤ n` with constant `12`.
- `twelve_le_shellOutConstant`: `12 ≤ shellOutConstant`.
- `shellOutputDensity_le_pOutShellWithConst`: unified upper bound for `1 ≤ n` with constant `12`.
- `shellOutputDensity_le_pOutShell`: unified upper bound for `1 ≤ n` with `shellOutConstant`.

## Source correspondence

`main.tex` (`arXiv:2202.02110v2`):
- Appendix C.2 (`\eqref{eq:shell_output_approx_concatenated}`, `main.tex:668–672`):
  `shellOutputDensity_le_pOutShell`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2202_02110

private lemma exp_one_lt_three : Real.exp 1 < 3 :=
  Real.exp_one_lt_d9.trans (by norm_num)

private lemma exp_three_halves_lt_nine_halves : Real.exp (3 / 2 : ℝ) < 9 / 2 := by
  have h1 : Real.exp 1 < 2.7183 := Real.exp_one_lt_d9.trans (by norm_num)
  have hsq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; ring
  have hpow : Real.exp 1 ^ 3 < (9 / 2 : ℝ) ^ 2 := by
    have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hlt : Real.exp 1 ^ 3 < (2.7183 : ℝ) ^ 3 := pow_lt_pow_left₀ h1 hpos (by norm_num)
    linarith [show (2.7183 : ℝ) ^ 3 < (9 / 2 : ℝ) ^ 2 by norm_num]
  nlinarith [Real.exp_pos (3 / 2 : ℝ)]

private lemma intervalIntegral_exp_mul_le {c a b : ℝ} (hc : 0 < c) :
    ∫ x in a..b, Real.exp (c * x) ≤ Real.exp (c * b) / c := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ Real.exp (c * t) / c) (Real.exp (c * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have h2 := ((Real.hasDerivAt_exp (c * x)).comp x h1).div_const c
    simpa [Function.comp_def, mul_div_cancel_right₀ _ hc.ne'] using h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  have hnonneg : 0 ≤ Real.exp (c * a) / c := by positivity
  linarith [sub_div (Real.exp (c * b)) (Real.exp (c * a)) c]

/-! ### Large-dimension bound (`4 ≤ n`) -/

private lemma shellLogIntegrand_concavity {α ustar c : ℝ} (hα : 0 < α)
    (hustar_eq : ustar = 2 * α / (1 + Real.sqrt (1 + 4 * α ^ 2)))
    {D : Set ℝ} (hD : Convex ℝ D) (hD_sub : D ⊆ Ioo (-1) 1) (hu_mem : ustar ∈ D)
    (hc_bound : ∀ s ∈ D, c ≤ (1 + s ^ 2) / (1 - s ^ 2) ^ 2) :
    ∀ s ∈ D, (α * s + (1 / 2) * Real.log (1 - s ^ 2)) -
      (α * ustar + (1 / 2) * Real.log (1 - ustar ^ 2)) ≤ -(c / 2) * (s - ustar) ^ 2 := by
  let φ : ℝ → ℝ := fun s ↦ α * s + (1 / 2) * Real.log (1 - s ^ 2) + (c / 2) * (s - ustar) ^ 2
  let φ' : ℝ → ℝ := fun s ↦ α - s / (1 - s ^ 2) + c * (s - ustar)
  have hφ_deriv : ∀ s ∈ Ioo (-1 : ℝ) 1, HasDerivAt φ (φ' s) s := by
    intro s hs
    have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hd1 : HasDerivAt (fun x : ℝ ↦ α * x) α s := by
      simpa using (hasDerivAt_id s).const_mul α
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * s) s := by
      simpa using ((hasDerivAt_pow 2 s).const_sub 1)
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 - x ^ 2))
        (-s / (1 - s ^ 2)) s := by
      refine (((Real.hasDerivAt_log h1s.ne').comp s hsub).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      field_simp [h1s.ne']
    have hd3 : HasDerivAt (fun x : ℝ ↦ (c / 2 : ℝ) * (x - ustar) ^ 2) (c * (s - ustar)) s := by
      have hlin : HasDerivAt (fun x : ℝ ↦ x - ustar) 1 s := (hasDerivAt_id s).sub_const ustar
      refine (((hasDerivAt_pow 2 (s - ustar)).comp s hlin).const_mul (c / 2 : ℝ)).congr_deriv ?_
      simp
      ring
    exact ((hd1.add hd2).add hd3).congr_deriv (by dsimp only [φ']; ring)
  have hφ'_deriv : ∀ s ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt φ' (-(1 + s ^ 2) / (1 - s ^ 2) ^ 2 + c) s := by
    intro s hs
    have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * s) s := by
      simpa using ((hasDerivAt_pow 2 s).const_sub 1)
    have hq : HasDerivAt (fun x : ℝ ↦ x / (1 - x ^ 2)) ((1 + s ^ 2) / (1 - s ^ 2) ^ 2) s := by
      refine ((hasDerivAt_id s).div hsub h1s.ne').congr_deriv ?_
      field_simp [h1s.ne']
      simp only [id_eq]
      ring
    have hd_lin : HasDerivAt (fun x : ℝ ↦ c * (x - ustar)) c s := by
      simpa using ((hasDerivAt_id s).sub_const ustar).const_mul c
    exact (((hasDerivAt_const s α).sub hq).add hd_lin).congr_deriv (by ring)
  have hφ'_anti : AntitoneOn φ' D := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos hD
      (fun s hs ↦ (hφ'_deriv s (hD_sub hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hφ'_deriv s (hD_sub (interior_subset hs))).hasDerivWithinAt)
      (fun s hs ↦ ?_)
    have hmem := interior_subset hs
    have h1s : 0 < 1 - s ^ 2 := by nlinarith [(hD_sub hmem).1, (hD_sub hmem).2]
    have hcb := hc_bound s hmem
    linarith [show -(1 + s ^ 2) / (1 - s ^ 2) ^ 2 = -((1 + s ^ 2) / (1 - s ^ 2) ^ 2) by ring]
  have hφ'_zero : φ' ustar = 0 := by
    set r := Real.sqrt (1 + 4 * α ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr2 : r ^ 2 = 1 + 4 * α ^ 2 := Real.sq_sqrt (by positivity)
    have h1r_ne : 1 + r ≠ 0 := by linarith
    have hu_sq : 1 - ustar ^ 2 = 2 / (1 + r) := by
      rw [hustar_eq]
      field_simp [h1r_ne]
      linarith [hr2]
    dsimp only [φ']
    rw [hu_sq, hustar_eq, sub_self, mul_zero, add_zero]
    field_simp [h1r_ne]
    simp
  have hφ_le : ∀ s ∈ D, φ s ≤ φ ustar := by
    intro s hs
    rcases le_or_gt s ustar with hs_le | hs_gt
    · have hmono : MonotoneOn φ (D ∩ Iic ustar) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (hD.inter (convex_Iic ustar))
          (fun x hx ↦ (hφ_deriv x (hD_sub hx.1)).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hφ_deriv x (hD_sub (interior_subset hx).1)).hasDerivWithinAt)
          (fun x hx ↦ by
            have hx_mem := interior_subset hx
            have hge := hφ'_anti hx_mem.1 hu_mem hx_mem.2
            linarith [hφ'_zero])
      exact hmono ⟨hs, hs_le⟩ ⟨hu_mem, le_rfl⟩ hs_le
    · have hanti : AntitoneOn φ (D ∩ Ici ustar) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (hD.inter (convex_Ici ustar))
          (fun x hx ↦ (hφ_deriv x (hD_sub hx.1)).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hφ_deriv x (hD_sub (interior_subset hx).1)).hasDerivWithinAt)
          (fun x hx ↦ by
            have hx_mem := interior_subset hx
            have hle := hφ'_anti hu_mem hx_mem.1 hx_mem.2
            linarith [hφ'_zero])
      exact hanti ⟨hu_mem, le_rfl⟩ ⟨hs, hs_gt.le⟩ hs_gt.le
  intro s hs
  have := hφ_le s hs
  dsimp only [φ] at this
  rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at this
  linarith

private lemma shellLogIntegrand_left_tail {α ustar u₁ δ : ℝ} (hα : 0 < α)
    (hustar_eq : ustar = 2 * α / (1 + Real.sqrt (1 + 4 * α ^ 2)))
    (hu₁_mem : u₁ ∈ Ioo (-1 : ℝ) 1)
    (hslope : 1 / (4 * δ) ≤ α - u₁ / (1 - u₁ ^ 2)) :
    ∀ s ∈ Ioc (-1 : ℝ) u₁,
      (α * s + (1 / 2) * Real.log (1 - s ^ 2)) -
        (α * ustar + (1 / 2) * Real.log (1 - ustar ^ 2)) ≤ -(1 / (4 * δ)) * (u₁ - s) := by
  let g : ℝ → ℝ := fun s ↦ α * s + (1 / 2) * Real.log (1 - s ^ 2)
  let g' : ℝ → ℝ := fun s ↦ α - s / (1 - s ^ 2)
  let h : ℝ → ℝ := fun s ↦ g s - (1 / (4 * δ)) * s
  have hg_deriv : ∀ s ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (g' s) s := by
    intro s hs
    have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hd1 : HasDerivAt (fun x : ℝ ↦ α * x) α s := by
      simpa using (hasDerivAt_id s).const_mul α
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * s) s := by
      simpa using ((hasDerivAt_pow 2 s).const_sub 1)
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 - x ^ 2))
        (-s / (1 - s ^ 2)) s := by
      refine (((Real.hasDerivAt_log h1s.ne').comp s hsub).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      field_simp [h1s.ne']
    exact (hd1.add hd2).congr_deriv (by dsimp only [g']; ring)
  have hg'_deriv : ∀ s ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt g' (-(1 + s ^ 2) / (1 - s ^ 2) ^ 2) s := by
    intro s hs
    have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * s) s := by
      simpa using ((hasDerivAt_pow 2 s).const_sub 1)
    have hq : HasDerivAt (fun x : ℝ ↦ x / (1 - x ^ 2)) ((1 + s ^ 2) / (1 - s ^ 2) ^ 2) s := by
      refine ((hasDerivAt_id s).div hsub h1s.ne').congr_deriv ?_
      field_simp [h1s.ne']
      simp only [id_eq]
      ring
    exact ((hasDerivAt_const s α).sub hq).congr_deriv (by ring)
  have hg'_anti : AntitoneOn g' (Ioo (-1) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo (-1) 1)
      (fun s hs ↦ (hg'_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg'_deriv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ by
        have hm := interior_subset hs
        have h1s : 0 < 1 - s ^ 2 := by nlinarith [hm.1, hm.2]
        rw [neg_div]
        exact neg_nonpos.mpr (by positivity))
  have hh_mono : MonotoneOn h (Ioc (-1) u₁) := by
    have hsub : Ioc (-1) u₁ ⊆ Ioo (-1) 1 := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hu₁_mem.2⟩
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc (-1) u₁)
      (fun s hs ↦ ((hg_deriv s (hsub hs)).sub
        ((hasDerivAt_id s).const_mul (1 / (4 * δ)))).continuousAt.continuousWithinAt)
      (fun s hs ↦ ((hg_deriv s (hsub (interior_subset hs))).sub
        ((hasDerivAt_id s).const_mul (1 / (4 * δ)))).hasDerivWithinAt)
      (fun s hs ↦ ?_)
    have hm := interior_subset hs
    have hge : g' u₁ ≤ g' s := hg'_anti (hsub hm) hu₁_mem hm.2
    linarith [hge]
  have hu_mem : ustar ∈ Ioo (-1 : ℝ) 1 := by
    set r := Real.sqrt (1 + 4 * α ^ 2)
    have h2ar : 2 * α < 1 + r := by
      have : 2 * α < r := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * α)]
        exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      linarith
    rw [hustar_eq]
    exact ⟨by linarith [show (0 : ℝ) < 2 * α / (1 + r) by positivity],
      (div_lt_one (by linarith [Real.sqrt_pos.mpr (by positivity : 0 < 1 + 4 * α ^ 2)])).mpr h2ar⟩
  have hgu₁ : g u₁ ≤ g ustar := by
    have h0 := shellLogIntegrand_concavity hα hustar_eq (convex_Ioo (-1) 1) Subset.rfl hu_mem
      (fun s _ ↦ by positivity) u₁ hu₁_mem
    dsimp only [g]; linarith
  intro s hs
  have hhs : h s ≤ h u₁ := hh_mono hs ⟨hu₁_mem.1, le_rfl⟩ hs.2
  dsimp only [h, g] at hhs hgu₁ ⊢
  linarith

private lemma integral_indicator_Iic_exp_neg_mul_sq (b u : ℝ) :
    ∫ s : ℝ, (Iic u).indicator (fun s ↦ Real.exp (-b * (s - u) ^ 2)) s =
      Real.sqrt (Real.pi / b) / 2 := by
  let f : ℝ → ℝ := (Iic u).indicator (fun s ↦ Real.exp (-b * (s - u) ^ 2))
  let g : ℝ → ℝ := (Iic 0).indicator (fun t ↦ Real.exp (-b * t ^ 2))
  have hshift : ∫ s : ℝ, f s = ∫ t : ℝ, g t := by
    have h1 := integral_add_right_eq_self (μ := volume) f u
    have hfeq : (fun t : ℝ ↦ f (t + u)) = g := by
      ext t
      simp only [f, g, indicator_apply, mem_Iic]
      by_cases ht : t ≤ 0
      · have htu : t + u ≤ u := by linarith
        simp [ht, htu]
      · have htu : ¬ (t + u ≤ u) := by linarith
        simp [ht, htu]
    rw [← h1, hfeq]
  have hneg : ∫ t : ℝ, g t = ∫ t : ℝ, (Ici 0).indicator (fun t ↦ Real.exp (-b * t ^ 2)) t := by
    have h1 := integral_neg_eq_self g volume
    have hgeq : (fun t : ℝ ↦ g (-t)) = (Ici 0).indicator (fun t ↦ Real.exp (-b * t ^ 2)) := by
      ext t
      simp only [g, indicator_apply, mem_Iic, mem_Ici]
      by_cases ht : 0 ≤ t
      · have hnt : -t ≤ 0 := by linarith
        simp [ht, hnt]
      · have hnt : ¬ (-t ≤ 0) := by linarith
        simp [ht, hnt]
    rw [← h1, hgeq]
  rw [hshift, hneg, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_gaussian_Ioi b]

private lemma integral_indicator_Ici_exp_neg_mul_sq (b u : ℝ) :
    ∫ s : ℝ, (Ici u).indicator (fun s ↦ Real.exp (-b * (s - u) ^ 2)) s =
      Real.sqrt (Real.pi / b) / 2 := by
  let f : ℝ → ℝ := (Ici u).indicator (fun s ↦ Real.exp (-b * (s - u) ^ 2))
  have h1 := integral_add_right_eq_self (μ := volume) f u
  have hfeq : (fun t : ℝ ↦ f (t + u)) = (Ici 0).indicator (fun t ↦ Real.exp (-b * t ^ 2)) := by
    ext t
    simp only [f, indicator_apply, mem_Ici]
    by_cases ht : 0 ≤ t
    · have htu : u ≤ t + u := by linarith
      simp [ht, htu]
    · have htu : ¬ (u ≤ t + u) := by linarith
      simp [ht, htu]
  rw [← h1, hfeq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_gaussian_Ioi b]

private lemma shellIntegrand_le_of_log_diff {n : ℕ} (hn : 4 ≤ n) {α ustar δ s T E : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hδ : 0 < δ) (hδ_eq : 1 - ustar ^ 2 = δ)
    (hlog : (α * s + (1 / 2) * Real.log (1 - s ^ 2)) -
      (α * ustar + (1 / 2) * Real.log (1 - ustar ^ 2)) ≤ -T)
    (hE : 3 * α * (s - ustar) ≤ E) :
    (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s) ≤
      (δ ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * α * ustar)) *
        (δ ^ (-(3 / 2 : ℝ)) * Real.exp E) * Real.exp (-((n : ℝ) - 3) * T) := by
  have hn3 : (0 : ℝ) < (n : ℝ) - 3 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hpow_s : (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) =
      Real.exp (((n : ℝ) - 3) * ((1 / 2 : ℝ) * Real.log (1 - s ^ 2))) := by
    rw [Real.rpow_def_of_pos h1s]
    congr 1; ring
  have hpow_u : δ ^ (((n : ℝ) - 3) / 2) =
      Real.exp (((n : ℝ) - 3) * ((1 / 2 : ℝ) * Real.log (1 - ustar ^ 2))) := by
    rw [hδ_eq, Real.rpow_def_of_pos hδ]
    congr 1; ring
  have hlog_mul : ((n : ℝ) - 3) * (α * s + (1 / 2) * Real.log (1 - s ^ 2)) ≤
      ((n : ℝ) - 3) * (α * ustar + (1 / 2) * Real.log (1 - ustar ^ 2)) - ((n : ℝ) - 3) * T := by
    nlinarith
  have hexp_main : Real.exp (((n : ℝ) - 3) * (α * s + (1 / 2) * Real.log (1 - s ^ 2))) ≤
      δ ^ (((n : ℝ) - 3) / 2) * Real.exp (((n : ℝ) - 3) * α * ustar) *
        Real.exp (-((n : ℝ) - 3) * T) := by
    calc Real.exp (((n : ℝ) - 3) * (α * s + (1 / 2) * Real.log (1 - s ^ 2)))
        ≤ Real.exp (((n : ℝ) - 3) * (α * ustar + (1 / 2) * Real.log (1 - ustar ^ 2)) -
            ((n : ℝ) - 3) * T) := Real.exp_le_exp.mpr hlog_mul
      _ = Real.exp (((n : ℝ) - 3) * ((1 / 2 : ℝ) * Real.log (1 - ustar ^ 2)) +
            ((n : ℝ) - 3) * α * ustar + -((n : ℝ) - 3) * T) := by
          congr 1; ring
      _ = Real.exp (((n : ℝ) - 3) * ((1 / 2 : ℝ) * Real.log (1 - ustar ^ 2))) *
            Real.exp (((n : ℝ) - 3) * α * ustar) * Real.exp (-((n : ℝ) - 3) * T) := by
          rw [Real.exp_add, Real.exp_add]
      _ = δ ^ (((n : ℝ) - 3) / 2) * Real.exp (((n : ℝ) - 3) * α * ustar) *
            Real.exp (-((n : ℝ) - 3) * T) := by rw [hpow_u]
  have hsplit_lhs : (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s) =
      Real.exp (((n : ℝ) - 3) * (α * s + (1 / 2) * Real.log (1 - s ^ 2))) *
        Real.exp (3 * α * s) := by
    rw [hpow_s, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hexp_tail : Real.exp (3 * α * s) ≤ Real.exp (3 * α * ustar) * Real.exp E := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hδ_pow : δ ^ (((n : ℝ) - 3) / 2) = δ ^ ((n : ℝ) / 2) * δ ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add hδ]
    congr 1; ring
  have hexp_u : Real.exp (((n : ℝ) - 3) * α * ustar) * Real.exp (3 * α * ustar) =
      Real.exp ((n : ℝ) * α * ustar) := by
    rw [← Real.exp_add]
    congr 1; ring
  rw [hsplit_lhs]
  calc Real.exp (((n : ℝ) - 3) * (α * s + (1 / 2) * Real.log (1 - s ^ 2))) *
        Real.exp (3 * α * s)
      ≤ (δ ^ (((n : ℝ) - 3) / 2) * Real.exp (((n : ℝ) - 3) * α * ustar) *
          Real.exp (-((n : ℝ) - 3) * T)) * (Real.exp (3 * α * ustar) * Real.exp E) := by
        exact mul_le_mul hexp_main hexp_tail (Real.exp_pos _).le (by positivity)
    _ = (δ ^ ((n : ℝ) / 2) * (Real.exp (((n : ℝ) - 3) * α * ustar) *
          Real.exp (3 * α * ustar))) * (δ ^ (-(3 / 2 : ℝ)) * Real.exp E) *
          Real.exp (-((n : ℝ) - 3) * T) := by
        rw [hδ_pow]; ring
    _ = (δ ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * α * ustar)) *
          (δ ^ (-(3 / 2 : ℝ)) * Real.exp E) * Real.exp (-((n : ℝ) - 3) * T) := by
        rw [hexp_u]

private lemma integrable_exp_neg_mul_sq_shift {b u : ℝ} (hb : 0 < b) :
    Integrable (fun s : ℝ ↦ Real.exp (-b * (s - u) ^ 2)) volume := by
  have h0 : Integrable (fun t : ℝ ↦ Real.exp (-b * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb
  exact h0.comp_sub_right u

private lemma sqrt_div_sub_three_le_two {n : ℕ} (hn : 4 ≤ n) :
    Real.sqrt n / ((n : ℝ) - 3) ≤ 2 := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  rw [div_le_iff₀ hn3_pos]
  have hsq : (n : ℝ) ≤ (2 * ((n : ℝ) - 3)) ^ 2 := by
    nlinarith [sq_nonneg ((n : ℝ) - 4)]
  nlinarith [Real.sq_sqrt hn_pos.le, Real.sqrt_nonneg n]

private lemma pi_sqrt_gt_one_seven_three : (1.73 : ℝ) < Real.sqrt Real.pi := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.73)]
  have hsq : (1.73 : ℝ) ^ 2 < 3 := by norm_num
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (hsq.trans Real.pi_gt_three)

private lemma sqrt_two_lt_one_four_one_five : Real.sqrt 2 < (1.415 : ℝ) := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.415)]
  exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)

private lemma shellIntegral_large_ustar_le {n : ℕ} (hn : 4 ≤ n)
    {α r ustar δ : ℝ} (hα_pos : 0 < α) (hr_pos : 0 < r)
    (hustar_eq : ustar = 2 * α / (1 + r)) (hr_eq : r = Real.sqrt (1 + 4 * α ^ 2))
    (hδ_pos : 0 < δ) (hδ_eq : 1 - ustar ^ 2 = δ) (h1pu_eq : 1 + ustar ^ 2 = r * δ)
    (hα_u : α = ustar / δ) (hu_pos : 0 < ustar) (hu_lt : ustar < 1)
    (hu_half : 1 / 2 < ustar) :
    let M_base := δ ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * α * ustar)
    let G := Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) - 1) / 2))
    G * ∫ s in Ioo (-1 : ℝ) 1,
        (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s) ≤
      12 * (1 / (δ * Real.sqrt r)) * M_base := by
  dsimp only
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  set M_base : ℝ := δ ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * α * ustar)
  have hM_base_pos : 0 < M_base := by positivity
  set G : ℝ := Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) - 1) / 2))
  have hgamma_nn : 0 ≤ G := by
    have h1 := Real.Gamma_pos_of_pos (by linarith : 0 < (n : ℝ) / 2)
    have h2 := Real.Gamma_pos_of_pos (by linarith : 0 < ((n : ℝ) - 1) / 2)
    positivity
  have hgamma_le : G ≤ Real.sqrt ((n : ℝ) / (2 * Real.pi)) := by
    have hx_pos : (0 : ℝ) < ((n : ℝ) - 1) / 2 := by linarith
    have hg1 := Metric.Gamma_add_half_div_Gamma_le_sqrt hx_pos
    rw [show ((n : ℝ) - 1) / 2 + 1 / 2 = (n : ℝ) / 2 by ring] at hg1
    have hg2 : Real.Gamma ((n : ℝ) / 2) / Real.Gamma (((n : ℝ) - 1) / 2) ≤
        Real.sqrt ((n : ℝ) / 2) :=
      hg1.trans (Real.sqrt_le_sqrt (by linarith))
    rw [Real.sqrt_div hn_pos.le] at hg2
    dsimp only [G]
    rw [div_mul_eq_div_div_swap, Real.sqrt_div hn_pos.le, Real.sqrt_mul zero_le_two, ← div_div]
    exact div_le_div_of_nonneg_right hg2 (Real.sqrt_nonneg _)
  have hint_f : IntegrableOn (fun s : ℝ ↦
      (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s)) (Ioo (-1) 1) := by
    have hcont : Continuous (fun s : ℝ ↦
        (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s)) :=
      ((continuous_const.sub (continuous_id.pow 2)).rpow_const
        (fun _ ↦ Or.inr (by linarith))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hδ_pow_eq : δ ^ (-(3 / 2 : ℝ)) = 1 / (δ * Real.sqrt δ) := by
    rw [show -(3 / 2 : ℝ) = (-1 : ℝ) + (-(1 / 2 : ℝ)) by norm_num, Real.rpow_add hδ_pos,
      Real.rpow_neg_one, Real.rpow_neg hδ_pos.le, ← Real.sqrt_eq_rpow]
    ring
  let u₁ : ℝ := 2 * ustar - 1
  have hu₁_pos : 0 < u₁ := by dsimp only [u₁]; linarith
  have hu₁_lt_u : u₁ < ustar := by dsimp only [u₁]; linarith
  have hu₁_mem : u₁ ∈ Ioo (-1) 1 := ⟨by linarith, by linarith⟩
  have h1mu₁_sq : 1 - u₁ ^ 2 < 2 * δ := by
    rw [← hδ_eq]; dsimp only [u₁]; nlinarith only [hu_lt]
  have h1pu₁_gt : (1 / 2 : ℝ) * (1 + ustar ^ 2) < 1 + u₁ ^ 2 := by
    dsimp only [u₁]; nlinarith only [sq_nonneg (7 * ustar - 4)]
  have hslope : 1 / (4 * δ) ≤ α - u₁ / (1 - u₁ ^ 2) := by
    have h1mu_pos : 0 < 1 - ustar := sub_pos.mpr hu_lt
    have h1pu_pos : 0 < 1 + ustar := by linarith only [hu_pos]
    have hnum : 1 - u₁ ^ 2 = 4 * ustar * (1 - ustar) := by dsimp only [u₁]; ring
    have hδ_fac : δ = (1 - ustar) * (1 + ustar) := by rw [← hδ_eq]; ring
    rw [hα_u, hnum, hδ_fac, le_sub_iff_add_le, div_add_div _ _ (by positivity) (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : ustar * (4 * ((1 - ustar) * (1 + ustar)) * (4 * ustar * (1 - ustar))) -
        (1 * (4 * ustar * (1 - ustar)) + 4 * ((1 - ustar) * (1 + ustar)) * u₁) *
          ((1 - ustar) * (1 + ustar)) =
        4 * (1 - ustar) ^ 2 * (1 + ustar) * (ustar ^ 2 + (ustar - 1) ^ 2) := by
      dsimp only [u₁]; ring
    have hnn : 0 ≤ 4 * (1 - ustar) ^ 2 * (1 + ustar) * (ustar ^ 2 + (ustar - 1) ^ 2) := by
      positivity
    linarith only [hdiff, hnn]
  have h3α_right : 3 * α * (1 - ustar) ≤ 3 / 2 := by
    have h1u : 0 < 1 + ustar := by linarith
    have h1mu : 0 < 1 - ustar := sub_pos.mpr hu_lt
    have hmul : α * (1 - ustar) = ustar / (1 + ustar) := by
      rw [hα_u, ← hδ_eq]
      have hd : (1 - ustar ^ 2) = (1 - ustar) * (1 + ustar) := by ring
      rw [hd]; field_simp [h1mu.ne', h1u.ne']
    have hfrac : ustar / (1 + ustar) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h1u zero_lt_two]; linarith
    linarith
  let b₁ : ℝ := ((n : ℝ) - 3) / (4 * δ)
  let b₂ : ℝ := ((n : ℝ) - 3) * r / (16 * δ)
  let b₃ : ℝ := ((n : ℝ) - 3) * r / (2 * δ)
  have hb₁_pos : 0 < b₁ := by positivity
  have hb₂_pos : 0 < b₂ := by positivity
  have hb₃_pos : 0 < b₃ := by positivity
  let M₁ : ℝ → ℝ := (Ioc (-1 : ℝ) u₁).indicator
    (fun s ↦ M_base * δ ^ (-(3 / 2 : ℝ)) * Real.exp (-b₁ * (u₁ - s)))
  let M₂ : ℝ → ℝ := (Iic ustar).indicator
    (fun s ↦ M_base * δ ^ (-(3 / 2 : ℝ)) * Real.exp (-b₂ * (s - ustar) ^ 2))
  let M₃ : ℝ → ℝ := (Ici ustar).indicator
    (fun s ↦ M_base * (δ ^ (-(3 / 2 : ℝ)) * Real.exp (3 / 2)) *
      Real.exp (-b₃ * (s - ustar) ^ 2))
  have hM₁_int : Integrable M₁ volume := by
    refine (integrable_indicator_iff measurableSet_Ioc).mpr ?_
    have hcont : Continuous (fun s ↦
        M_base * δ ^ (-(3 / 2 : ℝ)) * Real.exp (-b₁ * (u₁ - s))) := by fun_prop
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hM₂_int : Integrable M₂ volume :=
    (integrable_indicator_iff measurableSet_Iic).mpr
      ((integrable_exp_neg_mul_sq_shift hb₂_pos).const_mul _).integrableOn
  have hM₃_int : Integrable M₃ volume :=
    (integrable_indicator_iff measurableSet_Ici).mpr
      ((integrable_exp_neg_mul_sq_shift hb₃_pos).const_mul _).integrableOn
  have hustar_rw : ustar = 2 * α / (1 + Real.sqrt (1 + 4 * α ^ 2)) := by rw [← hr_eq, hustar_eq]
  have hpt : ∀ s ∈ Ioo (-1 : ℝ) 1,
      (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s) ≤
        M₁ s + M₂ s + M₃ s := by
    intro s hs
    have hM₁_nn : 0 ≤ M₁ s := indicator_nonneg (fun _ _ ↦ by positivity) s
    have hM₂_nn : 0 ≤ M₂ s := indicator_nonneg (fun _ _ ↦ by positivity) s
    have hM₃_nn : 0 ≤ M₃ s := indicator_nonneg (fun _ _ ↦ by positivity) s
    by_cases hs_le_u₁ : s ≤ u₁
    · have hlog := shellLogIntegrand_left_tail hα_pos hustar_rw hu₁_mem
        hslope s ⟨hs.1, hs_le_u₁⟩
      have hE : 3 * α * (s - ustar) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [hs_le_u₁, hu₁_lt_u])
      have hstep := shellIntegrand_le_of_log_diff hn hs hδ_pos hδ_eq
        (T := (1 / (4 * δ)) * (u₁ - s)) (by linarith only [hlog]) hE
      have hexp_eq : Real.exp (-((n : ℝ) - 3) * ((1 / (4 * δ)) * (u₁ - s))) =
          Real.exp (-b₁ * (u₁ - s)) := by dsimp only [b₁]; congr 1; ring
      rw [hexp_eq, Real.exp_zero, mul_one] at hstep
      have h1 : (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s) ≤ M₁ s := by
        dsimp only [M₁]; rw [indicator_of_mem (⟨hs.1, hs_le_u₁⟩ : s ∈ Ioc (-1 : ℝ) u₁)]; exact hstep
      linarith only [h1, hM₂_nn, hM₃_nn]
    · push Not at hs_le_u₁
      by_cases hs_le_u : s ≤ ustar
      · have hD_sub : Icc u₁ ustar ⊆ Ioo (-1) 1 := fun x hx ↦
          ⟨by linarith only [hu₁_mem.1, hx.1], hx.2.trans_lt hu_lt⟩
        have hc_le : ∀ x ∈ Icc u₁ ustar,
            r / (8 * δ) ≤ (1 + x ^ 2) / (1 - x ^ 2) ^ 2 := by
          intro x hx
          have h1x : 0 < 1 - x ^ 2 := by nlinarith only [hx.1, hx.2, hu_lt, hu₁_pos]
          have h1x_le : 1 - x ^ 2 ≤ 1 - u₁ ^ 2 := by nlinarith only [hx.1, hu₁_pos]
          have hnum : (1 / 2 : ℝ) * (1 + ustar ^ 2) ≤ 1 + x ^ 2 := by
            nlinarith only [hx.1, hu₁_pos, h1pu₁_gt]
          have hden : (1 - x ^ 2) ^ 2 ≤ (2 * δ) ^ 2 := by
            nlinarith only [h1x, h1x_le, h1mu₁_sq]
          calc r / (8 * δ)
              = ((1 / 2 : ℝ) * (1 + ustar ^ 2)) / (2 * δ) ^ 2 := by
                rw [h1pu_eq]; field_simp [hδ_pos.ne']; norm_num
            _ ≤ (1 + x ^ 2) / (1 - x ^ 2) ^ 2 :=
                div_le_div₀ (by positivity) hnum (sq_pos_of_pos h1x) hden
        have hconc := shellLogIntegrand_concavity hα_pos hustar_rw (convex_Icc u₁ ustar)
          hD_sub ⟨hu₁_lt_u.le, le_rfl⟩ hc_le s ⟨hs_le_u₁.le, hs_le_u⟩
        have hE : 3 * α * (s - ustar) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [hs_le_u])
        have hstep := shellIntegrand_le_of_log_diff hn hs hδ_pos hδ_eq
          (T := (r / (8 * δ) / 2) * (s - ustar) ^ 2) (by linarith only [hconc]) hE
        have hexp_eq : Real.exp (-((n : ℝ) - 3) * ((r / (8 * δ) / 2) * (s - ustar) ^ 2)) =
            Real.exp (-b₂ * (s - ustar) ^ 2) := by dsimp only [b₂]; congr 1; ring
        rw [hexp_eq, Real.exp_zero, mul_one] at hstep
        have h2 : (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s) ≤ M₂ s := by
          dsimp only [M₂]; rw [indicator_of_mem (hs_le_u : s ∈ Iic ustar)]; exact hstep
        linarith only [h2, hM₁_nn, hM₃_nn]
      · push Not at hs_le_u
        have hD_sub : Ico ustar 1 ⊆ Ioo (-1) 1 := fun x hx ↦
          ⟨by linarith only [hu_pos, hx.1], hx.2⟩
        have hc_le : ∀ x ∈ Ico ustar 1,
            r / δ ≤ (1 + x ^ 2) / (1 - x ^ 2) ^ 2 := by
          intro x hx
          have h1x : 0 < 1 - x ^ 2 := by nlinarith only [hx.1, hx.2, hu_pos]
          have h1x_le : 1 - x ^ 2 ≤ δ := by rw [← hδ_eq]; nlinarith only [hx.1, hu_pos]
          have hnum : 1 + ustar ^ 2 ≤ 1 + x ^ 2 := by nlinarith only [hx.1, hu_pos]
          have hden : (1 - x ^ 2) ^ 2 ≤ δ ^ 2 := by nlinarith only [h1x, h1x_le]
          calc r / δ = (1 + ustar ^ 2) / δ ^ 2 := by
                rw [h1pu_eq]; field_simp [hδ_pos.ne']
            _ ≤ (1 + x ^ 2) / (1 - x ^ 2) ^ 2 :=
                div_le_div₀ (by positivity) hnum (sq_pos_of_pos h1x) hden
        have hconc := shellLogIntegrand_concavity hα_pos hustar_rw (convex_Ico ustar 1)
          hD_sub ⟨le_rfl, hu_lt⟩ hc_le s ⟨hs_le_u.le, hs.2⟩
        have hE : 3 * α * (s - ustar) ≤ 3 / 2 :=
          (mul_le_mul_of_nonneg_left (by linarith only [hs.2] : s - ustar ≤ 1 - ustar)
            (by positivity)).trans h3α_right
        have hstep := shellIntegrand_le_of_log_diff hn hs hδ_pos hδ_eq
          (T := (r / δ / 2) * (s - ustar) ^ 2) (by linarith only [hconc]) hE
        have hexp_eq : Real.exp (-((n : ℝ) - 3) * ((r / δ / 2) * (s - ustar) ^ 2)) =
            Real.exp (-b₃ * (s - ustar) ^ 2) := by dsimp only [b₃]; congr 1; ring
        rw [hexp_eq] at hstep
        have h3 : (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s) ≤ M₃ s := by
          dsimp only [M₃]; rw [indicator_of_mem (hs_le_u.le : s ∈ Ici ustar)]; exact hstep
        linarith only [h3, hM₁_nn, hM₂_nn]
  have hM₁_le : ∫ s : ℝ, M₁ s ≤ M_base * δ ^ (-(3 / 2 : ℝ)) * (4 * δ / ((n : ℝ) - 3)) := by
    rw [integral_indicator measurableSet_Ioc, integral_const_mul,
      ← intervalIntegral.integral_of_le (by linarith [hu₁_mem.1] : -1 ≤ u₁)]
    have hcomp : ∫ s in (-1 : ℝ)..u₁, Real.exp (-b₁ * (u₁ - s)) =
        ∫ x in (-1 - u₁)..(0 : ℝ), Real.exp (b₁ * x) := by
      have heq : (fun s : ℝ ↦ Real.exp (-b₁ * (u₁ - s))) =
          fun s ↦ Real.exp (b₁ * (s - u₁)) := by ext s; congr 1; ring
      rw [heq]
      simpa only [sub_self] using
        intervalIntegral.integral_comp_sub_right (a := (-1 : ℝ)) (b := u₁)
          (fun x : ℝ ↦ Real.exp (b₁ * x)) u₁
    have hint_tail := intervalIntegral_exp_mul_le hb₁_pos (a := -1 - u₁) (b := 0)
    rw [mul_zero, Real.exp_zero] at hint_tail
    have hb₁_inv : 1 / b₁ = 4 * δ / ((n : ℝ) - 3) := by
      dsimp only [b₁]; field_simp [hn3_pos.ne']
    rw [hcomp]
    calc M_base * δ ^ (-(3 / 2 : ℝ)) * ∫ x in (-1 - u₁)..(0 : ℝ), Real.exp (b₁ * x)
        ≤ M_base * δ ^ (-(3 / 2 : ℝ)) * (1 / b₁) := by gcongr
      _ = M_base * δ ^ (-(3 / 2 : ℝ)) * (4 * δ / ((n : ℝ) - 3)) := by rw [hb₁_inv]
  have hM₂_val : ∫ s : ℝ, M₂ s =
      M_base * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt (Real.pi / b₂) / 2) := by
    dsimp only [M₂]
    rw [show (Iic ustar).indicator
        (fun s ↦ M_base * δ ^ (-(3 / 2 : ℝ)) * Real.exp (-b₂ * (s - ustar) ^ 2)) =
        fun s ↦ (M_base * δ ^ (-(3 / 2 : ℝ))) *
          (Iic ustar).indicator (fun t ↦ Real.exp (-b₂ * (t - ustar) ^ 2)) s by
      ext s; by_cases hs : s ∈ Iic ustar <;> simp [hs]]
    rw [integral_const_mul, integral_indicator_Iic_exp_neg_mul_sq b₂ ustar]
  have hM₃_val : ∫ s : ℝ, M₃ s =
      M_base * (δ ^ (-(3 / 2 : ℝ)) * Real.exp (3 / 2)) *
        (Real.sqrt (Real.pi / b₃) / 2) := by
    dsimp only [M₃]
    rw [show (Ici ustar).indicator
        (fun s ↦ M_base * (δ ^ (-(3 / 2 : ℝ)) * Real.exp (3 / 2)) *
          Real.exp (-b₃ * (s - ustar) ^ 2)) =
        fun s ↦ (M_base * (δ ^ (-(3 / 2 : ℝ)) * Real.exp (3 / 2))) *
          (Ici ustar).indicator (fun t ↦ Real.exp (-b₃ * (t - ustar) ^ 2)) s by
      ext s; by_cases hs : s ∈ Ici ustar <;> simp [hs]]
    rw [integral_const_mul, integral_indicator_Ici_exp_neg_mul_sq b₃ ustar]
  have hrδ_lt : r * δ < 2 := by rw [← h1pu_eq]; nlinarith only [hu_lt, hu_pos]
  have hinv_sqrt_δ : 1 / Real.sqrt δ < Real.sqrt 2 * (1 / (δ * Real.sqrt r)) := by
    have hsr : Real.sqrt (r * δ) < Real.sqrt 2 :=
      Real.sqrt_lt_sqrt (mul_nonneg hr_pos.le hδ_pos.le) hrδ_lt
    rw [Real.sqrt_mul hr_pos.le] at hsr
    have hne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
    have h2 : δ * Real.sqrt r = Real.sqrt δ * (Real.sqrt r * Real.sqrt δ) := by
      calc δ * Real.sqrt r = (Real.sqrt δ * Real.sqrt δ) * Real.sqrt r := by
            rw [Real.mul_self_sqrt hδ_pos.le]
        _ = Real.sqrt δ * (Real.sqrt r * Real.sqrt δ) := by ring
    rw [mul_one_div, lt_div_iff₀ (mul_pos hδ_pos (Real.sqrt_pos.mpr hr_pos))]
    calc (1 / Real.sqrt δ) * (δ * Real.sqrt r)
        = (1 / Real.sqrt δ) * (Real.sqrt δ * (Real.sqrt r * Real.sqrt δ)) := by rw [h2]
      _ = Real.sqrt r * Real.sqrt δ := by field_simp [hne]
      _ < Real.sqrt 2 := hsr
  have hpi_gt : (1.73 : ℝ) < Real.sqrt Real.pi := pi_sqrt_gt_one_seven_three
  have h2_lt : Real.sqrt 2 < 1.415 := sqrt_two_lt_one_four_one_five
  have hterm1 : G * (M_base * δ ^ (-(3 / 2 : ℝ)) * (4 * δ / ((n : ℝ) - 3))) ≤
      ((8 / 1.73 : ℝ) * (1 / (δ * Real.sqrt r))) * M_base := by
    have hG_eq : Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
        δ ^ (-(3 / 2 : ℝ)) * (4 * δ / ((n : ℝ) - 3)) =
        (4 * (Real.sqrt n / ((n : ℝ) - 3))) * (1 / (Real.sqrt 2 * Real.sqrt Real.pi)) *
          (1 / Real.sqrt δ) := by
      rw [hδ_pow_eq, Real.sqrt_div hn_pos.le, Real.sqrt_mul zero_le_two]
      field_simp [hδ_pos.ne', hn3_pos.ne', (Real.sqrt_pos.mpr hδ_pos).ne',
        (Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    have h1 : G * (M_base * δ ^ (-(3 / 2 : ℝ)) * (4 * δ / ((n : ℝ) - 3))) ≤
        M_base * (Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
          δ ^ (-(3 / 2 : ℝ)) * (4 * δ / ((n : ℝ) - 3))) := by
      have hnn : 0 ≤ M_base * δ ^ (-(3 / 2 : ℝ)) * (4 * δ / ((n : ℝ) - 3)) := by positivity
      calc G * (M_base * δ ^ (-(3 / 2 : ℝ)) * (4 * δ / ((n : ℝ) - 3)))
          ≤ Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
              (M_base * δ ^ (-(3 / 2 : ℝ)) * (4 * δ / ((n : ℝ) - 3))) :=
            mul_le_mul_of_nonneg_right hgamma_le hnn
        _ = M_base * (Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
              δ ^ (-(3 / 2 : ℝ)) * (4 * δ / ((n : ℝ) - 3))) := by ring
    rw [hG_eq] at h1
    have h2 : (4 * (Real.sqrt n / ((n : ℝ) - 3))) * (1 / (Real.sqrt 2 * Real.sqrt Real.pi)) *
        (1 / Real.sqrt δ) ≤
        (4 * 2) * (1 / (Real.sqrt 2 * 1.73)) * (Real.sqrt 2 * (1 / (δ * Real.sqrt r))) := by
      have hdiv_pi : 1 / (Real.sqrt 2 * Real.sqrt Real.pi) ≤ 1 / (Real.sqrt 2 * 1.73) := by gcongr
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_div_sub_three_le_two hn) (by norm_num))
          hdiv_pi (by positivity) (by positivity))
        hinv_sqrt_δ.le (by positivity) (by positivity)
    have h3 : (4 * 2) * (1 / (Real.sqrt 2 * 1.73)) * (Real.sqrt 2 * (1 / (δ * Real.sqrt r))) =
        (8 / 1.73 : ℝ) * (1 / (δ * Real.sqrt r)) := by
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [hs2]
      norm_num
    calc G * (M_base * δ ^ (-(3 / 2 : ℝ)) * (4 * δ / ((n : ℝ) - 3)))
        ≤ M_base * ((4 * (Real.sqrt n / ((n : ℝ) - 3))) *
            (1 / (Real.sqrt 2 * Real.sqrt Real.pi)) * (1 / Real.sqrt δ)) := h1
      _ ≤ M_base * ((8 / 1.73 : ℝ) * (1 / (δ * Real.sqrt r))) :=
          mul_le_mul_of_nonneg_left (h2.trans_eq h3) hM_base_pos.le
      _ = ((8 / 1.73 : ℝ) * (1 / (δ * Real.sqrt r))) * M_base := by ring
  have hterm2 : G * (M_base * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt (Real.pi / b₂) / 2)) ≤
      ((2.83 : ℝ) * (1 / (δ * Real.sqrt r))) * M_base := by
    have hG_eq : Real.sqrt ((n : ℝ) / (2 * Real.pi)) * δ ^ (-(3 / 2 : ℝ)) *
        (Real.sqrt (Real.pi / b₂) / 2) =
        Real.sqrt 2 * Real.sqrt ((n : ℝ) / ((n : ℝ) - 3)) * (1 / (δ * Real.sqrt r)) := by
      have hsub : Real.sqrt (Real.pi / b₂) / 2 =
          2 * Real.sqrt (Real.pi * δ / (((n : ℝ) - 3) * r)) := by
        rw [show Real.pi / b₂ = 16 * (Real.pi * δ / (((n : ℝ) - 3) * r)) by
          dsimp only [b₂]; field_simp [hn3_pos.ne', hr_pos.ne', hδ_pos.ne'],
          Real.sqrt_mul (by norm_num),
          show Real.sqrt 16 = 4 from by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq zero_le_four]]
        ring
      rw [hsub, hδ_pow_eq, Real.sqrt_div hn_pos.le, Real.sqrt_div hn_pos.le,
        Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le δ,
        Real.sqrt_mul zero_le_two Real.pi, Real.sqrt_mul hn3_pos.le r]
      have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
        (Real.sqrt_pos.mpr hδ_pos).ne', (Real.sqrt_pos.mpr hn3_pos).ne',
        (Real.sqrt_pos.mpr hr_pos).ne']
      rw [hs2_sq]
    have h1 : G * (M_base * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt (Real.pi / b₂) / 2)) ≤
        M_base * (Real.sqrt ((n : ℝ) / (2 * Real.pi)) * δ ^ (-(3 / 2 : ℝ)) *
          (Real.sqrt (Real.pi / b₂) / 2)) := by
      have hnn : 0 ≤ M_base * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt (Real.pi / b₂) / 2) := by positivity
      calc G * (M_base * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt (Real.pi / b₂) / 2))
          ≤ Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
              (M_base * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt (Real.pi / b₂) / 2)) :=
            mul_le_mul_of_nonneg_right hgamma_le hnn
        _ = M_base * (Real.sqrt ((n : ℝ) / (2 * Real.pi)) * δ ^ (-(3 / 2 : ℝ)) *
              (Real.sqrt (Real.pi / b₂) / 2)) := by ring
    rw [hG_eq] at h1
    have hsqrt_n : Real.sqrt ((n : ℝ) / ((n : ℝ) - 3)) ≤ 2 := by
      rw [Real.sqrt_div hn_pos.le, div_le_iff₀ (Real.sqrt_pos.mpr hn3_pos)]
      have hs := Real.sqrt_le_sqrt (by linarith : (n : ℝ) ≤ 4 * ((n : ℝ) - 3))
      rw [Real.sqrt_mul zero_le_four,
        show Real.sqrt 4 = 2 from by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at hs
      exact hs
    have h2 : Real.sqrt 2 * Real.sqrt ((n : ℝ) / ((n : ℝ) - 3)) * (1 / (δ * Real.sqrt r)) ≤
        (1.415 * 2) * (1 / (δ * Real.sqrt r)) := by gcongr
    calc G * (M_base * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt (Real.pi / b₂) / 2))
        ≤ M_base * ((1.415 * 2) * (1 / (δ * Real.sqrt r))) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hM_base_pos.le)
      _ = ((2.83 : ℝ) * (1 / (δ * Real.sqrt r))) * M_base := by ring
  have hterm3 : G * (M_base * (δ ^ (-(3 / 2 : ℝ)) * Real.exp (3 / 2)) *
        (Real.sqrt (Real.pi / b₃) / 2)) ≤
      ((9 / 2 : ℝ) * (1 / (δ * Real.sqrt r))) * M_base := by
    have hG_eq : Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
        (δ ^ (-(3 / 2 : ℝ)) * Real.exp (3 / 2)) * (Real.sqrt (Real.pi / b₃) / 2) =
        (1 / 2) * Real.sqrt ((n : ℝ) / ((n : ℝ) - 3)) * Real.exp (3 / 2) *
          (1 / (δ * Real.sqrt r)) := by
      have hsub : Real.sqrt (Real.pi / b₃) / 2 =
          Real.sqrt (2 * Real.pi * δ / (((n : ℝ) - 3) * r)) / 2 := by
        congr 2; dsimp only [b₃]; field_simp [hn3_pos.ne', hr_pos.ne', hδ_pos.ne']
      rw [hsub, hδ_pow_eq, Real.sqrt_div hn_pos.le, Real.sqrt_div hn_pos.le,
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity) δ,
        Real.sqrt_mul zero_le_two Real.pi, Real.sqrt_mul hn3_pos.le r]
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
        (Real.sqrt_pos.mpr hδ_pos).ne', (Real.sqrt_pos.mpr hn3_pos).ne',
        (Real.sqrt_pos.mpr hr_pos).ne']
    have h1 : G * (M_base * (δ ^ (-(3 / 2 : ℝ)) * Real.exp (3 / 2)) *
          (Real.sqrt (Real.pi / b₃) / 2)) ≤
        M_base * (Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
          (δ ^ (-(3 / 2 : ℝ)) * Real.exp (3 / 2)) * (Real.sqrt (Real.pi / b₃) / 2)) := by
      have hnn : 0 ≤ M_base * (δ ^ (-(3 / 2 : ℝ)) * Real.exp (3 / 2)) *
          (Real.sqrt (Real.pi / b₃) / 2) := by positivity
      calc G * (M_base * (δ ^ (-(3 / 2 : ℝ)) * Real.exp (3 / 2)) *
            (Real.sqrt (Real.pi / b₃) / 2))
          ≤ Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
              (M_base * (δ ^ (-(3 / 2 : ℝ)) * Real.exp (3 / 2)) *
                (Real.sqrt (Real.pi / b₃) / 2)) :=
            mul_le_mul_of_nonneg_right hgamma_le hnn
        _ = M_base * (Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
              (δ ^ (-(3 / 2 : ℝ)) * Real.exp (3 / 2)) *
                (Real.sqrt (Real.pi / b₃) / 2)) := by ring
    rw [hG_eq] at h1
    have hsqrt_n : Real.sqrt ((n : ℝ) / ((n : ℝ) - 3)) ≤ 2 := by
      rw [Real.sqrt_div hn_pos.le, div_le_iff₀ (Real.sqrt_pos.mpr hn3_pos)]
      have hs := Real.sqrt_le_sqrt (by linarith : (n : ℝ) ≤ 4 * ((n : ℝ) - 3))
      rw [Real.sqrt_mul zero_le_four,
        show Real.sqrt 4 = 2 from by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at hs
      exact hs
    have h2 : (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) / ((n : ℝ) - 3)) * Real.exp (3 / 2) *
        (1 / (δ * Real.sqrt r)) ≤
        ((1 / 2 : ℝ) * 2 * (9 / 2)) * (1 / (δ * Real.sqrt r)) := by
      gcongr; exact exp_three_halves_lt_nine_halves.le
    calc G * (M_base * (δ ^ (-(3 / 2 : ℝ)) * Real.exp (3 / 2)) *
          (Real.sqrt (Real.pi / b₃) / 2))
        ≤ M_base * (((1 / 2 : ℝ) * 2 * (9 / 2)) * (1 / (δ * Real.sqrt r))) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hM_base_pos.le)
      _ = ((9 / 2 : ℝ) * (1 / (δ * Real.sqrt r))) * M_base := by ring
  have hsum_int : Integrable (fun s ↦ M₁ s + M₂ s + M₃ s) volume :=
    (hM₁_int.add hM₂_int).add hM₃_int
  have hint_split : (∫ s in Ioo (-1 : ℝ) 1,
      (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s)) ≤
      M_base * δ ^ (-(3 / 2 : ℝ)) * (4 * δ / ((n : ℝ) - 3)) +
        M_base * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt (Real.pi / b₂) / 2) +
        M_base * (δ ^ (-(3 / 2 : ℝ)) * Real.exp (3 / 2)) *
          (Real.sqrt (Real.pi / b₃) / 2) := by
    calc (∫ s in Ioo (-1 : ℝ) 1,
          (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s))
        ≤ ∫ s in Ioo (-1 : ℝ) 1, (M₁ s + M₂ s + M₃ s) :=
          setIntegral_mono_on hint_f hsum_int.integrableOn measurableSet_Ioo hpt
      _ ≤ ∫ s : ℝ, (M₁ s + M₂ s + M₃ s) :=
          setIntegral_le_integral hsum_int (Eventually.of_forall fun s ↦ by
            have h1 : 0 ≤ M₁ s := indicator_nonneg (fun _ _ ↦ by positivity) s
            have h2 : 0 ≤ M₂ s := indicator_nonneg (fun _ _ ↦ by positivity) s
            have h3 : 0 ≤ M₃ s := indicator_nonneg (fun _ _ ↦ by positivity) s
            exact add_nonneg (add_nonneg h1 h2) h3)
      _ = (∫ s : ℝ, M₁ s) + (∫ s : ℝ, M₂ s) + (∫ s : ℝ, M₃ s) := by
          have h12 : (∫ s : ℝ, M₁ s + M₂ s + M₃ s) =
              (∫ s : ℝ, M₁ s + M₂ s) + ∫ s : ℝ, M₃ s :=
            integral_add (hM₁_int.add hM₂_int) hM₃_int
          have h1 : (∫ s : ℝ, M₁ s + M₂ s) = (∫ s : ℝ, M₁ s) + ∫ s : ℝ, M₂ s :=
            integral_add hM₁_int hM₂_int
          rw [h12, h1]
      _ ≤ _ := by linarith only [hM₁_le, hM₂_val, hM₃_val]
  have hconst_sum : (8 / 1.73 + 2.83 + 9 / 2 : ℝ) ≤ 12 := by norm_num
  calc G * ∫ s in Ioo (-1 : ℝ) 1,
        (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s)
      ≤ G * (M_base * δ ^ (-(3 / 2 : ℝ)) * (4 * δ / ((n : ℝ) - 3)) +
          M_base * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt (Real.pi / b₂) / 2) +
          M_base * (δ ^ (-(3 / 2 : ℝ)) * Real.exp (3 / 2)) *
            (Real.sqrt (Real.pi / b₃) / 2)) :=
        mul_le_mul_of_nonneg_left hint_split hgamma_nn
    _ = G * (M_base * δ ^ (-(3 / 2 : ℝ)) * (4 * δ / ((n : ℝ) - 3))) +
          G * (M_base * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt (Real.pi / b₂) / 2)) +
          G * (M_base * (δ ^ (-(3 / 2 : ℝ)) * Real.exp (3 / 2)) *
            (Real.sqrt (Real.pi / b₃) / 2)) := by ring
    _ ≤ ((8 / 1.73 : ℝ) * (1 / (δ * Real.sqrt r))) * M_base +
          ((2.83 : ℝ) * (1 / (δ * Real.sqrt r))) * M_base +
          ((9 / 2 : ℝ) * (1 / (δ * Real.sqrt r))) * M_base := by
          linarith only [hterm1, hterm2, hterm3]
    _ = ((8 / 1.73 + 2.83 + 9 / 2 : ℝ) * (1 / (δ * Real.sqrt r))) * M_base := by ring
    _ ≤ (12 * (1 / (δ * Real.sqrt r))) * M_base := by
          have hnn : 0 ≤ (1 / (δ * Real.sqrt r)) * M_base := by positivity
          calc ((8 / 1.73 + 2.83 + 9 / 2 : ℝ) * (1 / (δ * Real.sqrt r))) * M_base
              = (8 / 1.73 + 2.83 + 9 / 2 : ℝ) * ((1 / (δ * Real.sqrt r)) * M_base) := by ring
            _ ≤ 12 * ((1 / (δ * Real.sqrt r)) * M_base) :=
                mul_le_mul_of_nonneg_right hconst_sum hnn
            _ = (12 * (1 / (δ * Real.sqrt r))) * M_base := by ring
    _ = 12 * (1 / (δ * Real.sqrt r)) * M_base := by ring

/-- Single-shell output density upper bound in dimensions `n ≥ 4` with constant `12`. -/
theorem shellOutputDensity_ge_four_le {n : ℕ} (hn : 4 ≤ n) {g P : ℝ} (hg : 0 < g) (hP : 0 ≤ P)
    (y : EuclideanSpace ℝ (Fin n)) :
    shellOutputDensity n g P y ≤ pOutShellWithConst 12 n (g * P) (‖y‖ ^ 2 / (n : ℝ)) := by
  set Q : ℝ := g * P
  set t : ℝ := ‖y‖ ^ 2 / (n : ℝ)
  set α : ℝ := Real.sqrt (Q * t)
  set r : ℝ := Real.sqrt (1 + 4 * Q * t)
  have hQ : 0 ≤ Q := mul_nonneg hg.le hP
  have ht : 0 ≤ t := by positivity
  have hα : 0 ≤ α := Real.sqrt_nonneg _
  have hr_ge : 1 ≤ r := Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hQ ht])
  have hr_pos : 0 < r := by linarith
  have hQt_eq : Q * t = α ^ 2 := (Real.sq_sqrt (mul_nonneg hQ ht)).symm
  have hr_eq : r = Real.sqrt (1 + 4 * α ^ 2) := by
    dsimp only [r]; rw [mul_assoc 4 Q t, hQt_eq]
  rw [shellOutputDensity_ge_two_eq_integral_Ioo (by omega : 2 ≤ n) hg.le hP y,
    pOutShellWithConst_eq_factor 12 n hQ ht]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases eq_or_lt_of_le hα with hα0 | hα_pos
  · have hr1 : r = 1 := by rw [hr_eq, ← hα0]; norm_num
    have hnorm := (integral_Ioo_one_sub_sq_rpow (by omega : 2 ≤ n)).1
    have hexp1 : (fun s : ℝ ↦
        (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s)) =
        fun s ↦ (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) := by
      ext s; rw [← hα0]; simp
    have hr1' : Real.sqrt (1 + 4 * Q * t) = 1 := hr1
    rw [hexp1, hnorm, hr1']
    norm_num
  · have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by linarith
    set ustar : ℝ := 2 * α / (1 + r)
    set δ : ℝ := 2 / (1 + r)
    have hr2 : r ^ 2 = 1 + 4 * α ^ 2 := by
      rw [hr_eq]; exact Real.sq_sqrt (by positivity)
    have h1r_pos : 0 < 1 + r := by linarith
    have hδ_pos : 0 < δ := by positivity
    have hu_pos : 0 < ustar := by positivity
    have hu_lt : ustar < 1 := by
      have h2ar : 2 * α < r := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * α)]
        exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      rw [div_lt_one h1r_pos]
      linarith
    have hδ_eq : 1 - ustar ^ 2 = δ := by
      dsimp only [ustar, δ]
      field_simp [h1r_pos.ne']
      linarith [hr2]
    have h1pu_eq : 1 + ustar ^ 2 = r * δ := by
      dsimp only [ustar, δ]
      field_simp [h1r_pos.ne']
      linarith [hr2]
    have hα_u : α = ustar / δ := by
      dsimp only [ustar, δ]
      field_simp [h1r_pos.ne']
    have hαu_eq : α * ustar = (r - 1) / 2 := by
      dsimp only [ustar]
      have h1r_ne : 1 + r ≠ 0 := h1r_pos.ne'
      rw [mul_div_assoc', div_eq_div_iff h1r_ne two_ne_zero]
      linarith [hr2]
    have hpow_base : δ ^ ((n : ℝ) / 2) = ((1 + r) / 2) ^ (-(n : ℝ) / 2) := by
      have hinv : δ = ((1 + r) / 2)⁻¹ := by dsimp only [δ]; field_simp
      rw [hinv, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        show -((n : ℝ) / 2) = -(n : ℝ) / 2 by ring]
    set M_base : ℝ := δ ^ ((n : ℝ) / 2) * Real.exp ((n : ℝ) * α * ustar)
    have hM_base_eq : ((1 + r) / 2) ^ (-(n : ℝ) / 2) * Real.exp ((n : ℝ) * (r - 1) / 2) =
        M_base := by
      dsimp only [M_base]
      rw [hpow_base]
      congr 2
      rw [mul_div_assoc, ← hαu_eq]
      ring
    have hM_base_pos : 0 < M_base := by dsimp only [M_base]; positivity
    have hpref_eq : (1 + r) / (2 * Real.sqrt r) = 1 / (δ * Real.sqrt r) := by
      have h1r : 1 + r = 2 / δ := by dsimp only [δ]; field_simp [h1r_pos.ne']
      rw [h1r]
      field_simp [hδ_pos.ne', (Real.sqrt_pos.mpr hr_pos).ne']
    have hgamma_nn : 0 ≤ Real.Gamma ((n : ℝ) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) - 1) / 2)) := by
      have h1 := Real.Gamma_pos_of_pos (by linarith : 0 < (n : ℝ) / 2)
      have h2 := Real.Gamma_pos_of_pos (by linarith : 0 < ((n : ℝ) - 1) / 2)
      positivity
    have hgamma_le : Real.Gamma ((n : ℝ) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) - 1) / 2)) ≤
        Real.sqrt ((n : ℝ) / (2 * Real.pi)) := by
      have hx_pos : (0 : ℝ) < ((n : ℝ) - 1) / 2 := by linarith
      have hg1 := Metric.Gamma_add_half_div_Gamma_le_sqrt hx_pos
      rw [show ((n : ℝ) - 1) / 2 + 1 / 2 = (n : ℝ) / 2 by ring] at hg1
      have hg2 : Real.Gamma ((n : ℝ) / 2) / Real.Gamma (((n : ℝ) - 1) / 2) ≤
          Real.sqrt ((n : ℝ) / 2) :=
        hg1.trans (Real.sqrt_le_sqrt (by linarith))
      rw [Real.sqrt_div hn_pos.le] at hg2
      rw [div_mul_eq_div_div_swap, Real.sqrt_div hn_pos.le, Real.sqrt_mul zero_le_two, ← div_div]
      exact div_le_div_of_nonneg_right hg2 (Real.sqrt_nonneg _)
    have hint_f : IntegrableOn (fun s : ℝ ↦
        (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s)) (Ioo (-1) 1) := by
      have hcont : Continuous (fun s : ℝ ↦
          (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s)) :=
        ((continuous_const.sub (continuous_id.pow 2)).rpow_const
          (fun _ ↦ Or.inr (by linarith))).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      exact hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_nn : 0 ≤ ∫ s in Ioo (-1 : ℝ) 1,
        (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s) :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _) (Real.exp_pos _).le
    change (Real.Gamma ((n : ℝ) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) - 1) / 2))) *
          ∫ s in Ioo (-1 : ℝ) 1,
            (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s) ≤
        12 * ((1 + r) / (2 * Real.sqrt r)) * ((1 + r) / 2) ^ (-(n : ℝ) / 2) *
          Real.exp ((n : ℝ) * (r - 1) / 2)
    rw [mul_assoc (12 * ((1 + r) / (2 * Real.sqrt r))), hM_base_eq, hpref_eq, ← mul_assoc]
    have hsqrt_n_le : Real.sqrt ((n : ℝ) / (n - 3)) ≤ 2 := by
      rw [Real.sqrt_div hn_pos.le]
      have hnsq : (n : ℝ) ≤ 4 * ((n : ℝ) - 3) := by linarith
      have h2s : Real.sqrt n ≤ 2 * Real.sqrt ((n : ℝ) - 3) := by
        have := Real.sqrt_le_sqrt hnsq
        have hs4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        rw [Real.sqrt_mul (by norm_num), hs4] at this
        exact this
      exact (div_le_iff₀ (Real.sqrt_pos.mpr hn3_pos)).mpr h2s
    have hδ_pow_eq : δ ^ (-(3 / 2 : ℝ)) = 1 / (δ * Real.sqrt δ) := by
      rw [show -(3 / 2 : ℝ) = (-1 : ℝ) + (-(1 / 2 : ℝ)) by norm_num, Real.rpow_add hδ_pos,
        Real.rpow_neg_one, Real.rpow_neg hδ_pos.le, ← Real.sqrt_eq_rpow]
      ring
    by_cases hu_half : ustar ≤ 1 / 2
    · have hδ_ge : 3 / 4 ≤ δ := by
        have hu_sq : ustar ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith only [hu_pos, hu_half]
        linarith only [hδ_eq, hu_sq]
      have hδ_rpow_le : δ ^ (-(3 / 2 : ℝ)) ≤ 2 := by
        rw [Real.rpow_neg hδ_pos.le, inv_le_comm₀ (by positivity) two_pos]
        have h1 : (1 / 2 : ℝ) ≤ δ ^ (3 / 2 : ℝ) := by
          have hsq : (1 / 2 : ℝ) ^ 2 ≤ (δ ^ (3 / 2 : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast (δ ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hδ_pos.le,
              show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
            have h3 : (27 / 64 : ℝ) ≤ δ ^ 3 := by
              simpa [show ((3 / 4 : ℝ) ^ 3) = 27 / 64 by norm_num] using
                pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) hδ_ge 3
            linarith only [h3]
          nlinarith only [hsq, Real.rpow_nonneg hδ_pos.le (3 / 2 : ℝ)]
        simpa only [one_div] using h1
      have h3α : 3 * α * (1 - ustar) ≤ 1 := by
        have h1u : 0 < 1 + ustar := by linarith only [hu_pos]
        have h1mu : 0 < 1 - ustar := by linarith only [hu_lt]
        have hmul : α * (1 - ustar) = ustar / (1 + ustar) := by
          rw [hα_u, ← hδ_eq]
          have hd : (1 - ustar ^ 2) = (1 - ustar) * (1 + ustar) := by ring
          rw [hd]
          field_simp [h1mu.ne', h1u.ne']
        have hfrac : 3 * (ustar / (1 + ustar)) ≤ 1 := by
          rw [mul_div_assoc', div_le_one h1u]
          linarith only [hu_half]
        linarith only [hmul, hfrac]
      let b : ℝ := ((n : ℝ) - 3) / 2
      have hb_pos : 0 < b := by dsimp only [b]; positivity
      let M : ℝ → ℝ := fun s ↦ M_base * (2 * 3) * Real.exp (-b * (s - ustar) ^ 2)
      have hM_int : Integrable M volume :=
        (integrable_exp_neg_mul_sq_shift hb_pos).const_mul _
      have hpt : ∀ s ∈ Ioo (-1 : ℝ) 1,
          (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s) ≤ M s := by
        intro s hs
        have hconc := shellLogIntegrand_concavity (c := 1) hα_pos
          (by dsimp only [ustar]; rw [← hr_eq]) (convex_Ioo (-1) 1) Subset.rfl
          ⟨by linarith only [hu_pos], hu_lt⟩ (fun x hx ↦ by
            have h1x : 0 < 1 - x ^ 2 := by nlinarith only [hx.1, hx.2]
            have h1x_le : 1 - x ^ 2 ≤ 1 := by linarith only [sq_nonneg x]
            rw [le_div_iff₀ (sq_pos_of_pos h1x)]
            nlinarith only [h1x, h1x_le, sq_nonneg x]) s hs
        have hstep := shellIntegrand_le_of_log_diff hn hs hδ_pos hδ_eq
          (T := (1 / 2 : ℝ) * (s - ustar) ^ 2) (by linarith only [hconc])
          ((mul_le_mul_of_nonneg_left (by linarith only [hs.2] : s - ustar ≤ 1 - ustar)
            (by positivity)).trans h3α)
        have hconst_le : δ ^ (-(3 / 2 : ℝ)) * Real.exp 1 ≤ 2 * 3 :=
          mul_le_mul hδ_rpow_le exp_one_lt_three.le (Real.exp_pos 1).le zero_le_two
        have hexp_eq : Real.exp (-((n : ℝ) - 3) * ((1 / 2 : ℝ) * (s - ustar) ^ 2)) =
            Real.exp (-b * (s - ustar) ^ 2) := by
          dsimp only [b]; congr 1; ring
        rw [hexp_eq] at hstep
        calc (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s)
            ≤ M_base * (δ ^ (-(3 / 2 : ℝ)) * Real.exp 1) * Real.exp (-b * (s - ustar) ^ 2) :=
              hstep
          _ ≤ M_base * (2 * 3) * Real.exp (-b * (s - ustar) ^ 2) := by gcongr
      have hM_val : ∫ s : ℝ, M s = M_base * 6 * Real.sqrt (2 * Real.pi / ((n : ℝ) - 3)) := by
        dsimp only [M]
        rw [integral_const_mul, show ∫ s : ℝ, Real.exp (-b * (s - ustar) ^ 2) =
            ∫ t : ℝ, Real.exp (-b * t ^ 2) from
          integral_sub_right_eq_self (μ := volume) (fun t ↦ Real.exp (-b * t ^ 2)) ustar,
          integral_gaussian b]
        congr 1
        · ring
        · congr 1; dsimp only [b]; field_simp [hn3_pos.ne']
      have hint_bound : (∫ s in Ioo (-1 : ℝ) 1,
          (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s)) ≤
          M_base * 6 * Real.sqrt (2 * Real.pi / ((n : ℝ) - 3)) := by
        calc (∫ s in Ioo (-1 : ℝ) 1,
              (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s))
            ≤ ∫ s in Ioo (-1 : ℝ) 1, M s :=
              setIntegral_mono_on hint_f hM_int.integrableOn measurableSet_Ioo hpt
          _ ≤ ∫ s : ℝ, M s :=
              setIntegral_le_integral hM_int (Eventually.of_forall fun s ↦ by
                dsimp only [M]; positivity)
          _ = M_base * 6 * Real.sqrt (2 * Real.pi / ((n : ℝ) - 3)) := hM_val
      have hsqrt_cancel : Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
          Real.sqrt (2 * Real.pi / ((n : ℝ) - 3)) = Real.sqrt ((n : ℝ) / ((n : ℝ) - 3)) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [Real.pi_ne_zero, hn3_pos.ne']
      have h1r_ge : 1 ≤ 1 / (δ * Real.sqrt r) := by
        rw [← hpref_eq, le_div_iff₀ (by positivity), one_mul]
        nlinarith only [sq_nonneg (Real.sqrt r - 1), Real.sq_sqrt hr_pos.le, Real.sqrt_nonneg r]
      calc (Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) - 1) / 2))) *
            ∫ s in Ioo (-1 : ℝ) 1,
              (1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.exp ((n : ℝ) * α * s)
          ≤ Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
              (M_base * 6 * Real.sqrt (2 * Real.pi / ((n : ℝ) - 3))) :=
            mul_le_mul hgamma_le hint_bound hint_nn (Real.sqrt_nonneg _)
        _ = M_base * (6 * (Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
              Real.sqrt (2 * Real.pi / ((n : ℝ) - 3)))) := by ring
        _ = M_base * (6 * Real.sqrt ((n : ℝ) / ((n : ℝ) - 3))) := by rw [hsqrt_cancel]
        _ ≤ M_base * (6 * 2) := by gcongr
        _ = (12 * 1) * M_base := by ring
        _ ≤ (12 * (1 / (δ * Real.sqrt r))) * M_base := by gcongr
        _ = _ := by ring
    · push Not at hu_half
      have hres := shellIntegral_large_ustar_le hn hα_pos hr_pos rfl hr_eq
        hδ_pos hδ_eq h1pu_eq hα_u hu_pos hu_lt hu_half
      dsimp only at hres
      simpa only [mul_assoc] using hres

/-! ### Unified single-shell output density upper bound (`1 ≤ n`) -/

/-- The Molavian-Jazi–Laneman constant $27\sqrt{\pi/8}$ dominates `12`. -/
theorem twelve_le_shellOutConstant : (12 : ℝ) ≤ shellOutConstant := by
  rw [shellOutConstant_def]
  have hpi : (128 / 81 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hdiv : (16 / 81 : ℝ) ≤ Real.pi / 8 := by linarith
  have hsqrt : (4 / 9 : ℝ) ≤ Real.sqrt (Real.pi / 8) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 9)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  linarith

/-- Single-shell AWGN output density upper bound for all positive blocklengths `1 ≤ n` with
constant `12` (`shellOutputDensity n g P y ≤ pOutShellWithConst 12 n (g * P) (‖y‖ ^ 2 / n)`). -/
theorem shellOutputDensity_le_pOutShellWithConst {n : ℕ} (hn : 1 ≤ n) {g P : ℝ}
    (hg : 0 < g) (hP : 0 ≤ P) (y : EuclideanSpace ℝ (Fin n)) :
    shellOutputDensity n g P y ≤ pOutShellWithConst 12 n (g * P) (‖y‖ ^ 2 / (n : ℝ)) := by
  rcases lt_or_ge n 4 with hlt | hge
  · interval_cases n
    · simpa using shellOutputDensity_one_le hg hP y
    · exact shellOutputDensity_two_le hg hP y
    · exact shellOutputDensity_three_le hg hP y
  · exact shellOutputDensity_ge_four_le hge hg hP y

/-- **Molavian-Jazi–Laneman Single-Shell Output Density Upper Bound**
(`\eqref{eq:shell_output_approx_concatenated}`, `main.tex:670`, citing
`[MolavianJazi.2015, Appendix B]`): for all `1 ≤ n`, `0 < g`, `0 ≤ P`, and
`y : EuclideanSpace ℝ (Fin n)`,
$$P_{Y^n}(y^n) \le P_{\mathrm{out,shell}}(n, g\mathsf{P}, \|y^n\|^2 / n).$$ -/
theorem shellOutputDensity_le_pOutShell {n : ℕ} (hn : 1 ≤ n) {g P : ℝ}
    (hg : 0 < g) (hP : 0 ≤ P) (y : EuclideanSpace ℝ (Fin n)) :
    shellOutputDensity n g P y ≤ pOutShell n (g * P) (‖y‖ ^ 2 / (n : ℝ)) := by
  refine (shellOutputDensity_le_pOutShellWithConst hn hg hP y).trans ?_
  rw [pOutShell_def, pOutShellWithConst_def, pOutShellWithConst_def]
  dsimp only
  have hQ : 0 ≤ g * P := mul_nonneg hg.le hP
  have ht : 0 ≤ ‖y‖ ^ 2 / (n : ℝ) := by positivity
  have hr_pos : 0 < Real.sqrt (1 + 4 * (g * P) * (‖y‖ ^ 2 / (n : ℝ))) :=
    Real.sqrt_pos.mpr (by positivity)
  have h12 : (12 : ℝ) ≤ shellOutConstant := twelve_le_shellOutConstant
  gcongr

end Papers.arxiv_2202_02110
