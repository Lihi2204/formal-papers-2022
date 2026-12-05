/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Wang, "A potential system with
   infinitely many critical periods", arXiv:2210.10245v2, https://arxiv.org/abs/2210.10245v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PlanarCenter.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2210_10245.CoreDefs

import PaperLib.Analysis.ODE.AnalyticFlow
import PaperLib.Dynamics.PlanarCenter.HolomorphicReturnTime
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Chicone–Jacobs Variation Lemma

Formalization of the Chicone–Jacobs variation lemma from Section 2
(`main.tex`, `arXiv:2210.10245v2`, lines 219–237) of Jihua Wang,
*"A potential system with infinitely many critical periods"*: local and global `C^2`
time-derivative formulas and a direct analytic `Dynamics.centerPeriodFun` formulation.

## Main declarations

* **Local and global `C^2` variation formulas**:
  `Papers.arxiv_2210_10245.chicone_jacobs_variation_period_deriv_on`,
  `Papers.arxiv_2210_10245.chicone_jacobs_variation_period_deriv`,
  `Papers.arxiv_2210_10245.chicone_jacobs_variation_period_deriv_zero_iff`.
* **Direct analytic `Dynamics.centerPeriodFun` formulation**:
  `Papers.arxiv_2210_10245.chicone_jacobs_variation_lemma_analytic`,
  `Papers.arxiv_2210_10245.chicone_jacobs_variation_lemma_analytic_iff`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2210.10245v2`):
  - `\label{VLEMA}` (lines 219–237, Chicone–Jacobs variation lemma):
    `chicone_jacobs_variation_period_deriv_on`, `chicone_jacobs_variation_period_deriv`,
    `chicone_jacobs_variation_period_deriv_zero_iff`,
    `chicone_jacobs_variation_lemma_analytic`, `chicone_jacobs_variation_lemma_analytic_iff`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2210_10245

/-! ### General Chicone–Jacobs Variation Lemma -/

private lemma eq_const_of_hasDerivAt_zero_Ioo {z : ℝ → ℝ} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hz : ∀ t ∈ Ioo a b, HasDerivAt z 0 t) : ∀ t ∈ Ioo a b, z t = z 0 := by
  have hseg : ∀ u v : ℝ, u < v → Icc u v ⊆ Ioo a b → z v = z u := fun u v huv hsub ↦ by
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope z (fun _ ↦ 0) huv (fun s hs ↦
      (hz s (hsub hs)).continuousAt.continuousWithinAt) fun s hs ↦ hz s (hsub ⟨hs.1.le, hs.2.le⟩)
    linarith [(div_eq_iff (sub_ne_zero.mpr huv.ne')).mp hc.symm]
  intro t ht; rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · exact (hseg t 0 hlt fun s hs ↦ ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 hb⟩).symm
  · rfl
  · exact hseg 0 t hgt fun s hs ↦ ⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 ht.2⟩

private lemma unperturbed_harmonic_eq {x y : ℝ → ℝ} {ξ ε T_hi : ℝ}
    (hε : 0 < ε) (hT_hi : 0 < T_hi) (hx0 : x 0 = ξ) (hy0 : y 0 = 0)
    (hx : ∀ t ∈ Ioo (-ε) T_hi, HasDerivAt x (-y t) t)
    (hy : ∀ t ∈ Ioo (-ε) T_hi, HasDerivAt y (x t) t) :
    ∀ t ∈ Ioo (-ε) T_hi, x t = ξ * Real.cos t ∧ y t = ξ * Real.sin t := by
  let r₁ : ℝ → ℝ := fun t ↦ x t - ξ * Real.cos t; let r₂ : ℝ → ℝ := fun t ↦ y t - ξ * Real.sin t
  have hz_const := eq_const_of_hasDerivAt_zero_Ioo (neg_lt_zero.mpr hε) hT_hi fun t ht ↦ by
    have hr₁ : HasDerivAt r₁ (-r₂ t) t := by
      simpa [r₂] using
        ((hx t ht).fun_sub ((Real.hasDerivAt_cos t).const_mul ξ)).congr_deriv (by ring)
    have hr₂ : HasDerivAt r₂ (r₁ t) t := by
      simpa [r₁] using
        ((hy t ht).fun_sub ((Real.hasDerivAt_sin t).const_mul ξ)).congr_deriv (by ring)
    exact ((hr₁.fun_pow 2).fun_add (hr₂.fun_pow 2)).congr_deriv (by norm_num; ring)
  intro t ht; have hzt :=
    (hz_const t ht).trans (by simp [r₁, r₂, hx0, hy0] : r₁ 0 ^ 2 + r₂ 0 ^ 2 = 0)
  exact ⟨sub_eq_zero.mp (by nlinarith [sq_nonneg (r₁ t), sq_nonneg (r₂ t)]),
    sub_eq_zero.mp (by nlinarith [sq_nonneg (r₁ t), sq_nonneg (r₂ t)])⟩

private lemma hasDerivAt_prodMk {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ (f t, g t)) (f', g') x := by
  simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

private lemma hasDerivAt_param_zero_at {F : ℝ → ℝ → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (0, t)) :
    HasDerivAt (fun lam ↦ F lam t) (fderiv ℝ (Function.uncurry F) (0, t) (1, 0)) 0 := by
  simpa [Function.comp_def] using (hF.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_prodMk (hasDerivAt_id 0) (hasDerivAt_const 0 t))

private lemma hasDerivAt_time_eq_fderiv_at {F : ℝ → ℝ → ℝ} {lam t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (lam, t)) :
    HasDerivAt (F lam) (fderiv ℝ (Function.uncurry F) (lam, t) (0, 1)) t := by
  simpa [Function.comp_def] using (hF.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_prodMk (hasDerivAt_const t lam) (hasDerivAt_id t))

private lemma hasDerivAt_variation_of_pde_on {F G : ℝ → ℝ → ℝ} {δ ε T_hi : ℝ}
    (hδ : 0 < δ) (hF : ContDiffOn ℝ 2 (Function.uncurry F) (Ioo (-δ) δ ×ˢ Ioo (-ε) T_hi))
    (hode : ∀ lam ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (-ε) T_hi, HasDerivAt (F lam) (G lam t) t)
    {t : ℝ} (ht : t ∈ Ioo (-ε) T_hi) :
    HasDerivAt (fun s ↦ deriv (fun lam ↦ F lam s) 0) (deriv (fun lam ↦ G lam t) 0) t := by
  have hS : IsOpen (Ioo (-δ) δ ×ˢ Ioo (-ε) T_hi) := isOpen_Ioo.prod isOpen_Ioo
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hF_at : ContDiffAt ℝ 2 (Function.uncurry F) (0, t) := hF.contDiffAt (hS.mem_nhds ⟨h0δ, ht⟩)
  have hf_d : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry F)) (0, t) :=
    (hF_at.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have h_time : HasDerivAt (fun s ↦ fderiv ℝ (Function.uncurry F) (0, s) (1, 0))
      (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (0, t) (0, 1) (1, 0)) t :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t
      (hf_d.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_prodMk (hasDerivAt_const t 0) (hasDerivAt_id t)))
  have h_param : HasDerivAt (fun lam ↦ fderiv ℝ (Function.uncurry F) (lam, t) (0, 1))
      (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (0, t) (1, 0) (0, 1)) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt 0
      (hf_d.hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_prodMk (hasDerivAt_id 0) (hasDerivAt_const 0 t)))
  have hev : (fun lam ↦ G lam t) =ᶠ[𝓝 0]
      (fun lam ↦ fderiv ℝ (Function.uncurry F) (lam, t) (0, 1)) :=
    Filter.Eventually.mono (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun lam hlam ↦
      ((hasDerivAt_time_eq_fderiv_at
        (hF.contDiffAt (hS.mem_nhds ⟨hlam, ht⟩))).unique (hode lam hlam t ht)).symm
  rw [(h_param.congr_of_eventuallyEq hev).deriv,
    ((hF_at.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)).symm]
  exact h_time.congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs ↦
    (hasDerivAt_param_zero_at (hF.contDiffAt (hS.mem_nhds ⟨h0δ, hs⟩))).deriv)

private lemma deriv_perturbation_rhs_at {f : ℝ × ℝ → ℝ} {x y : ℝ → ℝ → ℝ} {c t : ℝ}
    (hf : DifferentiableAt ℝ f (x 0 t, y 0 t))
    (hx : ContDiffAt ℝ 2 (Function.uncurry x) (0, t))
    (hy : ContDiffAt ℝ 2 (Function.uncurry y) (0, t)) :
    deriv (fun lam ↦ c * y lam t + lam * f (x lam t, y lam t)) 0 =
      c * deriv (fun lam ↦ y lam t) 0 + f (x 0 t, y 0 t) := by
  have hy0 := hasDerivAt_param_zero_at hy; have hx0 := hasDerivAt_param_zero_at hx
  have htot : HasDerivAt (fun lam ↦ c * y lam t + lam * f (x lam t, y lam t))
      (c * fderiv ℝ (Function.uncurry y) (0, t) (1, 0) +
        (1 * f (x 0 t, y 0 t) + 0 * deriv (fun lam ↦ f (x lam t, y lam t)) 0)) 0 :=
    (hy0.const_mul c).add ((hasDerivAt_id 0).mul
      (hf.comp 0 (hx0.differentiableAt.prodMk hy0.differentiableAt)).hasDerivAt)
  rw [htot.deriv, ← hy0.deriv]; ring

/-- **Local neighborhood Chicone–Jacobs variation lemma**:
for a `C^2` family `(x(λ, t), y(λ, t))` on `(-δ, δ) × (-ε, T_hi)` (`ε > 0`, `2π < T_hi`) of
solutions to `x' = -y + λ f(x, y)`, `y' = x + λ g(x, y)` starting at `(ξ, 0)` with `ξ ≠ 0`,
`T(0) = 2π`, `T` differentiable at `0`, and `(x(λ, T(λ)), y(λ, T(λ))) = (ξ, 0)`,
`T'(0) = -(1 / ξ^2) ∫_0^{2π} (ξ cos θ g(ξ cos θ, ξ sin θ) - ξ sin θ f(ξ cos θ, ξ sin θ)) dθ`. -/
theorem chicone_jacobs_variation_period_deriv_on
    {f g : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {x y : ℝ → ℝ → ℝ} {T : ℝ → ℝ} {ξ δ ε T_hi : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hT_hi : 2 * Real.pi < T_hi) (hξ : ξ ≠ 0) (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hcircle : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), (ξ * Real.cos t, ξ * Real.sin t) ∈ Ω)
    (hx_smooth : ContDiffOn ℝ 2 (Function.uncurry x) (Ioo (-δ) δ ×ˢ Ioo (-ε) T_hi))
    (hy_smooth : ContDiffOn ℝ 2 (Function.uncurry y) (Ioo (-δ) δ ×ˢ Ioo (-ε) T_hi))
    (hT_diff : DifferentiableAt ℝ T 0) (hT0 : T 0 = 2 * Real.pi)
    (hode : ∀ lam ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (-ε) T_hi,
      HasDerivAt (x lam) (-y lam t + lam * f (x lam t, y lam t)) t ∧
        HasDerivAt (y lam) (x lam t + lam * g (x lam t, y lam t)) t)
    (hinit : ∀ lam ∈ Ioo (-δ) δ, x lam 0 = ξ ∧ y lam 0 = 0)
    (hper : ∀ lam ∈ Ioo (-δ) δ, x lam (T lam) = ξ ∧ y lam (T lam) = 0) :
    deriv T 0 = -(1 / ξ ^ 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ξ * Real.cos θ * g (ξ * Real.cos θ, ξ * Real.sin θ) -
          ξ * Real.sin θ * f (ξ * Real.cos θ, ξ * Real.sin θ)) := by
  have h0mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hS_open : IsOpen (Ioo (-δ) δ ×ˢ Ioo (-ε) T_hi) := isOpen_Ioo.prod isOpen_Ioo
  have hIcc_sub : Icc (0 : ℝ) (2 * Real.pi) ⊆ Ioo (-ε) T_hi :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hunp := unperturbed_harmonic_eq hε (lt_trans (by positivity) hT_hi)
    (hinit 0 h0mem).1 (hinit 0 h0mem).2 (fun t ht ↦ by simpa using (hode 0 h0mem t ht).1)
    (fun t ht ↦ by simpa using (hode 0 h0mem t ht).2)
  let u : ℝ → ℝ := fun t ↦ deriv (fun lam ↦ x lam t) 0
  let v : ℝ → ℝ := fun t ↦ deriv (fun lam ↦ y lam t) 0
  have hnhds : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
  have hu_deriv : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt u (-v t + f (ξ * Real.cos t, ξ * Real.sin t)) t := fun t ht ↦ by
    have ht_oo := hIcc_sub ht
    have h1 := hasDerivAt_variation_of_pde_on hδ hx_smooth
      (fun lam hlam s hs ↦ (hode lam hlam s hs).1) ht_oo
    have hf_at : DifferentiableAt ℝ f (x 0 t, y 0 t) := by
      rw [(hunp t ht_oo).1, (hunp t ht_oo).2]
      exact (hf.differentiableOn (by decide) _ (hcircle t ht)).differentiableAt
        (hΩ.mem_nhds (hcircle t ht))
    have h2 := deriv_perturbation_rhs_at (c := -1) hf_at
      (hx_smooth.contDiffAt (hS_open.mem_nhds ⟨h0mem, ht_oo⟩))
      (hy_smooth.contDiffAt (hS_open.mem_nhds ⟨h0mem, ht_oo⟩))
    simp only [neg_one_mul, (hunp t ht_oo).1, (hunp t ht_oo).2] at h2; rwa [h2] at h1
  have hv_deriv : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt v (u t + g (ξ * Real.cos t, ξ * Real.sin t)) t := fun t ht ↦ by
    have ht_oo := hIcc_sub ht
    have h1 := hasDerivAt_variation_of_pde_on hδ hy_smooth
      (fun lam hlam s hs ↦ (hode lam hlam s hs).2) ht_oo
    have hg_at : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ g (p.2, p.1)) (y 0 t, x 0 t) := by
      rw [(hunp t ht_oo).1, (hunp t ht_oo).2]
      exact ((hg.differentiableOn (by decide) _ (hcircle t ht)).differentiableAt
        (hΩ.mem_nhds (hcircle t ht))).comp (ξ * Real.sin t, ξ * Real.cos t)
        (differentiableAt_snd.prodMk differentiableAt_fst)
    have h2 := deriv_perturbation_rhs_at (c := 1) hg_at
      (hy_smooth.contDiffAt (hS_open.mem_nhds ⟨h0mem, ht_oo⟩))
      (hx_smooth.contDiffAt (hS_open.mem_nhds ⟨h0mem, ht_oo⟩))
    simp only [one_mul, (hunp t ht_oo).1, (hunp t ht_oo).2] at h2; rwa [h2] at h1
  have hu0 : u 0 = 0 := by
    rw [show u 0 = deriv (fun _ : ℝ ↦ ξ) 0 from Filter.EventuallyEq.deriv_eq
      (Filter.Eventually.mono hnhds fun lam hlam ↦ (hinit lam hlam).1), deriv_const]
  have hv0 : v 0 = 0 := by
    rw [show v 0 = deriv (fun _ : ℝ ↦ (0 : ℝ)) 0 from Filter.EventuallyEq.deriv_eq
      (Filter.Eventually.mono hnhds fun lam hlam ↦ (hinit lam hlam).2), deriv_const]
  have hv_per : v (2 * Real.pi) + ξ * deriv T 0 = 0 := by
    have hT0_oo : T 0 ∈ Ioo (-ε) T_hi := hT0 ▸ hIcc_sub ⟨by positivity, le_rfl⟩
    have hy_at := hy_smooth.contDiffAt (hS_open.mem_nhds
      (show ((0 : ℝ), T 0) ∈ Ioo (-δ) δ ×ˢ Ioo (-ε) T_hi from ⟨h0mem, hT0_oo⟩))
    have hcomp : HasDerivAt (fun lam ↦ Function.uncurry y (lam, T lam))
        (fderiv ℝ (Function.uncurry y) (0, T 0) (1, deriv T 0)) 0 := by
      simpa [Function.comp_def] using
        (hy_at.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_prodMk (hasDerivAt_id 0) hT_diff.hasDerivAt)
    have hzero : fderiv ℝ (Function.uncurry y) (0, T 0) (1, deriv T 0) = 0 := by
      rw [← hcomp.deriv, Filter.EventuallyEq.deriv_eq (show
        (fun lam ↦ Function.uncurry y (lam, T lam)) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) from
          Filter.Eventually.mono hnhds fun lam hlam ↦ (hper lam hlam).2), deriv_const]
    rw [show (1, deriv T 0) = ((1 : ℝ), (0 : ℝ)) + deriv T 0 • ((0 : ℝ), (1 : ℝ)) by
      ext <;> simp, map_add, map_smul, smul_eq_mul,
      show fderiv ℝ (Function.uncurry y) (0, T 0) (1, 0) = v (2 * Real.pi) by
        rw [← (hasDerivAt_param_zero_at hy_at).deriv, hT0],
      show fderiv ℝ (Function.uncurry y) (0, T 0) (0, 1) = ξ by
        rw [(hasDerivAt_time_eq_fderiv_at hy_at).unique (hode 0 h0mem (T 0) hT0_oo).2, hT0,
          (hunp (2 * Real.pi) (hIcc_sub ⟨by positivity, le_rfl⟩)).1, Real.cos_two_pi]; ring]
      at hzero; linarith
  have hint_cont : ContinuousOn (fun t : ℝ ↦
      f (ξ * Real.cos t, ξ * Real.sin t) * Real.sin t -
        g (ξ * Real.cos t, ξ * Real.sin t) * Real.cos t) (Icc 0 (2 * Real.pi)) :=
    let hpair := ((continuous_const.mul Real.continuous_cos).prodMk
      (continuous_const.mul Real.continuous_sin)).continuousOn
    ((hf.continuousOn.comp hpair hcircle).mul Real.continuous_sin.continuousOn).sub
      ((hg.continuousOn.comp hpair hcircle).mul Real.continuous_cos.continuousOn)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at ht
    exact (((hu_deriv t ht).mul (Real.hasDerivAt_sin t)).sub
      ((hv_deriv t ht).mul (Real.hasDerivAt_cos t))).congr_deriv (by ring))
    (hint_cont.intervalIntegrable_of_Icc (by positivity))
  have hW_diff : (u * Real.sin - v * Real.cos) (2 * Real.pi) - (u * Real.sin - v * Real.cos) 0 =
      ξ * deriv T 0 := by
    simp only [Pi.sub_apply, Pi.mul_apply, Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero,
      Real.cos_zero, hu0, hv0]; linarith [hv_per]
  rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi), (ξ * Real.cos θ * g (ξ * Real.cos θ, ξ * Real.sin θ) -
      ξ * Real.sin θ * f (ξ * Real.cos θ, ξ * Real.sin θ))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (-ξ) * (f (ξ * Real.cos θ, ξ * Real.sin θ) * Real.sin θ -
        g (ξ * Real.cos θ, ξ * Real.sin θ) * Real.cos θ) from
      intervalIntegral.integral_congr fun θ _ ↦ by ring,
    intervalIntegral.integral_const_mul, hftc, hW_diff]
  have hξ2 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ; field_simp

/-- **Chicone–Jacobs variation lemma (`\label{VLEMA}`, exact derivative formula)**:
for a `C^2` family `(x(λ, t), y(λ, t))` of `T(λ)`-periodic solutions to `x' = -y + λ f(x, y)`,
`y' = x + λ g(x, y)` starting at `(ξ, 0)` with `ξ ≠ 0` and `T(0) = 2π`. -/
theorem chicone_jacobs_variation_period_deriv
    {f g : ℝ × ℝ → ℝ} {x y : ℝ → ℝ → ℝ} {T : ℝ → ℝ} {ξ δ : ℝ} (hδ : 0 < δ) (hξ : ξ ≠ 0)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hx_smooth : ContDiff ℝ 2 (Function.uncurry x))
    (hy_smooth : ContDiff ℝ 2 (Function.uncurry y)) (hT_diff : DifferentiableAt ℝ T 0)
    (hT0 : T 0 = 2 * Real.pi) (hode : ∀ lam ∈ Ioo (-δ) δ, ∀ t : ℝ,
      HasDerivAt (x lam) (-y lam t + lam * f (x lam t, y lam t)) t ∧
        HasDerivAt (y lam) (x lam t + lam * g (x lam t, y lam t)) t)
    (hinit : ∀ lam ∈ Ioo (-δ) δ, x lam 0 = ξ ∧ y lam 0 = 0)
    (hper : ∀ lam ∈ Ioo (-δ) δ, x lam (T lam) = ξ ∧ y lam (T lam) = 0) :
    deriv T 0 = -(1 / ξ ^ 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ξ * Real.cos θ * g (ξ * Real.cos θ, ξ * Real.sin θ) -
          ξ * Real.sin θ * f (ξ * Real.cos θ, ξ * Real.sin θ)) :=
  chicone_jacobs_variation_period_deriv_on (T_hi := 2 * Real.pi + 1) hδ zero_lt_one (by linarith)
    hξ isOpen_univ hf.contDiffOn hg.contDiffOn (fun _ _ ↦ mem_univ _) hx_smooth.contDiffOn
    hy_smooth.contDiffOn hT_diff hT0 (fun lam hlam t _ ↦ hode lam hlam t) hinit hper

/-- **Chicone–Jacobs variation lemma (`\label{VLEMA}`, zero-derivative equivalence)**:
`T'(0) = 0` iff the Melnikov integral vanishes. -/
theorem chicone_jacobs_variation_period_deriv_zero_iff
    {f g : ℝ × ℝ → ℝ} {x y : ℝ → ℝ → ℝ} {T : ℝ → ℝ} {ξ δ : ℝ} (hδ : 0 < δ) (hξ : ξ ≠ 0)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hx_smooth : ContDiff ℝ 2 (Function.uncurry x))
    (hy_smooth : ContDiff ℝ 2 (Function.uncurry y)) (hT_diff : DifferentiableAt ℝ T 0)
    (hT0 : T 0 = 2 * Real.pi) (hode : ∀ lam ∈ Ioo (-δ) δ, ∀ t : ℝ,
      HasDerivAt (x lam) (-y lam t + lam * f (x lam t, y lam t)) t ∧
        HasDerivAt (y lam) (x lam t + lam * g (x lam t, y lam t)) t)
    (hinit : ∀ lam ∈ Ioo (-δ) δ, x lam 0 = ξ ∧ y lam 0 = 0)
    (hper : ∀ lam ∈ Ioo (-δ) δ, x lam (T lam) = ξ ∧ y lam (T lam) = 0) :
    deriv T 0 = 0 ↔ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ξ * Real.cos θ * g (ξ * Real.cos θ, ξ * Real.sin θ) -
          ξ * Real.sin θ * f (ξ * Real.cos θ, ξ * Real.sin θ)) = 0 := by
  rw [chicone_jacobs_variation_period_deriv hδ hξ hf hg hx_smooth hy_smooth hT_diff hT0 hode hinit
    hper]; simp [hξ]

/-! ### Direct Analytic Chicone–Jacobs Variation Lemma -/

private lemma eq_zero_of_isPlanarCenter_perturbed
    {f g : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {J : Set ℝ} {ξ : ℝ} (hJ : (0 : ℝ) ∈ interior J)
    (hcenter : ∀ lam ∈ J, Dynamics.IsPlanarCenter (perturbedHarmonicVec f g lam) Ω (0, 0) ∧
        (ξ, 0) ∈ Dynamics.periodAnnulus (perturbedHarmonicVec f g lam) Ω (0, 0)) :
    f (0, 0) = 0 ∧ g (0, 0) = 0 := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hJ
  have hlam : r / 2 ∈ J := interior_subset (hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]; linarith))
  have hsing := (Dynamics.isPlanarCenter_iff.mp (hcenter (r / 2) hlam).1).2.1
  simp only [perturbedHarmonicVec_apply, neg_zero, zero_add] at hsing
  exact ⟨(mul_eq_zero.mp (congrArg Prod.fst hsing)).resolve_left (half_pos hr_pos).ne',
    (mul_eq_zero.mp (congrArg Prod.snd hsing)).resolve_left (half_pos hr_pos).ne'⟩

private lemma circle_mem_closedBall {ξ : ℝ} (hξ : 0 < ξ) (t : ℝ) :
    (ξ * Real.cos t, ξ * Real.sin t) ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) ξ := by
  simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hξ]
  exact max_le (mul_le_of_le_one_right hξ.le (Real.abs_cos_le_one t))
    (mul_le_of_le_one_right hξ.le (Real.abs_sin_le_one t))

private lemma linear_bound_on_axis_of_analyticOnNhd
    {g : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {ξ : ℝ} (hΩ : IsOpen Ω) (hg : AnalyticOnNhd ℝ g Ω)
    (hg0 : g (0, 0) = 0) (hξ : 0 < ξ) (hΩ_disk : Metric.closedBall ((0 : ℝ), (0 : ℝ)) ξ ⊆ Ω) :
    ∃ η > 0, ∃ δ > 0,
      ∀ lam ∈ Ioo (-δ) δ, ∀ c ∈ Ioc (0 : ℝ) (1 + η), 0 < c * ξ + lam * g (c * ξ, 0) := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hΩ (ξ, 0) (hΩ_disk (by
    simpa [Real.cos_zero, Real.sin_zero] using circle_mem_closedBall hξ 0))
  let η : ℝ := min (r₀ / (2 * ξ)) 1; have hη : 0 < η := lt_min (by positivity) one_pos
  let S : Set ℝ := (fun u : ℝ ↦ (u, (0 : ℝ))) ⁻¹' Ω
  have hS_open : IsOpen S := hΩ.preimage (continuous_id.prodMk continuous_const)
  have hIcc_S : Icc (0 : ℝ) ((1 + η) * ξ) ⊆ S := fun u hu ↦ by
    rcases le_or_gt u ξ with hle | hgt
    · exact hΩ_disk (by simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, sub_zero,
        abs_of_nonneg hu.1, abs_zero]; exact max_le hle hξ.le)
    · refine hr₀_sub ?_
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_zero,
        abs_of_pos (sub_pos.mpr hgt)]
      have h2 : η * ξ ≤ r₀ / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hξ.le).trans_eq (by field_simp [hξ.ne'])
      exact max_lt (by linarith [hu.2]) hr₀_pos
  let φ : ℝ → ℝ := fun u ↦ g (u, 0); let φ' : ℝ → ℝ := fun u ↦ fderivWithin ℝ φ S u 1
  have hφ_cd : ContDiffOn ℝ 1 φ S :=
    hg.contDiffOn_of_completeSpace.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ h ↦ h
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn
      (hφ_cd.continuousOn_fderivWithin hS_open.uniqueDiffOn le_rfl)).mono hIcc_S)
  let M' : ℝ := max M 0; have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  have hφ_diff : ∀ u ∈ Icc (0 : ℝ) ((1 + η) * ξ), HasDerivAt φ (φ' u) u := fun u hu ↦ by
    simpa [φ', fderivWithin_of_isOpen hS_open (hIcc_S hu)] using
      ((hφ_cd.differentiableOn (by decide) u (hIcc_S hu)).differentiableAt
        (hS_open.mem_nhds (hIcc_S hu))).hasFDerivAt.hasDerivAt
  have hbound : ∀ u ∈ Ioc (0 : ℝ) ((1 + η) * ξ), |g (u, 0)| ≤ M' * u := fun u hu ↦ by
    have hsub : Icc 0 u ⊆ Icc 0 ((1 + η) * ξ) := Icc_subset_Icc_right hu.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hu.1 (fun s hs ↦
      (hφ_diff s (hsub hs)).continuousAt.continuousWithinAt) fun s hs ↦
        hφ_diff s (hsub ⟨hs.1.le, hs.2.le⟩)
    rw [sub_zero, show φ 0 = 0 from hg0, sub_zero, eq_div_iff hu.1.ne'] at hslope
    rw [show g (u, 0) = φ' c * u from hslope.symm, abs_mul, abs_of_pos hu.1]
    exact mul_le_mul_of_nonneg_right
      ((hM c (hsub ⟨hc.1.le, hc.2.le⟩)).trans (le_max_left M 0)) hu.1.le
  refine ⟨η, hη, 1 / (M' + 1), by positivity, fun lam hlam c hc ↦ ?_⟩
  have hu : c * ξ ∈ Ioc (0 : ℝ) ((1 + η) * ξ) :=
    ⟨mul_pos hc.1 hξ, mul_le_mul_of_nonneg_right hc.2 hξ.le⟩
  have hmul_le : |lam * g (c * ξ, 0)| < c * ξ := calc
    |lam * g (c * ξ, 0)| = |lam| * |g (c * ξ, 0)| := abs_mul _ _
    _ ≤ (1 / (M' + 1)) * (M' * (c * ξ)) :=
      mul_le_mul (abs_lt.mpr hlam).le (hbound _ hu) (abs_nonneg _) (by positivity)
    _ = (M' / (M' + 1)) * (c * ξ) := by ring
    _ < 1 * (c * ξ) := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith)) hu.1
    _ = c * ξ := one_mul _
  linarith [(abs_lt.mp hmul_le).1]

private lemma analyticOnNhd_perturbed_flow
    {f g : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {ξ : ℝ}
    (hΩ : IsOpen Ω) (hf : AnalyticOnNhd ℝ f Ω) (hg : AnalyticOnNhd ℝ g Ω)
    (hξ : 0 < ξ) (hΩ_disk : Metric.closedBall ((0 : ℝ), (0 : ℝ)) ξ ⊆ Ω) :
    ∃ δ₁ > 0, ∃ ε > 0, ∃ x y : ℝ → ℝ → ℝ,
      AnalyticOnNhd ℝ (Function.uncurry x) (Ioo (-δ₁) δ₁ ×ˢ Ioo (-ε) (2 * Real.pi + ε)) ∧
      AnalyticOnNhd ℝ (Function.uncurry y) (Ioo (-δ₁) δ₁ ×ˢ Ioo (-ε) (2 * Real.pi + ε)) ∧
      (∀ lam ∈ Ioo (-δ₁) δ₁, ∀ t ∈ Ioo (-ε) (2 * Real.pi + ε),
        (x lam t, y lam t) ∈ Ω ∧ HasDerivAt (x lam) (-y lam t + lam * f (x lam t, y lam t)) t ∧
        HasDerivAt (y lam) (x lam t + lam * g (x lam t, y lam t)) t) ∧
      (∀ lam ∈ Ioo (-δ₁) δ₁, x lam 0 = ξ ∧ y lam 0 = 0) ∧
      (∀ t ∈ Ioo (-ε) (2 * Real.pi + ε), x 0 t = ξ * Real.cos t ∧ y 0 t = ξ * Real.sin t) ∧
      (∀ lam ∈ Ioo (-δ₁) δ₁, ∀ γ : ℝ → ℝ × ℝ,
        Dynamics.IsPlanarIntegralCurveIn (perturbedHarmonicVec f g lam) Ω (ξ, 0) γ →
        ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi + ε), γ t = (x lam t, y lam t)) := by
  let U3 : Set (Fin 3 → ℝ) := {q | (q 0, q 1) ∈ Ω}
  let v3 : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun q ↦ ![-(q 1) + q 2 * f (q 0, q 1), q 0 + q 2 * g (q 0, q 1), 0]
  have hv3 : AnalyticOnNhd ℝ v3 U3 := by
    let pr := fun i : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
    have hpr : ∀ (i : Fin 3) (x : Fin 3 → ℝ), pr i x = x i := fun _ _ ↦ rfl
    have hcomp : AnalyticOnNhd ℝ (fun q : Fin 3 → ℝ ↦ (q 0, q 1)) U3 :=
      fun q _ ↦ ((pr 0).analyticAt q).prod ((pr 1).analyticAt q)
    rw [analyticOnNhd_pi_iff]; intro i; fin_cases i
    · exact fun q hq ↦ (((pr 1).analyticAt q).neg.add (((pr 2).analyticAt q).mul
        ((hf (q 0, q 1) hq).comp_of_eq (hcomp q hq) rfl))).congr
        (Eventually.of_forall fun _ ↦ by simp [hpr])
    · exact fun q hq ↦ (((pr 0).analyticAt q).add (((pr 2).analyticAt q).mul
        ((hg (q 0, q 1) hq).comp_of_eq (hcomp q hq) rfl))).congr
        (Eventually.of_forall fun _ ↦ by simp [hpr])
    · exact fun _ _ ↦ (analyticAt_const (v := (0 : ℝ))).congr (Eventually.of_forall fun _ ↦ by simp)
  let γ₀ : ℝ → (Fin 3 → ℝ) := fun t ↦ ![ξ * Real.cos t, ξ * Real.sin t, 0]
  have hγ₀_cont : ContinuousOn γ₀ (Icc 0 (2 * Real.pi)) := continuousOn_pi.mpr fun i ↦ by
    fin_cases i <;> [exact (continuous_const.mul Real.continuous_cos).continuousOn;
      exact (continuous_const.mul Real.continuous_sin).continuousOn; exact continuousOn_const]
  have hγ₀_ode : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt γ₀ (v3 (γ₀ t)) (Icc 0 (2 * Real.pi)) t := fun t _ ↦
    HasDerivAt.hasDerivWithinAt (by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · simpa [γ₀, v3] using ((Real.hasDerivAt_cos t).const_mul ξ).congr_deriv (by ring)
      · simpa [γ₀, v3] using ((Real.hasDerivAt_sin t).const_mul ξ).congr_deriv (by ring)
      · simpa [γ₀, v3] using hasDerivAt_const t (0 : ℝ))
  obtain ⟨V, ε, hε, Φ, hVo, hγ₀V, _, hΦan, hΦ0, _, hΦode, huniq⟩ :=
    ODE.exists_analyticFlow_tube_of_trajectory_Icc
      (hΩ.preimage ((continuous_apply 0).prodMk (continuous_apply 1))) hv3 (by positivity)
      hγ₀_cont (fun t _ ↦ hΩ_disk (circle_mem_closedBall hξ t)) hγ₀_ode
  have hcont_lam : Continuous (fun lam : ℝ ↦ (![ξ, 0, lam] : Fin 3 → ℝ)) := continuous_pi fun i ↦ by
    fin_cases i <;> [exact continuous_const; exact continuous_const; exact continuous_id]
  have h0_eq : (![ξ, 0, (0 : ℝ)] : Fin 3 → ℝ) = γ₀ 0 := by ext i; fin_cases i <;> simp [γ₀]
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.isOpen_iff.mp (hVo.preimage hcont_lam) 0
    (by simpa [h0_eq] using hγ₀V)
  let x : ℝ → ℝ → ℝ := fun lam t ↦ Φ (![ξ, 0, lam], t) 0
  let y : ℝ → ℝ → ℝ := fun lam t ↦ Φ (![ξ, 0, lam], t) 1
  have hlam_mem : ∀ lam ∈ Ioo (-δ₁) δ₁, (![ξ, 0, lam] : Fin 3 → ℝ) ∈ V := fun lam hlam ↦
    hδ₁_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hlam)
  have hmap_an : AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ Φ (![ξ, 0, p.1], p.2))
      (Ioo (-δ₁) δ₁ ×ˢ Ioo (-ε) (2 * Real.pi + ε)) := fun p hp ↦
    (hΦan _ ⟨hlam_mem p.1 hp.1, hp.2⟩).comp_of_eq ((AnalyticAt.pi fun i ↦ by
      fin_cases i <;> [exact analyticAt_const.congr (Eventually.of_forall fun _ ↦ rfl);
        exact analyticAt_const.congr (Eventually.of_forall fun _ ↦ rfl);
        exact analyticAt_fst.congr (Eventually.of_forall fun _ ↦ rfl)]).prod analyticAt_snd) rfl
  have hcoord2 : ∀ lam ∈ Ioo (-δ₁) δ₁, ∀ t ∈ Ioo (-ε) (2 * Real.pi + ε),
      Φ (![ξ, 0, lam], t) 2 = lam := fun lam hlam t ht ↦ by
    have hz := eq_const_of_hasDerivAt_zero_Ioo (neg_lt_zero.mpr hε) (by positivity :
      0 < 2 * Real.pi + ε) fun s hs ↦ by
        simpa [v3] using (hasDerivAt_pi.mp (hΦode _ (hlam_mem lam hlam) s hs).2) 2
    simpa [hΦ0 _ (hlam_mem lam hlam)] using hz t ht
  have hode_xy : ∀ lam ∈ Ioo (-δ₁) δ₁, ∀ t ∈ Ioo (-ε) (2 * Real.pi + ε),
      (x lam t, y lam t) ∈ Ω ∧ HasDerivAt (x lam) (-y lam t + lam * f (x lam t, y lam t)) t ∧
      HasDerivAt (y lam) (x lam t + lam * g (x lam t, y lam t)) t := fun lam hlam t ht ↦ by
    have hode_t := hΦode _ (hlam_mem lam hlam) t ht; have hpi := hasDerivAt_pi.mp hode_t.2
    exact ⟨hode_t.1, by simpa [x, y, v3, hcoord2 lam hlam t ht] using hpi 0,
      by simpa [x, y, v3, hcoord2 lam hlam t ht] using hpi 1⟩
  have h0mem1 : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩
  have hinit_xy : ∀ lam ∈ Ioo (-δ₁) δ₁, x lam 0 = ξ ∧ y lam 0 = 0 := fun lam hlam ↦
    ⟨by simp [x, hΦ0 _ (hlam_mem lam hlam)], by simp [y, hΦ0 _ (hlam_mem lam hlam)]⟩
  have hunp_xy := unperturbed_harmonic_eq hε (by positivity : 0 < 2 * Real.pi + ε)
    (hinit_xy 0 h0mem1).1 (hinit_xy 0 h0mem1).2
    (fun s hs ↦ by simpa using (hode_xy 0 h0mem1 s hs).2.1)
    (fun s hs ↦ by simpa using (hode_xy 0 h0mem1 s hs).2.2)
  refine ⟨δ₁, hδ₁, ε, hε, x, y, fun p hp ↦ analyticAt_pi_iff.mp (hmap_an p hp) 0,
    fun p hp ↦ analyticAt_pi_iff.mp (hmap_an p hp) 1, hode_xy, hinit_xy, hunp_xy, ?_⟩
  intro lam hlam γ hγ t ht
  let σ : ℝ → (Fin 3 → ℝ) := fun r ↦ ![(γ r).1, (γ r).2, lam]
  have hσ_eq := huniq _ (hlam_mem lam hlam) t ht σ (continuousOn_pi.mpr fun i ↦ by fin_cases i <;>
      [exact (continuous_fst.comp hγ.continuous).continuousOn;
       exact (continuous_snd.comp hγ.continuous).continuousOn; exact continuousOn_const])
    (fun r _ ↦ hγ.2.1 r) (fun r _ ↦ HasDerivAt.hasDerivWithinAt (by
      have hd := hγ.2.2 r; rw [hasDerivAt_pi]; intro i; fin_cases i
      · simpa [σ, v3, Function.comp_def, perturbedHarmonicVec_apply] using
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hd
      · simpa [σ, v3, Function.comp_def, perturbedHarmonicVec_apply] using
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hd
      · simpa [σ, v3] using hasDerivAt_const r lam))
    (by ext i; fin_cases i <;> simp [σ, hγ.1]) ⟨ht.1, le_rfl⟩
  exact Prod.ext (congrFun hσ_eq 0) (congrFun hσ_eq 1)

private lemma polar_coord_of_planar_ode {x y dx dy : ℝ → ℝ} {ξ a T_end T_hi : ℝ}
    (hξ : 0 < ξ) (ha : 0 < a) (hT_end : 0 < T_end) (hT_lt : T_end < T_hi) (hx0 : x 0 = ξ)
    (hy0 : y 0 = 0) (hdx_cont : ContinuousOn dx (Ioo (-a) T_hi))
    (hdy_cont : ContinuousOn dy (Ioo (-a) T_hi))
    (hx_deriv : ∀ t ∈ Ioo (-a) T_hi, HasDerivAt x (dx t) t)
    (hy_deriv : ∀ t ∈ Ioo (-a) T_hi, HasDerivAt y (dy t) t)
    (hr2_pos : ∀ t ∈ Ioo (-a) T_hi, 0 < x t ^ 2 + y t ^ 2) :
    let ρ : ℝ → ℝ := fun t ↦ Real.sqrt (x t ^ 2 + y t ^ 2) / ξ
    let ω : ℝ → ℝ := fun s ↦ -((x s * dy s - y s * dx s) / (x s ^ 2 + y s ^ 2))
    let θ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ω s
    (∀ t ∈ Icc 0 T_end, HasDerivAt ρ (deriv ρ t) t ∧ 0 < ρ t ∧ HasDerivAt θ (ω t) t) ∧
    ContinuousOn ρ (Icc 0 T_end) ∧ ContinuousOn θ (Icc 0 T_end) ∧ ContinuousOn ω (Icc 0 T_end) ∧
    ρ 0 = 1 ∧ θ 0 = 0 ∧
    (∀ t ∈ Icc 0 T_end, (x t, -y t) = ρ t • Dynamics.rotPlanarVec (ξ, 0) (θ t)) := by
  intro ρ ω θ
  have hIcc_sub : Icc 0 T_end ⊆ Ioo (-a) T_hi :=
    fun t ht ↦ ⟨lt_of_lt_of_le (neg_lt_zero.mpr ha) ht.1, lt_of_le_of_lt ht.2 hT_lt⟩
  have h0mem : (0 : ℝ) ∈ Ioo (-a) T_hi := ⟨neg_lt_zero.mpr ha, lt_trans hT_end hT_lt⟩
  have hx_c : ContinuousOn x (Ioo (-a) T_hi) :=
    fun t ht ↦ (hx_deriv t ht).continuousAt.continuousWithinAt
  have hy_c : ContinuousOn y (Ioo (-a) T_hi) :=
    fun t ht ↦ (hy_deriv t ht).continuousAt.continuousWithinAt
  have hω_cont : ContinuousOn ω (Ioo (-a) T_hi) := ContinuousOn.neg
    (((hx_c.mul hdy_cont).sub (hy_c.mul hdx_cont)).div ((hx_c.pow 2).add (hy_c.pow 2))
      fun t ht ↦ (hr2_pos t ht).ne')
  have hR_deriv : ∀ t ∈ Ioo (-a) T_hi, HasDerivAt (fun s ↦ Real.sqrt (x s ^ 2 + y s ^ 2))
      ((x t * dx t + y t * dy t) / Real.sqrt (x t ^ 2 + y t ^ 2)) t := fun t ht ↦ by
    have hpos := hr2_pos t ht; have hRne := (Real.sqrt_pos.mpr hpos).ne'
    have hr2_d : HasDerivAt (fun s ↦ x s ^ 2 + y s ^ 2) (2 * (x t * dx t + y t * dy t)) t :=
      (((hx_deriv t ht).fun_pow 2).fun_add ((hy_deriv t ht).fun_pow 2)).congr_deriv
        (by norm_num; ring)
    refine ((Real.hasDerivAt_sqrt hpos.ne').comp t hr2_d).congr_deriv ?_; field_simp [hRne]
  have hρ_deriv : ∀ t ∈ Ioo (-a) T_hi,
      HasDerivAt ρ ((x t * dx t + y t * dy t) / (ξ * Real.sqrt (x t ^ 2 + y t ^ 2))) t :=
    fun t ht ↦ ((hR_deriv t ht).div_const ξ).congr_deriv (by ring)
  have hθ_deriv : ∀ t ∈ Ioo (-a) T_hi, HasDerivAt θ (ω t) t := fun t ht ↦ by
    have huIcc : uIcc 0 t ⊆ Ioo (-a) T_hi := by
      rcases le_total 0 t with h | h
      · rw [uIcc_of_le h]; exact fun s hs ↦ ⟨lt_of_lt_of_le h0mem.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      · rw [uIcc_of_ge h]; exact fun s hs ↦ ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 h0mem.2⟩
    exact intervalIntegral.integral_hasDerivAt_right (hω_cont.mono huIcc).intervalIntegrable
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun s hs ↦ hω_cont.continuousAt (isOpen_Ioo.mem_nhds hs)) t ht)
      (hω_cont.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hρ0 : ρ 0 = 1 := by simp [ρ, hx0, hy0, Real.sqrt_sq hξ.le, hξ.ne']
  have hθ0 : θ 0 = 0 := by simp [θ]
  have hpolar : ∀ t ∈ Icc 0 T_end, (x t, -y t) = ρ t • Dynamics.rotPlanarVec (ξ, 0) (θ t) := by
    let R : ℝ → ℝ := fun s ↦ Real.sqrt (x s ^ 2 + y s ^ 2)
    let u : ℝ → ℝ := fun s ↦ x s / R s; let v : ℝ → ℝ := fun s ↦ -y s / R s
    have hA_const := eq_const_of_hasDerivAt_zero_Ioo (neg_lt_zero.mpr ha) (lt_trans hT_end hT_lt)
      (fun s hs ↦ by
        have hpos := hr2_pos s hs; have hRpos : 0 < R s := Real.sqrt_pos.mpr hpos
        have hsq : R s ^ 2 = x s ^ 2 + y s ^ 2 := Real.sq_sqrt hpos.le
        have hu_d : HasDerivAt u (-v s * ω s) s := by
          refine ((hx_deriv s hs).div (hR_deriv s hs) hRpos.ne').congr_deriv ?_
          change (dx s * R s - x s * ((x s * dx s + y s * dy s) / R s)) / R s ^ 2 = -v s * ω s
          rw [show dx s * R s - x s * ((x s * dx s + y s * dy s) / R s) =
            y s * (y s * dx s - x s * dy s) / R s by field_simp [hRpos.ne']; rw [hsq]; ring]
          dsimp only [v, ω]; rw [hsq]; field_simp [hRpos.ne', hpos.ne']; ring
        have hv_d : HasDerivAt v (u s * ω s) s := by
          refine (((hy_deriv s hs).neg).div (hR_deriv s hs) hRpos.ne').congr_deriv ?_
          change (-dy s * R s - (-y s) * ((x s * dx s + y s * dy s) / R s)) / R s ^ 2 = u s * ω s
          rw [show -dy s * R s - (-y s) * ((x s * dx s + y s * dy s) / R s) =
            x s * (y s * dx s - x s * dy s) / R s by field_simp [hRpos.ne']; rw [hsq]; ring]
          dsimp only [u, ω]; rw [hsq]; field_simp [hRpos.ne', hpos.ne']; ring
        exact (((hu_d.mul ((Real.hasDerivAt_cos (θ s)).comp s (hθ_deriv s hs))).add
          (hv_d.mul ((Real.hasDerivAt_sin (θ s)).comp s (hθ_deriv s hs)))).congr_deriv (by
            dsimp only [Function.comp_def]; ring)))
    have hA0 : u 0 * Real.cos (θ 0) + v 0 * Real.sin (θ 0) = 1 := by
      simp [u, v, show R 0 = ξ by simp [R, hx0, hy0, Real.sqrt_sq hξ.le], hx0, hy0, hθ0, hξ.ne']
    intro t ht; have hA1 := (hA_const t (hIcc_sub ht)).trans hA0
    dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_def] at hA1
    have hpos := hr2_pos t (hIcc_sub ht); have hRpos : 0 < R t := Real.sqrt_pos.mpr hpos
    have huv1 : u t ^ 2 + v t ^ 2 = 1 := by
      dsimp only [u, v]
      rw [div_pow, div_pow, neg_sq, ← add_div, Real.sq_sqrt hpos.le, div_self hpos.ne']
    have htrig := Real.sin_sq_add_cos_sq (θ t)
    have hsq0 : (u t - Real.cos (θ t)) ^ 2 + (v t - Real.sin (θ t)) ^ 2 = 0 := by nlinarith
    have hx_eq : x t = R t * Real.cos (θ t) :=
      ((div_eq_iff hRpos.ne').mp (sub_eq_zero.mp (by nlinarith))).trans (mul_comm _ _)
    have hy_eq : -y t = R t * Real.sin (θ t) :=
      ((div_eq_iff hRpos.ne').mp (sub_eq_zero.mp (by nlinarith))).trans (mul_comm _ _)
    ext <;> simp only [Prod.smul_mk, smul_eq_mul, Dynamics.rotPlanarVec_def, zero_mul, sub_zero,
      add_zero]
    · rw [hx_eq]; dsimp only [ρ, R]; field_simp [hξ.ne']
    · rw [hy_eq]; dsimp only [ρ, R]; field_simp [hξ.ne']
  exact ⟨fun t ht ↦ ⟨(hρ_deriv t (hIcc_sub ht)).differentiableAt.hasDerivAt,
    div_pos (Real.sqrt_pos.mpr (hr2_pos t (hIcc_sub ht))) hξ, hθ_deriv t (hIcc_sub ht)⟩,
    fun t ht ↦ (hρ_deriv t (hIcc_sub ht)).continuousAt.continuousWithinAt,
    fun t ht ↦ (hθ_deriv t (hIcc_sub ht)).continuousAt.continuousWithinAt,
    hω_cont.mono hIcc_sub, hρ0, hθ0, hpolar⟩

private lemma tube_nhds_zero_Icc {P : ℝ × ℝ → Prop} {a b : ℝ}
    (hP_open : IsOpen {p : ℝ × ℝ | P p}) (hP0 : ∀ t ∈ Icc a b, P (0, t)) :
    ∀ᶠ lam in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b, P (lam, t) := by
  obtain ⟨U₀, _, hU₀, _, h0U₀, hKV₀, hUV⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc hP_open (by rintro ⟨lam, t⟩ ⟨h0, ht⟩; simp only [mem_singleton_iff] at h0
                              subst h0; exact hP0 t ht : {(0 : ℝ)} ×ˢ Icc a b ⊆ {p : ℝ × ℝ | P p})
  filter_upwards [hU₀.mem_nhds (h0U₀ rfl)] with lam hlam t ht; exact hUV ⟨hlam, hKV₀ ht⟩

/-- **Chicone–Jacobs variation lemma (`\label{VLEMA}`, direct analytic formulation for
`Dynamics.centerPeriodFun`)**: for `(f, g)` analytic on `Ω ⊇ closedBall (0, 0) ξ` (`ξ > 0`) with
a planar center at `(0, 0)` for `λ ∈ J` (`0 ∈ interior J`), `centerPeriodFun` is differentiable
at `0` with the Melnikov derivative formula. -/
theorem chicone_jacobs_variation_lemma_analytic
    {f g : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {J : Set ℝ} {ξ : ℝ} (hΩ : IsOpen Ω)
    (hf : AnalyticOnNhd ℝ f Ω) (hg : AnalyticOnNhd ℝ g Ω) (hξ : 0 < ξ)
    (hΩ_disk : Metric.closedBall ((0 : ℝ), (0 : ℝ)) ξ ⊆ Ω) (hJ : (0 : ℝ) ∈ interior J)
    (hcenter : ∀ lam ∈ J, Dynamics.IsPlanarCenter (perturbedHarmonicVec f g lam) Ω (0, 0) ∧
        (ξ, 0) ∈ Dynamics.periodAnnulus (perturbedHarmonicVec f g lam) Ω (0, 0)) :
    DifferentiableAt ℝ
      (fun lam ↦ Dynamics.centerPeriodFun (perturbedHarmonicVec f g lam) Ω (ξ, 0)) 0 ∧
    deriv (fun lam ↦ Dynamics.centerPeriodFun (perturbedHarmonicVec f g lam) Ω (ξ, 0)) 0 =
      -(1 / ξ ^ 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ξ * Real.cos θ * g (ξ * Real.cos θ, ξ * Real.sin θ) -
          ξ * Real.sin θ * f (ξ * Real.cos θ, ξ * Real.sin θ)) := by
  have hfg0 := eq_zero_of_isPlanarCenter_perturbed hJ hcenter
  obtain ⟨η, _, δ_ax, hδ_ax, h_axis_pos⟩ :=
    linear_bound_on_axis_of_analyticOnNhd hΩ hg hfg0.2 hξ hΩ_disk
  obtain ⟨δ₁, hδ₁, ε, hε, x, y, hx_an, hy_an, hode_xy, hinit_xy, hunp_xy, huniq_xy⟩ :=
    analyticOnNhd_perturbed_flow hΩ hf hg hξ hΩ_disk
  let T_end : ℝ := 2 * Real.pi + ε / 2; let T_hi : ℝ := 2 * Real.pi + 3 * ε / 4
  have hT_lt : T_end < T_hi := by dsimp [T_end, T_hi]; linarith
  let S : Set (ℝ × ℝ) := Ioo (-δ₁) δ₁ ×ˢ Ioo (-ε) (2 * Real.pi + ε)
  have hS_open : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  have h0mem1 : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩
  have h2pi_oo : 2 * Real.pi ∈ Ioo (-ε) (2 * Real.pi + ε) :=
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have h02pi : ((0 : ℝ), 2 * Real.pi) ∈ S := ⟨h0mem1, h2pi_oo⟩
  have hx_cd : ContDiffOn ℝ 2 (Function.uncurry x) S := hx_an.contDiffOn_of_completeSpace
  have hy_cd : ContDiffOn ℝ 2 (Function.uncurry y) S := hy_an.contDiffOn_of_completeSpace
  have hy_at := hy_cd.contDiffAt (hS_open.mem_nhds h02pi)
  have hdy_2pi : fderiv ℝ (Function.uncurry y) (0, 2 * Real.pi) (0, 1) = ξ := by
    rw [(hasDerivAt_time_eq_fderiv_at hy_at).unique (hode_xy 0 h0mem1 (2 * Real.pi) h2pi_oo).2.2,
      zero_mul, add_zero, (hunp_xy (2 * Real.pi) h2pi_oo).1, Real.cos_two_pi, mul_one]
  let L_inv : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun t ↦ ξ * t, invFun := fun t ↦ ξ⁻¹ * t
      left_inv := fun t ↦ by field_simp [hξ.ne']
      right_inv := fun t ↦ by field_simp [hξ.ne']
      map_add' := fun _ _ ↦ by ring, map_smul' := fun _ _ ↦ by simp; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hif₂ : (fderiv ℝ (Function.uncurry y) (0, 2 * Real.pi) ∘SL
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := ⟨L_inv, ContinuousLinearMap.ext fun t ↦ by
    change ξ * t = fderiv ℝ (Function.uncurry y) (0, 2 * Real.pi) (0, t)
    rw [show ((0 : ℝ), t) = t • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul,
      hdy_2pi, mul_comm]⟩
  let T_ret : ℝ → ℝ := hy_at.implicitFunction (by decide) hif₂
  have hT_ret0 : T_ret 0 = 2 * Real.pi := hy_at.implicitFunction_apply_self (by decide) hif₂
  have hT_ret_diff : DifferentiableAt ℝ T_ret 0 :=
    (hy_at.contDiffAt_implicitFunction (by decide) hif₂).differentiableAt (by decide)
  have hT_ret_zero : ∀ᶠ lam in 𝓝 (0 : ℝ), y lam (T_ret lam) = 0 :=
    (hy_at.eventually_apply_implicitFunction (by decide) hif₂).mono fun _ h ↦ by
      simpa [T_ret, (hunp_xy (2 * Real.pi) h2pi_oo).2, Real.sin_two_pi] using h
  have hlim_T : Tendsto T_ret (𝓝 0) (𝓝 (2 * Real.pi)) := hT_ret0 ▸ hT_ret_diff.continuousAt.tendsto
  have hT_ret_Ioo := hlim_T.eventually (isOpen_Ioo.mem_nhds
    ⟨by positivity, by dsimp [T_end]; linarith⟩ : Ioo 0 T_end ∈ 𝓝 (2 * Real.pi))
  have hT_ret_close : ∀ᶠ lam in 𝓝 (0 : ℝ), |T_ret lam - 2 * Real.pi| < Real.pi / 5 :=
    (hlim_T.eventually (Metric.ball_mem_nhds (2 * Real.pi)
      (by positivity : (0 : ℝ) < Real.pi / 5))).mono fun _ h ↦ by
        simpa [Real.dist_eq] using Metric.mem_ball.mp h
  let r2 : ℝ → ℝ → ℝ := fun lam t ↦ x lam t ^ 2 + y lam t ^ 2
  have hr2_0 : ∀ t ∈ Ioo (-ε) (2 * Real.pi + ε), r2 0 t = ξ ^ 2 := fun t ht ↦ by
    dsimp only [r2]; rw [(hunp_xy t ht).1, (hunp_xy t ht).2, mul_pow, mul_pow, ← mul_add,
      Real.cos_sq_add_sin_sq, mul_one]
  have hr2_cont : ContinuousOn (Function.uncurry r2) S := fun p hp ↦
    ((hx_an.continuousOn p hp).pow 2).add ((hy_an.continuousOn p hp).pow 2)
  have hpos_open : IsOpen {p : ℝ × ℝ | p ∈ S ∧ 0 < r2 p.1 p.2} :=
    hr2_cont.isOpen_inter_preimage hS_open isOpen_Ioi
  have hK_sub : Icc (-(ε / 2)) T_hi ⊆ Ioo (-ε) (2 * Real.pi + ε) := fun t ht ↦ by
    dsimp only [T_hi] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hr2_pos_nhds : ∀ᶠ lam in 𝓝 (0 : ℝ), ∀ t ∈ Icc (-(ε / 2)) T_hi, 0 < r2 lam t :=
    (tube_nhds_zero_Icc hpos_open fun t ht ↦ ⟨⟨h0mem1, hK_sub ht⟩,
      by rw [hr2_0 t (hK_sub ht)]; exact sq_pos_of_pos hξ⟩).mono fun _ h t ht ↦ (h t ht).2
  let dx : ℝ → ℝ → ℝ := fun lam t ↦ -y lam t + lam * f (x lam t, y lam t)
  let dy : ℝ → ℝ → ℝ := fun lam t ↦ x lam t + lam * g (x lam t, y lam t)
  let ω : ℝ → ℝ → ℝ := fun lam s ↦ -((x lam s * dy lam s - y lam s * dx lam s) / r2 lam s)
  let ρ : ℝ → ℝ → ℝ := fun lam t ↦ Real.sqrt (r2 lam t) / ξ
  let θ : ℝ → ℝ → ℝ := fun lam t ↦ ∫ s in (0 : ℝ)..t, ω lam s
  have hω_cont : ContinuousOn (Function.uncurry ω) (S ∩ {p | 0 < r2 p.1 p.2}) :=
    let hxy := hx_an.continuousOn.prodMk hy_an.continuousOn
    let hdx := hy_an.continuousOn.neg.add
      (continuousOn_fst.mul (hf.continuousOn.comp hxy fun p hp ↦ (hode_xy p.1 hp.1 p.2 hp.2).1))
    let hdy := hx_an.continuousOn.add
      (continuousOn_fst.mul (hg.continuousOn.comp hxy fun p hp ↦ (hode_xy p.1 hp.1 p.2 hp.2).1))
    ContinuousOn.neg (((((hx_an.continuousOn.mul hdy).sub (hy_an.continuousOn.mul hdx)).mono
      inter_subset_left).div (hr2_cont.mono inter_subset_left)) fun _ hp ↦ hp.2.ne')
  have hω_close_nhds : ∀ᶠ lam in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 T_end, |ω lam t - (-1)| < 1 / 4 := by
    refine (tube_nhds_zero_Icc
      (hω_cont.isOpen_inter_preimage hpos_open (isOpen_Ioo (a := (-5 / 4 : ℝ)) (b := -3 / 4)))
      fun t ht ↦ ?_).mono fun lam h t ht ↦ by
        have hm := (h t ht).2
        simp only [mem_preimage, Function.uncurry_apply_pair, mem_Ioo] at hm
        rw [abs_lt]; constructor <;> linarith [hm.1, hm.2]
    have ht_oo := hK_sub ⟨by linarith [ht.1], ht.2.trans hT_lt.le⟩
    have hpos0 : 0 < x 0 t ^ 2 + y 0 t ^ 2 := by
      change 0 < r2 0 t; rw [hr2_0 t ht_oo]; exact sq_pos_of_pos hξ
    refine ⟨⟨⟨h0mem1, ht_oo⟩, hpos0⟩, ?_⟩
    change ω 0 t ∈ Ioo (-5 / 4 : ℝ) (-3 / 4)
    rw [show ω 0 t = -1 by
      dsimp only [ω, dx, dy, r2]; simp only [zero_mul, add_zero]; field_simp [hpos0.ne']; ring]
    constructor <;> norm_num
  have hρ_bound_nhds : ∀ᶠ lam in 𝓝 (0 : ℝ), ρ lam (T_ret lam) < 1 + η := by
    have hρ_un : ContinuousAt (Function.uncurry ρ) (0, 2 * Real.pi) :=
      (hr2_cont.sqrt.div_const ξ).continuousAt (hS_open.mem_nhds h02pi)
    rw [← hT_ret0] at hρ_un
    have h0_lt : (Function.uncurry ρ ∘ fun lam : ℝ ↦ (lam, T_ret lam)) 0 < 1 + η := by
      change Real.sqrt (r2 0 (T_ret 0)) / ξ < 1 + η
      rw [hT_ret0, hr2_0 (2 * Real.pi) h2pi_oo, Real.sqrt_sq hξ.le, div_self hξ.ne']; linarith
    exact (hρ_un.comp (f := fun lam : ℝ ↦ (lam, T_ret lam))
      (continuousAt_id.prodMk hT_ret_diff.continuousAt)).tendsto.eventually (Iio_mem_nhds h0_lt)
  have hall_nhds : ∀ᶠ lam in 𝓝 (0 : ℝ),
      lam ∈ Ioo (-δ₁) δ₁ ∧ lam ∈ Ioo (-δ_ax) δ_ax ∧ lam ∈ J ∧
      y lam (T_ret lam) = 0 ∧ T_ret lam ∈ Ioo 0 T_end ∧
      |T_ret lam - 2 * Real.pi| < Real.pi / 5 ∧
      (∀ t ∈ Icc (-(ε / 2)) T_hi, 0 < r2 lam t) ∧
      (∀ t ∈ Icc 0 T_end, |ω lam t - (-1)| < 1 / 4) ∧
      ρ lam (T_ret lam) < 1 + η := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ₁) hδ₁,
      Ioo_mem_nhds (neg_lt_zero.mpr hδ_ax) hδ_ax, mem_interior_iff_mem_nhds.mp hJ,
      hT_ret_zero, hT_ret_Ioo, hT_ret_close, hr2_pos_nhds, hω_close_nhds,
      hρ_bound_nhds] with lam h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨δ_star, hδ_star, hmem_ball⟩ := Metric.eventually_nhds_iff.mp hall_nhds
  have hmem_all : ∀ lam ∈ Ioo (-δ_star) δ_star,
      lam ∈ Ioo (-δ₁) δ₁ ∧ lam ∈ Ioo (-δ_ax) δ_ax ∧ lam ∈ J ∧
      y lam (T_ret lam) = 0 ∧ T_ret lam ∈ Ioo 0 T_end ∧
      |T_ret lam - 2 * Real.pi| < Real.pi / 5 ∧
      (∀ t ∈ Icc (-(ε / 2)) T_hi, 0 < r2 lam t) ∧
      (∀ t ∈ Icc 0 T_end, |ω lam t - (-1)| < 1 / 4) ∧
      ρ lam (T_ret lam) < 1 + η :=
    fun _ hlam ↦ hmem_ball (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hlam)
  have hret_spec : ∀ lam ∈ Ioo (-δ_star) δ_star,
      Dynamics.centerPeriodFun (perturbedHarmonicVec f g lam) Ω (ξ, 0) = T_ret lam ∧
      x lam (T_ret lam) = ξ ∧ y lam (T_ret lam) = 0 := by
    intro lam hlam
    obtain ⟨hlam1, hlam_ax, hlamJ, hy_zero, hT_mem, hT_close, hr2_lam, hω_cl, hρ_lt⟩ :=
      hmem_all lam hlam
    have hx_c : ContinuousOn (x lam) (Ioo (-(ε / 2)) T_hi) := fun t ht ↦
      (hode_xy lam hlam1 t (hK_sub ⟨ht.1.le, ht.2.le⟩)).2.1.continuousAt.continuousWithinAt
    have hy_c : ContinuousOn (y lam) (Ioo (-(ε / 2)) T_hi) := fun t ht ↦
      (hode_xy lam hlam1 t (hK_sub ⟨ht.1.le, ht.2.le⟩)).2.2.continuousAt.continuousWithinAt
    have hxy_m : ∀ t ∈ Ioo (-(ε / 2)) T_hi, (x lam t, y lam t) ∈ Ω := fun t ht ↦
      (hode_xy lam hlam1 t (hK_sub ⟨ht.1.le, ht.2.le⟩)).1
    obtain ⟨hpol_d, hρ_cont, hθ_cont, hω_Icc, hρ0, hθ0, hpolar⟩ := polar_coord_of_planar_ode hξ
      (half_pos hε) (by positivity) hT_lt (hinit_xy lam hlam1).1 (hinit_xy lam hlam1).2
      (hy_c.neg.add (continuousOn_const.mul (hf.continuousOn.comp (hx_c.prodMk hy_c) hxy_m)))
      (hx_c.add (continuousOn_const.mul (hg.continuousOn.comp (hx_c.prodMk hy_c) hxy_m)))
      (fun t ht ↦ (hode_xy lam hlam1 t (hK_sub ⟨ht.1.le, ht.2.le⟩)).2.1)
      (fun t ht ↦ (hode_xy lam hlam1 t (hK_sub ⟨ht.1.le, ht.2.le⟩)).2.2)
      (fun t ht ↦ hr2_lam t ⟨ht.1.le, ht.2.le⟩)
    have hT_Icc : T_ret lam ∈ Icc 0 T_end := ⟨hT_mem.1.le, hT_mem.2.le⟩
    have hθ_ret_eq : θ lam (T_ret lam) = -2 * Real.pi := by
      have hsin0 : Real.sin (θ lam (T_ret lam)) = 0 := by
        have hp := congrArg Prod.snd (hpolar (T_ret lam) hT_Icc)
        change -y lam (T_ret lam) =
          (ρ lam (T_ret lam) • Dynamics.rotPlanarVec (ξ, 0) (θ lam (T_ret lam))).2 at hp
        simp only [hy_zero, neg_zero, Prod.smul_mk, smul_eq_mul, Dynamics.rotPlanarVec_def,
          zero_mul, add_zero] at hp
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hp.symm).resolve_left
          (hpol_d (T_ret lam) hT_Icc).2.1.ne')).resolve_left hξ.ne'
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
      have hdiff : θ lam (T_ret lam) + T_ret lam =
        ∫ s in (0 : ℝ)..(T_ret lam), (ω lam s - (-1)) := by
        have hω_int : IntervalIntegrable (ω lam) MeasureTheory.volume 0 (T_ret lam) :=
          (hω_Icc.mono (uIcc_subset_Icc ⟨le_rfl, (by positivity : 0 ≤ T_end)⟩
            hT_Icc)).intervalIntegrable
        dsimp only [θ]
        rw [intervalIntegral.integral_sub hω_int intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]; ring
      have hbd : |θ lam (T_ret lam) + T_ret lam| ≤ (1 / 4 : ℝ) * T_ret lam :=
        (hdiff ▸ Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
          by rw [uIoc_of_le hT_mem.1.le] at hs; exact (hω_cl s ⟨hs.1.le, hs.2.trans hT_Icc.2⟩).le
        ).trans_eq (by rw [sub_zero, abs_of_pos hT_mem.1])
      have htot : |θ lam (T_ret lam) - (-2 * Real.pi)| < Real.pi := by
        have htri := abs_sub (θ lam (T_ret lam) + T_ret lam) (T_ret lam - 2 * Real.pi)
        rw [show (θ lam (T_ret lam) + T_ret lam) - (T_ret lam - 2 * Real.pi) =
          θ lam (T_ret lam) - (-2 * Real.pi) by ring] at htri
        linarith [(abs_lt.mp hT_close).2, Real.pi_pos]
      rw [← hk] at htot
      have hk1 : |((k + 2 : ℤ) : ℝ)| < 1 := lt_of_mul_lt_mul_right (by
        rw [← abs_of_pos Real.pi_pos, ← abs_mul, one_mul, abs_of_pos Real.pi_pos]
        convert htot using 2; push_cast; ring) Real.pi_pos.le
      have : (-1 : ℤ) < k + 2 ∧ k + 2 < 1 :=
        ⟨by exact_mod_cast (abs_lt.mp hk1).1, by exact_mod_cast (abs_lt.mp hk1).2⟩
      rw [← hk, show k = -2 by omega]; push_cast; ring
    have hq_ne : ((ξ, (0 : ℝ)) ≠ (0, 0)) := by simp [hξ.ne']
    obtain ⟨γ_orig, hγ_orig, hγ_per⟩ :=
      Dynamics.definesPeriodicOrbitSurrounding_of_mem_periodAnnulus (hcenter lam hlamJ).2 hq_ne
    let U_flip : Set (ℝ × ℝ) := Dynamics.planarFlipY ⁻¹' Ω
    let Y : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.2 + lam * f (q.1, -q.2), -q.1 - lam * g (q.1, -q.2))
    let γ : ℝ → ℝ × ℝ := Dynamics.planarFlipY ∘ γ_orig
    have hflip : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (q.1, -q.2)) U_flip :=
      (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn
    have hY_cd : ContDiffOn ℝ 1 Y U_flip :=
      (contDiffOn_snd.add (contDiffOn_const.mul (hf.contDiffOn_of_completeSpace.comp hflip
        fun _ h ↦ h))).prodMk (contDiffOn_fst.neg.sub (contDiffOn_const.mul
          (hg.contDiffOn_of_completeSpace.comp hflip fun _ h ↦ h)))
    have hγ_curve : Dynamics.IsPlanarIntegralCurveIn Y U_flip (ξ, 0) γ :=
      ⟨by simp [γ, hγ_orig.1], fun t ↦ by simpa [γ, U_flip] using hγ_orig.2.1 t, fun t ↦ by
        have hd := hγ_orig.2.2 t
        exact (hasDerivAt_prodMk ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd)
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).neg)).congr_deriv
          (by ext <;> [simp [Y, γ, perturbedHarmonicVec_apply, Dynamics.planarFlipY_apply];
            (simp [Y, γ, perturbedHarmonicVec_apply, Dynamics.planarFlipY_apply]; ring)])⟩
    obtain ⟨hT_eq, hρ_one⟩ := Dynamics.polar_first_return_eq_one hq_ne
      (hΩ.preimage (continuous_fst.prodMk continuous_snd.neg)) hY_cd hγ_curve
      (fun t h ↦ hγ_per.ne_center t (by simpa [γ,
        Dynamics.isLinearInvolution_planarFlipY.apply_apply] using congrArg Dynamics.planarFlipY h))
      (hγ_per.orbitMinimalPeriod_pos hγ_orig.continuous)
      ((hγ_per.periodic_orbitMinimalPeriod hγ_orig.continuous).comp Dynamics.planarFlipY)
      (fun T hT hper ↦ Dynamics.orbitMinimalPeriod_le_of_periodic hT fun t ↦ by
        have h := congrArg Dynamics.planarFlipY (hper t)
        simpa [γ, Dynamics.isLinearInvolution_planarFlipY.apply_apply] using h)
      hT_mem hρ_cont (fun t ht ↦ (hpol_d t ht).1) hρ0 (fun t ht ↦ (hpol_d t ht).2.1)
      hθ_cont (fun t ht ↦ (hpol_d t ht).2.2.differentiableAt.hasDerivAt) hθ0
      (fun t ht ↦ by
        rw [(hpol_d t ht).2.2.deriv]
        change ω lam t < 0
        linarith [(abs_lt.mp (hω_cl t ht)).2])
      hθ_ret_eq (fun c hc0 hc_le ↦ by
        have hax := h_axis_pos lam hlam_ax c ⟨hc0, hc_le.trans (max_le (by linarith) hρ_lt.le)⟩
        simp only [Prod.smul_mk, smul_eq_mul, mul_zero, sub_zero, zero_mul, neg_zero, Y]
        nlinarith [mul_pos hc0 hξ])
      (fun t ht ↦ (congrArg Dynamics.planarFlipY (huniq_xy lam hlam1 γ_orig hγ_orig t
        ⟨ht.1, lt_of_le_of_lt ht.2 (by dsimp [T_end]; linarith)⟩)).trans (hpolar t ht))
    have hX_cd : ContDiffOn ℝ 1 (perturbedHarmonicVec f g lam) Ω :=
      (contDiffOn_snd.neg.add (contDiffOn_const.mul hf.contDiffOn_of_completeSpace)).prodMk
        (contDiffOn_fst.add (contDiffOn_const.mul hg.contDiffOn_of_completeSpace))
    have hx_ret : x lam (T_ret lam) = ξ := by
      have hp := congrArg Prod.fst (hpolar (T_ret lam) hT_Icc)
      change x lam (T_ret lam) =
        (ρ lam (T_ret lam) • Dynamics.rotPlanarVec (ξ, 0) (θ lam (T_ret lam))).1 at hp
      rw [show ρ lam (T_ret lam) = 1 from hρ_one, hθ_ret_eq, Dynamics.rotPlanarVec_neg_two_pi,
        one_smul] at hp; exact hp
    exact ⟨by rw [Dynamics.centerPeriodFun_eq_orbitMinimalPeriod hΩ hX_cd hγ_orig, hT_eq],
      hx_ret, hy_zero⟩
  have hev_per :
      (fun lam ↦ Dynamics.centerPeriodFun (perturbedHarmonicVec f g lam) Ω (ξ, 0)) =ᶠ[𝓝 0] T_ret :=
    Filter.Eventually.mono (Ioo_mem_nhds (neg_lt_zero.mpr hδ_star) hδ_star)
      fun lam hlam ↦ (hret_spec lam hlam).1
  refine ⟨hT_ret_diff.congr_of_eventuallyEq hev_per, ?_⟩; rw [hev_per.deriv_eq]
  exact chicone_jacobs_variation_period_deriv_on hδ_star hε (by linarith) hξ.ne' hΩ
    hf.contDiffOn_of_completeSpace hg.contDiffOn_of_completeSpace
    (fun t _ ↦ hΩ_disk (circle_mem_closedBall hξ t))
    (hx_cd.mono fun p hp ↦ ⟨(hmem_all p.1 hp.1).1, hp.2⟩)
    (hy_cd.mono fun p hp ↦ ⟨(hmem_all p.1 hp.1).1, hp.2⟩) hT_ret_diff hT_ret0
    (fun lam hlam t ht ↦
      ⟨(hode_xy lam (hmem_all lam hlam).1 t ht).2.1, (hode_xy lam (hmem_all lam hlam).1 t ht).2.2⟩)
    (fun lam hlam ↦ hinit_xy lam (hmem_all lam hlam).1)
    (fun lam hlam ↦ ⟨(hret_spec lam hlam).2.1, (hret_spec lam hlam).2.2⟩)

/-- **Chicone–Jacobs variation lemma (`\label{VLEMA}`, direct analytic zero-derivative
equivalence)**: `centerPeriodFun` has zero derivative at `λ = 0` iff the Melnikov integral
vanishes. -/
theorem chicone_jacobs_variation_lemma_analytic_iff
    {f g : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {J : Set ℝ} {ξ : ℝ} (hΩ : IsOpen Ω)
    (hf : AnalyticOnNhd ℝ f Ω) (hg : AnalyticOnNhd ℝ g Ω) (hξ : 0 < ξ)
    (hΩ_disk : Metric.closedBall ((0 : ℝ), (0 : ℝ)) ξ ⊆ Ω) (hJ : (0 : ℝ) ∈ interior J)
    (hcenter : ∀ lam ∈ J, Dynamics.IsPlanarCenter (perturbedHarmonicVec f g lam) Ω (0, 0) ∧
        (ξ, 0) ∈ Dynamics.periodAnnulus (perturbedHarmonicVec f g lam) Ω (0, 0)) :
    deriv (fun lam ↦ Dynamics.centerPeriodFun (perturbedHarmonicVec f g lam) Ω (ξ, 0)) 0 = 0 ↔
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (ξ * Real.cos θ * g (ξ * Real.cos θ, ξ * Real.sin θ) -
        ξ * Real.sin θ * f (ξ * Real.cos θ, ξ * Real.sin θ)) = 0 := by
  rw [(chicone_jacobs_variation_lemma_analytic hΩ hf hg hξ hΩ_disk hJ hcenter).2]; simp [hξ.ne']

end Papers.arxiv_2210_10245
