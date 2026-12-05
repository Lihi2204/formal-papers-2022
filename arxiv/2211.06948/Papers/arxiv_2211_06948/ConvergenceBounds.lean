module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "On the convergence of the
   continuous version of the Moudafi's viscosity approximation method", arXiv:2211.06948,
   https://arxiv.org/abs/2211.06948. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2211_06948.Existence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Uniform Bounds, Velocity Estimate, and Residual Bound for `(CDS)` Trajectories

This module formalizes Steps 2 and 3 of Theorem 3.1 and the residual estimate
 /  from Ramzi May, *On the convergence of the continuous version of
the Moudafi's viscosity approximation method* (`arXiv:2211.06948`, staged source `main.tex` dated
September 27, 2023), proved under standard Lean axioms:

1. **Step 2** (`norm_cdsTrajectory_sub_viscosityVPSol_le`,
   `exists_bound_cdsTrajectory_and_images`): uniform boundedness of `‖x(t) - q*‖` and of
   `‖f(x(t))‖ + ‖T(x(t))‖` on `[0, ∞)`.
2. **Step 3**
   (`norm_derivWithin_cdsTrajectory_le`, `tendsto_derivWithin_cdsTrajectory_zero`): velocity
   estimate and asymptotic vanishing `x'(t) → 0` under `(C'_2)` and `(C'_5)`.
3. **Residual inequality** (`norm_cdsTrajectory_sub_apply_le`):
   pointwise bound `‖x(t) - T(x(t))‖ ≤ M θ(t) + ‖x'(t)‖` along any `(CDS)` trajectory.

## Main declarations

- `Papers.arxiv_2211_06948.norm_cdsTrajectory_sub_viscosityVPSol_le`,
  `Papers.arxiv_2211_06948.exists_bound_cdsTrajectory_and_images`.
- `Papers.arxiv_2211_06948.norm_derivWithin_cdsTrajectory_le`,
  `Papers.arxiv_2211_06948.tendsto_derivWithin_cdsTrajectory_zero`.
- `Papers.arxiv_2211_06948.norm_cdsTrajectory_sub_apply_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2211.06948`, September 27, 2023):

-  (Section 3, Theorem 3.1, Step 2): `norm_cdsTrajectory_sub_viscosityVPSol_le`,
  `exists_bound_cdsTrajectory_and_images`.
- , , ,  (Section 3, Theorem 3.1, Step 3):
  `norm_derivWithin_cdsTrajectory_le`, `tendsto_derivWithin_cdsTrajectory_zero`.
- ,  (Section 3, Step 4 and Section 4, Remark 4.1):
  `norm_cdsTrajectory_sub_apply_le`.
-/

public section

namespace Papers.arxiv_2211_06948

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Step 2: Boundedness of `(CDS)` trajectories -/

section Step2Boundedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma contDiffOn_norm_sq {g : ℝ → H} (hg : ContDiffOn ℝ 1 g (Ici 0)) :
    ContDiffOn ℝ 1 (fun s ↦ ‖g s‖ ^ 2) (Ici 0) :=
  hg.norm_sq ℝ

private lemma contDiffOn_one_absolutelyContinuousOnInterval {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici 0)) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    AbsolutelyContinuousOnInterval g 0 T₀ := by
  have hcont_d : ContinuousOn (derivWithin g (Ici 0)) (Icc 0 T₀) :=
    (hg.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono Icc_subset_Ici_self
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d
  have hlip : LipschitzOnWith ⟨max C 0, by positivity⟩ g (Icc 0 T₀) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_Icc 0 T₀).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ ((hg.differentiableOn one_ne_zero z (Icc_subset_Ici_self hz)
        ).hasDerivWithinAt).mono Icc_subset_Ici_self)
      (fun z hz ↦ (hC z hz).trans (le_max_left C 0)) hy hx
  rw [← uIcc_of_le hT₀] at hlip
  exact hlip.absolutelyContinuousOnInterval

omit [CompleteSpace H] in
private lemma hasDerivAt_norm_sq_of_hasDerivAt {g : ℝ → H} {g' : H} {t : ℝ}
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ ‖g s‖ ^ 2) (2 * ⟪g', g t⟫) t := by
  simpa [real_inner_comm] using hg.norm_sq

private lemma cdsTrajectory_sub_vp_deriv_ineq {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α)
    (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    {θ : ℝ → ℝ} (hθ_mem : ∀ t ∈ Ici (0 : ℝ), θ t ∈ Icc (0 : ℝ) 1)
    {x₀ : H} {x : ℝ → H} (hx : IsCDSTrajectory C f T θ x₀ x)
    {q : H} (hq : IsViscosityVPSol C f T q) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    2 * ⟪derivWithin x (Ici 0) t, x t - q⟫ ≤
      -2 * (1 - α) * θ t * ‖x t - q‖ ^ 2 + 2 * θ t * ⟪f q - q, x t - q⟫ := by
  have hxt_mem : x t ∈ C := hx.mem_set ht
  have hqt_mem : q ∈ C := hq.mem_set
  have hTq : T q = q := hq.fixedPt
  have hθ₀ : 0 ≤ θ t := (hθ_mem t ht).1
  have hθ₁ : θ t ≤ 1 := (hθ_mem t ht).2
  let g := viscRhs C f T θ
  have hg_xt : g t (x t) = θ t • f (x t) + (1 - θ t) • T (x t) :=
    viscRhs_eq_of_mem f T θ t hxt_mem
  have hg_q : g t q - q = θ t • (f q - q) := by
    dsimp only [g]
    rw [viscRhs_eq_of_mem f T θ t hqt_mem, hTq]
    calc θ t • f q + (1 - θ t) • q - q
        = θ t • f q + (q - θ t • q) - q := by rw [sub_smul, one_smul]
      _ = θ t • f q - θ t • q := by abel
      _ = θ t • (f q - q) := (smul_sub (θ t) (f q) q).symm
  have hdx : derivWithin x (Ici 0) t = -(x t - q) + (g t q - q) + (g t (x t) - g t q) := by
    have h1 : derivWithin x (Ici 0) t + x t = g t (x t) := by
      rw [hg_xt]
      exact hx.derivWithin_add_eq ht
    calc derivWithin x (Ici 0) t = (derivWithin x (Ici 0) t + x t) - x t := by abel
      _ = g t (x t) - x t := by rw [h1]
      _ = -(x t - q) + (g t q - q) + (g t (x t) - g t q) := by abel
  have hinner_split : 2 * ⟪derivWithin x (Ici 0) t, x t - q⟫ =
      -2 * ‖x t - q‖ ^ 2 + 2 * θ t * ⟪f q - q, x t - q⟫ +
        2 * ⟪g t (x t) - g t q, x t - q⟫ := by
    rw [hdx, inner_add_left, inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq,
      hg_q, inner_smul_left, RCLike.conj_to_real]
    ring
  have hlip_g : ⟪g t (x t) - g t q, x t - q⟫ ≤ (1 - (1 - α) * θ t) * ‖x t - q‖ ^ 2 := by
    calc ⟪g t (x t) - g t q, x t - q⟫
        ≤ ‖g t (x t) - g t q‖ * ‖x t - q‖ := real_inner_le_norm _ _
      _ ≤ ((1 - (1 - α) * θ t) * ‖x t - q‖) * ‖x t - q‖ :=
        mul_le_mul_of_nonneg_right
          (norm_viscRhs_sub_le hC_ne hC_closed hC_conv hα₀ hf_lip hT_lip hθ₀ hθ₁ (x t) q)
          (norm_nonneg _)
      _ = (1 - (1 - α) * θ t) * ‖x t - q‖ ^ 2 := by ring
  rw [hinner_split]
  linarith

private lemma integral_exp_mul_theta_eq {θ : ℝ → ℝ} {γ t : ℝ} (hγ : γ ≠ 0)
    (hθ_cont : ContinuousOn θ (Ici 0)) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp (γ * ∫ τ in (0 : ℝ)..s, θ τ) * θ s =
      (Real.exp (γ * ∫ τ in (0 : ℝ)..t, θ τ) - 1) / γ := by
  let Θ : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, θ τ
  let F : ℝ → ℝ := fun s ↦ Real.exp (γ * Θ s) / γ
  have hF_cont : ContinuousOn F (Icc 0 t) :=
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul ((continuousOn_integral_zero_Ici hθ_cont).mono Icc_subset_Ici_self))
      ).div_const γ
  have hF_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt F (Real.exp (γ * Θ s) * θ s) s := by
    intro s hs
    have hii : IntervalIntegrable θ volume 0 s :=
      (hθ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1.le
    have hsub : Ioo (0 : ℝ) t ⊆ Ici 0 := fun _ hx ↦ hx.1.le
    have hΘ_d : HasDerivAt Θ (θ s) s :=
      (intervalIntegral.integral_hasStrictDerivAt_right hii
        ((hθ_cont.mono hsub).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (((hθ_cont.mono hsub) s hs).continuousAt (isOpen_Ioo.mem_nhds hs))).hasDerivAt
    have hexp_d : HasDerivAt (fun r ↦ Real.exp (γ * Θ r)) (Real.exp (γ * Θ s) * (γ * θ s)) s :=
      HasDerivAt.exp (hΘ_d.const_mul γ)
    refine (hexp_d.div_const γ).congr_deriv ?_
    dsimp only [Θ]
    field_simp [hγ]
  have hf_int : IntervalIntegrable (fun s ↦ Real.exp (γ * Θ s) * θ s) volume 0 t := by
    have hcont : ContinuousOn (fun s ↦ Real.exp (γ * Θ s) * θ s) (Icc 0 t) :=
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul ((continuousOn_integral_zero_Ici hθ_cont).mono Icc_subset_Ici_self))
        ).mul (hθ_cont.mono Icc_subset_Ici_self)
    exact hcont.intervalIntegrable_of_Icc ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont hF_deriv hf_int]
  simp only [F, Θ, intervalIntegral.integral_same, mul_zero, Real.exp_zero]
  field_simp [hγ]

/-- **Step 2 of Theorem 3.1**: every trajectory `x` of `(CDS)` is uniformly
bounded on `[0, ∞)` by `max ‖x₀ - q*‖ (‖f q* - q*‖ / (1 - α))`, where
`q* = viscosityVPSol C f T`. -/
theorem norm_cdsTrajectory_sub_viscosityVPSol_le {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix_ne : (fixedPointsOn C T).Nonempty)
    {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Ici 0))
    (hθ_mem : ∀ t ∈ Ici (0 : ℝ), θ t ∈ Icc (0 : ℝ) 1)
    {x₀ : H} {x : ℝ → H} (hx : IsCDSTrajectory C f T θ x₀ x)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    ‖x t - viscosityVPSol C f T‖ ≤
      max ‖x₀ - viscosityVPSol C f T‖
        (‖f (viscosityVPSol C f T) - viscosityVPSol C f T‖ / (1 - α)) := by
  let q := viscosityVPSol C f T
  have hq : IsViscosityVPSol C f T q :=
    isViscosityVPSol_viscosityVPSol hC_closed hC_conv hα₀ hα₁ hf_lip hT_lip hFix_ne
  let γ : ℝ := 1 - α
  have hγ : 0 < γ := sub_pos.mpr hα₁
  let u : ℝ → ℝ := fun s ↦ ‖x s - q‖ ^ 2
  let v : ℝ → ℝ := fun s ↦ γ * θ s
  let w : ℝ → ℝ := fun s ↦ ‖f q - q‖ * θ s
  have hu_c1 : ContDiffOn ℝ 1 u (Ici 0) :=
    contDiffOn_norm_sq (hx.contDiffOn.sub contDiffOn_const)
  have hu_ac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval u a b := fun a b ha hab ↦
    (contDiffOn_one_absolutelyContinuousOnInterval hu_c1 (le_trans ha hab)).mono
      (by rw [uIcc_of_le hab, uIcc_of_le (le_trans ha hab)]; exact Icc_subset_Icc_left ha)
  have hderiv : ∀ᵐ s ∂volume.restrict (Ici 0),
      HasDerivAt u (deriv u s) s ∧ deriv u s + 2 * v s * u s ≤ 2 * w s * Real.sqrt (u s) := by
    have hae_pos : ∀ᵐ s ∂volume.restrict (Ici 0), s ∈ Ioi (0 : ℝ) := by
      rw [ae_restrict_iff' measurableSet_Ici, ae_iff]
      refine measure_mono_null (fun s hs ↦ ?_) (measure_singleton (0 : ℝ))
      push Not at hs
      exact mem_singleton_iff.mpr (le_antisymm (not_lt.mp hs.2) hs.1)
    filter_upwards [hae_pos] with s hs
    have hd : HasDerivAt u (2 * ⟪derivWithin x (Ici 0) s, x s - q⟫) s :=
      hasDerivAt_norm_sq_of_hasDerivAt ((hx.hasDerivAt hs).sub_const q)
    refine ⟨hd.deriv ▸ hd, ?_⟩
    rw [hd.deriv]
    have hstep := cdsTrajectory_sub_vp_deriv_ineq hC_ne hC_closed hC_conv hα₀ hf_lip hT_lip
      hθ_mem hx hq hs.le
    have hcs : ⟪f q - q, x s - q⟫ ≤ ‖f q - q‖ * Real.sqrt (u s) := by
      have hsqrt : Real.sqrt (u s) = ‖x s - q‖ := Real.sqrt_sq (norm_nonneg _)
      rw [hsqrt]
      exact real_inner_le_norm _ _
    have hθ₀ : 0 ≤ θ s := (hθ_mem s hs.le).1
    dsimp only [u, v, w, γ]
    nlinarith
  have hgron := sqrt_le_exp_neg_integral_of_ae_deriv_le (v := v) (w := w) hu_ac
    (continuousOn_const.mul hθ_cont) (continuousOn_const.mul hθ_cont)
    (fun _ _ ↦ sq_nonneg _) (fun s hs ↦ mul_nonneg hγ.le (hθ_mem s hs).1)
    (fun s hs ↦ mul_nonneg (norm_nonneg _) (hθ_mem s hs).1)
    (hderiv.mono fun _ h ↦ h.2) ht
  have hsqrt_t : Real.sqrt (u t) = ‖x t - q‖ := Real.sqrt_sq (norm_nonneg _)
  have hsqrt_0 : Real.sqrt (u 0) = ‖x₀ - q‖ := by
    dsimp only [u]
    rw [hx.initial, Real.sqrt_sq (norm_nonneg _)]
  let Θ : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, θ τ
  have hv_int : ∀ r : ℝ, ∫ τ in (0 : ℝ)..r, v τ = γ * Θ r := fun r ↦ by
    dsimp only [v, Θ]
    exact intervalIntegral.integral_const_mul γ θ
  have hint_w : ∫ s in (0 : ℝ)..t, Real.exp (∫ τ in (0 : ℝ)..s, v τ) * w s =
      ‖f q - q‖ * ((Real.exp (γ * Θ t) - 1) / γ) := by
    have heq : (fun s ↦ Real.exp (∫ τ in (0 : ℝ)..s, v τ) * w s) =
        fun s ↦ ‖f q - q‖ * (Real.exp (γ * Θ s) * θ s) := by
      ext s
      rw [hv_int s]
      dsimp only [w]
      ring
    rw [heq, intervalIntegral.integral_const_mul, integral_exp_mul_theta_eq hγ.ne' hθ_cont ht]
  rw [hsqrt_t, hsqrt_0, hv_int t, hint_w] at hgron
  have hΘ_nonneg : 0 ≤ Θ t :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ (hθ_mem s hs.1).1
  have hexp_le : Real.exp (-(γ * Θ t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ.le hΘ_nonneg))
  have hexp_nonneg : 0 ≤ Real.exp (-(γ * Θ t)) := Real.exp_nonneg _
  have hcancel : Real.exp (-(γ * Θ t)) * (Real.exp (γ * Θ t) - 1) =
      1 - Real.exp (-(γ * Θ t)) := by
    have h1 : Real.exp (-(γ * Θ t)) * Real.exp (γ * Θ t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  let M₀ := max ‖x₀ - q‖ (‖f q - q‖ / γ)
  have hM₀_1 : ‖x₀ - q‖ ≤ M₀ := le_max_left _ _
  have hM₀_2 : ‖f q - q‖ / γ ≤ M₀ := le_max_right _ _
  calc ‖x t - q‖
      ≤ Real.exp (-(γ * Θ t)) * ‖x₀ - q‖ +
          Real.exp (-(γ * Θ t)) * (‖f q - q‖ * ((Real.exp (γ * Θ t) - 1) / γ)) := hgron
    _ = Real.exp (-(γ * Θ t)) * ‖x₀ - q‖ +
          (1 - Real.exp (-(γ * Θ t))) * (‖f q - q‖ / γ) := by
        have h2 : Real.exp (-(γ * Θ t)) * (‖f q - q‖ * ((Real.exp (γ * Θ t) - 1) / γ)) =
            (Real.exp (-(γ * Θ t)) * (Real.exp (γ * Θ t) - 1)) * (‖f q - q‖ / γ) := by ring
        rw [h2, hcancel]
    _ ≤ Real.exp (-(γ * Θ t)) * M₀ + (1 - Real.exp (-(γ * Θ t))) * M₀ := by
        gcongr
    _ = M₀ := by ring

/-- Uniform bound on `‖f(x(t))‖ + ‖T(x(t))‖` along any `(CDS)` trajectory `x`. -/
theorem exists_bound_cdsTrajectory_and_images {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix_ne : (fixedPointsOn C T).Nonempty)
    {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Ici 0))
    (hθ_mem : ∀ t ∈ Ici (0 : ℝ), θ t ∈ Icc (0 : ℝ) 1)
    {x₀ : H} {x : ℝ → H} (hx : IsCDSTrajectory C f T θ x₀ x) :
    ∃ M > (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), ‖f (x t)‖ + ‖T (x t)‖ ≤ M := by
  let q := viscosityVPSol C f T
  have hq : IsViscosityVPSol C f T q :=
    isViscosityVPSol_viscosityVPSol hC_closed hC_conv hα₀ hα₁ hf_lip hT_lip hFix_ne
  let R := max ‖x₀ - q‖ (‖f q - q‖ / (1 - α))
  let M := (α + 1) * R + ‖f q‖ + ‖T q‖ + 1
  refine ⟨M, ?_, fun t ht ↦ ?_⟩
  · have hR : 0 ≤ R := le_trans (norm_nonneg _) (le_max_left _ _)
    dsimp only [M]
    positivity
  · have hxt_q : ‖x t - q‖ ≤ R :=
      norm_cdsTrajectory_sub_viscosityVPSol_le hC_ne hC_closed hC_conv hα₀ hα₁ hf_lip hT_lip
        hFix_ne hθ_cont hθ_mem hx ht
    have hfx : ‖f (x t)‖ ≤ α * R + ‖f q‖ := by
      have hlip := hf_lip (x t) (hx.mem_set ht) q hq.mem_set
      have htri := norm_le_norm_sub_add (f (x t)) (f q)
      have hmul : α * ‖x t - q‖ ≤ α * R := mul_le_mul_of_nonneg_left hxt_q hα₀
      linarith
    have hTx : ‖T (x t)‖ ≤ R + ‖T q‖ := by
      calc ‖T (x t)‖ ≤ ‖T (x t) - T q‖ + ‖T q‖ := norm_le_norm_sub_add _ _
        _ ≤ ‖x t - q‖ + ‖T q‖ := by
            have := hT_lip (x t) (hx.mem_set ht) q hq.mem_set
            linarith
        _ ≤ R + ‖T q‖ := by linarith
    dsimp only [M]
    linarith

end Step2Boundedness

/-! ### Step 3: Velocity estimate  and `x'(t) → 0` -/

section Step3Velocity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma cdsTrajectory_shift_diff_bound {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Ici 0))
    (hθ_mem : ∀ t ∈ Ici (0 : ℝ), θ t ∈ Icc (0 : ℝ) 1)
    {x₀ : H} {x : ℝ → H} (hx : IsCDSTrajectory C f T θ x₀ x)
    {M : ℝ} (hM_nonneg : 0 ≤ M) (hM : ∀ t ∈ Ici (0 : ℝ), ‖f (x t)‖ + ‖T (x t)‖ ≤ M)
    {δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Ici (0 : ℝ)) :
    ‖x (t + δ) - x t‖ ≤
      Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) * ‖x δ - x 0‖ +
        M * (Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) *
          ∫ s in (0 : ℝ)..t, Real.exp ((1 - α) * ∫ τ in (0 : ℝ)..s, θ τ) * |θ (s + δ) - θ s|) := by
  let γ : ℝ := 1 - α
  let g := viscRhs C f T θ
  let ω : ℝ → ℝ := fun s ↦ ‖x (s + δ) - x s‖ ^ 2
  let v : ℝ → ℝ := fun s ↦ γ * θ s
  let w : ℝ → ℝ := fun s ↦ M * |θ (s + δ) - θ s|
  have hx_shift_c1 : ContDiffOn ℝ 1 (fun s ↦ x (s + δ)) (Ici 0) :=
    hx.contDiffOn.comp (contDiffOn_id.add contDiffOn_const)
      fun s hs ↦ by change 0 ≤ s + δ; linarith [show 0 ≤ s from hs]
  have hω_c1 : ContDiffOn ℝ 1 ω (Ici 0) :=
    contDiffOn_norm_sq (hx_shift_c1.sub hx.contDiffOn)
  have hω_ac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval ω a b := fun a b ha hab ↦
    (contDiffOn_one_absolutelyContinuousOnInterval hω_c1 (le_trans ha hab)).mono
      (by rw [uIcc_of_le hab, uIcc_of_le (le_trans ha hab)]; exact Icc_subset_Icc_left ha)
  have hw_cont : ContinuousOn w (Ici 0) := by
    refine continuousOn_const.mul ((ContinuousOn.sub ?_ hθ_cont).norm)
    exact hθ_cont.comp (continuousOn_id.add continuousOn_const)
      fun s hs ↦ by change 0 ≤ s + δ; linarith [show 0 ≤ s from hs]
  have hderiv : ∀ᵐ s ∂volume.restrict (Ici 0),
      deriv ω s + 2 * v s * ω s ≤ 2 * w s * Real.sqrt (ω s) := by
    have hae_pos : ∀ᵐ s ∂volume.restrict (Ici 0), s ∈ Ioi (0 : ℝ) := by
      rw [ae_restrict_iff' measurableSet_Ici, ae_iff]
      refine measure_mono_null (fun s hs ↦ ?_) (measure_singleton (0 : ℝ))
      push Not at hs
      exact mem_singleton_iff.mpr (le_antisymm (not_lt.mp hs.2) hs.1)
    filter_upwards [hae_pos] with s hs
    have hs_mem : s ∈ Ici (0 : ℝ) := hs.le
    have hsd_mem : s + δ ∈ Ici (0 : ℝ) := by simp only [mem_Ici]; linarith [show 0 < s from hs]
    have hd_shift : HasDerivAt (fun r ↦ x (r + δ)) (derivWithin x (Ici 0) (s + δ)) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r + δ) 1 s := (hasDerivAt_id s).add_const δ
      have h2 := (hx.hasDerivAt (show 0 < s + δ by linarith [show 0 < s from hs])).scomp s h1
      simpa only [Function.comp_def, one_smul] using h2
    have hd : HasDerivAt ω
        (2 * ⟪derivWithin x (Ici 0) (s + δ) - derivWithin x (Ici 0) s, x (s + δ) - x s⟫) s :=
      hasDerivAt_norm_sq_of_hasDerivAt (hd_shift.sub (hx.hasDerivAt hs))
    rw [hd.deriv]
    have hg_s : g s (x s) = θ s • f (x s) + (1 - θ s) • T (x s) :=
      viscRhs_eq_of_mem f T θ s (hx.mem_set hs_mem)
    have hg_sd : g (s + δ) (x (s + δ)) =
        θ (s + δ) • f (x (s + δ)) + (1 - θ (s + δ)) • T (x (s + δ)) :=
      viscRhs_eq_of_mem f T θ (s + δ) (hx.mem_set hsd_mem)
    have hg_s_sd : g s (x (s + δ)) = θ s • f (x (s + δ)) + (1 - θ s) • T (x (s + δ)) :=
      viscRhs_eq_of_mem f T θ s (hx.mem_set hsd_mem)
    have hdiff_d : derivWithin x (Ici 0) (s + δ) - derivWithin x (Ici 0) s =
        -(x (s + δ) - x s) + (g s (x (s + δ)) - g s (x s)) +
          (g (s + δ) (x (s + δ)) - g s (x (s + δ))) := by
      have h1 : derivWithin x (Ici 0) s + x s = g s (x s) := by
        rw [hg_s]; exact hx.derivWithin_add_eq hs_mem
      have h2 : derivWithin x (Ici 0) (s + δ) + x (s + δ) = g (s + δ) (x (s + δ)) := by
        rw [hg_sd]; exact hx.derivWithin_add_eq hsd_mem
      calc derivWithin x (Ici 0) (s + δ) - derivWithin x (Ici 0) s
          = (derivWithin x (Ici 0) (s + δ) + x (s + δ)) - (derivWithin x (Ici 0) s + x s) -
              (x (s + δ) - x s) := by abel
        _ = g (s + δ) (x (s + δ)) - g s (x s) - (x (s + δ) - x s) := by rw [h1, h2]
        _ = -(x (s + δ) - x s) + (g s (x (s + δ)) - g s (x s)) +
              (g (s + δ) (x (s + δ)) - g s (x (s + δ))) := by abel
    have hlip_1 : ⟪g s (x (s + δ)) - g s (x s), x (s + δ) - x s⟫ ≤
        (1 - γ * θ s) * ω s := by
      calc ⟪g s (x (s + δ)) - g s (x s), x (s + δ) - x s⟫
          ≤ ‖g s (x (s + δ)) - g s (x s)‖ * ‖x (s + δ) - x s‖ := real_inner_le_norm _ _
        _ ≤ ((1 - γ * θ s) * ‖x (s + δ) - x s‖) * ‖x (s + δ) - x s‖ :=
          mul_le_mul_of_nonneg_right
            (norm_viscRhs_sub_le hC_ne hC_closed hC_conv hα₀ hf_lip hT_lip
              (hθ_mem s hs_mem).1 (hθ_mem s hs_mem).2 (x (s + δ)) (x s))
            (norm_nonneg _)
        _ = (1 - γ * θ s) * ω s := by dsimp only [ω, γ]; ring
    have hlip_2 : ‖g (s + δ) (x (s + δ)) - g s (x (s + δ))‖ ≤ w s := by
      have hsplit : g (s + δ) (x (s + δ)) - g s (x (s + δ)) =
          (θ (s + δ) - θ s) • (f (x (s + δ)) - T (x (s + δ))) := by
        rw [hg_sd, hg_s_sd]
        module
      rw [hsplit, norm_smul, Real.norm_eq_abs]
      calc |θ (s + δ) - θ s| * ‖f (x (s + δ)) - T (x (s + δ))‖
          ≤ |θ (s + δ) - θ s| * (‖f (x (s + δ))‖ + ‖T (x (s + δ))‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le (f (x (s + δ))) (T (x (s + δ)))) (abs_nonneg _)
        _ ≤ |θ (s + δ) - θ s| * M :=
            mul_le_mul_of_nonneg_left (hM (s + δ) hsd_mem) (abs_nonneg _)
        _ = w s := by dsimp only [w]; ring
    have hinner_2 : ⟪g (s + δ) (x (s + δ)) - g s (x (s + δ)), x (s + δ) - x s⟫ ≤
        w s * Real.sqrt (ω s) := by
      have hsqrt : Real.sqrt (ω s) = ‖x (s + δ) - x s‖ := Real.sqrt_sq (norm_nonneg _)
      rw [hsqrt]
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hlip_2 (norm_nonneg _))
    have hinner_tot :
        2 * ⟪derivWithin x (Ici 0) (s + δ) - derivWithin x (Ici 0) s, x (s + δ) - x s⟫ =
          -2 * ω s + 2 * ⟪g s (x (s + δ)) - g s (x s), x (s + δ) - x s⟫ +
            2 * ⟪g (s + δ) (x (s + δ)) - g s (x (s + δ)), x (s + δ) - x s⟫ := by
      rw [hdiff_d, inner_add_left, inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq]
      dsimp only [ω]
      ring
    rw [hinner_tot]
    dsimp only [v]
    nlinarith
  have hv_cont : ContinuousOn v (Ici 0) := continuousOn_const.mul hθ_cont
  have hgron := sqrt_le_exp_neg_integral_of_ae_deriv_le (v := v) hω_ac hv_cont hw_cont
    (fun _ _ ↦ sq_nonneg _) (fun s hs ↦ mul_nonneg (sub_nonneg.mpr hα₁) (hθ_mem s hs).1)
    (fun s _ ↦ mul_nonneg hM_nonneg (abs_nonneg _)) hderiv ht
  have hsqrt_t : Real.sqrt (ω t) = ‖x (t + δ) - x t‖ := Real.sqrt_sq (norm_nonneg _)
  have hsqrt_0 : Real.sqrt (ω 0) = ‖x δ - x 0‖ := by
    dsimp only [ω]
    rw [zero_add, Real.sqrt_sq (norm_nonneg _)]
  let Θ : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, θ τ
  have hv_int : ∀ r : ℝ, ∫ τ in (0 : ℝ)..r, v τ = γ * Θ r := fun r ↦ by
    dsimp only [v, Θ]
    exact intervalIntegral.integral_const_mul γ θ
  rw [hsqrt_t, hsqrt_0, hv_int t] at hgron
  have hint_eq : ∫ s in (0 : ℝ)..t, Real.exp (∫ τ in (0 : ℝ)..s, v τ) * w s =
      M * ∫ s in (0 : ℝ)..t, Real.exp (γ * Θ s) * |θ (s + δ) - θ s| := by
    have heq : (fun s ↦ Real.exp (∫ τ in (0 : ℝ)..s, v τ) * w s) =
        fun s ↦ M * (Real.exp (γ * Θ s) * |θ (s + δ) - θ s|) := by
      ext s
      rw [hv_int s]
      dsimp only [w]
      ring
    rw [heq, intervalIntegral.integral_const_mul]
  rw [hint_eq] at hgron
  calc ‖x (t + δ) - x t‖
      ≤ Real.exp (-(γ * Θ t)) * ‖x δ - x 0‖ +
          Real.exp (-(γ * Θ t)) *
            (M * ∫ s in (0 : ℝ)..t, Real.exp (γ * Θ s) * |θ (s + δ) - θ s|) := hgron
    _ = Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) * ‖x δ - x 0‖ +
          M * (Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) *
            ∫ s in (0 : ℝ)..t,
              Real.exp ((1 - α) * ∫ τ in (0 : ℝ)..s, θ τ) * |θ (s + δ) - θ s|) := by
        dsimp only [γ, Θ]; ring

omit [CompleteSpace H] in
private lemma tendsto_inv_mul_norm_sub_derivWithin {x : ℝ → H} {t : ℝ}
    (hd : HasDerivWithinAt x (derivWithin x (Ici 0) t) (Ici 0) t) (ht : 0 ≤ t) :
    Tendsto (fun δ : ℝ ↦ δ⁻¹ * ‖x (t + δ) - x t‖) (𝓝[>] (0 : ℝ))
      (𝓝 ‖derivWithin x (Ici 0) t‖) := by
  have hslope : Tendsto (fun z : ℝ ↦ (z - t)⁻¹ • (x z - x t)) (𝓝[Ici 0 \ {t}] t)
      (𝓝 (derivWithin x (Ici 0) t)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).congr fun z ↦ slope_def_module x t z
  have hmap : Tendsto (fun δ : ℝ ↦ t + δ) (𝓝[>] (0 : ℝ)) (𝓝[Ici 0 \ {t}] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun δ : ℝ ↦ t + δ) (𝓝[>] (0 : ℝ)) (𝓝 (t + 0)))
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      simp only [mem_Ioi] at hδ
      refine ⟨by change 0 ≤ t + δ; linarith, ?_⟩
      simp only [mem_singleton_iff]
      linarith
  have hcomp : Tendsto (fun δ : ℝ ↦ δ⁻¹ • (x (t + δ) - x t)) (𝓝[>] (0 : ℝ))
      (𝓝 (derivWithin x (Ici 0) t)) := by
    simpa [Function.comp_def, add_sub_cancel_left] using hslope.comp hmap
  refine (hcomp.norm).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  simp only [mem_Ioi] at hδ
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]

private lemma eventually_inv_integral_abs_theta_sub_le {θ E : ℝ → ℝ}
    (hθ_ac : ∀ T₀ ≥ (0 : ℝ), AbsolutelyContinuousOnInterval θ 0 T₀)
    (hE_cont : ContinuousOn E (Ici 0)) (hE_nonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ E s)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      δ⁻¹ * ∫ s in (0 : ℝ)..t, E s * |θ (s + δ) - θ s| ≤
        (∫ s in (0 : ℝ)..t, E s * |deriv θ s|) + ε := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · filter_upwards [self_mem_nhdsWithin] with δ _
    simp [hε.le]
  · have hθ_ac_t1 : AbsolutelyContinuousOnInterval θ 0 (t + 1) :=
      hθ_ac (t + 1) (by linarith)
    have hii_abs : IntervalIntegrable (fun τ ↦ |deriv θ τ|) volume 0 (t + 1) :=
      (AbsolutelyContinuousOnInterval.intervalIntegrable_deriv hθ_ac_t1).norm
    have hii_EG : IntervalIntegrable (fun τ ↦ E τ * |deriv θ τ|) volume 0 (t + 1) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at hii_abs ⊢
      obtain ⟨CE, hCE⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hE_cont.mono Icc_subset_Ici_self)
      refine (hii_abs.const_mul (max CE 0)).mono'
        (((hE_cont.mono Icc_subset_Ici_self).aestronglyMeasurable measurableSet_Icc).mul
          hii_abs.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [Real.norm_of_nonneg (mul_nonneg (hE_nonneg τ hτ.1) (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        ((le_abs_self (E τ)).trans ((Real.norm_eq_abs (E τ)) ▸ (hCE τ hτ).trans (le_max_left CE 0)))
        (abs_nonneg _)
    let I_abs : ℝ := ∫ τ in (0 : ℝ)..(t + 1), |deriv θ τ|
    have hI_abs_nn : 0 ≤ I_abs :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _
    let η : ℝ := ε / (2 * (I_abs + 1))
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    have hE_ucont : UniformContinuousOn E (Icc 0 (t + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (hE_cont.mono Icc_subset_Ici_self)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hE_ucont η hη_pos
    let G₀ : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, E τ * |deriv θ τ|
    have hG₀_cont : ContinuousOn G₀ (Icc 0 (t + 1)) := by
      dsimp only [G₀]
      rw [← uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1)]
      exact (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral'
        hii_EG left_mem_uIcc).continuousOn
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp
      (hG₀_cont t ⟨ht_pos.le, by linarith⟩) (ε / 2) (half_pos hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁_pos hδ₂_pos) zero_lt_one,
      fun δ hδ_dist hδ_pos ↦ ?_⟩
    simp only [mem_Ioi] at hδ_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hδ_dist
    have hδ_lt_1 : δ < 1 := lt_of_lt_of_le hδ_dist (min_le_right _ _)
    have hδ_lt_δ₁ : δ < δ₁ := lt_of_lt_of_le hδ_dist ((min_le_left _ _).trans (min_le_left _ _))
    have hδ_lt_δ₂ : δ < δ₂ := lt_of_lt_of_le hδ_dist ((min_le_left _ _).trans (min_le_right _ _))
    let g : ℝ → ℝ := fun τ ↦ (E τ + η) * |deriv θ τ|
    have hii_g : IntervalIntegrable g volume 0 (t + 1) := by
      have heq : g = fun τ ↦ E τ * |deriv θ τ| + η * |deriv θ τ| := by ext τ; dsimp only [g]; ring
      rw [heq]
      exact hii_EG.add (hii_abs.const_mul η)
    let G : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, g τ
    have hG_cont : ContinuousOn G (Icc 0 (t + 1)) := by
      dsimp only [G]
      rw [← uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1)]
      exact (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral'
        hii_g left_mem_uIcc).continuousOn
    have hG_nonneg : ∀ r ∈ Icc 0 (t + 1), 0 ≤ G r := fun r hr ↦
      intervalIntegral.integral_nonneg hr.1 fun τ hτ ↦
        mul_nonneg (add_nonneg (hE_nonneg τ hτ.1) hη_pos.le) (abs_nonneg _)
    have hG_sub_eq : ∀ {a b : ℝ}, a ∈ Icc 0 (t + 1) → b ∈ Icc 0 (t + 1) → a ≤ b →
        ∫ τ in a..b, g τ = G b - G a := by
      intro a b ha hb hab
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hii_g.mono_set (by
          rw [uIcc_of_le ha.1, uIcc_of_le (by linarith)]
          exact Icc_subset_Icc_right ha.2))
        (hii_g.mono_set (by
          rw [uIcc_of_le hab, uIcc_of_le (by linarith)]
          exact Icc_subset_Icc ha.1 hb.2))
      dsimp only [G]
      linarith
    have hG_mono : ∀ {a b : ℝ}, a ∈ Icc 0 (t + 1) → b ∈ Icc 0 (t + 1) → a ≤ b → G a ≤ G b := by
      intro a b ha hb hab
      have hpos : 0 ≤ ∫ τ in a..b, g τ :=
        intervalIntegral.integral_nonneg hab fun τ hτ ↦
          mul_nonneg (add_nonneg (hE_nonneg τ (le_trans ha.1 hτ.1)) hη_pos.le) (abs_nonneg _)
      linarith [hG_sub_eq ha hb hab]
    have hpt_bound : ∀ s ∈ Icc 0 t, E s * |θ (s + δ) - θ s| ≤ G (s + δ) - G s := by
      intro s hs
      have hs_icc : s ∈ Icc 0 (t + 1) := ⟨hs.1, by linarith [hs.2]⟩
      have hsd_icc : s + δ ∈ Icc 0 (t + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsub_uicc : uIcc s (s + δ) ⊆ uIcc 0 (t + 1) := by
        rw [uIcc_of_le (by linarith [hδ_pos.le]), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc hs.1 (by linarith [hs.2])
      have hθ_ac_sub : AbsolutelyContinuousOnInterval θ s (s + δ) :=
        AbsolutelyContinuousOnInterval.mono hθ_ac_t1 hsub_uicc
      have hftc := AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hθ_ac_sub
      have habs_le : |θ (s + δ) - θ s| ≤ ∫ τ in s..(s + δ), |deriv θ τ| := by
        rw [← hftc, ← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_integral_norm (by linarith [hδ_pos.le] : s ≤ s + δ)
      have hii_s_sd : IntervalIntegrable (fun τ ↦ E s * |deriv θ τ|) volume s (s + δ) :=
        (hii_abs.mono_set hsub_uicc).const_mul (E s)
      have hii_g_sd : IntervalIntegrable g volume s (s + δ) := hii_g.mono_set hsub_uicc
      have hmono_int : (∫ τ in s..(s + δ), E s * |deriv θ τ|) ≤ ∫ τ in s..(s + δ), g τ := by
        refine intervalIntegral.integral_mono_on (by linarith [hδ_pos.le]) hii_s_sd hii_g_sd
          fun τ hτ ↦ ?_
        have hτ_icc : τ ∈ Icc 0 (t + 1) := ⟨le_trans hs.1 hτ.1, by linarith [hτ.2, hs.2]⟩
        have hdist_sτ : dist s τ < δ₁ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτ.1), neg_sub]
          linarith [hτ.2]
        have hEs_le : E s ≤ E τ + η := by
          have hd := hδ₁ s hs_icc τ hτ_icc hdist_sτ
          rw [Real.dist_eq] at hd
          linarith [(le_abs_self _).trans_lt hd]
        exact mul_le_mul_of_nonneg_right hEs_le (abs_nonneg _)
      rw [← hG_sub_eq hs_icc hsd_icc (by linarith [hδ_pos.le])]
      calc E s * |θ (s + δ) - θ s|
          ≤ E s * ∫ τ in s..(s + δ), |deriv θ τ| :=
            mul_le_mul_of_nonneg_left habs_le (hE_nonneg s hs.1)
        _ = ∫ τ in s..(s + δ), E s * |deriv θ τ| :=
            (intervalIntegral.integral_const_mul (E s) _).symm
        _ ≤ ∫ τ in s..(s + δ), g τ := hmono_int
    have h_lhs_ii : IntervalIntegrable (fun s ↦ E s * |θ (s + δ) - θ s|) volume 0 t := by
      have hθ_shift_cont : ContinuousOn (fun s ↦ θ (s + δ)) (Icc 0 t) :=
        (AbsolutelyContinuousOnInterval.continuousOn hθ_ac_t1).comp
          (continuousOn_id.add continuousOn_const)
          fun r hr ↦ by
            rw [uIcc_of_le (by linarith)]
            exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hθ_base_cont : ContinuousOn θ (Icc 0 t) :=
        (AbsolutelyContinuousOnInterval.continuousOn hθ_ac_t1).mono
          (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right (by linarith))
      exact ((hE_cont.mono Icc_subset_Ici_self).mul (hθ_shift_cont.sub hθ_base_cont).norm
        ).intervalIntegrable_of_Icc ht_pos.le
    have hG_shift_ii : IntervalIntegrable (fun s ↦ G (s + δ)) volume 0 t :=
      (hG_cont.comp (continuousOn_id.add continuousOn_const)
        fun r hr ↦ by
          change 0 ≤ r + δ ∧ r + δ ≤ t + 1
          exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
        ).intervalIntegrable_of_Icc ht_pos.le
    have hG_base_ii : IntervalIntegrable G volume 0 t :=
      (hG_cont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc ht_pos.le
    have hint_diff : (∫ s in (0 : ℝ)..t, E s * |θ (s + δ) - θ s|) ≤
        (∫ s in (0 : ℝ)..t, G (s + δ)) - ∫ s in (0 : ℝ)..t, G s := by
      rw [← intervalIntegral.integral_sub hG_shift_ii hG_base_ii]
      exact intervalIntegral.integral_mono_on ht_pos.le h_lhs_ii (hG_shift_ii.sub hG_base_ii)
        hpt_bound
    have hcomp_G : (∫ s in (0 : ℝ)..t, G (s + δ)) = ∫ r in δ..(t + δ), G r := by
      have h1 := intervalIntegral.integral_comp_add_right G δ (a := 0) (b := t)
      simpa only [add_zero, add_comm] using h1
    have hG_ii_t1 : IntervalIntegrable G volume 0 (t + 1) :=
      hG_cont.intervalIntegrable_of_Icc (by linarith)
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hG_ii_t1.mono_set (by
        rw [uIcc_of_le hδ_pos.le, uIcc_of_le (by linarith)]
        exact Icc_subset_Icc_right (by linarith)))
      (hG_ii_t1.mono_set (by
        rw [uIcc_of_le (show δ ≤ t + δ by linarith [ht_pos.le]), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc hδ_pos.le (show t + δ ≤ t + 1 by linarith)))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hG_ii_t1.mono_set (by
        rw [uIcc_of_le ht_pos.le, uIcc_of_le (by linarith)]
        exact Icc_subset_Icc_right (by linarith)))
      (hG_ii_t1.mono_set (by
        rw [uIcc_of_le (show t ≤ t + δ by linarith [hδ_pos.le]), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc ht_pos.le (show t + δ ≤ t + 1 by linarith)))
    have htail_G : (∫ r in t..(t + δ), G r) ≤ δ * G (t + δ) := by
      have hconst : ∫ _ in t..(t + δ), G (t + δ) = δ * G (t + δ) := by
        simp [add_sub_cancel_left, smul_eq_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith [hδ_pos.le])
        (hG_ii_t1.mono_set (by
          rw [uIcc_of_le (show t ≤ t + δ by linarith [hδ_pos.le]), uIcc_of_le (by linarith)]
          exact Icc_subset_Icc ht_pos.le (show t + δ ≤ t + 1 by linarith)))
        intervalIntegrable_const fun r hr ↦ ?_
      exact hG_mono ⟨by linarith [hr.1], by linarith [hr.2]⟩
        ⟨by linarith, by linarith⟩ hr.2
    have hhead_G : 0 ≤ ∫ r in (0 : ℝ)..δ, G r :=
      intervalIntegral.integral_nonneg hδ_pos.le fun r hr ↦
        hG_nonneg r ⟨hr.1, by linarith [hr.2]⟩
    have htelescope : (∫ s in (0 : ℝ)..t, E s * |θ (s + δ) - θ s|) ≤ δ * G (t + δ) := by
      rw [hcomp_G] at hint_diff
      linarith
    have hG_td_bound : G (t + δ) ≤ G₀ t + ε := by
      have hG_split : G (t + δ) = G₀ (t + δ) + η * ∫ τ in (0 : ℝ)..(t + δ), |deriv θ τ| := by
        dsimp only [G, G₀, g]
        have heq : (fun τ ↦ (E τ + η) * |deriv θ τ|) =
            fun τ ↦ E τ * |deriv θ τ| + η * |deriv θ τ| := by ext τ; ring
        rw [heq, intervalIntegral.integral_add
          (hii_EG.mono_set (by
            rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
            exact Icc_subset_Icc_right (by linarith)))
          ((hii_abs.const_mul η).mono_set (by
            rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
            exact Icc_subset_Icc_right (by linarith))),
          intervalIntegral.integral_const_mul]
      have hG0_lt : G₀ (t + δ) < G₀ t + ε / 2 := by
        have hd := hδ₂ (x := t + δ) ⟨by linarith, by linarith⟩ (by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]; exact hδ_lt_δ₂)
        rw [Real.dist_eq] at hd
        linarith [(le_abs_self _).trans_lt hd]
      have habs_le_I : (∫ τ in (0 : ℝ)..(t + δ), |deriv θ τ|) ≤ I_abs := by
        dsimp only [I_abs]
        exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
          (Eventually.of_forall fun _ ↦ abs_nonneg _) hii_abs
      have hηI_le : η * I_abs ≤ ε / 2 := by
        dsimp only [η]
        have hpos1 : 0 < I_abs + 1 := by positivity
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith
      have hη_mul := mul_le_mul_of_nonneg_left habs_le_I hη_pos.le
      linarith
    calc δ⁻¹ * ∫ s in (0 : ℝ)..t, E s * |θ (s + δ) - θ s|
        ≤ δ⁻¹ * (δ * G (t + δ)) := mul_le_mul_of_nonneg_left htelescope (inv_nonneg.mpr hδ_pos.le)
      _ = G (t + δ) := by field_simp [hδ_pos.ne']
      _ ≤ (∫ s in (0 : ℝ)..t, E s * |deriv θ s|) + ε := hG_td_bound

/-- **Velocity estimate** from Step 3 of Theorem 3.1: for every `t ≥ 0`,
`‖x'(t)‖ ≤ e^{-(1-α)Θ(t)} ‖x'(0)‖ + M e^{-(1-α)Θ(t)} ∫_0^t e^{(1-α)Θ(s)} |θ'(s)| ds`. -/
theorem norm_derivWithin_cdsTrajectory_le {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    {θ : ℝ → ℝ}
    (hθ_ac : ∀ T₀ ≥ (0 : ℝ), AbsolutelyContinuousOnInterval θ 0 T₀)
    (hθ_mem : ∀ t ∈ Ici (0 : ℝ), θ t ∈ Icc (0 : ℝ) 1)
    {x₀ : H} {x : ℝ → H} (hx : IsCDSTrajectory C f T θ x₀ x)
    {M : ℝ} (hM_nonneg : 0 ≤ M) (hM : ∀ t ∈ Ici (0 : ℝ), ‖f (x t)‖ + ‖T (x t)‖ ≤ M)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    ‖derivWithin x (Ici 0) t‖ ≤
      Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) * ‖derivWithin x (Ici 0) 0‖ +
        M * (Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) *
          ∫ s in (0 : ℝ)..t, Real.exp ((1 - α) * ∫ τ in (0 : ℝ)..s, θ τ) * |deriv θ s|) := by
  have hθ_cont : ContinuousOn θ (Ici 0) := continuousOn_Ici_of_forall_ac hθ_ac
  let γ : ℝ := 1 - α
  let E : ℝ → ℝ := fun s ↦ Real.exp (γ * ∫ τ in (0 : ℝ)..s, θ τ)
  have hE_cont : ContinuousOn E (Ici 0) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_integral_zero_Ici hθ_cont))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlim_t :=
    (Metric.tendsto_nhds.mp (tendsto_inv_mul_norm_sub_derivWithin (hx.hasDerivWithinAt ht) ht))
      (ε / 3) (by positivity)
  have hlim_0 := (Metric.tendsto_nhds.mp
    (tendsto_inv_mul_norm_sub_derivWithin (hx.hasDerivWithinAt (le_rfl : (0 : ℝ) ∈ Ici 0)) le_rfl))
    (ε / (3 * (E t + 1))) (by positivity)
  have hlim_int := eventually_inv_integral_abs_theta_sub_le hθ_ac hE_cont
    (fun _ _ ↦ Real.exp_nonneg _) ht
    (show 0 < ε / (3 * (M * Real.exp (-(γ * ∫ τ in (0 : ℝ)..t, θ τ)) + 1)) by positivity)
  have hself : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi (0 : ℝ) :=
    eventually_nhdsWithin_of_forall fun _ h ↦ h
  obtain ⟨δ, hδ_pos, h1, h2, h3⟩ := (hself.and (hlim_t.and (hlim_0.and hlim_int))).exists
  simp only [mem_Ioi] at hδ_pos
  rw [Real.dist_eq] at h1 h2
  have h1' : ‖derivWithin x (Ici 0) t‖ ≤ δ⁻¹ * ‖x (t + δ) - x t‖ + ε / 3 := by
    linarith [(neg_le_abs _).trans h1.le]
  have h2' : δ⁻¹ * ‖x δ - x 0‖ ≤ ‖derivWithin x (Ici 0) 0‖ + ε / (3 * (E t + 1)) := by
    have h0 : δ⁻¹ * ‖x (0 + δ) - x 0‖ ≤ ‖derivWithin x (Ici 0) 0‖ + ε / (3 * (E t + 1)) := by
      linarith [(le_abs_self _).trans h2.le]
    simpa [zero_add] using h0
  have hdiff := cdsTrajectory_shift_diff_bound hC_ne hC_closed hC_conv hα₀ hα₁ hf_lip hT_lip
    hθ_cont hθ_mem hx hM_nonneg hM hδ_pos ht
  have hdiff_scaled : δ⁻¹ * ‖x (t + δ) - x t‖ ≤
      Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) * (δ⁻¹ * ‖x δ - x 0‖) +
        M * Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) *
          (δ⁻¹ * ∫ s in (0 : ℝ)..t,
            Real.exp ((1 - α) * ∫ τ in (0 : ℝ)..s, θ τ) * |θ (s + δ) - θ s|) := by
    have hm := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hδ_pos.le)
    linarith
  have hEt_le : Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) ≤ E t + 1 := by
    have hΘ_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, θ τ :=
      intervalIntegral.integral_nonneg ht fun s hs ↦ (hθ_mem s hs.1).1
    have h1_le : Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hα₁) hΘ_nn))
    have hE_nn : 0 ≤ E t := Real.exp_nonneg _
    linarith
  have ht1 : Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) * (ε / (3 * (E t + 1))) ≤ ε / 3 := by
    calc Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) * (ε / (3 * (E t + 1)))
        ≤ (E t + 1) * (ε / (3 * (E t + 1))) :=
          mul_le_mul_of_nonneg_right hEt_le (by positivity)
      _ = ε / 3 := by
          have hne : E t + 1 ≠ 0 := by positivity
          field_simp [hne]
  have ht2 : M * Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) *
      (ε / (3 * (M * Real.exp (-(γ * ∫ τ in (0 : ℝ)..t, θ τ)) + 1))) ≤ ε / 3 := by
    have hle : M * Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) ≤
        M * Real.exp (-(γ * ∫ τ in (0 : ℝ)..t, θ τ)) + 1 := by dsimp only [γ]; linarith
    calc M * Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) *
            (ε / (3 * (M * Real.exp (-(γ * ∫ τ in (0 : ℝ)..t, θ τ)) + 1)))
        ≤ (M * Real.exp (-(γ * ∫ τ in (0 : ℝ)..t, θ τ)) + 1) *
            (ε / (3 * (M * Real.exp (-(γ * ∫ τ in (0 : ℝ)..t, θ τ)) + 1))) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ε / 3 := by
          have hne : M * Real.exp (-(γ * ∫ τ in (0 : ℝ)..t, θ τ)) + 1 ≠ 0 := by positivity
          field_simp [hne]
  have hmul1 : Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) * (δ⁻¹ * ‖x δ - x 0‖) ≤
      Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) *
        (‖derivWithin x (Ici 0) 0‖ + ε / (3 * (E t + 1))) :=
    mul_le_mul_of_nonneg_left h2' (Real.exp_nonneg _)
  have hmul2 : M * Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) *
      (δ⁻¹ * ∫ s in (0 : ℝ)..t, E s * |θ (s + δ) - θ s|) ≤
      M * Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) *
        ((∫ s in (0 : ℝ)..t, E s * |deriv θ s|) +
          ε / (3 * (M * Real.exp (-(γ * ∫ τ in (0 : ℝ)..t, θ τ)) + 1))) :=
    mul_le_mul_of_nonneg_left h3 (mul_nonneg hM_nonneg (Real.exp_nonneg _))
  dsimp only [E, γ] at hmul1 hmul2 ht1 ht2
  linarith

/-- **Step 3 of Theorem 3.1**: under `(C'_2)` and `(C'_5)`, `x'(t) → 0` strongly in `H` as
`t → ∞`. -/
theorem tendsto_derivWithin_cdsTrajectory_zero {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix_ne : (fixedPointsOn C T).Nonempty)
    {θ : ℝ → ℝ}
    (hθ_ac : ∀ T₀ ≥ (0 : ℝ), AbsolutelyContinuousOnInterval θ 0 T₀)
    (hθ_pos : ∀ t ∈ Ici (0 : ℝ), 0 < θ t)
    (hθ_le_one : ∀ t ∈ Ici (0 : ℝ), θ t ≤ 1)
    (hθ_int : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, θ s) atTop atTop)
    (hθ_cond5 : IntegrableOn (deriv θ) (Ici 0) volume ∨
      Tendsto (fun t ↦ deriv θ t / θ t) atTop (𝓝 0))
    {x₀ : H} {x : ℝ → H} (hx : IsCDSTrajectory C f T θ x₀ x) :
    Tendsto (derivWithin x (Ici 0)) atTop (𝓝 0) := by
  have hθ_cont : ContinuousOn θ (Ici 0) := continuousOn_Ici_of_forall_ac hθ_ac
  obtain ⟨M, hM_pos, hM⟩ := exists_bound_cdsTrajectory_and_images hC_ne hC_closed hC_conv hα₀ hα₁
    hf_lip hT_lip hFix_ne hθ_cont (fun t ht ↦ ⟨(hθ_pos t ht).le, hθ_le_one t ht⟩) hx
  let γ : ℝ := 1 - α
  have hγ : 0 < γ := sub_pos.mpr hα₁
  let r : ℝ → ℝ := fun t ↦
    Real.exp (-(γ * ∫ τ in (0 : ℝ)..t, θ τ)) *
      ∫ s in (0 : ℝ)..t, Real.exp (γ * ∫ τ in (0 : ℝ)..s, θ τ) * |deriv θ s|
  have hg_loc : LocallyIntegrableOn (fun s ↦ |deriv θ s|) (Ici 0) volume := by
    intro s hs
    have hs0 : 0 ≤ s := hs
    have hnhds : Icc (0 : ℝ) (s + 1) ∈ 𝓝[Ici (0 : ℝ)] s :=
      mem_nhdsWithin.mpr ⟨Iio (s + 1), isOpen_Iio, show s < s + 1 by linarith,
        fun r hr ↦ ⟨hr.2, hr.1.le⟩⟩
    refine ⟨Icc 0 (s + 1), hnhds, ?_⟩
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    exact (AbsolutelyContinuousOnInterval.intervalIntegrable_deriv
      (hθ_ac (s + 1) (by linarith))).norm
  have hcond_abs : IntegrableOn (fun s ↦ |deriv θ s|) (Ici 0) volume ∨
      Tendsto (fun t ↦ |deriv θ t| / θ t) atTop (𝓝 0) := by
    rcases hθ_cond5 with hL1 | hrat
    · exact Or.inl hL1.norm
    · refine Or.inr ?_
      have hnorm_rat : Tendsto (fun t ↦ ‖deriv θ t / θ t‖) atTop (𝓝 0) := by
        simpa using hrat.norm
      refine hnorm_rat.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hθ_pos t ht)]
  have hr_tend : Tendsto r atTop (𝓝 0) :=
    tendsto_exp_neg_mul_integral_zero hγ hθ_cont hθ_pos hθ_int hg_loc
      (fun _ _ ↦ abs_nonneg _) hcond_abs
  have hexp_tend : Tendsto (fun t ↦ Real.exp (-(γ * ∫ τ in (0 : ℝ)..t, θ τ)) *
      ‖derivWithin x (Ici 0) 0‖) atTop (𝓝 0) := by
    simpa using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hγ hθ_int)).mul_const _
  have hnorm_tend : Tendsto (fun t ↦ ‖derivWithin x (Ici 0) t‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hexp_tend.add (hr_tend.const_mul M))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact norm_derivWithin_cdsTrajectory_le hC_ne hC_closed hC_conv hα₀ hα₁.le hf_lip hT_lip
      hθ_ac (fun s hs ↦ ⟨(hθ_pos s hs).le, hθ_le_one s hs⟩) hx hM_pos.le hM ht
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend

omit [CompleteSpace H] in
/-- **Residual inequality**: along any `(CDS)` trajectory `x`
with `‖f(x(t))‖ + ‖T(x(t))‖ ≤ M` on `[0, ∞)`, for every `t ≥ 0` with `0 ≤ θ(t)`,
`‖x(t) - T(x(t))‖ ≤ M θ(t) + ‖x'(t)‖`. -/
theorem norm_cdsTrajectory_sub_apply_le {C : Set H} {f T : H → H} {θ : ℝ → ℝ} {x₀ : H}
    {x : ℝ → H} (hx : IsCDSTrajectory C f T θ x₀ x)
    {M : ℝ} (hM : ∀ t ∈ Ici (0 : ℝ), ‖f (x t)‖ + ‖T (x t)‖ ≤ M)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (hθ₀ : 0 ≤ θ t) :
    ‖x t - T (x t)‖ ≤ M * θ t + ‖derivWithin x (Ici 0) t‖ := by
  have hsplit : x t - T (x t) = θ t • (f (x t) - T (x t)) - derivWithin x (Ici 0) t := by
    have heq := hx.derivWithin_add_eq ht
    calc x t - T (x t)
        = (derivWithin x (Ici 0) t + x t) - T (x t) - derivWithin x (Ici 0) t := by abel
      _ = θ t • f (x t) + (1 - θ t) • T (x t) - T (x t) - derivWithin x (Ici 0) t := by rw [heq]
      _ = θ t • (f (x t) - T (x t)) - derivWithin x (Ici 0) t := by
          rw [sub_smul, one_smul, smul_sub]; abel
  rw [hsplit]
  calc ‖θ t • (f (x t) - T (x t)) - derivWithin x (Ici 0) t‖
      ≤ ‖θ t • (f (x t) - T (x t))‖ + ‖derivWithin x (Ici 0) t‖ := norm_sub_le _ _
    _ = θ t * ‖f (x t) - T (x t)‖ + ‖derivWithin x (Ici 0) t‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ₀]
    _ ≤ θ t * (‖f (x t)‖ + ‖T (x t)‖) + ‖derivWithin x (Ici 0) t‖ :=
        add_le_add_left (mul_le_mul_of_nonneg_left (norm_sub_le (f (x t)) (T (x t))) hθ₀) _
    _ ≤ M * θ t + ‖derivWithin x (Ici 0) t‖ := by
        have := mul_le_mul_of_nonneg_left (hM t ht) hθ₀
        linarith

end Step3Velocity

end Papers.arxiv_2211_06948
