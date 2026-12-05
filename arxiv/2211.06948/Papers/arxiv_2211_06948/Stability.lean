module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "On the convergence of the
   continuous version of the Moudafi's viscosity approximation method", arXiv:2211.06948,
   https://arxiv.org/abs/2211.06948. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2211_06948.Convergence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Stability of `(CDS)` Under Perturbations (Theorem 4.1)

This module formalizes Theorem 4.1 from Section 4 of Ramzi May, *On the
convergence of the continuous version of the Moudafi's viscosity approximation method*
(`arXiv:2211.06948`, staged source `main.tex` dated September 27, 2023), proved under standard
Lean axioms:

1. **Grönwall stability estimate** (`norm_cdsTrajectory_sub_pcdsTrajectory_le`):
   comparison bound between trajectories of `(CDS)` and the perturbed system `(PCDS)`.
2. **Strong convergence of `(PCDS)` trajectories**
   (`tendsto_pcdsTrajectory_viscosityVPSol`, `exists_and_eqOn_and_tendsto_isPCDSTrajectory`):
   unique global `C^1` trajectory `y(t) ∈ C` and `y(t) → q* = viscosityVPSol C f T` strongly in `H`
   when `h` is continuous on `[0, ∞)` and either `h ∈ L¹([0, ∞), H)` or `‖h(t)‖ / θ(t) → 0`.

## Main declarations

- `Papers.arxiv_2211_06948.norm_cdsTrajectory_sub_pcdsTrajectory_le`,
  `Papers.arxiv_2211_06948.tendsto_pcdsTrajectory_viscosityVPSol`,
  `Papers.arxiv_2211_06948.exists_and_eqOn_and_tendsto_isPCDSTrajectory`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2211.06948`, September 27, 2023):

- ,  (Section 4, Theorem 4.1):
  `norm_cdsTrajectory_sub_pcdsTrajectory_le`, `tendsto_pcdsTrajectory_viscosityVPSol`,
  `exists_and_eqOn_and_tendsto_isPCDSTrajectory`.
-/

public section

namespace Papers.arxiv_2211_06948

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Stability of `(CDS)` under perturbations (`Theorem 4.1`) -/

section PerturbedStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma contDiffOn_norm_sq {g : ℝ → H} (hg : ContDiffOn ℝ 1 g (Ici 0)) :
    ContDiffOn ℝ 1 (fun s ↦ ‖g s‖ ^ 2) (Ici 0) :=
  hg.norm_sq ℝ

private lemma contDiffOn_one_ac_on_interval {g : ℝ → ℝ}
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
private lemma hasDerivAt_norm_sq' {g : ℝ → H} {g' : H} {t : ℝ}
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ ‖g s‖ ^ 2) (2 * ⟪g', g t⟫) t := by
  simpa [real_inner_comm] using hg.norm_sq

private lemma cdsTrajectory_sub_pcdsTrajectory_deriv_ineq {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α)
    (hf_maps : MapsTo f C C) (hT_maps : MapsTo T C C)
    (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    {θ : ℝ → ℝ} (hθ_mem : ∀ t ∈ Ici (0 : ℝ), θ t ∈ Icc (0 : ℝ) 1) {h : ℝ → H}
    {x₀ y₀ : H} {x y : ℝ → H} (hx : IsCDSTrajectory C f T θ x₀ x)
    (hy : IsPCDSTrajectory C f T θ h y₀ y) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    2 * ⟪derivWithin x (Ici 0) t - derivWithin y (Ici 0) t, x t - y t⟫ ≤
      -2 * (1 - α) * θ t * ‖x t - y t‖ ^ 2 + 2 * ‖h t‖ * ‖x t - y t‖ := by
  have hxt_mem : x t ∈ C := hx.mem_set ht
  have hyt_mem : y t ∈ C := hy.mem_set ht
  have hθ₀ : 0 ≤ θ t := (hθ_mem t ht).1
  have hθ₁ : θ t ≤ 1 := (hθ_mem t ht).2
  let δ : H := θ t • f (x t) + (1 - θ t) • T (x t)
  have hδ_mem : δ ∈ C :=
    hC_conv (hf_maps hxt_mem) (hT_maps hxt_mem) hθ₀ (by linarith) (by ring)
  have hPδ : metricProj C δ = δ :=
    metricProj_eq_self hδ_mem
  let ξ : H :=
    metricProj C (θ t • f (y t) + (1 - θ t) • T (y t) + h t) - δ
  have hdiff_d : derivWithin x (Ici 0) t - derivWithin y (Ici 0) t = -(x t - y t) - ξ := by
    have h1 : derivWithin x (Ici 0) t + x t = δ := hx.derivWithin_add_eq ht
    have h2 : derivWithin y (Ici 0) t + y t =
        metricProj C (θ t • f (y t) + (1 - θ t) • T (y t) + h t) :=
      hy.derivWithin_add_eq ht
    dsimp only [ξ]
    calc derivWithin x (Ici 0) t - derivWithin y (Ici 0) t
        = (derivWithin x (Ici 0) t + x t) - (derivWithin y (Ici 0) t + y t) - (x t - y t) := by
          abel
      _ = δ - metricProj C (θ t • f (y t) + (1 - θ t) • T (y t) + h t) - (x t - y t) := by
          rw [h1, h2]
      _ = -(x t - y t) - (metricProj C (θ t • f (y t) + (1 - θ t) • T (y t) + h t) - δ) := by
          abel
  have hξ_norm : ‖ξ‖ ≤ (1 - (1 - α) * θ t) * ‖x t - y t‖ + ‖h t‖ := by
    dsimp only [ξ]
    rw [← hPδ]
    calc ‖metricProj C (θ t • f (y t) + (1 - θ t) • T (y t) + h t) - metricProj C δ‖
        ≤ ‖(θ t • f (y t) + (1 - θ t) • T (y t) + h t) - δ‖ :=
          norm_metricProj_sub_le C _ _
      _ = ‖(viscRhs C f T θ t (y t) - viscRhs C f T θ t (x t)) + h t‖ := by
          rw [viscRhs_eq_of_mem f T θ t hyt_mem, viscRhs_eq_of_mem f T θ t hxt_mem]
          dsimp only [δ]
          abel_nf
      _ ≤ ‖viscRhs C f T θ t (y t) - viscRhs C f T θ t (x t)‖ + ‖h t‖ := norm_add_le _ _
      _ ≤ (1 - (1 - α) * θ t) * ‖x t - y t‖ + ‖h t‖ := by
          have h1 := norm_viscRhs_sub_le hC_ne hC_closed hC_conv hα₀ hf_lip hT_lip
            hθ₀ hθ₁ (x t) (y t)
          rw [norm_sub_rev]
          linarith
  have hinner_split :
      2 * ⟪derivWithin x (Ici 0) t - derivWithin y (Ici 0) t, x t - y t⟫ =
        -2 * ‖x t - y t‖ ^ 2 - 2 * ⟪ξ, x t - y t⟫ := by
    rw [hdiff_d, inner_sub_left, inner_neg_left, real_inner_self_eq_norm_sq]
    ring
  have hcs : -⟪ξ, x t - y t⟫ ≤ ‖ξ‖ * ‖x t - y t‖ := by
    calc -⟪ξ, x t - y t⟫ = ⟪-ξ, x t - y t⟫ := (inner_neg_left _ _).symm
      _ ≤ ‖-ξ‖ * ‖x t - y t‖ := real_inner_le_norm _ _
      _ = ‖ξ‖ * ‖x t - y t‖ := by rw [norm_neg]
  rw [hinner_split]
  have hmul : ‖ξ‖ * ‖x t - y t‖ ≤
      ((1 - (1 - α) * θ t) * ‖x t - y t‖ + ‖h t‖) * ‖x t - y t‖ :=
    mul_le_mul_of_nonneg_right hξ_norm (norm_nonneg _)
  nlinarith

/-- **Grönwall stability estimate** between trajectories of `(CDS)` and `(PCDS)`: for every `t ≥ 0`,
`‖x(t) - y(t)‖ ≤ e^{-(1-α)Θ(t)} ‖x₀ - y₀‖ + e^{-(1-α)Θ(t)} ∫_0^t e^{(1-α)Θ(s)} ‖h(s)‖ ds`. -/
theorem norm_cdsTrajectory_sub_pcdsTrajectory_le {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (hf_maps : MapsTo f C C) (hT_maps : MapsTo T C C)
    (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Ici 0))
    (hθ_mem : ∀ t ∈ Ici (0 : ℝ), θ t ∈ Icc (0 : ℝ) 1)
    {h : ℝ → H} (hh_cont : ContinuousOn h (Ici 0))
    {x₀ y₀ : H} {x y : ℝ → H} (hx : IsCDSTrajectory C f T θ x₀ x)
    (hy : IsPCDSTrajectory C f T θ h y₀ y) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    ‖x t - y t‖ ≤
      Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) * ‖x₀ - y₀‖ +
        Real.exp (-((1 - α) * ∫ τ in (0 : ℝ)..t, θ τ)) *
          ∫ s in (0 : ℝ)..t, Real.exp ((1 - α) * ∫ τ in (0 : ℝ)..s, θ τ) * ‖h s‖ := by
  let γ : ℝ := 1 - α
  let u : ℝ → ℝ := fun s ↦ ‖x s - y s‖ ^ 2
  let v : ℝ → ℝ := fun s ↦ γ * θ s
  let w : ℝ → ℝ := fun s ↦ ‖h s‖
  have hu_c1 : ContDiffOn ℝ 1 u (Ici 0) :=
    contDiffOn_norm_sq (hx.contDiffOn.sub hy.contDiffOn)
  have hu_ac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval u a b := fun a b ha hab ↦
    (contDiffOn_one_ac_on_interval hu_c1 (le_trans ha hab)).mono
      (by rw [uIcc_of_le hab, uIcc_of_le (le_trans ha hab)]; exact Icc_subset_Icc_left ha)
  have hderiv : ∀ᵐ s ∂volume.restrict (Ici 0),
      HasDerivAt u (deriv u s) s ∧ deriv u s + 2 * v s * u s ≤ 2 * w s * Real.sqrt (u s) := by
    have hae_pos : ∀ᵐ s ∂volume.restrict (Ici 0), s ∈ Ioi (0 : ℝ) := by
      rw [ae_restrict_iff' measurableSet_Ici, ae_iff]
      refine measure_mono_null (fun s hs ↦ ?_) (measure_singleton (0 : ℝ))
      push Not at hs
      exact mem_singleton_iff.mpr (le_antisymm (not_lt.mp hs.2) hs.1)
    filter_upwards [hae_pos] with s hs
    have hd : HasDerivAt u (2 * ⟪derivWithin x (Ici 0) s - derivWithin y (Ici 0) s, x s - y s⟫) s :=
      hasDerivAt_norm_sq' ((hx.hasDerivAt hs).sub (hy.hasDerivAt hs))
    refine ⟨hd.deriv ▸ hd, ?_⟩
    rw [hd.deriv]
    have hstep := cdsTrajectory_sub_pcdsTrajectory_deriv_ineq hC_ne hC_closed hC_conv hα₀
      hf_maps hT_maps hf_lip hT_lip hθ_mem hx hy hs.le
    have hsqrt : Real.sqrt (u s) = ‖x s - y s‖ := Real.sqrt_sq (norm_nonneg _)
    dsimp only [u, v, w, γ]
    rw [hsqrt]
    linarith
  have hv_cont : ContinuousOn v (Ici 0) := continuousOn_const.mul hθ_cont
  have hw_cont : ContinuousOn w (Ici 0) := hh_cont.norm
  have hgron := sqrt_le_exp_neg_integral_of_ae_deriv_le (v := v) (w := w) hu_ac hv_cont hw_cont
    (fun _ _ ↦ sq_nonneg _) (fun s hs ↦ mul_nonneg (sub_nonneg.mpr hα₁) (hθ_mem s hs).1)
    (fun _ _ ↦ norm_nonneg _) (hderiv.mono fun _ h ↦ h.2) ht
  have hsqrt_t : Real.sqrt (u t) = ‖x t - y t‖ := Real.sqrt_sq (norm_nonneg _)
  have hsqrt_0 : Real.sqrt (u 0) = ‖x₀ - y₀‖ := by
    dsimp only [u]
    rw [hx.initial, hy.initial, Real.sqrt_sq (norm_nonneg _)]
  let Θ : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, θ τ
  have hv_int : ∀ r : ℝ, ∫ τ in (0 : ℝ)..r, v τ = γ * Θ r := fun r ↦ by
    dsimp only [v, Θ]
    exact intervalIntegral.integral_const_mul γ θ
  rw [hsqrt_t, hsqrt_0, hv_int t] at hgron
  have hint_eq : ∫ s in (0 : ℝ)..t, Real.exp (∫ τ in (0 : ℝ)..s, v τ) * w s =
      ∫ s in (0 : ℝ)..t, Real.exp (γ * Θ s) * ‖h s‖ :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [hv_int s]
  rw [hint_eq] at hgron
  exact hgron

/-- **Strong convergence of `(PCDS)` trajectories**: if `h` is continuous on `[0, ∞)` and either
`h ∈ L¹([0, ∞), H)` or `‖h(t)‖ / θ(t) → 0` as `t → ∞`, then any trajectory `y` of `(PCDS)`
converges strongly in `H` to `q* = viscosityVPSol C f T`. -/
theorem tendsto_pcdsTrajectory_viscosityVPSol {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (hf_maps : MapsTo f C C) (hT_maps : MapsTo T C C)
    (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix_ne : (fixedPointsOn C T).Nonempty)
    {θ : ℝ → ℝ}
    (hθ_ac : ∀ T₀ ≥ (0 : ℝ), AbsolutelyContinuousOnInterval θ 0 T₀)
    (hθ_pos : ∀ t ∈ Ici (0 : ℝ), 0 < θ t)
    (hθ_le_one : ∀ t ∈ Ici (0 : ℝ), θ t ≤ 1)
    (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_int : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, θ s) atTop atTop)
    (hθ_cond5 : IntegrableOn (deriv θ) (Ici 0) volume ∨
      Tendsto (fun t ↦ deriv θ t / θ t) atTop (𝓝 0))
    {h : ℝ → H} (hh_cont : ContinuousOn h (Ici 0))
    (hh_cond : IntegrableOn h (Ici 0) volume ∨ Tendsto (fun t ↦ ‖h t‖ / θ t) atTop (𝓝 0))
    {x₀ : H} (hx₀ : x₀ ∈ C) {y : ℝ → H}
    (hy : IsPCDSTrajectory C f T θ h x₀ y) :
    Tendsto y atTop (𝓝 (viscosityVPSol C f T)) := by
  have hθ_cont : ContinuousOn θ (Ici 0) := continuousOn_Ici_of_forall_ac hθ_ac
  let x := cdsTrajectory C f T θ x₀
  have hx : IsCDSTrajectory C f T θ x₀ x :=
    isCDSTrajectory_cdsTrajectory hC_ne hC_closed hC_conv hα₀ hα₁.le hf_maps hT_maps hf_lip hT_lip
      hθ_cont (fun t ht ↦ ⟨(hθ_pos t ht).le, hθ_le_one t ht⟩) hx₀
  have hx_tend := tendsto_cdsTrajectory_viscosityVPSol hC_ne hC_closed hC_conv hα₀ hα₁ hf_lip hT_lip
    hFix_ne hθ_ac hθ_pos hθ_le_one hθ_zero hθ_int hθ_cond5 hx
  let γ : ℝ := 1 - α
  have hγ : 0 < γ := sub_pos.mpr hα₁
  have hcond_norm : IntegrableOn (fun s ↦ ‖h s‖) (Ici 0) volume ∨
      Tendsto (fun t ↦ ‖h t‖ / θ t) atTop (𝓝 0) :=
    hh_cond.imp (fun hL1 ↦ hL1.norm) id
  have hdamp_tend := tendsto_exp_neg_mul_integral_zero hγ hθ_cont hθ_pos hθ_int
    (hh_cont.norm.locallyIntegrableOn measurableSet_Ici) (fun _ _ ↦ norm_nonneg _) hcond_norm
  have hdiff_tend : Tendsto (fun t ↦ x t - y t) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hdamp_tend (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hbd := norm_cdsTrajectory_sub_pcdsTrajectory_le hC_ne hC_closed hC_conv hα₀ hα₁.le
      hf_maps hT_maps hf_lip hT_lip hθ_cont (fun s hs ↦ ⟨(hθ_pos s hs).le, hθ_le_one s hs⟩)
      hh_cont hx hy ht
    simpa [γ] using hbd
  have hy_eq : y = fun t ↦ x t - (x t - y t) := by ext t; abel
  rw [hy_eq]
  simpa using hx_tend.sub hdiff_tend

/-- **Full stability theorem**: `(PCDS)` admits a unique global `C^1` trajectory `y` in `C`, and
`y(t) → q* = viscosityVPSol C f T` strongly in `H` as `t → ∞`. -/
theorem exists_and_eqOn_and_tendsto_isPCDSTrajectory {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (hf_maps : MapsTo f C C) (hT_maps : MapsTo T C C)
    (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix_ne : (fixedPointsOn C T).Nonempty)
    {θ : ℝ → ℝ}
    (hθ_ac : ∀ T₀ ≥ (0 : ℝ), AbsolutelyContinuousOnInterval θ 0 T₀)
    (hθ_pos : ∀ t ∈ Ici (0 : ℝ), 0 < θ t)
    (hθ_le_one : ∀ t ∈ Ici (0 : ℝ), θ t ≤ 1)
    (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_int : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, θ s) atTop atTop)
    (hθ_cond5 : IntegrableOn (deriv θ) (Ici 0) volume ∨
      Tendsto (fun t ↦ deriv θ t / θ t) atTop (𝓝 0))
    {h : ℝ → H} (hh_cont : ContinuousOn h (Ici 0))
    (hh_cond : IntegrableOn h (Ici 0) volume ∨ Tendsto (fun t ↦ ‖h t‖ / θ t) atTop (𝓝 0))
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    (∃ y : ℝ → H, IsPCDSTrajectory C f T θ h x₀ y ∧
      Tendsto y atTop (𝓝 (viscosityVPSol C f T))) ∧
      ∀ y₁ y₂ : ℝ → H,
        IsPCDSTrajectory C f T θ h x₀ y₁ →
        IsPCDSTrajectory C f T θ h x₀ y₂ →
        EqOn y₁ y₂ (Ici 0) := by
  have hθ_cont : ContinuousOn θ (Ici 0) := continuousOn_Ici_of_forall_ac hθ_ac
  obtain ⟨⟨y, hy⟩, huniq⟩ := exists_and_eqOn_isPCDSTrajectory hC_ne hC_closed hC_conv hα₁.le
    hf_lip hT_lip hθ_cont (fun t ht ↦ (hθ_pos t ht).le) hh_cont hx₀
  exact ⟨⟨y, hy, tendsto_pcdsTrajectory_viscosityVPSol hC_ne hC_closed hC_conv hα₀ hα₁
    hf_maps hT_maps hf_lip hT_lip hFix_ne hθ_ac hθ_pos hθ_le_one hθ_zero hθ_int
    hθ_cond5 hh_cont hh_cond hx₀ hy⟩, huniq⟩

end PerturbedStability

end Papers.arxiv_2211_06948
