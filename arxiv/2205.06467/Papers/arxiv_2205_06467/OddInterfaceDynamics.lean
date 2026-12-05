module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry E. Pelinovsky, Bjorn de Rijk,
   "Extinction of multiple shocks in the modular Burgers equation", arXiv:2205.06467 (2022-06-16),
   https://arxiv.org/abs/2205.06467, DOI: https://doi.org/10.1007/s11071-022-07873-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06467.EnergyEstimates
public import Papers.arxiv_2205_06467.ViscousShock

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Odd Three-Interface Boundary-Value Problem and Interface Velocity ODE

This module formalizes the Section 3 evolutionary boundary-value problem for odd three-interface
shocks (`\label{num-Burg}`–`\label{dynamics-interface}`), the three-interface sign profile, the
parabolic Hopf boundary-point strict slope sign $u_x(\tau, 0) < 0$,
the second-derivative jump condition at $x = \xi(t)$, and the moving-interface velocity ODE.

## Main declarations

- `Papers.arxiv_2205_06467.origin_deriv2_nhdsGT_eq_deriv`,
  `Papers.arxiv_2205_06467.origin_deriv2_nhdsGT_eq_deriv_of_odd`,
  `Papers.arxiv_2205_06467.odd_bvp_origin_deriv_nonpos`,
  `Papers.arxiv_2205_06467.odd_bvp_origin_deriv_neg`,
  `Papers.arxiv_2205_06467.odd_bvp_interface_deriv2_jump`,
  `Papers.arxiv_2205_06467.interface_deriv_eq_of_odd_bvp`,
  `Papers.arxiv_2205_06467.odd_three_interfaces`,
  `Papers.arxiv_2205_06467.odd_bvp_origin_deriv_neg_witness`,
  `Papers.arxiv_2205_06467.interface_deriv_eq_of_odd_bvp_witness`: odd three-interface sign
  profile, interface compatibility at $x = 0$ and $x = \xi(t)$, parabolic
  Hopf sign $u_x(\tau, 0) < 0$, interface ODE `\eqref{dynamics-interface}`, and witnesses.

## Source correspondence

`MBevaporation7.tex`:
- Section 3 (`\label{sec-new}`, `\ref{fig-data}`): `origin_deriv2_nhdsGT_eq_deriv`,
  `origin_deriv2_nhdsGT_eq_deriv_of_odd`, `odd_bvp_origin_deriv_nonpos`, `odd_bvp_origin_deriv_neg`,
  `odd_bvp_interface_deriv2_jump`, `interface_deriv_eq_of_odd_bvp`, `odd_three_interfaces`,
  `odd_bvp_origin_deriv_neg_witness`, `interface_deriv_eq_of_odd_bvp_witness`.

## Formalization notes

See `Papers/arxiv_2205_06467/README.md` (`## Formalization Notes`) for the sign discrepancy in
the displayed PDE for $z(t, x) = 1 - u(t, x)$ in Subsection 3.1 (`MBevaporation7.tex`, line 235)
of `arXiv:2205.06467` (updated 2022-06-16), formalized in `Papers.arxiv_2205_06467.ExcessProfile`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06467

open Filter Set Topology

/-! ### Odd BVP interface conditions and interface velocity ODE -/

section OddBvpInterface

/-- Consistency of $u_{xx}(t_0, +0) = u_x(t_0, 0)$ in `\eqref{num-interface}` with the Dirichlet
condition $u(t, 0) = 0$ and the linear reduction $u_t = -u_x + u_{xx}$ on $(0, \delta)$. -/
theorem origin_deriv2_nhdsGT_eq_deriv {u : ℝ → ℝ → ℝ} {t₀ δ uxxPos : ℝ} (hδ : 0 < δ)
    (hzero : ∀ᶠ t in 𝓝 t₀, u t 0 = 0)
    (hut_lim : Tendsto (fun y ↦ deriv (fun s ↦ u s y) t₀) (𝓝[>] 0)
      (𝓝 (deriv (fun s ↦ u s 0) t₀)))
    (hux_lim : Tendsto (deriv (u t₀)) (𝓝[>] 0) (𝓝 (deriv (u t₀) 0)))
    (huxx_lim : Tendsto (deriv (deriv (u t₀))) (𝓝[>] 0) (𝓝 uxxPos))
    (hneg : ∀ y ∈ Ioo 0 δ, u t₀ y < 0)
    (hpde : ∀ y ∈ Ioo 0 δ, modularBurgersResidual u t₀ y = 0) :
    uxxPos = deriv (u t₀) 0 := by
  have hut0 : deriv (fun s ↦ u s 0) t₀ = 0 := by
    refine (EventuallyEq.deriv_eq (hzero.mono fun s hs ↦ hs)).trans ?_
    exact deriv_const t₀ (0 : ℝ)
  have heq : (fun y ↦ deriv (fun s ↦ u s y) t₀) =ᶠ[𝓝[>] 0]
      fun y ↦ -deriv (u t₀) y + deriv (deriv (u t₀)) y := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with y hy
    refine (modularBurgersResidual_eq_zero_iff_of_eventually_neg ?_).mp (hpde y hy)
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    exact hneg z hz
  have hut_lim0 : Tendsto (fun y ↦ deriv (fun s ↦ u s y) t₀) (𝓝[>] 0) (𝓝 0) := by
    rwa [hut0] at hut_lim
  have hrhs_lim : Tendsto (fun y ↦ -deriv (u t₀) y + deriv (deriv (u t₀)) y) (𝓝[>] 0)
      (𝓝 (-deriv (u t₀) 0 + uxxPos)) := hux_lim.neg.add huxx_lim
  have h0_eq : (0 : ℝ) = -deriv (u t₀) 0 + uxxPos :=
    tendsto_nhds_unique hut_lim0 (hrhs_lim.congr' heq.symm)
  linarith

/-- Odd-symmetry specialization of `origin_deriv2_nhdsGT_eq_deriv`: spatial oddness of
$u(t, \cdot)$ near $t_0$ forces $u(t, 0) = 0$ and hence $u_{xx}(t_0, +0) = u_x(t_0, 0)$. -/
theorem origin_deriv2_nhdsGT_eq_deriv_of_odd {u : ℝ → ℝ → ℝ} {t₀ δ uxxPos : ℝ} (hδ : 0 < δ)
    (hodd : ∀ᶠ t in 𝓝 t₀, Function.Odd (u t))
    (hut_lim : Tendsto (fun y ↦ deriv (fun s ↦ u s y) t₀) (𝓝[>] 0)
      (𝓝 (deriv (fun s ↦ u s 0) t₀)))
    (hux_lim : Tendsto (deriv (u t₀)) (𝓝[>] 0) (𝓝 (deriv (u t₀) 0)))
    (huxx_lim : Tendsto (deriv (deriv (u t₀))) (𝓝[>] 0) (𝓝 uxxPos))
    (hneg : ∀ y ∈ Ioo 0 δ, u t₀ y < 0)
    (hpde : ∀ y ∈ Ioo 0 δ, modularBurgersResidual u t₀ y = 0) :
    uxxPos = deriv (u t₀) 0 := by
  have hzero : ∀ᶠ t in 𝓝 t₀, u t 0 = 0 := hodd.mono fun t ht ↦ by
    have h0 := ht 0
    rw [neg_zero] at h0
    linarith
  exact origin_deriv2_nhdsGT_eq_deriv hδ hzero hut_lim hux_lim huxx_lim hneg hpde

/-- Nonpositivity $u_x(t_0, 0) \le 0$ at the origin when $u(t_0, 0) = 0$ and $u(t_0, \cdot) < 0$
on $(0, \delta)$. -/
theorem odd_bvp_origin_deriv_nonpos {u : ℝ → ℝ → ℝ} {t₀ δ : ℝ} (hδ : 0 < δ)
    (hu0 : u t₀ 0 = 0) (hneg : ∀ x ∈ Ioo 0 δ, u t₀ x < 0)
    (hdiff : DifferentiableAt ℝ (u t₀) 0) :
    deriv (u t₀) 0 ≤ 0 :=
  deriv_left_interface_nonpos_of_neg hδ hu0 hneg hdiff

private lemma deriv_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x₀ : ℝ}
    (hmax : IsLocalMax f x₀)
    (hf_diff : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x)
    (hf'_diff : DifferentiableAt ℝ (deriv f) x₀) :
    deriv (deriv f) x₀ ≤ 0 := by
  by_contra hgt
  push Not at hgt
  have hf'0 : deriv f x₀ = 0 := hmax.deriv_eq_zero
  have hpos_slope : ∀ᶠ y in 𝓝[>] x₀, 0 < slope (deriv f) x₀ y :=
    ((hasDerivAt_iff_tendsto_slope_left_right.mp hf'_diff.hasDerivAt).2).eventually
      (Ioi_mem_nhds hgt)
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhdsWithin_iff.mp hpos_slope
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.mem_nhds_iff.mp (hmax.and hf_diff)
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hδ_le₁ : δ ≤ δ₁ := min_le_left _ _
  have hδ_le₂ : δ ≤ δ₂ := min_le_right _ _
  have hcont_Icc : ContinuousOn f (Icc x₀ (x₀ + δ / 2)) := fun x hx ↦
    (hsub₂ (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]))).2.continuousAt
      |>.continuousWithinAt
  have hdiff_Ioo : DifferentiableOn ℝ f (Ioo x₀ (x₀ + δ / 2)) := fun x hx ↦
    (hsub₂ (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
      linarith [hx.2]))).2.differentiableWithinAt
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope f (by linarith : x₀ < x₀ + δ / 2)
    hcont_Icc hdiff_Ioo
  have hc_slope_pos : 0 < slope (deriv f) x₀ c := hsub₁ ⟨Metric.mem_ball.mpr (by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hc.1.le)]; linarith [hc.2]), hc.1⟩
  rw [slope_def_field, hf'0, sub_zero] at hc_slope_pos
  have hc_deriv_pos : 0 < deriv f c :=
    (div_pos_iff_of_pos_right (sub_pos.mpr hc.1)).mp hc_slope_pos
  have hle_end : f (x₀ + δ / 2) ≤ f x₀ := (hsub₂ (Metric.mem_ball.mpr (by
    rw [Real.dist_eq, show x₀ + δ / 2 - x₀ = δ / 2 by ring, abs_of_pos (half_pos hδ)]
    linarith))).1
  have hslope_le : (f (x₀ + δ / 2) - f x₀) / (x₀ + δ / 2 - x₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

private lemma hopf_barrier_derivs (α r τ s x : ℝ) :
    let φ : ℝ → ℝ → ℝ := fun t y ↦
      Real.exp (-α * ((y - r) ^ 2 + (t - τ) ^ 2)) - Real.exp (-α * r ^ 2)
    let E : ℝ := Real.exp (-α * ((x - r) ^ 2 + (s - τ) ^ 2))
    HasDerivAt (fun t ↦ φ t x) (-2 * α * (s - τ) * E) s ∧
      HasDerivAt (φ s) (-2 * α * (x - r) * E) x ∧
      HasDerivAt (deriv (φ s)) ((4 * α ^ 2 * (x - r) ^ 2 - 2 * α) * E) x := by
  intro φ E
  have h_time : HasDerivAt (fun t ↦ φ t x) (-2 * α * (s - τ) * E) s := by
    have hsq : HasDerivAt (fun t ↦ (t - τ) ^ 2) (2 * (s - τ)) s := by
      have h1 := (hasDerivAt_pow 2 (s - τ)).comp s ((hasDerivAt_id s).sub (hasDerivAt_const s τ))
      exact h1.congr_deriv (by ring)
    have harg : HasDerivAt (fun t ↦ -α * ((x - r) ^ 2 + (t - τ) ^ 2))
        (-2 * α * (s - τ)) s :=
      (((hasDerivAt_const s ((x - r) ^ 2)).add hsq).const_mul (-α)).congr_deriv (by ring)
    exact (harg.exp.sub (hasDerivAt_const s (Real.exp (-α * r ^ 2)))).congr_deriv (by ring)
  have h_space : ∀ y, HasDerivAt (φ s)
      (-2 * α * (y - r) * Real.exp (-α * ((y - r) ^ 2 + (s - τ) ^ 2))) y := fun y ↦ by
    have hsq : HasDerivAt (fun z ↦ (z - r) ^ 2) (2 * (y - r)) y := by
      have h1 := (hasDerivAt_pow 2 (y - r)).comp y ((hasDerivAt_id y).sub (hasDerivAt_const y r))
      exact h1.congr_deriv (by ring)
    have harg : HasDerivAt (fun z ↦ -α * ((z - r) ^ 2 + (s - τ) ^ 2))
        (-2 * α * (y - r)) y :=
      ((hsq.add (hasDerivAt_const y ((s - τ) ^ 2))).const_mul (-α)).congr_deriv (by ring)
    exact (harg.exp.sub (hasDerivAt_const y (Real.exp (-α * r ^ 2)))).congr_deriv (by ring)
  have h_deriv_eq : deriv (φ s) =
      fun y ↦ -2 * α * (y - r) * Real.exp (-α * ((y - r) ^ 2 + (s - τ) ^ 2)) :=
    funext fun y ↦ (h_space y).deriv
  have h_space2 : HasDerivAt (deriv (φ s)) ((4 * α ^ 2 * (x - r) ^ 2 - 2 * α) * E) x := by
    rw [h_deriv_eq]
    have hlin : HasDerivAt (fun y ↦ -2 * α * (y - r)) (-2 * α) x :=
      (((hasDerivAt_id x).sub (hasDerivAt_const x r)).const_mul (-2 * α)).congr_deriv (by ring)
    have hsq : HasDerivAt (fun y ↦ (y - r) ^ 2) (2 * (x - r)) x := by
      have h1 := (hasDerivAt_pow 2 (x - r)).comp x ((hasDerivAt_id x).sub (hasDerivAt_const x r))
      exact h1.congr_deriv (by ring)
    have hexp : HasDerivAt (fun y ↦ Real.exp (-α * ((y - r) ^ 2 + (s - τ) ^ 2)))
        (-2 * α * (x - r) * E) x := by
      have harg : HasDerivAt (fun y ↦ -α * ((y - r) ^ 2 + (s - τ) ^ 2))
          (-2 * α * (x - r)) x :=
        ((hsq.add (hasDerivAt_const x ((s - τ) ^ 2))).const_mul (-α)).congr_deriv (by ring)
      exact harg.exp.congr_deriv (by ring)
    exact (hlin.mul hexp).congr_deriv (by ring)
  exact ⟨h_time, h_space x, h_space2⟩

/-- Parabolic Hopf boundary-point lemma at $x = 0$ for the odd three-interface BVP
`\eqref{num-Burg}`: if $u$ is $C^1$ on $(0, T) \times \mathbb{R}$ and solves the modular Burgers'
equation $u_t = -u_x + u_{xx}$ with $u(s, 0) = 0$ and $u(s, x) < 0$ on $(0, \xi(s))$ for a
continuous positive interface curve $\xi$ on $(0, T)$, then $u_x(\tau, 0) < 0$ at every interior
time $\tau \in (0, T)$. -/
theorem odd_bvp_origin_deriv_neg {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {T τ : ℝ}
    (hτ : τ ∈ Ioo 0 T)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo 0 T ×ˢ univ))
    (hξ_cont : ContinuousOn ξ (Ioo 0 T))
    (hξ_pos : ∀ s ∈ Ioo 0 T, 0 < ξ s)
    (hu_zero_0 : ∀ s ∈ Ioo 0 T, u s 0 = 0)
    (hneg : ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioo 0 (ξ s), u s x < 0)
    (huxx_diff : ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioo 0 (ξ s), DifferentiableAt ℝ (deriv (u s)) x)
    (hpde : ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioo 0 (ξ s), modularBurgersResidual u s x = 0) :
    deriv (u τ) 0 < 0 := by
  obtain ⟨hu_cont, _, _, hd_time, hd_space⟩ := contDiffOn_time_space_derivs isOpen_Ioo hu_c1
  let η := min τ (T - τ) / 2
  have hη : 0 < η := by
    have : 0 < min τ (T - τ) := lt_min hτ.1 (sub_pos.mpr hτ.2)
    positivity
  have hIcc_sub : Icc (τ - η) (τ + η) ⊆ Ioo 0 T := fun s hs ↦ by
    have hη₁ : η ≤ τ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have hη₂ : η ≤ (T - τ) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    exact ⟨by linarith [hs.1, hτ.1], by linarith [hs.2, hτ.2]⟩
  obtain ⟨s_min, hs_min, hξ_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨τ, by linarith, by linarith⟩ : (Icc (τ - η) (τ + η)).Nonempty) (hξ_cont.mono hIcc_sub)
  let m := ξ s_min
  have hm : 0 < m := hξ_pos s_min (hIcc_sub hs_min)
  let r := min (m / 2) (η / 2)
  have hr : 0 < r := lt_min (half_pos hm) (half_pos hη)
  have hr_m : 2 * r ≤ m := by linarith [min_le_left (m / 2) (η / 2)]
  have hr_η : 2 * r ≤ η := by linarith [min_le_right (m / 2) (η / 2)]
  let α := (4 + 4 * r) / r ^ 2
  have hα : 0 < α := by positivity
  let φ : ℝ → ℝ → ℝ := fun s x ↦
    Real.exp (-α * ((x - r) ^ 2 + (s - τ) ^ 2)) - Real.exp (-α * r ^ 2)
  have hq_cont : Continuous (fun p : ℝ × ℝ ↦ (p.2 - r) ^ 2 + (p.1 - τ) ^ 2) := by fun_prop
  have hφ_cont : Continuous (Function.uncurry φ) := by
    have hfn : Function.uncurry φ = fun p : ℝ × ℝ ↦
        Real.exp (-α * ((p.2 - r) ^ 2 + (p.1 - τ) ^ 2)) - Real.exp (-α * r ^ 2) := rfl
    rw [hfn]; fun_prop
  let K : Set (ℝ × ℝ) := {p | (p.2 - r) ^ 2 + (p.1 - τ) ^ 2 ≤ r ^ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ r / 2}
  let B : Set (ℝ × ℝ) := {p ∈ K | p.2 = r / 2}
  have hK_closed : IsClosed K :=
    (isClosed_le hq_cont continuous_const).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have hK_sub_box : K ⊆ Icc (τ - r) (τ + r) ×ˢ Icc 0 (r / 2) := fun p hp ↦ by
    have hsq : (p.1 - τ) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (p.2 - r), hp.1]
    have habs : |p.1 - τ| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr.le]
      exact Real.sqrt_le_sqrt hsq
    rw [abs_le] at habs
    exact ⟨⟨by linarith, by linarith⟩, ⟨hp.2.1, hp.2.2⟩⟩
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub_box
  have hK_dom : ∀ p ∈ K, p.1 ∈ Ioo 0 T ∧ p.2 < ξ p.1 := fun p hp ↦ by
    have hbox := hK_sub_box hp
    have hs_Icc : p.1 ∈ Icc (τ - η) (τ + η) := ⟨by linarith [hbox.1.1], by linarith [hbox.1.2]⟩
    have hm_le : m ≤ ξ p.1 := hξ_min hs_Icc
    exact ⟨hIcc_sub hs_Icc, by linarith [hp.2.2]⟩
  have hB_compact : IsCompact B :=
    hK_compact.of_isClosed_subset
      (hK_closed.inter (isClosed_eq continuous_snd continuous_const)) fun _ hp ↦ hp.1
  have hB_ne : B.Nonempty := ⟨(τ, r / 2), ⟨⟨by nlinarith, by linarith, le_rfl⟩, rfl⟩⟩
  have hu_cont_K : ContinuousOn (Function.uncurry u) K :=
    hu_cont.mono fun p hp ↦ ⟨(hK_dom p hp).1, mem_univ p.2⟩
  obtain ⟨p_B, hp_B, hMB⟩ := hB_compact.exists_isMaxOn hB_ne (hu_cont_K.mono fun _ hp ↦ hp.1)
  have hMB_neg : u p_B.1 p_B.2 < 0 := by
    have hdom := hK_dom p_B hp_B.1
    exact hneg p_B.1 hdom.1 p_B.2 ⟨by linarith [hp_B.2], hdom.2⟩
  let ε := -(u p_B.1 p_B.2) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hφ_le_one : ∀ p : ℝ × ℝ, φ p.1 p.2 ≤ 1 := fun p ↦ by
    have hexp_le : Real.exp (-α * ((p.2 - r) ^ 2 + (p.1 - τ) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (p.2 - r), sq_nonneg (p.1 - τ)])
    have hexp_pos : 0 < Real.exp (-α * r ^ 2) := Real.exp_pos _
    dsimp [φ]; linarith
  let h : ℝ → ℝ → ℝ := fun s x ↦ u s x + ε * φ s x
  have hh_cont : ContinuousOn (Function.uncurry h) K :=
    hu_cont_K.add (continuousOn_const.mul hφ_cont.continuousOn)
  have hK_ne : K.Nonempty := ⟨(τ, 0), by nlinarith, le_rfl, by linarith⟩
  obtain ⟨p₀, hp₀, hp₀_max⟩ := hK_compact.exists_isMaxOn hK_ne hh_cont
  have hmax_nonpos : h p₀.1 p₀.2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hdom₀ := hK_dom p₀ hp₀
    have hx₀_lt_half : p₀.2 < r / 2 := lt_of_le_of_ne hp₀.2.2 fun heq ↦ by
      have hu_le : u p₀.1 p₀.2 ≤ u p_B.1 p_B.2 := hMB ⟨hp₀, heq⟩
      have hφ_le := hφ_le_one p₀
      dsimp [h, ε] at hpos; nlinarith
    have hrad_lt : (p₀.2 - r) ^ 2 + (p₀.1 - τ) ^ 2 < r ^ 2 := lt_of_le_of_ne hp₀.1 fun heq ↦ by
      have hφ0 : φ p₀.1 p₀.2 = 0 := by dsimp [φ]; rw [heq]; ring
      have hu_le : u p₀.1 p₀.2 ≤ 0 := by
        rcases hp₀.2.1.eq_or_lt with h0 | hxpos
        · rw [← h0, hu_zero_0 p₀.1 hdom₀.1]
        · exact (hneg p₀.1 hdom₀.1 p₀.2 ⟨hxpos, hdom₀.2⟩).le
      dsimp [h] at hpos; rw [hφ0] at hpos; linarith
    have hx₀_pos : 0 < p₀.2 := lt_of_le_of_ne hp₀.2.1 fun h0 ↦ by
      rw [← h0] at hrad_lt; nlinarith [sq_nonneg (p₀.1 - τ)]
    let U : Set (ℝ × ℝ) := {p | (p.2 - r) ^ 2 + (p.1 - τ) ^ 2 < r ^ 2 ∧ 0 < p.2 ∧ p.2 < r / 2}
    have hU_open : IsOpen U :=
      (isOpen_lt hq_cont continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const))
    have hp₀_U : p₀ ∈ U := ⟨hrad_lt, hx₀_pos, hx₀_lt_half⟩
    have hU_sub : U ⊆ K := fun _ hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
    have hmax_time : IsLocalMax (fun s ↦ h s p₀.2) p₀.1 := by
      have hnhd : {s | (s, p₀.2) ∈ U} ∈ 𝓝 p₀.1 :=
        (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
          (hU_open.mem_nhds hp₀_U)
      filter_upwards [hnhd] with s hs
      exact hp₀_max (hU_sub hs)
    have hmax_space : IsLocalMax (h p₀.1) p₀.2 := by
      have hnhd : {x | (p₀.1, x) ∈ U} ∈ 𝓝 p₀.2 :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (hU_open.mem_nhds hp₀_U)
      filter_upwards [hnhd] with x hx
      exact hp₀_max (hU_sub hx)
    obtain ⟨hφ_t, hφ_x, hφ_xx⟩ := hopf_barrier_derivs α r τ p₀.1 p₀.2
    have hht : deriv (fun s ↦ h s p₀.2) p₀.1 = 0 := hmax_time.deriv_eq_zero
    have hhx : deriv (h p₀.1) p₀.2 = 0 := hmax_space.deriv_eq_zero
    have hh_space_eq : ∀ x, HasDerivAt (h p₀.1)
        (deriv (u p₀.1) x + ε * deriv (φ p₀.1) x) x := fun x ↦ by
      have hφx := (hopf_barrier_derivs α r τ p₀.1 x).2.1
      exact ((hd_space p₀.1 hdom₀.1 x).add (hφx.const_mul ε)).congr_deriv (by rw [hφx.deriv])
    have hh_deriv_fn : deriv (h p₀.1) = fun x ↦ deriv (u p₀.1) x + ε * deriv (φ p₀.1) x :=
      funext fun x ↦ (hh_space_eq x).deriv
    have hh_xx_at : HasDerivAt (deriv (h p₀.1))
        (deriv (deriv (u p₀.1)) p₀.2 +
          ε * ((4 * α ^ 2 * (p₀.2 - r) ^ 2 - 2 * α) *
            Real.exp (-α * ((p₀.2 - r) ^ 2 + (p₀.1 - τ) ^ 2)))) p₀.2 := by
      rw [hh_deriv_fn]
      exact (huxx_diff p₀.1 hdom₀.1 p₀.2 ⟨hx₀_pos, hdom₀.2⟩).hasDerivAt.add (hφ_xx.const_mul ε)
    have hhxx_nonpos : deriv (deriv (h p₀.1)) p₀.2 ≤ 0 :=
      deriv_deriv_nonpos_of_isLocalMax hmax_space
        (Eventually.of_forall fun x ↦ (hh_space_eq x).differentiableAt)
        hh_xx_at.differentiableAt
    have hht_val : deriv (fun s ↦ h s p₀.2) p₀.1 =
        deriv (fun s ↦ u s p₀.2) p₀.1 +
          ε * (-2 * α * (p₀.1 - τ) * Real.exp (-α * ((p₀.2 - r) ^ 2 + (p₀.1 - τ) ^ 2))) :=
      ((hd_time p₀.1 hdom₀.1 p₀.2).add (hφ_t.const_mul ε)).deriv
    have hhx_val : deriv (h p₀.1) p₀.2 =
        deriv (u p₀.1) p₀.2 +
          ε * (-2 * α * (p₀.2 - r) * Real.exp (-α * ((p₀.2 - r) ^ 2 + (p₀.1 - τ) ^ 2))) :=
      ((hd_space p₀.1 hdom₀.1 p₀.2).add (hφ_x.const_mul ε)).deriv
    have hhxx_val : deriv (deriv (h p₀.1)) p₀.2 =
        deriv (deriv (u p₀.1)) p₀.2 +
          ε * ((4 * α ^ 2 * (p₀.2 - r) ^ 2 - 2 * α) *
            Real.exp (-α * ((p₀.2 - r) ^ 2 + (p₀.1 - τ) ^ 2))) := hh_xx_at.deriv
    have hpde₀ : deriv (fun s ↦ u s p₀.2) p₀.1 =
        -deriv (u p₀.1) p₀.2 + deriv (deriv (u p₀.1)) p₀.2 := by
      refine (modularBurgersResidual_eq_zero_iff_of_eventually_neg ?_).mp
        (hpde p₀.1 hdom₀.1 p₀.2 ⟨hx₀_pos, hdom₀.2⟩)
      filter_upwards [Ioo_mem_nhds hx₀_pos hdom₀.2] with y hy
      exact hneg p₀.1 hdom₀.1 y hy
    let E₀ := Real.exp (-α * ((p₀.2 - r) ^ 2 + (p₀.1 - τ) ^ 2))
    have hE₀_pos : 0 < E₀ := Real.exp_pos _
    have hbox₀ := hK_sub_box hp₀
    have hquad_ge : r ^ 2 / 4 ≤ (p₀.2 - r) ^ 2 := by nlinarith [hp₀.2.2]
    have hα_mul : 2 * α * (r ^ 2 / 4) = 2 + 2 * r := by
      dsimp [α]; field_simp [hr.ne']
    have hinner_ge : 1 ≤ 2 * α * (p₀.2 - r) ^ 2 - 1 + (p₀.2 - r) + (p₀.1 - τ) := by
      have h1 : 2 + 2 * r ≤ 2 * α * (p₀.2 - r) ^ 2 := by nlinarith
      linarith [hp₀.2.1, hbox₀.1.1]
    have hop_pos : 0 < ε * (2 * α * E₀ * (2 * α * (p₀.2 - r) ^ 2 - 1 + (p₀.2 - r) + (p₀.1 - τ))) :=
      mul_pos hε (mul_pos (mul_pos (mul_pos two_pos hα) hE₀_pos) (by linarith))
    have hop_eq : deriv (deriv (h p₀.1)) p₀.2 - deriv (h p₀.1) p₀.2 -
        deriv (fun s ↦ h s p₀.2) p₀.1 =
        ε * (2 * α * E₀ * (2 * α * (p₀.2 - r) ^ 2 - 1 + (p₀.2 - r) + (p₀.1 - τ))) := by
      rw [hhxx_val, hhx_val, hht_val, hpde₀]; dsimp [E₀]; ring
    linarith
  have hh_le_zero : ∀ p ∈ K, h p.1 p.2 ≤ 0 := fun p hp ↦ (hp₀_max hp).trans hmax_nonpos
  have hh_τ0 : h τ 0 = 0 := by
    dsimp [h, φ]
    rw [hu_zero_0 τ hτ, show (0 - r) ^ 2 + (τ - τ) ^ 2 = r ^ 2 by ring]
    ring
  have hφ_x0 := (hopf_barrier_derivs α r τ τ 0).2.1
  have hh_diff0 : HasDerivAt (h τ)
      (deriv (u τ) 0 + ε * (-2 * α * (0 - r) * Real.exp (-α * ((0 - r) ^ 2 + (τ - τ) ^ 2)))) 0 :=
    (hd_space τ hτ 0).add (hφ_x0.const_mul ε)
  have hh_deriv0_nonpos : deriv (u τ) 0 +
      ε * (-2 * α * (0 - r) * Real.exp (-α * ((0 - r) ^ 2 + (τ - τ) ^ 2))) ≤ 0 := by
    refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hh_diff0).2 ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with x hx
    rw [slope_def_field, hh_τ0, sub_zero, sub_zero]
    have hxK : (τ, x) ∈ K := ⟨by nlinarith [hx.1, hx.2], hx.1.le, hx.2.le⟩
    exact div_nonpos_of_nonpos_of_nonneg (hh_le_zero (τ, x) hxK) hx.1.le
  have hbar_pos : 0 < ε * (2 * α * r * Real.exp (-α * r ^ 2)) := by positivity
  have hsimp : -2 * α * (0 - r) * Real.exp (-α * ((0 - r) ^ 2 + (τ - τ) ^ 2)) =
      2 * α * r * Real.exp (-α * r ^ 2) := by
    have : (0 - r) ^ 2 + (τ - τ) ^ 2 = r ^ 2 := by ring
    rw [this]; ring
  rw [hsimp] at hh_deriv0_nonpos
  linarith

/-- Nonnegativity $0 \le u_x(t_0, \xi(t_0))$ and second-derivative jump condition
$[u_{xx}]^+_-(t_0, \xi(t_0)) = -2 u_x(t_0, \xi(t_0))$ of `\eqref{num-interface}` across a
negative-to-positive interface $\xi(t_0)$. -/
theorem odd_bvp_interface_deriv2_jump {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ}
    {t₀ uxxPos uxxNeg : ℝ}
    (hux_diff : DifferentiableAt ℝ (u t₀) (ξ t₀))
    (hux_cont : ContinuousAt (deriv (u t₀)) (ξ t₀))
    (hut_cont : ContinuousAt (fun y ↦ deriv (fun s ↦ u s y) t₀) (ξ t₀))
    (huxx_pos : Tendsto (deriv (deriv (u t₀))) (𝓝[>] (ξ t₀)) (𝓝 uxxPos))
    (huxx_neg : Tendsto (deriv (deriv (u t₀))) (𝓝[<] (ξ t₀)) (𝓝 uxxNeg))
    (hsign_neg : ∀ᶠ y in 𝓝[<] (ξ t₀), u t₀ y < 0)
    (hsign_pos : ∀ᶠ y in 𝓝[>] (ξ t₀), 0 < u t₀ y)
    (hpde_neg : ∀ᶠ y in 𝓝[<] (ξ t₀), modularBurgersResidual u t₀ y = 0)
    (hpde_pos : ∀ᶠ y in 𝓝[>] (ξ t₀), modularBurgersResidual u t₀ y = 0) :
    0 ≤ deriv (u t₀) (ξ t₀) ∧ uxxPos - uxxNeg = -2 * deriv (u t₀) (ξ t₀) := by
  have hjump := interface_deriv2_jump_of_continuousAt_timeDeriv hux_diff hux_cont hut_cont
    huxx_pos huxx_neg (Or.inl ⟨hsign_neg, hsign_pos⟩) hpde_neg hpde_pos
  have huξ : u t₀ (ξ t₀) = 0 := by
    have hlt_le : u t₀ (ξ t₀) ≤ 0 := le_of_tendsto
      (hux_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hsign_neg.mono fun _ hy ↦ hy.le)
    have hge_zero : 0 ≤ u t₀ (ξ t₀) := ge_of_tendsto
      (hux_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hsign_pos.mono fun _ hy ↦ hy.le)
    linarith
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hsign_neg
  have hslope : 0 ≤ deriv (u t₀) (ξ t₀) := deriv_right_interface_nonneg_of_neg
    (by linarith : ξ t₀ - δ < ξ t₀) huξ
    (fun y hy ↦ hsub ⟨Metric.mem_ball.mpr
      (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2)]; linarith [hy.1]), hy.2⟩)
    hux_diff
  rw [abs_of_nonneg hslope] at hjump
  exact ⟨hslope, hjump⟩

/-- Moving-interface ODE `\eqref{dynamics-interface}`: when $u(t, \xi(t)) = 0$ near $t_0$ and
$u_x(t_0, \xi(t_0)) > 0$, $\xi'(t_0) = -1 - u_{xx}(t_0, \xi(t_0)+0)/u_x(t_0, \xi(t_0))$
$= 1 - u_{xx}(t_0, \xi(t_0)-0)/u_x(t_0, \xi(t_0))$. -/
theorem interface_deriv_eq_of_odd_bvp {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ}
    {t₀ ξ' uxxPos uxxNeg : ℝ}
    (hu_diff : DifferentiableAt ℝ (Function.uncurry u) (t₀, ξ t₀))
    (hξ : HasDerivAt ξ ξ' t₀)
    (hzero : ∀ᶠ t in 𝓝 t₀, u t (ξ t) = 0)
    (hux_cont : ContinuousAt (deriv (u t₀)) (ξ t₀))
    (hut_cont : ContinuousAt (fun y ↦ deriv (fun s ↦ u s y) t₀) (ξ t₀))
    (huxx_pos : Tendsto (deriv (deriv (u t₀))) (𝓝[>] (ξ t₀)) (𝓝 uxxPos))
    (huxx_neg : Tendsto (deriv (deriv (u t₀))) (𝓝[<] (ξ t₀)) (𝓝 uxxNeg))
    (hsign_neg : ∀ᶠ y in 𝓝[<] (ξ t₀), u t₀ y < 0)
    (hsign_pos : ∀ᶠ y in 𝓝[>] (ξ t₀), 0 < u t₀ y)
    (hpde_neg : ∀ᶠ y in 𝓝[<] (ξ t₀), modularBurgersResidual u t₀ y = 0)
    (hpde_pos : ∀ᶠ y in 𝓝[>] (ξ t₀), modularBurgersResidual u t₀ y = 0)
    (hslope_pos : 0 < deriv (u t₀) (ξ t₀)) :
    ξ' = -1 - uxxPos / deriv (u t₀) (ξ t₀) ∧
      ξ' = 1 - uxxNeg / deriv (u t₀) (ξ t₀) := by
  let w : ℝ → ℝ → ℝ := fun x t ↦ u t x
  have hw_eq : Function.uncurry w = (Function.uncurry u) ∘ fun p : ℝ × ℝ ↦ (p.2, p.1) := rfl
  have hw_diff : DifferentiableAt ℝ (Function.uncurry w) (ξ t₀, t₀) := by
    rw [hw_eq]
    exact hu_diff.comp (ξ t₀, t₀) (differentiableAt_snd.prodMk differentiableAt_fst)
  have hchain : deriv (fun t ↦ u t (ξ t₀)) t₀ = -ξ' * deriv (u t₀) (ξ t₀) := by
    simpa [w] using deriv_time_eq_neg_mul_deriv_space_of_eq_zero hw_diff hξ hzero
  have heq_pos : (fun y ↦ deriv (fun s ↦ u s y) t₀) =ᶠ[𝓝[>] (ξ t₀)]
      fun y ↦ deriv (u t₀) y + deriv (deriv (u t₀)) y := by
    obtain ⟨U, hU_open, hξU, hU_sub⟩ := mem_nhdsWithin.mp hsign_pos
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hξU), self_mem_nhdsWithin, hpde_pos] with
      y hyU hygt hpde
    refine (modularBurgersResidual_eq_zero_iff_of_eventually_pos ?_).mp hpde
    filter_upwards [(hU_open.inter isOpen_Ioi).mem_nhds ⟨hyU, hygt⟩] with z hz
    exact hU_sub hz
  have heq_neg : (fun y ↦ deriv (fun s ↦ u s y) t₀) =ᶠ[𝓝[<] (ξ t₀)]
      fun y ↦ -deriv (u t₀) y + deriv (deriv (u t₀)) y := by
    obtain ⟨U, hU_open, hξU, hU_sub⟩ := mem_nhdsWithin.mp hsign_neg
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hξU), self_mem_nhdsWithin, hpde_neg] with
      y hyU hylt hpde
    refine (modularBurgersResidual_eq_zero_iff_of_eventually_neg ?_).mp hpde
    filter_upwards [(hU_open.inter isOpen_Iio).mem_nhds ⟨hyU, hylt⟩] with z hz
    exact hU_sub hz
  have hut_pos : deriv (fun t ↦ u t (ξ t₀)) t₀ = deriv (u t₀) (ξ t₀) + uxxPos :=
    tendsto_nhds_unique (hut_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (((hux_cont.tendsto.mono_left nhdsWithin_le_nhds).add huxx_pos).congr' heq_pos.symm)
  have hut_neg : deriv (fun t ↦ u t (ξ t₀)) t₀ = -deriv (u t₀) (ξ t₀) + uxxNeg :=
    tendsto_nhds_unique (hut_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (((hux_cont.tendsto.mono_left nhdsWithin_le_nhds).neg.add huxx_neg).congr' heq_neg.symm)
  have hne : deriv (u t₀) (ξ t₀) ≠ 0 := hslope_pos.ne'
  constructor
  · have h1 : -ξ' * deriv (u t₀) (ξ t₀) = deriv (u t₀) (ξ t₀) + uxxPos := hchain.symm.trans hut_pos
    field_simp [hne]
    linarith
  · have h2 : -ξ' * deriv (u t₀) (ξ t₀) = -deriv (u t₀) (ξ t₀) + uxxNeg :=
      hchain.symm.trans hut_neg
    field_simp [hne]
    linarith

/-- Odd-symmetry three-interface sign profile (`MBevaporation7.tex:192-193`, Figure `fig-data`). -/
theorem odd_three_interfaces {u : ℝ → ℝ} {ξ : ℝ} (hodd : Function.Odd u) (hξ : 0 < ξ)
    (hu_ξ : u ξ = 0) (hneg : ∀ x ∈ Ioo 0 ξ, u x < 0) (hpos : ∀ x ∈ Ioi ξ, 0 < u x) :
    -ξ < 0 ∧ 0 < ξ ∧ u (-ξ) = 0 ∧ u 0 = 0 ∧ u ξ = 0 ∧
      (∀ x < -ξ, u x < 0) ∧ (∀ x ∈ Ioo (-ξ) 0, 0 < u x) :=
  ⟨neg_neg_of_pos hξ, hξ, by rw [hodd ξ, hu_ξ, neg_zero], hodd.map_zero, hu_ξ,
    fun x hx ↦ by linarith [hpos (-x) (lt_neg.mp hx), hodd x],
    fun x hx ↦ by linarith [hneg (-x) ⟨neg_pos.mpr hx.2, neg_lt.mp hx.1⟩, hodd x]⟩

/-- Unconditional non-vacuity witness for `odd_bvp_origin_deriv_neg`. -/
theorem odd_bvp_origin_deriv_neg_witness :
    let u : ℝ → ℝ → ℝ := fun s x ↦ -Real.exp (-(5 / 4 : ℝ) * s) * Real.exp (x / 2) * Real.sin x
    let ξ : ℝ → ℝ := fun _ ↦ Real.pi
    (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ ContDiffOn ℝ 1 (Function.uncurry u) (Ioo (0 : ℝ) 1 ×ˢ univ) ∧
      ContinuousOn ξ (Ioo (0 : ℝ) 1) ∧ (∀ s ∈ Ioo (0 : ℝ) 1, 0 < ξ s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, u s 0 = 0) ∧ (∀ s ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo 0 (ξ s), u s x < 0) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo 0 (ξ s), DifferentiableAt ℝ (deriv (u s)) x) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo 0 (ξ s), modularBurgersResidual u s x = 0) ∧
      deriv (u (1 / 2)) 0 < 0 := by
  intro u ξ
  have hτ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo (0 : ℝ) 1 ×ˢ univ) :=
    (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).neg.mul (Real.contDiff_exp.comp
      (contDiff_snd.div_const 2))).mul (Real.contDiff_sin.comp contDiff_snd)).contDiffOn
  have hneg : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo 0 (ξ s), u s x < 0 := fun _ _ _ hx ↦
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _))
      (Real.exp_pos _)) (Real.sin_pos_of_mem_Ioo hx)
  have hexp := fun s x ↦
    ((hasDerivAt_id x).div_const (2 : ℝ)).exp.const_mul (-Real.exp (-(5 / 4 : ℝ) * s))
  have hx1 : ∀ s x, HasDerivAt (u s) (-Real.exp (-(5 / 4 : ℝ) * s) * Real.exp (x / 2) *
      ((1 / 2 : ℝ) * Real.sin x + Real.cos x)) x := fun s x ↦
    ((hexp s x).mul (Real.hasDerivAt_sin x)).congr_deriv (by dsimp; ring)
  have hx2 : ∀ s x, HasDerivAt (deriv (u s)) (-Real.exp (-(5 / 4 : ℝ) * s) *
      Real.exp (x / 2) * (-(3 / 4 : ℝ) * Real.sin x + Real.cos x)) x := fun s x ↦ by
    rw [funext fun y ↦ (hx1 s y).deriv]
    exact ((hexp s x).mul (((Real.hasDerivAt_sin x).const_mul (1 / 2 : ℝ)).add
      (Real.hasDerivAt_cos x))).congr_deriv (by dsimp; ring)
  have hpde : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo 0 (ξ s), modularBurgersResidual u s x = 0 :=
    fun s hs x hx ↦ by
      have ht : HasDerivAt (fun t ↦ u t x) ((5 / 4 : ℝ) * Real.exp (-(5 / 4 : ℝ) * s) *
          Real.exp (x / 2) * Real.sin x) s := ((((hasDerivAt_id s).const_mul
        (-(5 / 4 : ℝ))).exp.neg.mul_const (Real.exp (x / 2))).mul_const (Real.sin x)).congr_deriv
        (by dsimp; ring)
      rw [modularBurgersResidual_eq_zero_iff_of_eventually_neg
        (by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact hneg s hs y hy),
        ht.deriv, (hx1 s x).deriv, (hx2 s x).deriv]; ring
  exact ⟨hτ, hu_c1, continuousOn_const, fun _ _ ↦ Real.pi_pos, fun s _ ↦ by simp [u], hneg,
    fun s _ x _ ↦ (hx2 s x).differentiableAt, hpde, odd_bvp_origin_deriv_neg hτ hu_c1
      continuousOn_const (fun _ _ ↦ Real.pi_pos) (fun s _ ↦ by simp [u]) hneg
      (fun s _ x _ ↦ (hx2 s x).differentiableAt) hpde⟩

/-- Unconditional non-vacuity witness for `interface_deriv_eq_of_odd_bvp`. -/
theorem interface_deriv_eq_of_odd_bvp_witness :
    let u : ℝ → ℝ → ℝ := viscousShockWave 1 (-1) 0
    let ξ : ℝ → ℝ := fun _ ↦ 0
    DifferentiableAt ℝ (Function.uncurry u) (0, ξ 0) ∧ HasDerivAt ξ 0 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), u t (ξ t) = 0) ∧ ContinuousAt (deriv (u 0)) (ξ 0) ∧
      ContinuousAt (fun y ↦ deriv (fun s ↦ u s y) 0) (ξ 0) ∧
      Tendsto (deriv (deriv (u 0))) (𝓝[>] (ξ 0)) (𝓝 (-1)) ∧
      Tendsto (deriv (deriv (u 0))) (𝓝[<] (ξ 0)) (𝓝 1) ∧
      (∀ᶠ y in 𝓝[<] (ξ 0), u 0 y < 0) ∧ (∀ᶠ y in 𝓝[>] (ξ 0), 0 < u 0 y) ∧
      (∀ᶠ y in 𝓝[<] (ξ 0), modularBurgersResidual u 0 y = 0) ∧
      (∀ᶠ y in 𝓝[>] (ξ 0), modularBurgersResidual u 0 y = 0) ∧ 0 < deriv (u 0) (ξ 0) ∧
      ((0 : ℝ) = -1 - (-1 : ℝ) / deriv (u 0) (ξ 0) ∧
        (0 : ℝ) = 1 - (1 : ℝ) / deriv (u 0) (ξ 0)) := by
  intro u ξ
  have hs : ∀ s, u s = viscousShockProfile 1 (-1) 0 := fun s ↦ by
    ext y; simp [u, viscousShockWave_apply, viscousShockSpeed_neg_self]
  have hd : DifferentiableAt ℝ (Function.uncurry u) (0, ξ 0) :=
    (contDiff_viscousShockWave (by norm_num) (by norm_num) 0).differentiable one_ne_zero _
  have hux : ContinuousAt (deriv (u 0)) (ξ 0) := (hs 0).symm ▸ (contDiff_one_iff_deriv.mp
    (contDiff_viscousShockProfile (by norm_num) (by norm_num) 0)).2.continuousAt
  have hut : ContinuousAt (fun y ↦ deriv (fun s ↦ u s y) 0) (ξ 0) := by
    simp only [hs, deriv_const]; exact continuous_const.continuousAt
  have hcs : viscousShockSpeed 1 (-1) = 0 := viscousShockSpeed_neg_self 1
  have hxp : Tendsto (deriv (deriv (u 0))) (𝓝[>] (ξ 0)) (𝓝 (-1)) := by
    simpa [hs 0, hcs] using tendsto_deriv2_viscousShockProfile_nhdsGT 1 (-1) 0
  have hxn : Tendsto (deriv (deriv (u 0))) (𝓝[<] (ξ 0)) (𝓝 1) := by
    simpa [hs 0, hcs] using tendsto_deriv2_viscousShockProfile_nhdsLT 1 (-1) 0
  have hsn : ∀ᶠ y in 𝓝[<] (ξ 0), u 0 y < 0 := eventually_nhdsWithin_of_forall fun y hy ↦
    (hs 0).symm ▸ viscousShockProfile_neg_of_lt (by norm_num) (by norm_num) hy
  have hsp : ∀ᶠ y in 𝓝[>] (ξ 0), 0 < u 0 y := eventually_nhdsWithin_of_forall fun y hy ↦
    (hs 0).symm ▸ viscousShockProfile_pos_of_gt (by norm_num) (by norm_num) hy
  have hpde : ∀ y ≠ 0, modularBurgersResidual u 0 y = 0 := fun y hy ↦
    modularBurgersResidual_viscousShockWave_eq_zero (by norm_num) (by norm_num) 0 0 y
      (by simpa [hcs] using hy)
  have hpn : ∀ᶠ y in 𝓝[<] (ξ 0), modularBurgersResidual u 0 y = 0 :=
    eventually_nhdsWithin_of_forall fun y hy ↦ hpde y (by simpa [ξ] using hy.ne)
  have hpp : ∀ᶠ y in 𝓝[>] (ξ 0), modularBurgersResidual u 0 y = 0 :=
    eventually_nhdsWithin_of_forall fun y hy ↦ hpde y (by simpa [ξ] using hy.ne')
  have hsl : 0 < deriv (u 0) (ξ 0) :=
    (hs 0).symm ▸ deriv_viscousShockProfile_pos (by norm_num) (by norm_num) 0 0
  have hz : ∀ᶠ t in 𝓝 (0 : ℝ), u t (ξ t) = 0 :=
    Eventually.of_forall fun t : ℝ ↦ show u t (ξ t) = 0 by simp [hs t, ξ]
  exact ⟨hd, hasDerivAt_const 0 0, hz, hux, hut, hxp, hxn, hsn, hsp, hpn, hpp, hsl,
    interface_deriv_eq_of_odd_bvp hd (hasDerivAt_const 0 0) hz hux hut hxp hxn hsn hsp hpn hpp hsl⟩

end OddBvpInterface

end Papers.arxiv_2205_06467
