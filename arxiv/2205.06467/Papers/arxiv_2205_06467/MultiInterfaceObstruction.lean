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

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nonexistence of Multi-Interface Traveling Shocks and Explicit Linear BVP Witness

This module proves the two structural obstruction consequences of the energy dissipation
identity in Section 2 of Pelinovsky and de Rijk
(`arXiv:2205.06467`): nonexistence of traveling viscous shocks with multiple interfaces, and
impossibility of dynamically nucleating a compact nonzero inter-interface region from zero initial
energy, together with the explicit smooth PDE witness $u(t, x) = e^{-5t/4} e^{-x/2} \sin x$.

## Main declarations

* `Papers.arxiv_2205_06467.not_exists_multiInterface_travelingShock`,
  `Papers.arxiv_2205_06467.not_exists_multiInterface_travelingShock_ode`: nonexistence of a
  $C^1$ traveling viscous shock with two consecutive interfaces $\xi_1 < \xi_2$ in both the
  space-time PDE and traveling-wave ODE formulations.
* `Papers.arxiv_2205_06467.no_dynamic_compact_region_formation`: impossibility of dynamically
  forming a compact nonzero inter-interface region from zero initial energy.
* `Papers.arxiv_2205_06467.dampedSineSolution`,
  `Papers.arxiv_2205_06467.modularBurgersResidual_dampedSineSolution`,
  `Papers.arxiv_2205_06467.hasDerivAt_compactIntervalMass_dampedSineSolution`,
  `Papers.arxiv_2205_06467.hasDerivAt_compactIntervalEnergy_dampedSineSolution`,
  `Papers.arxiv_2205_06467.strictAntiOn_compactIntervalEnergy_dampedSineSolution`: explicit
  smooth solution witnessing the linear inter-interface boundary-value problem `\eqref{lin-Bur}`,
  mass balance `\eqref{reduction-1}`, and strict $L^2$-energy dissipation `\eqref{reduction-2}`.

## Source correspondence

- Paper: Dmitry E. Pelinovsky and Björn de Rijk, *Extinction of multiple shocks in the modular
  Burgers' equation* (`MBevaporation7.tex`, `arXiv:2205.06467`, updated 2022-06-16, Section 2
  `\label{sec-3}`).
- `\label{reduction-2}` consequences: `not_exists_multiInterface_travelingShock`,
  `not_exists_multiInterface_travelingShock_ode`, `no_dynamic_compact_region_formation`.
- `\label{lin-Bur}`, `\label{reduction-2}` witness: `dampedSineSolution`,
  `modularBurgersResidual_dampedSineSolution`, `hasDerivAt_compactIntervalMass_dampedSineSolution`,
  `hasDerivAt_compactIntervalEnergy_dampedSineSolution`,
  `strictAntiOn_compactIntervalEnergy_dampedSineSolution`.

## Formalization notes

See `Papers/arxiv_2205_06467/README.md` (`## Formalization Notes`) for the sign discrepancy in
the displayed PDE for $z(t, x) = 1 - u(t, x)$ in Subsection 3.1 (`MBevaporation7.tex`, line 235)
of `arXiv:2205.06467` (updated 2022-06-16).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06467

open Filter MeasureTheory Set Topology

/-! ### Nonexistence of multi-interface traveling shocks and dynamic non-formation -/

section Obstructions

/-- Nonexistence of traveling viscous shocks with multiple interfaces: there is no $C^1(\mathbb{R})$
traveling-wave profile $U$ and wave speed $c \in \mathbb{R}$ possessing two consecutive interfaces
$\xi_1 < \xi_2$ ($U(\xi_1) = U(\xi_2) = 0$ and $U(\xi) \neq 0$ for $\xi \in (\xi_1, \xi_2)$) such
that $u(t, x) = U(x - c t)$ solves the modular Burgers' equation between the moving interfaces. -/
theorem not_exists_multiInterface_travelingShock :
    ¬∃ (U : ℝ → ℝ) (c ξ₁ ξ₂ : ℝ),
      ξ₁ < ξ₂ ∧
      ContDiff ℝ 1 U ∧
      U ξ₁ = 0 ∧
      U ξ₂ = 0 ∧
      (∀ ξ ∈ Ioo ξ₁ ξ₂, U ξ ≠ 0) ∧
      (∀ ξ ∈ Ioo ξ₁ ξ₂, DifferentiableAt ℝ (deriv U) ξ) ∧
      (∀ t : ℝ, ∀ x ∈ Ioo (ξ₁ + c * t) (ξ₂ + c * t),
        modularBurgersResidual (fun s y ↦ U (y - c * s)) t x = 0) := by
  rintro ⟨U, c, ξ₁, ξ₂, hξ, hU_c1, hU₁, hU₂, hU_ne, hU''_diff, hpde⟩
  let u : ℝ → ℝ → ℝ := fun t x ↦ U (x - c * t)
  let r₁ : ℝ → ℝ := fun t ↦ ξ₁ + c * t
  let r₂ : ℝ → ℝ := fun t ↦ ξ₂ + c * t
  have hu_c1 : ContDiff ℝ 1 (Function.uncurry u) :=
    hU_c1.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst))
  have hU_diff : Differentiable ℝ U := (contDiff_one_iff_deriv.mp hU_c1).1
  have hux_eq : ∀ t : ℝ, deriv (u t) = fun x ↦ deriv U (x - c * t) := by
    intro t
    ext x
    have hinner : HasDerivAt (fun y ↦ y - c * t) 1 x :=
      ((hasDerivAt_id x).sub (hasDerivAt_const x (c * t))).congr_deriv (by ring)
    have hcomp := (hU_diff (x - c * t)).hasDerivAt.comp x hinner
    have heq : u t = U ∘ fun y ↦ y - c * t := rfl
    rw [heq, hcomp.deriv, mul_one]
  have hr₁_diff : DifferentiableOn ℝ r₁ (Ioo (-1) 2) := fun t _ ↦
    ((hasDerivAt_const t ξ₁).add
      ((hasDerivAt_id t).const_mul c)).differentiableAt.differentiableWithinAt
  have hr₂_diff : DifferentiableOn ℝ r₂ (Ioo (-1) 2) := fun t _ ↦
    ((hasDerivAt_const t ξ₂).add
      ((hasDerivAt_id t).const_mul c)).differentiableAt.differentiableWithinAt
  have hanti := strictAntiOn_compactIntervalEnergy (t₀ := -1) (t₁ := 2)
    hu_c1.contDiffOn hr₁_diff hr₂_diff
    (fun t _ ↦ by dsimp [r₁, r₂]; linarith)
    (fun t _ ↦ by dsimp [u, r₁]; ring_nf; exact hU₁)
    (fun t _ ↦ by dsimp [u, r₂]; ring_nf; exact hU₂)
    (fun t _ x hx ↦ by
      dsimp [r₁, r₂] at hx
      exact hU_ne (x - c * t) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun t _ x hx ↦ by
      dsimp [r₁, r₂] at hx
      rw [hux_eq t]
      have hinner : HasDerivAt (fun y ↦ y - c * t) 1 x :=
        ((hasDerivAt_id x).sub (hasDerivAt_const x (c * t))).congr_deriv (by ring)
      exact ((hU''_diff (x - c * t) ⟨by linarith [hx.1], by linarith [hx.2]⟩).hasDerivAt.comp
        x hinner).differentiableAt)
    (fun t _ x hx ↦ hpde t x hx)
  have hstrict : compactIntervalEnergy u r₁ r₂ 1 < compactIntervalEnergy u r₁ r₂ 0 :=
    hanti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hconst : ∀ t : ℝ, compactIntervalEnergy u r₁ r₂ t = ∫ ξ in ξ₁..ξ₂, U ξ ^ 2 := by
    intro t
    simp only [compactIntervalEnergy_apply, u, r₁, r₂]
    have hshift := intervalIntegral.integral_comp_sub_right (fun ξ ↦ U ξ ^ 2) (c * t)
      (a := ξ₁ + c * t) (b := ξ₂ + c * t)
    simpa [add_sub_cancel_right] using hshift
  rw [hconst 1, hconst 0] at hstrict
  exact lt_irrefl _ hstrict

/-- Nonexistence of traveling viscous shocks with multiple interfaces (traveling-wave ODE form):
there is no $C^1(\mathbb{R})$ profile $U$ and wave speed $c \in \mathbb{R}$ possessing two
consecutive interfaces $\xi_1 < \xi_2$ ($U(\xi_1) = U(\xi_2) = 0$ and $U(\xi) \neq 0$ for
$\xi \in (\xi_1, \xi_2)$) that satisfies the traveling-wave ODE
$-c U'(\xi) = (|U|)'(\xi) + U''(\xi)$ for all $\xi \in (\xi_1, \xi_2)$. -/
theorem not_exists_multiInterface_travelingShock_ode :
    ¬∃ (U : ℝ → ℝ) (c ξ₁ ξ₂ : ℝ),
      ξ₁ < ξ₂ ∧
      ContDiff ℝ 1 U ∧
      U ξ₁ = 0 ∧
      U ξ₂ = 0 ∧
      (∀ ξ ∈ Ioo ξ₁ ξ₂, U ξ ≠ 0) ∧
      (∀ ξ ∈ Ioo ξ₁ ξ₂, DifferentiableAt ℝ (deriv U) ξ) ∧
      (∀ ξ ∈ Ioo ξ₁ ξ₂,
        -c * deriv U ξ = deriv (fun y ↦ |U y|) ξ + deriv (deriv U) ξ) := by
  rintro ⟨U, c, ξ₁, ξ₂, hξ, hU_c1, hU₁, hU₂, hU_ne, hU''_diff, hode⟩
  let u : ℝ → ℝ → ℝ := fun t x ↦ U (x - c * t)
  have hU_diff : Differentiable ℝ U := (contDiff_one_iff_deriv.mp hU_c1).1
  have hpde : ∀ t : ℝ, ∀ x ∈ Ioo (ξ₁ + c * t) (ξ₂ + c * t),
      modularBurgersResidual u t x = 0 := by
    intro t x hx
    have hinner : HasDerivAt (fun s ↦ x - c * s) (-c) t :=
      ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)
    have ht : deriv (fun s ↦ u s x) t = -c * deriv U (x - c * t) := by
      have hcomp := (hU_diff (x - c * t)).hasDerivAt.comp t hinner
      have heq : (fun s ↦ u s x) = U ∘ fun s ↦ x - c * s := rfl
      rw [heq, hcomp.deriv, mul_comm]
    have habs : deriv (fun y ↦ |u t y|) x = deriv (fun y ↦ |U y|) (x - c * t) :=
      deriv_comp_sub_const (fun y ↦ |U y|) (c * t) x
    have hux : deriv (u t) =ᶠ[𝓝 x] fun y ↦ deriv U (y - c * t) :=
      Eventually.of_forall fun y ↦ deriv_comp_sub_const U (c * t) y
    have hxx : deriv (deriv (u t)) x = deriv (deriv U) (x - c * t) := by
      rw [hux.deriv_eq, deriv_comp_sub_const (deriv U) (c * t) x]
    rw [modularBurgersResidual_eq_zero_iff, ht, habs, hxx]
    exact hode (x - c * t) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact not_exists_multiInterface_travelingShock
    ⟨U, c, ξ₁, ξ₂, hξ, hU_c1, hU₁, hU₂, hU_ne, hU''_diff, hpde⟩

/-- Dynamic non-formation of compact regions from zero initial energy: no compact inter-interface
region $(\xi_1(t), \xi_2(t))$ with $u(t, x) \neq 0$ can emerge on $(t_0, t_1)$ from zero energy at
$t = t_0$ (for example when $\xi_1(t_0) = \xi_2(t_0)$). -/
theorem no_dynamic_compact_region_formation {u : ℝ → ℝ → ℝ} {ξ₁ ξ₂ : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ t₁ ×ˢ univ))
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo t₀ t₁ ×ˢ univ))
    (hξ₁_cont : ContinuousOn ξ₁ (Icc t₀ t₁))
    (hξ₂_cont : ContinuousOn ξ₂ (Icc t₀ t₁))
    (hξ₁_diff : DifferentiableOn ℝ ξ₁ (Ioo t₀ t₁))
    (hξ₂_diff : DifferentiableOn ℝ ξ₂ (Ioo t₀ t₁))
    (hE_zero : compactIntervalEnergy u ξ₁ ξ₂ t₀ = 0)
    (hξ_lt : ∀ t ∈ Ioo t₀ t₁, ξ₁ t < ξ₂ t)
    (hu_ξ₁ : ∀ t ∈ Ioo t₀ t₁, u t (ξ₁ t) = 0)
    (hu_ξ₂ : ∀ t ∈ Ioo t₀ t₁, u t (ξ₂ t) = 0)
    (hu_ne : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), u t x ≠ 0)
    (huxx_diff : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), DifferentiableAt ℝ (deriv (u t)) x)
    (hpde : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), modularBurgersResidual u t x = 0) :
    False := by
  obtain ⟨A₁, hA₁⟩ := isCompact_Icc.bddBelow_image hξ₁_cont
  obtain ⟨A₂, hA₂⟩ := isCompact_Icc.bddBelow_image hξ₂_cont
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.bddAbove_image hξ₁_cont
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.bddAbove_image hξ₂_cont
  let A := min A₁ A₂
  let B := max B₁ B₂
  have hr₁_mem : MapsTo ξ₁ (Icc t₀ t₁) (Icc A B) := fun s hs ↦
    ⟨(min_le_left _ _).trans (hA₁ (mem_image_of_mem ξ₁ hs)),
      (hB₁ (mem_image_of_mem ξ₁ hs)).trans (le_max_left _ _)⟩
  have hr₂_mem : MapsTo ξ₂ (Icc t₀ t₁) (Icc A B) := fun s hs ↦
    ⟨(min_le_right _ _).trans (hA₂ (mem_image_of_mem ξ₂ hs)),
      (hB₂ (mem_image_of_mem ξ₂ hs)).trans (le_max_right _ _)⟩
  have hF_cont : ContinuousOn (Function.uncurry fun x s ↦ u s x ^ 2)
      (Icc A B ×ˢ Icc t₀ t₁) :=
    ((hu_cont.pow 2).comp (continuousOn_snd.prodMk continuousOn_fst)
      fun (p : ℝ × ℝ) hp ↦ ⟨hp.2, mem_univ p.1⟩)
  have hE_cont : ContinuousOn (compactIntervalEnergy u ξ₁ ξ₂) (Icc t₀ t₁) := by
    rw [compactIntervalEnergy_def]
    exact intervalIntegral.continuousOn_integral_of_continuousOn
      hF_cont hξ₁_cont hξ₂_cont hr₁_mem hr₂_mem
  have hanti_open := strictAntiOn_compactIntervalEnergy hu_c1 hξ₁_diff hξ₂_diff hξ_lt hu_ξ₁ hu_ξ₂
    hu_ne huxx_diff hpde
  let tm := (t₀ + t₁) / 2
  have htm : tm ∈ Ioo t₀ t₁ := ⟨by dsimp [tm]; linarith, by dsimp [tm]; linarith⟩
  have hE_le : compactIntervalEnergy u ξ₁ ξ₂ tm ≤ compactIntervalEnergy u ξ₁ ξ₂ t₀ := by
    have hlim : Tendsto (compactIntervalEnergy u ξ₁ ξ₂) (𝓝[Ioo t₀ tm] t₀)
        (𝓝 (compactIntervalEnergy u ξ₁ ξ₂ t₀)) :=
      (hE_cont t₀ ⟨le_rfl, ht.le⟩).tendsto.mono_left
        (nhdsWithin_mono t₀ fun s hs ↦ ⟨hs.1.le, hs.2.le.trans htm.2.le⟩)
    have hne_bot : (𝓝[Ioo t₀ tm] t₀).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo htm.1.ne]
      exact ⟨le_rfl, htm.1.le⟩
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hanti_open ⟨hs.1, hs.2.trans htm.2⟩ htm hs.2).le
  have hE_pos : 0 < compactIntervalEnergy u ξ₁ ξ₂ tm :=
    compactIntervalEnergy_pos (hξ_lt tm htm)
      (hu_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun x _ ↦ ⟨Ioo_subset_Icc_self htm, mem_univ x⟩)
      ⟨(ξ₁ tm + ξ₂ tm) / 2, ⟨by linarith [hξ_lt tm htm], by linarith [hξ_lt tm htm]⟩,
        hu_ne tm htm ((ξ₁ tm + ξ₂ tm) / 2)
          ⟨by linarith [hξ_lt tm htm], by linarith [hξ_lt tm htm]⟩⟩
  linarith

end Obstructions

/-! ### Explicit smooth witness for the linear inter-interface boundary-value problem -/

section DampedSineWitness

/-- Explicit smooth solution $u(t, x) = e^{-5t/4} e^{-x/2} \sin x$ of the linear advection-diffusion
equation $u_t = u_x + u_{xx}$ on $(0, \pi)$ with stationary Dirichlet interfaces $\xi_1(t) = 0$ and
$\xi_2(t) = \pi$. -/
def dampedSineSolution (t x : ℝ) : ℝ :=
  Real.exp (-(5 / 4 : ℝ) * t) * Real.exp (-x / 2) * Real.sin x

theorem dampedSineSolution_def :
    dampedSineSolution = fun t x ↦
      Real.exp (-(5 / 4 : ℝ) * t) * Real.exp (-x / 2) * Real.sin x := by
  rfl

@[simp, grind =]
theorem dampedSineSolution_apply (t x : ℝ) :
    dampedSineSolution t x =
      Real.exp (-(5 / 4 : ℝ) * t) * Real.exp (-x / 2) * Real.sin x := by
  rfl

/-- Homogeneous Dirichlet boundary value `dampedSineSolution t 0 = 0` at $x = 0$. -/
theorem dampedSineSolution_zero_right (t : ℝ) :
    dampedSineSolution t 0 = 0 := by
  simp [dampedSineSolution_apply]

/-- Homogeneous Dirichlet boundary value `dampedSineSolution t Real.pi = 0` at $x = \pi$. -/
theorem dampedSineSolution_pi_right (t : ℝ) :
    dampedSineSolution t Real.pi = 0 := by
  simp [dampedSineSolution_apply]

/-- Strict positivity of `dampedSineSolution t x` on the open interval $(0, \pi)$. -/
theorem dampedSineSolution_pos (t : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 Real.pi) :
    0 < dampedSineSolution t x := by
  rw [dampedSineSolution_apply]
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.sin_pos_of_mem_Ioo hx)

/-- Smooth ($C^\infty$) space-time regularity of `dampedSineSolution`. -/
theorem contDiff_dampedSineSolution :
    ContDiff ℝ ⊤ (Function.uncurry dampedSineSolution) := by
  have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.exp (-(5 / 4 : ℝ) * p.1)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
  have h2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.exp (-p.2 / 2)) :=
    Real.contDiff_exp.comp (contDiff_snd.neg.div_const 2)
  have h3 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sin p.2) :=
    Real.contDiff_sin.comp contDiff_snd
  exact (h1.mul h2).mul h3

private lemma hasDerivAt_dampedSineSolution_time (t x : ℝ) :
    HasDerivAt (fun s ↦ dampedSineSolution s x)
      (-(5 / 4 : ℝ) * Real.exp (-(5 / 4 : ℝ) * t) * Real.exp (-x / 2) * Real.sin x) t := by
  have hlin : HasDerivAt (fun s ↦ -(5 / 4 : ℝ) * s) (-(5 / 4 : ℝ)) t :=
    ((hasDerivAt_id t).const_mul (-(5 / 4 : ℝ))).congr_deriv (by ring)
  exact ((hlin.exp.mul_const (Real.exp (-x / 2))).mul_const (Real.sin x)).congr_deriv (by ring)

private lemma hasDerivAt_dampedSineSolution_space (t x : ℝ) :
    HasDerivAt (dampedSineSolution t)
      (Real.exp (-(5 / 4 : ℝ) * t) * Real.exp (-x / 2) *
        (-(1 / 2 : ℝ) * Real.sin x + Real.cos x)) x := by
  have hlin : HasDerivAt (fun y ↦ -y / 2) (-(1 / 2 : ℝ)) x :=
    (((hasDerivAt_id x).neg).div_const 2).congr_deriv (by ring)
  have hexp : HasDerivAt (fun y ↦ Real.exp (-(5 / 4 : ℝ) * t) * Real.exp (-y / 2))
      (Real.exp (-(5 / 4 : ℝ) * t) * (Real.exp (-x / 2) * -(1 / 2 : ℝ))) x :=
    (hlin.exp.const_mul (Real.exp (-(5 / 4 : ℝ) * t))).congr_deriv (by ring)
  exact (hexp.mul (Real.hasDerivAt_sin x)).congr_deriv (by ring)

private lemma hasDerivAt_deriv_dampedSineSolution_space (t x : ℝ) :
    HasDerivAt (deriv (dampedSineSolution t))
      (Real.exp (-(5 / 4 : ℝ) * t) * Real.exp (-x / 2) *
        (-(3 / 4 : ℝ) * Real.sin x - Real.cos x)) x := by
  have hderiv_eq : deriv (dampedSineSolution t) = fun y ↦
      Real.exp (-(5 / 4 : ℝ) * t) * Real.exp (-y / 2) *
        (-(1 / 2 : ℝ) * Real.sin y + Real.cos y) := by
    ext y
    exact (hasDerivAt_dampedSineSolution_space t y).deriv
  rw [hderiv_eq]
  have hlin : HasDerivAt (fun y ↦ -y / 2) (-(1 / 2 : ℝ)) x :=
    (((hasDerivAt_id x).neg).div_const 2).congr_deriv (by ring)
  have hexp : HasDerivAt (fun y ↦ Real.exp (-(5 / 4 : ℝ) * t) * Real.exp (-y / 2))
      (Real.exp (-(5 / 4 : ℝ) * t) * (Real.exp (-x / 2) * -(1 / 2 : ℝ))) x :=
    (hlin.exp.const_mul (Real.exp (-(5 / 4 : ℝ) * t))).congr_deriv (by ring)
  have htrig : HasDerivAt (fun y ↦ -(1 / 2 : ℝ) * Real.sin y + Real.cos y)
      (-(1 / 2 : ℝ) * Real.cos x - Real.sin x) x :=
    (((Real.hasDerivAt_sin x).const_mul (-(1 / 2 : ℝ))).add (Real.hasDerivAt_cos x)).congr_deriv
      (by ring)
  exact (hexp.mul htrig).congr_deriv (by ring)

/-- Exact linear PDE identity $u_t = u_x + u_{xx}$ for `dampedSineSolution` on $\mathbb{R}^2$. -/
theorem dampedSineSolution_linear_pde (t x : ℝ) :
    deriv (fun s ↦ dampedSineSolution s x) t =
      deriv (dampedSineSolution t) x + deriv (deriv (dampedSineSolution t)) x := by
  rw [(hasDerivAt_dampedSineSolution_time t x).deriv,
    (hasDerivAt_dampedSineSolution_space t x).deriv,
    (hasDerivAt_deriv_dampedSineSolution_space t x).deriv]
  ring

/-- `dampedSineSolution` satisfies the modular Burgers' equation on $(0, \pi)$ for every $t$. -/
theorem modularBurgersResidual_dampedSineSolution (t : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 Real.pi) :
    modularBurgersResidual dampedSineSolution t x = 0 := by
  refine (modularBurgersResidual_eq_zero_iff_of_eventually_pos ?_).mpr
    (dampedSineSolution_linear_pde t x)
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact dampedSineSolution_pos t hy

/-- Explicit strict mass decay witness for `dampedSineSolution` on $[0, \pi]$. -/
theorem hasDerivAt_compactIntervalMass_dampedSineSolution (t : ℝ) :
    HasDerivAt (compactIntervalMass dampedSineSolution (fun _ ↦ 0) (fun _ ↦ Real.pi))
      (-Real.exp (-(5 / 4 : ℝ) * t) * (Real.exp (-Real.pi / 2) + 1)) t := by
  have hd := hasDerivAt_compactIntervalMass isOpen_univ (mem_univ t)
    (contDiff_dampedSineSolution.of_le le_top).contDiffOn
    (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_const t Real.pi) Real.pi_pos.le
    (dampedSineSolution_zero_right t) (dampedSineSolution_pi_right t)
    (fun x _ ↦ (hasDerivAt_deriv_dampedSineSolution_space t x).differentiableAt)
    (fun x _ ↦ dampedSineSolution_linear_pde t x)
  refine hd.congr_deriv ?_
  rw [(hasDerivAt_dampedSineSolution_space t Real.pi).deriv,
    (hasDerivAt_dampedSineSolution_space t 0).deriv]
  simp only [Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero, neg_zero, zero_div,
    Real.exp_zero]
  ring

/-- Explicit moving-boundary energy dissipation witness for `dampedSineSolution` on $[0, \pi]$. -/
theorem hasDerivAt_compactIntervalEnergy_dampedSineSolution (t : ℝ) :
    HasDerivAt (compactIntervalEnergy dampedSineSolution (fun _ ↦ 0) (fun _ ↦ Real.pi))
      (-2 * ∫ x in (0 : ℝ)..Real.pi, deriv (dampedSineSolution t) x ^ 2) t :=
  hasDerivAt_compactIntervalEnergy isOpen_univ (mem_univ t)
    (contDiff_dampedSineSolution.of_le le_top).contDiffOn
    (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_const t Real.pi) Real.pi_pos.le
    (dampedSineSolution_zero_right t) (dampedSineSolution_pi_right t)
    (fun _ hx ↦ (dampedSineSolution_pos t hx).ne')
    (fun x _ ↦ (hasDerivAt_deriv_dampedSineSolution_space t x).differentiableAt)
    (fun _ hx ↦ modularBurgersResidual_dampedSineSolution t hx)

/-- Strict energy decrease on $(0, T)$ ($T > 0$) for `dampedSineSolution` on $[0, \pi]$. -/
theorem strictAntiOn_compactIntervalEnergy_dampedSineSolution {T : ℝ} :
    StrictAntiOn (compactIntervalEnergy dampedSineSolution (fun _ ↦ 0) (fun _ ↦ Real.pi))
      (Ioo 0 T) :=
  strictAntiOn_compactIntervalEnergy
    (contDiff_dampedSineSolution.of_le le_top).contDiffOn
    (differentiableOn_const 0) (differentiableOn_const Real.pi)
    (fun _ _ ↦ Real.pi_pos)
    (fun t _ ↦ dampedSineSolution_zero_right t)
    (fun t _ ↦ dampedSineSolution_pi_right t)
    (fun t _ _ hx ↦ (dampedSineSolution_pos t hx).ne')
    (fun t _ x _ ↦ (hasDerivAt_deriv_dampedSineSolution_space t x).differentiableAt)
    (fun t _ _ hx ↦ modularBurgersResidual_dampedSineSolution t hx)

end DampedSineWitness

end Papers.arxiv_2205_06467
