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

public import PaperLib.Analysis.SpecialFunctions.BesselIntegral
public import PaperLib.Analysis.SpecialFunctions.BesselZero
public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Zeros
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_08915.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Nonclassical Symmetry Reduction, Helmholtz Modes, and Radial Solutions (`arxiv-2202.08915`)

Formalization of the nonclassical symmetry reduction of the 1D and `n`-dimensional nonlinear
reaction-diffusion equation, Helmholtz reduction and trigonometric classification, the `b`-family
of diffusivity-reaction pairs and exact solutions, and 2D/3D radial Bessel / spherical Bessel
solutions under standard Lean axioms.

## Source correspondence
* `McCue__arXiv2020.tex` (`arXiv:2202.08915v1`),
  Section 2.1 (`\eqref{eq:relationship}`–`\eqref{eq:nonclasssolution}`) & Section 3 (line 217).

## Formalization Notes
In `\eqref{eq:nonclasssolution}` (`bFamilyAnsatz`), the exponent denominator `β(b - 1)` has the
opposite sign of `β(1 - b)` obtained by inverting `\eqref{eq:transformation}` (`bFamilyAnsatz`
satisfies `∫₀^u D_b = -e^{-β t} Ψ` rather than `+e^{-β t} Ψ`, witnessed by
`bFamilyAnsatz_negates_transformation`); both `bFamilyAnsatz` and `bFamilyAnsatzRepaired` solve
the reaction-diffusion PDE because `-Ψ` also satisfies the homogeneous Helmholtz equation.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_08915

open Filter Set
open scoped Topology Real ContDiff Nat InnerProductSpace

/-! ### 1D nonclassical symmetry reduction -/

private lemma hasDerivAt_exp_neg_mul (β t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-β * s)) (-β * Real.exp (-β * t)) t :=
  (((hasDerivAt_id t).const_mul (-β)).exp).congr_deriv (by dsimp only [id_eq]; ring)

private lemma time_deriv_of_nonclassical {D F : ℝ → ℝ} {v : ℝ → ℝ} {c β t : ℝ}
    (hFt : (fun s ↦ F (v s)) =ᶠ[𝓝 t] fun s ↦ Real.exp (-β * s) * c)
    (hv_t : DifferentiableAt ℝ v t) (hF_t : HasDerivAt F (D (v t)) (v t))
    (hF_self : F (v t) = Real.exp (-β * t) * c) (hD_ne : D (v t) ≠ 0) :
    deriv v t = -(β / D (v t)) * F (v t) := by
  have huniq := ((hF_t.comp t hv_t.hasDerivAt).congr_of_eventuallyEq hFt.symm).unique
    ((hasDerivAt_exp_neg_mul β t).mul_const c)
  have hmul : D (v t) * deriv v t = -β * F (v t) := by rw [hF_self]; linear_combination huniq
  field_simp [hD_ne]; linarith

/-- General 1D nonclassical symmetry reduction: if `F' = D` and `F(u(x, t)) = e^{-β t} Ψ(x)`
locally around `(x, t)`, `R(u) = (α - β / D(u)) F(u)`, `D(u(x, t)) ≠ 0`, and `Ψ` solves the 1D
Helmholtz equation `Ψ'' + α Ψ = 0` at `x`, then `u` solves the reaction-diffusion PDE at
`(x, t)`. -/
theorem satisfiesReactionDiffusion1D_of_nonclassical_reduction
    {D R F : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ} {α β x t : ℝ}
    (hFt : (fun s ↦ F (u x s)) =ᶠ[𝓝 t] fun s ↦ Real.exp (-β * s) * Ψ x)
    (hFx : (fun y ↦ F (u y t)) =ᶠ[𝓝 x] fun y ↦ Real.exp (-β * t) * Ψ y)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hu_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u z t) y)
    (hF_x : ∀ᶠ y in 𝓝 x, HasDerivAt F (D (u y t)) (u y t))
    (hD_ne : D (u x t) ≠ 0) (hrel : R (u x t) = (α - β / D (u x t)) * F (u x t))
    (hΨ : SatisfiesHelmholtz1D α Ψ x) : SatisfiesReactionDiffusion1D D R u x t := by
  rw [satisfiesHelmholtz1D_iff] at hΨ
  rcases hΨ with ⟨_, hΨ'_diff, hΨ_eq⟩
  have hFx_self : F (u x t) = Real.exp (-β * t) * Ψ x := hFx.self_of_nhds
  have hflux_ev : (fun y ↦ D (u y t) * deriv (fun z ↦ u z t) y) =ᶠ[𝓝 x]
      fun y ↦ Real.exp (-β * t) * deriv Ψ y := by
    filter_upwards [hFx.eventuallyEq_nhds, hu_x, hF_x] with y hFx_y hu_y hF_y
    have hΨ_y : HasDerivAt Ψ
        ((Real.exp (-β * t))⁻¹ * (D (u y t) * deriv (fun z ↦ u z t) y)) y :=
      (((hF_y.comp y hu_y.hasDerivAt).congr_of_eventuallyEq hFx_y.symm).const_mul
        (Real.exp (-β * t))⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)
    rw [hΨ_y.deriv]; exact (mul_inv_cancel_left₀ (Real.exp_ne_zero _) _).symm
  have hflux_hd : HasDerivAt (fun y ↦ D (u y t) * deriv (fun z ↦ u z t) y)
      (Real.exp (-β * t) * deriv (deriv Ψ) x) x :=
    (hΨ'_diff.hasDerivAt.const_mul (Real.exp (-β * t))).congr_of_eventuallyEq hflux_ev
  have hspatial_val : deriv (fun y ↦ D (u y t) * deriv (fun z ↦ u z t) y) x =
      -α * F (u x t) := by
    rw [hflux_hd.deriv, show deriv (deriv Ψ) x = -α * Ψ x by linarith, hFx_self]; ring
  have htime_val := time_deriv_of_nonclassical hFt hu_t hF_x.self_of_nhds hFx_self hD_ne
  rw [satisfiesReactionDiffusion1D_iff]
  refine ⟨hu_t, hu_x.self_of_nhds, hflux_hd.differentiableAt, ?_⟩
  rw [htime_val, hspatial_val, hrel]; ring

/-- Integral-form 1D nonclassical symmetry reduction using `F(w) = ∫_{u^*}^w D(v) dv`. -/
theorem satisfiesReactionDiffusion1D_of_integral_transformation
    {D R : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ} {α β u_star x t : ℝ}
    (hFt : (fun s ↦ ∫ v in u_star..u x s, D v) =ᶠ[𝓝 t] fun s ↦ Real.exp (-β * s) * Ψ x)
    (hFx : (fun y ↦ ∫ v in u_star..u y t, D v) =ᶠ[𝓝 x] fun y ↦ Real.exp (-β * t) * Ψ y)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hu_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u z t) y)
    (hD_int : IntervalIntegrable D MeasureTheory.volume u_star (u x t))
    (hD_cont : ∀ᶠ w in 𝓝 (u x t), ContinuousAt D w) (hD_ne : D (u x t) ≠ 0)
    (hrel : R (u x t) = (α - β / D (u x t)) * ∫ v in u_star..u x t, D v)
    (hΨ : SatisfiesHelmholtz1D α Ψ x) : SatisfiesReactionDiffusion1D D R u x t := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hD_cont
  have hcont_ball : ContinuousOn D (Metric.ball (u x t) δ) :=
    fun w hw ↦ (hball hw).continuousWithinAt
  have hF_x : ∀ᶠ y in 𝓝 x,
      HasDerivAt (fun z ↦ ∫ v in u_star..z, D v) (D (u y t)) (u y t) := by
    have hu_cont : ContinuousAt (fun y ↦ u y t) x := hu_x.self_of_nhds.continuousAt
    filter_upwards [hu_cont.preimage_mem_nhds (Metric.ball_mem_nhds (u x t) hδ_pos)] with y hy
    have hsub : uIcc (u x t) (u y t) ⊆ Metric.ball (u x t) δ := fun z hz ↦ by
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      rcases mem_uIcc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    exact intervalIntegral.integral_hasDerivAt_right
      (hD_int.trans (hcont_ball.mono hsub).intervalIntegrable)
      (hcont_ball.stronglyMeasurableAtFilter Metric.isOpen_ball (u y t) hy) (hball hy)
  exact satisfiesReactionDiffusion1D_of_nonclassical_reduction
    hFt hFx hu_t hu_x hF_x hD_ne hrel hΨ

/-! ### 1D Helmholtz solution and classification -/

private lemma hasDerivAt_sin_mul (k x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sin (k * y)) (k * Real.cos (k * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id' x).const_mul k).sin

private lemma hasDerivAt_cos_mul (k x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cos (k * y)) (-k * Real.sin (k * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id' x).const_mul k).cos

/-- First derivative of `helmholtzTrigAnsatz k c₁ c₂`. -/
theorem hasDerivAt_helmholtzTrigAnsatz (k c₁ c₂ x : ℝ) :
    HasDerivAt (helmholtzTrigAnsatz k c₁ c₂)
      (c₁ * k * Real.cos (k * x) - c₂ * k * Real.sin (k * x)) x := by
  rw [helmholtzTrigAnsatz_def]
  exact (((hasDerivAt_sin_mul k x).const_mul c₁).add
    ((hasDerivAt_cos_mul k x).const_mul c₂)).congr_deriv (by ring)

/-- Every `helmholtzTrigAnsatz k c₁ c₂` solves the 1D Helmholtz equation with `α = k²`. -/
theorem satisfiesHelmholtz1D_helmholtzTrigAnsatz (k c₁ c₂ x : ℝ) :
    SatisfiesHelmholtz1D (k ^ 2) (helmholtzTrigAnsatz k c₁ c₂) x := by
  rw [satisfiesHelmholtz1D_iff]
  have hd1 := hasDerivAt_helmholtzTrigAnsatz k c₁ c₂ x
  have hd2 : HasDerivAt (deriv (helmholtzTrigAnsatz k c₁ c₂))
      (-(k ^ 2) * helmholtzTrigAnsatz k c₁ c₂ x) x := by
    rw [show deriv (helmholtzTrigAnsatz k c₁ c₂) =
        fun y ↦ c₁ * k * Real.cos (k * y) - c₂ * k * Real.sin (k * y) from
      funext fun y ↦ (hasDerivAt_helmholtzTrigAnsatz k c₁ c₂ y).deriv, helmholtzTrigAnsatz_apply]
    exact (((hasDerivAt_cos_mul k x).const_mul (c₁ * k)).sub
      ((hasDerivAt_sin_mul k x).const_mul (c₂ * k))).congr_deriv (by ring)
  refine ⟨hd1.differentiableAt, hd2.differentiableAt, ?_⟩
  rw [hd2.deriv]; ring

/-- Negating a 1D Helmholtz solution preserves `SatisfiesHelmholtz1D α`. -/
theorem satisfiesHelmholtz1D_neg {α : ℝ} {Ψ : ℝ → ℝ} {x : ℝ}
    (hΨ : SatisfiesHelmholtz1D α Ψ x) : SatisfiesHelmholtz1D α (fun y ↦ -Ψ y) x := by
  rw [satisfiesHelmholtz1D_iff] at hΨ ⊢
  rcases hΨ with ⟨h1, h2, h3⟩
  have hderiv_neg : deriv (fun y ↦ -Ψ y) = fun y ↦ -deriv Ψ y := funext fun _ ↦ deriv.neg
  refine ⟨h1.neg, by rw [hderiv_neg]; exact h2.neg, ?_⟩
  rw [hderiv_neg, deriv.fun_neg]; linarith

/-- Global classification for `Ψ'' + k² Ψ = 0` (`k > 0`): every global solution equals
`helmholtzTrigAnsatz k (deriv Ψ 0 / k) (Ψ 0)`. -/
theorem helmholtz_eq_trig_of_sq {k : ℝ} (hk : 0 < k) {Ψ : ℝ → ℝ}
    (hΨ : ∀ x, SatisfiesHelmholtz1D (k ^ 2) Ψ x) (x : ℝ) :
    Ψ x = helmholtzTrigAnsatz k (deriv Ψ 0 / k) (Ψ 0) x := by
  let Φ : ℝ → ℝ := helmholtzTrigAnsatz k (deriv Ψ 0 / k) (Ψ 0)
  let δ : ℝ → ℝ := fun y ↦ Ψ y - Φ y
  let E : ℝ → ℝ := fun y ↦ k ^ 2 * δ y ^ 2 + deriv δ y ^ 2
  have hΦ : ∀ y, SatisfiesHelmholtz1D (k ^ 2) Φ y :=
    fun y ↦ satisfiesHelmholtz1D_helmholtzTrigAnsatz k (deriv Ψ 0 / k) (Ψ 0) y
  have hE_deriv : ∀ y : ℝ, HasDerivAt E 0 y := fun y ↦ by
    have hΨy := (satisfiesHelmholtz1D_iff (k ^ 2) Ψ y).mp (hΨ y)
    have hΦy := (satisfiesHelmholtz1D_iff (k ^ 2) Φ y).mp (hΦ y)
    have hderiv_δ : deriv δ = fun z ↦ deriv Ψ z - deriv Φ z := funext fun z ↦
      deriv_sub ((satisfiesHelmholtz1D_iff (k ^ 2) Ψ z).mp (hΨ z)).1
        ((satisfiesHelmholtz1D_iff (k ^ 2) Φ z).mp (hΦ z)).1
    have hδ2_val : deriv (deriv δ) y = -(k ^ 2) * δ y := by
      rw [hderiv_δ, (hΨy.2.1.hasDerivAt.fun_sub hΦy.2.1.hasDerivAt).deriv]
      dsimp only [δ]; linarith [hΨy.2.2, hΦy.2.2]
    have hδ2 : HasDerivAt (deriv δ) (-(k ^ 2) * δ y) y := by
      rw [← hδ2_val, hderiv_δ]; exact (hΨy.2.1.sub hΦy.2.1).hasDerivAt
    exact ((((hΨy.1.fun_sub hΦy.1).hasDerivAt.pow 2).const_mul (k ^ 2)).add
      (hδ2.pow 2)).congr_deriv (by ring)
  have hE_const : E x = E 0 := is_const_of_deriv_eq_zero
    (fun y ↦ (hE_deriv y).differentiableAt) (fun y ↦ (hE_deriv y).deriv) x 0
  have hderiv_δ0 : deriv δ 0 = 0 := by
    have hΨ0 := (satisfiesHelmholtz1D_iff (k ^ 2) Ψ 0).mp (hΨ 0)
    have hΦ0 := (satisfiesHelmholtz1D_iff (k ^ 2) Φ 0).mp (hΦ 0)
    have hΦ'0 : deriv Φ 0 = deriv Ψ 0 := by
      dsimp only [Φ]; rw [(hasDerivAt_helmholtzTrigAnsatz k _ _ 0).deriv]; simp [hk.ne']
    dsimp only [δ]; rw [(hΨ0.1.hasDerivAt.fun_sub hΦ0.1.hasDerivAt).deriv, hΦ'0, sub_self]
  have hEx0 : k ^ 2 * δ x ^ 2 + deriv δ x ^ 2 = 0 := by
    have hE0 : E 0 = 0 := by
      dsimp only [E]; rw [hderiv_δ0]; simp [δ, Φ, helmholtzTrigAnsatz_apply]
    simpa [E, hE0] using hE_const
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [sq_pos_of_pos hk, sq_nonneg (δ x), sq_nonneg (deriv δ x)]))

/-- Global classification for `Ψ'' + α Ψ = 0` (`α > 0`). -/
theorem helmholtz_eq_trig_of_pos {α : ℝ} (hα : 0 < α) {Ψ : ℝ → ℝ}
    (hΨ : ∀ x, SatisfiesHelmholtz1D α Ψ x) (x : ℝ) :
    Ψ x = helmholtzTrigAnsatz (Real.sqrt α) (deriv Ψ 0 / Real.sqrt α) (Ψ 0) x :=
  helmholtz_eq_trig_of_sq (Real.sqrt_pos.mpr hα)
    (fun y ↦ by simpa [Real.sq_sqrt hα.le] using hΨ y) x

/-! ### Two-parameter `b`-family compatibility, ansatz, and sign erratum -/

private lemma one_sub_div_pos_of_mem_uIcc {b u v : ℝ} (hb : b ≠ 0) (hu : u / b < 1)
    (hv : v ∈ uIcc 0 u) : 0 < 1 - v / b := by
  have hv_lt : v / b < 1 := by
    rcases mem_uIcc.mp hv with ⟨h0v, hvu⟩ | ⟨huv, hv0⟩
    · rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
      · linarith [div_nonpos_of_nonneg_of_nonpos h0v hb_neg.le]
      · linarith [div_le_div_of_nonneg_right hvu hb_pos.le]
    · rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
      · rw [div_eq_mul_inv] at hu; rw [div_eq_mul_inv]
        linarith [mul_le_mul_of_nonpos_right huv (inv_nonpos.mpr hb_neg.le)]
      · linarith [div_nonpos_of_nonpos_of_nonneg hv0 hb_pos.le]
  linarith

private lemma hasDerivAt_log_one_sub_div {α β b v : ℝ} (hα : α ≠ 0) (hb : b ≠ 0)
    (hvb : 1 - v / b ≠ 0) :
    HasDerivAt (fun w : ℝ ↦ (β * (1 - b) / α) * Real.log (1 - w / b))
      (bFamilyDiffusivity α β b v) v := by
  have hinner : HasDerivAt (fun w : ℝ ↦ 1 - w / b) (-1 / b) v :=
    ((hasDerivAt_const v (1 : ℝ)).fun_sub ((hasDerivAt_id' v).div_const b)).congr_deriv (by ring)
  refine ((hinner.log hvb).const_mul (β * (1 - b) / α)).congr_deriv ?_
  rw [bFamilyDiffusivity_apply]
  have hvb' : v - b ≠ 0 := fun heq ↦ hvb (by rw [sub_eq_zero.mp heq, div_self hb, sub_self])
  have hbv : b - v ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hvb'))
  field_simp [hα, hb, hvb', hbv]; ring

/-- Antiderivative integral identity for `bFamilyDiffusivity`:
`∫₀^u D_b(v) dv = (β (1 - b) / α) ln(1 - u / b)` when `α ≠ 0`, `b ≠ 0`, `u / b < 1`. -/
theorem integral_bFamilyDiffusivity {α β b u : ℝ} (hα : α ≠ 0) (hb : b ≠ 0) (hu : u / b < 1) :
    ∫ v in (0 : ℝ)..u, bFamilyDiffusivity α β b v =
      (β * (1 - b) / α) * Real.log (1 - u / b) := by
  have hF_deriv : ∀ v ∈ uIcc 0 u,
      HasDerivAt (fun w : ℝ ↦ (β * (1 - b) / α) * Real.log (1 - w / b))
        (bFamilyDiffusivity α β b v) v := fun v hv ↦
    hasDerivAt_log_one_sub_div hα hb (one_sub_div_pos_of_mem_uIcc hb hu hv).ne'
  have hcont : ContinuousOn (bFamilyDiffusivity α β b) (uIcc 0 u) := by
    rw [bFamilyDiffusivity_def]
    refine continuousOn_const.div
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)) fun v hv heq ↦ ?_
    have hpos := one_sub_div_pos_of_mem_uIcc hb hu hv
    rw [sub_eq_zero.mp (mul_eq_zero.mp heq |>.resolve_left hα), div_self hb, sub_self] at hpos
    exact lt_irrefl 0 hpos
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont.intervalIntegrable

/-- Algebraic nonclassical compatibility relation for `(bFamilyDiffusivity, bFamilyReaction)`. -/
theorem bFamilyReaction_eq_relationship_log {α β b u : ℝ} (hα : α ≠ 0) (hb1 : b ≠ 1)
    (hub : u ≠ b) :
    bFamilyReaction β b u =
      (α - β / bFamilyDiffusivity α β b u) * ((β * (1 - b) / α) * Real.log (1 - u / b)) := by
  rw [bFamilyReaction_apply, bFamilyDiffusivity_apply]
  by_cases hβ : β = 0
  · subst hβ; simp
  · have hub' : u - b ≠ 0 := sub_ne_zero.mpr hub
    field_simp [hα, hβ, (sub_ne_zero.mpr hb1.symm : 1 - b ≠ 0), hub']; ring

/-- Integral nonclassical compatibility relation at `u^* = 0` for
`(bFamilyDiffusivity, bFamilyReaction)`. -/
theorem bFamilyReaction_eq_relationship_integral {α β b u : ℝ} (hα : α ≠ 0) (hb0 : b ≠ 0)
    (hb1 : b ≠ 1) (hu : u / b < 1) :
    bFamilyReaction β b u =
      (α - β / bFamilyDiffusivity α β b u) * ∫ v in (0 : ℝ)..u, bFamilyDiffusivity α β b v := by
  have hub : u ≠ b := fun heq ↦ by rw [heq, div_self hb0] at hu; exact lt_irrefl 1 hu
  rw [integral_bFamilyDiffusivity hα hb0 hu]; exact bFamilyReaction_eq_relationship_log hα hb1 hub

private lemma bFamily_arg_neg (α β b t y : ℝ) :
    α / (β * (b - 1)) * Real.exp (-β * t) * y =
      α / (β * (1 - b)) * Real.exp (-β * t) * -y := by
  rw [show b - 1 = -(1 - b) by ring, mul_neg, div_neg]; ring

/-- The paper's `bFamilyAnsatz` equals `bFamilyAnsatzRepaired` evaluated at `-Ψ`. -/
theorem bFamilyAnsatz_eq_bFamilyAnsatzRepaired_neg (α β b : ℝ) (Ψ : ℝ → ℝ) (x t : ℝ) :
    bFamilyAnsatz α β b Ψ x t = bFamilyAnsatzRepaired α β b (fun y ↦ -Ψ y) x t := by
  simp only [bFamilyAnsatz_apply, bFamilyAnsatzRepaired_apply, bFamily_arg_neg]

private lemma one_sub_bFamilyAnsatzRepaired_div {α β b : ℝ} (hb0 : b ≠ 0) (Ψ : ℝ → ℝ)
    (x t : ℝ) :
    1 - bFamilyAnsatzRepaired α β b Ψ x t / b =
      Real.exp (α / (β * (1 - b)) * Real.exp (-β * t) * Ψ x) := by
  rw [bFamilyAnsatzRepaired_apply]; field_simp [hb0]; ring

/-- The sign-repaired ansatz `bFamilyAnsatzRepaired` satisfies the integral transformation
`∫₀^u D_b(v) dv = e^{-β t} Ψ(x)`. -/
theorem integral_bFamilyDiffusivity_bFamilyAnsatzRepaired {α β b : ℝ} (hα : α ≠ 0)
    (hβ : β ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (Ψ : ℝ → ℝ) (x t : ℝ) :
    ∫ v in (0 : ℝ)..(bFamilyAnsatzRepaired α β b Ψ x t), bFamilyDiffusivity α β b v =
      Real.exp (-β * t) * Ψ x := by
  have hexp := one_sub_bFamilyAnsatzRepaired_div (α := α) (β := β) hb0 Ψ x t
  have hu : bFamilyAnsatzRepaired α β b Ψ x t / b < 1 := by
    have hpos : 0 < 1 - bFamilyAnsatzRepaired α β b Ψ x t / b := by
      rw [hexp]; exact Real.exp_pos _
    linarith
  rw [integral_bFamilyDiffusivity hα hb0 hu, hexp, Real.log_exp]
  field_simp [hα, hβ, (sub_ne_zero.mpr hb1.symm : 1 - b ≠ 0)]

/-- The paper's verbatim `bFamilyAnsatz` satisfies `∫₀^u D_b(v) dv = -e^{-β t} Ψ(x)`. -/
theorem integral_bFamilyDiffusivity_bFamilyAnsatz {α β b : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) (Ψ : ℝ → ℝ) (x t : ℝ) :
    ∫ v in (0 : ℝ)..(bFamilyAnsatz α β b Ψ x t), bFamilyDiffusivity α β b v =
      -(Real.exp (-β * t) * Ψ x) := by
  rw [bFamilyAnsatz_eq_bFamilyAnsatzRepaired_neg]
  simpa [mul_neg] using
    integral_bFamilyDiffusivity_bFamilyAnsatzRepaired hα hβ hb0 hb1 (fun y ↦ -Ψ y) x t

private lemma differentiableAt_bFamily_t (α β b c t : ℝ) :
    DifferentiableAt ℝ
      (fun s ↦ b * (1 - Real.exp (α / (β * (1 - b)) * Real.exp (-β * s) * c))) t :=
  ((differentiableAt_const _).sub
    ((((differentiableAt_id.const_mul (-β)).exp).const_mul _).mul_const c).exp).const_mul b

private lemma differentiableAt_bFamily_x {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β b k t : ℝ) {Ψ : E → ℝ} {x : E} (hΨ : DifferentiableAt ℝ Ψ x) :
    DifferentiableAt ℝ (fun y ↦ b * (1 - Real.exp (k * Real.exp (-β * t) * Ψ y))) x :=
  ((differentiableAt_const _).sub ((hΨ.const_mul (k * Real.exp (-β * t))).exp)).const_mul b

private lemma hasDerivAt_bFamily_x {α β b : ℝ} {Ψ : ℝ → ℝ} (k t y : ℝ)
    (hy : DifferentiableAt ℝ Ψ y) (hk : k = α / (β * (1 - b))) :
    HasDerivAt (fun z ↦ bFamilyAnsatzRepaired α β b Ψ z t)
      (-b * Real.exp (k * Real.exp (-β * t) * Ψ y) * (k * Real.exp (-β * t) * deriv Ψ y)) y := by
  subst hk
  rw [bFamilyAnsatzRepaired_def]
  exact (((hasDerivAt_const y (1 : ℝ)).sub
    (hy.hasDerivAt.const_mul (α / (β * (1 - b)) * Real.exp (-β * t))).exp).const_mul
    b).congr_deriv (by ring)

private lemma not_differentiableAt_bFamily_x {α β b : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hb0 : b ≠ 0)
    (hb1 : b ≠ 1) {Ψ : ℝ → ℝ} (t y : ℝ) (hy : ¬ DifferentiableAt ℝ Ψ y) :
    ¬ DifferentiableAt ℝ (fun z ↦ bFamilyAnsatzRepaired α β b Ψ z t) y := by
  intro hdiff
  let k : ℝ := α / (β * (1 - b))
  have hc : k * Real.exp (-β * t) ≠ 0 :=
    mul_ne_zero (div_ne_zero hα (mul_ne_zero hβ (sub_ne_zero.mpr hb1.symm))) (Real.exp_ne_zero _)
  have hpos : 0 < 1 - bFamilyAnsatzRepaired α β b Ψ y t / b := by
    rw [one_sub_bFamilyAnsatzRepaired_div hb0]; exact Real.exp_pos _
  have hlog : DifferentiableAt ℝ (fun w ↦ (k * Real.exp (-β * t))⁻¹ * Real.log (1 - w / b))
      (bFamilyAnsatzRepaired α β b Ψ y t) :=
    ((((hasDerivAt_id' (bFamilyAnsatzRepaired α β b Ψ y t)).div_const b).const_sub
      (1 : ℝ)).differentiableAt.log hpos.ne').const_mul _
  have hcomp : DifferentiableAt ℝ
      (fun z ↦ (k * Real.exp (-β * t))⁻¹ * Real.log (1 - bFamilyAnsatzRepaired α β b Ψ z t / b))
      y :=
    DifferentiableAt.comp y (f := fun z ↦ bFamilyAnsatzRepaired α β b Ψ z t)
      (g := fun w ↦ (k * Real.exp (-β * t))⁻¹ * Real.log (1 - w / b)) hlog hdiff
  have heq : (fun z ↦ (k * Real.exp (-β * t))⁻¹ *
      Real.log (1 - bFamilyAnsatzRepaired α β b Ψ z t / b)) = Ψ := funext fun z ↦ by
    rw [one_sub_bFamilyAnsatzRepaired_div hb0, Real.log_exp]
    dsimp only [k] at hc ⊢; field_simp [hc]
  exact hy (heq ▸ hcomp)

/-- The sign-repaired `b`-family ansatz solves `SatisfiesReactionDiffusion1D` whenever `Ψ` solves
the 1D Helmholtz equation at `x`. -/
theorem satisfiesReactionDiffusion1D_bFamilyAnsatzRepaired {α β b : ℝ} (hα : α ≠ 0)
    (hβ : β ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ 1) {Ψ : ℝ → ℝ} {x t : ℝ}
    (hΨ : SatisfiesHelmholtz1D α Ψ x) :
    SatisfiesReactionDiffusion1D (bFamilyDiffusivity α β b) (bFamilyReaction β b)
      (bFamilyAnsatzRepaired α β b Ψ) x t := by
  rw [satisfiesHelmholtz1D_iff] at hΨ
  rcases hΨ with ⟨hΨ_diff, hΨ'_diff, hΨ_eq⟩
  let k : ℝ := α / (β * (1 - b))
  have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
  have hflux_fun : (fun y ↦ bFamilyDiffusivity α β b (bFamilyAnsatzRepaired α β b Ψ y t) *
      deriv (fun z ↦ bFamilyAnsatzRepaired α β b Ψ z t) y) =
      fun y ↦ Real.exp (-β * t) * deriv Ψ y := funext fun y ↦ by
    by_cases hy : DifferentiableAt ℝ Ψ y
    · rw [(hasDerivAt_bFamily_x k t y hy rfl).deriv, bFamilyDiffusivity_apply,
        bFamilyAnsatzRepaired_apply]
      have hsub_eq : b * (1 - Real.exp (k * Real.exp (-β * t) * Ψ y)) - b =
          -b * Real.exp (k * Real.exp (-β * t) * Ψ y) := by ring
      dsimp only [k] at hsub_eq ⊢
      rw [hsub_eq]; field_simp [hα, hβ, hb0, h1b, Real.exp_ne_zero _]
    · rw [deriv_zero_of_not_differentiableAt hy,
        deriv_zero_of_not_differentiableAt (not_differentiableAt_bFamily_x hα hβ hb0 hb1 t y hy),
        mul_zero, mul_zero]
  have hflux_hd : HasDerivAt
      (fun y ↦ bFamilyDiffusivity α β b (bFamilyAnsatzRepaired α β b Ψ y t) *
        deriv (fun z ↦ bFamilyAnsatzRepaired α β b Ψ z t) y)
      (Real.exp (-β * t) * deriv (deriv Ψ) x) x := by
    rw [hflux_fun]; exact hΨ'_diff.hasDerivAt.const_mul (Real.exp (-β * t))
  have htime_hd : HasDerivAt (fun s ↦ bFamilyAnsatzRepaired α β b Ψ x s)
      (b * β * Real.exp (-β * t) * (α / (β * (1 - b)) * Ψ x) *
        Real.exp (α / (β * (1 - b)) * Real.exp (-β * t) * Ψ x)) t := by
    rw [bFamilyAnsatzRepaired_def]
    have hinner := ((hasDerivAt_exp_neg_mul β t).const_mul (α / (β * (1 - b)))).mul_const (Ψ x)
    exact (((hasDerivAt_const t (1 : ℝ)).sub hinner.exp).const_mul b).congr_deriv (by ring)
  rw [satisfiesReactionDiffusion1D_iff]
  refine ⟨by rw [bFamilyAnsatzRepaired_def]; exact differentiableAt_bFamily_t α β b (Ψ x) t,
    by rw [bFamilyAnsatzRepaired_def]; exact differentiableAt_bFamily_x β b k t hΨ_diff,
    hflux_hd.differentiableAt, ?_⟩
  rw [htime_hd.deriv, hflux_hd.deriv, show deriv (deriv Ψ) x = -α * Ψ x by linarith,
    bFamilyReaction_apply, one_sub_bFamilyAnsatzRepaired_div hb0, Real.log_exp,
    bFamilyAnsatzRepaired_apply]
  field_simp [hα, hβ, hb0, h1b]; ring

/-- The paper's verbatim `bFamilyAnsatz` also solves `SatisfiesReactionDiffusion1D` whenever `Ψ`
solves the 1D Helmholtz equation at `x`. -/
theorem satisfiesReactionDiffusion1D_bFamilyAnsatz {α β b : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) {Ψ : ℝ → ℝ} {x t : ℝ} (hΨ : SatisfiesHelmholtz1D α Ψ x) :
    SatisfiesReactionDiffusion1D (bFamilyDiffusivity α β b) (bFamilyReaction β b)
      (bFamilyAnsatz α β b Ψ) x t := by
  rw [show bFamilyAnsatz α β b Ψ = bFamilyAnsatzRepaired α β b (fun y ↦ -Ψ y) from
    funext fun y ↦ funext fun s ↦ bFamilyAnsatz_eq_bFamilyAnsatzRepaired_neg α β b Ψ y s]
  exact satisfiesReactionDiffusion1D_bFamilyAnsatzRepaired hα hβ hb0 hb1
    (satisfiesHelmholtz1D_neg hΨ)

/-- Explicit sign-erratum witness for `\eqref{eq:nonclasssolution}`: for `b = -1`, `α = 2`,
`β = 1`, and Helmholtz solution `Ψ(x) = cos(√2 x)`, `bFamilyAnsatz` negates the transformation
`∫₀^u D_b = e^{-β t} Ψ` at `(x, t) = (0, 0)`. -/
theorem bFamilyAnsatz_negates_transformation :
    let Ψ : ℝ → ℝ := fun x ↦ Real.cos (Real.sqrt 2 * x)
    (∀ x, SatisfiesHelmholtz1D 2 Ψ x) ∧
      ∫ v in (0 : ℝ)..(bFamilyAnsatz 2 1 (-1) Ψ 0 0), bFamilyDiffusivity 2 1 (-1) v =
        -(Real.exp (-(1 : ℝ) * 0) * Ψ 0) ∧
      ∫ v in (0 : ℝ)..(bFamilyAnsatz 2 1 (-1) Ψ 0 0), bFamilyDiffusivity 2 1 (-1) v ≠
        Real.exp (-(1 : ℝ) * 0) * Ψ 0 := by
  intro Ψ
  have hΨ : ∀ x, SatisfiesHelmholtz1D 2 Ψ x := fun x ↦ by
    simpa [show helmholtzTrigAnsatz (Real.sqrt 2) 0 1 = Ψ by
      ext y; simp [helmholtzTrigAnsatz_apply, Ψ], Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
      satisfiesHelmholtz1D_helmholtzTrigAnsatz (Real.sqrt 2) 0 1 x
  have hint := integral_bFamilyDiffusivity_bFamilyAnsatz
    (α := 2) (β := 1) (b := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Ψ 0 0
  refine ⟨hΨ, hint, ?_⟩
  rw [hint]; norm_num [Ψ]

/-! ### Multi-dimensional generalization and 2D/3D radial solutions -/

/-- Multi-dimensional nonclassical symmetry reduction on a finite-dimensional real inner product
space `E`: if `F' = D`, `F(u(x, t)) = e^{-β t} Ψ(x)` near `(x, t)`, `ΔΨ(x) + α Ψ(x) = 0` with
`Ψ` of class `C²` at `x`, `D(u(x, t)) ≠ 0`, and `R(u) = (α - β / D(u)) F(u)`, then `u` solves
`∂_t u = div(D(u) ∇u) + R(u)` at `(x, t)`. -/
theorem satisfiesReactionDiffusionND_of_nonclassical_reduction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D R F : ℝ → ℝ} {u : E → ℝ → ℝ} {Ψ : E → ℝ} {α β : ℝ} {x : E} {t : ℝ}
    (hFt : (fun s ↦ F (u x s)) =ᶠ[𝓝 t] fun s ↦ Real.exp (-β * s) * Ψ x)
    (hFx : (fun y ↦ F (u y t)) =ᶠ[𝓝 x] fun y ↦ Real.exp (-β * t) * Ψ y)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hu_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u z t) y)
    (hF_x : ∀ᶠ y in 𝓝 x, HasDerivAt F (D (u y t)) (u y t))
    (hΨ_cd : ContDiffAt ℝ 2 Ψ x) (hΨ_eq : Laplacian.laplacian Ψ x + α * Ψ x = 0)
    (hD_ne : D (u x t) ≠ 0) (hrel : R (u x t) = (α - β / D (u x t)) * F (u x t)) :
    SatisfiesReactionDiffusionND D R u x t := by
  have hFx_self : F (u x t) = Real.exp (-β * t) * Ψ x := hFx.self_of_nhds
  have hflux_ev : (fun y ↦ D (u y t) • fderiv ℝ (fun z ↦ u z t) y) =ᶠ[𝓝 x]
      fun y ↦ Real.exp (-β * t) • fderiv ℝ Ψ y := by
    filter_upwards [hFx.eventuallyEq_nhds, hu_x, hF_x] with y hFx_y hu_y hF_y
    have hmul : HasFDerivAt (fun z ↦ Real.exp (-β * t) * Ψ z)
        (D (u y t) • fderiv ℝ (fun z ↦ u z t) y) y :=
      (hF_y.comp_hasFDerivAt y hu_y.hasFDerivAt).congr_of_eventuallyEq hFx_y.symm
    have hΨ_y : HasFDerivAt Ψ
        ((Real.exp (-β * t))⁻¹ • (D (u y t) • fderiv ℝ (fun z ↦ u z t) y)) y :=
      (hmul.const_smul (Real.exp (-β * t))⁻¹).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp [smul_eq_mul])
    rw [hΨ_y.fderiv]; ext v; simp [smul_eq_mul]
  have hΨ'_diff : DifferentiableAt ℝ (fderiv ℝ Ψ) x :=
    (hΨ_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hflux_hd : HasFDerivAt (fun y ↦ D (u y t) • fderiv ℝ (fun z ↦ u z t) y)
      (Real.exp (-β * t) • fderiv ℝ (fderiv ℝ Ψ) x) x :=
    (hΨ'_diff.hasFDerivAt.const_smul (Real.exp (-β * t))).congr_of_eventuallyEq hflux_ev
  have hdiv_val : divergenceFlux D (fun y ↦ u y t) x = -α * F (u x t) := by
    rw [divergenceFlux_def, hflux_hd.fderiv, map_smul, ← TauCeti.laplacian_eq_traceL Ψ x,
      show Laplacian.laplacian Ψ x = -α * Ψ x by linarith, smul_eq_mul, hFx_self]; ring
  have htime_val := time_deriv_of_nonclassical hFt hu_t hF_x.self_of_nhds hFx_self hD_ne
  rw [satisfiesReactionDiffusionND_iff]
  refine ⟨hu_t, hu_x.self_of_nhds, hflux_hd.differentiableAt, ?_⟩
  rw [htime_val, hdiv_val, hrel]; ring

/-- Multi-dimensional `b`-family nonclassical symmetry ansatz on `E`:
`u(x, t) = b (1 - exp((α / (β (b - 1))) exp(-β t) Ψ(x)))`. -/
def bFamilyAnsatzND {E : Type*} (α β b : ℝ) (Ψ : E → ℝ) (x : E) (t : ℝ) : ℝ :=
  b * (1 - Real.exp (α / (β * (b - 1)) * Real.exp (-β * t) * Ψ x))

/-- Unapplied definitional equality for `bFamilyAnsatzND`. -/
theorem bFamilyAnsatzND_def {E : Type*} (α β b : ℝ) (Ψ : E → ℝ) : bFamilyAnsatzND α β b Ψ =
    fun x t ↦ b * (1 - Real.exp (α / (β * (b - 1)) * Real.exp (-β * t) * Ψ x)) := by rfl

/-- Evaluation of `bFamilyAnsatzND`. -/
@[simp] theorem bFamilyAnsatzND_apply {E : Type*} (α β b : ℝ) (Ψ : E → ℝ) (x : E) (t : ℝ) :
    bFamilyAnsatzND α β b Ψ x t =
      b * (1 - Real.exp (α / (β * (b - 1)) * Real.exp (-β * t) * Ψ x)) := by rfl

/-- Sign-repaired multi-dimensional `b`-family ansatz on `E`:
`u(x, t) = b (1 - exp((α / (β (1 - b))) exp(-β t) Ψ(x)))`. -/
def bFamilyAnsatzNDRepaired {E : Type*} (α β b : ℝ) (Ψ : E → ℝ) (x : E) (t : ℝ) : ℝ :=
  b * (1 - Real.exp (α / (β * (1 - b)) * Real.exp (-β * t) * Ψ x))

/-- Unapplied definitional equality for `bFamilyAnsatzNDRepaired`. -/
theorem bFamilyAnsatzNDRepaired_def {E : Type*} (α β b : ℝ) (Ψ : E → ℝ) :
    bFamilyAnsatzNDRepaired α β b Ψ = fun x t ↦
      b * (1 - Real.exp (α / (β * (1 - b)) * Real.exp (-β * t) * Ψ x)) := by rfl

/-- Evaluation of `bFamilyAnsatzNDRepaired`. -/
@[simp]
theorem bFamilyAnsatzNDRepaired_apply {E : Type*} (α β b : ℝ) (Ψ : E → ℝ) (x : E) (t : ℝ) :
    bFamilyAnsatzNDRepaired α β b Ψ x t =
      b * (1 - Real.exp (α / (β * (1 - b)) * Real.exp (-β * t) * Ψ x)) := by rfl

/-- `bFamilyAnsatzND` equals `bFamilyAnsatzNDRepaired` evaluated at `-Ψ`. -/
theorem bFamilyAnsatzND_eq_bFamilyAnsatzNDRepaired_neg {E : Type*} (α β b : ℝ)
    (Ψ : E → ℝ) (x : E) (t : ℝ) :
    bFamilyAnsatzND α β b Ψ x t = bFamilyAnsatzNDRepaired α β b (fun y ↦ -Ψ y) x t := by
  simp only [bFamilyAnsatzND_apply, bFamilyAnsatzNDRepaired_apply, bFamily_arg_neg]

/-- The sign-repaired multi-dimensional `b`-family ansatz solves `SatisfiesReactionDiffusionND`
whenever `Ψ` is `C²` at `x` and satisfies `ΔΨ(x) + α Ψ(x) = 0`. -/
theorem satisfiesReactionDiffusionND_bFamilyAnsatzNDRepaired
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {α β b : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    {Ψ : E → ℝ} {x : E} (t : ℝ) (hΨ_cd : ContDiffAt ℝ 2 Ψ x)
    (hΨ_eq : Laplacian.laplacian Ψ x + α * Ψ x = 0) :
    SatisfiesReactionDiffusionND (bFamilyDiffusivity α β b) (bFamilyReaction β b)
      (bFamilyAnsatzNDRepaired α β b Ψ) x t := by
  let F : ℝ → ℝ := fun w ↦ (β * (1 - b) / α) * Real.log (1 - w / b)
  let u := bFamilyAnsatzNDRepaired α β b Ψ
  have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
  have h1sub : ∀ y s, 1 - u y s / b =
      Real.exp (α / (β * (1 - b)) * Real.exp (-β * s) * Ψ y) := fun y s ↦ by
    dsimp only [u]; rw [bFamilyAnsatzNDRepaired_apply]; field_simp [hb0]; ring
  have hF_eq : ∀ y s, F (u y s) = Real.exp (-β * s) * Ψ y := fun y s ↦ by
    dsimp only [F]; rw [h1sub y s, Real.log_exp]; field_simp [hα, hβ, h1b]
  have hu_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u z t) y := by
    filter_upwards [(hΨ_cd.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)]
      with y hy
    dsimp only [u]; rw [bFamilyAnsatzNDRepaired_def]
    exact differentiableAt_bFamily_x β b (α / (β * (1 - b))) t hy
  have hub_ne : u x t ≠ b := fun heq ↦ by
    have h0 : 1 - u x t / b = 0 := by rw [heq, div_self hb0, sub_self]
    rw [h1sub x t] at h0; exact (Real.exp_pos _).ne' h0
  have hD_ne : bFamilyDiffusivity α β b (u x t) ≠ 0 := by
    rw [bFamilyDiffusivity_apply]
    exact div_ne_zero (mul_ne_zero hβ h1b) (mul_ne_zero hα (sub_ne_zero.mpr hub_ne))
  exact satisfiesReactionDiffusionND_of_nonclassical_reduction
    (Filter.Eventually.of_forall fun s ↦ hF_eq x s)
    (Filter.Eventually.of_forall fun y ↦ hF_eq y t)
    (by rw [bFamilyAnsatzNDRepaired_def]; exact differentiableAt_bFamily_t α β b (Ψ x) t)
    hu_x (Filter.Eventually.of_forall fun y ↦ hasDerivAt_log_one_sub_div hα hb0
      (by rw [h1sub y t]; exact (Real.exp_pos _).ne'))
    hΨ_cd hΨ_eq hD_ne (bFamilyReaction_eq_relationship_log hα hb1 hub_ne)

/-- The multi-dimensional `b`-family ansatz solves `SatisfiesReactionDiffusionND` whenever `Ψ` is
`C²` at `x` and satisfies `ΔΨ(x) + α Ψ(x) = 0`. -/
theorem satisfiesReactionDiffusionND_bFamilyAnsatzND
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {α β b : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    {Ψ : E → ℝ} {x : E} (t : ℝ) (hΨ_cd : ContDiffAt ℝ 2 Ψ x)
    (hΨ_eq : Laplacian.laplacian Ψ x + α * Ψ x = 0) :
    SatisfiesReactionDiffusionND (bFamilyDiffusivity α β b) (bFamilyReaction β b)
      (bFamilyAnsatzND α β b Ψ) x t := by
  rw [show bFamilyAnsatzND α β b Ψ = bFamilyAnsatzNDRepaired α β b (fun y ↦ -Ψ y) from
    funext fun y ↦ funext fun s ↦ bFamilyAnsatzND_eq_bFamilyAnsatzNDRepaired_neg α β b Ψ y s]
  exact satisfiesReactionDiffusionND_bFamilyAnsatzNDRepaired hα hβ hb0 hb1 t hΨ_cd.neg (by
    change Laplacian.laplacian (-Ψ) x + α * (-Ψ x) = 0
    rw [InnerProductSpace.laplacian_neg, Pi.neg_apply]; linarith)

private lemma satisfiesReactionDiffusionND_radial_of_helmholtz {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {β : ℝ} (hβ : 0 < β) {Ψ : E → ℝ} (hΨ_cd : ContDiff ℝ ∞ Ψ)
    (hΨ_eq : ∀ p, Laplacian.laplacian Ψ p + (1 + β) * Ψ p = 0) (p : E) (t : ℝ) :
    SatisfiesReactionDiffusionND (nonlinDiffusivity β) (nonlinReaction β)
      (bFamilyAnsatzND (1 + β) β (-β) Ψ) p t := by
  have h1β : 0 < 1 + β := by linarith
  rw [show nonlinDiffusivity β = bFamilyDiffusivity (1 + β) β (-β) from
        funext fun u ↦ (bFamilyDiffusivity_neg_self (by linarith) u).symm,
      show nonlinReaction β = bFamilyReaction β (-β) from
        funext fun u ↦ (bFamilyReaction_neg_self β u).symm]
  exact satisfiesReactionDiffusionND_bFamilyAnsatzND h1β.ne' hβ.ne' (neg_ne_zero.mpr hβ.ne')
    (by linarith) t (hΨ_cd.contDiffAt.of_le (by norm_num)) (hΨ_eq p)

private lemma bFamilyAnsatzND_radial_exact {E : Type*} {β u₀ : ℝ} (hβ : β ≠ 0) (h1β : 1 + β ≠ 0)
    (f : E → ℝ) (p : E) (t : ℝ) :
    bFamilyAnsatzND (1 + β) β (-β) (fun q ↦ -β * Real.log (1 + u₀ / β) * f q) p t =
      β * (Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * t) * f p) - 1) := by
  rw [bFamilyAnsatzND_apply, show -β - 1 = -(1 + β) by ring]
  have hexp : (1 + β) / (β * -(1 + β)) * Real.exp (-β * t) *
      (-β * Real.log (1 + u₀ / β) * f p) =
      Real.log (1 + u₀ / β) * Real.exp (-β * t) * f p := by field_simp [hβ, h1β]
  rw [hexp]; ring

private lemma mul_exp_log_sub_one_pos {β u₀ t val : ℝ} (hβ : 0 < β) (hu₀ : 0 < u₀)
    (hval : 0 < val) :
    0 < β * (Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * t) * val) - 1) :=
  mul_pos hβ (sub_pos.mpr (Real.one_lt_exp_iff.mpr
    (mul_pos (mul_pos (Real.log_pos (by linarith [div_pos hu₀ hβ])) (Real.exp_pos _)) hval)))

/-! ### 2D radial solution on `ℝ²` -/

/-- Radial Helmholtz mode in `ℝ²`: `Ψ(p) = c J₀(√α ‖p‖)` realized globally smoothly via
`Real.unitDiskBesselCosMode 0 (√α) p`. -/
def radialPsi2D (α c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c * Real.unitDiskBesselCosMode 0 (Real.sqrt α) p

/-- Unapplied definitional equality for `radialPsi2D`. -/
theorem radialPsi2D_def (α c : ℝ) :
    radialPsi2D α c = fun p ↦ c * Real.unitDiskBesselCosMode 0 (Real.sqrt α) p := by rfl

/-- Evaluation of `radialPsi2D`. -/
@[simp] theorem radialPsi2D_apply (α c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    radialPsi2D α c p = c * Real.unitDiskBesselCosMode 0 (Real.sqrt α) p := by rfl

/-- Radial evaluation `radialPsi2D α c p = c J₀(√α ‖p‖)` on `ℝ²`. -/
theorem radialPsi2D_eq_besselJ (α c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    radialPsi2D α c p = c * Real.besselJ 0 (Real.sqrt α * ‖p‖) := by
  rw [radialPsi2D_apply, Real.unitDiskBesselCosMode_def,
    show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, Real.besselJ_natCast_eq_pow_mul_besselJReduced,
    show p 0 ^ 2 + p 1 ^ 2 = ‖p‖ ^ 2 by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp]
  simp [mul_pow]

/-- Smoothness (`C^∞`) of `radialPsi2D α c` on all of `ℝ²`. -/
theorem contDiff_radialPsi2D (α c : ℝ) : ContDiff ℝ ∞ (radialPsi2D α c) := by
  rw [radialPsi2D_def]; exact contDiff_const.mul (Real.contDiff_unitDiskBesselCosMode 0 _)

/-- Global 2D Helmholtz identity `Δ(radialPsi2D α c) p + α * radialPsi2D α c p = 0`
for `α ≥ 0`. -/
theorem laplacian_radialPsi2D_add {α : ℝ} (hα : 0 ≤ α) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (radialPsi2D α c) p + α * radialPsi2D α c p = 0 := by
  have h2 : ContDiffAt ℝ 2 (Real.unitDiskBesselCosMode 0 (Real.sqrt α)) p :=
    (Real.contDiff_unitDiskBesselCosMode 0 (Real.sqrt α)).contDiffAt.of_le (by norm_num)
  rw [show radialPsi2D α c = c • Real.unitDiskBesselCosMode 0 (Real.sqrt α) from
        funext fun q ↦ by simp [radialPsi2D_apply, smul_eq_mul],
      InnerProductSpace.laplacian_smul c h2, Real.laplacian_unitDiskBesselCosMode,
      Pi.smul_apply, smul_eq_mul, Real.sq_sqrt hα]; ring

/-- The 2D radial nonclassical symmetry solution solves `SatisfiesReactionDiffusionND` for
`(nonlinDiffusivity β, nonlinReaction β)` on all of `ℝ²`. -/
theorem satisfiesReactionDiffusionND_radial2D {β : ℝ} (hβ : 0 < β) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    SatisfiesReactionDiffusionND (nonlinDiffusivity β) (nonlinReaction β)
      (bFamilyAnsatzND (1 + β) β (-β) (radialPsi2D (1 + β) c)) p t :=
  satisfiesReactionDiffusionND_radial_of_helmholtz hβ (contDiff_radialPsi2D _ c)
    (laplacian_radialPsi2D_add (by linarith) c) p t

/-- Simplified explicit form of the 2D radial solution for `c = -β ln(1 + u₀ / β)`. -/
theorem radial2D_eq_exactFormula {β u₀ : ℝ} (hβ : 0 < β) (p : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) :
    bFamilyAnsatzND (1 + β) β (-β)
        (radialPsi2D (1 + β) (-β * Real.log (1 + u₀ / β))) p t =
      β * (Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * t) *
        Real.besselJ 0 (Real.sqrt (1 + β) * ‖p‖)) - 1) := by
  rw [show radialPsi2D (1 + β) (-β * Real.log (1 + u₀ / β)) =
      fun q ↦ -β * Real.log (1 + u₀ / β) * Real.besselJ 0 (Real.sqrt (1 + β) * ‖q‖) from
    funext (radialPsi2D_eq_besselJ _ _)]
  exact bFamilyAnsatzND_radial_exact hβ.ne' (by linarith) _ p t

/-- Vanishing of the 2D radial solution on the critical circle `‖p‖ = j_{0, 1} / √(1 + β)`. -/
theorem radial2D_eq_zero_of_norm_eq {β : ℝ} (hβ : 0 < β) (c : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ = Real.besselJZero 1 / Real.sqrt (1 + β))
    (t : ℝ) :
    bFamilyAnsatzND (1 + β) β (-β) (radialPsi2D (1 + β) c) p t = 0 := by
  rw [bFamilyAnsatzND_apply, radialPsi2D_eq_besselJ, show Real.sqrt (1 + β) * ‖p‖ =
    Real.besselJZero 1 by rw [hp]; field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < 1 + β)).ne'],
    Real.besselJ_besselJZero le_rfl]; simp

/-- Strict positivity of the 2D radial solution inside the critical disk
`‖p‖ < j_{0, 1} / √(1 + β)` when `β > 0` and `u₀ > 0`. -/
theorem radial2D_pos_of_norm_lt {β u₀ : ℝ} (hβ : 0 < β) (hu₀ : 0 < u₀)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ < Real.besselJZero 1 / Real.sqrt (1 + β))
    (t : ℝ) :
    0 < bFamilyAnsatzND (1 + β) β (-β)
      (radialPsi2D (1 + β) (-β * Real.log (1 + u₀ / β))) p t := by
  rw [radial2D_eq_exactFormula hβ]; refine mul_exp_log_sub_one_pos hβ hu₀ ?_
  have hs_pos : 0 < Real.sqrt (1 + β) := Real.sqrt_pos.mpr (by linarith)
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · exact Real.besselJ_pos_of_pos_of_lt_first_zero (by norm_num)
      (mul_pos hs_pos (norm_pos_iff.mpr hp0))
      (by rw [Real.besselJOrderZero_zero_one_eq_besselJZero]; exact (lt_div_iff₀' hs_pos).mp hp)

/-! ### 3D radial solution on `ℝ³` -/

/-- Radial Helmholtz mode in `ℝ³`: `Ψ(p) = c j₀(√α ‖p‖)`. -/
def radialPsi3D (α c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  c * Real.sphericalBesselJ 0 (Real.sqrt α * ‖p‖)

/-- Unapplied definitional equality for `radialPsi3D`. -/
theorem radialPsi3D_def (α c : ℝ) :
    radialPsi3D α c = fun p ↦ c * Real.sphericalBesselJ 0 (Real.sqrt α * ‖p‖) := by rfl

/-- Evaluation of `radialPsi3D`. -/
@[simp] theorem radialPsi3D_apply (α c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    radialPsi3D α c p = c * Real.sphericalBesselJ 0 (Real.sqrt α * ‖p‖) := by rfl

/-- Value of `radialPsi3D` at the origin `0 : ℝ³`. -/
theorem radialPsi3D_zero (α c : ℝ) : radialPsi3D α c 0 = c := by simp [radialPsi3D_apply]

/-- Closed-form sinc expression for `radialPsi3D α c p` when `α > 0` and `p ≠ 0`. -/
theorem radialPsi3D_eq_sin_div {α : ℝ} (hα : 0 < α) (c : ℝ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    radialPsi3D α c p = c * Real.sin (Real.sqrt α * ‖p‖) / (Real.sqrt α * ‖p‖) := by
  rw [radialPsi3D_apply, Real.sphericalBesselJ_zero_eq
    (mul_ne_zero (Real.sqrt_pos.mpr hα).ne' (norm_ne_zero_iff.mpr hp)), mul_div_assoc]

private lemma odd_factorial_eq (k : ℕ) :
    (2 * k + 1).factorial = 2 ^ k * k.factorial * (2 * k + 1)‼ := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul, mul_comm]

/-- Power-series representation of `Real.sphericalBesselJ 0`. -/
theorem sphericalBesselJ_zero_eq_tsum (r : ℝ) : Real.sphericalBesselJ 0 r =
    ∑' k : ℕ, (-1 : ℝ) ^ k * (r ^ 2) ^ k / ((2 * k + 1).factorial : ℝ) := by
  have hR := Complex.reCLM.hasSum (Complex.hasSum_sphericalBesselJ 0 (r : ℂ))
  rw [show (fun k : ℕ ↦ Complex.reCLM (Complex.sphericalBesselJTerm 0 k (r : ℂ))) =
      fun k : ℕ ↦ (-1 : ℝ) ^ k * (r ^ 2) ^ k / ((2 * k + 1).factorial : ℝ) from funext fun k ↦ by
    rw [Complex.reCLM_apply, Complex.sphericalBesselJTerm_def, zero_add, zero_add,
      ← odd_factorial_eq k, ← pow_mul]; norm_cast] at hR
  rw [Real.sphericalBesselJ_def, hR.tsum_eq, Complex.reCLM_apply]

/-- Power-series representation `radialPsi3D α c p = c ∑' k, (-1)^k (α ‖p‖²)^k / (2k + 1)!`
for `α ≥ 0`. -/
theorem radialPsi3D_eq_tsum {α : ℝ} (hα : 0 ≤ α) (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    radialPsi3D α c p =
      c * ∑' k : ℕ, (-1 : ℝ) ^ k * (α * ‖p‖ ^ 2) ^ k / ((2 * k + 1).factorial : ℝ) := by
  rw [radialPsi3D_apply, sphericalBesselJ_zero_eq_tsum, mul_pow, Real.sq_sqrt hα]

private lemma sphericalBesselJ_zero_eq_besselJOrderReduced (r : ℝ) : Real.sphericalBesselJ 0 r =
    (Real.sqrt Real.pi / 2) * Real.besselJOrderReduced (1 / 2) (r ^ 2) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [Real.sphericalBesselJ_zero_arg, zero_pow two_ne_zero, Real.besselJOrderReduced_zero,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  · have hsymm : Real.sphericalBesselJ 0 r = Real.sphericalBesselJ 0 |r| := by
      rcases le_or_gt 0 r with hr_nn | hr_neg
      · rw [abs_of_nonneg hr_nn]
      · rw [abs_of_neg hr_neg, Real.sphericalBesselJ_zero_eq hr0,
          Real.sphericalBesselJ_zero_eq (neg_ne_zero.mpr hr0), Real.sin_neg]; ring
    have h1 := Real.besselJ_nat_add_half_eq_sqrt_mul_sphericalBesselJ 0 (abs_pos.mpr hr0)
    have h2 := Real.besselJ_eq_rpow_mul_besselJOrderReduced (1 / 2) |r|
    rw [Nat.cast_zero, zero_add] at h1; rw [h1, ← Real.sqrt_eq_rpow (|r| / 2)] at h2
    have hmul_sqrt : Real.sqrt Real.pi / 2 * Real.sqrt (2 * |r| / Real.pi) =
        Real.sqrt (|r| / 2) := by
      rw [div_eq_mul_inv, mul_comm _ (2⁻¹ : ℝ), mul_assoc, ← Real.sqrt_mul Real.pi_pos.le,
        show Real.pi * (2 * |r| / Real.pi) = 4 * (|r| / 2) by field_simp [Real.pi_ne_zero]; ring,
        Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      ring
    rw [hsymm, ← sq_abs r]
    refine mul_left_cancel₀ (Real.sqrt_pos.mpr (by positivity : 0 < 2 * |r| / Real.pi)).ne' ?_
    calc Real.sqrt (2 * |r| / Real.pi) * Real.sphericalBesselJ 0 |r|
        = Real.sqrt (|r| / 2) * Real.besselJOrderReduced (1 / 2) (|r| ^ 2) := h2
      _ = (Real.sqrt Real.pi / 2 * Real.sqrt (2 * |r| / Real.pi)) *
          Real.besselJOrderReduced (1 / 2) (|r| ^ 2) := by rw [hmul_sqrt]
      _ = _ := by ring

private lemma hasDerivAt_regZeroSingleton_real (b w : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Complex.regularizedHGFun 0 {(b : ℂ)} (-(y : ℂ) / 4)).re)
      (-(Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (-(w : ℂ) / 4)).re / 4) w := by
  have hq : HasDerivAt (fun y : ℝ ↦ -y / 4) (-1 / 4) w := by
    simpa [neg_div] using ((hasDerivAt_id' w).neg.div_const 4)
  refine (((Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re b (-w / 4)).comp w hq
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [Function.comp_apply]; congr 2; push_cast; ring)).congr_deriv ?_
  rw [show (b : ℂ) + 1 = ((b + 1 : ℝ) : ℂ) by push_cast; ring,
    show ((-w / 4 : ℝ) : ℂ) = -(w : ℂ) / 4 by push_cast; ring]; ring

private lemma besselJOrderReduced_half_ode (w : ℝ) :
    4 * w * deriv (deriv (Real.besselJOrderReduced (1 / 2))) w +
      6 * deriv (Real.besselJOrderReduced (1 / 2)) w +
      Real.besselJOrderReduced (1 / 2) w = 0 := by
  set b : ℝ := (1 / 2 : ℝ) + 1
  have hfun : (fun z : ℝ ↦ (Complex.regularizedHGFun 0 {(b : ℂ)} (-(z : ℂ) / 4)).re) =
      Real.besselJOrderReduced (1 / 2) := funext fun z ↦ by
    rw [Real.besselJOrderReduced_def]; congr 2
    simp only [b, Complex.ofReal_add, Complex.ofReal_one]
  have hd1 (y : ℝ) : deriv (Real.besselJOrderReduced (1 / 2)) y =
      -(Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (-(y : ℂ) / 4)).re / 4 :=
    (hfun ▸ hasDerivAt_regZeroSingleton_real b y).deriv
  have hd2 : HasDerivAt (deriv (Real.besselJOrderReduced (1 / 2)))
      ((Complex.regularizedHGFun 0 {((b + 2 : ℝ) : ℂ)} (-(w : ℂ) / 4)).re / 16) w :=
    (show deriv (Real.besselJOrderReduced (1 / 2)) = fun y : ℝ ↦
        (-(1 / 4 : ℝ)) * (Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (-(y : ℂ) / 4)).re from
      funext fun y ↦ by rw [hd1]; ring) ▸
    ((hasDerivAt_regZeroSingleton_real (b + 1) w).const_mul (-(1 / 4 : ℝ))).congr_deriv
      (by rw [show b + 1 + 1 = b + 2 by ring]; ring)
  have hc := congrArg Complex.re
    (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (b : ℂ) (-(w : ℂ) / 4))
  rw [Complex.add_re, Complex.re_ofReal_mul,
    show (-(w : ℂ) / 4) = ((-w / 4 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
    show (b : ℂ) + 1 = ((b + 1 : ℝ) : ℂ) by push_cast; ring,
    show (b : ℂ) + 2 = ((b + 2 : ℝ) : ℂ) by push_cast; ring,
    show ((-w / 4 : ℝ) : ℂ) = -(w : ℂ) / 4 by push_cast; ring] at hc
  rw [hd2.deriv, hd1 w, ← congrFun hfun w, hc]; dsimp only [b]; ring

private lemma radialPsi3D_eq_comp_norm_sq {α : ℝ} (hα : 0 ≤ α) (c : ℝ) :
    radialPsi3D α c = fun y : EuclideanSpace ℝ (Fin 3) ↦
      (c * (Real.sqrt Real.pi / 2)) * Real.besselJOrderReduced (1 / 2) (α * ‖y‖ ^ 2) :=
  funext fun y ↦ by
    rw [radialPsi3D_apply, sphericalBesselJ_zero_eq_besselJOrderReduced, mul_pow,
      Real.sq_sqrt hα]; ring

/-- Global smoothness (`C^∞`) of `radialPsi3D α c` on all of `ℝ³`. -/
theorem contDiff_radialPsi3D (α c : ℝ) : ContDiff ℝ ∞ (radialPsi3D α c) := by
  by_cases hα : 0 ≤ α
  · rw [radialPsi3D_eq_comp_norm_sq hα]
    exact contDiff_const.mul
      ((Real.contDiff_besselJOrderReduced (1 / 2)).comp (contDiff_const.mul (contDiff_norm_sq ℝ)))
  · have hs0 : Real.sqrt α = 0 := Real.sqrt_eq_zero'.mpr (le_of_not_ge hα)
    rw [show radialPsi3D α c = fun _ : EuclideanSpace ℝ (Fin 3) ↦ c from
      funext fun _ ↦ by simp [radialPsi3D_apply, hs0]]; exact contDiff_const

/-- Global 3D Helmholtz identity `Δ(radialPsi3D α c) p + α * radialPsi3D α c p = 0`
for `α ≥ 0`. -/
theorem laplacian_radialPsi3D_add {α : ℝ} (hα : 0 ≤ α) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    Laplacian.laplacian (radialPsi3D α c) p + α * radialPsi3D α c p = 0 := by
  let ρ : ℝ → ℝ := fun w ↦
    (c * (Real.sqrt Real.pi / 2)) * Real.besselJOrderReduced (1 / 2) (α * w)
  have hρ_cd : ContDiff ℝ ∞ ρ := contDiff_const.mul
    ((Real.contDiff_besselJOrderReduced (1 / 2)).comp (contDiff_const.mul contDiff_id))
  have hd1 (w : ℝ) : deriv ρ w = (c * (Real.sqrt Real.pi / 2)) *
      (α * deriv (Real.besselJOrderReduced (1 / 2)) (α * w)) :=
    ((((Real.analyticAt_besselJOrderReduced (1 / 2) (α * w)).differentiableAt.hasDerivAt.comp w
      (by simpa using (hasDerivAt_id' w).const_mul α)).const_mul
      (c * (Real.sqrt Real.pi / 2))).congr_deriv (by ring)).deriv
  have hd2 : deriv (deriv ρ) (‖p‖ ^ 2) = (c * (Real.sqrt Real.pi / 2)) *
      (α ^ 2 * deriv (deriv (Real.besselJOrderReduced (1 / 2))) (α * ‖p‖ ^ 2)) := by
    rw [funext hd1]
    exact (((((Real.analyticAt_besselJOrderReduced (1 / 2)
      (α * ‖p‖ ^ 2)).deriv.differentiableAt.hasDerivAt.comp (‖p‖ ^ 2)
      (by simpa using (hasDerivAt_id' (‖p‖ ^ 2)).const_mul α)).const_mul α).const_mul
      (c * (Real.sqrt Real.pi / 2))).congr_deriv (by ring)).deriv
  rw [radialPsi3D_eq_comp_norm_sq hα, (hρ_cd.of_le (by norm_num)).laplacian_comp_norm_sq p,
    finrank_euclideanSpace_fin, hd2, hd1]
  dsimp only [ρ]; push_cast
  linear_combination
    (c * (Real.sqrt Real.pi / 2) * α) * besselJOrderReduced_half_ode (α * ‖p‖ ^ 2)

/-- The first positive zero of `j₀(x) = sin(x) / x` is `π`. -/
theorem sphericalBesselJZero_zero_one : Real.sphericalBesselJZero 0 1 = Real.pi := by
  obtain ⟨m, hm, hpi_eq⟩ := (Real.sphericalBesselJ_eq_zero_iff_exists_sphericalBesselJZero 0
    Real.pi_pos).mp (by rw [Real.sphericalBesselJ_zero_eq Real.pi_ne_zero, Real.sin_pi, zero_div])
  have hz_pos : 0 < Real.sphericalBesselJZero 0 1 := Real.sphericalBesselJZero_pos 0 le_rfl
  have hz_sin : Real.sin (Real.sphericalBesselJZero 0 1) = 0 := by
    have hz0 := Real.sphericalBesselJ_sphericalBesselJZero 0 le_rfl
    rw [Real.sphericalBesselJ_zero_eq hz_pos.ne', div_eq_zero_iff] at hz0
    exact hz0.resolve_right hz_pos.ne'
  refine le_antisymm (hpi_eq ▸ (Real.strictMono_sphericalBesselJZero 0).monotone hm) ?_
  by_contra! hlt; exact (Real.sin_pos_of_pos_of_lt_pi hz_pos hlt).ne' hz_sin

/-- The 3D radial nonclassical symmetry solution solves `SatisfiesReactionDiffusionND` for
`(nonlinDiffusivity β, nonlinReaction β)` on all of `ℝ³`. -/
theorem satisfiesReactionDiffusionND_radial3D {β : ℝ} (hβ : 0 < β) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    SatisfiesReactionDiffusionND (nonlinDiffusivity β) (nonlinReaction β)
      (bFamilyAnsatzND (1 + β) β (-β) (radialPsi3D (1 + β) c)) p t :=
  satisfiesReactionDiffusionND_radial_of_helmholtz hβ (contDiff_radialPsi3D _ c)
    (laplacian_radialPsi3D_add (by linarith) c) p t

/-- Vanishing of the 3D radial solution on the critical sphere `‖p‖ = π / √(1 + β)`. -/
theorem radial3D_eq_zero_of_norm_eq {β : ℝ} (hβ : 0 < β) (c : ℝ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = Real.pi / Real.sqrt (1 + β)) (t : ℝ) :
    bFamilyAnsatzND (1 + β) β (-β) (radialPsi3D (1 + β) c) p t = 0 := by
  rw [bFamilyAnsatzND_apply, radialPsi3D_apply, show Real.sqrt (1 + β) * ‖p‖ = Real.pi by
    rw [hp]; field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < 1 + β)).ne'],
    ← sphericalBesselJZero_zero_one, Real.sphericalBesselJ_sphericalBesselJZero 0 le_rfl]; simp

/-- Strict positivity of the 3D radial solution inside the critical ball `‖p‖ < π / √(1 + β)`
when `β > 0` and `u₀ > 0`. -/
theorem radial3D_pos_of_norm_lt {β u₀ : ℝ} (hβ : 0 < β) (hu₀ : 0 < u₀)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ < Real.pi / Real.sqrt (1 + β)) (t : ℝ) :
    0 < bFamilyAnsatzND (1 + β) β (-β)
      (radialPsi3D (1 + β) (-β * Real.log (1 + u₀ / β))) p t := by
  rw [radialPsi3D_def, bFamilyAnsatzND_radial_exact hβ.ne' (by linarith)]
  refine mul_exp_log_sub_one_pos hβ hu₀ ?_
  have hs_pos : 0 < Real.sqrt (1 + β) := Real.sqrt_pos.mpr (by linarith)
  rcases eq_or_ne p 0 with rfl | hp0; · simp
  · have harg_pos : 0 < Real.sqrt (1 + β) * ‖p‖ := mul_pos hs_pos (norm_pos_iff.mpr hp0)
    rw [Real.sphericalBesselJ_zero_eq harg_pos.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi harg_pos ((lt_div_iff₀' hs_pos).mp hp)) harg_pos

end Papers.arxiv_2202_08915

end
