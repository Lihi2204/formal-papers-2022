/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annalisa Iuorio, Christian Kuehn,
   "Single-spike solutions to the 1D shadow Gierer-Meinhardt problem", arXiv:2205.04832 (v1),
   https://arxiv.org/abs/2205.04832, DOI: https://doi.org/10.1016/j.aml.2022.108147. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04832.ExplicitSpike

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Finite-Domain Neumann Boundary Asymptotics and Discrepancy Analysis

Formalizes the finite-domain 1D shadow Gierer-Meinhardt Neumann boundary value problem
Eq. (1) on `Ω = [-L, L]`, its characterization for lifted scalar profiles, sharp
exponential tail and flux bounds for Eqs. (11) and (12), and the
boundary-discrepancy and rescaling analyses for Sections 1–2 of Annalisa Iuorio and Christian
Kuehn, *Single-spike solutions to the 1D shadow Gierer-Meinhardt problem* (`arXiv:2205.04832v1`).

## Main declarations

* `Papers.arxiv_2205_04832.IsShadowGMNeumannSol`: canonical finite-domain Neumann BVP predicate
  for Eq. (1) on `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) L`, with `_def`/`_iff`,
  lifted characterization `isShadowGMNeumannSol_lift_iff`, and non-vacuity witnesses
  `isShadowGMNeumannSol_const_one`, `not_isShadowGMNeumannSol_const_two`,
  `not_isShadowGMNeumannSol_exp`.
* `Papers.arxiv_2205_04832.not_isShadowGMNeumannSol_spikeSolX`,
  `Papers.arxiv_2205_04832.not_isShadowGMNeumannSol_spikeSolP2`,
  `Papers.arxiv_2205_04832.counterexample_boundary_p2`: exact finite-domain Neumann discrepancy
  of Eqs. (12) and (2) for all `L > 0` and concrete parameter witness.
* `Papers.arxiv_2205_04832.spikeSol_le_exp_bound`,
  `Papers.arxiv_2205_04832.abs_deriv_spikeSol_le_exp_bound`,
  `Papers.arxiv_2205_04832.spikeSolX_le_exp_bound`,
  `Papers.arxiv_2205_04832.abs_deriv_spikeSolX_le_exp_bound`: sharp global exponential decay
  bounds on profile amplitudes and derivatives.
* `Papers.arxiv_2205_04832.IsShadowGMWholeLineSol.on_closedBall_pde_and_pos`,
  `Papers.arxiv_2205_04832.tendsto_spikeSolX_right_atTop`,
  `Papers.arxiv_2205_04832.tendsto_spikeSolX_left_atTop`,
  `Papers.arxiv_2205_04832.tendsto_deriv_spikeSolX_right_atTop`,
  `Papers.arxiv_2205_04832.tendsto_deriv_spikeSolX_left_atTop`,
  `Papers.arxiv_2205_04832.tendsto_spikeSolX_right_eps`,
  `Papers.arxiv_2205_04832.tendsto_spikeSolX_left_eps`,
  `Papers.arxiv_2205_04832.tendsto_deriv_spikeSolX_right_eps`,
  `Papers.arxiv_2205_04832.tendsto_deriv_spikeSolX_left_eps`: repaired asymptotic interior-spike
  Neumann boundary behavior as `L → +∞` and as `ε → 0⁺`.
* `Papers.arxiv_2205_04832.deriv_spikeSolX_mul_eps_neg`,
  `Papers.arxiv_2205_04832.not_isShadowGMNeumannSol_spikeSolX_mul_eps`,
  `Papers.arxiv_2205_04832.counterexample_boundary_scaling_rescaled`,
  `Papers.arxiv_2205_04832.deriv_spikeSol_boundary_at_peak`,
  `Papers.arxiv_2205_04832.tendsto_spikeSol_boundary_origin_atTop`: literal `ρ* = L` (`x* = L ε`)
  boundary-flux discrepancy for `0 < ε < 1`, concrete witness, and `ρ`-coordinate decay.
* `Papers.arxiv_2205_04832.deriv_spikeSolX_right_boundary_eq_zero`,
  `Papers.arxiv_2205_04832.spikeSol_rescaled_boundary_at_peak`,
  `Papers.arxiv_2205_04832.tendsto_spikeSolX_boundary_origin_atTop`,
  `Papers.arxiv_2205_04832.tendsto_spikeSolX_boundary_origin_eps`,
  `Papers.arxiv_2205_04832.tendsto_spikeSolX_boundary_left_atTop`,
  `Papers.arxiv_2205_04832.tendsto_spikeSolX_boundary_left_eps`,
  `Papers.arxiv_2205_04832.tendsto_deriv_spikeSolX_boundary_left_atTop`,
  `Papers.arxiv_2205_04832.tendsto_deriv_spikeSolX_boundary_left_eps`,
  `Papers.arxiv_2205_04832.hasDerivWithinAt_spikeSolX_right_boundary`: repaired boundary-spike
  scaling `ρ* = L / ε` (`x* = L`) with exact zero flux at `x = L` and exponential decay at
  `0`, `-L`.

## Source correspondence

* Source file: `Arxiv_IK.tex`, Sections 1–2 (`lines 88–172`).
* Eq. (1) (`lines 89–96`): `Papers.arxiv_2205_04832.IsShadowGMNeumannSol`,
  `Papers.arxiv_2205_04832.isShadowGMNeumannSol_lift_iff`.
* Eqs. (2) and (12) (`lines 104–107`, `169–172`):
  `Papers.arxiv_2205_04832.not_isShadowGMNeumannSol_spikeSolX`,
  `Papers.arxiv_2205_04832.not_isShadowGMNeumannSol_spikeSolP2`,
  `Papers.arxiv_2205_04832.counterexample_boundary_p2`.
* Eq. (3c) (`lines 122, 167`):
  `Papers.arxiv_2205_04832.spikeSolX_le_exp_bound`,
  `Papers.arxiv_2205_04832.abs_deriv_spikeSolX_le_exp_bound`,
  `Papers.arxiv_2205_04832.tendsto_deriv_spikeSolX_right_atTop`,
  `Papers.arxiv_2205_04832.tendsto_deriv_spikeSolX_right_eps`.
* Boundary-spike scaling (`lines 117, 126, 167, 172`):
  `Papers.arxiv_2205_04832.deriv_spikeSolX_mul_eps_neg`,
  `Papers.arxiv_2205_04832.not_isShadowGMNeumannSol_spikeSolX_mul_eps`,
  `Papers.arxiv_2205_04832.deriv_spikeSolX_right_boundary_eq_zero`,
  `Papers.arxiv_2205_04832.tendsto_spikeSolX_boundary_origin_atTop`,
  `Papers.arxiv_2205_04832.tendsto_deriv_spikeSolX_boundary_left_eps`,
  `Papers.arxiv_2205_04832.hasDerivWithinAt_spikeSolX_right_boundary`.

## Formalization Notes

* Eqs. (2) and (12) are described in Sections 1–2 (`lines 103–107`,
  `169–172`) as explicit single-spike solutions to the finite-domain Neumann problem
  Eq. (1) on `[-L, L]`. Because their derivative vanishes solely at `x*` while `-L ≠ L`,
  they never satisfy exact zero Neumann boundary conditions at both endpoints for any `L > 0`
  (`Papers.arxiv_2205_04832.not_isShadowGMNeumannSol_spikeSolX`,
  `Papers.arxiv_2205_04832.counterexample_boundary_p2`); rather, the boundary flux decays
  exponentially as `O(ε⁻¹ exp(-|±L - x*| / ε))` (`L → +∞` or `ε → 0⁺` when `|x*| < L`).
* Lines `117`, `126`, and `172` specify boundary spikes by setting `ρ* = L` alongside
  `x* = ρ* ε` (`ρ = x / ε`). For `0 < ε < 1`, `x* = L ε ∈ (0, L)` is an interior point,
  yielding strictly negative flux at `x = L`
  (`Papers.arxiv_2205_04832.deriv_spikeSolX_mul_eps_neg`,
  `Papers.arxiv_2205_04832.counterexample_boundary_scaling_rescaled`). Replacing `ρ* = L` by
  `ρ* = L / ε` (`x* = L`) gives exact zero flux at `x = L` and exponential decay at `x = 0` and
  `x = -L` as `L → +∞` or `ε → 0⁺`.
-/

public section

namespace Papers.arxiv_2205_04832

open Filter InnerProductSpace Laplacian Set Topology

/-! ### 1. Canonical Finite-Domain Neumann BVP (Eq. (1)) -/

/-- Canonical classical solution predicate for the finite-domain 1D shadow Gierer-Meinhardt
Neumann boundary value problem Eq. (1) on `Ω = Metric.closedBall 0 L` (`[-L, L]`). -/
def IsShadowGMNeumannSol (p ε L : ℝ) (u : EuclideanSpace ℝ (Fin 1) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Metric.closedBall 0 L) ∧
    (∀ x ∈ Metric.closedBall 0 L, 0 < u x) ∧
    (∀ x ∈ Metric.ball 0 L, ε ^ 2 * Δ u x - u x + u x ^ p = 0) ∧
    ∀ x ∈ Metric.sphere 0 L, HasDerivWithinAt (fun t : ℝ ↦ u (t • x)) 0 (Set.Iic 1) 1

/-- Explicit defining formula for `Papers.arxiv_2205_04832.IsShadowGMNeumannSol`. -/
theorem isShadowGMNeumannSol_def (p ε L : ℝ) (u : EuclideanSpace ℝ (Fin 1) → ℝ) :
    IsShadowGMNeumannSol p ε L u =
      (ContDiffOn ℝ 2 u (Metric.closedBall 0 L) ∧
        (∀ x ∈ Metric.closedBall 0 L, 0 < u x) ∧
        (∀ x ∈ Metric.ball 0 L, ε ^ 2 * Δ u x - u x + u x ^ p = 0) ∧
        ∀ x ∈ Metric.sphere 0 L, HasDerivWithinAt (fun t : ℝ ↦ u (t • x)) 0 (Set.Iic 1) 1) := by
  rfl

@[simp, grind =]
theorem isShadowGMNeumannSol_iff (p ε L : ℝ) (u : EuclideanSpace ℝ (Fin 1) → ℝ) :
    IsShadowGMNeumannSol p ε L u ↔
      ContDiffOn ℝ 2 u (Metric.closedBall 0 L) ∧
        (∀ x ∈ Metric.closedBall 0 L, 0 < u x) ∧
        (∀ x ∈ Metric.ball 0 L, ε ^ 2 * Δ u x - u x + u x ^ p = 0) ∧
        ∀ x ∈ Metric.sphere 0 L, HasDerivWithinAt (fun t : ℝ ↦ u (t • x)) 0 (Set.Iic 1) 1 := by
  exact Iff.rfl

private lemma norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [PiLp.norm_eq_of_L2]
  simp [Finset.univ_unique, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma norm_single_fin_one (r : ℝ) : ‖EuclideanSpace.single (0 : Fin 1) r‖ = |r| := by
  rw [norm_fin_one]
  simp

private lemma mem_closedBall_fin_one_iff {L : ℝ} (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ Metric.closedBall 0 L ↔ x 0 ∈ Set.Icc (-L) L := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_fin_one, abs_le, Set.mem_Icc]

private lemma mem_ball_fin_one_iff {L : ℝ} (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ Metric.ball 0 L ↔ x 0 ∈ Set.Ioo (-L) L := by
  rw [Metric.mem_ball, dist_zero_right, norm_fin_one, abs_lt, Set.mem_Ioo]

private lemma mem_sphere_fin_one_iff {L : ℝ} (hL : 0 ≤ L) (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ Metric.sphere 0 L ↔ x 0 = L ∨ x 0 = -L := by
  rw [Metric.mem_sphere, dist_zero_right, norm_fin_one, abs_eq hL]

private lemma hasDerivAt_lift_ray {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (x : EuclideanSpace ℝ (Fin 1)) :
    HasDerivAt (fun t : ℝ ↦ g ((t • x) 0)) (deriv g (x 0) * x 0) 1 := by
  have hfun : (fun t : ℝ ↦ g ((t • x) 0)) = fun t : ℝ ↦ g (t * x 0) := by
    ext t
    simp [PiLp.smul_apply, smul_eq_mul]
  rw [hfun]
  have hinner : HasDerivAt (fun t : ℝ ↦ t * x 0) (x 0) 1 := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id (1 : ℝ)).mul_const (x 0)
  have houter : HasDerivAt g (deriv g (x 0)) ((fun t : ℝ ↦ t * x 0) 1) := by
    simpa only [one_mul] using (hg (x 0)).hasDerivAt
  exact houter.comp 1 hinner

private lemma deriv_eq_zero_of_single_sphere {g : ℝ → ℝ} (hg : Differentiable ℝ g) {L r : ℝ}
    (hr : r ≠ 0) (hs : EuclideanSpace.single (0 : Fin 1) r ∈ Metric.sphere 0 L)
    (hbc : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ Metric.sphere 0 L →
      HasDerivWithinAt (fun t : ℝ ↦ g ((t • x) 0)) 0 (Set.Iic 1) 1) :
    deriv g r = 0 := by
  have h0 := (hbc _ hs).derivWithin (uniqueDiffWithinAt_Iic 1)
  have h1 := ((hasDerivAt_lift_ray hg (EuclideanSpace.single (0 : Fin 1) r)).hasDerivWithinAt
    (s := Set.Iic 1)).derivWithin (uniqueDiffWithinAt_Iic 1)
  rw [h0] at h1
  have hsingle : (EuclideanSpace.single (0 : Fin 1) r) 0 = r := by simp
  rw [hsingle] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_right hr

/-- Characterization of `Papers.arxiv_2205_04832.IsShadowGMNeumannSol` for lifted `C^2`
scalar profiles `x ↦ g (x 0)` on `[-L, L]` (`0 < L`). -/
theorem isShadowGMNeumannSol_lift_iff {p ε L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) :
    IsShadowGMNeumannSol p ε L (fun x ↦ g (x 0)) ↔
      (∀ r ∈ Set.Icc (-L) L, 0 < g r) ∧
        (∀ r ∈ Set.Ioo (-L) L, ε ^ 2 * deriv (deriv g) r - g r + g r ^ p = 0) ∧
        deriv g L = 0 ∧ deriv g (-L) = 0 := by
  have hproj : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hreg : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0))
      (Metric.closedBall 0 L) :=
    (hg.comp (hproj.of_le le_top)).contDiffOn
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  rw [isShadowGMNeumannSol_iff]
  constructor
  · rintro ⟨_, hpos, hpde, hbc⟩
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, ?_, ?_⟩
    · have hx : EuclideanSpace.single (0 : Fin 1) r ∈ Metric.closedBall 0 L := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_single_fin_one, abs_le]
        exact hr
      simpa using hpos _ hx
    · have hx : EuclideanSpace.single (0 : Fin 1) r ∈ Metric.ball 0 L := by
        rw [Metric.mem_ball, dist_zero_right, norm_single_fin_one, abs_lt]
        exact hr
      have hp := hpde _ hx
      rw [laplacian_lift_fin_one g] at hp
      simpa using hp
    · have hx : EuclideanSpace.single (0 : Fin 1) L ∈ Metric.sphere 0 L := by
        rw [Metric.mem_sphere, dist_zero_right, norm_single_fin_one, abs_of_pos hL]
      exact deriv_eq_zero_of_single_sphere hg_diff hL.ne' hx hbc
    · have hx : EuclideanSpace.single (0 : Fin 1) (-L) ∈ Metric.sphere 0 L := by
        rw [Metric.mem_sphere, dist_zero_right, norm_single_fin_one, abs_neg, abs_of_pos hL]
      exact deriv_eq_zero_of_single_sphere hg_diff (neg_ne_zero.mpr hL.ne') hx hbc
  · rintro ⟨hpos, hpde, hR, hL'⟩
    refine ⟨hreg, fun x hx ↦ hpos _ ((mem_closedBall_fin_one_iff x).mp hx), fun x hx ↦ ?_,
      fun x hx ↦ ?_⟩
    · rw [laplacian_lift_fin_one g x]
      exact hpde _ ((mem_ball_fin_one_iff x).mp hx)
    · have hhd := (hasDerivAt_lift_ray hg_diff x).hasDerivWithinAt (s := Set.Iic 1)
      rcases (mem_sphere_fin_one_iff hL.le x).mp hx with hxL | hxL
      · simpa [hxL, hR] using hhd
      · simpa [hxL, hL'] using hhd

/-- Non-vacuity check: the constant profile `u ≡ 1` solves `IsShadowGMNeumannSol`. -/
theorem isShadowGMNeumannSol_const_one (p ε : ℝ) {L : ℝ} (hL : 0 < L) :
    IsShadowGMNeumannSol p ε L (fun _ ↦ 1) := by
  rw [isShadowGMNeumannSol_lift_iff hL (contDiff_const (c := (1 : ℝ)))]
  have hderiv : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ 1
  simp [hderiv]

/-- Non-tautology check (interior PDE): for `1 < p` and `0 < L`, `u ≡ 2` is not a solution. -/
theorem not_isShadowGMNeumannSol_const_two {p ε L : ℝ} (hp : 1 < p) (hL : 0 < L) :
    ¬ IsShadowGMNeumannSol p ε L (fun _ ↦ 2) := by
  rw [isShadowGMNeumannSol_lift_iff hL (contDiff_const (c := (2 : ℝ)))]
  rintro ⟨_, hpde, _, _⟩
  have h0 := hpde 0 (by constructor <;> linarith)
  have hderiv : deriv (fun _ : ℝ ↦ (2 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ 2
  rw [hderiv, deriv_const] at h0
  have h2p : (2 : ℝ) < (2 : ℝ) ^ p := by
    conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp
  linarith

/-- Non-tautology check (Neumann BC): `x ↦ exp (x 0)` fails `IsShadowGMNeumannSol` for `0 < L`
because its derivative at `L` is nonzero. -/
theorem not_isShadowGMNeumannSol_exp (p ε : ℝ) {L : ℝ} (hL : 0 < L) :
    ¬ IsShadowGMNeumannSol p ε L (fun x ↦ Real.exp (x 0)) := by
  rw [isShadowGMNeumannSol_lift_iff hL Real.contDiff_exp]
  rintro ⟨_, _, hR, _⟩
  rw [Real.deriv_exp] at hR
  exact (Real.exp_pos L).ne' hR

/-! ### 2. Finite-Domain Interior & Boundary Discrepancy (Eqs. (2) and (12)) -/

private lemma tanh_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr ht) (Real.cosh_pos t)

/-- Finite-domain Neumann discrepancy (Eq. (12)): for any `1 < p`, `0 < ε`, `0 < L`,
and peak `x* : ℝ`, `spikeSolX p ε xStar` fails the exact Neumann BVP `IsShadowGMNeumannSol`
because `deriv (spikeSolX p ε xStar)` vanishes only at `x*` whereas `-L ≠ L`. -/
theorem not_isShadowGMNeumannSol_spikeSolX {p ε L : ℝ} (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (xStar : ℝ) :
    ¬ IsShadowGMNeumannSol p ε L (fun x ↦ spikeSolX p ε xStar (x 0)) := by
  have hsm : ContDiff ℝ 2 (spikeSolX p ε xStar) :=
    (contDiff_spikeSolX hp hε xStar).of_le (by norm_num)
  rw [isShadowGMNeumannSol_lift_iff hL hsm]
  rintro ⟨_, _, hR, hL'⟩
  have h1 := (deriv_spikeSolX_eq_zero_iff hp hε xStar L).mp hR
  have h2 := (deriv_spikeSolX_eq_zero_iff hp hε xStar (-L)).mp hL'
  linarith

/-- Classical `p = 2` profile Eq. (2) fails the exact finite-domain Neumann BVP for every
`0 < ε` and `0 < L`. -/
theorem not_isShadowGMNeumannSol_spikeSolP2 {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    ¬ IsShadowGMNeumannSol 2 ε L (fun x ↦ spikeSolP2 ε (x 0)) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ spikeSolP2 ε (x 0)) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ spikeSolX 2 ε 0 (x 0) := by
    ext x
    exact (spikeSolX_two_zero_eq_spikeSolP2 hε (x 0)).symm
  rw [heq]
  exact not_isShadowGMNeumannSol_spikeSolX (by norm_num) hε hL 0

/-- Concrete counterexample for Eq. (2) at `p = 2`, `ε = 1 / 10`, `L = 1`, `x* = 0`:
`spikeSolP2 (1 / 10)` fails `IsShadowGMNeumannSol 2 (1 / 10) 1` and has strictly negative
derivative at `x = 1`. -/
theorem counterexample_boundary_p2 :
    ¬ IsShadowGMNeumannSol 2 (1 / 10) 1 (fun x ↦ spikeSolP2 (1 / 10) (x 0)) ∧
      deriv (spikeSolP2 (1 / 10)) 1 < 0 := by
  refine ⟨not_isShadowGMNeumannSol_spikeSolP2 (by norm_num) (by norm_num), ?_⟩
  have heq : spikeSolP2 (1 / 10) = spikeSolX 2 (1 / 10) 0 :=
    funext fun x ↦ (spikeSolX_two_zero_eq_spikeSolP2 (by norm_num) x).symm
  rw [heq, deriv_spikeSolX (by norm_num) (by norm_num) 0 1]
  have htanh : 0 < Real.tanh (((2 : ℝ) - 1) / 2 * ((1 - 0) / (1 / 10))) :=
    tanh_pos_of_pos (by norm_num)
  have hu : 0 < spikeSolX 2 (1 / 10) 0 1 := spikeSolX_pos (by norm_num) (1 / 10) 0 1
  have hdiv : 0 < Real.tanh (((2 : ℝ) - 1) / 2 * ((1 - 0) / (1 / 10))) / (1 / 10) :=
    div_pos htanh (by norm_num)
  nlinarith

/-- Sharp global exponential upper bound for `spikeSol p ρStar`:
`u_s(ρ) ≤ (2 (1 + p)) ^ (1 / (p - 1)) * exp (-|ρ - ρ*|)` for all `1 < p`. -/
theorem spikeSol_le_exp_bound {p : ℝ} (hp : 1 < p) (ρStar ρ : ℝ) :
    spikeSol p ρStar ρ ≤ (2 * (1 + p)) ^ (1 / (p - 1)) * Real.exp (-|ρ - ρStar|) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.ne
  have hp1p : 0 < 1 + p := by linarith
  set t : ℝ := (p - 1) * |ρ - ρStar|
  have hcosh_eq : Real.cosh ((1 - p) * (ρ - ρStar)) = Real.cosh t := by
    rcases abs_choice (ρ - ρStar) with hpos | hneg
    · have harg : (1 - p) * (ρ - ρStar) = -t := by dsimp [t]; rw [hpos]; ring
      rw [harg, Real.cosh_neg]
    · have harg : (1 - p) * (ρ - ρStar) = t := by dsimp [t]; rw [hneg]; ring
      rw [harg]
  have hcosh_lb : Real.exp t / 2 ≤ 1 + Real.cosh t := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-t)]
  have hfrac_pos : 0 < (1 + Real.cosh t) / (1 + p) :=
    div_pos (by linarith [Real.one_le_cosh t]) hp1p
  have hbase_le : (1 + p) / (1 + Real.cosh t) ≤ 2 * (1 + p) * Real.exp (-t) := by
    have hdiv : (1 + p) / (1 + Real.cosh t) ≤ (1 + p) / (Real.exp t / 2) :=
      div_le_div_of_nonneg_left hp1p.le (div_pos (Real.exp_pos t) zero_lt_two) hcosh_lb
    refine hdiv.trans_eq ?_
    rw [Real.exp_neg]
    ring
  have hpow_le := Real.rpow_le_rpow (div_pos hp1p (by linarith [Real.one_le_cosh t])).le
    hbase_le (div_pos one_pos hp1).le
  have hexp_pow : (Real.exp (-t)) ^ (1 / (p - 1)) = Real.exp (-|ρ - ρStar|) := by
    rw [← Real.exp_mul]
    congr 1
    dsimp [t]
    field_simp [hp1.ne']
  have hlhs : spikeSol p ρStar ρ = ((1 + p) / (1 + Real.cosh t)) ^ (1 / (p - 1)) := by
    rw [spikeSol_apply, hcosh_eq]
    have hneg_exp : (1 : ℝ) / (1 - p) = -(1 / (p - 1)) := by
      field_simp [hp1.ne', h1p]
      ring
    rw [hneg_exp, Real.rpow_neg hfrac_pos.le, ← Real.inv_rpow hfrac_pos.le, inv_div]
  rw [hlhs]
  refine hpow_le.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, hexp_pow]

/-- Sharp global exponential bound on the rescaled derivative `|u_s'(ρ)|`. -/
theorem abs_deriv_spikeSol_le_exp_bound {p : ℝ} (hp : 1 < p) (ρStar ρ : ℝ) :
    |deriv (spikeSol p ρStar) ρ| ≤ (2 * (1 + p)) ^ (1 / (p - 1)) * Real.exp (-|ρ - ρStar|) :=
  (abs_deriv_spikeSol_lt hp ρStar ρ).le.trans (spikeSol_le_exp_bound hp ρStar ρ)

/-- Sharp global exponential upper bound for `spikeSolX p ε xStar`:
`u_s(x) ≤ (2 (1 + p)) ^ (1 / (p - 1)) * exp (-|x - x*| / ε)`. -/
theorem spikeSolX_le_exp_bound {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (xStar x : ℝ) :
    spikeSolX p ε xStar x ≤ (2 * (1 + p)) ^ (1 / (p - 1)) * Real.exp (-|x - xStar| / ε) := by
  rw [spikeSolX_eq_spikeSol hε xStar x]
  have habs : |x / ε - xStar / ε| = |x - xStar| / ε := by
    rw [show x / ε - xStar / ε = (x - xStar) / ε by ring, abs_div, abs_of_pos hε]
  simpa only [habs, neg_div] using spikeSol_le_exp_bound hp (xStar / ε) (x / ε)

private lemma abs_deriv_spikeSolX_lt {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (xStar x : ℝ) :
    |deriv (spikeSolX p ε xStar) x| < spikeSolX p ε xStar x / ε := by
  have hu : 0 < spikeSolX p ε xStar x := spikeSolX_pos (by linarith) ε xStar x
  have ht : |Real.tanh ((p - 1) / 2 * ((x - xStar) / ε))| < 1 :=
    abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  rw [deriv_spikeSolX hp hε xStar x, abs_mul, abs_neg, abs_div, abs_of_pos hε, abs_of_pos hu,
    div_mul_comm]
  exact mul_lt_of_lt_one_right (div_pos hu hε) ht

/-- Sharp global exponential bound on the original-variable derivative `|u_s'(x)|`. -/
theorem abs_deriv_spikeSolX_le_exp_bound {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (xStar x : ℝ) :
    |deriv (spikeSolX p ε xStar) x| ≤
      (2 * (1 + p)) ^ (1 / (p - 1)) * Real.exp (-|x - xStar| / ε) / ε :=
  (abs_deriv_spikeSolX_lt hp hε xStar x).le.trans
    (div_le_div_of_nonneg_right (spikeSolX_le_exp_bound hp hε xStar x) hε.le)

/-- Any whole-line solution to the 1D shadow Gierer-Meinhardt equation automatically satisfies the
regularity, positivity, and interior PDE clauses of `IsShadowGMNeumannSol` on every
`Metric.closedBall 0 L`. -/
theorem IsShadowGMWholeLineSol.on_closedBall_pde_and_pos {p ε : ℝ}
    {u : EuclideanSpace ℝ (Fin 1) → ℝ} (hu : IsShadowGMWholeLineSol p ε u) (L : ℝ) :
    ContDiffOn ℝ 2 u (Metric.closedBall 0 L) ∧
      (∀ x ∈ Metric.closedBall 0 L, 0 < u x) ∧
      (∀ x ∈ Metric.ball 0 L, ε ^ 2 * Δ u x - u x + u x ^ p = 0) := by
  rw [isShadowGMWholeLineSol_iff] at hu
  exact ⟨hu.1.contDiffOn, fun x _ ↦ hu.2.1 x, fun x _ ↦ hu.2.2 x⟩

private lemma tendsto_exp_neg_div_atTop {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun L ↦ Real.exp (-f L / ε)) atTop (𝓝 0) := by
  have hneg : Tendsto (fun L ↦ -(f L / ε)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (hf.atTop_div_const hε)
  exact (Real.tendsto_exp_atBot.comp hneg).congr fun L ↦ by simp [neg_div]

private lemma tendsto_abs_sub_atTop (xStar : ℝ) :
    Tendsto (fun L : ℝ ↦ |L - xStar|) atTop atTop := by
  have hshift : Tendsto (fun L : ℝ ↦ L - xStar) atTop atTop :=
    (tendsto_id.atTop_add (tendsto_const_nhds (x := -xStar))).congr
      fun L ↦ (sub_eq_add_neg L xStar).symm
  exact tendsto_atTop_mono (fun L ↦ le_abs_self (L - xStar)) hshift

private lemma tendsto_abs_neg_sub_atTop (xStar : ℝ) :
    Tendsto (fun L : ℝ ↦ |-L - xStar|) atTop atTop := by
  have hshift : Tendsto (fun L : ℝ ↦ L + xStar) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono (fun L ↦ ?_) hshift
  rw [show -L - xStar = -(L + xStar) by ring, abs_neg]
  exact le_abs_self (L + xStar)

private lemma tendsto_deriv_spikeSolX_of_abs_atTop {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε)
    (xStar : ℝ) {g f : ℝ → ℝ} (hg : Tendsto f atTop atTop)
    (habs : ∀ L, |g L - xStar| = f L) :
    Tendsto (fun L ↦ deriv (spikeSolX p ε xStar) (g L)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hbound : Tendsto
      (fun L ↦ (2 * (1 + p)) ^ (1 / (p - 1)) * Real.exp (-f L / ε) / ε) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_exp_neg_div_atTop hg hε).const_mul ((2 * (1 + p)) ^ (1 / (p - 1)))).div_const ε
  exact squeeze_zero (fun _ ↦ abs_nonneg _)
    (fun L ↦ by simpa only [Function.comp_def, habs L] using
      abs_deriv_spikeSolX_le_exp_bound hp hε xStar (g L))
    hbound

private lemma tendsto_spikeSolX_nhdsGT_zero {p : ℝ} (hp : 1 < p) {xStar x : ℝ} (hx : x ≠ xStar) :
    Tendsto (fun ε : ℝ ↦ spikeSolX p ε xStar x) (𝓝[>] 0) (𝓝 0) := by
  have hd : 0 < |x - xStar| := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hexp : Tendsto (fun ε : ℝ ↦ Real.exp (-|x - xStar| / ε)) (𝓝[>] 0) (𝓝 0) := by
    have hdiv : Tendsto (fun ε : ℝ ↦ |x - xStar| * ε⁻¹) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hd tendsto_inv_nhdsGT_zero
    have hneg : Tendsto (fun ε : ℝ ↦ -(|x - xStar| * ε⁻¹)) (𝓝[>] 0) atBot :=
      tendsto_neg_atTop_atBot.comp hdiv
    exact (Real.tendsto_exp_atBot.comp hneg).congr fun ε ↦ by simp [div_eq_mul_inv]
  have hbound : Tendsto
      (fun ε : ℝ ↦ (2 * (1 + p)) ^ (1 / (p - 1)) * Real.exp (-|x - xStar| / ε))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hexp.const_mul ((2 * (1 + p)) ^ (1 / (p - 1)))
  refine squeeze_zero' (.of_forall fun _ ↦ (spikeSolX_pos (by linarith) _ xStar x).le) ?_ hbound
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact spikeSolX_le_exp_bound hp hε xStar x

private lemma tendsto_deriv_spikeSolX_nhdsGT_zero {p : ℝ} (hp : 1 < p) {xStar x : ℝ}
    (hx : x ≠ xStar) :
    Tendsto (fun ε : ℝ ↦ deriv (spikeSolX p ε xStar) x) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  set d : ℝ := |x - xStar|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hx)
  have ht : Tendsto (fun ε : ℝ ↦ d * ε⁻¹) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hd tendsto_inv_nhdsGT_zero
  have hmul : Tendsto (fun ε : ℝ ↦ (d * ε⁻¹) * Real.exp (-(d * ε⁻¹))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht
    simpa only [Function.comp_def, pow_one] using h1
  have hbound : Tendsto
      (fun ε : ℝ ↦ ((2 * (1 + p)) ^ (1 / (p - 1)) / d) * ((d * ε⁻¹) * Real.exp (-(d * ε⁻¹))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hmul.const_mul ((2 * (1 + p)) ^ (1 / (p - 1)) / d)
  refine squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) ?_ hbound
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine (abs_deriv_spikeSolX_le_exp_bound hp hε xStar x).trans_eq ?_
  rw [show -d / ε = -(d * ε⁻¹) by ring]
  field_simp [hd.ne', hε.ne']

/-- Repaired interior-spike asymptotic behavior (`L → +∞`): right-endpoint amplitude decay. -/
theorem tendsto_spikeSolX_right_atTop {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (xStar : ℝ) :
    Tendsto (fun L ↦ spikeSolX p ε xStar L) atTop (𝓝 0) :=
  tendsto_spikeSolX_atTop hp hε xStar

/-- Repaired interior-spike asymptotic behavior (`L → +∞`): left-endpoint amplitude decay. -/
theorem tendsto_spikeSolX_left_atTop {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (xStar : ℝ) :
    Tendsto (fun L ↦ spikeSolX p ε xStar (-L)) atTop (𝓝 0) :=
  (tendsto_spikeSolX_atBot hp hε xStar).comp tendsto_neg_atTop_atBot

/-- Repaired interior-spike asymptotic Neumann flux (`L → +∞`): right-endpoint flux decay. -/
theorem tendsto_deriv_spikeSolX_right_atTop {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (xStar : ℝ) :
    Tendsto (fun L ↦ deriv (spikeSolX p ε xStar) L) atTop (𝓝 0) :=
  tendsto_deriv_spikeSolX_of_abs_atTop hp hε xStar (tendsto_abs_sub_atTop xStar) (fun _ ↦ rfl)

/-- Repaired interior-spike asymptotic Neumann flux (`L → +∞`): left-endpoint flux decay. -/
theorem tendsto_deriv_spikeSolX_left_atTop {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (xStar : ℝ) :
    Tendsto (fun L ↦ deriv (spikeSolX p ε xStar) (-L)) atTop (𝓝 0) :=
  tendsto_deriv_spikeSolX_of_abs_atTop hp hε xStar (tendsto_abs_neg_sub_atTop xStar) (fun _ ↦ rfl)

/-- Repaired interior-spike asymptotic behavior (`ε → 0⁺`, `|x*| < L`): right-endpoint value
decays exponentially to `0`. -/
theorem tendsto_spikeSolX_right_eps {p L : ℝ} (hp : 1 < p) {xStar : ℝ} (hxL : |xStar| < L) :
    Tendsto (fun ε ↦ spikeSolX p ε xStar L) (𝓝[>] 0) (𝓝 0) :=
  tendsto_spikeSolX_nhdsGT_zero hp (by linarith [(abs_lt.mp hxL).2])

/-- Repaired interior-spike asymptotic behavior (`ε → 0⁺`, `|x*| < L`): left-endpoint value
decays exponentially to `0`. -/
theorem tendsto_spikeSolX_left_eps {p L : ℝ} (hp : 1 < p) {xStar : ℝ} (hxL : |xStar| < L) :
    Tendsto (fun ε ↦ spikeSolX p ε xStar (-L)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_spikeSolX_nhdsGT_zero hp (by linarith [(abs_lt.mp hxL).1])

/-- Repaired interior-spike asymptotic Neumann flux (`ε → 0⁺`, `|x*| < L`): right-endpoint flux
decays exponentially to `0`. -/
theorem tendsto_deriv_spikeSolX_right_eps {p L : ℝ} (hp : 1 < p) {xStar : ℝ} (hxL : |xStar| < L) :
    Tendsto (fun ε ↦ deriv (spikeSolX p ε xStar) L) (𝓝[>] 0) (𝓝 0) :=
  tendsto_deriv_spikeSolX_nhdsGT_zero hp (by linarith [(abs_lt.mp hxL).2])

/-- Repaired interior-spike asymptotic Neumann flux (`ε → 0⁺`, `|x*| < L`): left-endpoint flux
decays exponentially to `0`. -/
theorem tendsto_deriv_spikeSolX_left_eps {p L : ℝ} (hp : 1 < p) {xStar : ℝ} (hxL : |xStar| < L) :
    Tendsto (fun ε ↦ deriv (spikeSolX p ε xStar) (-L)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_deriv_spikeSolX_nhdsGT_zero hp (by linarith [(abs_lt.mp hxL).1])

/-! ### 3. Boundary-Spike Rescaling Analysis (`lines 117, 126, 167, 172`) -/

/-- Literal `ρ* = L` (`x* = L ε`) places the peak strictly inside `(0, L)` when `0 < ε < 1` and
`0 < L`, causing the right-boundary derivative at `x = L` to be strictly negative. -/
theorem deriv_spikeSolX_mul_eps_neg {p ε L : ℝ} (hp : 1 < p) (hε : 0 < ε) (hε1 : ε < 1)
    (hL : 0 < L) :
    deriv (spikeSolX p ε (L * ε)) L < 0 := by
  rw [deriv_spikeSolX hp hε (L * ε) L]
  have harg : 0 < (p - 1) / 2 * ((L - L * ε) / ε) := by
    have hdiff : 0 < L - L * ε := by nlinarith
    positivity
  have hdiv : 0 < Real.tanh ((p - 1) / 2 * ((L - L * ε) / ε)) / ε :=
    div_pos (tanh_pos_of_pos harg) hε
  have hu : 0 < spikeSolX p ε (L * ε) L := spikeSolX_pos (by linarith) ε (L * ε) L
  nlinarith

/-- For `1 < p`, `0 < ε < 1`, and `0 < L`, the literal `ρ* = L` substitution `x* = L ε` fails
`IsShadowGMNeumannSol p ε L` already at the right boundary `x = L`. -/
theorem not_isShadowGMNeumannSol_spikeSolX_mul_eps {p ε L : ℝ} (hp : 1 < p) (hε : 0 < ε)
    (hε1 : ε < 1) (hL : 0 < L) :
    ¬ IsShadowGMNeumannSol p ε L (fun x ↦ spikeSolX p ε (L * ε) (x 0)) := by
  have hsm : ContDiff ℝ 2 (spikeSolX p ε (L * ε)) :=
    (contDiff_spikeSolX hp hε (L * ε)).of_le (by norm_num)
  rw [isShadowGMNeumannSol_lift_iff hL hsm]
  rintro ⟨_, _, hR, _⟩
  exact (deriv_spikeSolX_mul_eps_neg hp hε hε1 hL).ne hR

/-- Concrete boundary-scaling counterexample (`p = 2`, `ε = 1 / 10`, `L = 1`): literal
`x* = L * ε = 1 / 10` yields strictly negative right-boundary derivative and violates
`IsShadowGMNeumannSol`. -/
theorem counterexample_boundary_scaling_rescaled :
    deriv (spikeSolX 2 (1 / 10) (1 * (1 / 10))) 1 < 0 ∧
      ¬ IsShadowGMNeumannSol 2 (1 / 10) 1
        (fun x ↦ spikeSolX 2 (1 / 10) (1 * (1 / 10)) (x 0)) :=
  ⟨deriv_spikeSolX_mul_eps_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    not_isShadowGMNeumannSol_spikeSolX_mul_eps (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

/-- In rescaled `ρ`-coordinates with `ρ* = L`, the derivative vanishes at `ρ = L` (`line 126`). -/
theorem deriv_spikeSol_boundary_at_peak {p : ℝ} (hp : 1 < p) (L : ℝ) :
    deriv (spikeSol p L) L = 0 :=
  (deriv_spikeSol_eq_zero_iff hp L L).mpr rfl

/-- In rescaled `ρ`-coordinates with `ρ* = L` and `ρ_l = 0`, `u_s(0) → 0` as `L → +∞`
(`lines 126, 167`). -/
theorem tendsto_spikeSol_boundary_origin_atTop {p : ℝ} (hp : 1 < p) :
    Tendsto (fun L ↦ spikeSol p L 0) atTop (𝓝 0) := by
  have heq : (fun L ↦ spikeSol p L 0) = fun L ↦ spikeSol p 0 L := by
    ext L
    rw [spikeSol_apply, spikeSol_apply]
    have harg : (1 - p) * (0 - L) = -((1 - p) * (L - 0)) := by ring
    rw [harg, Real.cosh_neg]
  rw [heq]
  exact tendsto_spikeSol_atTop hp 0

/-- Repaired boundary-spike scaling `ρ* = L / ε` (`x* = L`): exact zero Neumann derivative at
the right boundary `x = L`. -/
theorem deriv_spikeSolX_right_boundary_eq_zero {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (L : ℝ) :
    deriv (spikeSolX p ε L) L = 0 :=
  (deriv_spikeSolX_eq_zero_iff hp hε L L).mpr rfl

/-- Peak amplitude and coordinate equivalence under the repaired boundary-spike scaling
`ρ* = L / ε` (`0 < ε`). -/
theorem spikeSol_rescaled_boundary_at_peak {p : ℝ} (hp : 1 < p) (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    spikeSol p (L / ε) (L / ε) = spikeSolX p ε L L ∧
      spikeSol p (L / ε) (L / ε) = ((1 + p) / 2) ^ (1 / (p - 1)) :=
  ⟨(spikeSolX_eq_spikeSol hε L L).symm, spikeSol_at_peak hp (L / ε)⟩

/-- Repaired boundary-spike amplitude at `x = 0` decays to `0` as `L → +∞`. -/
theorem tendsto_spikeSolX_boundary_origin_atTop {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    Tendsto (fun L ↦ spikeSolX p ε L 0) atTop (𝓝 0) := by
  have hbound : Tendsto
      (fun L ↦ (2 * (1 + p)) ^ (1 / (p - 1)) * Real.exp (-|0 - L| / ε)) atTop (𝓝 0) := by
    have habs : Tendsto (fun L : ℝ ↦ |0 - L|) atTop atTop :=
      tendsto_atTop_mono (fun L ↦ by rw [zero_sub, abs_neg]; exact le_abs_self L) tendsto_id
    simpa only [mul_zero] using
      (tendsto_exp_neg_div_atTop habs hε).const_mul ((2 * (1 + p)) ^ (1 / (p - 1)))
  exact squeeze_zero (fun L ↦ (spikeSolX_pos (by linarith) ε L 0).le)
    (fun L ↦ spikeSolX_le_exp_bound hp hε L 0) hbound

/-- Repaired boundary-spike amplitude at `x = 0` decays to `0` as `ε → 0⁺` for fixed `L > 0`. -/
theorem tendsto_spikeSolX_boundary_origin_eps {p L : ℝ} (hp : 1 < p) (hL : 0 < L) :
    Tendsto (fun ε ↦ spikeSolX p ε L 0) (𝓝[>] 0) (𝓝 0) :=
  tendsto_spikeSolX_nhdsGT_zero hp hL.ne

private lemma tendsto_abs_neg_self_sub_atTop :
    Tendsto (fun L : ℝ ↦ |-L - L|) atTop atTop := by
  refine tendsto_atTop_mono (fun L ↦ ?_) tendsto_id
  change L ≤ |-L - L|
  rw [show -L - L = -(2 * L) by ring, abs_neg]
  rcases le_total 0 L with h0 | h0
  · rw [abs_of_nonneg (by linarith)]; linarith
  · exact h0.trans (abs_nonneg _)

/-- Repaired boundary-spike amplitude at the opposite endpoint `x = -L` decays to `0` as
`L → +∞`. -/
theorem tendsto_spikeSolX_boundary_left_atTop {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    Tendsto (fun L ↦ spikeSolX p ε L (-L)) atTop (𝓝 0) := by
  have hbound : Tendsto
      (fun L ↦ (2 * (1 + p)) ^ (1 / (p - 1)) * Real.exp (-|-L - L| / ε)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_exp_neg_div_atTop tendsto_abs_neg_self_sub_atTop hε).const_mul
        ((2 * (1 + p)) ^ (1 / (p - 1)))
  exact squeeze_zero (fun L ↦ (spikeSolX_pos (by linarith) ε L (-L)).le)
    (fun L ↦ spikeSolX_le_exp_bound hp hε L (-L)) hbound

/-- Repaired boundary-spike amplitude at the opposite endpoint `x = -L` decays to `0` as
`ε → 0⁺` for fixed `L > 0`. -/
theorem tendsto_spikeSolX_boundary_left_eps {p L : ℝ} (hp : 1 < p) (hL : 0 < L) :
    Tendsto (fun ε ↦ spikeSolX p ε L (-L)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_spikeSolX_nhdsGT_zero hp (by linarith)

/-- Repaired boundary-spike Neumann flux at the opposite endpoint `x = -L` decays to `0` as
`L → +∞`. -/
theorem tendsto_deriv_spikeSolX_boundary_left_atTop {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    Tendsto (fun L ↦ deriv (spikeSolX p ε L) (-L)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hbound : Tendsto
      (fun L ↦ (2 * (1 + p)) ^ (1 / (p - 1)) * Real.exp (-|-L - L| / ε) / ε) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_exp_neg_div_atTop tendsto_abs_neg_self_sub_atTop hε).const_mul
        ((2 * (1 + p)) ^ (1 / (p - 1)))).div_const ε
  exact squeeze_zero (fun _ ↦ abs_nonneg _)
    (fun L ↦ by simpa only [Function.comp_def] using abs_deriv_spikeSolX_le_exp_bound hp hε L (-L))
    hbound

/-- Repaired boundary-spike Neumann flux at the opposite endpoint `x = -L` decays to `0` as
`ε → 0⁺` for fixed `L > 0`. -/
theorem tendsto_deriv_spikeSolX_boundary_left_eps {p L : ℝ} (hp : 1 < p) (hL : 0 < L) :
    Tendsto (fun ε ↦ deriv (spikeSolX p ε L) (-L)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_deriv_spikeSolX_nhdsGT_zero hp (by linarith)

/-- Exact inward-ray Neumann boundary-flux vanishing at `x = L` (`x 0 = L`) for the repaired
boundary-spike profile `spikeSolX p ε L`. -/
theorem hasDerivWithinAt_spikeSolX_right_boundary {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) {L : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 = L) :
    HasDerivWithinAt (fun t : ℝ ↦ spikeSolX p ε L ((t • x) 0)) 0 (Set.Iic 1) 1 := by
  have hdiff : Differentiable ℝ (spikeSolX p ε L) :=
    (contDiff_spikeSolX hp hε L).differentiable (by simp)
  have hd := (hasDerivAt_lift_ray hdiff x).hasDerivWithinAt (s := Set.Iic 1)
  rw [hx, deriv_spikeSolX_right_boundary_eq_zero hp hε L, zero_mul] at hd
  exact hd

end Papers.arxiv_2205_04832
