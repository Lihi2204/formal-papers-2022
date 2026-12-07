/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "New nonlocal constants
   and first integrals for nonlinear Jacobi-type equations", arXiv:2203.12219,
   https://arxiv.org/abs/2203.12219. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12219.NonlocalConstants

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Autonomous Jacobi Equation and Time-Independent Case ($\partial_t \varphi = 0$)

Formalizes Section 3 (–), Subsection 3.1 (,
Theorem 3 , , Remark 1), and Subsection 3.1.1
(, Painlevé–Gambier IV & XX) of `arXiv:2203.12219` using
`TauCeti.eulerLagrange1D`, `partialFst` (`∂_t`), and `partialSnd` (`∂_x`).

## Main declarations

* `Papers.arxiv_2203_12219.isNonautonomousJacobiSol`: non-autonomous Jacobi ODE.
* `Papers.arxiv_2203_12219.nonautonomousJacobiLagrangian`,
  `Papers.arxiv_2203_12219.eulerLagrange1D_nonautonomousJacobiLagrangian`,
  `Papers.arxiv_2203_12219.isEulerLagrangeSol_nonautonomousJacobiLagrangian_iff`: Nucci–Tamizhmani
  Lagrangian and equivalence with  under .
* `Papers.arxiv_2203_12219.nonautonomousPtZeroNonlocalConstant`,
  `nonautonomousPtZeroNonlocalConstant_const`: **Theorem 3** for $\partial_t \varphi = 0$.
* `Papers.arxiv_2203_12219.nonautonomousPtZeroNonlocalConstant_eq_local_of_deriv`,
  `Papers.arxiv_2203_12219.nonautonomousPtZero_autonomous_reduction`: **Remark 1** reduction to a
  local first integral when $\partial_t(\partial_t\eta - \delta_2) = \dot{\psi}(t)$, forcing
  $\partial_t B = 0$.
* `Papers.arxiv_2203_12219.isPainleveGambierIVSol`,
  `Papers.arxiv_2203_12219.pgIVNonlocalConstant`,
  `Papers.arxiv_2203_12219.pgIVNonlocalConstant_const`: Painlevé–Gambier IV.
* `Papers.arxiv_2203_12219.isPainleveGambierXXSol`,
  `Papers.arxiv_2203_12219.pgXXNonlocalConstant`,
  `Papers.arxiv_2203_12219.pgXXNonlocalConstant_const`: Painlevé–Gambier XX.

## Source correspondence

* `Scomparin_Nonlocal_constants_Painleve.tex` (`arXiv:2203.12219`):
  * : `isNonautonomousJacobiSol`.
  * , : `nonautonomousJacobiLagrangian`,
    `eulerLagrange1D_nonautonomousJacobiLagrangian`,
    `isEulerLagrangeSol_nonautonomousJacobiLagrangian_iff`.
  * , : `nonautonomousPtZeroNonlocalConstant`,
    `nonautonomousPtZeroNonlocalConstant_const`.
  * Remark 1 (lines 391–394): `nonautonomousPtZeroNonlocalConstant_eq_local_of_deriv`,
    `nonautonomousPtZero_autonomous_reduction`.
  * , , :
    `isPainleveGambierIVSol`, `pgIVNonlocalConstant`, `pgIVNonlocalConstant_const`,
    `isPainleveGambierXXSol`, `pgXXNonlocalConstant`, `pgXXNonlocalConstant_const`.

## Formalization Notes

* Subsection 3.1.1 (lines 417–420): for Painlevé–Gambier XX with $\eta = -t^2 x$ and
  $\delta_2 = 2x^2$, we have $\partial_t\eta - \delta_2 = -2tx - 2x^2$ and
  $\partial_t(\partial_t\eta - \delta_2) = -2x$, so subtracting
  $\int_{t_0}^t \partial_t(\partial_t\eta - \delta_2)\,d\tau$ in `\eqref{eq:Il}` yields
  `+ 2 * ∫ τ in t₀..t, x τ` rather than `-2 \int_{t_0}^t x\,dt`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval NNReal Topology

namespace Papers.arxiv_2203_12219

/-! ### 1. Non-Autonomous Jacobi Equation and Lagrangian -/

/-- A trajectory `x : ℝ → ℝ` solves the non-autonomous Jacobi equation:
`\ddot{x} + (1 / 2) ∂_x φ(t, x) \dot{x}^2 + ∂_t φ(t, x) \dot{x} + B(t, x) = 0` on `s : Set ℝ`. -/
def isNonautonomousJacobiSol (φ B : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    deriv (deriv x) t + (1 / 2) * partialSnd φ (t, x t) * (deriv x t) ^ 2 +
      partialFst φ (t, x t) * deriv x t + B (t, x t) = 0

/-- Definitional unfolding of `isNonautonomousJacobiSol`. -/
theorem isNonautonomousJacobiSol_def (φ B : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (s : Set ℝ) :
    isNonautonomousJacobiSol φ B x s ↔
      ∀ t ∈ s,
        deriv (deriv x) t + (1 / 2) * partialSnd φ (t, x t) * (deriv x t) ^ 2 +
          partialFst φ (t, x t) * deriv x t + B (t, x t) = 0 := by
  simp [isNonautonomousJacobiSol]

/-- The Nucci–Tamizhmani Lagrangian ordered as `(v, q, t) : ℝ × ℝ × ℝ`:
`L(v, q, t) = (1 / 2) exp(φ(t, q)) v^2 + δ₁(t, q) v + δ₂(t, q)`. -/
noncomputable def nonautonomousJacobiLagrangian
    (φ δ₁ δ₂ : ℝ × ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun (v, q, t) ↦ (1 / 2) * Real.exp (φ (t, q)) * v ^ 2 + δ₁ (t, q) * v + δ₂ (t, q)

/-- Definitional unfolding of `nonautonomousJacobiLagrangian`. -/
theorem nonautonomousJacobiLagrangian_def (φ δ₁ δ₂ : ℝ × ℝ → ℝ) :
    nonautonomousJacobiLagrangian φ δ₁ δ₂ =
      fun (v, q, t) ↦ (1 / 2) * Real.exp (φ (t, q)) * v ^ 2 + δ₁ (t, q) * v + δ₂ (t, q) := by
  ext ⟨v, q, t⟩
  simp [nonautonomousJacobiLagrangian]

/-- Pointwise evaluation of `nonautonomousJacobiLagrangian`. -/
@[simp]
theorem nonautonomousJacobiLagrangian_apply (φ δ₁ δ₂ : ℝ × ℝ → ℝ) (v q t : ℝ) :
    nonautonomousJacobiLagrangian φ δ₁ δ₂ (v, q, t) =
      (1 / 2) * Real.exp (φ (t, q)) * v ^ 2 + δ₁ (t, q) * v + δ₂ (t, q) := by
  simp [nonautonomousJacobiLagrangian]

/-- Velocity partial derivative `∂_v L(v, q, s)` of `nonautonomousJacobiLagrangian`. -/
theorem lagrangianVelDeriv_nonautonomousJacobiLagrangian
    (φ δ₁ δ₂ : ℝ × ℝ → ℝ) (v q s : ℝ) :
    TauCeti.lagrangianVelDeriv (nonautonomousJacobiLagrangian φ δ₁ δ₂) v q s =
      Real.exp (φ (s, q)) * v + δ₁ (s, q) := by
  rw [TauCeti.lagrangianVelDeriv_def]
  have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * v) v :=
    ((hasDerivAt_id v).pow 2).congr_deriv (by simp [mul_comm])
  have h1 : HasDerivAt (fun w : ℝ ↦ (1 / 2) * Real.exp (φ (s, q)) * w ^ 2)
      (Real.exp (φ (s, q)) * v) v :=
    (hsq.const_mul ((1 / 2) * Real.exp (φ (s, q)))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun w : ℝ ↦ δ₁ (s, q) * w) (δ₁ (s, q)) v :=
    ((hasDerivAt_id v).const_mul (δ₁ (s, q))).congr_deriv (by ring)
  exact ((h1.add h2).add_const (δ₂ (s, q))).deriv

/-- Position partial derivative `∂_q L(v, q, s)` of `nonautonomousJacobiLagrangian` on an open
planar domain `Ω` where `φ, δ₁, δ₂` are `C¹`. -/
theorem lagrangianPosDeriv_nonautonomousJacobiLagrangian
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ δ₁ δ₂ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ Ω) (hδ₁ : ContDiffOn ℝ 1 δ₁ Ω) (hδ₂ : ContDiffOn ℝ 1 δ₂ Ω)
    {v q s : ℝ} (hp : (s, q) ∈ Ω) :
    TauCeti.lagrangianPosDeriv (nonautonomousJacobiLagrangian φ δ₁ δ₂) v q s =
      (1 / 2) * (Real.exp (φ (s, q)) * partialSnd φ (s, q)) * v ^ 2 +
        partialSnd δ₁ (s, q) * v + partialSnd δ₂ (s, q) := by
  rw [TauCeti.lagrangianPosDeriv_def]
  have hφy : HasDerivAt (fun y ↦ φ (s, y)) (partialSnd φ (s, q)) q :=
    (hφ.differentiableAt_snd hΩ le_rfl hp).hasDerivAt
  have hδ₁y : HasDerivAt (fun y ↦ δ₁ (s, y)) (partialSnd δ₁ (s, q)) q :=
    (hδ₁.differentiableAt_snd hΩ le_rfl hp).hasDerivAt
  have hδ₂y : HasDerivAt (fun y ↦ δ₂ (s, y)) (partialSnd δ₂ (s, q)) q :=
    (hδ₂.differentiableAt_snd hΩ le_rfl hp).hasDerivAt
  have hd : HasDerivAt
      (fun y ↦ (1 / 2) * Real.exp (φ (s, y)) * v ^ 2 + δ₁ (s, y) * v + δ₂ (s, y))
      ((1 / 2) * (Real.exp (φ (s, q)) * partialSnd φ (s, q)) * v ^ 2 +
        partialSnd δ₁ (s, q) * v + partialSnd δ₂ (s, q)) q :=
    (((hφy.exp.const_mul (1 / 2)).mul_const (v ^ 2)).add (hδ₁y.mul_const v)).add hδ₂y
  exact hd.deriv

/-- Pointwise Euler–Lagrange identity for `nonautonomousJacobiLagrangian` under
the compatibility constraint `∂_t δ₁ - ∂_x δ₂ = e^φ B`. -/
theorem eulerLagrange1D_nonautonomousJacobiLagrangian
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ δ₁ δ₂ B : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ Ω) (hδ₁ : ContDiffOn ℝ 2 δ₁ Ω) (hδ₂ : ContDiffOn ℝ 2 δ₂ Ω)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hp : (t, x t) ∈ Ω)
    (hconstr : partialFst δ₁ (t, x t) - partialSnd δ₂ (t, x t) =
      Real.exp (φ (t, x t)) * B (t, x t)) :
    TauCeti.eulerLagrange1D (nonautonomousJacobiLagrangian φ δ₁ δ₂) x t =
      Real.exp (φ (t, x t)) *
        (deriv (deriv x) t + (1 / 2) * partialSnd φ (t, x t) * (deriv x t) ^ 2 +
          partialFst φ (t, x t) * deriv x t + B (t, x t)) := by
  have hx1 : HasDerivAt x (deriv x t) t := (hx.differentiableAt two_ne_zero).hasDerivAt
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hx.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hφ1 : ContDiffOn ℝ 1 φ Ω := hφ.of_le one_le_two
  have hδ₁1 : ContDiffOn ℝ 1 δ₁ Ω := hδ₁.of_le one_le_two
  have hδ₂1 : ContDiffOn ℝ 1 δ₂ Ω := hδ₂.of_le one_le_two
  have hφt : HasDerivAt (fun s ↦ φ (s, x s))
      (partialFst φ (t, x t) + partialSnd φ (t, x t) * deriv x t) t :=
    hasDerivAt_comp_graph_real hΩ hφ1 hp hx1
  have hδ₁t : HasDerivAt (fun s ↦ δ₁ (s, x s))
      (partialFst δ₁ (t, x t) + partialSnd δ₁ (t, x t) * deriv x t) t :=
    hasDerivAt_comp_graph_real hΩ hδ₁1 hp hx1
  have hmom_fun : TauCeti.lagrangianMomentum (nonautonomousJacobiLagrangian φ δ₁ δ₂) x =
      fun s ↦ Real.exp (φ (s, x s)) * deriv x s + δ₁ (s, x s) := by
    ext s
    rw [TauCeti.lagrangianMomentum_def, lagrangianVelDeriv_nonautonomousJacobiLagrangian]
  have hmom : HasDerivAt
      (TauCeti.lagrangianMomentum (nonautonomousJacobiLagrangian φ δ₁ δ₂) x)
      ((Real.exp (φ (t, x t)) * (partialFst φ (t, x t) + partialSnd φ (t, x t) * deriv x t)) *
        deriv x t + Real.exp (φ (t, x t)) * deriv (deriv x) t +
        (partialFst δ₁ (t, x t) + partialSnd δ₁ (t, x t) * deriv x t)) t := by
    rw [hmom_fun]
    exact (hφt.exp.mul hx2).add hδ₁t
  rw [TauCeti.eulerLagrange1D_def, hmom.deriv,
    lagrangianPosDeriv_nonautonomousJacobiLagrangian hΩ hφ1 hδ₁1 hδ₂1 hp]
  linear_combination hconstr

/-- Along a `C²` trajectory `x` inside an open set `Ω` where `φ, δ₁, δ₂` are `C²` and satisfy
`∂_t δ₁ - ∂_x δ₂ = e^φ B`, `x` is an Euler–Lagrange solution for
`nonautonomousJacobiLagrangian φ δ₁ δ₂` if and only if `x` solves the non-autonomous Jacobi
equation. -/
theorem isEulerLagrangeSol_nonautonomousJacobiLagrangian_iff
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ δ₁ δ₂ B : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ Ω) (hδ₁ : ContDiffOn ℝ 2 δ₁ Ω) (hδ₂ : ContDiffOn ℝ 2 δ₂ Ω)
    {s : Set ℝ} (hs : IsOpen s) {x : ℝ → ℝ} (hx : ContDiffOn ℝ 2 x s)
    (hmem : ∀ t ∈ s, (t, x t) ∈ Ω)
    (hconstr : ∀ t ∈ s, partialFst δ₁ (t, x t) - partialSnd δ₂ (t, x t) =
      Real.exp (φ (t, x t)) * B (t, x t)) :
    isEulerLagrangeSol (nonautonomousJacobiLagrangian φ δ₁ δ₂) x s ↔
      isNonautonomousJacobiSol φ B x s := by
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have hEL := h t ht
    rw [isEulerLagrangeSol_def] at h
    rw [eulerLagrange1D_nonautonomousJacobiLagrangian hΩ hφ hδ₁ hδ₂
      (hx.contDiffAt (hs.mem_nhds ht)) (hmem t ht) (hconstr t ht), mul_eq_zero] at hEL
    exact hEL.resolve_left (Real.exp_ne_zero _)
  · rw [eulerLagrange1D_nonautonomousJacobiLagrangian hΩ hφ hδ₁ hδ₂
      (hx.contDiffAt (hs.mem_nhds ht)) (hmem t ht) (hconstr t ht), h t ht, mul_zero]

/-! ### 2. Time-Independent $\varphi$ Case ($\partial_t \varphi = 0$): Theorem 3 and Remark 1 -/

/-- Nonlocal constant functional for the non-autonomous Jacobi equation in the
time-independent $\varphi$ case ($\partial_t \varphi = 0$):
`\mathcal{I}(t) = (1 / 2) \dot{x}(t)^2 e^{\varphi(t, x(t))} + (\partial_t \eta - \delta_2)(t, x(t))
  - \int_{t_0}^t \partial_t(\partial_t \eta - \delta_2)(\tau, x(\tau)) \, d\tau`. -/
noncomputable def nonautonomousPtZeroNonlocalConstant
    (φ η δ₂ : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  (1 / 2) * (deriv x t) ^ 2 * Real.exp (φ (t, x t)) +
    (partialFst η (t, x t) - δ₂ (t, x t)) -
    ∫ τ in t₀..t, partialFst (fun p ↦ partialFst η p - δ₂ p) (τ, x τ)

/-- Definitional unfolding of `nonautonomousPtZeroNonlocalConstant`. -/
theorem nonautonomousPtZeroNonlocalConstant_def
    (φ η δ₂ : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t₀ t : ℝ) :
    nonautonomousPtZeroNonlocalConstant φ η δ₂ x t₀ t =
      (1 / 2) * (deriv x t) ^ 2 * Real.exp (φ (t, x t)) +
        (partialFst η (t, x t) - δ₂ (t, x t)) -
        ∫ τ in t₀..t, partialFst (fun p ↦ partialFst η p - δ₂ p) (τ, x τ) := by
  simp [nonautonomousPtZeroNonlocalConstant]

/-- Setting `δ₁ := partialSnd η` (`∂_x η`) for a `C²` potential `η` on an open set `Ω` converts
the Lagrangian constraint `∂_t δ₁ - ∂_x δ₂` into
`∂_x(∂_t η - δ₂)` via Schwarz mixed-partial symmetry. -/
theorem partialFst_partialSnd_sub_eq_partialSnd
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {η δ₂ : ℝ × ℝ → ℝ}
    (hη : ContDiffOn ℝ 2 η Ω) (hδ₂ : ContDiffOn ℝ 1 δ₂ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (partialSnd η) p - partialSnd δ₂ p =
      partialSnd (fun q ↦ partialFst η q - δ₂ q) p := by
  have hη_fst1 : ContDiffOn ℝ 1 (partialFst η) Ω := hη.partialFst hΩ
  rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hη hp,
    partialSnd_sub (hη_fst1.differentiableAt_snd hΩ le_rfl hp)
      (hδ₂.differentiableAt_snd hΩ le_rfl hp)]

/-- **Theorem 3**:
If $\partial_t \varphi = 0$ and $e^\varphi B = \partial_x(\partial_t \eta - \delta_2)$ on an open
set `Ω`, then `nonautonomousPtZeroNonlocalConstant φ η δ₂ x t₀` is constant along any `C²`
solution `x` of the Jacobi equation on an open preconnected interval `s`
containing `t₀`. -/
theorem nonautonomousPtZeroNonlocalConstant_const
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ B η δ₂ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ Ω) (hφ_pt : ∀ p ∈ Ω, partialFst φ p = 0)
    (hg : ContDiffOn ℝ 2 (fun p ↦ partialFst η p - δ₂ p) Ω)
    (hg_eq : ∀ p ∈ Ω, Real.exp (φ p) * B p = partialSnd (fun p ↦ partialFst η p - δ₂ p) p)
    {s : Set ℝ} (hs : IsOpen s) (hpre : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {x : ℝ → ℝ} (hx : ContDiffOn ℝ 2 x s) (hmem : ∀ t ∈ s, (t, x t) ∈ Ω)
    (hsol : isNonautonomousJacobiSol φ B x s) :
    isConstOn (nonautonomousPtZeroNonlocalConstant φ η δ₂ x t₀) s := by
  let g : ℝ × ℝ → ℝ := fun p ↦ partialFst η p - δ₂ p
  have hg' : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) g Ω := by
    norm_num
    exact hg
  let F : ℝ → ℝ := fun t ↦ (1 / 2) * (deriv x t) ^ 2 * Real.exp (φ (t, x t)) + g (t, x t)
  let G : ℝ → ℝ := fun t ↦ partialFst g (t, x t)
  have hF : ∀ t ∈ s, HasDerivAt F (G t) t := by
    intro t ht
    have hxt : ContDiffAt ℝ 2 x t := hx.contDiffAt (hs.mem_nhds ht)
    have hx1 : HasDerivAt x (deriv x t) t := (hxt.differentiableAt two_ne_zero).hasDerivAt
    have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
      ((hxt.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
    have hp : (t, x t) ∈ Ω := hmem t ht
    have hφt : HasDerivAt (fun τ ↦ φ (τ, x τ))
        (partialFst φ (t, x t) + partialSnd φ (t, x t) * deriv x t) t :=
      hasDerivAt_comp_graph_real hΩ (hφ.of_le one_le_two) hp hx1
    have hgt : HasDerivAt (fun τ ↦ g (τ, x τ))
        (partialFst g (t, x t) + partialSnd g (t, x t) * deriv x t) t :=
      hasDerivAt_comp_graph_real hΩ (hg.of_le one_le_two) hp hx1
    have hsq : HasDerivAt (fun τ : ℝ ↦ (deriv x τ) ^ 2) (2 * deriv x t * deriv (deriv x) t) t := by
      convert hx2.pow 2 using 1
      ring
    have hkin : HasDerivAt (fun τ ↦ (1 / 2) * (deriv x τ) ^ 2 * Real.exp (φ (τ, x τ)))
        ((1 / 2) * (2 * deriv x t * deriv (deriv x) t) * Real.exp (φ (t, x t)) +
          (1 / 2) * (deriv x t) ^ 2 *
            (Real.exp (φ (t, x t)) *
              (partialFst φ (t, x t) + partialSnd φ (t, x t) * deriv x t))) t :=
      (hsq.const_mul (1 / 2)).mul hφt.exp
    refine (hkin.add hgt).congr_deriv ?_
    have hpt0 : partialFst φ (t, x t) = 0 := hφ_pt (t, x t) hp
    have hge : partialSnd g (t, x t) = Real.exp (φ (t, x t)) * B (t, x t) :=
      (hg_eq (t, x t) hp).symm
    have hode : deriv (deriv x) t + (1 / 2) * partialSnd φ (t, x t) * (deriv x t) ^ 2 +
        partialFst φ (t, x t) * deriv x t + B (t, x t) = 0 := hsol t ht
    dsimp [G]
    rw [hge, hpt0]
    rw [hpt0] at hode
    linear_combination Real.exp (φ (t, x t)) * deriv x t * hode
  have hG_cont : ContinuousOn G s := by
    have hg1 : ContinuousOn (partialFst g) Ω := (hg'.partialFst hΩ).continuousOn
    exact hg1.comp (continuousOn_id.prodMk hx.continuousOn) hmem
  exact isConstOn_sub_intervalIntegral hs hpre ht₀ hF hG_cont

/-- **Remark 1 (local reduction)**: when `∂_t(∂_t η - δ₂)(t, x(t)) = deriv ψ t` along `x` on an
open preconnected set `s` (`t₀ ∈ s`), the integral in `nonautonomousPtZeroNonlocalConstant`
collapses to `ψ t - ψ t₀`, yielding a local function of `(t, x(t), \dot{x}(t))`. -/
theorem nonautonomousPtZeroNonlocalConstant_eq_local_of_deriv
    {φ η δ₂ : ℝ × ℝ → ℝ} {x ψ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hpre : IsPreconnected s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) (hψ : ContDiffOn ℝ 1 ψ s)
    (hmatch : ∀ τ ∈ s, partialFst (fun p ↦ partialFst η p - δ₂ p) (τ, x τ) = deriv ψ τ) :
    nonautonomousPtZeroNonlocalConstant φ η δ₂ x t₀ t =
      (1 / 2) * (deriv x t) ^ 2 * Real.exp (φ (t, x t)) +
        (partialFst η (t, x t) - δ₂ (t, x t)) - (ψ t - ψ t₀) := by
  have hseg : uIcc t₀ t ⊆ s := hpre.convex.ordConnected.uIcc_subset ht₀ ht
  have hint_congr :
      (∫ τ in t₀..t, partialFst (fun p ↦ partialFst η p - δ₂ p) (τ, x τ)) =
        ∫ τ in t₀..t, deriv ψ τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ hmatch τ (hseg hτ)
  have hderiv : ∀ τ ∈ uIcc t₀ t, HasDerivAt ψ (deriv ψ τ) τ := fun τ hτ ↦
    ((hψ.contDiffAt (hs.mem_nhds (hseg hτ))).differentiableAt one_ne_zero).hasDerivAt
  have hψ' : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) ψ s := by
    simpa using hψ
  have hint_cont : IntervalIntegrable (deriv ψ) volume t₀ t :=
    ((hψ'.deriv_of_isOpen hs le_rfl).continuousOn.mono hseg).intervalIntegrable
  rw [nonautonomousPtZeroNonlocalConstant_def, hint_congr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont]

/-- **Remark 1 (autonomous necessity)**: if `∂_t φ = 0`, `e^φ B = ∂_x(∂_t η - δ₂)`, and
`∂_t(∂_t η - δ₂)(t, q) = deriv ψ t` for a univariate function `ψ : ℝ → ℝ` on an open set `Ω`,
then mixed-partial symmetry forces `∂_t B = 0` throughout `Ω` (returning to the autonomous case). -/
theorem nonautonomousPtZero_autonomous_reduction
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ B η δ₂ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ Ω) (hφ_pt : ∀ p ∈ Ω, partialFst φ p = 0)
    (hg : ContDiffOn ℝ 2 (fun p ↦ partialFst η p - δ₂ p) Ω)
    (hg_eq : ∀ p ∈ Ω, Real.exp (φ p) * B p = partialSnd (fun p ↦ partialFst η p - δ₂ p) p)
    {ψ : ℝ → ℝ}
    (hψ : ∀ p ∈ Ω, partialFst (fun p ↦ partialFst η p - δ₂ p) p = deriv ψ p.1) :
    ∀ p ∈ Ω, partialFst B p = 0 := by
  intro p hp
  let g : ℝ × ℝ → ℝ := fun q ↦ partialFst η q - δ₂ q
  have hmix : partialFst (partialSnd g) p = 0 := by
    rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hg hp,
      partialSnd_congrOn hΩ hp hψ, partialSnd_comp_fst]
  have hprod0 : partialFst (fun q ↦ Real.exp (φ q) * B q) p = 0 := by
    rw [partialFst_congrOn hΩ hp hg_eq]
    exact hmix
  have hexp_diff : DifferentiableAt ℝ (fun z ↦ Real.exp (φ (z, p.2))) p.1 :=
    (hφ.differentiableAt_fst hΩ le_rfl hp).exp
  have hB_diff : DifferentiableAt ℝ (fun z ↦ B (z, p.2)) p.1 := by
    have hmem_nhds : {z : ℝ | (z, p.2) ∈ Ω} ∈ 𝓝 p.1 :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
    have hev : (fun z ↦ B (z, p.2)) =ᶠ[𝓝 p.1]
        fun z ↦ Real.exp (-φ (z, p.2)) * partialSnd g (z, p.2) := by
      filter_upwards [hmem_nhds] with z hz
      have hzeq := hg_eq (z, p.2) hz
      calc
        B (z, p.2)
            = (Real.exp (-φ (z, p.2)) * Real.exp (φ (z, p.2))) * B (z, p.2) := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ = Real.exp (-φ (z, p.2)) * (Real.exp (φ (z, p.2)) * B (z, p.2)) := by ring
        _ = Real.exp (-φ (z, p.2)) * partialSnd g (z, p.2) := by rw [hzeq]
    have hrhs : DifferentiableAt ℝ (fun z ↦ Real.exp (-φ (z, p.2)) * partialSnd g (z, p.2)) p.1 :=
      (hφ.differentiableAt_fst hΩ le_rfl hp).neg.exp.mul
        ((hg.partialSnd hΩ).differentiableAt_fst hΩ le_rfl hp)
    exact hrhs.congr_of_eventuallyEq hev
  rw [partialFst_mul hexp_diff hB_diff,
    partialFst_comp_scalar (Real.differentiableAt_exp) (hφ.differentiableAt_fst hΩ le_rfl hp),
    Real.deriv_exp, hφ_pt p hp, mul_zero, zero_mul, zero_add, mul_eq_zero] at hprod0
  exact hprod0.resolve_left (Real.exp_ne_zero _)

/-! ### 3. Application: Non-Autonomous Painlevé–Gambier IV and XX -/

/-- Painlevé–Gambier equation IV:
`\ddot{x} - (6 x^2 + t) = 0` on `s : Set ℝ`. -/
def isPainleveGambierIVSol (x : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, deriv (deriv x) t - (6 * (x t) ^ 2 + t) = 0

/-- Definitional unfolding of `isPainleveGambierIVSol`. -/
theorem isPainleveGambierIVSol_def (x : ℝ → ℝ) (s : Set ℝ) :
    isPainleveGambierIVSol x s ↔ ∀ t ∈ s, deriv (deriv x) t - (6 * (x t) ^ 2 + t) = 0 := by
  simp [isPainleveGambierIVSol]

/-- Nonlocal constant for Painlevé–Gambier IV:
`\mathcal{I}(t) = (1 / 2) \dot{x}(t)^2 - 2 x(t)^3 - x(t) t + \int_{t_0}^t x(\tau) \, d\tau`. -/
noncomputable def pgIVNonlocalConstant (x : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  (1 / 2) * (deriv x t) ^ 2 - 2 * (x t) ^ 3 - x t * t + ∫ τ in t₀..t, x τ

/-- Definitional unfolding of `pgIVNonlocalConstant`. -/
theorem pgIVNonlocalConstant_def (x : ℝ → ℝ) (t₀ t : ℝ) :
    pgIVNonlocalConstant x t₀ t =
      (1 / 2) * (deriv x t) ^ 2 - 2 * (x t) ^ 3 - x t * t + ∫ τ in t₀..t, x τ := by
  simp [pgIVNonlocalConstant]

/-- Constancy of `pgIVNonlocalConstant` along any `C²` solution of Painlevé–Gambier IV on an open
preconnected interval `s` containing `t₀`, derived from `nonautonomousPtZeroNonlocalConstant_const`
with `φ(t, q) = 0`, `B(t, q) = -(6 q^2 + t)`, `η(t, q) = -2 q^3 t`, and `δ₂(t, q) = t q`. -/
theorem pgIVNonlocalConstant_const
    {s : Set ℝ} (hs : IsOpen s) (hpre : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {x : ℝ → ℝ} (hx : ContDiffOn ℝ 2 x s) (hsol : isPainleveGambierIVSol x s) :
    isConstOn (pgIVNonlocalConstant x t₀) s := by
  let φ : ℝ × ℝ → ℝ := fun _ ↦ 0
  let B : ℝ × ℝ → ℝ := fun p ↦ -(6 * p.2 ^ 2 + p.1)
  let η : ℝ × ℝ → ℝ := fun p ↦ -2 * p.2 ^ 3 * p.1
  let δ₂ : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2
  have hη_fst : ∀ p : ℝ × ℝ, partialFst η p = -2 * p.2 ^ 3 := by
    intro p
    rw [partialFst_def]
    exact (((hasDerivAt_id p.1).const_mul (-2 * p.2 ^ 3)).congr_deriv (by ring)).deriv
  have hg_fun : (fun p ↦ partialFst η p - δ₂ p) = fun p ↦ -2 * p.2 ^ 3 - p.1 * p.2 := by
    ext p
    simp [hη_fst, δ₂]
  have hg_cd : ContDiffOn ℝ 2 (fun p ↦ partialFst η p - δ₂ p) Set.univ := by
    rw [hg_fun]
    exact ((contDiff_const.mul (contDiff_snd.pow 3)).sub
      (contDiff_fst.mul contDiff_snd)).contDiffOn
  have hg_eq : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)),
      Real.exp (φ p) * B p = partialSnd (fun q ↦ partialFst η q - δ₂ q) p := by
    intro p _
    rw [hg_fun, partialSnd_def]
    have hq3 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * p.2 ^ 2) p.2 :=
      ((hasDerivAt_id p.2).pow 3).congr_deriv (by simp [mul_comm])
    have hd : HasDerivAt (fun y : ℝ ↦ -2 * y ^ 3 - p.1 * y) (-(6 * p.2 ^ 2 + p.1)) p.2 :=
      ((hq3.const_mul (-2)).sub ((hasDerivAt_id p.2).const_mul p.1)).congr_deriv (by ring)
    rw [hd.deriv]
    simp [φ, B]
  have hg_pt : ∀ p : ℝ × ℝ, partialFst (fun q ↦ partialFst η q - δ₂ q) p = -p.2 := by
    intro p
    rw [hg_fun, partialFst_def]
    exact ((((hasDerivAt_id p.1).mul_const p.2).const_sub (-2 * p.2 ^ 3)).congr_deriv
      (by ring)).deriv
  have hjac : isNonautonomousJacobiSol φ B x s := by
    intro t ht
    have h0 := hsol t ht
    simp only [φ, B, partialFst_const, partialSnd_const, zero_mul, mul_zero, add_zero]
    linarith
  have hconst := nonautonomousPtZeroNonlocalConstant_const isOpen_univ
    (contDiffOn_const : ContDiffOn ℝ 2 φ Set.univ) (fun p _ ↦ partialFst_const 0 p)
    hg_cd hg_eq hs hpre ht₀ hx (fun _ _ ↦ trivial) hjac
  have heq : nonautonomousPtZeroNonlocalConstant φ η δ₂ x t₀ = pgIVNonlocalConstant x t₀ := by
    ext t
    rw [nonautonomousPtZeroNonlocalConstant_def, pgIVNonlocalConstant_def]
    have hint : (∫ τ in t₀..t, partialFst (fun q ↦ partialFst η q - δ₂ q) (τ, x τ)) =
        -∫ τ in t₀..t, x τ := by
      have hcongr : (∫ τ in t₀..t, partialFst (fun q ↦ partialFst η q - δ₂ q) (τ, x τ)) =
          ∫ τ in t₀..t, (-x τ) :=
        intervalIntegral.integral_congr fun τ _ ↦ hg_pt (τ, x τ)
      rw [hcongr, intervalIntegral.integral_neg]
    rw [hint, hη_fst]
    simp only [φ, Real.exp_zero, mul_one, δ₂]
    ring
  rwa [heq] at hconst

/-- Positive trajectory solution predicate for Painlevé–Gambier equation XX: `0 < x t` and
`\ddot{x} - (1 / 2) x^{-1} \dot{x}^2 - 4 x^2 - 2 t x = 0` on `s : Set ℝ`. -/
def isPainleveGambierXXSol (x : ℝ → ℝ) (s : Set ℝ) : Prop :=
  (∀ t ∈ s, 0 < x t) ∧
    ∀ t ∈ s, deriv (deriv x) t - (1 / 2) * (x t)⁻¹ * (deriv x t) ^ 2 - 4 * (x t) ^ 2 -
      2 * t * x t = 0

/-- Definitional unfolding of `isPainleveGambierXXSol`. -/
theorem isPainleveGambierXXSol_def (x : ℝ → ℝ) (s : Set ℝ) :
    isPainleveGambierXXSol x s ↔
      (∀ t ∈ s, 0 < x t) ∧
        ∀ t ∈ s, deriv (deriv x) t - (1 / 2) * (x t)⁻¹ * (deriv x t) ^ 2 - 4 * (x t) ^ 2 -
          2 * t * x t = 0 := by
  simp [isPainleveGambierXXSol]

/-- Nonlocal constant for Painlevé–Gambier XX:
`\mathcal{I}(t) = (1 / 2) \dot{x}(t)^2 x(t)^{-1} - 2 x(t) (x(t) + t) +
2 \int_{t_0}^t x(\tau) \, d\tau`. -/
noncomputable def pgXXNonlocalConstant (x : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  (1 / 2) * (deriv x t) ^ 2 * (x t)⁻¹ - 2 * x t * (x t + t) + 2 * ∫ τ in t₀..t, x τ

/-- Definitional unfolding of `pgXXNonlocalConstant`. -/
theorem pgXXNonlocalConstant_def (x : ℝ → ℝ) (t₀ t : ℝ) :
    pgXXNonlocalConstant x t₀ t =
      (1 / 2) * (deriv x t) ^ 2 * (x t)⁻¹ - 2 * x t * (x t + t) + 2 * ∫ τ in t₀..t, x τ := by
  simp [pgXXNonlocalConstant]

/-- Constancy of `pgXXNonlocalConstant` along any positive `C²` solution of Painlevé–Gambier XX
on an open preconnected interval `s` containing `t₀`, derived from
`nonautonomousPtZeroNonlocalConstant_const` on `Ω = Set.univ ×ˢ Set.Ioi 0` with
`φ(t, q) = -Real.log q`, `B(t, q) = -2 q (2 q + t)`, `η(t, q) = -t^2 q`, and `δ₂(t, q) = 2 q^2`. -/
theorem pgXXNonlocalConstant_const
    {s : Set ℝ} (hs : IsOpen s) (hpre : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {x : ℝ → ℝ} (hx : ContDiffOn ℝ 2 x s) (hsol : isPainleveGambierXXSol x s) :
    isConstOn (pgXXNonlocalConstant x t₀) s := by
  let Ω : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioi 0
  let φ : ℝ × ℝ → ℝ := fun p ↦ -Real.log p.2
  let B : ℝ × ℝ → ℝ := fun p ↦ -2 * p.2 * (2 * p.2 + p.1)
  let η : ℝ × ℝ → ℝ := fun p ↦ -p.1 ^ 2 * p.2
  let δ₂ : ℝ × ℝ → ℝ := fun p ↦ 2 * p.2 ^ 2
  have hΩ : IsOpen Ω := isOpen_univ.prod isOpen_Ioi
  have hφ_cd : ContDiffOn ℝ 2 φ Ω := by
    intro p hp
    have hp2 : p.2 ≠ 0 := ne_of_gt hp.2
    exact (contDiffAt_snd.log hp2).neg.contDiffWithinAt
  have hφ_snd : ∀ p ∈ Ω, partialSnd φ p = -(p.2)⁻¹ := by
    intro p hp
    rw [partialSnd_def]
    exact ((Real.hasDerivAt_log (ne_of_gt hp.2)).neg).deriv
  have hη_fst : ∀ p : ℝ × ℝ, partialFst η p = -2 * p.1 * p.2 := by
    intro p
    rw [partialFst_def]
    have ht2 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * p.1) p.1 :=
      ((hasDerivAt_id p.1).pow 2).congr_deriv (by simp [mul_comm])
    exact (ht2.neg.mul_const p.2).congr_deriv (by ring) |>.deriv
  have hg_fun : (fun p ↦ partialFst η p - δ₂ p) = fun p ↦ -2 * p.1 * p.2 - 2 * p.2 ^ 2 := by
    ext p
    simp [hη_fst, δ₂]
  have hg_cd : ContDiffOn ℝ 2 (fun p ↦ partialFst η p - δ₂ p) Ω := by
    rw [hg_fun]
    exact (((contDiff_const.mul contDiff_fst).mul contDiff_snd).sub
      (contDiff_const.mul (contDiff_snd.pow 2))).contDiffOn
  have hg_eq : ∀ p ∈ Ω, Real.exp (φ p) * B p = partialSnd (fun q ↦ partialFst η q - δ₂ q) p := by
    intro p hp
    have hp2_pos : 0 < p.2 := hp.2
    have hp2_ne : p.2 ≠ 0 := ne_of_gt hp2_pos
    rw [hg_fun, partialSnd_def]
    have hq2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * p.2) p.2 :=
      ((hasDerivAt_id p.2).pow 2).congr_deriv (by simp [mul_comm])
    have hd : HasDerivAt (fun y : ℝ ↦ -2 * p.1 * y - 2 * y ^ 2) (-2 * (2 * p.2 + p.1)) p.2 :=
      (((hasDerivAt_id p.2).const_mul (-2 * p.1)).sub (hq2.const_mul 2)).congr_deriv (by ring)
    rw [hd.deriv]
    dsimp [φ, B]
    rw [Real.exp_neg, Real.exp_log hp2_pos]
    field_simp
  have hg_pt : ∀ p : ℝ × ℝ, partialFst (fun q ↦ partialFst η q - δ₂ q) p = -2 * p.2 := by
    intro p
    rw [hg_fun, partialFst_def]
    exact ((((hasDerivAt_id p.1).const_mul (-2)).mul_const p.2).sub_const
      (2 * p.2 ^ 2)).congr_deriv (by ring) |>.deriv
  have hmem : ∀ t ∈ s, (t, x t) ∈ Ω := fun t ht ↦ ⟨trivial, hsol.1 t ht⟩
  have hjac : isNonautonomousJacobiSol φ B x s := by
    intro t ht
    have h0 := hsol.2 t ht
    have hp : (t, x t) ∈ Ω := hmem t ht
    rw [hφ_snd (t, x t) hp]
    have hφ_pt : partialFst φ (t, x t) = 0 := partialFst_comp_snd (fun y ↦ -Real.log y) (t, x t)
    rw [hφ_pt]
    dsimp [B]
    linarith
  have hconst := nonautonomousPtZeroNonlocalConstant_const hΩ hφ_cd
    (fun p _ ↦ partialFst_comp_snd (fun y ↦ -Real.log y) p) hg_cd hg_eq hs hpre ht₀ hx hmem hjac
  have heq : ∀ t ∈ s, nonautonomousPtZeroNonlocalConstant φ η δ₂ x t₀ t =
      pgXXNonlocalConstant x t₀ t := by
    intro t ht
    rw [nonautonomousPtZeroNonlocalConstant_def, pgXXNonlocalConstant_def]
    have hint : (∫ τ in t₀..t, partialFst (fun q ↦ partialFst η q - δ₂ q) (τ, x τ)) =
        -2 * ∫ τ in t₀..t, x τ := by
      have hcongr : (∫ τ in t₀..t, partialFst (fun q ↦ partialFst η q - δ₂ q) (τ, x τ)) =
          ∫ τ in t₀..t, (-2 * x τ) :=
        intervalIntegral.integral_congr fun τ _ ↦ hg_pt (τ, x τ)
      rw [hcongr, intervalIntegral.integral_const_mul]
    rw [hint, hη_fst]
    dsimp [φ, δ₂]
    rw [Real.exp_neg, Real.exp_log (hsol.1 t ht)]
    ring
  intro t₁ ht₁ t₂ ht₂
  rw [← heq t₁ ht₁, ← heq t₂ ht₂]
  exact hconst t₁ ht₁ t₂ ht₂

/-- Exact relation between the literal Painlevé–Gambier XX expression in `arXiv:2203.12219v2`
(with `- 2 * ∫ τ in t₀..t, x τ`) and the corrected invariant `pgXXNonlocalConstant x t₀ t`. -/
theorem pgXXNonlocalConstant_source_formula_eq_sub (x : ℝ → ℝ) (t₀ t : ℝ) :
    (1 / 2) * (deriv x t) ^ 2 * (x t)⁻¹ - 2 * x t * (x t + t) - 2 * ∫ τ in t₀..t, x τ =
      pgXXNonlocalConstant x t₀ t - 4 * ∫ τ in t₀..t, x τ := by
  rw [pgXXNonlocalConstant_def]
  ring

/-- Counterexample lemma for the sign typo in Subsection 3.1.1 of `arXiv:2203.12219v2`: along any
positive `C²` solution `x` of Painlevé–Gambier XX on an open preconnected interval `s` containing
`t₀`, the literal formula with `- 2 * ∫ τ in t₀..t, x τ` takes different values at `t₀` and any
`t ∈ s` with `t ≠ t₀`. -/
theorem pgXXNonlocalConstant_source_formula_ne_const
    {s : Set ℝ} (hs : IsOpen s) (hpre : IsPreconnected s) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hne : t ≠ t₀) {x : ℝ → ℝ} (hx : ContDiffOn ℝ 2 x s) (hsol : isPainleveGambierXXSol x s) :
    (1 / 2) * (deriv x t) ^ 2 * (x t)⁻¹ - 2 * x t * (x t + t) - 2 * ∫ τ in t₀..t, x τ ≠
      (1 / 2) * (deriv x t₀) ^ 2 * (x t₀)⁻¹ - 2 * x t₀ * (x t₀ + t₀) - 2 * ∫ τ in t₀..t₀, x τ := by
  rw [pgXXNonlocalConstant_source_formula_eq_sub, pgXXNonlocalConstant_source_formula_eq_sub,
    pgXXNonlocalConstant_const hs hpre ht₀ hx hsol t ht t₀ ht₀, intervalIntegral.integral_same,
    mul_zero, sub_zero]
  intro heq
  have hint0 : (∫ τ in t₀..t, x τ) = 0 := by linarith
  have hseg : uIcc t₀ t ⊆ s := hpre.convex.ordConnected.uIcc_subset ht₀ ht
  have hx_cont : ContinuousOn x (uIcc t₀ t) := hx.continuousOn.mono hseg
  rcases lt_trichotomy t₀ t with hlt | rfl | hgt
  · have hpos : 0 < ∫ τ in t₀..t, x τ :=
      intervalIntegral.integral_pos hlt (hx_cont.mono Icc_subset_uIcc)
        (fun τ hτ ↦ (hsol.1 τ (hseg (Icc_subset_uIcc (Ioc_subset_Icc_self hτ)))).le)
        ⟨t₀, left_mem_Icc.mpr hlt.le, hsol.1 t₀ ht₀⟩
    linarith
  · exact hne rfl
  · have hseg' : uIcc t t₀ ⊆ s := by rwa [uIcc_comm]
    have hx_cont' : ContinuousOn x (uIcc t t₀) := hx.continuousOn.mono hseg'
    have hpos : 0 < ∫ τ in t..t₀, x τ :=
      intervalIntegral.integral_pos hgt (hx_cont'.mono Icc_subset_uIcc)
        (fun τ hτ ↦ (hsol.1 τ (hseg' (Icc_subset_uIcc (Ioc_subset_Icc_self hτ)))).le)
        ⟨t, left_mem_Icc.mpr hgt.le, hsol.1 t ht⟩
    rw [intervalIntegral.integral_symm] at hint0
    linarith

/-- Non-vacuity witness for Painlevé–Gambier XX: by Picard–Lindelöf on the first-order system
`(t, x, v)' = (1, v, (1 / 2) x⁻¹ v² + 4 x² + 2 t x)` near `(0, 1, 0)`, there exists an open
preconnected interval `s` containing `0` and a positive `C²` solution `x` of
`isPainleveGambierXXSol x s` with `x 0 = 1`. -/
theorem exists_painleveGambierXXSol_witness :
    ∃ (s : Set ℝ) (x : ℝ → ℝ),
      IsOpen s ∧ IsPreconnected s ∧ (0 : ℝ) ∈ s ∧
        ContDiffOn ℝ 2 x s ∧ isPainleveGambierXXSol x s ∧ x 0 = 1 := by
  let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun y ↦
    (1, y.2.2, (1 / 2) * (y.2.1)⁻¹ * y.2.2 ^ 2 + 4 * y.2.1 ^ 2 + 2 * y.1 * y.2.1)
  have hF_cd : ContDiffAt ℝ 2 F (0, 1, 0) := by
    have hinv : ContDiffAt ℝ 2 (fun y : ℝ × ℝ × ℝ ↦ (y.2.1)⁻¹) (0, 1, 0) :=
      (contDiffAt_snd.fst).inv one_ne_zero
    exact contDiffAt_const.prodMk (contDiffAt_snd.snd.prodMk
      ((((contDiffAt_const.mul hinv).mul (contDiffAt_snd.snd.pow 2)).add
        (contDiffAt_const.mul (contDiffAt_snd.fst.pow 2))).add
        ((contDiffAt_const.mul contDiffAt_fst).mul contDiffAt_snd.fst)))
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ :=
    IsPicardLindelof.of_contDiffAt_one (hF_cd.of_le one_le_two)
  have ha_pos : (0 : ℝ≥0) < a := by
    have hmul := (hpl 0).mul_max_le
    dsimp only at hmul
    have hnonneg : (0 : ℝ) ≤ (L : ℝ) * max (0 + ε - 0) (0 - (0 - ε)) :=
      mul_nonneg L.coe_nonneg (le_max_of_le_left (by linarith))
    have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
    exact NNReal.coe_pos.mp (by linarith)
  let a' : ℝ≥0 := min a (1 / 2 : ℝ≥0)
  have ha' : a' ≤ a := min_le_left _ _
  have ha'_half : (a' : ℝ) ≤ 1 / 2 := min_le_right _ _
  have ha'_pos : (0 : ℝ≥0) < a' := lt_min ha_pos (by norm_num)
  obtain ⟨δ, hδ, hpl'⟩ := (hpl 0).exists_shrink_radius hε ha' ha'_pos
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl' (Metric.mem_closedBall_self le_rfl)
  let y : ℝ → ℝ × ℝ × ℝ := α.compProj
  have hy_pos : ∀ t : ℝ, 0 < (y t).2.1 := by
    intro t
    have hball : y t ∈ Metric.closedBall ((0 : ℝ), (1 : ℝ), (0 : ℝ)) a' :=
      α.compProj_mem_closedBall hpl'.mul_max_le
    rw [Metric.mem_closedBall, dist_eq_norm] at hball
    have h2 : |(y t).2.1 - 1| ≤ a' :=
      ((norm_fst_le _).trans (norm_snd_le _)).trans hball
    linarith [(abs_le.mp h2).1]
  have hy_eq : ∀ t ∈ Icc (0 - δ) (0 + δ),
      y t = ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + ∫ τ in (0 : ℝ)..t, F (y τ) := by
    intro t ht
    have hcomp : y t = α ⟨t, ht⟩ := ODE.FunSpace.compProj_of_mem ht
    rw [hcomp, ← hα, ODE.FunSpace.next_apply, ODE.picard_apply]
  have hy0 : y 0 = ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
    rw [hy_eq 0 ⟨by linarith, by linarith⟩, intervalIntegral.integral_same, add_zero]
  have hy_cont_F : ContinuousOn (fun τ ↦ F (y τ)) (Icc (0 - δ) (0 + δ)) :=
    α.continuousOn_comp_compProj hpl'
  let s : Set ℝ := Ioo (0 - δ) (0 + δ)
  have hs : IsOpen s := isOpen_Ioo
  have hpre : IsPreconnected s := isPreconnected_Ioo
  have h0s : (0 : ℝ) ∈ s := ⟨by linarith, by linarith⟩
  have hs_sub : s ⊆ Icc (0 - δ) (0 + δ) := Ioo_subset_Icc_self
  have hy_deriv : ∀ t ∈ s, HasDerivAt y (F (y t)) t := by
    intro t ht
    have hint_t : IntervalIntegrable (fun τ ↦ F (y τ)) volume 0 t :=
      (hy_cont_F.mono (uIcc_subset_Icc ⟨by linarith, by linarith⟩ (hs_sub ht))).intervalIntegrable
    have hderiv_int : HasDerivAt (fun u ↦ ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + ∫ τ in (0 : ℝ)..u, F (y τ))
        (F (y t)) t :=
      (intervalIntegral.integral_hasDerivAt_right hint_t
        ((hy_cont_F.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hy_cont_F.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add _
    have hev : (fun u ↦ ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + ∫ τ in (0 : ℝ)..u, F (y τ)) =ᶠ[𝓝 t] y := by
      filter_upwards [hs.mem_nhds ht] with u hu
      exact (hy_eq u (hs_sub hu)).symm
    exact hderiv_int.congr_of_eventuallyEq hev.symm
  let U : Set (ℝ × ℝ × ℝ) := {z | z.2.1 ≠ 0}
  have hF_U : ContDiffOn ℝ 2 F U := by
    intro z hz
    have hinv : ContDiffAt ℝ 2 (fun w : ℝ × ℝ × ℝ ↦ (w.2.1)⁻¹) z :=
      (contDiffAt_snd.fst).inv hz
    exact (contDiffAt_const.prodMk (contDiffAt_snd.snd.prodMk
      ((((contDiffAt_const.mul hinv).mul (contDiffAt_snd.snd.pow 2)).add
        (contDiffAt_const.mul (contDiffAt_snd.fst.pow 2))).add
        ((contDiffAt_const.mul contDiffAt_fst).mul contDiffAt_snd.fst)))).contDiffWithinAt
  have hy_cont_all : Continuous (fun τ ↦ F (y τ)) := by
    have hF_cont : ContinuousOn F U := hF_U.continuousOn
    exact hF_cont.comp_continuous α.continuous_compProj fun τ ↦ ne_of_gt (hy_pos τ)
  have hy_cd_Icc : ContDiffOn ℝ 2 y (Icc (0 - δ) (0 + δ)) :=
    ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (f := fun _ ↦ F) (u := U) (n := 2)
      (hf := hF_U.comp (s := Icc (0 - δ) (0 + δ) ×ˢ U) contDiffOn_snd fun _ hp ↦ hp.2)
      (fun t ht ↦ by
        have hint : IntervalIntegrable (fun τ ↦ F (y τ)) volume 0 t :=
          hy_cont_all.intervalIntegrable 0 t
        have hd := (intervalIntegral.integral_hasDerivAt_right hint
          (hy_cont_all.continuousOn.stronglyMeasurableAtFilter isOpen_univ t trivial)
          hy_cont_all.continuousAt).const_add ((0 : ℝ), (1 : ℝ), (0 : ℝ))
        exact (hd.hasDerivWithinAt (s := Icc (0 - δ) (0 + δ))).congr
          (fun u hu ↦ hy_eq u hu) (hy_eq t ht))
      (fun t _ ↦ ne_of_gt (hy_pos t))
  let x : ℝ → ℝ := fun t ↦ (y t).2.1
  have hx_cd : ContDiffOn ℝ 2 x s :=
    (contDiff_snd.fst.comp_contDiffOn (hy_cd_Icc.mono hs_sub))
  have hx_fst : ∀ t ∈ s, HasDerivAt (fun τ ↦ (y τ).1) 1 t := fun t ht ↦ by
    simpa [Function.comp_def, F] using
      (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt t (hy_deriv t ht)
  have hx_t : ∀ t ∈ s, (y t).1 = t := by
    intro t ht
    have hconst : isConstOn (fun τ ↦ (y τ).1 - τ) s := by
      refine isConstOn_of_hasDerivAt_zero hs hpre fun τ hτ ↦ ?_
      exact ((hx_fst τ hτ).sub (hasDerivAt_id τ)).congr_deriv (by ring)
    have h0 := hconst t ht 0 h0s
    have hy0_1 : (y 0).1 = 0 := congrArg Prod.fst hy0
    linarith
  have hx1 : ∀ t ∈ s, HasDerivAt x (y t).2.2 t := fun t ht ↦ by
    simpa [Function.comp_def, F, x] using
      (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt t
        ((hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt t (hy_deriv t ht))
  have hx2 : ∀ t ∈ s, HasDerivAt (fun τ ↦ (y τ).2.2)
      ((1 / 2) * (x t)⁻¹ * (y t).2.2 ^ 2 + 4 * (x t) ^ 2 + 2 * t * x t) t := by
    intro t ht
    have hd := (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt t
      ((hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt t (hy_deriv t ht))
    refine hd.congr_deriv ?_
    dsimp [F, x]
    rw [hx_t t ht]
  have hdx_eq : EqOn (deriv x) (fun τ ↦ (y τ).2.2) s := fun t ht ↦ (hx1 t ht).deriv
  refine ⟨s, x, hs, hpre, h0s, hx_cd, ⟨fun t _ ↦ hy_pos t, fun t ht ↦ ?_⟩, ?_⟩
  · have hddx : deriv (deriv x) t =
        (1 / 2) * (x t)⁻¹ * (y t).2.2 ^ 2 + 4 * (x t) ^ 2 + 2 * t * x t := by
      rw [(hdx_eq.eventuallyEq_of_mem (hs.mem_nhds ht)).deriv_eq, (hx2 t ht).deriv]
    rw [hddx, hdx_eq ht]
    ring
  · exact congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.1) hy0

end Papers.arxiv_2203_12219
