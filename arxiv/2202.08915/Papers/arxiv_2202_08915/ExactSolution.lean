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

public import Papers.arxiv_2202_08915.Defs
public import Papers.arxiv_2202_08915.NonclassicalSymmetry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exact One-Parameter Solution and Qualitative Properties (`arxiv-2202.08915`)

Formalizes the exact one-parameter family of time-dependent solutions `\eqref{eq:exact}` to the
nonlinear reaction-diffusion equation `\eqref{eq:generalreactiondiffusion}` with diffusivity and
reaction `\eqref{eq:DandR}`, its specialization from the two-parameter `b`-family nonclassical
symmetry ansatz (, line 143), `C^∞` regularity, left no-flux and right
Dirichlet boundary conditions, initial profile `\eqref{eq:exactIC}`, positivity and spatial/temporal
monotonicity, time-translation invariance, and pointwise and uniform extinction as `t → ∞`.

## Main declarations

* `Papers.arxiv_2202_08915.exactSolution_eq_bFamilyAnsatz`,
  `Papers.arxiv_2202_08915.exactSolution_eq_bFamilyAnsatzRepaired`:
  specialization of `bFamilyAnsatz` and `bFamilyAnsatzRepaired` at `b = -β`, `α = 1 + β`,
  `c₁ = 0`, `c₂ = ∓β ln(1 + u₀ / β)`.
* `Papers.arxiv_2202_08915.contDiff_exactSolution_space`,
  `Papers.arxiv_2202_08915.contDiff_exactSolution_time`,
  `Papers.arxiv_2202_08915.contDiff_exactSolution_uncurry`: `C^∞` smoothness in space, time, and
  jointly in `(x, t)`.
* `Papers.arxiv_2202_08915.exactSolution_satisfies_pde`,
  `Papers.arxiv_2202_08915.exactSolution_satisfies_pde_on_Ioo`:
  classical PDE verification `∂_t u = ∂_x(D(u) ∂_x u) + R(u)`.
* `Papers.arxiv_2202_08915.exactSolution_zero_zero`,
  `Papers.arxiv_2202_08915.deriv_exactSolution_zero`,
  `Papers.arxiv_2202_08915.exactSolution_right_boundary`:
  initial value `u(0, 0) = u₀`, left Neumann boundary condition `∂_x u(0, t) = 0`, and right
  Dirichlet boundary condition `u(L(β), t) = 0`.
* `Papers.arxiv_2202_08915.exactSolution_pos`,
  `Papers.arxiv_2202_08915.exactSolution_space_strictAntiOn`,
  `Papers.arxiv_2202_08915.exactSolution_initial_strictAntiOn`,
  `Papers.arxiv_2202_08915.exactSolution_time_strictAnti`:
  strict positivity on `[0, L(β))` and strict spatial and temporal monotonicity.
* `Papers.arxiv_2202_08915.satisfiesReactionDiffusion1D_time_shift`,
  `Papers.arxiv_2202_08915.exactSolution_time_shift`:
  time-translation invariance of the PDE and parameter absorption into `u₀`.
* `Papers.arxiv_2202_08915.tendsto_exactSolution_atTop`,
  `Papers.arxiv_2202_08915.uniform_tendsto_exactSolution_atTop`:
  pointwise and uniform extinction `u(x, t) → 0` as `t → ∞`.

## Source correspondence

* `McCue__arXiv2020.tex` (`arXiv:2202.08915v1`):
  `\eqref{eq:exact}` (lines 63–67), `\eqref{eq:DandR}` (lines 69–74), Section 2.2
  (, lines 143–148), and `\eqref{eq:exactIC}` (lines 210–215).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_08915

open Filter Set
open scoped Topology Real ContDiff

/-! ### Derivation from the `b`-family nonclassical symmetry ansatz -/

/-- The specialization `b = -β`, `α = 1 + β`, `c₁ = 0`, `c₂ = -β ln(1 + u₀ / β)` in the paper's
two-parameter `bFamilyAnsatz` yields `exactSolution β u₀`. -/
theorem exactSolution_eq_bFamilyAnsatz {β : ℝ} (hβ : 0 < β) (u₀ x t : ℝ) :
    exactSolution β u₀ x t =
      bFamilyAnsatz (1 + β) β (-β)
        (helmholtzTrigAnsatz (Real.sqrt (1 + β)) 0 (-β * Real.log (1 + u₀ / β))) x t := by
  rw [exactSolution_apply, bFamilyAnsatz_apply, helmholtzTrigAnsatz_apply]
  have h1β : 1 + β ≠ 0 := by linarith
  have hsub : -β - 1 = -(1 + β) := by ring
  rw [hsub]
  have hexp : (1 + β) / (β * -(1 + β)) * Real.exp (-β * t) *
      (0 * Real.sin (Real.sqrt (1 + β) * x) +
        -β * Real.log (1 + u₀ / β) * Real.cos (Real.sqrt (1 + β) * x)) =
      Real.log (1 + u₀ / β) * Real.exp (-β * t) * Real.cos (Real.sqrt (1 + β) * x) := by
    field_simp [hβ.ne', h1β]
    ring
  rw [hexp]
  ring

/-- The specialization `b = -β`, `α = 1 + β`, `c₁ = 0`, `c₂ = β ln(1 + u₀ / β)` in the
sign-repaired `bFamilyAnsatzRepaired` yields `exactSolution β u₀`. -/
theorem exactSolution_eq_bFamilyAnsatzRepaired {β : ℝ} (hβ : 0 < β) (u₀ x t : ℝ) :
    exactSolution β u₀ x t =
      bFamilyAnsatzRepaired (1 + β) β (-β)
        (helmholtzTrigAnsatz (Real.sqrt (1 + β)) 0 (β * Real.log (1 + u₀ / β))) x t := by
  rw [exactSolution_eq_bFamilyAnsatz hβ, bFamilyAnsatz_eq_bFamilyAnsatzRepaired_neg]
  simp only [bFamilyAnsatzRepaired_apply, helmholtzTrigAnsatz_apply]
  ring_nf

/-- For `β > -1`, the trigonometric Helmholtz mode `Ψ(x) = c₂ cos(√(1 + β) x)` solves the 1D
Helmholtz equation `Ψ''(x) + (1 + β) Ψ(x) = 0` everywhere on `ℝ`. -/
theorem satisfiesHelmholtz1D_exactPsi {β : ℝ} (hβ : -1 < β) (c₂ x : ℝ) :
    SatisfiesHelmholtz1D (1 + β) (helmholtzTrigAnsatz (Real.sqrt (1 + β)) 0 c₂) x := by
  have hsq : Real.sqrt (1 + β) ^ 2 = 1 + β := Real.sq_sqrt (by linarith)
  simpa [hsq] using satisfiesHelmholtz1D_helmholtzTrigAnsatz (Real.sqrt (1 + β)) 0 c₂ x

/-! ### `C^∞` regularity and exact PDE verification -/

/-- Spatial `C^∞` smoothness of `exactSolution β u₀` for every fixed `t : ℝ`. -/
theorem contDiff_exactSolution_space (β u₀ t : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ exactSolution β u₀ x t) := by
  have heq : (fun x ↦ exactSolution β u₀ x t) = fun x ↦
      β * (Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * t) *
        Real.cos (Real.sqrt (1 + β) * x)) - 1) :=
    funext fun x ↦ exactSolution_apply β u₀ x t
  rw [heq]
  exact contDiff_const.mul
    (((contDiff_const.mul (contDiff_const.mul contDiff_id).cos).exp).sub contDiff_const)

/-- Temporal `C^∞` smoothness of `exactSolution β u₀` for every fixed `x : ℝ`. -/
theorem contDiff_exactSolution_time (β u₀ x : ℝ) :
    ContDiff ℝ ∞ (fun t ↦ exactSolution β u₀ x t) := by
  have heq : (fun t ↦ exactSolution β u₀ x t) = fun t ↦
      β * (Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * t) *
        Real.cos (Real.sqrt (1 + β) * x)) - 1) :=
    funext fun t ↦ exactSolution_apply β u₀ x t
  rw [heq]
  exact contDiff_const.mul
    ((((contDiff_const.mul (contDiff_const.mul contDiff_id).exp).mul
      contDiff_const).exp).sub contDiff_const)

/-- Joint `C^∞` smoothness of `Function.uncurry (exactSolution β u₀)` on `ℝ × ℝ`. -/
theorem contDiff_exactSolution_uncurry (β u₀ : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (exactSolution β u₀)) := by
  have heq : Function.uncurry (exactSolution β u₀) = fun p : ℝ × ℝ ↦
      β * (Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * p.2) *
        Real.cos (Real.sqrt (1 + β) * p.1)) - 1) :=
    funext fun p ↦ exactSolution_apply β u₀ p.1 p.2
  rw [heq]
  exact contDiff_const.mul
    ((((contDiff_const.mul (contDiff_const.mul contDiff_snd).exp).mul
      (contDiff_const.mul contDiff_fst).cos).exp).sub contDiff_const)

/-- Lower bound `exactSolution β u₀ x t > -β` for all `β > 0` and all `u₀, x, t : ℝ`, keeping the
solution strictly inside the domain `(-β, ∞)` where `D(u) > 0` and `R(u)` is smooth. -/
theorem exactSolution_gt_neg_beta {β : ℝ} (hβ : 0 < β) (u₀ x t : ℝ) :
    -β < exactSolution β u₀ x t := by
  rw [exactSolution_apply]
  have hexp : 0 < Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * t) *
      Real.cos (Real.sqrt (1 + β) * x)) := Real.exp_pos _
  nlinarith

/-- Global classical PDE verification: for every `β > 0` and all `u₀, x, t : ℝ`,
`exactSolution β u₀` solves `∂_t u = ∂_x(D(u) ∂_x u) + R(u)` with `D = nonlinDiffusivity β` and
`R = nonlinReaction β`. -/
theorem exactSolution_satisfies_pde {β : ℝ} (hβ : 0 < β) (u₀ x t : ℝ) :
    SatisfiesReactionDiffusion1D (nonlinDiffusivity β) (nonlinReaction β)
      (exactSolution β u₀) x t := by
  have h1β : 0 < 1 + β := by linarith
  rw [show nonlinDiffusivity β = bFamilyDiffusivity (1 + β) β (-β) from
        funext fun u ↦ (bFamilyDiffusivity_neg_self h1β.ne' u).symm,
      show nonlinReaction β = bFamilyReaction β (-β) from
        funext fun u ↦ (bFamilyReaction_neg_self β u).symm,
      show exactSolution β u₀ = bFamilyAnsatz (1 + β) β (-β)
          (helmholtzTrigAnsatz (Real.sqrt (1 + β)) 0 (-β * Real.log (1 + u₀ / β))) from
        funext fun y ↦ funext fun s ↦ exactSolution_eq_bFamilyAnsatz hβ u₀ y s]
  exact satisfiesReactionDiffusion1D_bFamilyAnsatz h1β.ne' hβ.ne'
    (neg_ne_zero.mpr hβ.ne') (by linarith)
    (satisfiesHelmholtz1D_exactPsi (by linarith) _ x)

/-- Classical PDE verification on the open spatial interval `(0, L(β))` of `\eqref{eq:exact}`. -/
theorem exactSolution_satisfies_pde_on_Ioo {β : ℝ} (hβ : 0 < β) (u₀ : ℝ)
    {x : ℝ} (_hx : x ∈ Ioo 0 (exactDomainLength β)) (t : ℝ) :
    SatisfiesReactionDiffusion1D (nonlinDiffusivity β) (nonlinReaction β)
      (exactSolution β u₀) x t :=
  exactSolution_satisfies_pde hβ u₀ x t

/-! ### Initial condition, boundary conditions, positivity, and monotonicity -/

/-- Explicit initial profile `\eqref{eq:exactIC}` at `t = 0`. -/
theorem exactSolution_initial_eq (β u₀ x : ℝ) :
    exactSolution β u₀ x 0 =
      β * (Real.exp (Real.log (1 + u₀ / β) * Real.cos (Real.sqrt (1 + β) * x)) - 1) := by
  simp [exactSolution_apply]

/-- Initial value at the left endpoint `u(0, 0) = u₀` for `β > 0` and `u₀ > -β`. -/
theorem exactSolution_zero_zero {β u₀ : ℝ} (hβ : 0 < β) (hu₀ : -β < u₀) :
    exactSolution β u₀ 0 0 = u₀ := by
  rw [exactSolution_apply]
  simp only [mul_zero, Real.exp_zero, mul_one, Real.cos_zero]
  have hpos : 0 < 1 + u₀ / β := by
    rw [one_add_div hβ.ne']
    exact div_pos (by linarith) hβ
  rw [Real.exp_log hpos]
  field_simp [hβ.ne']
  ring

/-- Spatial derivative formula for `exactSolution β u₀`. -/
theorem hasDerivAt_exactSolution_space (β u₀ x t : ℝ) :
    HasDerivAt (fun y ↦ exactSolution β u₀ y t)
      (-β * Real.sqrt (1 + β) * Real.log (1 + u₀ / β) * Real.exp (-β * t) *
        Real.sin (Real.sqrt (1 + β) * x) *
        Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * t) *
          Real.cos (Real.sqrt (1 + β) * x))) x := by
  have heq : (fun y ↦ exactSolution β u₀ y t) = fun y ↦
      β * (Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * t) *
        Real.cos (Real.sqrt (1 + β) * y)) - 1) :=
    funext fun y ↦ exactSolution_apply β u₀ y t
  rw [heq]
  have hcos : HasDerivAt (fun y ↦ Real.cos (Real.sqrt (1 + β) * y))
      (-Real.sqrt (1 + β) * Real.sin (Real.sqrt (1 + β) * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (Real.sqrt (1 + β))).cos
  have harg : HasDerivAt
      (fun y ↦ Real.log (1 + u₀ / β) * Real.exp (-β * t) * Real.cos (Real.sqrt (1 + β) * y))
      (Real.log (1 + u₀ / β) * Real.exp (-β * t) *
        (-Real.sqrt (1 + β) * Real.sin (Real.sqrt (1 + β) * x))) x :=
    hcos.const_mul (Real.log (1 + u₀ / β) * Real.exp (-β * t))
  exact (((harg.exp).sub_const (1 : ℝ)).const_mul β).congr_deriv (by ring)

/-- Left no-flux Neumann boundary condition `∂_x u(0, t) = 0`. -/
theorem deriv_exactSolution_zero (β u₀ t : ℝ) :
    deriv (fun y ↦ exactSolution β u₀ y t) 0 = 0 := by
  rw [(hasDerivAt_exactSolution_space β u₀ 0 t).deriv]
  simp

/-- Right Dirichlet boundary condition `u(L(β), t) = 0` at `L(β) = π / (2 √(1 + β))` for
`β > -1`. -/
theorem exactSolution_right_boundary {β : ℝ} (hβ : -1 < β) (u₀ t : ℝ) :
    exactSolution β u₀ (exactDomainLength β) t = 0 := by
  rw [exactSolution_apply, exactDomainLength_apply]
  have hs : Real.sqrt (1 + β) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have harg : Real.sqrt (1 + β) * (Real.pi / (2 * Real.sqrt (1 + β))) = Real.pi / 2 := by
    field_simp [hs]
  rw [harg, Real.cos_pi_div_two, mul_zero, Real.exp_zero, sub_self, mul_zero]

private lemma cos_sqrt_mul_pos {β x : ℝ} (hβ : -1 < β) (hx : x ∈ Ico 0 (exactDomainLength β)) :
    0 < Real.cos (Real.sqrt (1 + β) * x) := by
  have hs : 0 < Real.sqrt (1 + β) := Real.sqrt_pos.mpr (by linarith)
  have hlow : -(Real.pi / 2) < Real.sqrt (1 + β) * x := by
    nlinarith [Real.pi_pos, hx.1]
  have hhigh : Real.sqrt (1 + β) * x < Real.pi / 2 := by
    have hlt := mul_lt_mul_of_pos_left hx.2 hs
    rw [exactDomainLength_apply] at hlt
    have heq : Real.sqrt (1 + β) * (Real.pi / (2 * Real.sqrt (1 + β))) = Real.pi / 2 := by
      field_simp [hs.ne']
    linarith
  exact Real.cos_pos_of_mem_Ioo ⟨hlow, hhigh⟩

/-- Strict positivity `u(x, t) > 0` on `[0, L(β))` for all `t : ℝ` whenever `β > 0` and
`u₀ > 0`. -/
theorem exactSolution_pos {β u₀ x : ℝ} (hβ : 0 < β) (hu₀ : 0 < u₀)
    (hx : x ∈ Ico 0 (exactDomainLength β)) (t : ℝ) :
    0 < exactSolution β u₀ x t := by
  rw [exactSolution_apply]
  have hlog : 0 < Real.log (1 + u₀ / β) := Real.log_pos (by linarith [div_pos hu₀ hβ])
  have hcos : 0 < Real.cos (Real.sqrt (1 + β) * x) := cos_sqrt_mul_pos (by linarith) hx
  have hexp : 1 < Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * t) *
      Real.cos (Real.sqrt (1 + β) * x)) :=
    Real.one_lt_exp_iff.mpr (mul_pos (mul_pos hlog (Real.exp_pos _)) hcos)
  exact mul_pos hβ (sub_pos.mpr hexp)

/-- Spatial strict monotonicity: for every fixed `t : ℝ`, `x ↦ exactSolution β u₀ x t` is
strictly decreasing on `[0, L(β)]` whenever `β > 0` and `u₀ > 0`. -/
theorem exactSolution_space_strictAntiOn {β u₀ : ℝ} (hβ : 0 < β) (hu₀ : 0 < u₀) (t : ℝ) :
    StrictAntiOn (fun x ↦ exactSolution β u₀ x t) (Icc 0 (exactDomainLength β)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  simp only [exactSolution_apply]
  have hs : 0 < Real.sqrt (1 + β) := Real.sqrt_pos.mpr (by linarith)
  have hL : Real.sqrt (1 + β) * exactDomainLength β = Real.pi / 2 := by
    rw [exactDomainLength_apply]
    field_simp [hs.ne']
  have h1_mem : Real.sqrt (1 + β) * x₁ ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg hs.le hx₁.1, by nlinarith [mul_le_mul_of_nonneg_left hx₁.2 hs.le, Real.pi_pos]⟩
  have h2_mem : Real.sqrt (1 + β) * x₂ ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg hs.le hx₂.1, by nlinarith [mul_le_mul_of_nonneg_left hx₂.2 hs.le, Real.pi_pos]⟩
  have hcos : Real.cos (Real.sqrt (1 + β) * x₂) < Real.cos (Real.sqrt (1 + β) * x₁) :=
    Real.strictAntiOn_cos h1_mem h2_mem (mul_lt_mul_of_pos_left hlt hs)
  have hamp : 0 < Real.log (1 + u₀ / β) * Real.exp (-β * t) :=
    mul_pos (Real.log_pos (by linarith [div_pos hu₀ hβ])) (Real.exp_pos _)
  have hexp : Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * t) *
        Real.cos (Real.sqrt (1 + β) * x₂)) <
      Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * t) *
        Real.cos (Real.sqrt (1 + β) * x₁)) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hcos hamp)
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hexp 1) hβ

/-- Initial-profile strict monotonicity (`\eqref{eq:exactIC}`, line 215):
`x ↦ exactSolution β u₀ x 0` is strictly decreasing on `[0, L(β)]` whenever `β > 0` and
`u₀ > 0`. -/
theorem exactSolution_initial_strictAntiOn {β u₀ : ℝ} (hβ : 0 < β) (hu₀ : 0 < u₀) :
    StrictAntiOn (fun x ↦ exactSolution β u₀ x 0) (Icc 0 (exactDomainLength β)) :=
  exactSolution_space_strictAntiOn hβ hu₀ 0

/-- Temporal strict monotonicity: for every `x ∈ [0, L(β))`, `t ↦ exactSolution β u₀ x t` is
strictly decreasing on `ℝ` whenever `β > 0` and `u₀ > 0`. -/
theorem exactSolution_time_strictAnti {β u₀ x : ℝ} (hβ : 0 < β) (hu₀ : 0 < u₀)
    (hx : x ∈ Ico 0 (exactDomainLength β)) :
    StrictAnti (fun t ↦ exactSolution β u₀ x t) := by
  intro t₁ t₂ hlt
  simp only [exactSolution_apply]
  have hlog : 0 < Real.log (1 + u₀ / β) := Real.log_pos (by linarith [div_pos hu₀ hβ])
  have hcos : 0 < Real.cos (Real.sqrt (1 + β) * x) := cos_sqrt_mul_pos (by linarith) hx
  have hexp_t : Real.exp (-β * t₂) < Real.exp (-β * t₁) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have harg : Real.log (1 + u₀ / β) * Real.exp (-β * t₂) * Real.cos (Real.sqrt (1 + β) * x) <
      Real.log (1 + u₀ / β) * Real.exp (-β * t₁) * Real.cos (Real.sqrt (1 + β) * x) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hexp_t hlog) hcos
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.exp_lt_exp.mpr harg) 1) hβ

/-! ### Time-translation invariance (, line 145) -/

/-- Time-translation invariance of the 1D reaction-diffusion equation: if `u` solves
`SatisfiesReactionDiffusion1D D R u x (t - t₀)`, then `(y, s) ↦ u y (s - t₀)` solves the same
equation at `(x, t)`. -/
theorem satisfiesReactionDiffusion1D_time_shift {D R : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {x t t₀ : ℝ} (hu : SatisfiesReactionDiffusion1D D R u x (t - t₀)) :
    SatisfiesReactionDiffusion1D D R (fun y s ↦ u y (s - t₀)) x t := by
  rw [satisfiesReactionDiffusion1D_iff] at hu ⊢
  rcases hu with ⟨hu_t, hu_x, hflux_x, hpde⟩
  have hshift : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
  have hcomp : HasDerivAt (fun s ↦ u x (s - t₀)) (deriv (fun s ↦ u x s) (t - t₀)) t :=
    (hu_t.hasDerivAt.comp t hshift).congr_deriv (mul_one _)
  refine ⟨hcomp.differentiableAt, hu_x, hflux_x, ?_⟩
  rw [hcomp.deriv]
  exact hpde

/-- Replacing `t` by `t - t₀` in `exactSolution β u₀` is identical to replacing `u₀` by
`β (exp(ln(1 + u₀ / β) exp(β t₀)) - 1)` (, line 145). -/
theorem exactSolution_time_shift {β : ℝ} (hβ : 0 < β) (u₀ x t t₀ : ℝ) :
    exactSolution β u₀ x (t - t₀) =
      exactSolution β
        (β * (Real.exp (Real.log (1 + u₀ / β) * Real.exp (β * t₀)) - 1)) x t := by
  simp only [exactSolution_apply]
  have h1u : 1 + β * (Real.exp (Real.log (1 + u₀ / β) * Real.exp (β * t₀)) - 1) / β =
      Real.exp (Real.log (1 + u₀ / β) * Real.exp (β * t₀)) := by
    field_simp [hβ.ne']
    ring
  have hexp_split : Real.exp (-β * (t - t₀)) = Real.exp (β * t₀) * Real.exp (-β * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h1u, Real.log_exp, hexp_split]
  ring_nf

/-! ### Pointwise and uniform extinction as `t → ∞` (, line 147) -/

private lemma abs_exp_sub_one_le_two_mul {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |Real.exp z - 1| ≤ 2 * |z| := by
  rcases abs_le.mp hz with ⟨hz_low, hz_high⟩
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : z ≤ Real.exp z - 1 := by linarith [Real.add_one_le_exp z]
    have h2 : -|z| ≤ z := neg_abs_le z
    have h3 : 0 ≤ |z| := abs_nonneg z
    linarith
  · have h1 : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
    have h1z : 1 / 2 ≤ 1 - z := by linarith
    have hexp_pos : 0 < Real.exp z := Real.exp_pos z
    rw [Real.exp_neg] at h1
    have hmul : Real.exp z * (1 - z) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 hexp_pos.le
      rwa [mul_inv_cancel₀ hexp_pos.ne'] at this
    have hexp_le : Real.exp z ≤ 2 := by nlinarith
    have hz_abs : z ≤ |z| := le_abs_self z
    have h3 : 0 ≤ |z| := abs_nonneg z
    nlinarith

private lemma eventually_forall_x_abs_exactSolution_lt {β : ℝ} (hβ : 0 < β) (u₀ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ x : ℝ, |exactSolution β u₀ x t| < ε := by
  let C : ℝ := |Real.log (1 + u₀ / β)|
  have ht_atBot : Tendsto (fun t : ℝ ↦ -β * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ)
  have ht_exp : Tendsto (fun t : ℝ ↦ Real.exp (-β * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ht_atBot
  have ht_bound : Tendsto (fun t : ℝ ↦ C * Real.exp (-β * t)) atTop (𝓝 0) := by
    simpa using ht_exp.const_mul C
  have hev1 : ∀ᶠ t in atTop, C * Real.exp (-β * t) < 1 / 2 :=
    (tendsto_order.mp ht_bound).2 (1 / 2) (by norm_num)
  have hev2 : ∀ᶠ t in atTop, C * Real.exp (-β * t) < ε / (2 * β) :=
    (tendsto_order.mp ht_bound).2 (ε / (2 * β)) (by positivity)
  filter_upwards [hev1, hev2] with t ht1 ht2 x
  rw [exactSolution_apply, abs_mul, abs_of_pos hβ]
  set z : ℝ := Real.log (1 + u₀ / β) * Real.exp (-β * t) * Real.cos (Real.sqrt (1 + β) * x)
  have hz_abs : |z| ≤ C * Real.exp (-β * t) := by
    calc |z| = C * Real.exp (-β * t) * |Real.cos (Real.sqrt (1 + β) * x)| := by
          simp only [z, C, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ C * Real.exp (-β * t) * 1 := by
          gcongr
          exact Real.abs_cos_le_one _
      _ = C * Real.exp (-β * t) := mul_one _
  have h_sub : |Real.exp z - 1| ≤ 2 * |z| := abs_exp_sub_one_le_two_mul (hz_abs.trans ht1.le)
  have hlt : 2 * |z| < ε / β := by
    have : C * Real.exp (-β * t) < ε / (2 * β) := ht2
    have hmul : 2 * (C * Real.exp (-β * t)) < ε / β := by
      have hdiv : ε / (2 * β) = (ε / β) / 2 := by ring
      linarith
    linarith
  calc β * |Real.exp z - 1| ≤ β * (2 * |z|) := mul_le_mul_of_nonneg_left h_sub hβ.le
    _ < β * (ε / β) := mul_lt_mul_of_pos_left hlt hβ
    _ = ε := mul_div_cancel₀ ε hβ.ne'

/-- Pointwise population extinction: for every `β > 0` and all `u₀, x : ℝ`,
`exactSolution β u₀ x t → 0` as `t → ∞`. -/
theorem tendsto_exactSolution_atTop {β : ℝ} (hβ : 0 < β) (u₀ x : ℝ) :
    Tendsto (fun t ↦ exactSolution β u₀ x t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_forall_x_abs_exactSolution_lt hβ u₀ hε)
  exact ⟨T, fun t ht ↦ by simpa [Real.dist_eq] using hT t ht x⟩

/-- Uniform population extinction across the spatial domain `[0, L(β)]` as `t → ∞` for every
`β > 0` and `u₀ : ℝ`. -/
theorem uniform_tendsto_exactSolution_atTop {β : ℝ} (hβ : 0 < β) (u₀ : ℝ) :
    ∀ ε > 0, ∃ T : ℝ, ∀ t ≥ T, ∀ x ∈ Icc (0 : ℝ) (exactDomainLength β),
      |exactSolution β u₀ x t| < ε := by
  intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_forall_x_abs_exactSolution_lt hβ u₀ hε)
  exact ⟨T, fun t ht x _ ↦ hT t ht x⟩

end Papers.arxiv_2202_08915

end
