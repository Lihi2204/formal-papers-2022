module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georges Bastin, Jean-Michel Coron, Amaury
   Hayat, "Diffusion and robustness of boundary feedback stabilization of hyperbolic systems",
   arXiv:2212.04879, https://arxiv.org/abs/2212.04879, DOI:
   https://doi.org/10.1007/s00498-022-00335-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Inviscid Boundary Feedback Control of Coupled 1D Transport Systems

Formalization under standard Lean axioms of the inviscid boundary feedback control problem for
two interconnected one-dimensional linear transport equations with anti-located sensing and
actuation (`arXiv:2212.04879v1`, Section 2 and Section 5 inviscid perturbation instability).

We model the coupled hyperbolic partial differential equations directly in the time domain via
Fréchet and directional derivatives on `ℝ × ℝ`, derive the delay-difference input-output and
closed-loop dynamics by the method of characteristics, analyze the Laplace-domain transfer
functions and characteristic spectra under open-loop, static proportional, and dynamic delayed
output feedback, establish finite-time deadbeat extinction on `[0, ∞) × [0, 1]`, and prove that
arbitrarily small transport-velocity perturbations create unstable open right half-plane poles for
the inviscid deadbeat closed-loop system.

## Main declarations

* **Time-domain 1D transport PDE and open-loop interconnection**:
  * `partialT`, `partialX`: partial derivatives with respect to time and space.
  * `SatisfiesTransportPDE`: differentiable time-space solutions of `∂_t y + v ∂_x y = 0`,
    together with characteristic constancy `SatisfiesTransportPDE.char_const` and boundary-trace
    propagation `SatisfiesTransportPDE.eval_eq_boundary_shift`,
    `SatisfiesTransportPDE.eval_one_eq_boundary_shift`.
  * `inviscidDelay`: transport transit delay `τ = 1 / v`.
  * `IsOpenLoopInviscidSolution`, `openLoopInviscid_delay_diff`, `isOpenLoopInviscidSolution_sin`,
    `exists_nondegenerate_openLoopInviscidSolution`: open-loop coupled PDE system,
    delay-difference equation `Y(t) - Y(t - 2τ) = U(t - τ)`, and explicit non-degenerate smooth
    trigonometric witness.
* **Frequency-domain transfer functions and open-loop spectrum**:
  * `inviscidSubsystemTransfer`, `inviscidSubsystem_ode_bridge`: subsystem transfer function
    `f_o(s) = e^{-sτ}` and exact boundary-value evaluation of spatial solutions to
    `s y(x) + v y'(x) = 0`.
  * `inviscidOpenLoopTransfer`, `inviscidOpenLoopTransfer_eq_exp`, `inviscidOpenLoop_freq_elim`:
    open-loop transfer function `G(s) = f_o(s) / (1 - f_o(s)^2) = e^{sτ} / (e^{2sτ} - 1)` and
    boundary-system elimination.
  * `inviscidOpenLoopSpectrum`, `mem_inviscidOpenLoopSpectrum_iff_exists_int`,
    `re_eq_zero_of_mem_inviscidOpenLoopSpectrum`, `zero_mem_inviscidOpenLoopSpectrum`,
    `infinite_inviscidOpenLoopSpectrum`: imaginary-axis pole lattice.
* **Static proportional output feedback**:
  * `propClosedLoopSpectrum`, `propPosAbscissa`, `propNegAbscissa`: closed-loop spectrum and
    vertical-line abscissae under `U(t) = -2 k_p Y(t)`.
  * `mem_propClosedLoopSpectrum_iff_exp_eq`, `propPosAbscissa_pos`, `propNegAbscissa_neg`,
    `propNegAbscissa_eq_neg_propPosAbscissa`, `re_of_mem_propClosedLoopSpectrum`,
    `infinite_propClosedLoopSpectrum_posAbscissa`, `infinite_propClosedLoopSpectrum_negAbscissa`,
    `exists_nonneg_re_propClosedLoopSpectrum`, `exists_pos_re_propClosedLoopSpectrum`:
    impossibility of stabilization by static proportional feedback.
* **Dynamic delayed output feedback and deadbeat finite-time extinction**:
  * `IsClosedLoopInviscidSolution`, `closedLoopInviscid_delay_diff`,
    `exists_nondegenerate_closedLoopInviscidSolution`: closed-loop 3-state transport
    system, homogeneous delay-difference equation
    `Y(t) + 2 k_1 Y(t - τ) + (k_2 - 1) Y(t - 2τ) = 0`, and smooth exponential-mode witness.
  * `IsCausalClosedLoopInviscidSolution`, `causalDeadbeat_y₁_zero_eq_zero`,
    `causalDeadbeat_y₁_eq_zero`, `causalDeadbeat_y₂_and_yHat₂_eq_zero`,
    `exists_nondegenerate_causalDeadbeat`: causal `[0, ∞) × [0, 1]` closed-loop transport
    solutions, sharp deadbeat extinction at `τ`, `2τ`, `3τ`, and smooth nonzero witness.
  * `inviscidControlPoly`, `dynClosedLoopSpectrum`, `mem_dynClosedLoopSpectrum_iff_isRoot`,
    `forall_re_neg_dynClosedLoopSpectrum_iff`, `exists_spectralGap_dynClosedLoopSpectrum`,
    `dynClosedLoopSpectrum_deadbeat`: polynomial Schur criterion, uniform spectral gap, and empty
    deadbeat spectrum.
* **Loss of stability under arbitrarily small velocity perturbations**:
  * `perturbedInviscidDeadbeatSpectrum`, `perturbedInviscidDeadbeatSpectrum_zero`,
    `exists_unstable_pole_perturbedInviscidDeadbeat`: open right half-plane poles of
    `e^{-2s/(1+ε)} - e^{-s/(1+ε)} e^{-s} - 1 = 0` for arbitrarily small `ε > 0`.

## Source correspondence

* `arxiv-2022-12-09.tex` (`arXiv:2212.04879v1`):
  * Section 2 (`\label{sectioncontrolproblem}`, lines 119–240): open-loop system
    `\label{invisys}`, subsystem delay transfer `\label{tfdelay}`, open-loop transfer
    `\label{transferinviscid}`, static proportional law `\label{propcontrol}`, time-domain
    delay-difference equation `\label{inoutinviscid}`, delayed dynamic controller
    `\label{dyncontrol}`, closed-loop equations
    `\label{closinviscid}`, velocity-perturbed
    transport equations `\label{closinvisysperturb}`, and deadbeat specialization `k_1 = 0, k_2
    = 1` (line 235).
  * Section 5 (`\label{sectionrobustness}`, lines 584–603 and `\label{charac4}` at `η = 0`):
    destabilization of the inviscid deadbeat closed-loop system under an arbitrarily small shared
    velocity perturbation `ε`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_04879

open Complex Polynomial Set

/-! ### Time-domain 1D transport PDE and open-loop interconnection -/

/-- Partial derivative with respect to the time variable `t` of `y : ℝ → ℝ → ℝ`. -/
def partialT (y : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun s ↦ y s x) t

/-- Defining formula for `partialT`. -/
theorem partialT_def (y : ℝ → ℝ → ℝ) (t x : ℝ) :
    partialT y t x = deriv (fun s ↦ y s x) t := by rfl

/-- Partial derivative with respect to the spatial variable `x` of `y : ℝ → ℝ → ℝ`. -/
def partialX (y : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun ξ ↦ y t ξ) x

/-- Defining formula for `partialX`. -/
theorem partialX_def (y : ℝ → ℝ → ℝ) (t x : ℝ) :
    partialX y t x = deriv (fun ξ ↦ y t ξ) x := by rfl

theorem partialT_const (c t x : ℝ) : partialT (fun _ _ ↦ c) t x = 0 := by simp [partialT_def]

theorem partialX_const (c t x : ℝ) : partialX (fun _ _ ↦ c) t x = 0 := by simp [partialX_def]

/-- Classical global solution of the one-dimensional transport equation `∂_t y + v ∂_x y = 0`,
requiring joint Fréchet differentiability of `(t, x) ↦ y t x` on `ℝ × ℝ`. -/
def SatisfiesTransportPDE (v : ℝ) (y : ℝ → ℝ → ℝ) : Prop :=
  Differentiable ℝ (Function.uncurry y) ∧ ∀ t x : ℝ, partialT y t x + v * partialX y t x = 0

/-- Defining equality for `SatisfiesTransportPDE`. -/
theorem satisfiesTransportPDE_def (v : ℝ) (y : ℝ → ℝ → ℝ) :
    SatisfiesTransportPDE v y =
      (Differentiable ℝ (Function.uncurry y) ∧
        ∀ t x : ℝ, partialT y t x + v * partialX y t x = 0) := by rfl

/-- Unfolding equivalence for `SatisfiesTransportPDE`. -/
@[grind =]
theorem satisfiesTransportPDE_iff {v : ℝ} {y : ℝ → ℝ → ℝ} :
    SatisfiesTransportPDE v y ↔
      Differentiable ℝ (Function.uncurry y) ∧
        ∀ t x : ℝ, partialT y t x + v * partialX y t x = 0 := by rfl

theorem satisfiesTransportPDE_const (v c : ℝ) : SatisfiesTransportPDE v (fun _ _ ↦ c) :=
  ⟨differentiable_const c, fun t x ↦ by simp [partialT_const, partialX_const]⟩

/-- Directional derivative along a characteristic line `(t + s, x + v * s)` vanishes at every
point where `Function.uncurry y` is Fréchet-differentiable and `∂_t y + v ∂_x y = 0`. -/
private lemma hasDerivAt_char_zero {v : ℝ} {y : ℝ → ℝ → ℝ} {t x s : ℝ}
    (hdiff : DifferentiableAt ℝ (Function.uncurry y) (t + s, x + v * s))
    (hpde : partialT y (t + s) (x + v * s) + v * partialX y (t + s) (x + v * s) = 0) :
    HasDerivAt (fun r ↦ y (t + r) (x + v * r)) 0 s := by
  set p : ℝ × ℝ := (t + s, x + v * s)
  set L : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ (Function.uncurry y) p
  have hF : HasFDerivAt (Function.uncurry y) L p := hdiff.hasFDerivAt
  have hT : HasDerivAt (fun τ ↦ y τ (x + v * s)) (L (1, 0)) (t + s) := by
    have hp₁ : HasDerivAt (fun τ : ℝ ↦ (τ, x + v * s)) (1, 0) (t + s) :=
      (hasDerivAt_id (t + s)).prodMk (hasDerivAt_const (t + s) (x + v * s))
    exact hF.comp_hasDerivAt (t + s) hp₁
  have hX : HasDerivAt (fun ξ ↦ y (t + s) ξ) (L (0, 1)) (x + v * s) := by
    have hp₂ : HasDerivAt (fun ξ : ℝ ↦ (t + s, ξ)) (0, 1) (x + v * s) :=
      (hasDerivAt_const (x + v * s) (t + s)).prodMk (hasDerivAt_id (x + v * s))
    exact hF.comp_hasDerivAt (x + v * s) hp₂
  have hγ₁ : HasDerivAt (fun r ↦ t + r) 1 s := (hasDerivAt_id s).const_add t
  have hγ₂ : HasDerivAt (fun r ↦ x + v * r) v s := by
    have hmul : HasDerivAt (fun r ↦ v * r) (v * 1) s := (hasDerivAt_id s).const_mul v
    rw [mul_one] at hmul
    exact hmul.const_add x
  have hcomp : HasDerivAt (fun r ↦ y (t + r) (x + v * r)) (L (1, v)) s := by
    have hp₃ : HasDerivAt (fun r : ℝ ↦ (t + r, x + v * r)) (1, v) s := hγ₁.prodMk hγ₂
    exact hF.comp_hasDerivAt s hp₃
  have hL : L (1, v) = 0 := by
    have hv_decomp : ((1 : ℝ), v) = (1, 0) + v • (0, 1) := by ext <;> simp
    rw [hv_decomp, map_add, map_smul, smul_eq_mul, ← hT.deriv, ← hX.deriv]
    exact hpde
  rwa [hL] at hcomp

/-- Method of characteristics on a bounded characteristic segment `[0, S]` for functions
satisfying the transport equation along the segment. -/
private lemma char_segment_const {v : ℝ} {y : ℝ → ℝ → ℝ} {t x S : ℝ} (hS : 0 ≤ S)
    (hseg : ∀ r ∈ Icc 0 S,
      DifferentiableAt ℝ (Function.uncurry y) (t + r, x + v * r) ∧
      partialT y (t + r) (x + v * r) + v * partialX y (t + r) (x + v * r) = 0) :
    y (t + S) (x + v * S) = y t x := by
  let g : ℝ → ℝ := fun r ↦ y (t + r) (x + v * r)
  have hg : ∀ r ∈ Icc 0 S, HasDerivAt g 0 r := fun r hr ↦
    hasDerivAt_char_zero (hseg r hr).1 (hseg r hr).2
  have hnorm : ‖g S - g 0‖ ≤ 0 * ‖S - 0‖ :=
    (convex_Icc 0 S).norm_image_sub_le_of_norm_deriv_le
      (fun r hr ↦ (hg r hr).differentiableAt)
      (fun r hr ↦ by rw [(hg r hr).deriv, norm_zero])
      ⟨le_rfl, hS⟩ ⟨hS, le_rfl⟩
  have hzero : g S - g 0 = 0 := norm_le_zero_iff.mp (by simpa using hnorm)
  simpa [g] using sub_eq_zero.mp hzero

/-- Method of characteristics: a classical solution of `∂_t y + v ∂_x y = 0` is constant along
every characteristic line `s ↦ (t + s, x + v * s)`. -/
theorem SatisfiesTransportPDE.char_const {v : ℝ} {y : ℝ → ℝ → ℝ}
    (hy : SatisfiesTransportPDE v y) (t x s : ℝ) :
    y (t + s) (x + v * s) = y t x := by
  let g : ℝ → ℝ := fun r ↦ y (t + r) (x + v * r)
  have hg : ∀ r : ℝ, HasDerivAt g 0 r := fun r ↦
    hasDerivAt_char_zero (hy.1 (t + r, x + v * r)) (hy.2 (t + r) (x + v * r))
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hg r).differentiableAt)
    (fun r ↦ (hg r).deriv) s 0
  simpa [g] using hconst

/-- For positive velocity `0 < v`, a global transport solution is determined everywhere by its
boundary trace at `x = 0` via `y(t, x) = y(t - x / v, 0)`. -/
theorem SatisfiesTransportPDE.eval_eq_boundary_shift {v : ℝ} {y : ℝ → ℝ → ℝ}
    (hy : SatisfiesTransportPDE v y) (hv : 0 < v) (t x : ℝ) :
    y t x = y (t - x / v) 0 := by
  have h := hy.char_const (t - x / v) 0 (x / v)
  have hx : 0 + v * (x / v) = x := by rw [zero_add, mul_div_cancel₀ _ hv.ne']
  rw [sub_add_cancel, hx] at h
  exact h

/-- For positive velocity `0 < v`, the outlet trace at `x = 1` equals the delayed inlet trace
`y(t - 1 / v, 0)`. -/
theorem SatisfiesTransportPDE.eval_one_eq_boundary_shift {v : ℝ} {y : ℝ → ℝ → ℝ}
    (hy : SatisfiesTransportPDE v y) (hv : 0 < v) (t : ℝ) :
    y t 1 = y (t - 1 / v) 0 :=
  hy.eval_eq_boundary_shift hv t 1

/-- Any differentiable profile `φ : ℝ → ℝ` generates a smooth traveling-wave solution
`y(t, x) = φ(t - x / v)` of the transport PDE when `v ≠ 0`. -/
theorem satisfiesTransportPDE_travelingWave {v : ℝ} (hv : v ≠ 0) {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) :
    SatisfiesTransportPDE v (fun t x ↦ φ (t - x / v)) := by
  have hlin : Differentiable ℝ (fun p : ℝ × ℝ ↦ p.1 - p.2 / v) := by
    have hclm : Differentiable ℝ
        (ContinuousLinearMap.fst ℝ ℝ ℝ - v⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      ContinuousLinearMap.differentiable _
    convert hclm using 1
    ext p
    simp [div_eq_inv_mul]
  refine ⟨hφ.comp hlin, fun t x ↦ ?_⟩
  have h₁ : HasDerivAt (fun s ↦ φ (s - x / v)) (deriv φ (t - x / v) * 1) t :=
    (hφ (t - x / v)).hasDerivAt.comp t ((hasDerivAt_id t).sub_const (x / v))
  have h₂ : HasDerivAt (fun ξ ↦ φ (t - ξ / v)) (deriv φ (t - x / v) * (-(1 / v))) x := by
    have hsub : HasDerivAt (fun ξ ↦ t - ξ / v) (-(1 / v)) x :=
      ((hasDerivAt_id x).div_const v).const_sub t
    exact (hφ (t - x / v)).hasDerivAt.comp x hsub
  rw [partialT_def, partialX_def, h₁.deriv, h₂.deriv]
  field_simp [hv]
  ring

/-- Transit time delay `τ = 1 / v` across the unit spatial interval `[0, 1]` at velocity `v`. -/
def inviscidDelay (v : ℝ) : ℝ := 1 / v

/-- Defining formula for `inviscidDelay`. -/
theorem inviscidDelay_def (v : ℝ) : inviscidDelay v = 1 / v := by rfl

@[simp, grind =]
theorem inviscidDelay_one : inviscidDelay 1 = 1 := by
  norm_num [inviscidDelay_def]

/-- Positivity of the transit delay `1 / v` when `0 < v`. -/
theorem inviscidDelay_pos {v : ℝ} (hv : 0 < v) : 0 < inviscidDelay v :=
  one_div_pos.mpr hv

/-- Non-vanishing of `inviscidDelay v` when `v ≠ 0`. -/
theorem inviscidDelay_ne_zero {v : ℝ} (hv : v ≠ 0) : inviscidDelay v ≠ 0 :=
  one_div_ne_zero hv

/-- Time-domain solution predicate for the open-loop interconnection of two identical transport
equations on `[0, 1]` with boundary input `U` at `x = 0` and output `Y` at `x = 1`. -/
def IsOpenLoopInviscidSolution (v : ℝ) (U Y : ℝ → ℝ) (y₁ y₂ : ℝ → ℝ → ℝ) : Prop :=
  0 < v ∧
  SatisfiesTransportPDE v y₁ ∧
  SatisfiesTransportPDE v y₂ ∧
  (∀ t : ℝ, y₁ t 0 = y₂ t 1 + U t) ∧
  (∀ t : ℝ, y₂ t 0 = y₁ t 1) ∧
  (∀ t : ℝ, Y t = y₁ t 1)

/-- Defining equality for `IsOpenLoopInviscidSolution`. -/
theorem isOpenLoopInviscidSolution_def (v : ℝ) (U Y : ℝ → ℝ) (y₁ y₂ : ℝ → ℝ → ℝ) :
    IsOpenLoopInviscidSolution v U Y y₁ y₂ =
      (0 < v ∧
        SatisfiesTransportPDE v y₁ ∧
        SatisfiesTransportPDE v y₂ ∧
        (∀ t : ℝ, y₁ t 0 = y₂ t 1 + U t) ∧
        (∀ t : ℝ, y₂ t 0 = y₁ t 1) ∧
        (∀ t : ℝ, Y t = y₁ t 1)) := by
  rfl

/-- Unfolding equivalence for `IsOpenLoopInviscidSolution`. -/
@[grind =]
theorem isOpenLoopInviscidSolution_iff {v : ℝ} {U Y : ℝ → ℝ} {y₁ y₂ : ℝ → ℝ → ℝ} :
    IsOpenLoopInviscidSolution v U Y y₁ y₂ ↔
      0 < v ∧
      SatisfiesTransportPDE v y₁ ∧
      SatisfiesTransportPDE v y₂ ∧
      (∀ t : ℝ, y₁ t 0 = y₂ t 1 + U t) ∧
      (∀ t : ℝ, y₂ t 0 = y₁ t 1) ∧
      (∀ t : ℝ, Y t = y₁ t 1) := by
  rfl

/-- Every open-loop inviscid PDE solution satisfies the input-output delay-difference equation
`Y(t) - Y(t - 2τ) = U(t - τ)` with `τ = 1 / v`. -/
theorem openLoopInviscid_delay_diff {v : ℝ} {U Y : ℝ → ℝ} {y₁ y₂ : ℝ → ℝ → ℝ}
    (h : IsOpenLoopInviscidSolution v U Y y₁ y₂) (t : ℝ) :
    Y t - Y (t - 2 * inviscidDelay v) = U (t - inviscidDelay v) := by
  rcases h with ⟨hv, hy₁, hy₂, hbc₁, hbc₂, hY⟩
  have h₁ : y₁ t 1 = y₁ (t - inviscidDelay v) 0 := by
    simpa [inviscidDelay_def] using hy₁.eval_one_eq_boundary_shift hv t
  have h₂ : y₂ (t - inviscidDelay v) 1 = y₂ (t - 2 * inviscidDelay v) 0 := by
    have hshift := hy₂.eval_one_eq_boundary_shift hv (t - inviscidDelay v)
    rw [← inviscidDelay_def] at hshift
    convert hshift using 2
    ring
  rw [hY t, h₁, hbc₁ (t - inviscidDelay v), h₂, hbc₂ (t - 2 * inviscidDelay v),
    ← hY (t - 2 * inviscidDelay v)]
  ring

/-- Smooth sinusoidal traveling waves instantiate `IsOpenLoopInviscidSolution` for any positive
transport velocity `0 < v`. -/
theorem isOpenLoopInviscidSolution_sin {v : ℝ} (hv : 0 < v) :
    IsOpenLoopInviscidSolution v
      (fun t ↦ Real.sin t - Real.sin (t - 2 / v))
      (fun t ↦ Real.sin (t - 1 / v))
      (fun t x ↦ Real.sin (t - x / v))
      (fun t x ↦ Real.sin (t - (x + 1) / v)) := by
  have hy₁ : SatisfiesTransportPDE v (fun t x ↦ Real.sin (t - x / v)) :=
    satisfiesTransportPDE_travelingWave hv.ne' Real.differentiable_sin
  have hy₂ : SatisfiesTransportPDE v (fun t x ↦ Real.sin (t - (x + 1) / v)) := by
    have hφ : Differentiable ℝ (fun s ↦ Real.sin (s - 1 / v)) :=
      Real.differentiable_sin.comp (differentiable_id.sub_const (1 / v))
    have heq : (fun t x : ℝ ↦ Real.sin (t - (x + 1) / v)) =
        (fun t x : ℝ ↦ Real.sin ((t - x / v) - 1 / v)) := by
      ext t x; congr 1; ring
    rw [heq]
    exact satisfiesTransportPDE_travelingWave hv.ne' hφ
  refine ⟨hv, hy₁, hy₂, fun t ↦ ?_, fun t ↦ ?_, fun _ ↦ rfl⟩
  · have harg : t - (1 + 1) / v = t - 2 / v := by ring
    simp [harg]
  · simp

/-- Non-degenerate smooth inhabitation of `IsOpenLoopInviscidSolution` at unit velocity `v = 1`
with both input `U` and output `Y` nonzero functions. -/
theorem exists_nondegenerate_openLoopInviscidSolution :
    ∃ (U Y : ℝ → ℝ) (y₁ y₂ : ℝ → ℝ → ℝ),
      IsOpenLoopInviscidSolution 1 U Y y₁ y₂ ∧ U 1 ≠ 0 ∧ Y 2 ≠ 0 := by
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
  refine ⟨fun t ↦ Real.sin t - Real.sin (t - 2 / 1), fun t ↦ Real.sin (t - 1 / 1),
    fun t x ↦ Real.sin (t - x / 1), fun t x ↦ Real.sin (t - (x + 1) / 1),
    isOpenLoopInviscidSolution_sin one_pos, ?_, ?_⟩
  · dsimp only
    have heval : Real.sin 1 - Real.sin (1 - 2 / (1 : ℝ)) = 2 * Real.sin 1 := by
      have hneg : (1 - 2 / (1 : ℝ)) = -1 := by norm_num
      rw [hneg, Real.sin_neg]
      ring
    rw [heval]
    linarith
  · dsimp only
    have heval : (2 : ℝ) - 1 / 1 = 1 := by norm_num
    rw [heval]
    exact hsin1.ne'

/-! ### Frequency-domain inviscid transfer function and open-loop spectrum -/

/-- Frequency-domain transfer function `f_o(s) = e^{-sτ}` of a single 1D transport subsystem on
`[0, 1]` with transit delay `τ = 1 / v`. -/
def inviscidSubsystemTransfer (v : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-s * (inviscidDelay v : ℂ))

/-- Defining formula for `inviscidSubsystemTransfer`. -/
theorem inviscidSubsystemTransfer_def (v : ℝ) (s : ℂ) :
    inviscidSubsystemTransfer v s = Complex.exp (-s * (inviscidDelay v : ℂ)) := by
  rfl

@[simp, grind =]
theorem inviscidSubsystemTransfer_zero_right (v : ℝ) : inviscidSubsystemTransfer v 0 = 1 := by
  simp [inviscidSubsystemTransfer_def]

/-- Non-vanishing of `inviscidSubsystemTransfer v s`. -/
theorem inviscidSubsystemTransfer_ne_zero (v : ℝ) (s : ℂ) :
    inviscidSubsystemTransfer v s ≠ 0 :=
  Complex.exp_ne_zero _

/-- Frequency-domain ODE bridge: any differentiable profile `y : ℝ → ℂ` solving the
Laplace-transformed transport equation `s y(x) + v y'(x) = 0` on `ℝ` for `0 < v` satisfies
`y(1) = f_o(s) y(0)`. -/
theorem inviscidSubsystem_ode_bridge {v : ℝ} (hv : 0 < v) {s : ℂ} {y : ℝ → ℂ}
    (hy : Differentiable ℝ y) (hode : ∀ x : ℝ, s * y x + (v : ℂ) * deriv y x = 0) :
    y 1 = inviscidSubsystemTransfer v s * y 0 := by
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  let g : ℝ → ℂ := fun x ↦ Complex.exp (s * (x : ℂ) / (v : ℂ)) * y x
  have hg : ∀ x : ℝ, HasDerivAt g 0 x := fun x ↦ by
    have hlin : HasDerivAt (fun ξ : ℝ ↦ s * (ξ : ℂ) / (v : ℂ)) (s / (v : ℂ)) x := by
      have hcast : HasDerivAt (fun ξ : ℝ ↦ (ξ : ℂ)) 1 x := by
        simpa using (hasDerivAt_id x).ofReal_comp
      have hmul : HasDerivAt (fun ξ : ℝ ↦ (s / (v : ℂ)) * (ξ : ℂ)) ((s / (v : ℂ)) * 1) x :=
        hcast.const_mul (s / (v : ℂ))
      convert hmul using 1
      · ext ξ; ring
      · ring
    have hexp : HasDerivAt (fun ξ : ℝ ↦ Complex.exp (s * (ξ : ℂ) / (v : ℂ)))
        (Complex.exp (s * (x : ℂ) / (v : ℂ)) * (s / (v : ℂ))) x := hlin.cexp
    have hprod := hexp.mul (hy x).hasDerivAt
    have hzero : Complex.exp (s * (x : ℂ) / (v : ℂ)) * (s / (v : ℂ)) * y x +
        Complex.exp (s * (x : ℂ) / (v : ℂ)) * deriv y x = 0 := by
      have hfactor : Complex.exp (s * (x : ℂ) / (v : ℂ)) * (s / (v : ℂ)) * y x +
          Complex.exp (s * (x : ℂ) / (v : ℂ)) * deriv y x =
          (Complex.exp (s * (x : ℂ) / (v : ℂ)) / (v : ℂ)) * (s * y x + (v : ℂ) * deriv y x) := by
        field_simp [hvC]
      rw [hfactor, hode x, mul_zero]
    rwa [hzero] at hprod
  have hconst : g 1 = g 0 :=
    is_const_of_deriv_eq_zero (fun x ↦ (hg x).differentiableAt) (fun x ↦ (hg x).deriv) 1 0
  have hg0 : g 0 = y 0 := by simp [g]
  have hg1 : g 1 = Complex.exp (s / (v : ℂ)) * y 1 := by simp [g]
  rw [hg1, hg0] at hconst
  rw [inviscidSubsystemTransfer_def, inviscidDelay_def, ← hconst]
  rw [Complex.ofReal_div, Complex.ofReal_one, ← mul_assoc, ← Complex.exp_add]
  have hexp_cancel : -s * (1 / (v : ℂ)) + s / (v : ℂ) = 0 := by ring
  rw [hexp_cancel, Complex.exp_zero, one_mul]

/-- Open-loop input-output transfer function `G(s) = f_o(s) / (1 - f_o(s)^2)` of the coupled
inviscid transport system. -/
def inviscidOpenLoopTransfer (v : ℝ) (s : ℂ) : ℂ :=
  inviscidSubsystemTransfer v s / (1 - inviscidSubsystemTransfer v s ^ 2)

/-- Defining formula for `inviscidOpenLoopTransfer`. -/
theorem inviscidOpenLoopTransfer_def (v : ℝ) (s : ℂ) :
    inviscidOpenLoopTransfer v s =
      inviscidSubsystemTransfer v s / (1 - inviscidSubsystemTransfer v s ^ 2) := by
  rfl

/-- Exponential rational representation `G(s) = e^{sτ} / (e^{2sτ} - 1)` of the open-loop transfer
function. -/
theorem inviscidOpenLoopTransfer_eq_exp (v : ℝ) (s : ℂ) :
    inviscidOpenLoopTransfer v s =
      Complex.exp (s * (inviscidDelay v : ℂ)) /
        (Complex.exp (2 * s * (inviscidDelay v : ℂ)) - 1) := by
  rw [inviscidOpenLoopTransfer_def, inviscidSubsystemTransfer_def]
  set z : ℂ := s * (inviscidDelay v : ℂ)
  have hneg : -s * (inviscidDelay v : ℂ) = -z := by ring
  have htwo : 2 * s * (inviscidDelay v : ℂ) = z + z := by ring
  rw [hneg, htwo, Complex.exp_neg, Complex.exp_add]
  set E : ℂ := Complex.exp z
  have hE : E ≠ 0 := Complex.exp_ne_zero z
  have hsq : E * E = E ^ 2 := (sq E).symm
  rw [hsq]
  by_cases hden : E ^ 2 - 1 = 0
  · have hE2 : E ^ 2 = 1 := sub_eq_zero.mp hden
    have hinv : 1 - E⁻¹ ^ 2 = 0 := by rw [inv_pow, hE2, inv_one, sub_self]
    rw [hden, hinv, div_zero, div_zero]
  · field_simp [hE, hden]

/-- Algebraic elimination of the Laplace-transformed open-loop boundary system outside the pole
set `e^{2sτ} - 1 = 0`, yielding `Y(s) = G(s) U(s)`. -/
theorem inviscidOpenLoop_freq_elim {v : ℝ} {s y₁0 y₁1 y₂0 y₂1 uHat yHat : ℂ}
    (hs : Complex.exp (2 * s * (inviscidDelay v : ℂ)) - 1 ≠ 0)
    (hy₁ : y₁1 = inviscidSubsystemTransfer v s * y₁0)
    (hy₂ : y₂1 = inviscidSubsystemTransfer v s * y₂0)
    (hbc₁ : y₁0 = y₂1 + uHat)
    (hbc₂ : y₂0 = y₁1)
    (hY : yHat = y₁1) :
    yHat = inviscidOpenLoopTransfer v s * uHat := by
  have hy₁1_sub : y₁1 - inviscidSubsystemTransfer v s *
      (inviscidSubsystemTransfer v s * y₁1 + uHat) = 0 := by
    rw [← hbc₂, ← hy₂, ← hbc₁, ← hy₁, hbc₂, sub_self]
  have hloop : (1 - inviscidSubsystemTransfer v s ^ 2) * y₁1 =
      inviscidSubsystemTransfer v s * uHat := by
    calc
      (1 - inviscidSubsystemTransfer v s ^ 2) * y₁1 =
          (y₁1 - inviscidSubsystemTransfer v s *
            (inviscidSubsystemTransfer v s * y₁1 + uHat)) +
          inviscidSubsystemTransfer v s * uHat := by ring
      _ = inviscidSubsystemTransfer v s * uHat := by rw [hy₁1_sub, zero_add]
  have hden : 1 - inviscidSubsystemTransfer v s ^ 2 ≠ 0 := by
    rw [inviscidSubsystemTransfer_def]
    intro hzero
    apply hs
    have hsq : Complex.exp (-s * (inviscidDelay v : ℂ)) ^ 2 = 1 :=
      (sub_eq_zero.mp hzero).symm
    have hmul : Complex.exp (2 * s * (inviscidDelay v : ℂ)) *
        Complex.exp (-s * (inviscidDelay v : ℂ)) ^ 2 =
        Complex.exp (2 * s * (inviscidDelay v : ℂ)) * 1 := by
      rw [hsq]
    rw [sq, ← Complex.exp_add, ← Complex.exp_add] at hmul
    have hexp0 : 2 * s * (inviscidDelay v : ℂ) +
        (-s * (inviscidDelay v : ℂ) + -s * (inviscidDelay v : ℂ)) = 0 := by ring
    rw [hexp0, Complex.exp_zero, mul_one] at hmul
    exact sub_eq_zero.mpr hmul.symm
  rw [hY, inviscidOpenLoopTransfer_def, div_mul_eq_mul_div, eq_div_iff hden, mul_comm]
  exact hloop

/-- Open-loop characteristic spectrum `{s ∈ ℂ | e^{2sτ} - 1 = 0}` of the coupled inviscid
transport system. -/
def inviscidOpenLoopSpectrum (v : ℝ) : Set ℂ :=
  {s : ℂ | Complex.exp (2 * s * (inviscidDelay v : ℂ)) - 1 = 0}

/-- Defining equality for `inviscidOpenLoopSpectrum`. -/
theorem inviscidOpenLoopSpectrum_def (v : ℝ) :
    inviscidOpenLoopSpectrum v =
      {s : ℂ | Complex.exp (2 * s * (inviscidDelay v : ℂ)) - 1 = 0} := by rfl

@[simp, grind =]
theorem mem_inviscidOpenLoopSpectrum_iff {v : ℝ} {s : ℂ} :
    s ∈ inviscidOpenLoopSpectrum v ↔
      Complex.exp (2 * s * (inviscidDelay v : ℂ)) - 1 = 0 := by rfl

/-- Complete characterization of the open-loop inviscid spectrum as the imaginary-axis lattice
`i k π / τ` (`k ∈ ℤ`) when `0 < v`. -/
theorem mem_inviscidOpenLoopSpectrum_iff_exists_int {v : ℝ} (hv : 0 < v) {s : ℂ} :
    s ∈ inviscidOpenLoopSpectrum v ↔
      ∃ k : ℤ, s = Complex.I * (k : ℂ) * Real.pi / (inviscidDelay v : ℂ) := by
  have hτ : (inviscidDelay v : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inviscidDelay_ne_zero hv.ne')
  rw [mem_inviscidOpenLoopSpectrum_iff, sub_eq_zero, Complex.exp_eq_one_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · apply eq_div_of_mul_eq hτ
    apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
    calc
      2 * (s * (inviscidDelay v : ℂ)) = 2 * s * (inviscidDelay v : ℂ) := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = 2 * (Complex.I * (k : ℂ) * Real.pi) := by ring
  · rw [hk]
    field_simp [hτ]

/-- Every open-loop inviscid pole lies on the imaginary axis (`Re(s) = 0`) when `0 < v`. -/
theorem re_eq_zero_of_mem_inviscidOpenLoopSpectrum {v : ℝ} (hv : 0 < v) {s : ℂ}
    (hs : s ∈ inviscidOpenLoopSpectrum v) : s.re = 0 := by
  obtain ⟨k, rfl⟩ := (mem_inviscidOpenLoopSpectrum_iff_exists_int hv).mp hs
  have hrewrite : Complex.I * (k : ℂ) * (Real.pi : ℂ) / (inviscidDelay v : ℂ) =
      (((k : ℝ) * Real.pi / inviscidDelay v : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hrewrite]
  simp

/-- The origin `s = 0` belongs to the open-loop inviscid spectrum for any parameter `v`. -/
theorem zero_mem_inviscidOpenLoopSpectrum (v : ℝ) : (0 : ℂ) ∈ inviscidOpenLoopSpectrum v := by
  simp

/-- For `0 < v`, the open-loop inviscid spectrum is infinite. -/
theorem infinite_inviscidOpenLoopSpectrum {v : ℝ} (hv : 0 < v) :
    (inviscidOpenLoopSpectrum v).Infinite := by
  have hτ : (inviscidDelay v : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inviscidDelay_ne_zero hv.ne')
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let φ : ℤ → ℂ := fun k ↦ Complex.I * (k : ℂ) * Real.pi / (inviscidDelay v : ℂ)
  have hinj : Function.Injective φ := fun k₁ k₂ h ↦ by
    have h₁ : Complex.I * (k₁ : ℂ) * Real.pi = Complex.I * (k₂ : ℂ) * Real.pi :=
      (div_left_inj₀ hτ).mp h
    have h₂ : Complex.I * (k₁ : ℂ) = Complex.I * (k₂ : ℂ) := mul_right_cancel₀ hpi h₁
    exact Int.cast_injective (mul_left_cancel₀ Complex.I_ne_zero h₂)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro s ⟨k, rfl⟩
  exact (mem_inviscidOpenLoopSpectrum_iff_exists_int hv).mpr ⟨k, rfl⟩

/-! ### Impossibility of stabilization by static proportional output feedback -/

/-- Closed-loop spectrum `{s ∈ ℂ | e^{2sτ} + 2 k_p e^{sτ} - 1 = 0}` under static proportional
output feedback `U(t) = -2 k_p Y(t)`. -/
def propClosedLoopSpectrum (v kp : ℝ) : Set ℂ :=
  {s : ℂ |
    Complex.exp (2 * s * (inviscidDelay v : ℂ)) +
      2 * (kp : ℂ) * Complex.exp (s * (inviscidDelay v : ℂ)) - 1 = 0}

/-- Defining equality for `propClosedLoopSpectrum`. -/
theorem propClosedLoopSpectrum_def (v kp : ℝ) :
    propClosedLoopSpectrum v kp =
      {s : ℂ |
        Complex.exp (2 * s * (inviscidDelay v : ℂ)) +
          2 * (kp : ℂ) * Complex.exp (s * (inviscidDelay v : ℂ)) - 1 = 0} := by rfl

@[simp, grind =]
theorem mem_propClosedLoopSpectrum_iff {v kp : ℝ} {s : ℂ} :
    s ∈ propClosedLoopSpectrum v kp ↔
      Complex.exp (2 * s * (inviscidDelay v : ℂ)) +
        2 * (kp : ℂ) * Complex.exp (s * (inviscidDelay v : ℂ)) - 1 = 0 := by rfl

@[simp, grind =]
theorem propClosedLoopSpectrum_zero_right (v : ℝ) :
    propClosedLoopSpectrum v 0 = inviscidOpenLoopSpectrum v := by
  ext s; simp

/-- Positive vertical-line spectral abscissa `v log(√(1 + k_p^2) + |k_p|)` under static
proportional output feedback. -/
def propPosAbscissa (v kp : ℝ) : ℝ := v * Real.log (Real.sqrt (1 + kp ^ 2) + |kp|)

/-- Defining formula for `propPosAbscissa`. -/
theorem propPosAbscissa_def (v kp : ℝ) :
    propPosAbscissa v kp = v * Real.log (Real.sqrt (1 + kp ^ 2) + |kp|) := by rfl

/-- Negative vertical-line spectral abscissa `v log(√(1 + k_p^2) - |k_p|)` under static
proportional output feedback. -/
def propNegAbscissa (v kp : ℝ) : ℝ := v * Real.log (Real.sqrt (1 + kp ^ 2) - |kp|)

/-- Defining formula for `propNegAbscissa`. -/
theorem propNegAbscissa_def (v kp : ℝ) :
    propNegAbscissa v kp = v * Real.log (Real.sqrt (1 + kp ^ 2) - |kp|) := by rfl

private lemma sqrt_one_add_sq_ge_one (kp : ℝ) : 1 ≤ Real.sqrt (1 + kp ^ 2) := by
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith

private lemma sqrt_one_add_sq_mul_conj (kp : ℝ) :
    (Real.sqrt (1 + kp ^ 2) + |kp|) * (Real.sqrt (1 + kp ^ 2) - |kp|) = 1 := by
  have hsq : Real.sqrt (1 + kp ^ 2) ^ 2 = 1 + kp ^ 2 := Real.sq_sqrt (by positivity)
  have habs : |kp| ^ 2 = kp ^ 2 := sq_abs kp
  nlinarith

private lemma sqrt_one_add_sq_add_abs_pos (kp : ℝ) : 0 < Real.sqrt (1 + kp ^ 2) + |kp| := by
  linarith [sqrt_one_add_sq_ge_one kp, abs_nonneg kp]

private lemma sqrt_one_add_sq_sub_abs_pos (kp : ℝ) : 0 < Real.sqrt (1 + kp ^ 2) - |kp| := by
  have hmul := sqrt_one_add_sq_mul_conj kp
  have hpos := sqrt_one_add_sq_add_abs_pos kp
  nlinarith

/-- Quadratic factorization of the static proportional characteristic equation into the two real
branches `e^{sτ} = -k_p ± √(1 + k_p^2)`. -/
theorem mem_propClosedLoopSpectrum_iff_exp_eq {v kp : ℝ} {s : ℂ} :
    s ∈ propClosedLoopSpectrum v kp ↔
      Complex.exp (s * (inviscidDelay v : ℂ)) = ((-kp + Real.sqrt (1 + kp ^ 2) : ℝ) : ℂ) ∨
      Complex.exp (s * (inviscidDelay v : ℂ)) = ((-kp - Real.sqrt (1 + kp ^ 2) : ℝ) : ℂ) := by
  rw [mem_propClosedLoopSpectrum_iff]
  set z : ℂ := Complex.exp (s * (inviscidDelay v : ℂ))
  have htwo : 2 * s * (inviscidDelay v : ℂ) =
      s * (inviscidDelay v : ℂ) + s * (inviscidDelay v : ℂ) := by
    ring
  rw [htwo, Complex.exp_add]
  set r₁ : ℝ := -kp + Real.sqrt (1 + kp ^ 2)
  set r₂ : ℝ := -kp - Real.sqrt (1 + kp ^ 2)
  have hprod : r₁ * r₂ = -1 := by
    have hsq : Real.sqrt (1 + kp ^ 2) ^ 2 = 1 + kp ^ 2 := Real.sq_sqrt (by positivity)
    dsimp [r₁, r₂]
    nlinarith
  have hsum : r₁ + r₂ = -2 * kp := by dsimp [r₁, r₂]; ring
  have hfac : z * z + 2 * (kp : ℂ) * z - 1 = (z - (r₁ : ℂ)) * (z - (r₂ : ℂ)) := by
    have hpC : (r₁ : ℂ) * (r₂ : ℂ) = -1 := by exact_mod_cast hprod
    have hsC : (r₁ : ℂ) + (r₂ : ℂ) = -2 * (kp : ℂ) := by exact_mod_cast hsum
    calc
      z * z + 2 * (kp : ℂ) * z - 1 =
          z * z - ((r₁ : ℂ) + (r₂ : ℂ)) * z + (r₁ : ℂ) * (r₂ : ℂ) := by
        rw [hsC, hpC]; ring
      _ = (z - (r₁ : ℂ)) * (z - (r₂ : ℂ)) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Symmetry `propNegAbscissa v kp = -propPosAbscissa v kp` between the two proportional-feedback
vertical pole lines. -/
theorem propNegAbscissa_eq_neg_propPosAbscissa (v kp : ℝ) :
    propNegAbscissa v kp = -propPosAbscissa v kp := by
  rw [propNegAbscissa_def, propPosAbscissa_def]
  have hinv : Real.sqrt (1 + kp ^ 2) - |kp| = (Real.sqrt (1 + kp ^ 2) + |kp|)⁻¹ :=
    eq_inv_of_mul_eq_one_right (sqrt_one_add_sq_mul_conj kp)
  rw [hinv, Real.log_inv]
  ring

/-- Strict positivity of `propPosAbscissa v kp` whenever `0 < v` and `kp ≠ 0`. -/
theorem propPosAbscissa_pos {v kp : ℝ} (hv : 0 < v) (hkp : kp ≠ 0) :
    0 < propPosAbscissa v kp := by
  rw [propPosAbscissa_def]
  apply mul_pos hv
  apply Real.log_pos
  have hge := sqrt_one_add_sq_ge_one kp
  have habs : 0 < |kp| := abs_pos.mpr hkp
  linarith

/-- Nonnegativity of `propPosAbscissa v kp` for all gains `kp : ℝ` when `0 < v`. -/
theorem propPosAbscissa_nonneg {v : ℝ} (hv : 0 < v) (kp : ℝ) :
    0 ≤ propPosAbscissa v kp := by
  rw [propPosAbscissa_def]
  exact mul_nonneg hv.le
    (Real.log_nonneg (by linarith [sqrt_one_add_sq_ge_one kp, abs_nonneg kp]))

/-- Strict negativity of `propNegAbscissa v kp` whenever `0 < v` and `kp ≠ 0`. -/
theorem propNegAbscissa_neg {v kp : ℝ} (hv : 0 < v) (hkp : kp ≠ 0) :
    propNegAbscissa v kp < 0 := by
  rw [propNegAbscissa_eq_neg_propPosAbscissa]
  exact neg_lt_zero.mpr (propPosAbscissa_pos hv hkp)

/-- Every closed-loop pole under static proportional feedback lies on one of the two vertical
lines `Re(s) = propPosAbscissa v kp` or `Re(s) = propNegAbscissa v kp` when `0 < v`. -/
theorem re_of_mem_propClosedLoopSpectrum {v kp : ℝ} (hv : 0 < v) {s : ℂ}
    (hs : s ∈ propClosedLoopSpectrum v kp) :
    s.re = propPosAbscissa v kp ∨ s.re = propNegAbscissa v kp := by
  have hre_exp : (s * (inviscidDelay v : ℂ)).re = s.re / v := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      inviscidDelay_def, mul_one_div]
  rcases mem_propClosedLoopSpectrum_iff_exp_eq.mp hs with hbranch | hbranch
  · have hpos : 0 < -kp + Real.sqrt (1 + kp ^ 2) := by
      linarith [le_abs_self kp, sqrt_one_add_sq_sub_abs_pos kp]
    have hnorm := congrArg (‖·‖) hbranch
    rw [Complex.norm_exp, hre_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos] at hnorm
    have hlog := congrArg Real.log hnorm
    rw [Real.log_exp] at hlog
    have hsre : s.re = v * Real.log (-kp + Real.sqrt (1 + kp ^ 2)) := by
      have hvne := hv.ne'
      field_simp [hvne] at hlog
      linarith
    rcases le_or_gt 0 kp with hkp | hkp
    · right
      rw [hsre, propNegAbscissa_def, abs_of_nonneg hkp]
      ring_nf
    · left
      rw [hsre, propPosAbscissa_def, abs_of_neg hkp]
      ring_nf
  · have hneg : -kp - Real.sqrt (1 + kp ^ 2) < 0 := by
      linarith [neg_le_abs kp, sqrt_one_add_sq_sub_abs_pos kp]
    have hnorm := congrArg (‖·‖) hbranch
    rw [Complex.norm_exp, hre_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg hneg] at hnorm
    have hlog := congrArg Real.log hnorm
    rw [Real.log_exp] at hlog
    have hsre : s.re = v * Real.log (Real.sqrt (1 + kp ^ 2) + kp) := by
      have hvne := hv.ne'
      have harg : -(-kp - Real.sqrt (1 + kp ^ 2)) = Real.sqrt (1 + kp ^ 2) + kp := by ring
      rw [harg] at hlog
      field_simp [hvne] at hlog
      linarith
    rcases le_or_gt 0 kp with hkp | hkp
    · left
      rw [hsre, propPosAbscissa_def, abs_of_nonneg hkp]
    · right
      rw [hsre, propNegAbscissa_def, abs_of_neg hkp]
      ring_nf

/-- Helper constructing infinitely many roots of `e^{sτ} = r` on `Re(s) = v log r` for `r > 0`. -/
private lemma infinite_exp_eq_pos {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    {s : ℂ | Complex.exp (s * (inviscidDelay v : ℂ)) = (r : ℂ) ∧
      s.re = v * Real.log r}.Infinite := by
  let φ : ℤ → ℂ := fun k ↦
    ((v * Real.log r : ℝ) : ℂ) + Complex.I * (2 * (k : ℂ) * Real.pi * (v : ℂ))
  have hinj : Function.Injective φ := fun k₁ k₂ h ↦ by
    have him := congrArg Complex.im h
    have hφim : ∀ m : ℤ, (φ m).im = 2 * (m : ℝ) * Real.pi * v := fun m ↦ by
      have hm : φ m = ((v * Real.log r : ℝ) : ℂ) +
          (((2 * (m : ℝ) * Real.pi * v : ℝ) : ℂ) * Complex.I) := by
        simp only [φ]; push_cast; ring
      rw [hm]; simp
    rw [hφim k₁, hφim k₂] at him
    have h₁ := mul_right_cancel₀ hv.ne' him
    have h₂ := mul_right_cancel₀ Real.pi_ne_zero h₁
    have hkR : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
    exact_mod_cast hkR
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro s ⟨k, rfl⟩
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  refine ⟨?_, ?_⟩
  · have harg : φ k * (inviscidDelay v : ℂ) =
        (Real.log r : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [φ, inviscidDelay_def, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul]
      field_simp [hvC]
    rw [harg, Complex.exp_add, (Complex.exp_eq_one_iff.mpr ⟨k, rfl⟩), mul_one,
      ← Complex.ofReal_exp, Real.exp_log hr]
  · have hφ : φ k = ((v * Real.log r : ℝ) : ℂ) +
        (((2 * (k : ℝ) * Real.pi * v : ℝ) : ℂ) * Complex.I) := by
      simp only [φ]; push_cast; ring
    rw [hφ]; simp

/-- Helper constructing infinitely many roots of `e^{sτ} = -r` on `Re(s) = v log r` (`r > 0`). -/
private lemma infinite_exp_eq_neg {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    {s : ℂ | Complex.exp (s * (inviscidDelay v : ℂ)) = ((-r : ℝ) : ℂ) ∧
      s.re = v * Real.log r}.Infinite := by
  let φ : ℤ → ℂ := fun k ↦
    ((v * Real.log r : ℝ) : ℂ) + Complex.I * ((2 * (k : ℂ) + 1) * Real.pi * (v : ℂ))
  have hinj : Function.Injective φ := fun k₁ k₂ h ↦ by
    have him := congrArg Complex.im h
    have hφim : ∀ m : ℤ, (φ m).im = (2 * (m : ℝ) + 1) * Real.pi * v := fun m ↦ by
      have hm : φ m = ((v * Real.log r : ℝ) : ℂ) +
          ((((2 * (m : ℝ) + 1) * Real.pi * v : ℝ) : ℂ) * Complex.I) := by
        simp only [φ]; push_cast; ring
      rw [hm]; simp
    rw [hφim k₁, hφim k₂] at him
    have h₁ := mul_right_cancel₀ hv.ne' him
    have h₂ := mul_right_cancel₀ Real.pi_ne_zero h₁
    have hkR : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
    exact_mod_cast hkR
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro s ⟨k, rfl⟩
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  refine ⟨?_, ?_⟩
  · have harg : φ k * (inviscidDelay v : ℂ) =
        (Real.log r : ℂ) + Real.pi * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [φ, inviscidDelay_def, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul]
      field_simp [hvC]
      ring
    rw [harg, Complex.exp_add, (Complex.exp_eq_one_iff.mpr ⟨k, rfl⟩), mul_one,
      Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hr]
    push_cast
    ring
  · have hφ : φ k = ((v * Real.log r : ℝ) : ℂ) +
        ((((2 * (k : ℝ) + 1) * Real.pi * v : ℝ) : ℂ) * Complex.I) := by
      simp only [φ]; push_cast; ring
    rw [hφ]; simp

/-- Infinitely many proportional closed-loop poles lie on the vertical line
`Re(s) = propPosAbscissa v kp` when `0 < v`. -/
theorem infinite_propClosedLoopSpectrum_posAbscissa {v : ℝ} (hv : 0 < v) (kp : ℝ) :
    {s ∈ propClosedLoopSpectrum v kp | s.re = propPosAbscissa v kp}.Infinite := by
  have hr : 0 < Real.sqrt (1 + kp ^ 2) + |kp| := sqrt_one_add_sq_add_abs_pos kp
  rcases le_or_gt 0 kp with hkp | hkp
  · refine (infinite_exp_eq_neg hv hr).mono ?_
    rintro s ⟨hexp, hre⟩
    refine ⟨mem_propClosedLoopSpectrum_iff_exp_eq.mpr (Or.inr ?_), ?_⟩
    · rw [hexp, abs_of_nonneg hkp]; push_cast; ring
    · rw [hre, propPosAbscissa_def]
  · refine (infinite_exp_eq_pos hv hr).mono ?_
    rintro s ⟨hexp, hre⟩
    refine ⟨mem_propClosedLoopSpectrum_iff_exp_eq.mpr (Or.inl ?_), ?_⟩
    · rw [hexp, abs_of_neg hkp]; push_cast; ring
    · rw [hre, propPosAbscissa_def]

/-- Infinitely many proportional closed-loop poles lie on the vertical line
`Re(s) = propNegAbscissa v kp` when `0 < v`. -/
theorem infinite_propClosedLoopSpectrum_negAbscissa {v : ℝ} (hv : 0 < v) (kp : ℝ) :
    {s ∈ propClosedLoopSpectrum v kp | s.re = propNegAbscissa v kp}.Infinite := by
  have hr : 0 < Real.sqrt (1 + kp ^ 2) - |kp| := sqrt_one_add_sq_sub_abs_pos kp
  rcases le_or_gt 0 kp with hkp | hkp
  · refine (infinite_exp_eq_pos hv hr).mono ?_
    rintro s ⟨hexp, hre⟩
    refine ⟨mem_propClosedLoopSpectrum_iff_exp_eq.mpr (Or.inl ?_), ?_⟩
    · rw [hexp, abs_of_nonneg hkp]; push_cast; ring
    · rw [hre, propNegAbscissa_def]
  · refine (infinite_exp_eq_neg hv hr).mono ?_
    rintro s ⟨hexp, hre⟩
    refine ⟨mem_propClosedLoopSpectrum_iff_exp_eq.mpr (Or.inr ?_), ?_⟩
    · rw [hexp, abs_of_neg hkp]; push_cast; ring
    · rw [hre, propNegAbscissa_def]

/-- For `0 < v` and every static proportional gain `kp : ℝ` (including `kp = 0`), the closed-loop
spectrum contains at least one pole in the closed right half-plane `0 ≤ Re(s)`. -/
theorem exists_nonneg_re_propClosedLoopSpectrum {v : ℝ} (hv : 0 < v) (kp : ℝ) :
    ∃ s ∈ propClosedLoopSpectrum v kp, 0 ≤ s.re := by
  obtain ⟨s, hs, hre⟩ := (infinite_propClosedLoopSpectrum_posAbscissa hv kp).nonempty
  exact ⟨s, hs, hre ▸ propPosAbscissa_nonneg hv kp⟩

/-- For `0 < v` and any nonzero static proportional gain `kp ≠ 0`, the closed-loop spectrum
contains a strictly unstable pole with `0 < Re(s)`. -/
theorem exists_pos_re_propClosedLoopSpectrum {v kp : ℝ} (hv : 0 < v) (hkp : kp ≠ 0) :
    ∃ s ∈ propClosedLoopSpectrum v kp, 0 < s.re := by
  obtain ⟨s, hs, hre⟩ := (infinite_propClosedLoopSpectrum_posAbscissa hv kp).nonempty
  exact ⟨s, hs, hre ▸ propPosAbscissa_pos hv hkp⟩

/-! ### Dynamic delayed output feedback and deadbeat finite-time extinction -/

/-- Time-domain solution predicate for the closed-loop inviscid system consisting of the two
plant transport equations `y₁, y₂` coupled with the dynamic delay-realization transport state
`yHat₂` under boundary gains `(k₁, k₂)`. -/
def IsClosedLoopInviscidSolution (v k₁ k₂ : ℝ) (y₁ y₂ yHat₂ : ℝ → ℝ → ℝ) : Prop :=
  0 < v ∧
  SatisfiesTransportPDE v y₁ ∧
  SatisfiesTransportPDE v y₂ ∧
  SatisfiesTransportPDE v yHat₂ ∧
  (∀ t : ℝ, y₁ t 0 = -2 * k₁ * y₁ t 1 + y₂ t 1 - k₂ * yHat₂ t 1) ∧
  (∀ t : ℝ, y₂ t 0 = y₁ t 1) ∧
  (∀ t : ℝ, yHat₂ t 0 = y₁ t 1)

/-- Defining equality for `IsClosedLoopInviscidSolution`. -/
theorem isClosedLoopInviscidSolution_def (v k₁ k₂ : ℝ) (y₁ y₂ yHat₂ : ℝ → ℝ → ℝ) :
    IsClosedLoopInviscidSolution v k₁ k₂ y₁ y₂ yHat₂ =
      (0 < v ∧
        SatisfiesTransportPDE v y₁ ∧
        SatisfiesTransportPDE v y₂ ∧
        SatisfiesTransportPDE v yHat₂ ∧
        (∀ t : ℝ, y₁ t 0 = -2 * k₁ * y₁ t 1 + y₂ t 1 - k₂ * yHat₂ t 1) ∧
        (∀ t : ℝ, y₂ t 0 = y₁ t 1) ∧
        (∀ t : ℝ, yHat₂ t 0 = y₁ t 1)) := by
  rfl

/-- Unfolding equivalence for `IsClosedLoopInviscidSolution`. -/
@[grind =]
theorem isClosedLoopInviscidSolution_iff {v k₁ k₂ : ℝ} {y₁ y₂ yHat₂ : ℝ → ℝ → ℝ} :
    IsClosedLoopInviscidSolution v k₁ k₂ y₁ y₂ yHat₂ ↔
      0 < v ∧
      SatisfiesTransportPDE v y₁ ∧
      SatisfiesTransportPDE v y₂ ∧
      SatisfiesTransportPDE v yHat₂ ∧
      (∀ t : ℝ, y₁ t 0 = -2 * k₁ * y₁ t 1 + y₂ t 1 - k₂ * yHat₂ t 1) ∧
      (∀ t : ℝ, y₂ t 0 = y₁ t 1) ∧
      (∀ t : ℝ, yHat₂ t 0 = y₁ t 1) := by
  rfl

/-- Every closed-loop inviscid solution projects to an open-loop solution driven by the boundary
control law `U(t) = -2 k₁ y₁(t, 1) - k₂ yHat₂(t, 1)`. -/
theorem IsClosedLoopInviscidSolution.isOpenLoopInviscidSolution
    {v k₁ k₂ : ℝ} {y₁ y₂ yHat₂ : ℝ → ℝ → ℝ}
    (h : IsClosedLoopInviscidSolution v k₁ k₂ y₁ y₂ yHat₂) :
    IsOpenLoopInviscidSolution v
      (fun t ↦ -2 * k₁ * y₁ t 1 - k₂ * yHat₂ t 1)
      (fun t ↦ y₁ t 1) y₁ y₂ := by
  rcases h with ⟨hv, hy₁, hy₂, _, hbc₁, hbc₂, _⟩
  refine ⟨hv, hy₁, hy₂, fun t ↦ ?_, hbc₂, fun _ ↦ rfl⟩
  rw [hbc₁ t]
  ring

/-- Every closed-loop inviscid PDE solution satisfies the homogeneous second-order
delay-difference equation `Y(t) + 2 k₁ Y(t - τ) + (k₂ - 1) Y(t - 2τ) = 0` for
`Y(t) = y₁(t, 1)`. -/
theorem closedLoopInviscid_delay_diff {v k₁ k₂ : ℝ} {y₁ y₂ yHat₂ : ℝ → ℝ → ℝ}
    (h : IsClosedLoopInviscidSolution v k₁ k₂ y₁ y₂ yHat₂) (t : ℝ) :
    y₁ t 1 + 2 * k₁ * y₁ (t - inviscidDelay v) 1 +
      (k₂ - 1) * y₁ (t - 2 * inviscidDelay v) 1 = 0 := by
  have hop := openLoopInviscid_delay_diff h.isOpenLoopInviscidSolution t
  rcases h with ⟨hv, _, _, hyHat₂, _, _, hbc₃⟩
  have hshift : yHat₂ (t - inviscidDelay v) 1 = y₁ (t - 2 * inviscidDelay v) 1 := by
    have h₁ := hyHat₂.eval_one_eq_boundary_shift hv (t - inviscidDelay v)
    rw [← inviscidDelay_def] at h₁
    have h₂ : t - inviscidDelay v - inviscidDelay v = t - 2 * inviscidDelay v := by ring
    rw [h₂, hbc₃] at h₁
    exact h₁
  rw [hshift] at hop
  linarith

/-- Non-degenerate smooth exponential-mode inhabitation of `IsClosedLoopInviscidSolution` for any
positive transport velocity `0 < v` at stabilizing gains `(k₁, k₂) = (0, 3 / 4)`:
`y₁(t, x) = 2^{-(v t - x)}` and `y₂(t, x) = yHat₂(t, x) = 2^{-(v t - x - 1)}` satisfy all three
transport PDEs and closed-loop boundary conditions with `y₁ 0 0 = 1 ≠ 0`. -/
theorem exists_nondegenerate_closedLoopInviscidSolution {v : ℝ} (hv : 0 < v) :
    ∃ y₁ y₂ yHat₂ : ℝ → ℝ → ℝ,
      IsClosedLoopInviscidSolution v 0 (3 / 4) y₁ y₂ yHat₂ ∧ y₁ 0 0 ≠ 0 := by
  let φ : ℝ → ℝ := fun u ↦ Real.exp (-Real.log 2 * v * u)
  have hφ : Differentiable ℝ φ :=
    Real.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)
  have hφ_shift : Differentiable ℝ (fun u ↦ φ (u - 1 / v)) :=
    hφ.comp (differentiable_id.sub_const (1 / v))
  let y₁ : ℝ → ℝ → ℝ := fun t x ↦ φ (t - x / v)
  let y₂ : ℝ → ℝ → ℝ := fun t x ↦ φ ((t - x / v) - 1 / v)
  have hy₁ : SatisfiesTransportPDE v y₁ := satisfiesTransportPDE_travelingWave hv.ne' hφ
  have hy₂ : SatisfiesTransportPDE v y₂ := satisfiesTransportPDE_travelingWave hv.ne' hφ_shift
  have hbc : ∀ t : ℝ, φ t = 1 / 4 * φ (t - 2 / v) := fun t ↦ by
    have harg : -Real.log 2 * v * (t - 2 / v) = -Real.log 2 * v * t + Real.log ((2 : ℝ) ^ 2) := by
      rw [Real.log_pow, Nat.cast_ofNat]
      field_simp [hv.ne']
      ring
    simp only [φ, harg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 2)]
    ring
  refine ⟨y₁, y₂, y₂, ⟨hv, hy₁, hy₂, hy₂, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩, ?_⟩
  · have h2 : (t - 1 / v) - 1 / v = t - 2 / v := by ring
    simp only [y₁, y₂, zero_div, sub_zero, mul_zero, zero_mul, h2]
    linarith [hbc t]
  · simp [y₁, y₂]
  · simp [y₁, y₂]
  · simp [y₁, φ]

/-- Causal forward-time `[0, ∞) × [0, 1]` solution predicate for the closed-loop inviscid
transport system starting from arbitrary differentiable initial profiles at `t = 0`. -/
def IsCausalClosedLoopInviscidSolution (v k₁ k₂ : ℝ) (y₁ y₂ yHat₂ : ℝ → ℝ → ℝ) : Prop :=
  0 < v ∧
  (∀ t x : ℝ, 0 ≤ t → x ∈ Icc 0 1 →
    DifferentiableAt ℝ (Function.uncurry y₁) (t, x) ∧
    partialT y₁ t x + v * partialX y₁ t x = 0) ∧
  (∀ t x : ℝ, 0 ≤ t → x ∈ Icc 0 1 →
    DifferentiableAt ℝ (Function.uncurry y₂) (t, x) ∧
    partialT y₂ t x + v * partialX y₂ t x = 0) ∧
  (∀ t x : ℝ, 0 ≤ t → x ∈ Icc 0 1 →
    DifferentiableAt ℝ (Function.uncurry yHat₂) (t, x) ∧
    partialT yHat₂ t x + v * partialX yHat₂ t x = 0) ∧
  (∀ t : ℝ, 0 ≤ t → y₁ t 0 = -2 * k₁ * y₁ t 1 + y₂ t 1 - k₂ * yHat₂ t 1) ∧
  (∀ t : ℝ, 0 ≤ t → y₂ t 0 = y₁ t 1) ∧
  (∀ t : ℝ, 0 ≤ t → yHat₂ t 0 = y₁ t 1)

/-- Defining equality for `IsCausalClosedLoopInviscidSolution`. -/
theorem isCausalClosedLoopInviscidSolution_def (v k₁ k₂ : ℝ) (y₁ y₂ yHat₂ : ℝ → ℝ → ℝ) :
    IsCausalClosedLoopInviscidSolution v k₁ k₂ y₁ y₂ yHat₂ =
      (0 < v ∧
        (∀ t x : ℝ, 0 ≤ t → x ∈ Icc 0 1 →
          DifferentiableAt ℝ (Function.uncurry y₁) (t, x) ∧
          partialT y₁ t x + v * partialX y₁ t x = 0) ∧
        (∀ t x : ℝ, 0 ≤ t → x ∈ Icc 0 1 →
          DifferentiableAt ℝ (Function.uncurry y₂) (t, x) ∧
          partialT y₂ t x + v * partialX y₂ t x = 0) ∧
        (∀ t x : ℝ, 0 ≤ t → x ∈ Icc 0 1 →
          DifferentiableAt ℝ (Function.uncurry yHat₂) (t, x) ∧
          partialT yHat₂ t x + v * partialX yHat₂ t x = 0) ∧
        (∀ t : ℝ, 0 ≤ t → y₁ t 0 = -2 * k₁ * y₁ t 1 + y₂ t 1 - k₂ * yHat₂ t 1) ∧
        (∀ t : ℝ, 0 ≤ t → y₂ t 0 = y₁ t 1) ∧
        (∀ t : ℝ, 0 ≤ t → yHat₂ t 0 = y₁ t 1)) := by
  rfl

/-- Every global `IsClosedLoopInviscidSolution` is a causal `[0, ∞) × [0, 1]` closed-loop
solution. -/
theorem IsClosedLoopInviscidSolution.isCausalClosedLoopInviscidSolution
    {v k₁ k₂ : ℝ} {y₁ y₂ yHat₂ : ℝ → ℝ → ℝ}
    (h : IsClosedLoopInviscidSolution v k₁ k₂ y₁ y₂ yHat₂) :
    IsCausalClosedLoopInviscidSolution v k₁ k₂ y₁ y₂ yHat₂ := by
  rcases h with ⟨hv, hy₁, hy₂, hy₃, hbc₁, hbc₂, hbc₃⟩
  exact ⟨hv,
    fun t x _ _ ↦ ⟨hy₁.1 (t, x), hy₁.2 t x⟩,
    fun t x _ _ ↦ ⟨hy₂.1 (t, x), hy₂.2 t x⟩,
    fun t x _ _ ↦ ⟨hy₃.1 (t, x), hy₃.2 t x⟩,
    fun t _ ↦ hbc₁ t, fun t _ ↦ hbc₂ t, fun t _ ↦ hbc₃ t⟩

/-- Boundary-shift formula `y(t, x) = y(t - x / v, 0)` on `[0, ∞) × [0, 1]` whenever
`x / v ≤ t`. -/
private lemma causal_eval_eq_boundary_shift {v : ℝ} (hv : 0 < v) {y : ℝ → ℝ → ℝ}
    (hy : ∀ t x : ℝ, 0 ≤ t → x ∈ Icc 0 1 →
      DifferentiableAt ℝ (Function.uncurry y) (t, x) ∧
      partialT y t x + v * partialX y t x = 0)
    {t x : ℝ} (hx : x ∈ Icc 0 1) (ht : x / v ≤ t) :
    y t x = y (t - x / v) 0 := by
  have hS : 0 ≤ x / v := div_nonneg hx.1 hv.le
  have hseg := char_segment_const (v := v) (y := y) (t := t - x / v) (x := 0) hS
    fun r hr ↦ by
      have ht' : 0 ≤ t - x / v + r := by linarith [hr.1]
      have hx_lo : 0 ≤ 0 + v * r := by positivity [hr.1]
      have hx_hi : 0 + v * r ≤ 1 := by
        have hmul : v * r ≤ v * (x / v) := mul_le_mul_of_nonneg_left hr.2 hv.le
        rw [mul_div_cancel₀ _ hv.ne'] at hmul
        linarith [hx.2]
      exact hy (t - x / v + r) (0 + v * r) ht' ⟨hx_lo, hx_hi⟩
  have hx_eq : 0 + v * (x / v) = x := by rw [zero_add, mul_div_cancel₀ _ hv.ne']
  rw [sub_add_cancel, hx_eq] at hseg
  exact hseg

/-- Deadbeat finite-time extinction (stage 1): under `(k₁, k₂) = (0, 1)`, the actuated inlet
trace `y₁(t, 0)` vanishes identically for `t ≥ τ`. -/
theorem causalDeadbeat_y₁_zero_eq_zero {v : ℝ} {y₁ y₂ yHat₂ : ℝ → ℝ → ℝ}
    (h : IsCausalClosedLoopInviscidSolution v 0 1 y₁ y₂ yHat₂) {t : ℝ}
    (ht : inviscidDelay v ≤ t) :
    y₁ t 0 = 0 := by
  rcases h with ⟨hv, _, hy₂, hy₃, hbc₁, hbc₂, hbc₃⟩
  have hτ : 0 < inviscidDelay v := inviscidDelay_pos hv
  have ht0 : 0 ≤ t := le_trans hτ.le ht
  have ht_sub : 0 ≤ t - inviscidDelay v := sub_nonneg.mpr ht
  have hone : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hy₂_1 : y₂ t 1 = y₂ (t - inviscidDelay v) 0 :=
    causal_eval_eq_boundary_shift hv hy₂ hone (by rwa [← inviscidDelay_def])
  have hy₃_1 : yHat₂ t 1 = yHat₂ (t - inviscidDelay v) 0 :=
    causal_eval_eq_boundary_shift hv hy₃ hone (by rwa [← inviscidDelay_def])
  have hbc := hbc₁ t ht0
  rw [hy₂_1, hy₃_1, hbc₂ (t - inviscidDelay v) ht_sub, hbc₃ (t - inviscidDelay v) ht_sub] at hbc
  linarith

/-- Deadbeat finite-time extinction (stage 2): under `(k₁, k₂) = (0, 1)`, the state `y₁(t, x)`
vanishes on the entire spatial domain `x ∈ [0, 1]` for all `t ≥ 2τ`. -/
theorem causalDeadbeat_y₁_eq_zero {v : ℝ} {y₁ y₂ yHat₂ : ℝ → ℝ → ℝ}
    (h : IsCausalClosedLoopInviscidSolution v 0 1 y₁ y₂ yHat₂) {t x : ℝ}
    (ht : 2 * inviscidDelay v ≤ t) (hx : x ∈ Icc 0 1) :
    y₁ t x = 0 := by
  have hv : 0 < v := h.1
  have hτ : 0 < inviscidDelay v := inviscidDelay_pos hv
  have hxv : x / v ≤ inviscidDelay v := by
    rw [inviscidDelay_def]
    exact div_le_div_of_nonneg_right hx.2 hv.le
  have hshift := causal_eval_eq_boundary_shift (t := t) hv h.2.1 hx (by linarith)
  rw [hshift]
  exact causalDeadbeat_y₁_zero_eq_zero h (by linarith)

/-- Deadbeat finite-time extinction (stage 3): under `(k₁, k₂) = (0, 1)`, both `y₂(t, x)` and
`yHat₂(t, x)` vanish on the entire spatial domain `x ∈ [0, 1]` for all `t ≥ 3τ`. -/
theorem causalDeadbeat_y₂_and_yHat₂_eq_zero {v : ℝ} {y₁ y₂ yHat₂ : ℝ → ℝ → ℝ}
    (h : IsCausalClosedLoopInviscidSolution v 0 1 y₁ y₂ yHat₂) {t x : ℝ}
    (ht : 3 * inviscidDelay v ≤ t) (hx : x ∈ Icc 0 1) :
    y₂ t x = 0 ∧ yHat₂ t x = 0 := by
  have hv : 0 < v := h.1
  have hτ : 0 < inviscidDelay v := inviscidDelay_pos hv
  have hxv : x / v ≤ inviscidDelay v := by
    rw [inviscidDelay_def]
    exact div_le_div_of_nonneg_right hx.2 hv.le
  have ht_sub2 : 2 * inviscidDelay v ≤ t - x / v := by linarith
  have ht_sub0 : 0 ≤ t - x / v := by linarith
  have hy₁_end : y₁ (t - x / v) 1 = 0 :=
    causalDeadbeat_y₁_eq_zero h ht_sub2 ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_⟩
  · rw [causal_eval_eq_boundary_shift (t := t) hv h.2.2.1 hx (by linarith),
      h.2.2.2.2.2.1 (t - x / v) ht_sub0, hy₁_end]
  · rw [causal_eval_eq_boundary_shift (t := t) hv h.2.2.2.1 hx (by linarith),
      h.2.2.2.2.2.2 (t - x / v) ht_sub0, hy₁_end]

/-- Smooth cubic cutoff `u ↦ (min u 0)^3`, differentiable everywhere on `ℝ` with derivative
`3 (min u 0)^2`, used to construct non-degenerate causal deadbeat trajectories. -/
private def negCubicCutoff (u : ℝ) : ℝ := min u 0 ^ 3

private lemma differentiable_negCubicCutoff : Differentiable ℝ negCubicCutoff := fun u ↦ by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have heq : negCubicCutoff =ᶠ[nhds u] fun s ↦ s ^ 3 := by
      filter_upwards [gt_mem_nhds hu] with s hs
      simp [negCubicCutoff, min_eq_left hs.le]
    exact (differentiableAt_id.pow 3).congr_of_eventuallyEq heq
  · refine HasDerivAt.differentiableAt (f' := (0 : ℝ)) ?_
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (Real.sqrt_pos.mpr hε)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hmin : |min h 0| ≤ |h| := by
      rcases le_or_gt h 0 with hle | hgt
      · simp [min_eq_left hle]
      · simp [min_eq_right hgt.le]
    have hsq : |h| ^ 2 ≤ ε := by
      have hlt := sq_lt_sq.mpr (by rwa [abs_of_pos (Real.sqrt_pos.mpr hε)] : |h| < |Real.sqrt ε|)
      rw [Real.sq_sqrt hε.le] at hlt
      rw [sq_abs]
      exact hlt.le
    have hpow : |min h 0| ^ 3 ≤ ε * |h| :=
      calc
        |min h 0| ^ 3 ≤ |h| ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hmin 3
        _ = |h| ^ 2 * |h| := by ring
        _ ≤ ε * |h| := mul_le_mul_of_nonneg_right hsq (abs_nonneg h)
    simpa [negCubicCutoff, Real.norm_eq_abs, abs_pow] using hpow
  · have heq : negCubicCutoff =ᶠ[nhds u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [lt_mem_nhds hu] with s hs
      simp [negCubicCutoff, min_eq_right hs.le]
    exact (differentiableAt_const 0).congr_of_eventuallyEq heq

/-- Non-degenerate smooth inhabitation and sharpness of the `3τ` extinction bound for
`IsCausalClosedLoopInviscidSolution v 0 1`: for every `0 < v`, there exist smooth solutions that
are strictly nonzero at `t = 0` and remain nonzero on `[τ, 3τ)` before vanishing at `3τ`. -/
theorem exists_nondegenerate_causalDeadbeat {v : ℝ} (hv : 0 < v) :
    ∃ y₁ y₂ yHat₂ : ℝ → ℝ → ℝ,
      IsCausalClosedLoopInviscidSolution v 0 1 y₁ y₂ yHat₂ ∧
      y₁ 0 0 ≠ 0 ∧
      ∀ t ∈ Ico (inviscidDelay v) (3 * inviscidDelay v), y₂ t 1 ≠ 0 := by
  let τ := inviscidDelay v
  have hτ : 0 < τ := inviscidDelay_pos hv
  let f₁ : ℝ → ℝ := fun u ↦ negCubicCutoff (u - τ)
  let f₂ : ℝ → ℝ := fun u ↦ f₁ (u - τ) + negCubicCutoff u
  let f₃ : ℝ → ℝ := fun u ↦ f₁ (u - τ)
  have hf₁ : Differentiable ℝ f₁ :=
    differentiable_negCubicCutoff.comp (differentiable_id.sub_const τ)
  have hf₃ : Differentiable ℝ f₃ := hf₁.comp (differentiable_id.sub_const τ)
  have hf₂ : Differentiable ℝ f₂ := hf₃.add differentiable_negCubicCutoff
  have hy₁ : SatisfiesTransportPDE v (fun t x ↦ f₁ (t - x / v)) :=
    satisfiesTransportPDE_travelingWave hv.ne' hf₁
  have hy₂ : SatisfiesTransportPDE v (fun t x ↦ f₂ (t - x / v)) :=
    satisfiesTransportPDE_travelingWave hv.ne' hf₂
  have hy₃ : SatisfiesTransportPDE v (fun t x ↦ f₃ (t - x / v)) :=
    satisfiesTransportPDE_travelingWave hv.ne' hf₃
  refine ⟨fun t x ↦ f₁ (t - x / v), fun t x ↦ f₂ (t - x / v), fun t x ↦ f₃ (t - x / v),
    ⟨hv,
      fun t x _ _ ↦ ⟨hy₁.1 (t, x), hy₁.2 t x⟩,
      fun t x _ _ ↦ ⟨hy₂.1 (t, x), hy₂.2 t x⟩,
      fun t x _ _ ↦ ⟨hy₃.1 (t, x), hy₃.2 t x⟩,
      fun t _ ↦ ?_, fun t ht ↦ ?_, fun t _ ↦ ?_⟩,
    ?_, fun t ht ↦ ?_⟩
  · simp only [f₁, f₂, f₃, τ, inviscidDelay_def, one_div, zero_div, sub_zero]; ring
  · have hcut : negCubicCutoff t = 0 := by simp [negCubicCutoff, min_eq_right ht]
    simp only [f₂, zero_div, sub_zero, hcut, add_zero, inviscidDelay_def, τ, one_div]
  · simp [f₃, τ, inviscidDelay_def]
  · have hneg : (0 : ℝ) - 0 / v - τ < 0 := by rw [zero_div, sub_zero]; linarith
    simp only [f₁, negCubicCutoff, min_eq_left hneg.le]
    exact pow_ne_zero 3 hneg.ne
  · have hge : 0 ≤ t - 1 / v := by
      have h1 : 1 / v ≤ t := by simpa [inviscidDelay_def] using ht.1
      linarith
    have hcut1 : negCubicCutoff (t - 1 / v) = 0 := by
      rw [negCubicCutoff, min_eq_right hge]; norm_num
    have hlt3 : t - 1 / v - τ - τ < 0 := by
      have h3 : t < 3 * (1 / v) := by simpa [inviscidDelay_def] using ht.2
      change t - 1 / v - inviscidDelay v - inviscidDelay v < 0
      rw [inviscidDelay_def]; linarith
    change f₁ (t - 1 / v - τ) + negCubicCutoff (t - 1 / v) ≠ 0
    rw [hcut1, add_zero]
    change min (t - 1 / v - τ - τ) 0 ^ 3 ≠ 0
    rw [min_eq_left hlt3.le]
    exact pow_ne_zero 3 hlt3.ne

/-- Characteristic discrete-time polynomial `P(w) = w^2 + 2 k₁ w + (k₂ - 1)` governing the
dynamic delayed output feedback controller `U(t) = -2 k₁ Y(t) - k₂ Y(t - τ)`. -/
def inviscidControlPoly (k₁ k₂ : ℝ) : Polynomial ℂ :=
  Polynomial.X ^ 2 + Polynomial.C (2 * (k₁ : ℂ)) * Polynomial.X +
    Polynomial.C ((k₂ - 1 : ℝ) : ℂ)

/-- Defining formula for `inviscidControlPoly`. -/
theorem inviscidControlPoly_def (k₁ k₂ : ℝ) :
    inviscidControlPoly k₁ k₂ =
      Polynomial.X ^ 2 + Polynomial.C (2 * (k₁ : ℂ)) * Polynomial.X +
        Polynomial.C ((k₂ - 1 : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem eval_inviscidControlPoly (k₁ k₂ : ℝ) (w : ℂ) :
    (inviscidControlPoly k₁ k₂).eval w = w ^ 2 + 2 * (k₁ : ℂ) * w + ((k₂ - 1 : ℝ) : ℂ) := by
  simp [inviscidControlPoly_def]

@[simp, grind =]
theorem inviscidControlPoly_deadbeat : inviscidControlPoly 0 1 = Polynomial.X ^ 2 := by
  simp [inviscidControlPoly_def]

/-- `inviscidControlPoly k₁ k₂` is monic of degree `2`, hence nonzero. -/
theorem inviscidControlPoly_ne_zero (k₁ k₂ : ℝ) : inviscidControlPoly k₁ k₂ ≠ 0 := by
  intro h
  have h0 := congrArg (fun p ↦ p.eval 0) h
  have h1 := congrArg (fun p ↦ p.eval 1) h
  have hm1 := congrArg (fun p ↦ p.eval (-1)) h
  simp only [eval_inviscidControlPoly, Polynomial.eval_zero] at h0 h1 hm1
  have hsum : (((1 : ℂ) ^ 2 + 2 * (k₁ : ℂ) * 1 + ((k₂ - 1 : ℝ) : ℂ)) +
      ((-1 : ℂ) ^ 2 + 2 * (k₁ : ℂ) * (-1) + ((k₂ - 1 : ℝ) : ℂ))) -
      2 * ((0 : ℂ) ^ 2 + 2 * (k₁ : ℂ) * 0 + ((k₂ - 1 : ℝ) : ℂ)) = 2 := by ring
  rw [h1, hm1, h0] at hsum
  norm_num at hsum

/-- Closed-loop characteristic spectrum `{s ∈ ℂ | e^{2sτ} + 2 k₁ e^{sτ} + (k₂ - 1) = 0}` under
dynamic delayed output feedback. -/
def dynClosedLoopSpectrum (v k₁ k₂ : ℝ) : Set ℂ :=
  {s : ℂ |
    Complex.exp (2 * s * (inviscidDelay v : ℂ)) +
      2 * (k₁ : ℂ) * Complex.exp (s * (inviscidDelay v : ℂ)) +
      ((k₂ - 1 : ℝ) : ℂ) = 0}

/-- Defining equality for `dynClosedLoopSpectrum`. -/
theorem dynClosedLoopSpectrum_def (v k₁ k₂ : ℝ) :
    dynClosedLoopSpectrum v k₁ k₂ =
      {s : ℂ |
        Complex.exp (2 * s * (inviscidDelay v : ℂ)) +
          2 * (k₁ : ℂ) * Complex.exp (s * (inviscidDelay v : ℂ)) +
          ((k₂ - 1 : ℝ) : ℂ) = 0} := by rfl

@[simp, grind =]
theorem mem_dynClosedLoopSpectrum_iff {v k₁ k₂ : ℝ} {s : ℂ} :
    s ∈ dynClosedLoopSpectrum v k₁ k₂ ↔
      Complex.exp (2 * s * (inviscidDelay v : ℂ)) +
        2 * (k₁ : ℂ) * Complex.exp (s * (inviscidDelay v : ℂ)) +
        ((k₂ - 1 : ℝ) : ℂ) = 0 := by rfl

/-- A complex frequency `s` belongs to `dynClosedLoopSpectrum v k₁ k₂` if and only if `e^{sτ}` is
a root of `inviscidControlPoly k₁ k₂`. -/
theorem mem_dynClosedLoopSpectrum_iff_isRoot {v k₁ k₂ : ℝ} {s : ℂ} :
    s ∈ dynClosedLoopSpectrum v k₁ k₂ ↔
      (inviscidControlPoly k₁ k₂).IsRoot (Complex.exp (s * (inviscidDelay v : ℂ))) := by
  rw [mem_dynClosedLoopSpectrum_iff, Polynomial.IsRoot.def, eval_inviscidControlPoly]
  have htwo : 2 * s * (inviscidDelay v : ℂ) =
      s * (inviscidDelay v : ℂ) + s * (inviscidDelay v : ℂ) := by ring
  rw [htwo, Complex.exp_add, sq]

/-- Schur stability criterion for dynamic delayed output feedback (`0 < v`): every closed-loop
pole lies in the open left half-plane `Re(s) < 0` if and only if every complex root `w` of
`inviscidControlPoly k₁ k₂` lies strictly inside the open unit disk `‖w‖ < 1`. -/
theorem forall_re_neg_dynClosedLoopSpectrum_iff {v k₁ k₂ : ℝ} (hv : 0 < v) :
    (∀ s ∈ dynClosedLoopSpectrum v k₁ k₂, s.re < 0) ↔
      ∀ w : ℂ, (inviscidControlPoly k₁ k₂).IsRoot w → ‖w‖ < 1 := by
  have hτ_pos : 0 < inviscidDelay v := inviscidDelay_pos hv
  have hτC : (inviscidDelay v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_pos.ne'
  refine ⟨fun hspec w hw ↦ ?_, fun hroot s hs ↦ ?_⟩
  · by_cases hw0 : w = 0
    · simp [hw0]
    · let s : ℂ := Complex.log w / (inviscidDelay v : ℂ)
      have hs_exp : Complex.exp (s * (inviscidDelay v : ℂ)) = w := by
        have hmul : s * (inviscidDelay v : ℂ) = Complex.log w := div_mul_cancel₀ _ hτC
        rw [hmul, Complex.exp_log hw0]
      have hs_mem : s ∈ dynClosedLoopSpectrum v k₁ k₂ :=
        mem_dynClosedLoopSpectrum_iff_isRoot.mpr (hs_exp.symm ▸ hw)
      have hs_re : s.re < 0 := hspec s hs_mem
      rw [← hs_exp, Complex.norm_exp]
      have hre_mul : (s * (inviscidDelay v : ℂ)).re = s.re * inviscidDelay v := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [hre_mul, Real.exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos hs_re hτ_pos
  · have hw := mem_dynClosedLoopSpectrum_iff_isRoot.mp hs
    have hnorm : ‖Complex.exp (s * (inviscidDelay v : ℂ))‖ < 1 := hroot _ hw
    rw [Complex.norm_exp] at hnorm
    have hre_mul : (s * (inviscidDelay v : ℂ)).re = s.re * inviscidDelay v := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre_mul, Real.exp_lt_one_iff] at hnorm
    nlinarith

/-- Uniform exponential spectral gap: when `0 < v` and all roots of `inviscidControlPoly k₁ k₂`
satisfy `‖w‖ < 1`, there exists `γ > 0` such that `Re(s) ≤ -γ` for all closed-loop poles. -/
theorem exists_spectralGap_dynClosedLoopSpectrum {v k₁ k₂ : ℝ} (hv : 0 < v)
    (hroot : ∀ w : ℂ, (inviscidControlPoly k₁ k₂).IsRoot w → ‖w‖ < 1) :
    ∃ γ > 0, ∀ s ∈ dynClosedLoopSpectrum v k₁ k₂, s.re ≤ -γ := by
  classical
  let F : Finset ℂ :=
    (inviscidControlPoly k₁ k₂).roots.toFinset.filter (fun w ↦ w ≠ 0)
  by_cases hF : F.Nonempty
  · let N : Finset ℝ := F.image (fun w ↦ ‖w‖)
    let r : ℝ := N.max' (hF.image _)
    have hr_mem : r ∈ N := Finset.max'_mem N (hF.image _)
    obtain ⟨w₀, hw₀F, hr_eq⟩ := Finset.mem_image.mp hr_mem
    obtain ⟨hw₀_roots, hw₀_ne⟩ := Finset.mem_filter.mp hw₀F
    have hw₀_isRoot : (inviscidControlPoly k₁ k₂).IsRoot w₀ :=
      (Polynomial.mem_roots (inviscidControlPoly_ne_zero k₁ k₂)).mp
        (Multiset.mem_toFinset.mp hw₀_roots)
    have hr_pos : 0 < r := by rw [← hr_eq]; exact norm_pos_iff.mpr hw₀_ne
    have hr_lt : r < 1 := by rw [← hr_eq]; exact hroot w₀ hw₀_isRoot
    have hγ_pos : 0 < -v * Real.log r := by
      have hlog : Real.log r < 0 := Real.log_neg hr_pos hr_lt
      nlinarith
    refine ⟨-v * Real.log r, hγ_pos, fun s hs ↦ ?_⟩
    set w : ℂ := Complex.exp (s * (inviscidDelay v : ℂ))
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hw_root : (inviscidControlPoly k₁ k₂).IsRoot w :=
      mem_dynClosedLoopSpectrum_iff_isRoot.mp hs
    have hw_memF : w ∈ F := by
      refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ?_, hw_ne⟩
      exact (Polynomial.mem_roots (inviscidControlPoly_ne_zero k₁ k₂)).mpr hw_root
    have hw_le : ‖w‖ ≤ r := Finset.le_max' N ‖w‖ (Finset.mem_image_of_mem _ hw_memF)
    have hlog_le : Real.log ‖w‖ ≤ Real.log r :=
      Real.log_le_log (norm_pos_iff.mpr hw_ne) hw_le
    have hlog_w : Real.log ‖w‖ = s.re / v := by
      rw [Complex.norm_exp, Real.log_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, inviscidDelay_def, mul_one_div]
    rw [hlog_w, div_le_iff₀ hv] at hlog_le
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    refine ⟨1, one_pos, fun s hs ↦ ?_⟩
    set w : ℂ := Complex.exp (s * (inviscidDelay v : ℂ))
    have hw_root : (inviscidControlPoly k₁ k₂).IsRoot w :=
      mem_dynClosedLoopSpectrum_iff_isRoot.mp hs
    have hw_memF : w ∈ F := by
      refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ?_, Complex.exp_ne_zero _⟩
      exact (Polynomial.mem_roots (inviscidControlPoly_ne_zero k₁ k₂)).mpr hw_root
    rw [hF] at hw_memF
    exact absurd hw_memF (Finset.notMem_empty w)

/-- Deadbeat tuning `(k₁, k₂) = (0, 1)` reduces the characteristic equation to `e^{2sτ} = 0`,
which has empty spectrum in `ℂ`. -/
@[simp, grind =]
theorem dynClosedLoopSpectrum_deadbeat (v : ℝ) : dynClosedLoopSpectrum v 0 1 = ∅ := by
  ext s; simp [Complex.exp_ne_zero]

/-! ### Loss of stability under arbitrarily small velocity perturbations -/

/-- Characteristic spectrum `{s ∈ ℂ | e^{-2s/(1+ε)} - e^{-s/(1+ε)} e^{-s} - 1 = 0}` of the
inviscid closed-loop system with nominal deadbeat controller `U(t) = -Y(t - 1)` when the physical
transport subsystems have perturbed velocity `1 + ε`. -/
def perturbedInviscidDeadbeatSpectrum (ε : ℝ) : Set ℂ :=
  {s : ℂ |
    Complex.exp (-2 * s / (1 + (ε : ℂ))) -
      Complex.exp (-s / (1 + (ε : ℂ))) * Complex.exp (-s) - 1 = 0}

/-- Defining equality for `perturbedInviscidDeadbeatSpectrum`. -/
theorem perturbedInviscidDeadbeatSpectrum_def (ε : ℝ) :
    perturbedInviscidDeadbeatSpectrum ε =
      {s : ℂ |
        Complex.exp (-2 * s / (1 + (ε : ℂ))) -
          Complex.exp (-s / (1 + (ε : ℂ))) * Complex.exp (-s) - 1 = 0} := by rfl

@[simp, grind =]
theorem mem_perturbedInviscidDeadbeatSpectrum_iff {ε : ℝ} {s : ℂ} :
    s ∈ perturbedInviscidDeadbeatSpectrum ε ↔
      Complex.exp (-2 * s / (1 + (ε : ℂ))) -
        Complex.exp (-s / (1 + (ε : ℂ))) * Complex.exp (-s) - 1 = 0 := by rfl

/-- At zero perturbation `ε = 0`, the inviscid deadbeat characteristic spectrum is empty. -/
@[simp, grind =]
theorem perturbedInviscidDeadbeatSpectrum_zero : perturbedInviscidDeadbeatSpectrum 0 = ∅ := by
  ext s
  simp only [mem_perturbedInviscidDeadbeatSpectrum_iff, Complex.ofReal_zero, add_zero, div_one,
    mem_empty_iff_false, iff_false]
  rw [← Complex.exp_add]
  have hsum : -s + -s = -2 * s := by ring
  rw [hsum, sub_self, zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

/-- Lack of robustness of the inviscid deadbeat controller against transport-velocity uncertainty:
for every `ε₀ > 0`, there exists a perturbation `ε ∈ (0, ε₀)` for which the closed-loop
characteristic equation admits a strictly unstable pole `s` with `0 < Re(s)`. -/
theorem exists_unstable_pole_perturbedInviscidDeadbeat {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε ∈ Ioo 0 ε₀, ∃ s ∈ perturbedInviscidDeadbeatSpectrum ε, 0 < s.re := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * ε₀))
  let m : ℕ := n + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hm_gt : 1 / (2 * ε₀) < (m : ℝ) := lt_trans hn (by exact_mod_cast Nat.lt_succ_self n)
  let ε : ℝ := 1 / (2 * (m : ℝ))
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < ε₀ := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hm_gt
    linarith
  let M : ℝ := 2 * (m : ℝ) + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
  have h1εC : (1 : ℂ) + (ε : ℂ) = (M : ℂ) / (2 * (m : ℂ)) := by
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
    dsimp [ε, M]
    push_cast
    field_simp [hmC]
  let φ : ℝ → ℝ := fun σ ↦
    Real.exp (-4 * (m : ℝ) * σ / M) + Real.exp (-(4 * (m : ℝ) + 1) * σ / M)
  have hφ_cont : ContinuousOn φ (Icc 0 (Real.log 3)) := by
    refine Continuous.continuousOn ?_
    refine (Real.continuous_exp.comp ?_).add (Real.continuous_exp.comp ?_)
    · exact (continuous_const.mul continuous_id).div_const M
    · exact (continuous_const.mul continuous_id).div_const M
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hφ0 : φ 0 = 2 := by simp [φ]; norm_num
  have hφ_end : φ (Real.log 3) < 1 := by
    have h₁ : -4 * (m : ℝ) * Real.log 3 / M < -Real.log 3 := by
      rw [div_lt_iff₀ hM_pos]; dsimp [M]; nlinarith
    have h₂ : -(4 * (m : ℝ) + 1) * Real.log 3 / M < -Real.log 3 := by
      rw [div_lt_iff₀ hM_pos]; dsimp [M]; nlinarith
    have hexp3 : Real.exp (-Real.log 3) = 1 / 3 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3), one_div]
    have he₁ : Real.exp (-4 * (m : ℝ) * Real.log 3 / M) < 1 / 3 :=
      hexp3 ▸ Real.exp_lt_exp.mpr h₁
    have he₂ : Real.exp (-(4 * (m : ℝ) + 1) * Real.log 3 / M) < 1 / 3 :=
      hexp3 ▸ Real.exp_lt_exp.mpr h₂
    dsimp [φ]
    linarith
  have hmem_ivt : (1 : ℝ) ∈ Ioo (φ (Real.log 3)) (φ 0) := ⟨hφ_end, by rw [hφ0]; norm_num⟩
  obtain ⟨σ, hσ_mem, hφσ⟩ := intermediate_value_Ioo' hlog3_pos.le hφ_cont hmem_ivt
  let s : ℂ := (σ : ℂ) + Complex.I * Real.pi * (M : ℂ)
  refine ⟨ε, ⟨hε_pos, hε_lt⟩, s, ?_, ?_⟩
  · rw [mem_perturbedInviscidDeadbeatSpectrum_iff, h1εC]
    have hexp1 : Complex.exp (-2 * s / ((M : ℂ) / (2 * (m : ℂ)))) =
        ((Real.exp (-4 * (m : ℝ) * σ / M) : ℝ) : ℂ) := by
      have harg : -2 * s / ((M : ℂ) / (2 * (m : ℂ))) =
          ((-4 * (m : ℝ) * σ / M : ℝ) : ℂ) +
            ((-(2 * (m : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [s]
        push_cast
        field_simp [hMC]
        ring
      rw [harg, Complex.exp_add, (Complex.exp_eq_one_iff.mpr ⟨-(2 * (m : ℤ)), rfl⟩),
        mul_one, ← Complex.ofReal_exp]
    have hexp2 : Complex.exp (-s / ((M : ℂ) / (2 * (m : ℂ)))) =
        ((Real.exp (-2 * (m : ℝ) * σ / M) : ℝ) : ℂ) := by
      have harg : -s / ((M : ℂ) / (2 * (m : ℂ))) =
          ((-2 * (m : ℝ) * σ / M : ℝ) : ℂ) +
            ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [s]
        push_cast
        field_simp [hMC]
        ring
      rw [harg, Complex.exp_add, (Complex.exp_eq_one_iff.mpr ⟨-(m : ℤ), rfl⟩),
        mul_one, ← Complex.ofReal_exp]
    have hexp3 : Complex.exp (-s) = -((Real.exp (-σ) : ℝ) : ℂ) := by
      have harg : -s = ((-σ : ℝ) : ℂ) + -(Real.pi * Complex.I) +
          ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [s, M]
        push_cast
        ring
      rw [harg, Complex.exp_add, (Complex.exp_eq_one_iff.mpr ⟨-(m : ℤ), rfl⟩), mul_one,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
        ← Complex.ofReal_exp]
      ring
    rw [hexp1, hexp2, hexp3]
    have hprod : (-2 * (m : ℝ) * σ / M) + (-σ) = -(4 * (m : ℝ) + 1) * σ / M := by
      dsimp [M]
      field_simp [hM_pos.ne']
      ring
    have hreal : Real.exp (-4 * (m : ℝ) * σ / M) -
        Real.exp (-2 * (m : ℝ) * σ / M) * (-Real.exp (-σ)) - 1 = 0 := by
      rw [mul_neg, sub_neg_eq_add, ← Real.exp_add, hprod]
      dsimp [φ] at hφσ
      linarith
    exact_mod_cast hreal
  · have hs_re : s.re = σ := by
      have hs' : s = (σ : ℂ) + (((Real.pi * M : ℝ) : ℂ) * Complex.I) := by
        simp only [s]; push_cast; ring
      rw [hs']
      simp
    rw [hs_re]
    exact hσ_mem.1

end Papers.arxiv_2212_04879
