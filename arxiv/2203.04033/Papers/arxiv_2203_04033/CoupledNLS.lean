module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, Daniel J. Ratliff,
   "Reappraisal of Whitham's 1967 theory for wave-mean flow interaction in shallow water",
   arXiv:2203.04033 (v1), https://arxiv.org/abs/2203.04033. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04033.AveragedLagrangian
public import PaperLib.Analysis.PDE.ShallowWater
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Real.Irrational

/-!
# Coupled Nonlinear Schrödinger Equations and Two-Phase Modulation

Formalization of Section 5 (, lines 875–965) and Appendix A (,
lines 1230–1328) of Bridges and Ratliff, *"Reappraisal of Whitham's 1967 theory for wave-mean flow
interaction in shallow water"*, `arXiv:2203.04033v1`
(`r_W67_b_goode.tex`), covering:

- the coupled nonlinear Schrödinger (CNLS) PDE system `cnlsSystem` (`(\ref{cnls})`) with
  `DifferentiableAt` in `t` and `ContDiffAt ℝ 2` in `x` regularity guards (and the Dirichlet
  oscillation counterexample `not_cnlsSystem_dirichlet_oscillation`),
- the two-phase wavetrain ansatz `twoPhaseWavetrain` (`(\ref{2-phase})`), exact `t`, `x`, and `xx`
  derivatives, and the nonlinear dispersion equivalence `twoPhaseWavetrain_solves_cnls_iff`
  (`(\ref{nonl-disp-cnls})`),
- the symmetric coupling matrix `cnlsCouplingMatrix`, unique solvability for the squared
  amplitudes `cnls_amplitudes_unique` when `β₁₁ * β₂₂ - β₁₂ ^ 2 ≠ 0`, the repaired
  amplitude-ratio constraint `cnls_amplitude_ratio_constraint` (`(\ref{cnls-constraint})`), and
  the amplitude-independence witness `cnls_amplitude_independence_witness`,
- the CNLS variational Lagrangian density `cnlsLagrangianDensity` (with real kinetic-term identity
  `cnlsKineticTimeTerm_eq`), its exact two-phase phase average `cnlsAveragedLagrangian`
  (`cnlsLagrangianDensity_twoPhase_eq`, `phaseAvg_cnlsLagrangianDensity_twoPhase_eq`), partial
  derivatives w.r.t. `I_j`, `ω_j`, and `k_j`, and `cnls_wme_to_coupled_shallowWater`
  (`(\ref{wmes-summary-cnls})`) together with `PDE.ShallowWater` conservative forms.

All results are proved under standard Lean axioms.

Source discrepancies:
1. At line 922, the right-hand side of the matrix-vector dispersion system is printed as
   `α_j k_j^2 - ω_j` instead of `α_j k_j^2 - 2 ω_j` (`cnls_amplitude_matrix_tex_erratum`).
2. At `(\ref{cnls-constraint})` (lines 933–934), substituting `|A_2| = σ |A_1|` into the squared-
   amplitude system yields `(β₁₂ + β₂₂ σ²)(α₁ k₁² - 2 ω₁) = (β₁₁ + β₁₂ σ²)(α₂ k₂² - 2 ω₂)`,
   whereas the printed formula uses `σ` instead of `σ²` and `ω_j` instead of `2 ω_j`
   (`cnls_constraint_tex_erratum`).
-/

public section

namespace Papers.arxiv_2203_04033

noncomputable section

open scoped Matrix

/-! ### Section 5: Coupled NLS Equations and Two-Phase Wavetrains -/

section CNLSWavetrain

/-- Pointwise coupled nonlinear Schrödinger (CNLS) system for complex wave envelopes `Ψ₁, Ψ₂`
in space `x` and time `t` with real dispersion parameters `α₁, α₂`, real cubic coupling
parameters `β₁₁, β₁₂, β₂₂`, and `DifferentiableAt` (time) / `C^2` (space) regularity guards. -/
def cnlsSystem (α₁ α₂ β₁₁ β₁₂ β₂₂ : ℝ) (Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ Ψ₁ x s) t ∧
    ContDiffAt ℝ (2 : ℕ) (fun ξ ↦ Ψ₁ ξ t) x ∧
    DifferentiableAt ℝ (fun s ↦ Ψ₂ x s) t ∧
    ContDiffAt ℝ (2 : ℕ) (fun ξ ↦ Ψ₂ ξ t) x ∧
    2 * Complex.I * deriv (fun s ↦ Ψ₁ x s) t +
        (α₁ : ℂ) * deriv (fun ξ ↦ deriv (fun ζ ↦ Ψ₁ ζ t) ξ) x +
        ((β₁₁ * Complex.normSq (Ψ₁ x t) + β₁₂ * Complex.normSq (Ψ₂ x t) : ℝ) : ℂ) *
          Ψ₁ x t = 0 ∧
      2 * Complex.I * deriv (fun s ↦ Ψ₂ x s) t +
        (α₂ : ℂ) * deriv (fun ξ ↦ deriv (fun ζ ↦ Ψ₂ ζ t) ξ) x +
        ((β₁₂ * Complex.normSq (Ψ₁ x t) + β₂₂ * Complex.normSq (Ψ₂ x t) : ℝ) : ℂ) *
          Ψ₂ x t = 0

theorem cnlsSystem_def :
    cnlsSystem = fun (α₁ α₂ β₁₁ β₁₂ β₂₂ : ℝ) (Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) (x t : ℝ) ↦
      DifferentiableAt ℝ (fun s ↦ Ψ₁ x s) t ∧
        ContDiffAt ℝ (2 : ℕ) (fun ξ ↦ Ψ₁ ξ t) x ∧
        DifferentiableAt ℝ (fun s ↦ Ψ₂ x s) t ∧
        ContDiffAt ℝ (2 : ℕ) (fun ξ ↦ Ψ₂ ξ t) x ∧
        2 * Complex.I * deriv (fun s ↦ Ψ₁ x s) t +
            (α₁ : ℂ) * deriv (fun ξ ↦ deriv (fun ζ ↦ Ψ₁ ζ t) ξ) x +
            ((β₁₁ * Complex.normSq (Ψ₁ x t) + β₁₂ * Complex.normSq (Ψ₂ x t) : ℝ) : ℂ) *
              Ψ₁ x t = 0 ∧
          2 * Complex.I * deriv (fun s ↦ Ψ₂ x s) t +
            (α₂ : ℂ) * deriv (fun ξ ↦ deriv (fun ζ ↦ Ψ₂ ζ t) ξ) x +
            ((β₁₂ * Complex.normSq (Ψ₁ x t) + β₂₂ * Complex.normSq (Ψ₂ x t) : ℝ) : ℂ) *
              Ψ₂ x t = 0 := by
  funext α₁ α₂ β₁₁ β₁₂ β₂₂ Ψ₁ Ψ₂ x t; exact cnlsSystem.eq_1 ..

theorem cnlsSystem_iff (α₁ α₂ β₁₁ β₁₂ β₂₂ : ℝ) (Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) (x t : ℝ) :
    cnlsSystem α₁ α₂ β₁₁ β₁₂ β₂₂ Ψ₁ Ψ₂ x t ↔
      DifferentiableAt ℝ (fun s ↦ Ψ₁ x s) t ∧
        ContDiffAt ℝ (2 : ℕ) (fun ξ ↦ Ψ₁ ξ t) x ∧
        DifferentiableAt ℝ (fun s ↦ Ψ₂ x s) t ∧
        ContDiffAt ℝ (2 : ℕ) (fun ξ ↦ Ψ₂ ξ t) x ∧
        2 * Complex.I * deriv (fun s ↦ Ψ₁ x s) t +
            (α₁ : ℂ) * deriv (fun ξ ↦ deriv (fun ζ ↦ Ψ₁ ζ t) ξ) x +
            ((β₁₁ * Complex.normSq (Ψ₁ x t) + β₁₂ * Complex.normSq (Ψ₂ x t) : ℝ) : ℂ) *
              Ψ₁ x t = 0 ∧
          2 * Complex.I * deriv (fun s ↦ Ψ₂ x s) t +
            (α₂ : ℂ) * deriv (fun ξ ↦ deriv (fun ζ ↦ Ψ₂ ζ t) ξ) x +
            ((β₁₂ * Complex.normSq (Ψ₁ x t) + β₂₂ * Complex.normSq (Ψ₂ x t) : ℝ) : ℂ) *
              Ψ₂ x t = 0 :=
  iff_of_eq (cnlsSystem.eq_1 ..)

/-- Regularity-guard counterexample for `cnlsSystem`: the nowhere-continuous Dirichlet
oscillation `(1_ℚ(x) - 1_{ℝ \ ℚ}(x)) exp(i (3 / 2) t)` satisfies the formal derivative-equals-zero
identity at `(0, 0)` for `α₁ = α₂ = 1`, `β₁₁ = β₂₂ = 2`, `β₁₂ = 1` under totalized `deriv = 0`,
yet fails `cnlsSystem` because its spatial profile is not `C^2` (nor even continuous) at `0`. -/
theorem not_cnlsSystem_dirichlet_oscillation (α₁ α₂ β₁₁ β₁₂ β₂₂ t : ℝ) :
    let Ψ : ℝ → ℝ → ℂ := fun ξ s ↦
      ((Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ ↦ (1 : ℝ)) ξ -
          Set.indicator (Set.range ((↑) : ℚ → ℝ))ᶜ (fun _ ↦ (1 : ℝ)) ξ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((3 / 2 : ℝ) * s : ℝ) : ℂ))
    ¬ cnlsSystem α₁ α₂ β₁₁ β₁₂ β₂₂ Ψ Ψ 0 t := by
  intro Ψ h
  rw [cnlsSystem_iff] at h
  have hcont : ContinuousAt (fun ξ ↦ Ψ ξ t) 0 := h.2.1.continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  obtain ⟨r, hr_irr, hr_pos, hr_lt⟩ := exists_irrational_btwn hδ_pos
  have h0 : (0 : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := ⟨0, Rat.cast_zero⟩
  have hdist : dist r 0 < δ := by
    simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt
  have hval := hδ hdist
  have hΨ0 : Ψ 0 t = Complex.exp (Complex.I * (((3 / 2 : ℝ) * t : ℝ) : ℂ)) := by
    dsimp only [Ψ]
    rw [Set.indicator_of_mem h0, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h0)]
    simp
  have hΨr : Ψ r t = -Complex.exp (Complex.I * (((3 / 2 : ℝ) * t : ℝ) : ℂ)) := by
    dsimp only [Ψ]
    rw [Set.indicator_of_notMem hr_irr, Set.indicator_of_mem (Set.mem_compl hr_irr)]
    simp
  have hnorm_exp : ‖Complex.exp (Complex.I * (((3 / 2 : ℝ) * t : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I]
    exact Complex.norm_exp_ofReal_mul_I ((3 / 2 : ℝ) * t)
  rw [Complex.dist_eq, hΨr, hΨ0] at hval
  have hdiff :
      -Complex.exp (Complex.I * (((3 / 2 : ℝ) * t : ℝ) : ℂ)) -
          Complex.exp (Complex.I * (((3 / 2 : ℝ) * t : ℝ) : ℂ)) =
        (-2 : ℂ) * Complex.exp (Complex.I * (((3 / 2 : ℝ) * t : ℝ) : ℂ)) := by
    ring
  rw [hdiff, norm_mul, hnorm_exp, mul_one] at hval
  norm_num at hval

/-- Plane-wave component `A exp(i (k x - ω t))` of the two-phase CNLS wavetrain ansatz. -/
def twoPhaseWavetrain (A : ℂ) (k ω x t : ℝ) : ℂ :=
  A * Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ))

theorem twoPhaseWavetrain_def :
    twoPhaseWavetrain = fun A k ω x t ↦
      A * Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ)) := by
  funext A k ω x t; exact twoPhaseWavetrain.eq_1 ..

@[simp]
theorem twoPhaseWavetrain_apply (A : ℂ) (k ω x t : ℝ) :
    twoPhaseWavetrain A k ω x t =
      A * Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ)) :=
  twoPhaseWavetrain.eq_1 ..

/-- A plane-wave wavetrain with nonzero complex amplitude is everywhere nonzero. -/
theorem twoPhaseWavetrain_ne_zero {A : ℂ} (hA : A ≠ 0) (k ω x t : ℝ) :
    twoPhaseWavetrain A k ω x t ≠ 0 := by
  rw [twoPhaseWavetrain_apply]; exact mul_ne_zero hA (Complex.exp_ne_zero _)

/-- Squared modulus `|Ψ(x, t)|²` of a plane-wave component is constant and equals `|A|²`. -/
theorem twoPhaseWavetrain_normSq (A : ℂ) (k ω x t : ℝ) :
    Complex.normSq (twoPhaseWavetrain A k ω x t) = Complex.normSq A := by
  rw [twoPhaseWavetrain_apply, Complex.normSq_mul, mul_comm Complex.I]
  have hexp : Complex.normSq (Complex.exp (((k * x - ω * t : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [hexp, mul_one]

private lemma hasDerivAt_twoPhase_exp_linear (A : ℂ) (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ A * Complex.exp (Complex.I * ((a * s + b : ℝ) : ℂ)))
      (Complex.I * (a : ℂ) * (A * Complex.exp (Complex.I * ((a * t + b : ℝ) : ℂ)))) t := by
  let g : ℂ → ℂ := fun z ↦ A * Complex.exp (Complex.I * ((a : ℂ) * z + (b : ℂ)))
  have hlin : HasDerivAt (fun z : ℂ ↦ (a : ℂ) * z + (b : ℂ)) (a : ℂ) (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_mul (a : ℂ)).add_const (b : ℂ)
  have hg := (((Complex.hasDerivAt_exp _).comp (t : ℂ)
    (hlin.const_mul Complex.I)).const_mul A).comp_ofReal
  have hfn : (fun s : ℝ ↦ g (s : ℂ)) =
      fun s : ℝ ↦ A * Complex.exp (Complex.I * ((a * s + b : ℝ) : ℂ)) := by
    ext s; simp only [g]; push_cast; rfl
  change HasDerivAt (fun s : ℝ ↦ g (s : ℂ)) _ t at hg
  rw [hfn] at hg; convert hg using 1; push_cast; ring

/-- Exact time derivative `HasDerivAt` of a plane-wave component `A exp(i (k x - ω t))`. -/
theorem hasDerivAt_twoPhaseWavetrain_t (A : ℂ) (k ω x t : ℝ) :
    HasDerivAt (fun s ↦ twoPhaseWavetrain A k ω x s)
      (-Complex.I * (ω : ℂ) * twoPhaseWavetrain A k ω x t) t := by
  rw [show (fun s ↦ twoPhaseWavetrain A k ω x s) =
      fun s : ℝ ↦ A * Complex.exp (Complex.I * ((-ω * s + k * x : ℝ) : ℂ)) from
    funext fun s ↦ by rw [twoPhaseWavetrain_apply]; ring_nf]
  convert hasDerivAt_twoPhase_exp_linear A (-ω) (k * x) t using 1
  rw [twoPhaseWavetrain_apply]; push_cast; ring_nf

/-- Exact time derivative of a plane-wave component `A exp(i (k x - ω t))`. -/
theorem twoPhaseWavetrain_deriv_t (A : ℂ) (k ω x t : ℝ) :
    deriv (fun s ↦ twoPhaseWavetrain A k ω x s) t =
      -Complex.I * (ω : ℂ) * twoPhaseWavetrain A k ω x t :=
  (hasDerivAt_twoPhaseWavetrain_t A k ω x t).deriv

/-- Exact spatial derivative `HasDerivAt` of a plane-wave component `A exp(i (k x - ω t))`. -/
theorem hasDerivAt_twoPhaseWavetrain_x (A : ℂ) (k ω x t : ℝ) :
    HasDerivAt (fun ξ ↦ twoPhaseWavetrain A k ω ξ t)
      (Complex.I * (k : ℂ) * twoPhaseWavetrain A k ω x t) x := by
  rw [show (fun ξ ↦ twoPhaseWavetrain A k ω ξ t) =
      fun ξ : ℝ ↦ A * Complex.exp (Complex.I * ((k * ξ + -(ω * t) : ℝ) : ℂ)) from
    funext fun ξ ↦ by rw [twoPhaseWavetrain_apply]; ring_nf]
  convert hasDerivAt_twoPhase_exp_linear A k (-(ω * t)) x using 1
  rw [twoPhaseWavetrain_apply]; ring_nf

/-- Exact first spatial derivative of a plane-wave component `A exp(i (k x - ω t))`. -/
theorem twoPhaseWavetrain_deriv_x (A : ℂ) (k ω x t : ℝ) :
    deriv (fun ξ ↦ twoPhaseWavetrain A k ω ξ t) x =
      Complex.I * (k : ℂ) * twoPhaseWavetrain A k ω x t :=
  (hasDerivAt_twoPhaseWavetrain_x A k ω x t).deriv

/-- Exact second spatial derivative `HasDerivAt` of a plane-wave component. -/
theorem hasDerivAt_twoPhaseWavetrain_xx (A : ℂ) (k ω x t : ℝ) :
    HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ twoPhaseWavetrain A k ω ζ t) ξ)
      (-((k : ℂ) ^ 2) * twoPhaseWavetrain A k ω x t) x := by
  rw [show (fun ξ ↦ deriv (fun ζ ↦ twoPhaseWavetrain A k ω ζ t) ξ) =
      fun ξ ↦ Complex.I * (k : ℂ) * twoPhaseWavetrain A k ω ξ t from
    funext fun ξ ↦ twoPhaseWavetrain_deriv_x A k ω ξ t]
  convert (hasDerivAt_twoPhaseWavetrain_x A k ω x t).const_mul (Complex.I * (k : ℂ)) using 1
  calc -((k : ℂ) ^ 2) * twoPhaseWavetrain A k ω x t
      = Complex.I * Complex.I * (k : ℂ) ^ 2 * twoPhaseWavetrain A k ω x t := by
          rw [Complex.I_mul_I]; ring
    _ = _ := by ring

/-- Exact second spatial derivative of a plane-wave component `A exp(i (k x - ω t))`. -/
theorem twoPhaseWavetrain_deriv_xx (A : ℂ) (k ω x t : ℝ) :
    deriv (fun ξ ↦ deriv (fun ζ ↦ twoPhaseWavetrain A k ω ζ t) ξ) x =
      -((k : ℂ) ^ 2) * twoPhaseWavetrain A k ω x t :=
  (hasDerivAt_twoPhaseWavetrain_xx A k ω x t).deriv

private lemma contDiffAt_twoPhaseWavetrain_x (A : ℂ) (k ω x t : ℝ) :
    ContDiffAt ℝ (2 : ℕ) (fun ξ ↦ twoPhaseWavetrain A k ω ξ t) x := by
  have hphase : ContDiff ℝ (2 : ℕ) (fun ξ : ℝ ↦ k * ξ - ω * t) :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  have hofReal : ContDiff ℝ (2 : ℕ) (fun ξ : ℝ ↦ ((k * ξ - ω * t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hphase
  have hcd : ContDiff ℝ (2 : ℕ) (fun ξ : ℝ ↦ twoPhaseWavetrain A k ω ξ t) := by
    simpa only [twoPhaseWavetrain_apply] using contDiff_const.mul (contDiff_const.mul hofReal).cexp
  exact hcd.contDiffAt

/-- Nonlinear dispersion relations for the two-phase wavetrain solution of the CNLS system. -/
def cnlsNonlinearDispersion (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ : ℝ) (A₁ A₂ : ℂ) : Prop :=
  2 * ω₁ = α₁ * k₁ ^ 2 - β₁₁ * Complex.normSq A₁ - β₁₂ * Complex.normSq A₂ ∧
    2 * ω₂ = α₂ * k₂ ^ 2 - β₁₂ * Complex.normSq A₁ - β₂₂ * Complex.normSq A₂

theorem cnlsNonlinearDispersion_def :
    cnlsNonlinearDispersion = fun α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ A₁ A₂ ↦
      2 * ω₁ = α₁ * k₁ ^ 2 - β₁₁ * Complex.normSq A₁ - β₁₂ * Complex.normSq A₂ ∧
        2 * ω₂ = α₂ * k₂ ^ 2 - β₁₂ * Complex.normSq A₁ - β₂₂ * Complex.normSq A₂ := by
  funext α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ A₁ A₂; exact cnlsNonlinearDispersion.eq_1 ..

@[simp]
theorem cnlsNonlinearDispersion_iff (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ : ℝ) (A₁ A₂ : ℂ) :
    cnlsNonlinearDispersion α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ A₁ A₂ ↔
      2 * ω₁ = α₁ * k₁ ^ 2 - β₁₁ * Complex.normSq A₁ - β₁₂ * Complex.normSq A₂ ∧
        2 * ω₂ = α₂ * k₂ ^ 2 - β₁₂ * Complex.normSq A₁ - β₂₂ * Complex.normSq A₂ :=
  iff_of_eq (cnlsNonlinearDispersion.eq_1 ..)

private lemma cnls_twoPhase_residual (α βa βb ω k : ℝ) (A B : ℂ) (k' ω' x t : ℝ) :
    2 * Complex.I * deriv (fun s ↦ twoPhaseWavetrain A k ω x s) t +
        (α : ℂ) * deriv (fun ξ ↦ deriv (fun ζ ↦ twoPhaseWavetrain A k ω ζ t) ξ) x +
        ((βa * Complex.normSq (twoPhaseWavetrain A k ω x t) +
          βb * Complex.normSq (twoPhaseWavetrain B k' ω' x t) : ℝ) : ℂ) *
          twoPhaseWavetrain A k ω x t =
      ((2 * ω - α * k ^ 2 + βa * Complex.normSq A + βb * Complex.normSq B : ℝ) : ℂ) *
        twoPhaseWavetrain A k ω x t := by
  rw [twoPhaseWavetrain_deriv_t, twoPhaseWavetrain_deriv_xx, twoPhaseWavetrain_normSq,
    twoPhaseWavetrain_normSq]
  have hI : 2 * Complex.I * (-Complex.I * (ω : ℂ)) = 2 * (ω : ℂ) := by
    calc 2 * Complex.I * (-Complex.I * (ω : ℂ)) = -(2 * (Complex.I * Complex.I) * ω) := by ring
      _ = 2 * (ω : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [← mul_assoc (2 * Complex.I) (-Complex.I * (ω : ℂ)), hI]; push_cast; ring

/-- The nonlinear dispersion relations imply that the two-phase wavetrain solves the CNLS
system everywhere in space and time (for arbitrary amplitudes `A₁, A₂`, including zero). -/
theorem twoPhaseWavetrain_solves_cnls_of_dispersion (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ : ℝ)
    (A₁ A₂ : ℂ) (x t : ℝ)
    (hdisp : cnlsNonlinearDispersion α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ A₁ A₂) :
    cnlsSystem α₁ α₂ β₁₁ β₁₂ β₂₂
      (twoPhaseWavetrain A₁ k₁ ω₁) (twoPhaseWavetrain A₂ k₂ ω₂) x t := by
  rw [cnlsNonlinearDispersion_iff] at hdisp
  rw [cnlsSystem_iff]
  refine ⟨(hasDerivAt_twoPhaseWavetrain_t A₁ k₁ ω₁ x t).differentiableAt,
    contDiffAt_twoPhaseWavetrain_x A₁ k₁ ω₁ x t,
    (hasDerivAt_twoPhaseWavetrain_t A₂ k₂ ω₂ x t).differentiableAt,
    contDiffAt_twoPhaseWavetrain_x A₂ k₂ ω₂ x t, ?_, ?_⟩
  · rw [cnls_twoPhase_residual α₁ β₁₁ β₁₂ ω₁ k₁ A₁ A₂ k₂ ω₂ x t,
      show 2 * ω₁ - α₁ * k₁ ^ 2 + β₁₁ * Complex.normSq A₁ + β₁₂ * Complex.normSq A₂ = 0 by
        linarith [hdisp.1]]
    simp
  · rw [add_comm (β₁₂ * _), cnls_twoPhase_residual α₂ β₂₂ β₁₂ ω₂ k₂ A₂ A₁ k₁ ω₁ x t,
      show 2 * ω₂ - α₂ * k₂ ^ 2 + β₂₂ * Complex.normSq A₂ + β₁₂ * Complex.normSq A₁ = 0 by
        linarith [hdisp.2]]
    simp

/-- When both amplitudes are nonzero, the two-phase wavetrain solves the CNLS PDE system at
`(x, t)` if and only if the nonlinear dispersion relations hold. -/
theorem twoPhaseWavetrain_solves_cnls_iff (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ : ℝ)
    {A₁ A₂ : ℂ} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) (x t : ℝ) :
    cnlsSystem α₁ α₂ β₁₁ β₁₂ β₂₂
        (twoPhaseWavetrain A₁ k₁ ω₁) (twoPhaseWavetrain A₂ k₂ ω₂) x t ↔
      cnlsNonlinearDispersion α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ A₁ A₂ := by
  refine ⟨fun hsys ↦ ?_, twoPhaseWavetrain_solves_cnls_of_dispersion _ _ _ _ _ _ _ _ _ _ _ x t⟩
  rw [cnlsSystem_iff] at hsys
  rcases hsys with ⟨_, _, _, _, hsys1, hsys2⟩
  rw [cnls_twoPhase_residual α₁ β₁₁ β₁₂ ω₁ k₁ A₁ A₂ k₂ ω₂ x t] at hsys1
  rw [add_comm (β₁₂ * _), cnls_twoPhase_residual α₂ β₂₂ β₁₂ ω₂ k₂ A₂ A₁ k₁ ω₁ x t] at hsys2
  have hr₁ := Complex.ofReal_eq_zero.mp
    ((mul_eq_zero.mp hsys1).resolve_right (twoPhaseWavetrain_ne_zero hA₁ k₁ ω₁ x t))
  have hr₂ := Complex.ofReal_eq_zero.mp
    ((mul_eq_zero.mp hsys2).resolve_right (twoPhaseWavetrain_ne_zero hA₂ k₂ ω₂ x t))
  rw [cnlsNonlinearDispersion_iff]; exact ⟨by linarith, by linarith⟩

end CNLSWavetrain

/-! ### Amplitude Independence and Constraint Errata -/

section CNLSAmplitudes

/-- Symmetric `2 × 2` coupling matrix `[[β₁₁, β₁₂], [β₁₂, β₂₂]]` for the CNLS squared-amplitude
dispersion system. -/
def cnlsCouplingMatrix (β₁₁ β₁₂ β₂₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![β₁₁, β₁₂], ![β₁₂, β₂₂]]

theorem cnlsCouplingMatrix_def :
    cnlsCouplingMatrix = fun β₁₁ β₁₂ β₂₂ ↦ Matrix.of ![![β₁₁, β₁₂], ![β₁₂, β₂₂]] := by
  funext β₁₁ β₁₂ β₂₂; exact cnlsCouplingMatrix.eq_1 β₁₁ β₁₂ β₂₂

@[simp]
theorem cnlsCouplingMatrix_apply (β₁₁ β₁₂ β₂₂ : ℝ) :
    cnlsCouplingMatrix β₁₁ β₁₂ β₂₂ = Matrix.of ![![β₁₁, β₁₂], ![β₁₂, β₂₂]] :=
  cnlsCouplingMatrix.eq_1 β₁₁ β₁₂ β₂₂

/-- Repaired right-hand side `(α₁ k₁² - 2 ω₁, α₂ k₂² - 2 ω₂)` of the CNLS amplitude matrix
equation, retaining the factor `2` on `ω₁, ω₂` from the nonlinear dispersion relations. -/
def cnlsAmplitudeRHS (α₁ α₂ k₁ k₂ ω₁ ω₂ : ℝ) : Fin 2 → ℝ :=
  ![α₁ * k₁ ^ 2 - 2 * ω₁, α₂ * k₂ ^ 2 - 2 * ω₂]

theorem cnlsAmplitudeRHS_def :
    cnlsAmplitudeRHS = fun α₁ α₂ k₁ k₂ ω₁ ω₂ ↦ ![α₁ * k₁ ^ 2 - 2 * ω₁, α₂ * k₂ ^ 2 - 2 * ω₂] := by
  funext α₁ α₂ k₁ k₂ ω₁ ω₂; exact cnlsAmplitudeRHS.eq_1 α₁ α₂ k₁ k₂ ω₁ ω₂

@[simp]
theorem cnlsAmplitudeRHS_apply (α₁ α₂ k₁ k₂ ω₁ ω₂ : ℝ) :
    cnlsAmplitudeRHS α₁ α₂ k₁ k₂ ω₁ ω₂ = ![α₁ * k₁ ^ 2 - 2 * ω₁, α₂ * k₂ ^ 2 - 2 * ω₂] :=
  cnlsAmplitudeRHS.eq_1 α₁ α₂ k₁ k₂ ω₁ ω₂

/-- Matrix-vector equivalence between `cnlsCouplingMatrix *ᵥ ![|A₁|², |A₂|²] = cnlsAmplitudeRHS`
and the CNLS nonlinear dispersion relations. -/
theorem cnls_amplitude_matrix_iff (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ : ℝ) (A₁ A₂ : ℂ) :
    cnlsCouplingMatrix β₁₁ β₁₂ β₂₂ *ᵥ ![Complex.normSq A₁, Complex.normSq A₂] =
        cnlsAmplitudeRHS α₁ α₂ k₁ k₂ ω₁ ω₂ ↔
      cnlsNonlinearDispersion α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ A₁ A₂ := by
  rw [cnlsCouplingMatrix_apply, cnlsAmplitudeRHS_apply, cnlsNonlinearDispersion_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · have h0 := congr_fun h 0; have h1 := congr_fun h 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith

/-- Determinant of the CNLS coupling matrix equals `β₁₁ * β₂₂ - β₁₂ ^ 2`. -/
theorem cnlsCouplingMatrix_det (β₁₁ β₁₂ β₂₂ : ℝ) :
    (cnlsCouplingMatrix β₁₁ β₁₂ β₂₂).det = β₁₁ * β₂₂ - β₁₂ ^ 2 := by
  rw [cnlsCouplingMatrix_apply, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Counterexample verifying the source erratum on the unnumbered matrix RHS: an exact two-phase
CNLS solution with nonzero parameters `α₁, α₂, β₁₁, β₁₂, β₂₂`, nondegenerate coupling matrix
(`β₁₁ * β₂₂ - β₁₂ ^ 2 ≠ 0`), and nonzero amplitudes satisfies the repaired system with
`cnlsAmplitudeRHS` yet violates the printed RHS `![α₁ * k₁ ^ 2 - ω₁, α₂ * k₂ ^ 2 - ω₂]`. -/
theorem cnls_amplitude_matrix_tex_erratum :
    let α₁ : ℝ := 5; let α₂ : ℝ := 5; let β₁₁ : ℝ := 2; let β₁₂ : ℝ := 1; let β₂₂ : ℝ := 2
    let k₁ : ℝ := 1; let k₂ : ℝ := 1; let ω₁ : ℝ := 1; let ω₂ : ℝ := 1
    let A₁ : ℂ := 1; let A₂ : ℂ := 1
    (α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ β₁₁ ≠ 0 ∧ β₁₂ ≠ 0 ∧ β₂₂ ≠ 0 ∧ β₁₁ * β₂₂ - β₁₂ ^ 2 ≠ 0 ∧
        A₁ ≠ 0 ∧ A₂ ≠ 0) ∧
      (∀ x t : ℝ, cnlsSystem α₁ α₂ β₁₁ β₁₂ β₂₂
        (twoPhaseWavetrain A₁ k₁ ω₁) (twoPhaseWavetrain A₂ k₂ ω₂) x t) ∧
      cnlsCouplingMatrix β₁₁ β₁₂ β₂₂ *ᵥ ![Complex.normSq A₁, Complex.normSq A₂] =
        cnlsAmplitudeRHS α₁ α₂ k₁ k₂ ω₁ ω₂ ∧
      cnlsCouplingMatrix β₁₁ β₁₂ β₂₂ *ᵥ ![Complex.normSq A₁, Complex.normSq A₂] ≠
        ![α₁ * k₁ ^ 2 - ω₁, α₂ * k₂ ^ 2 - ω₂] := by
  have hdisp : cnlsNonlinearDispersion 5 5 2 1 2 1 1 1 1 1 1 := by
    rw [cnlsNonlinearDispersion_iff]; norm_num [Complex.normSq_one]
  have hmat := (cnls_amplitude_matrix_iff 5 5 2 1 2 1 1 1 1 1 1).mpr hdisp
  refine ⟨by norm_num, fun x t ↦
    twoPhaseWavetrain_solves_cnls_of_dispersion 5 5 2 1 2 1 1 1 1 1 1 x t hdisp, hmat, ?_⟩
  rw [hmat, cnlsAmplitudeRHS_apply]; intro heq; have h0 := congr_fun heq 0; norm_num at h0

/-- Whenever `β₁₁ * β₂₂ - β₁₂ ^ 2 ≠ 0`, `cnlsCouplingMatrix β₁₁ β₁₂ β₂₂` is invertible and the
linear system `cnlsCouplingMatrix β₁₁ β₁₂ β₂₂ *ᵥ v = r` has a unique solution `v` for every
right-hand side `r`. -/
theorem cnls_amplitudes_unique {β₁₁ β₁₂ β₂₂ : ℝ} (hdet : β₁₁ * β₂₂ - β₁₂ ^ 2 ≠ 0) :
    IsUnit (cnlsCouplingMatrix β₁₁ β₁₂ β₂₂) ∧
      ∀ r : Fin 2 → ℝ, ∃! v : Fin 2 → ℝ, cnlsCouplingMatrix β₁₁ β₁₂ β₂₂ *ᵥ v = r := by
  let M := cnlsCouplingMatrix β₁₁ β₁₂ β₂₂
  have hM_det : IsUnit M.det := by
    rw [cnlsCouplingMatrix_det]; exact isUnit_iff_ne_zero.mpr hdet
  refine ⟨(Matrix.isUnit_iff_isUnit_det M).mpr hM_det, fun r ↦ ⟨M⁻¹ *ᵥ r, ?_, fun v hv ↦ ?_⟩⟩
  · change M *ᵥ (M⁻¹ *ᵥ r) = r
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_det, Matrix.one_mulVec]
  · calc v = (M⁻¹ * M) *ᵥ v := by rw [Matrix.nonsing_inv_mul M hM_det, Matrix.one_mulVec]
      _ = M⁻¹ *ᵥ (M *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
      _ = M⁻¹ *ᵥ r := by rw [hv]

/-- Uniqueness of squared wavetrain amplitudes `(|A₁|², |A₂|²)` from the CNLS nonlinear
dispersion relations whenever `β₁₁ * β₂₂ - β₁₂ ^ 2 ≠ 0`. -/
theorem cnls_amplitudes_unique_disp {α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ : ℝ}
    (hdet : β₁₁ * β₂₂ - β₁₂ ^ 2 ≠ 0) {A₁ A₂ B₁ B₂ : ℂ}
    (hA : cnlsNonlinearDispersion α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ A₁ A₂)
    (hB : cnlsNonlinearDispersion α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ B₁ B₂) :
    Complex.normSq A₁ = Complex.normSq B₁ ∧ Complex.normSq A₂ = Complex.normSq B₂ := by
  have hM_A := (cnls_amplitude_matrix_iff α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ A₁ A₂).mpr hA
  have hM_B := (cnls_amplitude_matrix_iff α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ B₁ B₂).mpr hB
  rcases (cnls_amplitudes_unique hdet).2 (cnlsAmplitudeRHS α₁ α₂ k₁ k₂ ω₁ ω₂) with ⟨_, _, huniq⟩
  have heq := (huniq ![Complex.normSq A₁, Complex.normSq A₂] hM_A).trans
    (huniq ![Complex.normSq B₁, Complex.normSq B₂] hM_B).symm
  exact ⟨congr_fun heq 0, congr_fun heq 1⟩

/-- Repaired amplitude-ratio constraint in terms of squared amplitudes: if
`cnlsNonlinearDispersion` holds and `|A₂|² = σ² |A₁|²`, then
`(β₁₂ + β₂₂ σ²)(α₁ k₁² - 2 ω₁) = (β₁₁ + β₁₂ σ²)(α₂ k₂² - 2 ω₂)`. -/
theorem cnls_amplitude_ratio_constraint_of_normSq {α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ σ : ℝ}
    {A₁ A₂ : ℂ} (hdisp : cnlsNonlinearDispersion α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ A₁ A₂)
    (hratio : Complex.normSq A₂ = σ ^ 2 * Complex.normSq A₁) :
    (β₁₂ + β₂₂ * σ ^ 2) * (α₁ * k₁ ^ 2 - 2 * ω₁) =
      (β₁₁ + β₁₂ * σ ^ 2) * (α₂ * k₂ ^ 2 - 2 * ω₂) := by
  rw [cnlsNonlinearDispersion_iff, hratio] at hdisp
  rw [show α₁ * k₁ ^ 2 - 2 * ω₁ = (β₁₁ + β₁₂ * σ ^ 2) * Complex.normSq A₁ by linarith [hdisp.1],
    show α₂ * k₂ ^ 2 - 2 * ω₂ = (β₁₂ + β₂₂ * σ ^ 2) * Complex.normSq A₁ by linarith [hdisp.2]]
  ring

/-- Repaired amplitude-ratio constraint: if a two-phase wavetrain satisfies the nonlinear
dispersion relations and `‖A₂‖ = σ * ‖A₁‖`, then
`(β₁₂ + β₂₂ σ²)(α₁ k₁² - 2 ω₁) = (β₁₁ + β₁₂ σ²)(α₂ k₂² - 2 ω₂)`. -/
theorem cnls_amplitude_ratio_constraint {α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ σ : ℝ}
    {A₁ A₂ : ℂ} (hdisp : cnlsNonlinearDispersion α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ A₁ A₂)
    (hratio : ‖A₂‖ = σ * ‖A₁‖) :
    (β₁₂ + β₂₂ * σ ^ 2) * (α₁ * k₁ ^ 2 - 2 * ω₁) =
      (β₁₁ + β₁₂ * σ ^ 2) * (α₂ * k₂ ^ 2 - 2 * ω₂) :=
  cnls_amplitude_ratio_constraint_of_normSq hdisp
    (by rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hratio]; ring)

/-- Counterexample verifying the source erratum on the amplitude-ratio constraint: an exact
two-phase CNLS solution with nonzero parameters `α₁, α₂, β₁₁, β₁₂, β₂₂`, nondegenerate coupling
(`β₁₁ * β₂₂ - β₁₂ ^ 2 ≠ 0`), nonzero amplitudes `A₁, A₂`, and `‖A₂‖ = σ * ‖A₁‖` satisfies the
repaired constraint with `σ²` and `2 ω_j`, yet violates the printed formula
`(β₁₂ + β₂₂ σ)(α₁ k₁² - ω₁) = (β₁₁ + β₁₂ σ)(α₂ k₂² - ω₂)`. -/
theorem cnls_constraint_tex_erratum :
    let α₁ : ℝ := 2; let α₂ : ℝ := 3; let β₁₁ : ℝ := 2; let β₁₂ : ℝ := 1; let β₂₂ : ℝ := 2
    let k₁ : ℝ := 1; let k₂ : ℝ := 1; let ω₁ : ℝ := -2; let ω₂ : ℝ := -3
    let A₁ : ℂ := 1; let A₂ : ℂ := 2; let σ : ℝ := 2
    (α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ β₁₁ ≠ 0 ∧ β₁₂ ≠ 0 ∧ β₂₂ ≠ 0 ∧ β₁₁ * β₂₂ - β₁₂ ^ 2 ≠ 0 ∧
        A₁ ≠ 0 ∧ A₂ ≠ 0 ∧ σ ≠ 0) ∧
      (∀ x t : ℝ, cnlsSystem α₁ α₂ β₁₁ β₁₂ β₂₂
        (twoPhaseWavetrain A₁ k₁ ω₁) (twoPhaseWavetrain A₂ k₂ ω₂) x t) ∧
      ‖A₂‖ = σ * ‖A₁‖ ∧
      (β₁₂ + β₂₂ * σ ^ 2) * (α₁ * k₁ ^ 2 - 2 * ω₁) =
        (β₁₁ + β₁₂ * σ ^ 2) * (α₂ * k₂ ^ 2 - 2 * ω₂) ∧
      (β₁₂ + β₂₂ * σ) * (α₁ * k₁ ^ 2 - ω₁) ≠
        (β₁₁ + β₁₂ * σ) * (α₂ * k₂ ^ 2 - ω₂) := by
  have hdisp : cnlsNonlinearDispersion 2 3 2 1 2 (-2) (-3) 1 1 1 2 := by
    rw [cnlsNonlinearDispersion_iff, Complex.normSq_one, Complex.normSq_eq_norm_sq]; norm_num
  have hnorm : ‖(2 : ℂ)‖ = (2 : ℝ) * ‖(1 : ℂ)‖ := by norm_num
  exact ⟨by norm_num, fun x t ↦
    twoPhaseWavetrain_solves_cnls_of_dispersion 2 3 2 1 2 (-2) (-3) 1 1 1 2 x t hdisp,
    hnorm, cnls_amplitude_ratio_constraint hdisp hnorm, by norm_num⟩

/-- Amplitude independence witness: for every fixed ratio parameter `σ : ℝ`, there exists an
explicit two-phase CNLS wavetrain solution (with nonzero dispersion and coupling parameters,
invertible coupling matrix, and nonzero amplitudes) that satisfies the CNLS system everywhere in
space and time while violating the repaired `σ`-ratio constraint. -/
theorem cnls_amplitude_independence_witness (σ : ℝ) :
    let α₁ : ℝ := 2; let α₂ : ℝ := 3; let β₁₁ : ℝ := 2; let β₁₂ : ℝ := 1; let β₂₂ : ℝ := 2
    ∃ (k₁ k₂ ω₁ ω₂ : ℝ) (A₁ A₂ : ℂ), A₁ ≠ 0 ∧ A₂ ≠ 0 ∧
      (∀ x t : ℝ, cnlsSystem α₁ α₂ β₁₁ β₁₂ β₂₂
        (twoPhaseWavetrain A₁ k₁ ω₁) (twoPhaseWavetrain A₂ k₂ ω₂) x t) ∧
      (β₁₂ + β₂₂ * σ ^ 2) * (α₁ * k₁ ^ 2 - 2 * ω₁) ≠
        (β₁₁ + β₁₂ * σ ^ 2) * (α₂ * k₂ ^ 2 - 2 * ω₂) := by
  by_cases hσ : σ ^ 2 = 1
  · have hdisp : cnlsNonlinearDispersion 2 3 2 1 2 (-2) (-3) 1 1 1 2 := by
      rw [cnlsNonlinearDispersion_iff, Complex.normSq_one, Complex.normSq_eq_norm_sq]; norm_num
    refine ⟨1, 1, -2, -3, 1, 2, by norm_num, by norm_num, fun x t ↦
      twoPhaseWavetrain_solves_cnls_of_dispersion 2 3 2 1 2 (-2) (-3) 1 1 1 2 x t hdisp, ?_⟩
    rw [hσ]; norm_num
  · have hdisp : cnlsNonlinearDispersion 2 3 2 1 2 (-(1 / 2)) 0 1 1 1 1 := by
      rw [cnlsNonlinearDispersion_iff, Complex.normSq_one]; norm_num
    refine ⟨1, 1, -(1 / 2), 0, 1, 1, by norm_num, by norm_num, fun x t ↦
      twoPhaseWavetrain_solves_cnls_of_dispersion 2 3 2 1 2 (-(1 / 2)) 0 1 1 1 1 x t hdisp, ?_⟩
    intro heq; exact hσ (by linarith)

end CNLSAmplitudes

/-! ### Appendix A: CNLS Lagrangian, Phase Average, and Coupled Shallow-Water Reduction -/

section CNLSAppendix

/-- Real identity for the symplectic kinetic time-derivative term in the CNLS Lagrangian:
`i (z̄ w - z w̄) = -2 Im(z̄ w)`. -/
theorem cnlsKineticTimeTerm_eq (z w : ℂ) :
    Complex.I * (starRingEnd ℂ z * w - z * starRingEnd ℂ w) =
      ((-2 * (starRingEnd ℂ z * w).im : ℝ) : ℂ) := by
  rw [show z * starRingEnd ℂ w = starRingEnd ℂ (starRingEnd ℂ z * w) by simp [mul_comm]]
  apply Complex.ext
  · simp; ring
  · simp

/-- Real-valued Lagrangian density generating the CNLS equations via Hamilton's principle. -/
def cnlsLagrangianDensity (α₁ α₂ β₁₁ β₁₂ β₂₂ : ℝ) (Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ :=
  -(2 * (starRingEnd ℂ (Ψ₁ x t) * deriv (fun s ↦ Ψ₁ x s) t).im) -
    α₁ * Complex.normSq (deriv (fun ξ ↦ Ψ₁ ξ t) x) +
    (1 / 2 : ℝ) * β₁₁ * (Complex.normSq (Ψ₁ x t)) ^ 2 +
    β₁₂ * Complex.normSq (Ψ₁ x t) * Complex.normSq (Ψ₂ x t) -
    2 * (starRingEnd ℂ (Ψ₂ x t) * deriv (fun s ↦ Ψ₂ x s) t).im -
    α₂ * Complex.normSq (deriv (fun ξ ↦ Ψ₂ ξ t) x) +
    (1 / 2 : ℝ) * β₂₂ * (Complex.normSq (Ψ₂ x t)) ^ 2

theorem cnlsLagrangianDensity_def :
    cnlsLagrangianDensity = fun α₁ α₂ β₁₁ β₁₂ β₂₂ Ψ₁ Ψ₂ x t ↦
      -(2 * (starRingEnd ℂ (Ψ₁ x t) * deriv (fun s ↦ Ψ₁ x s) t).im) -
        α₁ * Complex.normSq (deriv (fun ξ ↦ Ψ₁ ξ t) x) +
        (1 / 2 : ℝ) * β₁₁ * (Complex.normSq (Ψ₁ x t)) ^ 2 +
        β₁₂ * Complex.normSq (Ψ₁ x t) * Complex.normSq (Ψ₂ x t) -
        2 * (starRingEnd ℂ (Ψ₂ x t) * deriv (fun s ↦ Ψ₂ x s) t).im -
        α₂ * Complex.normSq (deriv (fun ξ ↦ Ψ₂ ξ t) x) +
        (1 / 2 : ℝ) * β₂₂ * (Complex.normSq (Ψ₂ x t)) ^ 2 := by
  funext α₁ α₂ β₁₁ β₁₂ β₂₂ Ψ₁ Ψ₂ x t; exact cnlsLagrangianDensity.eq_1 ..

@[simp]
theorem cnlsLagrangianDensity_apply (α₁ α₂ β₁₁ β₁₂ β₂₂ : ℝ) (Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) (x t : ℝ) :
    cnlsLagrangianDensity α₁ α₂ β₁₁ β₁₂ β₂₂ Ψ₁ Ψ₂ x t =
      -(2 * (starRingEnd ℂ (Ψ₁ x t) * deriv (fun s ↦ Ψ₁ x s) t).im) -
        α₁ * Complex.normSq (deriv (fun ξ ↦ Ψ₁ ξ t) x) +
        (1 / 2 : ℝ) * β₁₁ * (Complex.normSq (Ψ₁ x t)) ^ 2 +
        β₁₂ * Complex.normSq (Ψ₁ x t) * Complex.normSq (Ψ₂ x t) -
        2 * (starRingEnd ℂ (Ψ₂ x t) * deriv (fun s ↦ Ψ₂ x s) t).im -
        α₂ * Complex.normSq (deriv (fun ξ ↦ Ψ₂ ξ t) x) +
        (1 / 2 : ℝ) * β₂₂ * (Complex.normSq (Ψ₂ x t)) ^ 2 :=
  cnlsLagrangianDensity.eq_1 ..

/-- Phase-averaged CNLS Lagrangian `ℒ(ω₁, k₁, I₁, ω₂, k₂, I₂)` expressed in terms of
frequencies `ω_j`, wavenumbers `k_j`, and squared amplitudes `I_j = |A_j|²`. -/
def cnlsAveragedLagrangian (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k₂ I₂ : ℝ) : ℝ :=
  (2 * ω₁ - α₁ * k₁ ^ 2) * I₁ + (2 * ω₂ - α₂ * k₂ ^ 2) * I₂ +
    (1 / 2 : ℝ) * β₁₁ * I₁ ^ 2 + (1 / 2 : ℝ) * β₂₂ * I₂ ^ 2 + β₁₂ * I₁ * I₂

theorem cnlsAveragedLagrangian_def :
    cnlsAveragedLagrangian = fun α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k₂ I₂ ↦
      (2 * ω₁ - α₁ * k₁ ^ 2) * I₁ + (2 * ω₂ - α₂ * k₂ ^ 2) * I₂ +
        (1 / 2 : ℝ) * β₁₁ * I₁ ^ 2 + (1 / 2 : ℝ) * β₂₂ * I₂ ^ 2 + β₁₂ * I₁ * I₂ := by
  funext α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k₂ I₂; exact cnlsAveragedLagrangian.eq_1 ..

@[simp]
theorem cnlsAveragedLagrangian_apply (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k₂ I₂ : ℝ) :
    cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k₂ I₂ =
      (2 * ω₁ - α₁ * k₁ ^ 2) * I₁ + (2 * ω₂ - α₂ * k₂ ^ 2) * I₂ +
        (1 / 2 : ℝ) * β₁₁ * I₁ ^ 2 + (1 / 2 : ℝ) * β₂₂ * I₂ ^ 2 + β₁₂ * I₁ * I₂ :=
  cnlsAveragedLagrangian.eq_1 ..

private lemma twoPhaseWavetrain_time_im (A : ℂ) (k ω x t : ℝ) :
    (starRingEnd ℂ (twoPhaseWavetrain A k ω x t) *
        deriv (fun s ↦ twoPhaseWavetrain A k ω x s) t).im = -ω * Complex.normSq A := by
  rw [twoPhaseWavetrain_deriv_t, mul_comm (starRingEnd ℂ _) _, mul_assoc,
    show twoPhaseWavetrain A k ω x t * starRingEnd ℂ (twoPhaseWavetrain A k ω x t) =
      ((Complex.normSq A : ℝ) : ℂ) by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
        twoPhaseWavetrain_normSq]]
  simp [Complex.mul_im]

private lemma twoPhaseWavetrain_deriv_x_normSq (A : ℂ) (k ω x t : ℝ) :
    Complex.normSq (deriv (fun ξ ↦ twoPhaseWavetrain A k ω ξ t) x) =
      k ^ 2 * Complex.normSq A := by
  rw [twoPhaseWavetrain_deriv_x, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I,
    one_mul, Complex.normSq_ofReal, twoPhaseWavetrain_normSq]
  ring

/-- Evaluating the CNLS Lagrangian density on a two-phase wavetrain gives the averaged Lagrangian
identically at every spacetime point `(x, t)`. -/
theorem cnlsLagrangianDensity_twoPhase_eq (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ : ℝ)
    (A₁ A₂ : ℂ) (x t : ℝ) :
    cnlsLagrangianDensity α₁ α₂ β₁₁ β₁₂ β₂₂
        (twoPhaseWavetrain A₁ k₁ ω₁) (twoPhaseWavetrain A₂ k₂ ω₂) x t =
      cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂
        ω₁ k₁ (Complex.normSq A₁) ω₂ k₂ (Complex.normSq A₂) := by
  rw [cnlsLagrangianDensity_apply, cnlsAveragedLagrangian_apply, twoPhaseWavetrain_time_im,
    twoPhaseWavetrain_time_im, twoPhaseWavetrain_deriv_x_normSq, twoPhaseWavetrain_deriv_x_normSq,
    twoPhaseWavetrain_normSq, twoPhaseWavetrain_normSq]
  ring

/-- Phase-averaging the CNLS Lagrangian density over shifted wavetrain phases on `[0, 2π]²`
(as well as over a spatial shift) equals `cnlsAveragedLagrangian`. -/
theorem phaseAvg_cnlsLagrangianDensity_twoPhase_eq (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ : ℝ)
    (A₁ A₂ : ℂ) (x t : ℝ) :
    phaseAvg (fun θ ↦ cnlsLagrangianDensity α₁ α₂ β₁₁ β₁₂ β₂₂
        (twoPhaseWavetrain A₁ k₁ ω₁) (twoPhaseWavetrain A₂ k₂ ω₂) (x + θ) t) =
        cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂
          ω₁ k₁ (Complex.normSq A₁) ω₂ k₂ (Complex.normSq A₂) ∧
      phaseAvg (fun θ₁ ↦ phaseAvg (fun θ₂ ↦ cnlsLagrangianDensity α₁ α₂ β₁₁ β₁₂ β₂₂
        (fun ξ s ↦ A₁ * Complex.exp (Complex.I * ((k₁ * ξ - ω₁ * s + θ₁ : ℝ) : ℂ)))
        (fun ξ s ↦ A₂ * Complex.exp (Complex.I * ((k₂ * ξ - ω₂ * s + θ₂ : ℝ) : ℂ))) x t)) =
        cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂
          ω₁ k₁ (Complex.normSq A₁) ω₂ k₂ (Complex.normSq A₂) := by
  have hshift : ∀ (A : ℂ) (k ω θ : ℝ),
      (fun ξ s ↦ A * Complex.exp (Complex.I * ((k * ξ - ω * s + θ : ℝ) : ℂ))) =
        twoPhaseWavetrain (A * Complex.exp (Complex.I * (θ : ℂ))) k ω := fun A k ω θ ↦ by
    ext ξ s; rw [twoPhaseWavetrain_apply, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hnorm : ∀ (A : ℂ) (θ : ℝ),
      Complex.normSq (A * Complex.exp (Complex.I * (θ : ℂ))) = Complex.normSq A := fun A θ ↦ by
    have hexp : Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
    rw [Complex.normSq_mul, mul_comm Complex.I, hexp, mul_one]
  refine ⟨?_, ?_⟩
  · simp only [cnlsLagrangianDensity_twoPhase_eq, phaseAvg_const]
  · simp only [hshift, cnlsLagrangianDensity_twoPhase_eq, hnorm, phaseAvg_const]

private lemma hasDerivAt_cnls_var {f : ℝ → ℝ} (c₂ c₁ c₀ x : ℝ)
    (hf : ∀ y, f y = c₂ * y ^ 2 + c₁ * y + c₀) : HasDerivAt f (2 * c₂ * x + c₁) x := by
  have h2 : HasDerivAt (fun y : ℝ ↦ c₂ * y ^ 2) (2 * c₂ * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul c₂ using 1; simp only [Nat.cast_ofNat]; ring
  have h1 : HasDerivAt (fun y : ℝ ↦ c₁ * y) c₁ x := by simpa using (hasDerivAt_id x).const_mul c₁
  rw [show f = fun y ↦ c₂ * y ^ 2 + c₁ * y + c₀ from funext hf]
  exact (h2.fun_add h1).add_const c₀

/-- Exact derivative `HasDerivAt` of `cnlsAveragedLagrangian` with respect to `I₁`. -/
theorem hasDerivAt_cnlsAveragedLagrangian_I₁ (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k₂ I₂ : ℝ) :
    HasDerivAt (fun I ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I ω₂ k₂ I₂)
      (2 * ω₁ - α₁ * k₁ ^ 2 + β₁₁ * I₁ + β₁₂ * I₂) I₁ :=
  (hasDerivAt_cnls_var ((1 / 2 : ℝ) * β₁₁) (2 * ω₁ - α₁ * k₁ ^ 2 + β₁₂ * I₂)
    ((2 * ω₂ - α₂ * k₂ ^ 2) * I₂ + (1 / 2 : ℝ) * β₂₂ * I₂ ^ 2) I₁
    (fun I ↦ by rw [cnlsAveragedLagrangian_apply]; ring)).congr_deriv (by ring)

/-- Partial derivative `∂_{I₁} ℒ = 2 ω₁ - α₁ k₁² + β₁₁ I₁ + β₁₂ I₂`. -/
theorem cnlsAveragedLagrangian_deriv_I₁ (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k₂ I₂ : ℝ) :
    deriv (fun I ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I ω₂ k₂ I₂) I₁ =
      2 * ω₁ - α₁ * k₁ ^ 2 + β₁₁ * I₁ + β₁₂ * I₂ :=
  (hasDerivAt_cnlsAveragedLagrangian_I₁ ..).deriv

/-- Exact derivative `HasDerivAt` of `cnlsAveragedLagrangian` with respect to `I₂`. -/
theorem hasDerivAt_cnlsAveragedLagrangian_I₂ (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k₂ I₂ : ℝ) :
    HasDerivAt (fun I ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k₂ I)
      (2 * ω₂ - α₂ * k₂ ^ 2 + β₁₂ * I₁ + β₂₂ * I₂) I₂ :=
  (hasDerivAt_cnls_var ((1 / 2 : ℝ) * β₂₂) (2 * ω₂ - α₂ * k₂ ^ 2 + β₁₂ * I₁)
    ((2 * ω₁ - α₁ * k₁ ^ 2) * I₁ + (1 / 2 : ℝ) * β₁₁ * I₁ ^ 2) I₂
    (fun I ↦ by rw [cnlsAveragedLagrangian_apply]; ring)).congr_deriv (by ring)

/-- Partial derivative `∂_{I₂} ℒ = 2 ω₂ - α₂ k₂² + β₁₂ I₁ + β₂₂ I₂`. -/
theorem cnlsAveragedLagrangian_deriv_I₂ (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k₂ I₂ : ℝ) :
    deriv (fun I ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k₂ I) I₂ =
      2 * ω₂ - α₂ * k₂ ^ 2 + β₁₂ * I₁ + β₂₂ * I₂ :=
  (hasDerivAt_cnlsAveragedLagrangian_I₂ ..).deriv

/-- Euler–Lagrange amplitude stationarity `∂_{I₁} ℒ = 0 ∧ ∂_{I₂} ℒ = 0` at `I_j = |A_j|²` is
equivalent to the CNLS nonlinear dispersion relations. -/
theorem cnlsAveragedLagrangian_stationary_iff
    (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ ω₂ k₂ : ℝ) (A₁ A₂ : ℂ) :
    deriv (fun I ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂
        ω₁ k₁ I ω₂ k₂ (Complex.normSq A₂)) (Complex.normSq A₁) = 0 ∧
      deriv (fun I ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂
        ω₁ k₁ (Complex.normSq A₁) ω₂ k₂ I) (Complex.normSq A₂) = 0 ↔
      cnlsNonlinearDispersion α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ ω₂ k₁ k₂ A₁ A₂ := by
  rw [cnlsAveragedLagrangian_deriv_I₁, cnlsAveragedLagrangian_deriv_I₂,
    cnlsNonlinearDispersion_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Exact derivative `HasDerivAt` of `cnlsAveragedLagrangian` with respect to `ω₁`. -/
theorem hasDerivAt_cnlsAveragedLagrangian_omega₁ (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k₂ I₂ : ℝ) :
    HasDerivAt (fun ω ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂ ω k₁ I₁ ω₂ k₂ I₂)
      (2 * I₁) ω₁ :=
  (hasDerivAt_cnls_var 0 (2 * I₁) (-(α₁ * k₁ ^ 2 * I₁) + (2 * ω₂ - α₂ * k₂ ^ 2) * I₂ +
    (1 / 2 : ℝ) * β₁₁ * I₁ ^ 2 + (1 / 2 : ℝ) * β₂₂ * I₂ ^ 2 + β₁₂ * I₁ * I₂) ω₁
    (fun ω ↦ by rw [cnlsAveragedLagrangian_apply]; ring)).congr_deriv (by ring)

/-- Partial derivative `∂_{ω₁} ℒ = 2 I₁`. -/
theorem cnlsAveragedLagrangian_deriv_omega₁ (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k₂ I₂ : ℝ) :
    deriv (fun ω ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂ ω k₁ I₁ ω₂ k₂ I₂) ω₁ = 2 * I₁ :=
  (hasDerivAt_cnlsAveragedLagrangian_omega₁ ..).deriv

/-- Exact derivative `HasDerivAt` of `cnlsAveragedLagrangian` with respect to `ω₂`. -/
theorem hasDerivAt_cnlsAveragedLagrangian_omega₂ (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k₂ I₂ : ℝ) :
    HasDerivAt (fun ω ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω k₂ I₂)
      (2 * I₂) ω₂ :=
  (hasDerivAt_cnls_var 0 (2 * I₂) ((2 * ω₁ - α₁ * k₁ ^ 2) * I₁ - α₂ * k₂ ^ 2 * I₂ +
    (1 / 2 : ℝ) * β₁₁ * I₁ ^ 2 + (1 / 2 : ℝ) * β₂₂ * I₂ ^ 2 + β₁₂ * I₁ * I₂) ω₂
    (fun ω ↦ by rw [cnlsAveragedLagrangian_apply]; ring)).congr_deriv (by ring)

/-- Partial derivative `∂_{ω₂} ℒ = 2 I₂`. -/
theorem cnlsAveragedLagrangian_deriv_omega₂ (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k₂ I₂ : ℝ) :
    deriv (fun ω ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω k₂ I₂) ω₂ = 2 * I₂ :=
  (hasDerivAt_cnlsAveragedLagrangian_omega₂ ..).deriv

/-- Exact derivative `HasDerivAt` of `cnlsAveragedLagrangian` with respect to `k₁`. -/
theorem hasDerivAt_cnlsAveragedLagrangian_k₁ (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k₂ I₂ : ℝ) :
    HasDerivAt (fun k ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k I₁ ω₂ k₂ I₂)
      (-2 * α₁ * k₁ * I₁) k₁ :=
  (hasDerivAt_cnls_var (-α₁ * I₁) 0 (2 * ω₁ * I₁ + (2 * ω₂ - α₂ * k₂ ^ 2) * I₂ +
    (1 / 2 : ℝ) * β₁₁ * I₁ ^ 2 + (1 / 2 : ℝ) * β₂₂ * I₂ ^ 2 + β₁₂ * I₁ * I₂) k₁
    (fun k ↦ by rw [cnlsAveragedLagrangian_apply]; ring)).congr_deriv (by ring)

/-- Partial derivative `∂_{k₁} ℒ = -2 α₁ k₁ I₁`. -/
theorem cnlsAveragedLagrangian_deriv_k₁ (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k₂ I₂ : ℝ) :
    deriv (fun k ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k I₁ ω₂ k₂ I₂) k₁ =
      -2 * α₁ * k₁ * I₁ :=
  (hasDerivAt_cnlsAveragedLagrangian_k₁ ..).deriv

/-- Exact derivative `HasDerivAt` of `cnlsAveragedLagrangian` with respect to `k₂`. -/
theorem hasDerivAt_cnlsAveragedLagrangian_k₂ (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k₂ I₂ : ℝ) :
    HasDerivAt (fun k ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k I₂)
      (-2 * α₂ * k₂ * I₂) k₂ :=
  (hasDerivAt_cnls_var (-α₂ * I₂) 0 ((2 * ω₁ - α₁ * k₁ ^ 2) * I₁ + 2 * ω₂ * I₂ +
    (1 / 2 : ℝ) * β₁₁ * I₁ ^ 2 + (1 / 2 : ℝ) * β₂₂ * I₂ ^ 2 + β₁₂ * I₁ * I₂) k₂
    (fun k ↦ by rw [cnlsAveragedLagrangian_apply]; ring)).congr_deriv (by ring)

/-- Partial derivative `∂_{k₂} ℒ = -2 α₂ k₂ I₂`. -/
theorem cnlsAveragedLagrangian_deriv_k₂ (α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k₂ I₂ : ℝ) :
    deriv (fun k ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂ ω₁ k₁ I₁ ω₂ k I₂) k₂ =
      -2 * α₂ * k₂ * I₂ :=
  (hasDerivAt_cnlsAveragedLagrangian_k₂ ..).deriv

private lemma cnls_component_mass {I k : ℝ → ℝ → ℝ} {α t x : ℝ}
    (hk_x : DifferentiableAt ℝ (k t) x)
    (hI_t : DifferentiableAt ℝ (fun s ↦ I s x) t) (hI_x : DifferentiableAt ℝ (I t) x)
    (haction : deriv (fun s ↦ 2 * I s x) t - deriv (fun y ↦ -2 * α * k t y * I t y) x = 0) :
    let h : ℝ → ℝ → ℝ := fun s y ↦ (1 / 2 : ℝ) * I s y
    let u : ℝ → ℝ → ℝ := fun s y ↦ α * k s y
    deriv (fun s ↦ h s x) t + deriv (fun y ↦ h t y * u t y) x = 0 ∧
      deriv (fun s ↦ h s x) t + h t x * deriv (u t) x + u t x * deriv (h t) x = 0 := by
  intro h u
  have hh_t := (hI_t.hasDerivAt.const_mul (1 / 2 : ℝ)).differentiableAt
  have hh_x := (hI_x.hasDerivAt.const_mul (1 / 2 : ℝ)).differentiableAt
  have hu_x := (hk_x.hasDerivAt.const_mul α).differentiableAt
  have hmass : deriv (fun s ↦ h s x) t + deriv (fun y ↦ h t y * u t y) x = 0 := by
    rw [show (fun s ↦ 2 * I s x) = fun s ↦ 4 * h s x from funext fun s ↦ by dsimp [h]; ring,
      show (fun y ↦ -2 * α * k t y * I t y) = fun y ↦ -(4 * (h t y * u t y)) from
        funext fun y ↦ by dsimp [h, u]; ring,
      (hh_t.hasDerivAt.const_mul 4).deriv,
      (((hh_x.fun_mul hu_x).hasDerivAt.const_mul 4).fun_neg).deriv] at haction
    linarith
  refine ⟨hmass, ?_⟩
  rw [← PDE.ShallowWater.mass_continuity_eq_prim hh_x hu_x]; exact hmass

private lemma cnls_component_momentum {k ω I₁ I₂ : ℝ → ℝ → ℝ} {α βs βc t x : ℝ}
    (hk_t : DifferentiableAt ℝ (fun s ↦ k s x) t) (hk_x : DifferentiableAt ℝ (k t) x)
    (hI₁_t : DifferentiableAt ℝ (fun s ↦ I₁ s x) t)
    (hI₁_x : DifferentiableAt ℝ (I₁ t) x) (hI₂_x : DifferentiableAt ℝ (I₂ t) x)
    (hdisp : ∀ y, 2 * ω t y = α * k t y ^ 2 - βs * I₁ t y - βc * I₂ t y)
    (hwaves : deriv (fun s ↦ k s x) t + deriv (ω t) x = 0)
    (hmass : deriv (fun s ↦ (1 / 2 : ℝ) * I₁ s x) t +
      deriv (fun y ↦ ((1 / 2 : ℝ) * I₁ t y) * (α * k t y)) x = 0) :
    let h₁ : ℝ → ℝ → ℝ := fun s y ↦ (1 / 2 : ℝ) * I₁ s y
    let h₂ : ℝ → ℝ → ℝ := fun s y ↦ (1 / 2 : ℝ) * I₂ s y
    let u : ℝ → ℝ → ℝ := fun s y ↦ α * k s y
    let g : ℝ := -α * βs
    deriv (fun s ↦ u s x) t + u t x * deriv (u t) x + g * deriv (h₁ t) x =
        α * βc * deriv (h₂ t) x ∧
      deriv (fun s ↦ h₁ s x * u s x) t +
        deriv (fun y ↦ h₁ t y * u t y ^ 2 + g / 2 * h₁ t y ^ 2) x =
          α * βc * h₁ t x * deriv (h₂ t) x := by
  intro h₁ h₂ u g
  have hh₁_t := (hI₁_t.hasDerivAt.const_mul (1 / 2 : ℝ)).differentiableAt
  have hh₁_x := (hI₁_x.hasDerivAt.const_mul (1 / 2 : ℝ)).differentiableAt
  have hh₂_x := (hI₂_x.hasDerivAt.const_mul (1 / 2 : ℝ)).differentiableAt
  have hu_t := (hk_t.hasDerivAt.const_mul α).differentiableAt
  have hu_x := (hk_x.hasDerivAt.const_mul α).differentiableAt
  have hdω : HasDerivAt (ω t)
      (α * k t x * deriv (k t) x - (βs * deriv (h₁ t) x + βc * deriv (h₂ t) x)) x := by
    rw [show ω t = fun y ↦ (1 / 2 : ℝ) * (α * k t y ^ 2) - (βs * h₁ t y + βc * h₂ t y) from
      funext fun y ↦ by dsimp [h₁, h₂]; linarith [hdisp y]]
    have hsq : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * (α * k t y ^ 2))
        (α * k t x * deriv (k t) x) x := by
      convert ((hk_x.hasDerivAt.fun_pow 2).const_mul α).const_mul (1 / 2 : ℝ) using 1; ring
    exact hsq.fun_sub ((hh₁_x.hasDerivAt.const_mul βs).fun_add (hh₂_x.hasDerivAt.const_mul βc))
  have hmom : deriv (fun s ↦ u s x) t + u t x * deriv (u t) x + g * deriv (h₁ t) x =
      α * βc * deriv (h₂ t) x := by
    have hkw := congrArg (fun z ↦ α * z) hwaves
    rw [hdω.deriv, (hk_t.hasDerivAt.const_mul α).deriv, (hk_x.hasDerivAt.const_mul α).deriv] at *
    dsimp [u, g]; linarith
  exact ⟨hmom, by
    rw [PDE.ShallowWater.momentum_flux_div_decomp g hh₁_t hu_t hh₁_x hu_x, hmass, hmom]; ring⟩

/-- Equivalence between the two-phase CNLS Whitham modulation equations and the coupled
one-dimensional shallow-water equations: given spacetime fields `k₁, k₂, ω₁, ω₂, I₁, I₂`
satisfying amplitude stationarity (`∂_{I_j} ℒ = 0`), wave-action conservation
`(ℒ_{ω_j})_t - (ℒ_{k_j})_x = 0`, and conservation of waves `(k_j)_t + (ω_j)_x = 0`, the remapped
depths `h_j := (1 / 2) I_j` and group velocities `u_j := α_j k_j` satisfy both coupled
shallow-water systems with modified gravities `g₁ = -α₁ β₁₁` and `g₂ = -α₂ β₂₂`, as well as
the primitive mass-continuity identities and conservative `PDE.ShallowWater` momentum flux
balance laws. -/
theorem cnls_wme_to_coupled_shallowWater {k₁ k₂ ω₁ ω₂ I₁ I₂ : ℝ → ℝ → ℝ}
    {α₁ α₂ β₁₁ β₁₂ β₂₂ t x : ℝ}
    (hk₁_t : DifferentiableAt ℝ (fun s ↦ k₁ s x) t) (hk₁_x : DifferentiableAt ℝ (k₁ t) x)
    (hk₂_t : DifferentiableAt ℝ (fun s ↦ k₂ s x) t) (hk₂_x : DifferentiableAt ℝ (k₂ t) x)
    (hI₁_t : DifferentiableAt ℝ (fun s ↦ I₁ s x) t) (hI₁_x : DifferentiableAt ℝ (I₁ t) x)
    (hI₂_t : DifferentiableAt ℝ (fun s ↦ I₂ s x) t) (hI₂_x : DifferentiableAt ℝ (I₂ t) x)
    (hdisp₁ : ∀ y, deriv (fun I ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂
      (ω₁ t y) (k₁ t y) I (ω₂ t y) (k₂ t y) (I₂ t y)) (I₁ t y) = 0)
    (hdisp₂ : ∀ y, deriv (fun I ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂
      (ω₁ t y) (k₁ t y) (I₁ t y) (ω₂ t y) (k₂ t y) I) (I₂ t y) = 0)
    (haction₁ : deriv (fun s ↦ deriv (fun ω ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂
        ω (k₁ s x) (I₁ s x) (ω₂ s x) (k₂ s x) (I₂ s x)) (ω₁ s x)) t -
      deriv (fun y ↦ deriv (fun k ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂
        (ω₁ t y) k (I₁ t y) (ω₂ t y) (k₂ t y) (I₂ t y)) (k₁ t y)) x = 0)
    (haction₂ : deriv (fun s ↦ deriv (fun ω ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂
        (ω₁ s x) (k₁ s x) (I₁ s x) ω (k₂ s x) (I₂ s x)) (ω₂ s x)) t -
      deriv (fun y ↦ deriv (fun k ↦ cnlsAveragedLagrangian α₁ α₂ β₁₁ β₁₂ β₂₂
        (ω₁ t y) (k₁ t y) (I₁ t y) (ω₂ t y) k (I₂ t y)) (k₂ t y)) x = 0)
    (hwaves₁ : deriv (fun s ↦ k₁ s x) t + deriv (ω₁ t) x = 0)
    (hwaves₂ : deriv (fun s ↦ k₂ s x) t + deriv (ω₂ t) x = 0) :
    let h₁ : ℝ → ℝ → ℝ := fun s y ↦ (1 / 2 : ℝ) * I₁ s y
    let h₂ : ℝ → ℝ → ℝ := fun s y ↦ (1 / 2 : ℝ) * I₂ s y
    let u₁ : ℝ → ℝ → ℝ := fun s y ↦ α₁ * k₁ s y
    let u₂ : ℝ → ℝ → ℝ := fun s y ↦ α₂ * k₂ s y
    let g₁ : ℝ := -α₁ * β₁₁
    let g₂ : ℝ := -α₂ * β₂₂
    (deriv (fun s ↦ h₁ s x) t + deriv (fun y ↦ h₁ t y * u₁ t y) x = 0 ∧
      deriv (fun s ↦ h₁ s x) t + h₁ t x * deriv (u₁ t) x + u₁ t x * deriv (h₁ t) x = 0 ∧
      deriv (fun s ↦ u₁ s x) t + u₁ t x * deriv (u₁ t) x + g₁ * deriv (h₁ t) x =
        α₁ * β₁₂ * deriv (h₂ t) x ∧
      deriv (fun s ↦ h₁ s x * u₁ s x) t +
        deriv (fun y ↦ h₁ t y * u₁ t y ^ 2 + g₁ / 2 * h₁ t y ^ 2) x =
          α₁ * β₁₂ * h₁ t x * deriv (h₂ t) x) ∧
    (deriv (fun s ↦ h₂ s x) t + deriv (fun y ↦ h₂ t y * u₂ t y) x = 0 ∧
      deriv (fun s ↦ h₂ s x) t + h₂ t x * deriv (u₂ t) x + u₂ t x * deriv (h₂ t) x = 0 ∧
      deriv (fun s ↦ u₂ s x) t + u₂ t x * deriv (u₂ t) x + g₂ * deriv (h₂ t) x =
        α₂ * β₁₂ * deriv (h₁ t) x ∧
      deriv (fun s ↦ h₂ s x * u₂ s x) t +
        deriv (fun y ↦ h₂ t y * u₂ t y ^ 2 + g₂ / 2 * h₂ t y ^ 2) x =
          α₂ * β₁₂ * h₂ t x * deriv (h₁ t) x) := by
  have hact₁ := haction₁; simp only [cnlsAveragedLagrangian_deriv_omega₁,
    cnlsAveragedLagrangian_deriv_k₁] at hact₁
  have hact₂ := haction₂; simp only [cnlsAveragedLagrangian_deriv_omega₂,
    cnlsAveragedLagrangian_deriv_k₂] at hact₂
  have hd₁ : ∀ y, 2 * ω₁ t y = α₁ * k₁ t y ^ 2 - β₁₁ * I₁ t y - β₁₂ * I₂ t y := fun y ↦ by
    have hy := hdisp₁ y; rw [cnlsAveragedLagrangian_deriv_I₁] at hy; linarith
  have hd₂ : ∀ y, 2 * ω₂ t y = α₂ * k₂ t y ^ 2 - β₂₂ * I₂ t y - β₁₂ * I₁ t y := fun y ↦ by
    have hy := hdisp₂ y; rw [cnlsAveragedLagrangian_deriv_I₂] at hy; linarith
  rcases cnls_component_mass hk₁_x hI₁_t hI₁_x hact₁ with ⟨hm₁, hm₁p⟩
  rcases cnls_component_mass hk₂_x hI₂_t hI₂_x hact₂ with ⟨hm₂, hm₂p⟩
  rcases cnls_component_momentum hk₁_t hk₁_x hI₁_t hI₁_x hI₂_x hd₁ hwaves₁ hm₁ with ⟨hp₁, hc₁⟩
  rcases cnls_component_momentum hk₂_t hk₂_x hI₂_t hI₂_x hI₁_x hd₂ hwaves₂ hm₂ with ⟨hp₂, hc₂⟩
  exact ⟨⟨hm₁, hm₁p, hp₁, hc₁⟩, ⟨hm₂, hm₂p, hp₂, hc₂⟩⟩

/-- Canonical `PDE.ShallowWater` conservative flux and state-map specialization for the two
coupled CNLS wave-modulation components whenever both depths are nonzero. -/
theorem cnls_wme_to_coupled_swFlux {k₁ k₂ I₁ I₂ : ℝ → ℝ → ℝ}
    {α₁ α₂ β₁₁ β₂₂ t x : ℝ} (hI₁ : I₁ t x ≠ 0) (hI₂ : I₂ t x ≠ 0) :
    let h₁ : ℝ := (1 / 2 : ℝ) * I₁ t x; let h₂ : ℝ := (1 / 2 : ℝ) * I₂ t x
    let u₁ : ℝ := α₁ * k₁ t x; let u₂ : ℝ := α₂ * k₂ t x
    let g₁ : ℝ := -α₁ * β₁₁; let g₂ : ℝ := -α₂ * β₂₂
    PDE.ShallowWater.swFlux g₁ (PDE.ShallowWater.primToCons ![h₁, u₁]) =
        ![h₁ * u₁, h₁ * u₁ ^ 2 + g₁ / 2 * h₁ ^ 2] ∧
      PDE.ShallowWater.swFlux g₂ (PDE.ShallowWater.primToCons ![h₂, u₂]) =
        ![h₂ * u₂, h₂ * u₂ ^ 2 + g₂ / 2 * h₂ ^ 2] ∧
      PDE.ShallowWater.consToPrim (PDE.ShallowWater.primToCons ![h₁, u₁]) = ![h₁, u₁] ∧
      PDE.ShallowWater.consToPrim (PDE.ShallowWater.primToCons ![h₂, u₂]) = ![h₂, u₂] := by
  intro h₁ h₂ u₁ u₂ g₁ g₂
  have hh₁ : h₁ ≠ 0 := mul_ne_zero (by norm_num) hI₁
  have hh₂ : h₂ ≠ 0 := mul_ne_zero (by norm_num) hI₂
  exact ⟨PDE.ShallowWater.swFlux_primToCons g₁ (V := ![h₁, u₁]) hh₁,
    PDE.ShallowWater.swFlux_primToCons g₂ (V := ![h₂, u₂]) hh₂,
    PDE.ShallowWater.consToPrim_primToCons (V := ![h₁, u₁]) hh₁,
    PDE.ShallowWater.consToPrim_primToCons (V := ![h₂, u₂]) hh₂⟩

/-- Non-vacuity witness for `cnls_wme_to_coupled_shallowWater`: explicit polynomial modulation
fields with nonzero parameters (`β₁₁ β₂₂ - β₁₂² ≠ 0`), strictly positive depths, and nonzero
gradients satisfy all stationarity, wave-action, and wave-conservation hypotheses, and hence
satisfy the coupled shallow-water system. -/
theorem cnls_wme_coupled_witness :
    let α₁ : ℝ := 1; let α₂ : ℝ := 1; let β₁₁ : ℝ := 2; let β₁₂ : ℝ := 1; let β₂₂ : ℝ := 2
    let k₁ : ℝ → ℝ → ℝ := fun s _ ↦ 3 * s; let k₂ : ℝ → ℝ → ℝ := fun s _ ↦ 3 * s
    let I₁ : ℝ → ℝ → ℝ := fun s y ↦ 2 * y - 3 * s ^ 2 + 20
    let I₂ : ℝ → ℝ → ℝ := fun s y ↦ 2 * y - 3 * s ^ 2 + 20
    let ω₁ : ℝ → ℝ → ℝ := fun s y ↦ 9 * s ^ 2 - 3 * y - 30
    let ω₂ : ℝ → ℝ → ℝ := fun s y ↦ 9 * s ^ 2 - 3 * y - 30
    let t : ℝ := 1; let x : ℝ := 0
    (0 < (1 / 2 : ℝ) * I₁ t x ∧ 0 < (1 / 2 : ℝ) * I₂ t x) ∧
      deriv (I₁ t) x ≠ 0 ∧ deriv (fun s ↦ k₁ s x) t ≠ 0 ∧
      deriv (fun s ↦ k₁ s x) t + deriv (ω₁ t) x = 0 ∧
      deriv (fun s ↦ k₂ s x) t + deriv (ω₂ t) x = 0 ∧
      deriv (fun s ↦ (1 / 2 : ℝ) * I₁ s x) t +
        deriv (fun y ↦ ((1 / 2 : ℝ) * I₁ t y) * (α₁ * k₁ t y)) x = 0 ∧
      deriv (fun s ↦ α₁ * k₁ s x) t + (α₁ * k₁ t x) * deriv (fun y ↦ α₁ * k₁ t y) x +
        (-α₁ * β₁₁) * deriv (fun y ↦ (1 / 2 : ℝ) * I₁ t y) x =
          α₁ * β₁₂ * deriv (fun y ↦ (1 / 2 : ℝ) * I₂ t y) x ∧
      deriv (fun s ↦ (1 / 2 : ℝ) * I₂ s x) t +
        deriv (fun y ↦ ((1 / 2 : ℝ) * I₂ t y) * (α₂ * k₂ t y)) x = 0 ∧
      deriv (fun s ↦ α₂ * k₂ s x) t + (α₂ * k₂ t x) * deriv (fun y ↦ α₂ * k₂ t y) x +
        (-α₂ * β₂₂) * deriv (fun y ↦ (1 / 2 : ℝ) * I₂ t y) x =
          α₂ * β₁₂ * deriv (fun y ↦ (1 / 2 : ℝ) * I₁ t y) x := by
  intro α₁ α₂ β₁₁ β₁₂ β₂₂ k₁ k₂ I₁ I₂ ω₁ ω₂ t x
  have hk_t : DifferentiableAt ℝ (fun s ↦ k₁ s x) t :=
    ((hasDerivAt_id t).const_mul 3).differentiableAt
  have hk_x : DifferentiableAt ℝ (k₁ t) x := differentiableAt_const (3 * t)
  have hI_t : DifferentiableAt ℝ (fun s ↦ I₁ s x) t :=
    (hasDerivAt_cnls_var (-3) 0 (2 * x + 20) t (fun s ↦ by dsimp [I₁]; ring)).differentiableAt
  have hI_x_d : HasDerivAt (I₁ t) 2 x :=
    (hasDerivAt_cnls_var 0 2 (-3 * t ^ 2 + 20) x (fun y ↦ by dsimp [I₁]; ring)).congr_deriv
      (by ring)
  have hact_core : deriv (fun s ↦ 2 * I₁ s x) t -
      deriv (fun y ↦ -2 * α₁ * k₁ t y * I₁ t y) x = 0 := by
    rw [(hasDerivAt_cnls_var (-6) 0 (4 * x + 40) t (fun s ↦ by dsimp [I₁]; ring)).deriv,
      (hasDerivAt_cnls_var 0 (-12 * t) (-6 * t * (-3 * t ^ 2 + 20)) x
        (fun y ↦ by dsimp [α₁, k₁, I₁]; ring)).deriv]
    ring
  have hdkt : HasDerivAt (fun s ↦ k₁ s x) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
  have hwaves : deriv (fun s ↦ k₁ s x) t + deriv (ω₁ t) x = 0 := by
    rw [hdkt.deriv, (hasDerivAt_cnls_var 0 (-3) (9 * t ^ 2 - 30) x
      (fun y ↦ by dsimp [ω₁]; ring)).deriv]
    ring
  have hswe := @cnls_wme_to_coupled_shallowWater k₁ k₂ ω₁ ω₂ I₁ I₂ α₁ α₂ β₁₁ β₁₂ β₂₂ t x
    hk_t hk_x hk_t hk_x hI_t hI_x_d.differentiableAt hI_t hI_x_d.differentiableAt
    (fun y ↦ by rw [cnlsAveragedLagrangian_deriv_I₁]; dsimp [α₁, β₁₁, β₁₂, k₁, I₁, I₂, ω₁]; ring)
    (fun y ↦ by rw [cnlsAveragedLagrangian_deriv_I₂]; dsimp [α₂, β₁₂, β₂₂, k₂, I₁, I₂, ω₂]; ring)
    (by simpa only [cnlsAveragedLagrangian_deriv_omega₁, cnlsAveragedLagrangian_deriv_k₁]
      using hact_core)
    (by simpa only [cnlsAveragedLagrangian_deriv_omega₂, cnlsAveragedLagrangian_deriv_k₂]
      using hact_core)
    hwaves hwaves
  refine ⟨⟨by dsimp [I₁, t, x]; norm_num, by dsimp [I₂, t, x]; norm_num⟩,
    by rw [hI_x_d.deriv]; norm_num, by rw [hdkt.deriv]; norm_num,
    hwaves, hwaves, hswe.1.1, hswe.1.2.2.1, hswe.2.1, hswe.2.2.2.1⟩

end CNLSAppendix

end

end Papers.arxiv_2203_04033
