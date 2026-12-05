module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Trivedi, Ram Singh, Anushaya
   Mohapatra, "The evolutionary stability of partial migration with Allee effects",
   arXiv:2203.00321 (v1), https://arxiv.org/abs/2203.00321. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Papers.arxiv_2203_00321.Defs

import PaperLib.Analysis.Complex.QuarticJury
import PaperLib.Analysis.ODE.QuarticRouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Coupled Darwinian Dynamics, ESS Formula, and Quartic Linearization

Formalizes the coupled four-dimensional Darwinian population-trait dynamical system, the
equivalence between the log-dominant-eigenvalue Lande fitness gradient and the basic reproduction
gradient, the explicit candidate evolutionarily stable allocation strategy `φ*`, uniqueness of
the positive Darwinian equilibrium for nonzero evolutionary speed `σ² ≠ 0`, and the `4 × 4`
Jacobian characteristic polynomial and Schur local asymptotic stability for small positive `σ²`
in Trivedi, Singh, and Mohapatra (`arXiv:2203.00321v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_00321.darwinianPop`, `Papers.arxiv_2203_00321.darwinianPhi`,
  `Papers.arxiv_2203_00321.darwinianState`: projections and embedding between `(Fin 3 → ℝ) × ℝ`
  and the canonical four-dimensional state space `Fin 4 → ℝ`.
* `Papers.arxiv_2203_00321.individualFitness`,
  `Papers.arxiv_2203_00321.hasDerivAt_individualFitness`,
  `Papers.arxiv_2203_00321.darwinianStep`,
  `Papers.arxiv_2203_00321.darwinianStep_eq_fitnessGradient_of_r0_pos`: individual fitness
  `ln √R₀(x, v)`, its strategy derivative, and equivalence of the fitness-gradient and `R₀`-ratio
  Darwinian update equations.
* `Papers.arxiv_2203_00321.essRatio`, `Papers.arxiv_2203_00321.essStrategy`,
  `Papers.arxiv_2203_00321.essStrategy_mem_Ioo`,
  `Papers.arxiv_2203_00321.darwinianFixedPoints_eq_singleton`: explicit allocation formula `φ*`,
  equilibrium stage abundances, and uniqueness of the positive Darwinian equilibrium for `σ² ≠ 0`.
* `Papers.arxiv_2203_00321.darwinianJacobian`,
  `Papers.arxiv_2203_00321.hasFDerivAt_darwinianStep_at_ess`,
  `Papers.arxiv_2203_00321.charpoly_darwinianJacobian`,
  `Papers.arxiv_2203_00321.darwinian_eval_one_coeff_eq`,
  `Papers.arxiv_2203_00321.darwinian_eval_one_coeff_pos`, and
  `Papers.arxiv_2203_00321.exists_pos_sigma_isDiscreteLocallyAsymptoticallyStable_darwinianStep`
  give the Fréchet linearization, quartic characteristic polynomial, unit-root perturbation
  positivity, and local asymptotic stability of `(x*(φ*), φ*)` for sufficiently small `σ² > 0`.

## Source correspondence

Corresponds to `PM-Allee-Effect-Ess-V2.tex` (`arXiv:2203.00321v1`),
Section 3 and Appendix:
* , , , , :
  `darwinianPop`, `darwinianPhi`, `darwinianState`, `individualFitness`,
  `hasDerivAt_individualFitness`, `darwinianStep`, `darwinianStep_eq_fitnessGradient_of_r0_pos`.
* , , , :
  `essRatio`, `essStrategy`, `essStrategy_mem_Ioo`, `upperEggEquilibrium_essStrategy`,
  `darwinianFixedPoints_eq_singleton`, `existsUnique_pos_darwinianFixedPoint`.
* ,  (Appendix):
  `darwinianJacobian`, `hasFDerivAt_darwinianStep_at_ess`, `charpoly_darwinianJacobian`,
  `darwinian_eval_one_coeff_eq`, `darwinian_eval_one_coeff_pos`, `darwinian_pop_trace_sq_mem_Ioo`,
  `exists_pos_sigma_isDiscreteLocallyAsymptoticallyStable_darwinianStep`.

## Formalization Notes

None (the Appendix display omits the positive scalar `(1 / 2) x*₁` in `K - u`, leaving strict
positivity `0 < K - u` unchanged; see `darwinian_eval_one_coeff_eq`).
-/

public section

namespace Papers.arxiv_2203_00321

open Filter Matrix Polynomial Topology

/-! ### 1. Four-Dimensional Darwinian State Space, Fitness Gradient, and Coupled Map -/

/-- Population abundance projection `(x₁, x_M, x_N)` of a `4`-dimensional Darwinian state `y`. -/
def darwinianPop (y : Fin 4 → ℝ) : Fin 3 → ℝ := ![y 0, y 1, y 2]

theorem darwinianPop_def : darwinianPop = fun y : Fin 4 → ℝ ↦ ![y 0, y 1, y 2] := by rfl

@[simp, grind =] theorem darwinianPop_zero (y : Fin 4 → ℝ) : darwinianPop y 0 = y 0 := by rfl
@[simp, grind =] theorem darwinianPop_one (y : Fin 4 → ℝ) : darwinianPop y 1 = y 1 := by rfl
@[simp, grind =] theorem darwinianPop_two (y : Fin 4 → ℝ) : darwinianPop y 2 = y 2 := by rfl

/-- Mean allocation strategy coordinate `φ = y 3` of a `4`-dimensional Darwinian state `y`. -/
def darwinianPhi (y : Fin 4 → ℝ) : ℝ := y 3

theorem darwinianPhi_def : darwinianPhi = fun y : Fin 4 → ℝ ↦ y 3 := by rfl

@[simp, grind =] theorem darwinianPhi_apply (y : Fin 4 → ℝ) : darwinianPhi y = y 3 := by rfl

/-- Embedding of population abundances `x : Fin 3 → ℝ` and strategy `φ : ℝ` into `Fin 4 → ℝ`. -/
def darwinianState (x : Fin 3 → ℝ) (φ : ℝ) : Fin 4 → ℝ := ![x 0, x 1, x 2, φ]

theorem darwinianState_def :
    darwinianState = fun (x : Fin 3 → ℝ) (φ : ℝ) ↦ ![x 0, x 1, x 2, φ] := by rfl

@[simp, grind =]
theorem darwinianState_zero (x : Fin 3 → ℝ) (φ : ℝ) : darwinianState x φ 0 = x 0 := by rfl

@[simp, grind =]
theorem darwinianState_one (x : Fin 3 → ℝ) (φ : ℝ) : darwinianState x φ 1 = x 1 := by rfl

@[simp, grind =]
theorem darwinianState_two (x : Fin 3 → ℝ) (φ : ℝ) : darwinianState x φ 2 = x 2 := by rfl

@[simp, grind =]
theorem darwinianState_three (x : Fin 3 → ℝ) (φ : ℝ) : darwinianState x φ 3 = φ := by rfl

@[simp, grind =]
theorem darwinianPop_darwinianState (x : Fin 3 → ℝ) (φ : ℝ) :
    darwinianPop (darwinianState x φ) = x := by
  ext i; fin_cases i <;> rfl

@[grind =]
theorem darwinianPhi_darwinianState (x : Fin 3 → ℝ) (φ : ℝ) :
    darwinianPhi (darwinianState x φ) = φ := by rfl

@[simp]
theorem darwinianState_pop_three (y : Fin 4 → ℝ) :
    darwinianState (darwinianPop y) (y 3) = y := by
  ext i; fin_cases i <;> rfl

theorem darwinianState_eta (y : Fin 4 → ℝ) :
    darwinianState (darwinianPop y) (darwinianPhi y) = y :=
  darwinianState_pop_three y

theorem darwinianState_inj {x₁ x₂ : Fin 3 → ℝ} {φ₁ φ₂ : ℝ} :
    darwinianState x₁ φ₁ = darwinianState x₂ φ₂ ↔ x₁ = x₂ ∧ φ₁ = φ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hφ⟩ ↦ by rw [hx, hφ]⟩
  exact ⟨by simpa using congrArg darwinianPop h, by simpa using congrArg darwinianPhi h⟩

theorem continuous_darwinianPop : Continuous darwinianPop :=
  continuous_pi fun i ↦ by fin_cases i <;> simpa using continuous_apply _

theorem continuous_darwinianPhi : Continuous darwinianPhi := by
  rw [darwinianPhi_def]; exact continuous_apply 3

theorem continuous_darwinianState :
    Continuous (fun p : (Fin 3 → ℝ) × ℝ ↦ darwinianState p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · change Continuous fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 0
    exact (continuous_apply 0).comp continuous_fst
  · change Continuous fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 1
    exact (continuous_apply 1).comp continuous_fst
  · change Continuous fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 2
    exact (continuous_apply 2).comp continuous_fst
  · change Continuous fun p : (Fin 3 → ℝ) × ℝ ↦ p.2
    exact continuous_snd

theorem tendsto_darwinianState_iff {α : Type*} {l : Filter α} {g : α → Fin 3 → ℝ} {h : α → ℝ}
    {x : Fin 3 → ℝ} {φ : ℝ} :
    Tendsto (fun a ↦ darwinianState (g a) (h a)) l (𝓝 (darwinianState x φ)) ↔
      Tendsto g l (𝓝 x) ∧ Tendsto h l (𝓝 φ) := by
  constructor
  · intro ht
    have h1 := (continuous_darwinianPop.tendsto (darwinianState x φ)).comp ht
    rw [darwinianPop_darwinianState] at h1
    have hg : (darwinianPop ∘ fun a ↦ darwinianState (g a) (h a)) = g := by funext a; simp
    have hh : (darwinianPhi ∘ fun a ↦ darwinianState (g a) (h a)) = h := by funext a; simp
    exact ⟨hg ▸ h1, hh ▸ (continuous_darwinianPhi.tendsto _).comp ht⟩
  · rintro ⟨hg, hh⟩
    exact (continuous_darwinianState.tendsto (x, φ)).comp (hg.prodMk_nhds hh)

/-- Individual log-fitness `ln(√(R₀(x, v)))` associated with strategy `v` at state `x`. -/
noncomputable def individualFitness (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) (v : ℝ) : ℝ :=
  Real.log (Real.sqrt (r0 fM fN sM sN p q x v))

theorem individualFitness_def :
    individualFitness = fun (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) (v : ℝ) ↦
      Real.log (Real.sqrt (r0 fM fN sM sN p q x v)) := by rfl

@[simp, grind =]
theorem individualFitness_apply (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) (v : ℝ) :
    individualFitness fM fN sM sN p q x v = Real.log (Real.sqrt (r0 fM fN sM sN p q x v)) := by
  rfl

/-- When `0 ≤ R₀(x, v)`, `individualFitness` equals `ln(λ(x, v))` where `λ(x, v)` is the dominant
Perron eigenvalue of `popMatrix`. -/
theorem individualFitness_eq_log_perronRoot {fM fN : ℝ → ℝ} {sM sN p q : ℝ} {x : Fin 3 → ℝ}
    {v : ℝ} (hr : 0 ≤ r0 fM fN sM sN p q x v) :
    individualFitness fM fN sM sN p q x v =
      Real.log (popMatrix fM fN sM sN p q v x).perronRoot := by
  rw [individualFitness_apply, perronRoot_popMatrix hr]

/-- When `0 ≤ R₀(x, v)`, `individualFitness` equals `(1 / 2) ln(R₀(x, v))`. -/
theorem individualFitness_eq_half_log_r0 {fM fN : ℝ → ℝ} {sM sN p q : ℝ} {x : Fin 3 → ℝ} {v : ℝ}
    (hr : 0 ≤ r0 fM fN sM sN p q x v) :
    individualFitness fM fN sM sN p q x v = Real.log (r0 fM fN sM sN p q x v) / 2 := by
  rw [individualFitness_apply, Real.log_sqrt hr]

/-- Strategy derivative of `R₀(x, v)` with respect to `v` at fixed population state `x`. -/
theorem hasDerivAt_r0 (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) (φ : ℝ) :
    HasDerivAt (r0 fM fN sM sN p q x)
      (sM * fM (competingMigrant p x) - sN * fN (competingNonMigrant q x)) φ := by
  have h1 : HasDerivAt (fun v : ℝ ↦ v * (sM * fM (competingMigrant p x)))
      (1 * (sM * fM (competingMigrant p x))) φ :=
    (hasDerivAt_id φ).mul_const _
  have h2 : HasDerivAt (fun v : ℝ ↦ (1 - v) * (sN * fN (competingNonMigrant q x)))
      ((0 - 1) * (sN * fN (competingNonMigrant q x))) φ :=
    ((hasDerivAt_const φ (1 : ℝ)).sub (hasDerivAt_id φ)).mul_const _
  exact ((h1.add h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v ↦ by
      dsimp only [Pi.add_apply]; exact r0_apply fM fN sM sN p q x v)).congr_deriv (by ring)

theorem deriv_r0 (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) (φ : ℝ) :
    deriv (r0 fM fN sM sN p q x) φ =
      sM * fM (competingMigrant p x) - sN * fN (competingNonMigrant q x) :=
  (hasDerivAt_r0 fM fN sM sN p q x φ).deriv

/-- Strategy derivative of `individualFitness = ln(√R₀(x, v))` whenever `0 < R₀(x, φ)`. -/
theorem hasDerivAt_individualFitness {fM fN : ℝ → ℝ} {sM sN p q : ℝ} {x : Fin 3 → ℝ} {φ : ℝ}
    (hr : 0 < r0 fM fN sM sN p q x φ) :
    HasDerivAt (individualFitness fM fN sM sN p q x)
      ((sM * fM (competingMigrant p x) - sN * fN (competingNonMigrant q x)) /
        (2 * r0 fM fN sM sN p q x φ)) φ := by
  have hsqrt : HasDerivAt (fun v ↦ Real.sqrt (r0 fM fN sM sN p q x v))
      ((sM * fM (competingMigrant p x) - sN * fN (competingNonMigrant q x)) /
        (2 * Real.sqrt (r0 fM fN sM sN p q x φ))) φ :=
    (hasDerivAt_r0 fM fN sM sN p q x φ).sqrt hr.ne'
  have hsqrt_pos : 0 < Real.sqrt (r0 fM fN sM sN p q x φ) := Real.sqrt_pos.mpr hr
  have hlog := hsqrt.log hsqrt_pos.ne'
  refine (hlog.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  set r := r0 fM fN sM sN p q x φ
  set Δ := sM * fM (competingMigrant p x) - sN * fN (competingNonMigrant q x)
  have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  calc Δ / (2 * Real.sqrt r) / Real.sqrt r
      = Δ / (2 * (Real.sqrt r * Real.sqrt r)) := by rw [div_div, mul_assoc]
    _ = Δ / (2 * r) := by rw [hsq]

theorem deriv_individualFitness {fM fN : ℝ → ℝ} {sM sN p q : ℝ} {x : Fin 3 → ℝ} {φ : ℝ}
    (hr : 0 < r0 fM fN sM sN p q x φ) :
    deriv (individualFitness fM fN sM sN p q x) φ =
      (sM * fM (competingMigrant p x) - sN * fN (competingNonMigrant q x)) /
        (2 * r0 fM fN sM sN p q x φ) :=
  (hasDerivAt_individualFitness hr).deriv

/-- One-generation coupled Darwinian population-strategy update on `Fin 4 → ℝ`. -/
noncomputable def darwinianStep (fM fN : ℝ → ℝ) (sM sN p q σSq : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  darwinianState (popStep fM fN sM sN p q (y 3) (darwinianPop y))
    (y 3 + (1 / 2) * (σSq / r0 fM fN sM sN p q (darwinianPop y) (y 3)) *
      (sM * fM (competingMigrant p (darwinianPop y)) -
        sN * fN (competingNonMigrant q (darwinianPop y))))

theorem darwinianStep_def :
    darwinianStep = fun (fM fN : ℝ → ℝ) (sM sN p q σSq : ℝ) (y : Fin 4 → ℝ) ↦
      darwinianState (popStep fM fN sM sN p q (y 3) (darwinianPop y))
        (y 3 + (1 / 2) * (σSq / r0 fM fN sM sN p q (darwinianPop y) (y 3)) *
          (sM * fM (competingMigrant p (darwinianPop y)) -
            sN * fN (competingNonMigrant q (darwinianPop y)))) := by rfl

@[simp, grind =]
theorem darwinianStep_zero (fM fN : ℝ → ℝ) (sM sN p q σSq : ℝ) (y : Fin 4 → ℝ) :
    darwinianStep fM fN sM sN p q σSq y 0 = popStep fM fN sM sN p q (y 3) (darwinianPop y) 0 := by
  rfl

@[simp, grind =]
theorem darwinianStep_one (fM fN : ℝ → ℝ) (sM sN p q σSq : ℝ) (y : Fin 4 → ℝ) :
    darwinianStep fM fN sM sN p q σSq y 1 = popStep fM fN sM sN p q (y 3) (darwinianPop y) 1 := by
  rfl

@[simp, grind =]
theorem darwinianStep_two (fM fN : ℝ → ℝ) (sM sN p q σSq : ℝ) (y : Fin 4 → ℝ) :
    darwinianStep fM fN sM sN p q σSq y 2 = popStep fM fN sM sN p q (y 3) (darwinianPop y) 2 := by
  rfl

@[simp, grind =]
theorem darwinianStep_three (fM fN : ℝ → ℝ) (sM sN p q σSq : ℝ) (y : Fin 4 → ℝ) :
    darwinianStep fM fN sM sN p q σSq y 3 =
      y 3 + (1 / 2) * (σSq / r0 fM fN sM sN p q (darwinianPop y) (y 3)) *
        (sM * fM (competingMigrant p (darwinianPop y)) -
          sN * fN (competingNonMigrant q (darwinianPop y))) := by
  rfl

@[simp, grind =]
theorem darwinianPop_darwinianStep (fM fN : ℝ → ℝ) (sM sN p q σSq : ℝ) (y : Fin 4 → ℝ) :
    darwinianPop (darwinianStep fM fN sM sN p q σSq y) =
      popStep fM fN sM sN p q (y 3) (darwinianPop y) :=
  darwinianPop_darwinianState _ _

@[grind =]
theorem darwinianPhi_darwinianStep (fM fN : ℝ → ℝ) (sM sN p q σSq : ℝ) (y : Fin 4 → ℝ) :
    darwinianPhi (darwinianStep fM fN sM sN p q σSq y) =
      y 3 + (1 / 2) * (σSq / r0 fM fN sM sN p q (darwinianPop y) (y 3)) *
        (sM * fM (competingMigrant p (darwinianPop y)) -
          sN * fN (competingNonMigrant q (darwinianPop y))) := by
  rfl

/-- At `σ² = 0`, `darwinianStep` leaves every fixed-strategy slice `{y | y 3 = φ₀}` invariant and
evolves the stage abundances via `popStep ... φ₀`. -/
@[simp]
theorem darwinianStep_zero_sigma (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) (φ₀ : ℝ) :
    darwinianStep fM fN sM sN p q 0 (darwinianState x φ₀) =
      darwinianState (popStep fM fN sM sN p q φ₀ x) φ₀ := by
  ext i; fin_cases i <;> simp

/-- Exact iterate conjugacy between `darwinianStep` at `σ² = 0` and `popStep` on each fixed-`φ₀`
slice. -/
theorem darwinianStep_zero_sigma_iterate (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ)
    (φ₀ : ℝ) (n : ℕ) :
    (darwinianStep fM fN sM sN p q 0)^[n] (darwinianState x φ₀) =
      darwinianState ((popStep fM fN sM sN p q φ₀)^[n] x) φ₀ := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, darwinianStep_zero_sigma, ih]

/-- Equivalence of the `R₀`-ratio update and Lande's fitness-gradient equation whenever
`0 < R₀(x, φ)`. -/
theorem darwinianStep_eq_fitnessGradient_of_r0_pos {fM fN : ℝ → ℝ} {sM sN p q σSq : ℝ}
    {x : Fin 3 → ℝ} {φ : ℝ} (hr : 0 < r0 fM fN sM sN p q x φ) :
    darwinianStep fM fN sM sN p q σSq (darwinianState x φ) =
      darwinianState (popStep fM fN sM sN p q φ x)
        (φ + σSq * deriv (individualFitness fM fN sM sN p q x) φ) := by
  rw [darwinianStep_def]
  dsimp only
  rw [darwinianPop_darwinianState, darwinianState_three, deriv_individualFitness hr]
  congr 1
  set r := r0 fM fN sM sN p q x φ
  field_simp [hr.ne']

theorem darwinianStep_three_eq_fitnessGradient_of_r0_pos {fM fN : ℝ → ℝ} {sM sN p q σSq : ℝ}
    {x : Fin 3 → ℝ} {φ : ℝ} (hr : 0 < r0 fM fN sM sN p q x φ) :
    darwinianStep fM fN sM sN p q σSq (darwinianState x φ) 3 =
      φ + σSq * deriv (individualFitness fM fN sM sN p q x) φ := by
  rw [darwinianStep_eq_fitnessGradient_of_r0_pos hr, darwinianState_three]

/-! ### 2. Explicit ESS Strategy Formula and Positive Equilibrium Uniqueness -/

/-- Equilibrium adult abundance ratio `(x̂_M - p x̃_N) / (x̃_N - q x̂_M)`. -/
noncomputable def essRatio (fM fN : ℝ → ℝ) (sM sN C₀ p q : ℝ) : ℝ :=
  (migrantCarryingCapacity fM sM C₀ - p * nonMigrantCarryingCapacity fN sN) /
    (nonMigrantCarryingCapacity fN sN - q * migrantCarryingCapacity fM sM C₀)

theorem essRatio_def (fM fN : ℝ → ℝ) (sM sN C₀ p q : ℝ) :
    essRatio fM fN sM sN C₀ p q =
      (migrantCarryingCapacity fM sM C₀ - p * nonMigrantCarryingCapacity fN sN) /
        (nonMigrantCarryingCapacity fN sN - q * migrantCarryingCapacity fM sM C₀) := by rfl

/-- Candidate evolutionarily stable allocation strategy
`φ* = ((x̂_M - p x̃_N) / (x̃_N - q x̂_M)) / (((x̂_M - p x̃_N) / (x̃_N - q x̂_M)) + s_M / s_N)`. -/
noncomputable def essStrategy (fM fN : ℝ → ℝ) (sM sN C₀ p q : ℝ) : ℝ :=
  essRatio fM fN sM sN C₀ p q / (essRatio fM fN sM sN C₀ p q + sM / sN)

theorem essStrategy_def (fM fN : ℝ → ℝ) (sM sN C₀ p q : ℝ) :
    essStrategy fM fN sM sN C₀ p q =
      essRatio fM fN sM sN C₀ p q / (essRatio fM fN sM sN C₀ p q + sM / sN) := by rfl

theorem essRatio_pos {fM fN : ℝ → ℝ} {sM sN C₀ p q : ℝ}
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    0 < essRatio fM fN sM sN C₀ p q := by
  rw [essRatio_def]
  exact div_pos (sub_pos.mpr hp_cap) (sub_pos.mpr hq_cap)

/-- Under the mutual-invasibility inequalities `q x̂_M < x̃_N` and `p x̃_N < x̂_M`, the strategy
`essStrategy` lies strictly in `(0, 1)`. -/
theorem essStrategy_mem_Ioo {fM fN : ℝ → ℝ} {sM sN C₀ p q : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    essStrategy fM fN sM sN C₀ p q ∈ Set.Ioo 0 1 := by
  have hR : 0 < essRatio fM fN sM sN C₀ p q := essRatio_pos hq_cap hp_cap
  have hs : 0 < sM / sN := div_pos hH1.sM_pos hH2.sN_pos
  rw [essStrategy_def]
  exact ⟨div_pos hR (add_pos hR hs), (div_lt_one (add_pos hR hs)).mpr (lt_add_of_pos_right _ hs)⟩

theorem essStrategy_mem_Icc {fM fN : ℝ → ℝ} {sM sN C₀ p q : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    essStrategy fM fN sM sN C₀ p q ∈ Set.Icc 0 1 :=
  Set.Ioo_subset_Icc_self (essStrategy_mem_Ioo hH1 hH2 hq_cap hp_cap)

/-- Odds-ratio identity `essRatio = (s_M / s_N) * (φ* / (1 - φ*))` for `φ* = essStrategy`. -/
theorem essRatio_eq_mul_div {fM fN : ℝ → ℝ} {sM sN C₀ p q : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    essRatio fM fN sM sN C₀ p q =
      (sM / sN) * (essStrategy fM fN sM sN C₀ p q / (1 - essStrategy fM fN sM sN C₀ p q)) := by
  have hR : 0 < essRatio fM fN sM sN C₀ p q := essRatio_pos hq_cap hp_cap
  have hsM := hH1.sM_pos
  have hsN := hH2.sN_pos
  have hden : essRatio fM fN sM sN C₀ p q + sM / sN ≠ 0 :=
    (add_pos hR (div_pos hsM hsN)).ne'
  rw [essStrategy_def]
  have hsub : 1 - essRatio fM fN sM sN C₀ p q / (essRatio fM fN sM sN C₀ p q + sM / sN) =
      (sM / sN) / (essRatio fM fN sM sN C₀ p q + sM / sN) := by
    field_simp [hden]; ring
  rw [hsub]
  field_simp [hden, hsM.ne', hsN.ne']

private lemma one_sub_mul_pos {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) :
    0 < 1 - p * q := by
  have hmul : p * q < 1 * 1 :=
    mul_lt_mul'' hH3.p_lt_one hH3.q_lt_one hH3.p_pos.le hH3.q_pos.le
  linarith

private lemma essStrategy_cross_mul {fM fN : ℝ → ℝ} {sM sN C₀ p q : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    (migrantCarryingCapacity fM sM C₀ - p * nonMigrantCarryingCapacity fN sN) *
      ((1 - essStrategy fM fN sM sN C₀ p q) * sN) =
    (nonMigrantCarryingCapacity fN sN - q * migrantCarryingCapacity fM sM C₀) *
      (essStrategy fM fN sM sN C₀ p q * sM) := by
  set φ := essStrategy fM fN sM sN C₀ p q
  set A := migrantCarryingCapacity fM sM C₀ - p * nonMigrantCarryingCapacity fN sN
  set B := nonMigrantCarryingCapacity fN sN - q * migrantCarryingCapacity fM sM C₀
  have hφ := essStrategy_mem_Ioo hH1 hH2 hq_cap hp_cap
  have h1φ : 1 - φ ≠ 0 := (sub_pos.mpr hφ.2).ne'
  have hB : B ≠ 0 := (sub_pos.mpr hq_cap).ne'
  have hsN : sN ≠ 0 := hH2.sN_pos.ne'
  have hR := essRatio_eq_mul_div hH1 hH2 hq_cap hp_cap
  change A / B = (sM / sN) * (φ / (1 - φ)) at hR
  field_simp [hB, hsN, h1φ] at hR
  linarith

/-- Explicit formula for the supercritical equilibrium egg abundance `upperEggEquilibrium` at
`φ* = essStrategy`. -/
theorem upperEggEquilibrium_essStrategy {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    upperEggEquilibrium fM fN sM sN p q C₀ (essStrategy fM fN sM sN C₀ p q) =
      (migrantCarryingCapacity fM sM C₀ - p * nonMigrantCarryingCapacity fN sN) /
        ((1 - p * q) * essStrategy fM fN sM sN C₀ p q * sM) := by
  set φ := essStrategy fM fN sM sN C₀ p q
  set xhatM := migrantCarryingCapacity fM sM C₀
  set xtildeN := nonMigrantCarryingCapacity fN sN
  have hφ : φ ∈ Set.Ioo 0 1 := essStrategy_mem_Ioo hH1 hH2 hq_cap hp_cap
  have hpq : 0 < 1 - p * q := one_sub_mul_pos hH3
  have hsM : 0 < sM := hH1.sM_pos
  have hsN : 0 < sN := hH2.sN_pos
  set x₀ := (xhatM - p * xtildeN) / ((1 - p * q) * φ * sM)
  have hx₀_N : (1 - φ) * sN * x₀ = (xtildeN - q * xhatM) / (1 - p * q) := by
    have hcross := essStrategy_cross_mul hH1 hH2 hq_cap hp_cap
    dsimp only [x₀]
    field_simp [hpq.ne', hφ.1.ne', hsM.ne']
    linarith
  have hx₀_M : φ * sM * x₀ = (xhatM - p * xtildeN) / (1 - p * q) := by
    dsimp only [x₀]
    field_simp [hpq.ne', hφ.1.ne', hsM.ne']
  have hd1_mul : d1 sM sN p φ * x₀ = xhatM := by
    calc d1 sM sN p φ * x₀
        = φ * sM * x₀ + p * ((1 - φ) * sN * x₀) := by rw [d1_apply]; ring
      _ = (xhatM - p * xtildeN) / (1 - p * q) + p * ((xtildeN - q * xhatM) / (1 - p * q)) := by
          rw [hx₀_M, hx₀_N]
      _ = xhatM := by rw [mul_div_assoc', ← add_div, div_eq_iff hpq.ne']; ring
  have hd2_mul : d2 sM sN q φ * x₀ = xtildeN := by
    calc d2 sM sN q φ * x₀
        = q * (φ * sM * x₀) + (1 - φ) * sN * x₀ := by rw [d2_apply]; ring
      _ = q * ((xhatM - p * xtildeN) / (1 - p * q)) + (xtildeN - q * xhatM) / (1 - p * q) := by
          rw [hx₀_M, hx₀_N]
      _ = xtildeN := by rw [mul_div_assoc', ← add_div, div_eq_iff hpq.ne']; ring
  have hd1_pos : 0 < d1 sM sN p φ := d1_pos hsM hsN hH3.p_pos (Set.Ioo_subset_Icc_self hφ)
  have hcrit : C₀ / d1 sM sN p φ < x₀ := by
    rw [div_lt_iff₀ hd1_pos, mul_comm, hd1_mul]
    exact c0_lt_migrantCarryingCapacity hH1
  have hq1 : qPhi fM fN sM sN p q φ x₀ = 1 := by
    rw [qPhi_apply, hd1_mul, hd2_mul]
    calc φ * sM * fM xhatM + (1 - φ) * sN * fN xtildeN
        = φ * (sM * fM xhatM) + (1 - φ) * (sN * fN xtildeN) := by ring
      _ = φ * 1 + (1 - φ) * 1 := by
          rw [mul_fM_migrantCarryingCapacity hH1, mul_fN_nonMigrantCarryingCapacity hH2]
      _ = 1 := by ring
  exact (eq_upperEggEquilibrium_of_ge_crit hH1 hH2 hH3 hφ hcrit.le hq1).symm

/-- Explicit migrant adult abundance `(x̂_M - p x̃_N) / (1 - p q)` at `φ* = essStrategy`. -/
theorem upperPositiveEquilibrium_essStrategy_one {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    upperPositiveEquilibrium fM fN sM sN p q C₀ (essStrategy fM fN sM sN C₀ p q) 1 =
      (migrantCarryingCapacity fM sM C₀ - p * nonMigrantCarryingCapacity fN sN) /
        (1 - p * q) := by
  have hφ := (essStrategy_mem_Ioo hH1 hH2 hq_cap hp_cap).1
  have hpq := one_sub_mul_pos hH3
  have hsM := hH1.sM_pos
  rw [upperPositiveEquilibrium_one, upperEggEquilibrium_essStrategy hH1 hH2 hH3 hq_cap hp_cap]
  field_simp [hpq.ne', hφ.ne', hsM.ne']

/-- Explicit non-migrant adult abundance `(x̃_N - q x̂_M) / (1 - p q)` at `φ* = essStrategy`. -/
theorem upperPositiveEquilibrium_essStrategy_two {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    upperPositiveEquilibrium fM fN sM sN p q C₀ (essStrategy fM fN sM sN C₀ p q) 2 =
      (nonMigrantCarryingCapacity fN sN - q * migrantCarryingCapacity fM sM C₀) /
        (1 - p * q) := by
  set φ := essStrategy fM fN sM sN C₀ p q
  have hφ := essStrategy_mem_Ioo hH1 hH2 hq_cap hp_cap
  have hpq := one_sub_mul_pos hH3
  have hsM := hH1.sM_pos
  have hcross := essStrategy_cross_mul hH1 hH2 hq_cap hp_cap
  rw [upperPositiveEquilibrium_two, upperEggEquilibrium_essStrategy hH1 hH2 hH3 hq_cap hp_cap]
  field_simp [hpq.ne', hφ.1.ne', hsM.ne']
  linarith

/-- At `φ* = essStrategy`, the competing migrant density equals `migrantCarryingCapacity`. -/
theorem competingMigrant_upperPositiveEquilibrium_essStrategy {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    competingMigrant p
      (upperPositiveEquilibrium fM fN sM sN p q C₀ (essStrategy fM fN sM sN C₀ p q)) =
      migrantCarryingCapacity fM sM C₀ := by
  have hpq := (one_sub_mul_pos hH3).ne'
  rw [competingMigrant_apply, upperPositiveEquilibrium_essStrategy_one hH1 hH2 hH3 hq_cap hp_cap,
    upperPositiveEquilibrium_essStrategy_two hH1 hH2 hH3 hq_cap hp_cap, mul_div_assoc', ← add_div,
    div_eq_iff hpq]
  ring

/-- At `φ* = essStrategy`, competing non-migrant density equals `nonMigrantCarryingCapacity`. -/
theorem competingNonMigrant_upperPositiveEquilibrium_essStrategy
    {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    competingNonMigrant q
      (upperPositiveEquilibrium fM fN sM sN p q C₀ (essStrategy fM fN sM sN C₀ p q)) =
      nonMigrantCarryingCapacity fN sN := by
  have hpq := (one_sub_mul_pos hH3).ne'
  rw [competingNonMigrant_apply,
    upperPositiveEquilibrium_essStrategy_one hH1 hH2 hH3 hq_cap hp_cap,
    upperPositiveEquilibrium_essStrategy_two hH1 hH2 hH3 hq_cap hp_cap, mul_div_assoc', ← add_div,
    div_eq_iff hpq]
  ring

/-- At `φ* = essStrategy`, the migrant habitat payoff `r0M` equals `1`. -/
theorem r0M_upperPositiveEquilibrium_essStrategy {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    r0M fM sM (competingMigrant p
      (upperPositiveEquilibrium fM fN sM sN p q C₀ (essStrategy fM fN sM sN C₀ p q))) = 1 := by
  rw [competingMigrant_upperPositiveEquilibrium_essStrategy hH1 hH2 hH3 hq_cap hp_cap, r0M_apply,
    mul_fM_migrantCarryingCapacity hH1]

/-- At `φ* = essStrategy`, the non-migrant habitat payoff `r0N` equals `1`. -/
theorem r0N_upperPositiveEquilibrium_essStrategy {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    r0N fN sN (competingNonMigrant q
      (upperPositiveEquilibrium fM fN sM sN p q C₀ (essStrategy fM fN sM sN C₀ p q))) = 1 := by
  rw [competingNonMigrant_upperPositiveEquilibrium_essStrategy hH1 hH2 hH3 hq_cap hp_cap,
    r0N_apply, mul_fN_nonMigrantCarryingCapacity hH2]

/-- `(x*(φ*), φ*)` is a fixed point of `darwinianStep` for every evolutionary speed `σ² : ℝ`. -/
theorem darwinianStep_ess_eq_self {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ} (σSq : ℝ)
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    let φ := essStrategy fM fN sM sN C₀ p q
    let x := upperPositiveEquilibrium fM fN sM sN p q C₀ φ
    darwinianStep fM fN sM sN p q σSq (darwinianState x φ) = darwinianState x φ := by
  intro φ x
  have hφ : φ ∈ Set.Ioo 0 1 := essStrategy_mem_Ioo hH1 hH2 hq_cap hp_cap
  have hpop : popStep fM fN sM sN p q φ x = x := popStep_upperPositiveEquilibrium hH1 hH2 hH3 hφ
  have hfM : sM * fM (competingMigrant p x) = 1 := by
    simpa [r0M_apply] using r0M_upperPositiveEquilibrium_essStrategy hH1 hH2 hH3 hq_cap hp_cap
  have hfN : sN * fN (competingNonMigrant q x) = 1 := by
    simpa [r0N_apply] using r0N_upperPositiveEquilibrium_essStrategy hH1 hH2 hH3 hq_cap hp_cap
  rw [darwinianStep_def]
  dsimp only
  rw [darwinianPop_darwinianState, darwinianState_three, hpop, hfM, hfN, sub_self, mul_zero,
    add_zero]

/-- Any positive fixed point `x ∈ posCone` of `popStep` at which the two habitat payoffs
`s_M f_M(z_M)` and `s_N f_N(z_N)` coincide must occur at `φ = essStrategy` and
`x = upperPositiveEquilibrium ... φ`. -/
theorem eq_essStrategy_of_popStep_fixedPoint_of_payoff_eq {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    {x : Fin 3 → ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀)
    (hx : x ∈ posCone) (hfix : popStep fM fN sM sN p q φ x = x)
    (hpay : sM * fM (competingMigrant p x) = sN * fN (competingNonMigrant q x)) :
    φ = essStrategy fM fN sM sN C₀ p q ∧
      x = upperPositiveEquilibrium fM fN sM sN p q C₀ (essStrategy fM fN sM sN C₀ p q) := by
  have hx_pos := mem_posCone_iff.mp hx
  have hx0 : 0 < x 0 := hx_pos 0
  have hx1 : 0 < x 1 := hx_pos 1
  have hx2 : 0 < x 2 := hx_pos 2
  obtain ⟨hq1, hx1_eq, hx2_eq⟩ := (popStep_eq_self_iff_qPhi_eq_one hx0).mp hfix
  have hφ_pos : 0 < φ := by
    have hmul : 0 < φ * (sM * x 0) := by linarith [hx1, hx1_eq]
    exact pos_of_mul_pos_left hmul (mul_pos hH1.sM_pos hx0).le
  have hφ_lt_one : φ < 1 := by
    have hmul : 0 < (1 - φ) * (sN * x 0) := by linarith [hx2, hx2_eq]
    exact sub_pos.mp (pos_of_mul_pos_left hmul (mul_pos hH2.sN_pos hx0).le)
  have hφ : φ ∈ Set.Ioo 0 1 := ⟨hφ_pos, hφ_lt_one⟩
  have hr0 : r0 fM fN sM sN p q x φ = 1 := r0_eq_one_of_popStep_eq_self hx hfix
  have hfN_one : sN * fN (competingNonMigrant q x) = 1 := by
    rw [r0_apply, hpay] at hr0; linarith
  have hfM_one : sM * fM (competingMigrant p x) = 1 := hpay.trans hfN_one
  have hzM_nn : 0 ≤ competingMigrant p x := (competingMigrant_pos hH3.p_pos.le hx).le
  have hzN_nn : 0 ≤ competingNonMigrant q x := (competingNonMigrant_pos hH3.q_pos.le hx).le
  have hzN_eq : competingNonMigrant q x = nonMigrantCarryingCapacity fN sN :=
    eq_nonMigrantCarryingCapacity_of_nonneg hH2 hzN_nn hfN_one
  have hzM_mem : competingMigrant p x ∈
      ({migrantAlleeThreshold fM sM C₀, migrantCarryingCapacity fM sM C₀} : Set ℝ) := by
    rw [← migrant_roots_eq_pair hH1]; exact ⟨hzM_nn, hfM_one⟩
  have hpq : 0 < 1 - p * q := one_sub_mul_pos hH3
  rcases Set.mem_insert_iff.mp hzM_mem with hzM_low | hzM_high
  · exfalso
    have hlin : (1 - p * q) * x 1 =
        competingMigrant p x - p * competingNonMigrant q x := by
      rw [competingMigrant_apply, competingNonMigrant_apply]; ring
    rw [hzM_low, hzN_eq] at hlin
    have hneg : migrantAlleeThreshold fM sM C₀ - p * nonMigrantCarryingCapacity fN sN < 0 := by
      linarith [migrantAlleeThreshold_lt_c0 hH1, hH3.hc0_lt]
    linarith [mul_pos hpq hx1]
  · have hzM_eq : competingMigrant p x = migrantCarryingCapacity fM sM C₀ :=
      Set.mem_singleton_iff.mp hzM_high
    set A := migrantCarryingCapacity fM sM C₀ - p * nonMigrantCarryingCapacity fN sN
    set B := nonMigrantCarryingCapacity fN sN - q * migrantCarryingCapacity fM sM C₀
    have hx1_sol : (1 - p * q) * x 1 = A := by
      calc (1 - p * q) * x 1
          = competingMigrant p x - p * competingNonMigrant q x := by
            rw [competingMigrant_apply, competingNonMigrant_apply]; ring
        _ = A := by rw [hzM_eq, hzN_eq]
    have hx2_sol : (1 - p * q) * x 2 = B := by
      calc (1 - p * q) * x 2
          = competingNonMigrant q x - q * competingMigrant p x := by
            rw [competingMigrant_apply, competingNonMigrant_apply]; ring
        _ = B := by rw [hzM_eq, hzN_eq]
    have hratio : A * ((1 - φ) * sN) = B * (φ * sM) := by
      calc A * ((1 - φ) * sN)
          = (1 - p * q) * (φ * sM * x 0) * ((1 - φ) * sN) := by rw [← hx1_sol, hx1_eq]
        _ = (1 - p * q) * ((1 - φ) * sN * x 0) * (φ * sM) := by ring
        _ = B * (φ * sM) := by rw [← hx2_eq, hx2_sol]
    have hφ_eq : φ = essStrategy fM fN sM sN C₀ p q := by
      have hR_pos : 0 < essRatio fM fN sM sN C₀ p q := essRatio_pos hq_cap hp_cap
      have hs_pos : 0 < sM / sN := div_pos hH1.sM_pos hH2.sN_pos
      have hB : B ≠ 0 := (sub_pos.mpr hq_cap).ne'
      have hsN0 : sN ≠ 0 := hH2.sN_pos.ne'
      rw [essStrategy_def, eq_div_iff (add_pos hR_pos hs_pos).ne']
      change φ * (A / B + sM / sN) = A / B
      field_simp [hB, hsN0]
      linarith
    refine ⟨hφ_eq, ?_⟩
    rw [← hφ_eq]
    have hd1_mul : d1 sM sN p φ * x 0 = migrantCarryingCapacity fM sM C₀ := by
      calc d1 sM sN p φ * x 0
          = (φ * sM * x 0) + p * ((1 - φ) * sN * x 0) := by rw [d1_apply]; ring
        _ = competingMigrant p x := by rw [← hx1_eq, ← hx2_eq, ← competingMigrant_apply]
        _ = migrantCarryingCapacity fM sM C₀ := hzM_eq
    have hd1_pos : 0 < d1 sM sN p φ :=
      d1_pos hH1.sM_pos hH2.sN_pos hH3.p_pos (Set.Ioo_subset_Icc_self hφ)
    have hcrit : C₀ / d1 sM sN p φ < x 0 := by
      rw [div_lt_iff₀ hd1_pos, mul_comm, hd1_mul]
      exact c0_lt_migrantCarryingCapacity hH1
    have hx0_eq : x 0 = upperEggEquilibrium fM fN sM sN p q C₀ φ :=
      eq_upperEggEquilibrium_of_ge_crit hH1 hH2 hH3 hφ hcrit.le hq1
    ext i; fin_cases i
    · change x 0 = upperPositiveEquilibrium fM fN sM sN p q C₀ φ 0
      rw [upperPositiveEquilibrium_zero, hx0_eq]
    · change x 1 = upperPositiveEquilibrium fM fN sM sN p q C₀ φ 1
      rw [upperPositiveEquilibrium_one, ← hx0_eq, hx1_eq]
    · change x 2 = upperPositiveEquilibrium fM fN sM sN p q C₀ φ 2
      rw [upperPositiveEquilibrium_two, ← hx0_eq, hx2_eq]

/-- For any nonzero evolutionary speed `σ² ≠ 0`, every fixed point `y` of `darwinianStep` with
positive stage abundances `darwinianPop y ∈ posCone` equals `(x*(φ*), φ*)`. -/
theorem eq_ess_of_darwinianStep_fixedPoint {fM fN : ℝ → ℝ} {sM sN p q C₀ σSq : ℝ}
    {y : Fin 4 → ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀)
    (hσ : σSq ≠ 0) (hx : darwinianPop y ∈ posCone)
    (hfix : darwinianStep fM fN sM sN p q σSq y = y) :
    y = darwinianState
      (upperPositiveEquilibrium fM fN sM sN p q C₀ (essStrategy fM fN sM sN C₀ p q))
      (essStrategy fM fN sM sN C₀ p q) := by
  have hpop : popStep fM fN sM sN p q (y 3) (darwinianPop y) = darwinianPop y := by
    simpa using congrArg darwinianPop hfix
  have hr0 : r0 fM fN sM sN p q (darwinianPop y) (y 3) = 1 :=
    r0_eq_one_of_popStep_eq_self hx hpop
  have h3 := congrFun hfix 3
  rw [darwinianStep_three, hr0, div_one] at h3
  have hmul_zero : (1 / 2) * σSq *
      (sM * fM (competingMigrant p (darwinianPop y)) -
        sN * fN (competingNonMigrant q (darwinianPop y))) = 0 := by linarith
  have hhalf_σ : (1 / 2 : ℝ) * σSq ≠ 0 := mul_ne_zero (by norm_num) hσ
  have hpay : sM * fM (competingMigrant p (darwinianPop y)) =
      sN * fN (competingNonMigrant q (darwinianPop y)) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul_zero).resolve_left hhalf_σ)
  obtain ⟨hφ_eq, hx_eq⟩ :=
    eq_essStrategy_of_popStep_fixedPoint_of_payoff_eq hH1 hH2 hH3 hq_cap hp_cap hx hpop hpay
  calc y = darwinianState (darwinianPop y) (y 3) := (darwinianState_pop_three y).symm
    _ = darwinianState
          (upperPositiveEquilibrium fM fN sM sN p q C₀ (essStrategy fM fN sM sN C₀ p q))
          (essStrategy fM fN sM sN C₀ p q) := by rw [hx_eq, hφ_eq]

/-- For `σ² ≠ 0`, the set of positive Darwinian equilibria in `posCone × [0, 1]` is the singleton
`{(x*(φ*), φ*)}`. -/
theorem darwinianFixedPoints_eq_singleton {fM fN : ℝ → ℝ} {sM sN p q C₀ σSq : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀)
    (hσ : σSq ≠ 0) :
    {y : Fin 4 → ℝ |
      darwinianPop y ∈ posCone ∧ y 3 ∈ Set.Icc 0 1 ∧ darwinianStep fM fN sM sN p q σSq y = y} =
      {darwinianState
        (upperPositiveEquilibrium fM fN sM sN p q C₀ (essStrategy fM fN sM sN C₀ p q))
        (essStrategy fM fN sM sN C₀ p q)} := by
  ext y
  simp only [Set.mem_ofPred, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, _, hfix⟩
    exact eq_ess_of_darwinianStep_fixedPoint hH1 hH2 hH3 hq_cap hp_cap hσ hx hfix
  · rintro rfl
    have hφ := essStrategy_mem_Ioo hH1 hH2 hq_cap hp_cap
    refine ⟨?_, Set.Ioo_subset_Icc_self hφ,
      darwinianStep_ess_eq_self σSq hH1 hH2 hH3 hq_cap hp_cap⟩
    rw [darwinianPop_darwinianState]
    exact upperPositiveEquilibrium_mem_posCone hH1 hH2 hH3 hφ

/-- Existence and uniqueness of a positive Darwinian equilibrium in `posCone × [0, 1]` for
`σ² ≠ 0`. -/
theorem existsUnique_pos_darwinianFixedPoint {fM fN : ℝ → ℝ} {sM sN p q C₀ σSq : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀)
    (hσ : σSq ≠ 0) :
    ∃! y : Fin 4 → ℝ,
      darwinianPop y ∈ posCone ∧ y 3 ∈ Set.Icc 0 1 ∧ darwinianStep fM fN sM sN p q σSq y = y := by
  have hset := darwinianFixedPoints_eq_singleton hH1 hH2 hH3 hq_cap hp_cap hσ
  obtain ⟨hmem, huniq⟩ := Set.eq_singleton_iff_unique_mem.mp hset
  exact ⟨_, hmem, fun y hy ↦ huniq y hy⟩

/-! ### 3. `4 × 4` Darwinian Jacobian, Characteristic Polynomial, and Local Stability -/

/-- Linearized egg-production sensitivity `x_M f'_M(z_M) + f_M(z_M) + q x_N f'_N(z_N)` with
respect to migrant adult abundance `x_M`. -/
noncomputable def darwinianEntryA (fM fN : ℝ → ℝ) (p q : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x 1 * deriv fM (competingMigrant p x) + fM (competingMigrant p x) +
    q * x 2 * deriv fN (competingNonMigrant q x)

theorem darwinianEntryA_def :
    darwinianEntryA = fun (fM fN : ℝ → ℝ) (p q : ℝ) (x : Fin 3 → ℝ) ↦
      x 1 * deriv fM (competingMigrant p x) + fM (competingMigrant p x) +
        q * x 2 * deriv fN (competingNonMigrant q x) := by rfl

@[grind =]
theorem darwinianEntryA_apply (fM fN : ℝ → ℝ) (p q : ℝ) (x : Fin 3 → ℝ) :
    darwinianEntryA fM fN p q x =
      x 1 * deriv fM (competingMigrant p x) + fM (competingMigrant p x) +
        q * x 2 * deriv fN (competingNonMigrant q x) := by rfl

/-- Linearized egg-production sensitivity `p x_M f'_M(z_M) + x_N f'_N(z_N) + f_N(z_N)` with
respect to non-migrant adult abundance `x_N`. -/
noncomputable def darwinianEntryB (fM fN : ℝ → ℝ) (p q : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  p * x 1 * deriv fM (competingMigrant p x) +
    x 2 * deriv fN (competingNonMigrant q x) + fN (competingNonMigrant q x)

theorem darwinianEntryB_def :
    darwinianEntryB = fun (fM fN : ℝ → ℝ) (p q : ℝ) (x : Fin 3 → ℝ) ↦
      p * x 1 * deriv fM (competingMigrant p x) +
        x 2 * deriv fN (competingNonMigrant q x) + fN (competingNonMigrant q x) := by rfl

@[grind =]
theorem darwinianEntryB_apply (fM fN : ℝ → ℝ) (p q : ℝ) (x : Fin 3 → ℝ) :
    darwinianEntryB fM fN p q x =
      p * x 1 * deriv fM (competingMigrant p x) +
        x 2 * deriv fN (competingNonMigrant q x) + fN (competingNonMigrant q x) := by rfl

/-- Unit-speed sensitivity `(1 / 2) (s_M f'_M(z_M) - q s_N f'_N(z_N))` of the fitness gradient
with respect to migrant adult abundance `x_M`. -/
noncomputable def darwinianGradM (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * (sM * deriv fM (competingMigrant p x) - q * sN * deriv fN (competingNonMigrant q x))

theorem darwinianGradM_def :
    darwinianGradM = fun (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) ↦
      (1 / 2) * (sM * deriv fM (competingMigrant p x) -
        q * sN * deriv fN (competingNonMigrant q x)) := by rfl

@[grind =]
theorem darwinianGradM_apply (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) :
    darwinianGradM fM fN sM sN p q x =
      (1 / 2) * (sM * deriv fM (competingMigrant p x) -
        q * sN * deriv fN (competingNonMigrant q x)) := by rfl

/-- Unit-speed sensitivity `(1 / 2) (p s_M f'_M(z_M) - s_N f'_N(z_N))` of the fitness gradient
with respect to non-migrant adult abundance `x_N`. -/
noncomputable def darwinianGradN (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * (p * sM * deriv fM (competingMigrant p x) - sN * deriv fN (competingNonMigrant q x))

theorem darwinianGradN_def :
    darwinianGradN = fun (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) ↦
      (1 / 2) * (p * sM * deriv fM (competingMigrant p x) -
        sN * deriv fN (competingNonMigrant q x)) := by rfl

@[grind =]
theorem darwinianGradN_apply (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) :
    darwinianGradN fM fN sM sN p q x =
      (1 / 2) * (p * sM * deriv fM (competingMigrant p x) -
        sN * deriv fN (competingNonMigrant q x)) := by rfl

-- Note on source typography: the Appendix display writes `σ² e` and `σ² f` in the bottom row
-- while repeating `σ² / 2` in the definitions of `e` and `f`; the true Fréchet derivative entries
-- confirmed by the main-text Jacobian and characteristic polynomial are `σ² * darwinianGradM`
-- and `σ² * darwinianGradN`.
/-- Linearized `4 × 4` Darwinian Jacobian matrix `J_D(σ²)` at an equal-payoff positive equilibrium
`(x, φ)` where `R₀(x, φ) = 1` and `s_M f_M(z_M) = s_N f_N(z_N) = 1`. -/
noncomputable def darwinianJacobian (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, darwinianEntryA fM fN p q x, darwinianEntryB fM fN p q x, 0],
      ![φ * sM, 0, 0, sM * x 0],
      ![(1 - φ) * sN, 0, 0, -sN * x 0],
      ![0, σSq * darwinianGradM fM fN sM sN p q x, σSq * darwinianGradN fM fN sM sN p q x, 1]]

theorem darwinianJacobian_def :
    darwinianJacobian = fun (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ) (x : Fin 3 → ℝ) ↦
      Matrix.of
        ![![0, darwinianEntryA fM fN p q x, darwinianEntryB fM fN p q x, 0],
          ![φ * sM, 0, 0, sM * x 0],
          ![(1 - φ) * sN, 0, 0, -sN * x 0],
          ![0, σSq * darwinianGradM fM fN sM sN p q x,
            σSq * darwinianGradN fM fN sM sN p q x, 1]] := by rfl

@[simp, grind =] theorem darwinianJacobian_zero_zero (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ)
    (x : Fin 3 → ℝ) : darwinianJacobian fM fN sM sN p q φ σSq x 0 0 = 0 := by rfl
@[simp, grind =] theorem darwinianJacobian_zero_one (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ)
    (x : Fin 3 → ℝ) :
    darwinianJacobian fM fN sM sN p q φ σSq x 0 1 = darwinianEntryA fM fN p q x := by rfl
@[simp, grind =] theorem darwinianJacobian_zero_two (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ)
    (x : Fin 3 → ℝ) :
    darwinianJacobian fM fN sM sN p q φ σSq x 0 2 = darwinianEntryB fM fN p q x := by rfl
@[simp, grind =] theorem darwinianJacobian_zero_three (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ)
    (x : Fin 3 → ℝ) : darwinianJacobian fM fN sM sN p q φ σSq x 0 3 = 0 := by rfl
@[simp, grind =] theorem darwinianJacobian_one_zero (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ)
    (x : Fin 3 → ℝ) : darwinianJacobian fM fN sM sN p q φ σSq x 1 0 = φ * sM := by rfl
@[simp, grind =] theorem darwinianJacobian_one_one (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ)
    (x : Fin 3 → ℝ) : darwinianJacobian fM fN sM sN p q φ σSq x 1 1 = 0 := by rfl
@[simp, grind =] theorem darwinianJacobian_one_two (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ)
    (x : Fin 3 → ℝ) : darwinianJacobian fM fN sM sN p q φ σSq x 1 2 = 0 := by rfl
@[simp, grind =] theorem darwinianJacobian_one_three (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ)
    (x : Fin 3 → ℝ) : darwinianJacobian fM fN sM sN p q φ σSq x 1 3 = sM * x 0 := by rfl
@[simp, grind =] theorem darwinianJacobian_two_zero (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ)
    (x : Fin 3 → ℝ) : darwinianJacobian fM fN sM sN p q φ σSq x 2 0 = (1 - φ) * sN := by rfl
@[simp, grind =] theorem darwinianJacobian_two_one (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ)
    (x : Fin 3 → ℝ) : darwinianJacobian fM fN sM sN p q φ σSq x 2 1 = 0 := by rfl
@[simp, grind =] theorem darwinianJacobian_two_two (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ)
    (x : Fin 3 → ℝ) : darwinianJacobian fM fN sM sN p q φ σSq x 2 2 = 0 := by rfl
@[simp, grind =] theorem darwinianJacobian_two_three (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ)
    (x : Fin 3 → ℝ) : darwinianJacobian fM fN sM sN p q φ σSq x 2 3 = -sN * x 0 := by rfl
@[simp, grind =] theorem darwinianJacobian_three_zero (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ)
    (x : Fin 3 → ℝ) : darwinianJacobian fM fN sM sN p q φ σSq x 3 0 = 0 := by rfl
@[simp, grind =] theorem darwinianJacobian_three_one (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ)
    (x : Fin 3 → ℝ) :
    darwinianJacobian fM fN sM sN p q φ σSq x 3 1 = σSq * darwinianGradM fM fN sM sN p q x := by
  rfl
@[simp, grind =] theorem darwinianJacobian_three_two (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ)
    (x : Fin 3 → ℝ) :
    darwinianJacobian fM fN sM sN p q φ σSq x 3 2 = σSq * darwinianGradN fM fN sM sN p q x := by
  rfl
@[simp, grind =] theorem darwinianJacobian_three_three (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ)
    (x : Fin 3 → ℝ) : darwinianJacobian fM fN sM sN p q φ σSq x 3 3 = 1 := by rfl

private lemma hasFDerivAt_darwinianStep_of_payoff_eq_one {fM fN : ℝ → ℝ}
    {sM sN p q C₀ φ σSq : ℝ} {x : Fin 3 → ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : x ∈ nonnegCone)
    (hfM1 : sM * fM (competingMigrant p x) = 1)
    (hfN1 : sN * fN (competingNonMigrant q x) = 1) :
    HasFDerivAt (darwinianStep fM fN sM sN p q σSq)
      (Matrix.mulVecLin (darwinianJacobian fM fN sM sN p q φ σSq x)).toContinuousLinearMap
      (darwinianState x φ) := by
  set y₀ : Fin 4 → ℝ := darwinianState x φ
  set J : Matrix (Fin 4) (Fin 4) ℝ := darwinianJacobian fM fN sM sN p q φ σSq x
  let π (j : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j
  let zM_fn : (Fin 4 → ℝ) → ℝ := fun y ↦ y 1 + p * y 2
  let zN_fn : (Fin 4 → ℝ) → ℝ := fun y ↦ y 2 + q * y 1
  have hzM_y0 : zM_fn y₀ = competingMigrant p x := by simp [zM_fn, y₀, competingMigrant_apply]
  have hzN_y0 : zN_fn y₀ = competingNonMigrant q x := by
    simp [zN_fn, y₀, competingNonMigrant_apply]
  have hzM_fd : HasFDerivAt zM_fn (π 1 + p • π 2) y₀ :=
    (π 1).hasFDerivAt.add ((π 2).hasFDerivAt.const_smul p)
  have hzN_fd : HasFDerivAt zN_fn (π 2 + q • π 1) y₀ :=
    (π 2).hasFDerivAt.add ((π 1).hasFDerivAt.const_smul q)
  have hfM_d : HasDerivAt fM (deriv fM (competingMigrant p x)) (zM_fn y₀) := by
    rw [hzM_y0]; exact (hH1.differentiableAt (competingMigrant_nonneg hp hx)).hasDerivAt
  have hfN_d : HasDerivAt fN (deriv fN (competingNonMigrant q x)) (zN_fn y₀) := by
    rw [hzN_y0]; exact (hH2.differentiableAt (competingNonMigrant_nonneg hq hx)).hasDerivAt
  have hfM_fd : HasFDerivAt (fun y ↦ fM (zM_fn y))
      (deriv fM (competingMigrant p x) • (π 1 + p • π 2)) y₀ :=
    hfM_d.comp_hasFDerivAt y₀ hzM_fd
  have hfN_fd : HasFDerivAt (fun y ↦ fN (zN_fn y))
      (deriv fN (competingNonMigrant q x) • (π 2 + q • π 1)) y₀ :=
    hfN_d.comp_hasFDerivAt y₀ hzN_fd
  refine hasFDerivAt_pi'' fun i ↦ ?_
  fin_cases i
  · change HasFDerivAt (fun y ↦ darwinianStep fM fN sM sN p q σSq y 0)
      (π 0 ∘L (Matrix.mulVecLin J).toContinuousLinearMap) y₀
    have hcoord : (fun y ↦ darwinianStep fM fN sM sN p q σSq y 0) =
        fun y ↦ fM (zM_fn y) * y 1 + fN (zN_fn y) * y 2 := by
      funext y; simp [zM_fn, zN_fn, competingMigrant_apply, competingNonMigrant_apply]
    rw [hcoord]
    refine ((hfM_fd.mul (π 1).hasFDerivAt).add (hfN_fd.mul (π 2).hasFDerivAt)).congr_fderiv ?_
    ext v
    simp [π, y₀, hzM_y0, hzN_y0, J, darwinianEntryA_apply, darwinianEntryB_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]
    ring
  · change HasFDerivAt (fun y ↦ darwinianStep fM fN sM sN p q σSq y 1)
      (π 1 ∘L (Matrix.mulVecLin J).toContinuousLinearMap) y₀
    have hcoord : (fun y ↦ darwinianStep fM fN sM sN p q σSq y 1) =
        fun y ↦ (y 3 * sM) * y 0 := by
      funext y; simp
    rw [hcoord]
    refine (((π 3).hasFDerivAt.mul_const sM).mul (π 0).hasFDerivAt).congr_fderiv ?_
    ext v
    simp [π, y₀, J, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  · change HasFDerivAt (fun y ↦ darwinianStep fM fN sM sN p q σSq y 2)
      (π 2 ∘L (Matrix.mulVecLin J).toContinuousLinearMap) y₀
    have hcoord : (fun y ↦ darwinianStep fM fN sM sN p q σSq y 2) =
        fun y ↦ ((1 - y 3) * sN) * y 0 := by
      funext y; simp
    rw [hcoord]
    refine ((((hasFDerivAt_const (1 : ℝ) y₀).sub (π 3).hasFDerivAt).mul_const sN).mul
      (π 0).hasFDerivAt).congr_fderiv ?_
    ext v
    simp [π, y₀, J, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  · change HasFDerivAt (fun y ↦ darwinianStep fM fN sM sN p q σSq y 3)
      (π 3 ∘L (Matrix.mulVecLin J).toContinuousLinearMap) y₀
    let Δ : (Fin 4 → ℝ) → ℝ := fun y ↦ sM * fM (zM_fn y) - sN * fN (zN_fn y)
    let R : (Fin 4 → ℝ) → ℝ :=
      fun y ↦ y 3 * (sM * fM (zM_fn y)) + (1 - y 3) * (sN * fN (zN_fn y))
    have hcoord : (fun y ↦ darwinianStep fM fN sM sN p q σSq y 3) =
        fun y ↦ y 3 + ((1 / 2 * σSq) * Δ y) * (R y)⁻¹ := by
      funext y
      simp only [darwinianStep_three, r0_apply, darwinianPop_one, darwinianPop_two,
        competingMigrant_apply, competingNonMigrant_apply, Δ, R, zM_fn, zN_fn, div_eq_mul_inv]
      ring
    rw [hcoord]
    have hΔ_y0 : Δ y₀ = 0 := by simp [Δ, hzM_y0, hzN_y0, hfM1, hfN1]
    have hR_y0 : R y₀ = 1 := by simp [R, y₀, hzM_y0, hzN_y0, hfM1, hfN1]
    have hΔ_fd := (hfM_fd.const_smul sM).sub (hfN_fd.const_smul sN)
    have hR_fd := ((π 3).hasFDerivAt.mul (hfM_fd.const_smul sM)).add
      (((hasFDerivAt_const (1 : ℝ) y₀).sub (π 3).hasFDerivAt).mul (hfN_fd.const_smul sN))
    have hR_inv_d : HasDerivAt Inv.inv (-(R y₀ ^ 2)⁻¹) (R y₀) :=
      hasDerivAt_inv (by rw [hR_y0]; exact one_ne_zero)
    have hR_inv_fd := hR_inv_d.comp_hasFDerivAt y₀ hR_fd
    have hnum_fd : HasFDerivAt (fun y ↦ (1 / 2 * σSq) * Δ y)
        ((1 / 2 * σSq) •
          (sM • (deriv fM (competingMigrant p x) • (π 1 + p • π 2)) -
            sN • (deriv fN (competingNonMigrant q x) • (π 2 + q • π 1)))) y₀ :=
      hΔ_fd.const_smul (1 / 2 * σSq)
    refine ((π 3).hasFDerivAt.add (hnum_fd.mul hR_inv_fd)).congr_fderiv ?_
    ext v
    simp [π, hΔ_y0, hR_y0, J, darwinianGradM_apply, darwinianGradN_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]
    ring

/-- Fréchet derivative of `darwinianStep` at `(x*(φ*), φ*)` equals `darwinianJacobian`. -/
theorem hasFDerivAt_darwinianStep_at_ess {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ} (σSq : ℝ)
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    let φ := essStrategy fM fN sM sN C₀ p q
    let x := upperPositiveEquilibrium fM fN sM sN p q C₀ φ
    HasFDerivAt (darwinianStep fM fN sM sN p q σSq)
      (Matrix.mulVecLin (darwinianJacobian fM fN sM sN p q φ σSq x)).toContinuousLinearMap
      (darwinianState x φ) := by
  intro φ x
  have hφ := essStrategy_mem_Ioo hH1 hH2 hq_cap hp_cap
  have hx : x ∈ nonnegCone :=
    posCone_subset_nonnegCone (upperPositiveEquilibrium_mem_posCone hH1 hH2 hH3 hφ)
  have hfM1 : sM * fM (competingMigrant p x) = 1 := by
    simpa [r0M_apply] using r0M_upperPositiveEquilibrium_essStrategy hH1 hH2 hH3 hq_cap hp_cap
  have hfN1 : sN * fN (competingNonMigrant q x) = 1 := by
    simpa [r0N_apply] using r0N_upperPositiveEquilibrium_essStrategy hH1 hH2 hH3 hq_cap hp_cap
  exact hasFDerivAt_darwinianStep_of_payoff_eq_one hH1 hH2 hH3.p_pos.le hH3.q_pos.le hx hfM1 hfN1

/-- Population-block quadratic eigenvalue invariant `r = a c + b d` of `darwinianJacobian`. -/
noncomputable def darwinianCharpolyR (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  darwinianEntryA fM fN p q x * (φ * sM) + darwinianEntryB fM fN p q x * ((1 - φ) * sN)

theorem darwinianCharpolyR_def :
    darwinianCharpolyR = fun (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) ↦
      darwinianEntryA fM fN p q x * (φ * sM) + darwinianEntryB fM fN p q x * ((1 - φ) * sN) := by
  rfl

@[grind =]
theorem darwinianCharpolyR_apply (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    darwinianCharpolyR fM fN sM sN p q φ x =
      darwinianEntryA fM fN p q x * (φ * sM) + darwinianEntryB fM fN p q x * ((1 - φ) * sN) := by
  rfl

/-- Strategy-coupling quadratic coefficient `u = e₀ g - f₀ h` of `darwinianJacobian`. -/
noncomputable def darwinianCharpolyU (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  darwinianGradM fM fN sM sN p q x * (sM * x 0) - darwinianGradN fM fN sM sN p q x * (sN * x 0)

theorem darwinianCharpolyU_def :
    darwinianCharpolyU = fun (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) ↦
      darwinianGradM fM fN sM sN p q x * (sM * x 0) -
        darwinianGradN fM fN sM sN p q x * (sN * x 0) := by rfl

@[grind =]
theorem darwinianCharpolyU_apply (fM fN : ℝ → ℝ) (sM sN p q : ℝ) (x : Fin 3 → ℝ) :
    darwinianCharpolyU fM fN sM sN p q x =
      darwinianGradM fM fN sM sN p q x * (sM * x 0) -
        darwinianGradN fM fN sM sN p q x * (sN * x 0) := by rfl

/-- Unit-speed determinant factor `K = (b e₀ - a f₀) (c h + d g)` of `darwinianJacobian`. -/
noncomputable def darwinianCharpolyK (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (darwinianEntryB fM fN p q x * darwinianGradM fM fN sM sN p q x -
    darwinianEntryA fM fN p q x * darwinianGradN fM fN sM sN p q x) *
    ((φ * sM) * (sN * x 0) + ((1 - φ) * sN) * (sM * x 0))

theorem darwinianCharpolyK_def :
    darwinianCharpolyK = fun (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) ↦
      (darwinianEntryB fM fN p q x * darwinianGradM fM fN sM sN p q x -
        darwinianEntryA fM fN p q x * darwinianGradN fM fN sM sN p q x) *
        ((φ * sM) * (sN * x 0) + ((1 - φ) * sN) * (sM * x 0)) := by rfl

@[grind =]
theorem darwinianCharpolyK_apply (fM fN : ℝ → ℝ) (sM sN p q φ : ℝ) (x : Fin 3 → ℝ) :
    darwinianCharpolyK fM fN sM sN p q φ x =
      (darwinianEntryB fM fN p q x * darwinianGradM fM fN sM sN p q x -
        darwinianEntryA fM fN p q x * darwinianGradN fM fN sM sN p q x) *
        ((φ * sM) * (sN * x 0) + ((1 - φ) * sN) * (sM * x 0)) := by rfl

/-- Quartic characteristic polynomial of `darwinianJacobian`:
`J_D(σ²).charpoly = X⁴ - X³ - C (r + σ² u) X² + C r X + C (K σ²)`. -/
theorem charpoly_darwinianJacobian (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ) (x : Fin 3 → ℝ) :
    (darwinianJacobian fM fN sM sN p q φ σSq x).charpoly =
      X ^ 4 - X ^ 3 -
        C (darwinianCharpolyR fM fN sM sN p q φ x + σSq * darwinianCharpolyU fM fN sM sN p q x) *
          X ^ 2 +
        C (darwinianCharpolyR fM fN sM sN p q φ x) * X +
        C (darwinianCharpolyK fM fN sM sN p q φ x * σSq) := by
  set J := darwinianJacobian fM fN sM sN p q φ σSq x
  have htr : J.trace = 1 := by simp [J, Matrix.trace, Fin.sum_univ_four]
  have hm2 : J.principalMinorSum 2 =
      -(darwinianCharpolyR fM fN sM sN p q φ x + σSq * darwinianCharpolyU fM fN sM sN p q x) := by
    rw [Matrix.principalMinorSum_two_fin_four, darwinianCharpolyR_apply, darwinianCharpolyU_apply]
    simp only [J, darwinianJacobian_zero_zero, darwinianJacobian_zero_one,
      darwinianJacobian_zero_two, darwinianJacobian_zero_three, darwinianJacobian_one_zero,
      darwinianJacobian_one_one, darwinianJacobian_one_two, darwinianJacobian_one_three,
      darwinianJacobian_two_zero, darwinianJacobian_two_one, darwinianJacobian_two_two,
      darwinianJacobian_two_three, darwinianJacobian_three_zero, darwinianJacobian_three_one,
      darwinianJacobian_three_two, darwinianJacobian_three_three]
    ring
  have hm3 : J.principalMinorSum 3 = -darwinianCharpolyR fM fN sM sN p q φ x := by
    rw [Matrix.principalMinorSum_three_fin_four, darwinianCharpolyR_apply]
    simp only [J, darwinianJacobian_zero_zero, darwinianJacobian_zero_one,
      darwinianJacobian_zero_two, darwinianJacobian_zero_three, darwinianJacobian_one_zero,
      darwinianJacobian_one_one, darwinianJacobian_one_two, darwinianJacobian_one_three,
      darwinianJacobian_two_zero, darwinianJacobian_two_one, darwinianJacobian_two_two,
      darwinianJacobian_two_three, darwinianJacobian_three_zero, darwinianJacobian_three_one,
      darwinianJacobian_three_two, darwinianJacobian_three_three]
    ring
  have hdet : J.det = darwinianCharpolyK fM fN sM sN p q φ x * σSq := by
    rw [Matrix.det_succ_column_zero (n := 3), Fin.sum_univ_four]
    simp only [J, darwinianJacobian_zero_zero, darwinianJacobian_one_zero,
      darwinianJacobian_two_zero, darwinianJacobian_three_zero, zero_mul, mul_zero, zero_add,
      add_zero]
    rw [Matrix.det_fin_three, Matrix.det_fin_three, darwinianCharpolyK_apply]
    dsimp only [Matrix.submatrix_apply, Fin.succAbove]
    norm_num
    ring
  rw [Matrix.charpoly_fin_four, htr, hm2, hm3, hdet]
  simp only [C_1, C_neg, one_mul]
  ring

/-- Evaluation of `(darwinianJacobian ...).charpoly` at `λ = 1` equals `σ² (K - u)`. -/
theorem eval_one_charpoly_darwinianJacobian (fM fN : ℝ → ℝ) (sM sN p q φ σSq : ℝ)
    (x : Fin 3 → ℝ) :
    (darwinianJacobian fM fN sM sN p q φ σSq x).charpoly.eval 1 =
      σSq * (darwinianCharpolyK fM fN sM sN p q φ x - darwinianCharpolyU fM fN sM sN p q x) := by
  rw [charpoly_darwinianJacobian]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  ring

-- Note on source typography: the Appendix display omits the positive factor `(1 / 2) x*₁` before
-- `x*_N s_M + x*_M s_N = s_M s_N x*₁`, leaving strict positivity `0 < K - u` unchanged.
/-- Algebraic simplification of the unit-root perturbation coefficient `K - u` at `(x*(φ*), φ*)`:
`K - u = (1 / 2) f'_M(x̂_M) f'_N(x̃_N) s_M² s_N² (x*₁)² (1 - p q)`. -/
theorem darwinian_eval_one_coeff_eq {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    let φ := essStrategy fM fN sM sN C₀ p q
    let x := upperPositiveEquilibrium fM fN sM sN p q C₀ φ
    darwinianCharpolyK fM fN sM sN p q φ x - darwinianCharpolyU fM fN sM sN p q x =
      (1 / 2) * deriv fM (migrantCarryingCapacity fM sM C₀) *
        deriv fN (nonMigrantCarryingCapacity fN sN) * sM ^ 2 * sN ^ 2 * (x 0) ^ 2 *
        (1 - p * q) := by
  intro φ x
  have hzM : competingMigrant p x = migrantCarryingCapacity fM sM C₀ :=
    competingMigrant_upperPositiveEquilibrium_essStrategy hH1 hH2 hH3 hq_cap hp_cap
  have hzN : competingNonMigrant q x = nonMigrantCarryingCapacity fN sN :=
    competingNonMigrant_upperPositiveEquilibrium_essStrategy hH1 hH2 hH3 hq_cap hp_cap
  have hfM_eq : fM (migrantCarryingCapacity fM sM C₀) = 1 / sM := by
    rw [eq_div_iff hH1.sM_pos.ne', mul_comm, mul_fM_migrantCarryingCapacity hH1]
  have hfN_eq : fN (nonMigrantCarryingCapacity fN sN) = 1 / sN := by
    rw [eq_div_iff hH2.sN_pos.ne', mul_comm, mul_fN_nonMigrantCarryingCapacity hH2]
  have hx1 : x 1 = φ * sM * x 0 := by
    change upperPositiveEquilibrium fM fN sM sN p q C₀ φ 1 =
      φ * sM * upperPositiveEquilibrium fM fN sM sN p q C₀ φ 0
    rw [upperPositiveEquilibrium_one, upperPositiveEquilibrium_zero]
  have hx2 : x 2 = (1 - φ) * sN * x 0 := by
    change upperPositiveEquilibrium fM fN sM sN p q C₀ φ 2 =
      (1 - φ) * sN * upperPositiveEquilibrium fM fN sM sN p q C₀ φ 0
    rw [upperPositiveEquilibrium_two, upperPositiveEquilibrium_zero]
  rw [darwinianCharpolyK_apply, darwinianCharpolyU_apply, darwinianEntryA_apply,
    darwinianEntryB_apply, darwinianGradM_apply, darwinianGradN_apply, hzM, hzN, hfM_eq, hfN_eq,
    hx1, hx2]
  have hsM0 := hH1.sM_pos.ne'
  have hsN0 := hH2.sN_pos.ne'
  field_simp [hsM0, hsN0]
  ring

/-- Strict positivity `u < K` (`0 < K - u`) of the unit-root perturbation coefficient at
`(x*(φ*), φ*)`. -/
theorem darwinian_eval_one_coeff_pos {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    let φ := essStrategy fM fN sM sN C₀ p q
    let x := upperPositiveEquilibrium fM fN sM sN p q C₀ φ
    darwinianCharpolyU fM fN sM sN p q x < darwinianCharpolyK fM fN sM sN p q φ x := by
  intro φ x
  rw [← sub_pos, darwinian_eval_one_coeff_eq hH1 hH2 hH3 hq_cap hp_cap]
  have hφ := essStrategy_mem_Ioo hH1 hH2 hq_cap hp_cap
  have hx0 : 0 < x 0 := by
    change 0 < upperPositiveEquilibrium fM fN sM sN p q C₀ φ 0
    rw [upperPositiveEquilibrium_zero]
    exact upperEggEquilibrium_pos hH1 hH2 hH3 hφ
  have hprod_deriv : 0 < deriv fM (migrantCarryingCapacity fM sM C₀) *
      deriv fN (nonMigrantCarryingCapacity fN sN) :=
    mul_pos_of_neg_of_neg (deriv_fM_migrantCarryingCapacity_neg hH1)
      (hH2.hderiv_neg _ (nonMigrantCarryingCapacity_pos hH2).le)
  have hpq : 0 < 1 - p * q := one_sub_mul_pos hH3
  have hsM := hH1.sM_pos
  have hsN := hH2.sN_pos
  calc 0 < (1 / 2) * (deriv fM (migrantCarryingCapacity fM sM C₀) *
        deriv fN (nonMigrantCarryingCapacity fN sN)) * sM ^ 2 * sN ^ 2 * (x 0) ^ 2 *
        (1 - p * q) := by positivity
    _ = (1 / 2) * deriv fM (migrantCarryingCapacity fM sM C₀) *
        deriv fN (nonMigrantCarryingCapacity fN sN) * sM ^ 2 * sN ^ 2 * (x 0) ^ 2 *
        (1 - p * q) := by ring

/-- At any positive equilibrium `x*(φ)` (`φ ∈ (0, 1)`), `darwinianCharpolyR` equals
`1 + x*₁ Q'_φ(x*₁)`. -/
theorem darwinian_pop_trace_sq_eq {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1) :
    darwinianCharpolyR fM fN sM sN p q φ (upperPositiveEquilibrium fM fN sM sN p q C₀ φ) =
      1 + upperEggEquilibrium fM fN sM sN p q C₀ φ *
        deriv (qPhi fM fN sM sN p q φ) (upperEggEquilibrium fM fN sM sN p q C₀ φ) := by
  set x := upperPositiveEquilibrium fM fN sM sN p q C₀ φ
  set x₀ := upperEggEquilibrium fM fN sM sN p q C₀ φ
  have hx0_nn : 0 ≤ x₀ := (upperEggEquilibrium_pos hH1 hH2 hH3 hφ).le
  have hx1 : x 1 = φ * sM * x₀ := upperPositiveEquilibrium_one fM fN sM sN p q C₀ φ
  have hx2 : x 2 = (1 - φ) * sN * x₀ := upperPositiveEquilibrium_two fM fN sM sN p q C₀ φ
  set zM := d1 sM sN p φ * x₀
  set zN := d2 sM sN q φ * x₀
  have hzM : competingMigrant p x = zM := by
    dsimp only [zM]; rw [competingMigrant_apply, d1_apply, hx1, hx2]; ring
  have hzN : competingNonMigrant q x = zN := by
    dsimp only [zN]; rw [competingNonMigrant_apply, d2_apply, hx1, hx2]; ring
  have hqPhi_one : φ * sM * fM zM + (1 - φ) * sN * fN zN = 1 := by
    simpa only [qPhi_apply, zM, zN] using qPhi_upperEggEquilibrium hH1 hH2 hH3 hφ
  have hderiv : deriv (qPhi fM fN sM sN p q φ) x₀ =
      d1 sM sN p φ * φ * sM * deriv fM zM + d2 sM sN q φ * (1 - φ) * sN * deriv fN zN :=
    deriv_qPhi hH1 hH2 hH3.p_pos hH3.q_pos (Set.Ioo_subset_Icc_self hφ) hx0_nn
  rw [darwinianCharpolyR_apply, darwinianEntryA_apply, darwinianEntryB_apply, hzM, hzN, hx1, hx2,
    hderiv, d1_apply, d2_apply]
  linear_combination hqPhi_one

/-- At any positive equilibrium `x*(φ)` (`φ ∈ (0, 1)`), `darwinianCharpolyR` lies strictly in
`(0, 1)`. -/
theorem darwinian_pop_trace_sq_mem_Ioo {fM fN : ℝ → ℝ} {sM sN p q C₀ φ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀) (hφ : φ ∈ Set.Ioo 0 1) :
    darwinianCharpolyR fM fN sM sN p q φ (upperPositiveEquilibrium fM fN sM sN p q C₀ φ) ∈
      Set.Ioo 0 1 := by
  set x := upperPositiveEquilibrium fM fN sM sN p q C₀ φ
  set x₀ := upperEggEquilibrium fM fN sM sN p q C₀ φ
  have hx0_pos : 0 < x₀ := upperEggEquilibrium_pos hH1 hH2 hH3 hφ
  have hx0_crit : C₀ / d1 sM sN p φ < x₀ := crit_lt_upperEggEquilibrium hH1 hH2 hH3 hφ
  have hx1 : x 1 = φ * sM * x₀ := upperPositiveEquilibrium_one fM fN sM sN p q C₀ φ
  have hx2 : x 2 = (1 - φ) * sN * x₀ := upperPositiveEquilibrium_two fM fN sM sN p q C₀ φ
  set zM := d1 sM sN p φ * x₀
  set zN := d2 sM sN q φ * x₀
  have hzM : competingMigrant p x = zM := by
    dsimp only [zM]; rw [competingMigrant_apply, d1_apply, hx1, hx2]; ring
  have hzN : competingNonMigrant q x = zN := by
    dsimp only [zN]; rw [competingNonMigrant_apply, d2_apply, hx1, hx2]; ring
  have hzM_exp : zM = (φ * sM + p * (1 - φ) * sN) * x₀ := by dsimp only [zM]; rw [d1_apply]
  have hzN_exp : zN = (q * φ * sM + (1 - φ) * sN) * x₀ := by dsimp only [zN]; rw [d2_apply]
  have hd1_pos : 0 < d1 sM sN p φ :=
    d1_pos hH1.sM_pos hH2.sN_pos hH3.p_pos (Set.Ioo_subset_Icc_self hφ)
  have hd2_pos : 0 < d2 sM sN q φ :=
    d2_pos hH1.sM_pos hH2.sN_pos hH3.q_pos (Set.Ioo_subset_Icc_self hφ)
  have hzM_gt_c0 : C₀ < zM := by
    dsimp only [zM]; rwa [div_lt_iff₀ hd1_pos, mul_comm] at hx0_crit
  have hzM_pos : 0 < zM := lt_trans hH1.hC₀_pos hzM_gt_c0
  have hzN_pos : 0 < zN := mul_pos hd2_pos hx0_pos
  constructor
  · have hlower_id : darwinianCharpolyR fM fN sM sN p q φ x =
        (φ * sM) * (fM zM + ((φ * sM + p * (1 - φ) * sN) * x₀) * deriv fM zM) +
          ((1 - φ) * sN) * (fN zN + ((q * φ * sM + (1 - φ) * sN) * x₀) * deriv fN zN) := by
      rw [darwinianCharpolyR_apply, darwinianEntryA_apply, darwinianEntryB_apply, hzM, hzN, hx1,
        hx2]
      ring
    rw [hlower_id, ← hzM_exp, ← hzN_exp]
    have hM := hH1.add_mul_deriv_pos hzM_pos
    have hN := hH2.add_mul_deriv_pos hzN_pos.le
    have hc : 0 < φ * sM := mul_pos hφ.1 hH1.sM_pos
    have hd : 0 < (1 - φ) * sN := mul_pos (sub_pos.mpr hφ.2) hH2.sN_pos
    positivity
  · rw [darwinian_pop_trace_sq_eq hH1 hH2 hH3 hφ,
      deriv_qPhi hH1 hH2 hH3.p_pos hH3.q_pos (Set.Ioo_subset_Icc_self hφ) hx0_pos.le]
    change 1 + x₀ * (d1 sM sN p φ * φ * sM * deriv fM zM +
      d2 sM sN q φ * (1 - φ) * sN * deriv fN zN) < 1
    have hterm1 : d1 sM sN p φ * φ * sM * deriv fM zM < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (mul_pos hd1_pos hφ.1) hH1.sM_pos)
        (hH1.hderiv_neg_gt _ hzM_gt_c0)
    have hterm2 : d2 sM sN q φ * (1 - φ) * sN * deriv fN zN < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (mul_pos hd2_pos (sub_pos.mpr hφ.2)) hH2.sN_pos)
        (hH2.hderiv_neg _ hzN_pos.le)
    linarith [mul_neg_of_pos_of_neg hx0_pos (add_neg hterm1 hterm2)]

/-- Schur stability of `darwinianJacobian` at `(x*(φ*), φ*)` for sufficiently small `σ² > 0`. -/
theorem exists_pos_sigma_darwinianJacobian_isSchurStable {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    let φ := essStrategy fM fN sM sN C₀ p q
    let x := upperPositiveEquilibrium fM fN sM sN p q C₀ φ
    ∃ δ > 0, ∀ σSq ∈ Set.Ioo 0 δ, (darwinianJacobian fM fN sM sN p q φ σSq x).IsSchurStable := by
  intro φ x
  have hφ : φ ∈ Set.Ioo 0 1 := essStrategy_mem_Ioo hH1 hH2 hq_cap hp_cap
  have hr_Ioo01 := darwinian_pop_trace_sq_mem_Ioo hH1 hH2 hH3 hφ
  set r := darwinianCharpolyR fM fN sM sN p q φ x
  set u := darwinianCharpolyU fM fN sM sN p q x
  set K := darwinianCharpolyK fM fN sM sN p q φ x
  have hr : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hr_Ioo01.1], hr_Ioo01.2⟩
  have huK := darwinian_eval_one_coeff_pos hH1 hH2 hH3 hq_cap hp_cap
  have hq : (X ^ 3 + C (0 : ℝ) * X ^ 2 + C (-r) * X + C (0 : ℝ)).HasRootsInUnitDisk := by
    rw [Polynomial.hasRootsInUnitDisk_cubic_iff]
    refine ⟨by linarith [hr.2], by linarith [hr.2], by simp, ?_⟩
    simpa [abs_lt] using hr
  have ha₃ : ContinuousAt (fun _ : ℝ ↦ (-1 : ℝ)) 0 := continuousAt_const
  have ha₂ : ContinuousAt (fun s : ℝ ↦ -(r + s * u)) 0 :=
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).neg
  have ha₁ : ContinuousAt (fun _ : ℝ ↦ r) 0 := continuousAt_const
  have ha₀ : ContinuousAt (fun s : ℝ ↦ K * s) 0 := continuousAt_const.mul continuousAt_id
  have h0 : X ^ 4 + C (-1 : ℝ) * X ^ 3 + C (-(r + 0 * u)) * X ^ 2 + C r * X + C (K * 0) =
      (X - 1) * (X ^ 3 + C (0 : ℝ) * X ^ 2 + C (-r) * X + C (0 : ℝ)) := by
    simp only [zero_mul, add_zero, mul_zero, map_zero, map_neg, map_one]
    ring
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    PaperLib.Polynomial.eventually_hasRootsInUnitDisk_quartic_iff_eval_one_pos
      hq ha₃ ha₂ ha₁ ha₀ h0
  refine ⟨δ, hδ_pos, fun σSq hσ ↦ ?_⟩
  rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk,
    charpoly_darwinianJacobian fM fN sM sN p q φ σSq x]
  have hpoly : X ^ 4 - X ^ 3 - C (r + σSq * u) * X ^ 2 + C r * X + C (K * σSq) =
      X ^ 4 + C (-1 : ℝ) * X ^ 3 + C (-(r + σSq * u)) * X ^ 2 + C r * X + C (K * σSq) := by
    simp only [map_neg, map_one]
    ring
  rw [hpoly, hδ σSq (by rw [abs_of_pos hσ.1]; exact hσ.2)]
  have hpos : 0 < σSq * (K - u) := mul_pos hσ.1 (sub_pos.mpr huK)
  linarith

/-- For all sufficiently small evolutionary speeds `σ² > 0`, `darwinianJacobian` is Schur-stable
and `(x*(φ*), φ*)` is a locally asymptotically stable fixed point of `darwinianStep`. -/
theorem exists_pos_sigma_isDiscreteLocallyAsymptoticallyStable_darwinianStep
    {fM fN : ℝ → ℝ} {sM sN p q C₀ : ℝ}
    (hH1 : IsMigrantAlleeFertility fM sM C₀) (hH2 : IsDecreasingFertility fN sN)
    (hH3 : IsSubthresholdUniqueness fM fN sM sN p q C₀)
    (hq_cap : q * migrantCarryingCapacity fM sM C₀ < nonMigrantCarryingCapacity fN sN)
    (hp_cap : p * nonMigrantCarryingCapacity fN sN < migrantCarryingCapacity fM sM C₀) :
    let φ := essStrategy fM fN sM sN C₀ p q
    let x := upperPositiveEquilibrium fM fN sM sN p q C₀ φ
    ∃ δ > 0, ∀ σSq ∈ Set.Ioo 0 δ,
      (darwinianJacobian fM fN sM sN p q φ σSq x).IsSchurStable ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (darwinianStep fM fN sM sN p q σSq)
          (darwinianState x φ) := by
  intro φ x
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_pos_sigma_darwinianJacobian_isSchurStable hH1 hH2 hH3 hq_cap hp_cap
  refine ⟨δ, hδ_pos, fun σSq hσ ↦ ?_⟩
  have hschur := hδ σSq hσ
  refine ⟨hschur, Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
    (darwinianStep_ess_eq_self σSq hH1 hH2 hH3 hq_cap hp_cap)
    (hasFDerivAt_darwinianStep_at_ess σSq hH1 hH2 hH3 hq_cap hp_cap) hschur⟩

end Papers.arxiv_2203_00321
