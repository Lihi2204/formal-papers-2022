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

public import PaperLib.Analysis.PDE.FisherKPP.Nonlinearity
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Core Definitions and Model Properties (`arxiv-2202.08915`)

Definitions of the nonlinear diffusivity and reaction functions `D(u) = β / (u + β)` and
`R(u) = β (1 - u) ln(1 + u / β)`, the general `b`-parameter nonclassical symmetry family,
the exact time-dependent solution `u(x, t)` and spatial domain length `L = π / (2 √(1 + β))`,
Helmholtz and linear eigenmodes, classical 1D and `n`-dimensional reaction-diffusion PDE predicates,
and basic monotonicity, concavity, and `IsFisherKPP` properties of `D` and `R`.

## Main declarations

* `Papers.arxiv_2202_08915.nonlinDiffusivity`, `Papers.arxiv_2202_08915.nonlinReaction`:
  diffusivity `D(u) = β / (u + β)` and reaction `R(u) = β (1 - u) ln(1 + u / β)`.
* `Papers.arxiv_2202_08915.bFamilyDiffusivity`, `Papers.arxiv_2202_08915.bFamilyReaction`:
  two-parameter family `D_b(u) = β(1 - b) / (α(u - b))`, `R_b(u) = β(1 - u) ln(1 - u / b)`.
* `Papers.arxiv_2202_08915.exactDomainLength`, `Papers.arxiv_2202_08915.exactSolution`:
  domain length `L(β) = π / (2 √(1 + β))` and exact solution formula `u(x, t)`.
* `Papers.arxiv_2202_08915.helmholtzTrigAnsatz`, `Papers.arxiv_2202_08915.bFamilyAnsatz`,
  `Papers.arxiv_2202_08915.bFamilyAnsatzRepaired`, `Papers.arxiv_2202_08915.linearMode`:
  Helmholtz, nonclassical symmetry, and linear separation-of-variables ansätze.
* `Papers.arxiv_2202_08915.SatisfiesReactionDiffusion1D`,
  `Papers.arxiv_2202_08915.SatisfiesHelmholtz1D`,
  `Papers.arxiv_2202_08915.SatisfiesFisherKPP1D`,
  `Papers.arxiv_2202_08915.SatisfiesLinearGrowth1D`,
  `Papers.arxiv_2202_08915.divergenceFlux`,
  `Papers.arxiv_2202_08915.SatisfiesReactionDiffusionND`:
  PDE and Helmholtz predicates in 1D and finite-dimensional inner product spaces.
* `Papers.arxiv_2202_08915.isFisherKPP_nonlinReaction`: verification that `nonlinReaction β`
  satisfies `TauCeti.PDE.IsFisherKPP` for every `β > 0`.

## Source correspondence

* `McCue__arXiv2020.tex` (`arXiv:2202.08915v1`):
  `\eqref{eq:generalreactiondiffusion}`, `\eqref{eq:FisherKPP}`, `\eqref{eq:exact}`,
  `\eqref{eq:DandR}`, `\eqref{eq:Psi}`, `\eqref{eq:diffusionreaction}`,
  `\eqref{eq:nonclasssolution}`, `\eqref{eq:linear1}`, and Figure 0.

## Formalization Notes

None in the definitions covered by this module; see `README.md#formalization-notes` for the sign
note on
`\eqref{eq:nonclasssolution}` (`bFamilyAnsatz` vs `bFamilyAnsatzRepaired`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_08915

open Filter Set
open scoped Topology Real ContDiff

/-! ### Nonlinear diffusivity and reaction terms -/

/-- Nonlinear diffusivity `D(u) = β / (u + β)`. -/
def nonlinDiffusivity (β u : ℝ) : ℝ := β / (u + β)

/-- Unapplied definitional equality for `nonlinDiffusivity`. -/
theorem nonlinDiffusivity_def (β : ℝ) :
    nonlinDiffusivity β = fun u ↦ β / (u + β) := by rfl

/-- Evaluation of `nonlinDiffusivity`. -/
@[simp]
theorem nonlinDiffusivity_apply (β u : ℝ) :
    nonlinDiffusivity β u = β / (u + β) := by rfl

/-- Monostable reaction term `R(u) = β (1 - u) ln(1 + u / β)`. -/
def nonlinReaction (β u : ℝ) : ℝ := β * (1 - u) * Real.log (1 + u / β)

/-- Unapplied definitional equality for `nonlinReaction`. -/
theorem nonlinReaction_def (β : ℝ) :
    nonlinReaction β = fun u ↦ β * (1 - u) * Real.log (1 + u / β) := by rfl

/-- Evaluation of `nonlinReaction`. -/
@[simp]
theorem nonlinReaction_apply (β u : ℝ) :
    nonlinReaction β u = β * (1 - u) * Real.log (1 + u / β) := by rfl

/-- Two-parameter diffusivity `D(u) = β (1 - b) / (α (u - b))`. -/
def bFamilyDiffusivity (α β b u : ℝ) : ℝ := β * (1 - b) / (α * (u - b))

/-- Unapplied definitional equality for `bFamilyDiffusivity`. -/
theorem bFamilyDiffusivity_def (α β b : ℝ) :
    bFamilyDiffusivity α β b = fun u ↦ β * (1 - b) / (α * (u - b)) := by rfl

/-- Evaluation of `bFamilyDiffusivity`. -/
@[simp]
theorem bFamilyDiffusivity_apply (α β b u : ℝ) :
    bFamilyDiffusivity α β b u = β * (1 - b) / (α * (u - b)) := by rfl

/-- Two-parameter reaction term `R(u) = β (1 - u) ln(1 - u / b)`. -/
def bFamilyReaction (β b u : ℝ) : ℝ := β * (1 - u) * Real.log (1 - u / b)

/-- Unapplied definitional equality for `bFamilyReaction`. -/
theorem bFamilyReaction_def (β b : ℝ) :
    bFamilyReaction β b = fun u ↦ β * (1 - u) * Real.log (1 - u / b) := by rfl

/-- Evaluation of `bFamilyReaction`. -/
@[simp]
theorem bFamilyReaction_apply (β b u : ℝ) :
    bFamilyReaction β b u = β * (1 - u) * Real.log (1 - u / b) := by rfl

/-- Specialization `b = -β`, `α = 1 + β` recovers `nonlinDiffusivity`. -/
theorem bFamilyDiffusivity_neg_self {β : ℝ} (hβ : 1 + β ≠ 0) (u : ℝ) :
    bFamilyDiffusivity (1 + β) β (-β) u = nonlinDiffusivity β u := by
  simp only [bFamilyDiffusivity_apply, nonlinDiffusivity_apply]
  have h1 : 1 - -β = 1 + β := by ring
  have h2 : u - -β = u + β := by ring
  rw [h1, h2]
  field_simp [hβ]

/-- Specialization `b = -β` recovers `nonlinReaction`. -/
theorem bFamilyReaction_neg_self (β u : ℝ) :
    bFamilyReaction β (-β) u = nonlinReaction β u := by
  simp only [bFamilyReaction_apply, nonlinReaction_apply, div_neg, sub_neg_eq_add]

/-! ### Exact domain length, exact solution, and symmetry / linear ansätze -/

/-- Right-endpoint domain length `L(β) = π / (2 √(1 + β))`. -/
def exactDomainLength (β : ℝ) : ℝ := Real.pi / (2 * Real.sqrt (1 + β))

/-- Unapplied definitional equality for `exactDomainLength`. -/
theorem exactDomainLength_def :
    exactDomainLength = fun β ↦ Real.pi / (2 * Real.sqrt (1 + β)) := by rfl

/-- Evaluation of `exactDomainLength`. -/
@[simp]
theorem exactDomainLength_apply (β : ℝ) :
    exactDomainLength β = Real.pi / (2 * Real.sqrt (1 + β)) := by rfl

/-- Exact one-parameter time-dependent solution
`u(x, t) = β (exp(ln(1 + u₀ / β) exp(-β t) cos(√(1 + β) x)) - 1)`. -/
def exactSolution (β u₀ x t : ℝ) : ℝ :=
  β * (Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * t) *
    Real.cos (Real.sqrt (1 + β) * x)) - 1)

/-- Unapplied definitional equality for `exactSolution`. -/
theorem exactSolution_def (β u₀ : ℝ) :
    exactSolution β u₀ = fun x t ↦
      β * (Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * t) *
        Real.cos (Real.sqrt (1 + β) * x)) - 1) := by rfl

/-- Evaluation of `exactSolution`. -/
@[simp]
theorem exactSolution_apply (β u₀ x t : ℝ) :
    exactSolution β u₀ x t =
      β * (Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * t) *
        Real.cos (Real.sqrt (1 + β) * x)) - 1) := by rfl

/-- General trigonometric Helmholtz solution `Ψ(x) = c₁ sin(k x) + c₂ cos(k x)`. -/
def helmholtzTrigAnsatz (k c₁ c₂ x : ℝ) : ℝ :=
  c₁ * Real.sin (k * x) + c₂ * Real.cos (k * x)

/-- Unapplied definitional equality for `helmholtzTrigAnsatz`. -/
theorem helmholtzTrigAnsatz_def (k c₁ c₂ : ℝ) :
    helmholtzTrigAnsatz k c₁ c₂ = fun x ↦ c₁ * Real.sin (k * x) + c₂ * Real.cos (k * x) := by rfl

/-- Evaluation of `helmholtzTrigAnsatz`. -/
@[simp]
theorem helmholtzTrigAnsatz_apply (k c₁ c₂ x : ℝ) :
    helmholtzTrigAnsatz k c₁ c₂ x = c₁ * Real.sin (k * x) + c₂ * Real.cos (k * x) := by rfl

/-- Nonclassical symmetry ansatz as written in the paper:
`u(x, t) = b (1 - exp((α / (β (b - 1))) exp(-β t) Ψ(x)))`. -/
def bFamilyAnsatz (α β b : ℝ) (Ψ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  b * (1 - Real.exp (α / (β * (b - 1)) * Real.exp (-β * t) * Ψ x))

/-- Unapplied definitional equality for `bFamilyAnsatz`. -/
theorem bFamilyAnsatz_def (α β b : ℝ) (Ψ : ℝ → ℝ) :
    bFamilyAnsatz α β b Ψ = fun x t ↦
      b * (1 - Real.exp (α / (β * (b - 1)) * Real.exp (-β * t) * Ψ x)) := by rfl

/-- Evaluation of `bFamilyAnsatz`. -/
@[simp]
theorem bFamilyAnsatz_apply (α β b : ℝ) (Ψ : ℝ → ℝ) (x t : ℝ) :
    bFamilyAnsatz α β b Ψ x t =
      b * (1 - Real.exp (α / (β * (b - 1)) * Real.exp (-β * t) * Ψ x)) := by rfl

/-- Sign-repaired nonclassical symmetry ansatz matching `∫₀^u D(v) dv = exp(-β t) Ψ(x)`:
`u(x, t) = b (1 - exp((α / (β (1 - b))) exp(-β t) Ψ(x)))`. -/
def bFamilyAnsatzRepaired (α β b : ℝ) (Ψ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  b * (1 - Real.exp (α / (β * (1 - b)) * Real.exp (-β * t) * Ψ x))

/-- Unapplied definitional equality for `bFamilyAnsatzRepaired`. -/
theorem bFamilyAnsatzRepaired_def (α β b : ℝ) (Ψ : ℝ → ℝ) :
    bFamilyAnsatzRepaired α β b Ψ = fun x t ↦
      b * (1 - Real.exp (α / (β * (1 - b)) * Real.exp (-β * t) * Ψ x)) := by rfl

/-- Evaluation of `bFamilyAnsatzRepaired`. -/
@[simp]
theorem bFamilyAnsatzRepaired_apply (α β b : ℝ) (Ψ : ℝ → ℝ) (x t : ℝ) :
    bFamilyAnsatzRepaired α β b Ψ x t =
      b * (1 - Real.exp (α / (β * (1 - b)) * Real.exp (-β * t) * Ψ x)) := by rfl

/-- Separation-of-variables eigenmode for `u_t = u_xx + u` on `(0, L)` with `u_x(0, t) = 0` and
`u(L, t) = 0`. -/
def linearMode (L : ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  Real.exp ((1 - ((2 * (n : ℝ) + 1) * Real.pi / (2 * L)) ^ 2) * t) *
    Real.cos ((2 * (n : ℝ) + 1) * Real.pi * x / (2 * L))

/-- Unapplied definitional equality for `linearMode`. -/
theorem linearMode_def (L : ℝ) (n : ℕ) :
    linearMode L n = fun x t ↦
      Real.exp ((1 - ((2 * (n : ℝ) + 1) * Real.pi / (2 * L)) ^ 2) * t) *
        Real.cos ((2 * (n : ℝ) + 1) * Real.pi * x / (2 * L)) := by rfl

/-- Evaluation of `linearMode`. -/
@[simp]
theorem linearMode_apply (L : ℝ) (n : ℕ) (x t : ℝ) :
    linearMode L n x t =
      Real.exp ((1 - ((2 * (n : ℝ) + 1) * Real.pi / (2 * L)) ^ 2) * t) *
        Real.cos ((2 * (n : ℝ) + 1) * Real.pi * x / (2 * L)) := by rfl

/-! ### Classical PDE and ODE predicates -/

/-- Pointwise classical solution predicate for the 1D reaction-diffusion PDE
`∂_t u = ∂_x(D(u) ∂_x u) + R(u)` at `(x, t)` with explicit differentiability guards. -/
def SatisfiesReactionDiffusion1D (D R : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ u x s) t ∧
  DifferentiableAt ℝ (fun y ↦ u y t) x ∧
  DifferentiableAt ℝ (fun y ↦ D (u y t) * deriv (fun z ↦ u z t) y) x ∧
  deriv (fun s ↦ u x s) t =
    deriv (fun y ↦ D (u y t) * deriv (fun z ↦ u z t) y) x + R (u x t)

/-- Unfolding equivalence for `SatisfiesReactionDiffusion1D`. -/
theorem satisfiesReactionDiffusion1D_iff (D R : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    SatisfiesReactionDiffusion1D D R u x t ↔
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (fun y ↦ D (u y t) * deriv (fun z ↦ u z t) y) x ∧
      deriv (fun s ↦ u x s) t =
        deriv (fun y ↦ D (u y t) * deriv (fun z ↦ u z t) y) x + R (u x t) :=
  Iff.rfl

/-- Pointwise classical solution predicate for the 1D Helmholtz equation `Ψ''(x) + α Ψ(x) = 0`. -/
def SatisfiesHelmholtz1D (α : ℝ) (Ψ : ℝ → ℝ) (x : ℝ) : Prop :=
  DifferentiableAt ℝ Ψ x ∧
  DifferentiableAt ℝ (deriv Ψ) x ∧
  deriv (deriv Ψ) x + α * Ψ x = 0

/-- Unfolding equivalence for `SatisfiesHelmholtz1D`. -/
theorem satisfiesHelmholtz1D_iff (α : ℝ) (Ψ : ℝ → ℝ) (x : ℝ) :
    SatisfiesHelmholtz1D α Ψ x ↔
      DifferentiableAt ℝ Ψ x ∧
      DifferentiableAt ℝ (deriv Ψ) x ∧
      deriv (deriv Ψ) x + α * Ψ x = 0 :=
  Iff.rfl

/-- Pointwise classical solution predicate for the 1D Fisher-KPP equation
`∂_t u = ∂_x² u + u (1 - u)` at `(x, t)`. -/
def SatisfiesFisherKPP1D (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  SatisfiesReactionDiffusion1D (fun _ ↦ 1) (fun s ↦ s * (1 - s)) u x t

/-- Equivalence between `SatisfiesFisherKPP1D` and `∂_t u = ∂_x² u + u (1 - u)`. -/
theorem satisfiesFisherKPP1D_iff (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    SatisfiesFisherKPP1D u x t ↔
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (deriv (fun z ↦ u z t)) x ∧
      deriv (fun s ↦ u x s) t =
        deriv (deriv (fun z ↦ u z t)) x + u x t * (1 - u x t) := by
  simp [SatisfiesFisherKPP1D, SatisfiesReactionDiffusion1D]

/-- Pointwise classical solution predicate for the 1D linear growth equation
`∂_t u = ∂_x² u + u` at `(x, t)`. -/
def SatisfiesLinearGrowth1D (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  SatisfiesReactionDiffusion1D (fun _ ↦ 1) id u x t

/-- Equivalence between `SatisfiesLinearGrowth1D` and `∂_t u = ∂_x² u + u`. -/
theorem satisfiesLinearGrowth1D_iff (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    SatisfiesLinearGrowth1D u x t ↔
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (deriv (fun z ↦ u z t)) x ∧
      deriv (fun s ↦ u x s) t = deriv (deriv (fun z ↦ u z t)) x + u x t := by
  simp [SatisfiesLinearGrowth1D, SatisfiesReactionDiffusion1D]

/-- Divergence flux `div(D(v) ∇v)(x)` on a finite-dimensional real inner product space `E`, defined
as `TauCeti.traceL (fderiv ℝ (fun y ↦ D (v y) • fderiv ℝ v y) x)`. -/
def divergenceFlux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (D : ℝ → ℝ) (v : E → ℝ) (x : E) : ℝ :=
  TauCeti.traceL (fderiv ℝ (fun y ↦ D (v y) • fderiv ℝ v y) x)

/-- Definitional identity for `divergenceFlux`. -/
theorem divergenceFlux_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (D : ℝ → ℝ) (v : E → ℝ) (x : E) :
    divergenceFlux D v x = TauCeti.traceL (fderiv ℝ (fun y ↦ D (v y) • fderiv ℝ v y) x) := by
  rfl

/-- For unit diffusivity `D ≡ 1`, `divergenceFlux` reduces to the Laplacian `Δ v x`. -/
theorem divergenceFlux_const_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E → ℝ) (x : E) :
    divergenceFlux (fun _ ↦ 1) v x = Laplacian.laplacian v x := by
  rw [divergenceFlux_def]
  simp_rw [one_smul]
  exact (TauCeti.laplacian_eq_traceL v x).symm

/-- Pointwise classical solution predicate for the `n`-dimensional reaction-diffusion PDE
`∂_t u = div(D(u) ∇u) + R(u)` on a finite-dimensional real inner product space `E`. -/
def SatisfiesReactionDiffusionND {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (D R : ℝ → ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ u x s) t ∧
  DifferentiableAt ℝ (fun y ↦ u y t) x ∧
  DifferentiableAt ℝ (fun y ↦ D (u y t) • fderiv ℝ (fun z ↦ u z t) y) x ∧
  deriv (fun s ↦ u x s) t = divergenceFlux D (fun y ↦ u y t) x + R (u x t)

/-- Unfolding equivalence for `SatisfiesReactionDiffusionND`. -/
theorem satisfiesReactionDiffusionND_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (D R : ℝ → ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    SatisfiesReactionDiffusionND D R u x t ↔
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (fun y ↦ D (u y t) • fderiv ℝ (fun z ↦ u z t) y) x ∧
      deriv (fun s ↦ u x s) t = divergenceFlux D (fun y ↦ u y t) x + R (u x t) :=
  Iff.rfl

/-! ### Domain length, diffusivity, and reaction properties -/

/-- `exactDomainLength β > 0` for `β > -1`. -/
theorem exactDomainLength_pos {β : ℝ} (hβ : -1 < β) : 0 < exactDomainLength β := by
  rw [exactDomainLength_apply]
  have h1 : 0 < 1 + β := by linarith
  positivity

/-- `exactDomainLength β < π / 2` whenever `β > 0`. -/
theorem exactDomainLength_lt_pi_div_two {β : ℝ} (hβ : 0 < β) :
    exactDomainLength β < Real.pi / 2 := by
  rw [exactDomainLength_apply]
  have hs : 1 < Real.sqrt (1 + β) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + β) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  exact div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith)

/-- `exactDomainLength` is strictly decreasing on `(-1, ∞)`. -/
theorem strictAntiOn_exactDomainLength : StrictAntiOn exactDomainLength (Ioi (-1 : ℝ)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  simp only [exactDomainLength_apply]
  have h1 : 0 < 1 + β₁ := by linarith [mem_Ioi.mp hβ₁]
  have hs : Real.sqrt (1 + β₁) < Real.sqrt (1 + β₂) :=
    Real.sqrt_lt_sqrt h1.le (by linarith)
  exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)

/-- Eigenvalue relation `π² / (4 L(β)²) - 1 = β` for `β > -1`. -/
theorem pi_sq_div_four_mul_exactDomainLength_sq_sub_one {β : ℝ} (hβ : -1 < β) :
    Real.pi ^ 2 / (4 * exactDomainLength β ^ 2) - 1 = β := by
  rw [exactDomainLength_apply]
  have h1 : 0 < 1 + β := by linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq : Real.sqrt (1 + β) ^ 2 = 1 + β := Real.sq_sqrt h1.le
  field_simp
  rw [hsq]
  ring

/-- `nonlinDiffusivity β 0 = 1` for `β ≠ 0`. -/
theorem nonlinDiffusivity_zero {β : ℝ} (hβ : β ≠ 0) : nonlinDiffusivity β 0 = 1 := by
  simp [nonlinDiffusivity_apply, hβ]

/-- `nonlinDiffusivity β u > 0` for `β > 0` and `u > -β`. -/
theorem nonlinDiffusivity_pos {β u : ℝ} (hβ : 0 < β) (hu : -β < u) :
    0 < nonlinDiffusivity β u := by
  rw [nonlinDiffusivity_apply]
  exact div_pos hβ (by linarith)

/-- `nonlinDiffusivity β` is strictly decreasing on `(-β, ∞)` for `β > 0`. -/
theorem strictAntiOn_nonlinDiffusivity {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (nonlinDiffusivity β) (Ioi (-β)) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  simp only [nonlinDiffusivity_apply]
  have h1 : 0 < u₁ + β := by linarith [mem_Ioi.mp hu₁]
  exact div_lt_div_of_pos_left hβ h1 (by linarith)

/-- Derivative of `nonlinDiffusivity β` for `u + β ≠ 0`. -/
theorem hasDerivAt_nonlinDiffusivity {β u : ℝ} (hu : u + β ≠ 0) :
    HasDerivAt (nonlinDiffusivity β) (-β / (u + β) ^ 2) u := by
  rw [nonlinDiffusivity_def]
  have h : HasDerivAt (fun v : ℝ ↦ v + β) 1 u := (hasDerivAt_id u).add_const β
  exact ((hasDerivAt_const u β).div h hu).congr_deriv (by ring)

/-- Zero `R(0) = 0`. -/
theorem nonlinReaction_zero (β : ℝ) : nonlinReaction β 0 = 0 := by
  simp [nonlinReaction_apply]

/-- Zero `R(1) = 0`. -/
theorem nonlinReaction_one (β : ℝ) : nonlinReaction β 1 = 0 := by
  simp [nonlinReaction_apply]

/-- Positivity `R(u) > 0` on `(0, 1)` for `β > 0`. -/
theorem nonlinReaction_pos {β u : ℝ} (hβ : 0 < β) (hu0 : 0 < u) (hu1 : u < 1) :
    0 < nonlinReaction β u := by
  rw [nonlinReaction_apply]
  have h1 : 0 < 1 - u := by linarith
  have hlog : 0 < Real.log (1 + u / β) := Real.log_pos (by linarith [div_pos hu0 hβ])
  positivity

/-- Negativity `R(u) < 0` for `u > 1` (`β > 0`). -/
theorem nonlinReaction_neg_of_gt_one {β u : ℝ} (hβ : 0 < β) (hu1 : 1 < u) :
    nonlinReaction β u < 0 := by
  rw [nonlinReaction_apply]
  have hu0 : 0 < u := by linarith
  have h1 : 1 - u < 0 := by linarith
  have hlog : 0 < Real.log (1 + u / β) := Real.log_pos (by linarith [div_pos hu0 hβ])
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ h1) hlog

/-- Negativity `R(u) < 0` for `-β < u < 0` (`β > 0`). -/
theorem nonlinReaction_neg_of_lt_zero {β u : ℝ} (hβ : 0 < β) (hu0 : -β < u) (hu : u < 0) :
    nonlinReaction β u < 0 := by
  rw [nonlinReaction_apply]
  have h1 : 0 < 1 - u := by linarith
  have hpos : 0 < 1 + u / β := by
    rw [one_add_div hβ.ne']
    exact div_pos (by linarith) hβ
  have hlt1 : 1 + u / β < 1 := by
    linarith [div_neg_of_neg_of_pos hu hβ]
  have hlog : Real.log (1 + u / β) < 0 := Real.log_neg hpos hlt1
  exact mul_neg_of_pos_of_neg (mul_pos hβ h1) hlog

/-- Derivative formula for `nonlinReaction β` on `(-β, ∞)`. -/
theorem hasDerivAt_nonlinReaction {β u : ℝ} (hβ : 0 < β) (hu : -β < u) :
    HasDerivAt (nonlinReaction β) (β * ((1 - u) / (u + β) - Real.log (1 + u / β))) u := by
  rw [nonlinReaction_def]
  have harg : 1 + u / β ≠ 0 := by
    rw [one_add_div hβ.ne']
    exact div_ne_zero (by linarith) hβ.ne'
  have hlin : HasDerivAt (fun v : ℝ ↦ β * (1 - v)) (-β) u := by
    simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul β
  have hlog : HasDerivAt (fun v : ℝ ↦ Real.log (1 + v / β)) ((u + β)⁻¹) u := by
    have hinner : HasDerivAt (fun v : ℝ ↦ 1 + v / β) (1 / β) u := by
      simpa using (hasDerivAt_id u).div_const β |>.const_add (1 : ℝ)
    refine (hinner.log harg).congr_deriv ?_
    field_simp [hβ.ne']
    ring
  refine (hlin.mul hlog).congr_deriv ?_
  have hub : u + β ≠ 0 := by linarith
  field_simp [hub]
  ring

/-- `nonlinReaction β` is smooth (`C^∞`) on `(-β, ∞)`. -/
theorem contDiffOn_nonlinReaction {β : ℝ} (hβ : 0 < β) :
    ContDiffOn ℝ ∞ (nonlinReaction β) (Ioi (-β)) := by
  rw [nonlinReaction_def]
  refine (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)).mul ?_
  refine ContDiffOn.log (contDiffOn_const.add (contDiffOn_id.div_const β)) fun u hu ↦ ?_
  have : 0 < u + β := by linarith [mem_Ioi.mp hu]
  rw [one_add_div hβ.ne']
  exact div_ne_zero (by linarith) hβ.ne'

/-- `nonlinReaction β` is strictly concave on `(-β, ∞)` for `β > 0`. -/
theorem strictConcaveOn_nonlinReaction {β : ℝ} (hβ : 0 < β) :
    StrictConcaveOn ℝ (Ioi (-β)) (nonlinReaction β) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi (-β))
    (contDiffOn_nonlinReaction hβ).continuousOn ?_
  rw [interior_Ioi]
  intro u₁ hu₁ u₂ hu₂ hlt
  have h1 : 0 < u₁ + β := by linarith [mem_Ioi.mp hu₁]
  have h2 : 0 < u₂ + β := by linarith [mem_Ioi.mp hu₂]
  rw [(hasDerivAt_nonlinReaction hβ hu₁).deriv, (hasDerivAt_nonlinReaction hβ hu₂).deriv]
  have harg1 : 0 < 1 + u₁ / β := by
    rw [one_add_div hβ.ne']; exact div_pos (by linarith) hβ
  have hlog : Real.log (1 + u₁ / β) < Real.log (1 + u₂ / β) := by
    refine Real.log_lt_log harg1 ?_
    linarith [div_lt_div_of_pos_right hlt hβ]
  have hrat : (1 - u₂) / (u₂ + β) < (1 - u₁) / (u₁ + β) := by
    rw [div_lt_div_iff₀ h2 h1]
    nlinarith
  nlinarith

/-- Unique local/global maximizer of `nonlinReaction β` on `[0, 1]` lies in `(0, 1)`. -/
theorem existsUnique_maxOn_nonlinReaction {β : ℝ} (hβ : 0 < β) :
    ∃! u_star ∈ Ioo (0 : ℝ) 1,
      IsMaxOn (nonlinReaction β) (Icc 0 1) u_star ∧ deriv (nonlinReaction β) u_star = 0 := by
  have hcont : ContinuousOn (nonlinReaction β) (Icc 0 1) :=
    (contDiffOn_nonlinReaction hβ).continuousOn.mono fun u hu ↦ by
      rw [mem_Ioi]; linarith [hu.1]
  obtain ⟨u_star, hu_mem, hu_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    hcont
  have hpos_half : 0 < nonlinReaction β (1 / 2) :=
    nonlinReaction_pos hβ (by norm_num) (by norm_num)
  have hhalf_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hu_pos : 0 < u_star := by
    rcases eq_or_lt_of_le hu_mem.1 with rfl | hgt
    · have hle : nonlinReaction β (1 / 2) ≤ nonlinReaction β 0 := hu_max hhalf_mem
      rw [nonlinReaction_zero] at hle
      linarith
    · exact hgt
  have hu_lt_one : u_star < 1 := by
    rcases eq_or_lt_of_le hu_mem.2 with rfl | hlt
    · have hle : nonlinReaction β (1 / 2) ≤ nonlinReaction β 1 := hu_max hhalf_mem
      rw [nonlinReaction_one] at hle
      linarith
    · exact hlt
  have hIoo : u_star ∈ Ioo (0 : ℝ) 1 := ⟨hu_pos, hu_lt_one⟩
  have hderiv : deriv (nonlinReaction β) u_star = 0 :=
    (hu_max.isLocalMax (Icc_mem_nhds hu_pos hu_lt_one)).deriv_eq_zero
  refine ⟨u_star, ⟨hIoo, hu_max, hderiv⟩, ?_⟩
  rintro v ⟨hvIoo, _, hvderiv⟩
  have hderiv_v : HasDerivAt (nonlinReaction β)
      (β * ((1 - v) / (v + β) - Real.log (1 + v / β))) v :=
    hasDerivAt_nonlinReaction hβ (by linarith [hvIoo.1])
  have hderiv_u : HasDerivAt (nonlinReaction β)
      (β * ((1 - u_star) / (u_star + β) - Real.log (1 + u_star / β))) u_star :=
    hasDerivAt_nonlinReaction hβ (by linarith [hu_pos])
  by_contra hne
  have hd_u : β * ((1 - u_star) / (u_star + β) - Real.log (1 + u_star / β)) = 0 := by
    rw [← hderiv_u.deriv]; exact hderiv
  have hd_v : β * ((1 - v) / (v + β) - Real.log (1 + v / β)) = 0 := by
    rw [← hderiv_v.deriv]; exact hvderiv
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (1 - u_star) / (u_star + β) < (1 - v) / (v + β) := by
      rw [div_lt_div_iff₀ (by linarith [hu_pos]) (by linarith [hvIoo.1])]
      nlinarith
    have h2 : Real.log (1 + v / β) < Real.log (1 + u_star / β) := by
      refine Real.log_lt_log ?_ ?_
      · rw [one_add_div hβ.ne']; exact div_pos (by linarith [hvIoo.1]) hβ
      · linarith [div_lt_div_of_pos_right hlt hβ]
    nlinarith
  · have h1 : (1 - v) / (v + β) < (1 - u_star) / (u_star + β) := by
      rw [div_lt_div_iff₀ (by linarith [hvIoo.1]) (by linarith [hu_pos])]
      nlinarith
    have h2 : Real.log (1 + u_star / β) < Real.log (1 + v / β) := by
      refine Real.log_lt_log ?_ ?_
      · rw [one_add_div hβ.ne']; exact div_pos (by linarith [hu_pos]) hβ
      · linarith [div_lt_div_of_pos_right hgt hβ]
    nlinarith

/-- For every `β > 0`, `nonlinReaction β` satisfies the canonical `TauCeti.PDE.IsFisherKPP`
monostable nonlinearity condition. -/
theorem isFisherKPP_nonlinReaction {β : ℝ} (hβ : 0 < β) :
    TauCeti.PDE.IsFisherKPP (nonlinReaction β) := by
  rw [TauCeti.PDE.isFisherKPP_iff]
  refine ⟨?_, nonlinReaction_zero β, nonlinReaction_one β,
    fun s hs ↦ nonlinReaction_pos hβ hs.1 hs.2, ?_⟩
  · exact ((contDiffOn_nonlinReaction hβ).mono fun s hs ↦ by
      rw [mem_Ioi]; linarith [hs.1]).of_le (by simp)
  · have hconc : ConcaveOn ℝ (Ioi (-β)) (nonlinReaction β) :=
      (strictConcaveOn_nonlinReaction hβ).concaveOn
    have hslope := hconc.slope_anti (x := (0 : ℝ)) (mem_Ioi.mpr (by linarith))
    intro a ha b hb hab
    have hle := hslope ⟨mem_Ioi.mpr (by linarith [ha.1]), ha.1.ne'⟩
      ⟨mem_Ioi.mpr (by linarith [hb.1]), hb.1.ne'⟩ hab
    simpa [slope, nonlinReaction_zero, vsub_eq_sub, sub_zero, smul_eq_mul, div_eq_inv_mul]
      using hle

end Papers.arxiv_2202_08915

end
