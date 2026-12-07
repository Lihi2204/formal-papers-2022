module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amit Acharya, "A dual variational principle for nonlinear dislocation dynamics",
arXiv:2211.00079 (2022-10-27), https://arxiv.org/abs/2211.00079. Original paper copyright
(c) 2022 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2211_00079.VariationalCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Dual Variational Principle for Nonlinear Dislocation Mechanics: Action and Stationarity

This module formalizes the primal partial differential equations of finite-deformation dislocation
dynamics on $\Omega \times (0, T) \subset \mathbb{R}^3 \times \mathbb{R}$, the dual pairing with
$D = (A, \theta, \lambda, B)$, the pre-action $\widehat{S}_H$ and its integration-by-parts
equivalence, the algebraic stationarity system $\partial_U \mathcal{L}_H = 0$, and the reduced
dual action $S_H$. First variation and Euler--Lagrange recovery are developed in
`Papers.arxiv_2211_00079.NonlinearDislocationVariation`.

## Main declarations

* `leviCivita`, `sum_leviCivita_mul_leviCivita`: 3D alternating symbol $e_{ijk}$ and contraction.
* `incompatibilityResidual`, `distortionEvolutionResidual`, `massBalanceResidual`,
  `momentumBalanceResidual`, `IsNonlinearDislocationSolution`,
  `distortionEvolutionResidual_eq_convective_of_incompatibility_eq_zero`,
  `isNonlinearDislocationSolution_zero_alpha_iff`: primal nonlinear dislocation PDE system.
* `nonlinearDislocDualPairing`, `nonlinearDislocLagrangian`, `nonlinearDislocPreAction`,
  `nonlinearDislocPreAction_eq_integral_residual_pairing`: pre-action and integration by parts.
* `lagrangianPartialW`, `lagrangianPartialRho`, `lagrangianPartialV`, `lagrangianPartialAlpha`,
  `IsNonlinearDislocStationary`, `nonlinearDislocDualAction`,
  `hasDerivAt_nonlinearDislocLagrangian_primal`: algebraic stationarity and reduced dual action.

## Source correspondence

* `Dislocations_dual.tex` (`arXiv:2211.00079v4`), Section 3
  (`\label{sec:dual_finite_disloc}`, lines 123–208):
  - `\label{eq:FDM}` (lines 126–134): `incompatibilityResidual`, `distortionEvolutionResidual`,
    `massBalanceResidual`, `momentumBalanceResidual`, `IsNonlinearDislocationSolution`,
    `distortionEvolutionResidual_eq_convective_of_incompatibility_eq_zero`,
    `isNonlinearDislocationSolution_zero_alpha_iff`.
  - Pre-action $\widehat{S}_H$ (lines 137–151): `nonlinearDislocLagrangian`,
    `nonlinearDislocPreAction`, `nonlinearDislocPreAction_eq_integral_residual_pairing`.
  - `\label{eq:Uofdee}`, `\label{eq:invert}` (lines 153–208):
    `lagrangianPartialW`, `lagrangianPartialRho`, `lagrangianPartialV`, `lagrangianPartialAlpha`,
    `IsNonlinearDislocStationary`, `nonlinearDislocDualAction`,
    `hasDerivAt_nonlinearDislocLagrangian_primal`.

## Formalization Notes

None in this module (the display symbol typo $r_{rkj}$ for $e_{rkj}$ in `\label{eq:var_SH}` is
documented in `Papers.arxiv_2211_00079.NonlinearDislocationVariation`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace Papers.arxiv_2211_00079

/-! ### Three-Dimensional Levi-Civita Alternating Tensor -/

section LeviCivita

/-- Three-dimensional Levi-Civita alternating symbol $e_{ijk}$ on `Fin 3`. -/
def leviCivita (i j k : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) then 1
  else if (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then -1
  else 0

theorem leviCivita_def : leviCivita = fun i j k ↦ leviCivita i j k := by rfl

@[grind =] theorem leviCivita_apply (i j k : Fin 3) : leviCivita i j k =
    if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) then 1
    else if (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then -1
    else 0 := by rfl

@[simp] theorem leviCivita_012 : leviCivita 0 1 2 = 1 := by simp [leviCivita]
@[simp] theorem leviCivita_120 : leviCivita 1 2 0 = 1 := by simp [leviCivita]
@[simp] theorem leviCivita_201 : leviCivita 2 0 1 = 1 := by simp [leviCivita]
@[simp] theorem leviCivita_021 : leviCivita 0 2 1 = -1 := by simp [leviCivita]
@[simp] theorem leviCivita_210 : leviCivita 2 1 0 = -1 := by simp [leviCivita]
@[simp] theorem leviCivita_102 : leviCivita 1 0 2 = -1 := by simp [leviCivita]

@[simp] theorem leviCivita_self_fst (i k : Fin 3) : leviCivita i i k = 0 := by
  fin_cases i <;> fin_cases k <;> simp [leviCivita]

@[simp] theorem leviCivita_self_snd (i j : Fin 3) : leviCivita i j i = 0 := by
  fin_cases i <;> fin_cases j <;> simp [leviCivita]

@[simp] theorem leviCivita_self_thd (i j : Fin 3) : leviCivita i j j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [leviCivita]

/-- Transposition of the first two indices negates `leviCivita`. -/
theorem leviCivita_swap12 (i j k : Fin 3) : leviCivita j i k = -leviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita]

/-- Transposition of the last two indices negates `leviCivita`. -/
theorem leviCivita_swap23 (i j k : Fin 3) : leviCivita i k j = -leviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita]

/-- Transposition of the outer two indices negates `leviCivita`. -/
theorem leviCivita_swap13 (i j k : Fin 3) : leviCivita k j i = -leviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita]

/-- Cyclic permutation invariance of `leviCivita`. -/
theorem leviCivita_cyclic (i j k : Fin 3) : leviCivita j k i = leviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita]

/-- Epsilon-delta contraction identity $\sum_{r=1}^3 e_{rkj} e_{rmn} = \delta_{km}\delta_{jn} -
\delta_{kn}\delta_{jm}$. -/
theorem sum_leviCivita_mul_leviCivita (k j m n : Fin 3) :
    (∑ r : Fin 3, leviCivita r k j * leviCivita r m n) =
      (if k = m then 1 else 0) * (if j = n then 1 else 0) -
        (if k = n then 1 else 0) * (if j = m then 1 else 0) := by
  fin_cases k <;> fin_cases j <;> fin_cases m <;> fin_cases n <;> simp [leviCivita]

end LeviCivita

/-! ### Primal Nonlinear Dislocation PDE System -/

section PrimalSystem

/-- Elastic incompatibility residual $e_{jrs} \partial_r W_{is} + \alpha_{ij}$. -/
def incompatibilityResidual (W α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i j : Fin 3) : ℝ :=
  (∑ r : Fin 3, ∑ s : Fin 3, leviCivita j r s * spacePartial r (fun q ↦ W q i s) p) + α p i j

theorem incompatibilityResidual_def (W α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) :
    incompatibilityResidual W α = fun p i j ↦ incompatibilityResidual W α p i j := by rfl

@[simp, grind =] theorem incompatibilityResidual_apply
    (W α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i j : Fin 3) :
    incompatibilityResidual W α p i j =
      (∑ r : Fin 3, ∑ s : Fin 3, leviCivita j r s * spacePartial r (fun q ↦ W q i s) p) +
        α p i j := by rfl

/-- Inverse elastic distortion evolution residual in conservation-flux form:
$\partial_t W_{ij} + \partial_j (W_{ik} v_k) - v_k e_{rkj} \alpha_{ir} -
e_{jrs} \alpha_{ir} V_s(\alpha, W, \rho)$. -/
def distortionEvolutionResidual
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (W α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i j : Fin 3) : ℝ :=
  timePartial (fun q ↦ W q i j) p +
    (∑ k : Fin 3, spacePartial j (fun q ↦ W q i k * v q k) p) -
    (∑ k : Fin 3, ∑ r : Fin 3, v p k * leviCivita r k j * α p i r) -
    (∑ r : Fin 3, ∑ s : Fin 3, leviCivita j r s * α p i r * V (α p) (W p) (ρ p) s)

theorem distortionEvolutionResidual_def
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (W α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) :
    distortionEvolutionResidual V W α ρ v =
      fun p i j ↦ distortionEvolutionResidual V W α ρ v p i j := by rfl

@[simp, grind =] theorem distortionEvolutionResidual_apply
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (W α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i j : Fin 3) :
    distortionEvolutionResidual V W α ρ v p i j =
      timePartial (fun q ↦ W q i j) p +
        (∑ k : Fin 3, spacePartial j (fun q ↦ W q i k * v q k) p) -
        (∑ k : Fin 3, ∑ r : Fin 3, v p k * leviCivita r k j * α p i r) -
        (∑ r : Fin 3, ∑ s : Fin 3, leviCivita j r s * α p i r * V (α p) (W p) (ρ p) s) := by rfl

/-- Mass balance residual $\partial_t \rho + \partial_k (\rho v_k)$. -/
def massBalanceResidual (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) : ℝ :=
  timePartial ρ p + ∑ k : Fin 3, spacePartial k (fun q ↦ ρ q * v q k) p

theorem massBalanceResidual_def (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) :
    massBalanceResidual ρ v = fun p ↦ massBalanceResidual ρ v p := by rfl

@[simp, grind =] theorem massBalanceResidual_apply (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    massBalanceResidual ρ v p =
      timePartial ρ p + ∑ k : Fin 3, spacePartial k (fun q ↦ ρ q * v q k) p := by rfl

/-- Linear momentum balance residual
$\partial_t (\rho v_i) + \partial_j (\rho v_i v_j) + \partial_j (\rho W_{ki} \psi'_{kj}(W))$. -/
def momentumBalanceResidual (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (W : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i : Fin 3) : ℝ :=
  timePartial (fun q ↦ ρ q * v q i) p +
    (∑ j : Fin 3, spacePartial j (fun q ↦ ρ q * v q i * v q j) p) +
    (∑ j : Fin 3, ∑ k : Fin 3, spacePartial j (fun q ↦ ρ q * W q k i * ψ' (W q) k j) p)

theorem momentumBalanceResidual_def (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (W : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) :
    momentumBalanceResidual ψ' ρ v W = fun p i ↦ momentumBalanceResidual ψ' ρ v W p i := by rfl

@[simp, grind =] theorem momentumBalanceResidual_apply
    (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (W : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i : Fin 3) :
    momentumBalanceResidual ψ' ρ v W p i =
      timePartial (fun q ↦ ρ q * v q i) p +
        (∑ j : Fin 3, spacePartial j (fun q ↦ ρ q * v q i * v q j) p) +
        (∑ j : Fin 3, ∑ k : Fin 3,
          spacePartial j (fun q ↦ ρ q * W q k i * ψ' (W q) k j) p) := by rfl

/-- Pointwise solution predicate for the nonlinear dislocation PDE system on `Ω ×ˢ Ioo 0 T`. -/
def IsNonlinearDislocationSolution (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (W α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) : Prop :=
  ∀ p ∈ Ω ×ˢ Ioo 0 T,
    (∀ i j : Fin 3, incompatibilityResidual W α p i j = 0) ∧
    (∀ i j : Fin 3, distortionEvolutionResidual V W α ρ v p i j = 0) ∧
    massBalanceResidual ρ v p = 0 ∧
    (∀ i : Fin 3, momentumBalanceResidual ψ' ρ v W p i = 0)

theorem isNonlinearDislocationSolution_def (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (W α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) :
    IsNonlinearDislocationSolution ψ' V Ω T W α ρ v =
      (∀ p ∈ Ω ×ˢ Ioo 0 T,
        (∀ i j : Fin 3, incompatibilityResidual W α p i j = 0) ∧
        (∀ i j : Fin 3, distortionEvolutionResidual V W α ρ v p i j = 0) ∧
        massBalanceResidual ρ v p = 0 ∧
        (∀ i : Fin 3, momentumBalanceResidual ψ' ρ v W p i = 0)) := by rfl

@[simp, grind =] theorem isNonlinearDislocationSolution_iff
    {ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    {V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {T : ℝ}
    {W α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
    {ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} {v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ} :
    IsNonlinearDislocationSolution ψ' V Ω T W α ρ v ↔
      ∀ p ∈ Ω ×ˢ Ioo 0 T,
        (∀ i j : Fin 3, incompatibilityResidual W α p i j = 0) ∧
        (∀ i j : Fin 3, distortionEvolutionResidual V W α ρ v p i j = 0) ∧
        massBalanceResidual ρ v p = 0 ∧
        (∀ i : Fin 3, momentumBalanceResidual ψ' ρ v W p i = 0) := by rfl

/-- When the incompatibility equation $e_{jrs} \partial_r W_{is} + \alpha_{ij} = 0$ holds at `p`
and `W`, `v` are spatially differentiable at `p`, the conservation-flux distortion residual equals
the convective form $\partial_t W_{ij} + v_k \partial_k W_{ij} + W_{ik} \partial_j v_k -
e_{jrs} \alpha_{ir} V_s(\alpha, W, \rho)$. -/
theorem distortionEvolutionResidual_eq_convective_of_incompatibility_eq_zero
    {V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    {W α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
    {ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} {v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ}
    {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hW : ∀ i k : Fin 3, DifferentiableAt ℝ (fun x ↦ W (x, p.2) i k) p.1)
    (hv : ∀ k : Fin 3, DifferentiableAt ℝ (fun x ↦ v (x, p.2) k) p.1)
    (hinc : ∀ i r : Fin 3, incompatibilityResidual W α p i r = 0) (i j : Fin 3) :
    distortionEvolutionResidual V W α ρ v p i j =
      timePartial (fun q ↦ W q i j) p +
        (∑ k : Fin 3, v p k * spacePartial k (fun q ↦ W q i j) p) +
        (∑ k : Fin 3, W p i k * spacePartial j (fun q ↦ v q k) p) -
        (∑ r : Fin 3, ∑ s : Fin 3, leviCivita j r s * α p i r * V (α p) (W p) (ρ p) s) := by
  have hflux : (∑ k : Fin 3, spacePartial j (fun q ↦ W q i k * v q k) p) =
      (∑ k : Fin 3, spacePartial j (fun q ↦ W q i k) p * v p k) +
        (∑ k : Fin 3, W p i k * spacePartial j (fun q ↦ v q k) p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ spacePartial_mul j (hW i k) (hv k)
  have hα : ∀ r : Fin 3, α p i r =
      -(∑ m : Fin 3, ∑ n : Fin 3, leviCivita r m n * spacePartial m (fun q ↦ W q i n) p) := by
    intro r; linarith [hinc i r, incompatibilityResidual_apply W α p i r]
  have hcurl : (∑ k : Fin 3, ∑ r : Fin 3, v p k * leviCivita r k j * α p i r) =
      (∑ k : Fin 3, spacePartial j (fun q ↦ W q i k) p * v p k) -
        (∑ k : Fin 3, v p k * spacePartial k (fun q ↦ W q i j) p) := by
    simp_rw [hα]; fin_cases j <;> simp [Fin.sum_univ_three, leviCivita] <;> ring
  rw [distortionEvolutionResidual_apply, hflux, hcurl]; ring

/-- When $\alpha = 0$, the nonlinear dislocation PDE system reduces to the Eulerian equations of
nonlinear elasticity: $\mathrm{curl}\, W = 0$, $\partial_t W_{ij} + \partial_j(W_{ik} v_k) = 0$,
mass balance, and momentum balance (independent of $V$). -/
theorem isNonlinearDislocationSolution_zero_alpha_iff
    {ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    {V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {T : ℝ}
    {W : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
    {ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} {v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ} :
    IsNonlinearDislocationSolution ψ' V Ω T W 0 ρ v ↔
      ∀ p ∈ Ω ×ˢ Ioo 0 T,
        (∀ i j : Fin 3,
          (∑ r : Fin 3, ∑ s : Fin 3, leviCivita j r s * spacePartial r (fun q ↦ W q i s) p) = 0) ∧
        (∀ i j : Fin 3,
          timePartial (fun q ↦ W q i j) p +
            (∑ k : Fin 3, spacePartial j (fun q ↦ W q i k * v q k) p) = 0) ∧
        massBalanceResidual ρ v p = 0 ∧
        (∀ i : Fin 3, momentumBalanceResidual ψ' ρ v W p i = 0) := by
  simp [IsNonlinearDislocationSolution]

end PrimalSystem

/-! ### Pre-Action, Lagrangian, and Integration-by-Parts Equivalence -/

section PreAction

private lemma integrableOn_sum1 {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {f : Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (hf : ∀ i, IntegrableOn (f i) S volume) :
    IntegrableOn (fun p ↦ ∑ i : Fin 3, f i p) S volume := by
  simp only [Fin.sum_univ_three]; exact ((hf 0).add (hf 1)).add (hf 2)

private lemma integrableOn_sum2 {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {f : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hf : ∀ i j, IntegrableOn (f i j) S volume) :
    IntegrableOn (fun p ↦ ∑ i : Fin 3, ∑ j : Fin 3, f i j p) S volume :=
  integrableOn_sum1 fun i ↦ integrableOn_sum1 fun j ↦ hf i j

private lemma integrableOn_sum3 {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {f : Fin 3 → Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hf : ∀ i j k, IntegrableOn (f i j k) S volume) :
    IntegrableOn (fun p ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, f i j k p) S volume :=
  integrableOn_sum2 fun i j ↦ integrableOn_sum1 fun k ↦ hf i j k

private lemma integrableOn_sum4 {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hf : ∀ i j r s, IntegrableOn (f i j r s) S volume) :
    IntegrableOn (fun p ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3, f i j r s p)
      S volume :=
  integrableOn_sum2 fun i j ↦ integrableOn_sum2 fun r s ↦ hf i j r s

private lemma integral_sum1_eq_zero {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {f : Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hi : ∀ i, IntegrableOn (f i) S volume) (hz : ∀ i, (∫ p in S, f i p) = 0) :
    (∫ p in S, ∑ i : Fin 3, f i p) = 0 := by
  simp only [Fin.sum_univ_three]
  have h01 : IntegrableOn (fun p ↦ f 0 p + f 1 p) S volume := (hi 0).add (hi 1)
  rw [integral_add h01 (hi 2), integral_add (hi 0) (hi 1), hz 0, hz 1, hz 2]; ring

private lemma integral_sum2_eq_zero {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {f : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hi : ∀ i j, IntegrableOn (f i j) S volume) (hz : ∀ i j, (∫ p in S, f i j p) = 0) :
    (∫ p in S, ∑ i : Fin 3, ∑ j : Fin 3, f i j p) = 0 :=
  integral_sum1_eq_zero (fun i ↦ integrableOn_sum1 fun j ↦ hi i j)
    fun i ↦ integral_sum1_eq_zero (fun j ↦ hi i j) fun j ↦ hz i j

private lemma integral_sum3_eq_zero {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {f : Fin 3 → Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hi : ∀ i j k, IntegrableOn (f i j k) S volume) (hz : ∀ i j k, (∫ p in S, f i j k p) = 0) :
    (∫ p in S, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, f i j k p) = 0 :=
  integral_sum2_eq_zero (fun i j ↦ integrableOn_sum1 fun k ↦ hi i j k)
    fun i j ↦ integral_sum1_eq_zero (fun k ↦ hi i j k) fun k ↦ hz i j k

private lemma integral_sum4_eq_zero {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hi : ∀ i j r s, IntegrableOn (f i j r s) S volume)
    (hz : ∀ i j r s, (∫ p in S, f i j r s p) = 0) :
    (∫ p in S, ∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3, f i j r s p) = 0 :=
  integral_sum2_eq_zero (fun i j ↦ integrableOn_sum2 fun r s ↦ hi i j r s)
    fun i j ↦ integral_sum2_eq_zero (fun r s ↦ hi i j r s) fun r s ↦ hz i j r s

/-- Linear pairing between the dual jet
$\mathcal{D} = (\partial_t A, \nabla A, A, \partial_t \theta, \nabla \theta,
\partial_t \lambda, \nabla \lambda, \nabla B, B)$ and primal state $(W, \rho, v, \alpha)$. -/
def nonlinearDislocDualPairing (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (dtA A B W α : Fin 3 → Fin 3 → ℝ) (gradA gradB : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dtTheta ρ : ℝ) (gradTheta dtLam v : Fin 3 → ℝ) (gradLam : Fin 3 → Fin 3 → ℝ) : ℝ :=
  -(∑ i : Fin 3, ∑ j : Fin 3, W i j * dtA i j) -
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, W i k * v k * gradA j i j) -
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ r : Fin 3,
      A i j * v k * leviCivita r k j * α i r) -
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
      A i j * leviCivita j r s * α i r * V α W ρ s) -
    ρ * dtTheta - (∑ k : Fin 3, ρ * v k * gradTheta k) -
    (∑ i : Fin 3, ρ * v i * dtLam i) -
    (∑ i : Fin 3, ∑ j : Fin 3, ρ * v i * v j * gradLam j i) -
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ρ * W k i * ψ' W k j * gradLam j i) -
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
      leviCivita j r s * W i s * gradB r i j) +
    (∑ i : Fin 3, ∑ j : Fin 3, B i j * α i j)

theorem nonlinearDislocDualPairing_def (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) :
    nonlinearDislocDualPairing ψ' V =
      fun dtA A B W α gradA gradB dtTheta ρ gradTheta dtLam v gradLam ↦
        nonlinearDislocDualPairing ψ' V dtA A B W α gradA gradB
          dtTheta ρ gradTheta dtLam v gradLam := by rfl

@[simp, grind =] theorem nonlinearDislocDualPairing_apply
    (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (dtA A B W α : Fin 3 → Fin 3 → ℝ) (gradA gradB : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dtTheta ρ : ℝ) (gradTheta dtLam v : Fin 3 → ℝ) (gradLam : Fin 3 → Fin 3 → ℝ) :
    nonlinearDislocDualPairing ψ' V dtA A B W α gradA gradB dtTheta ρ gradTheta dtLam v gradLam =
      -(∑ i : Fin 3, ∑ j : Fin 3, W i j * dtA i j) -
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, W i k * v k * gradA j i j) -
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ r : Fin 3,
          A i j * v k * leviCivita r k j * α i r) -
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
          A i j * leviCivita j r s * α i r * V α W ρ s) -
        ρ * dtTheta - (∑ k : Fin 3, ρ * v k * gradTheta k) -
        (∑ i : Fin 3, ρ * v i * dtLam i) -
        (∑ i : Fin 3, ∑ j : Fin 3, ρ * v i * v j * gradLam j i) -
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ρ * W k i * ψ' W k j * gradLam j i) -
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
          leviCivita j r s * W i s * gradB r i j) +
        (∑ i : Fin 3, ∑ j : Fin 3, B i j * α i j) := by rfl

/-- Additivity of `nonlinearDislocDualPairing` in the dual jet argument. -/
theorem nonlinearDislocDualPairing_add (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (dtA₁ dtA₂ A₁ A₂ B₁ B₂ W α : Fin 3 → Fin 3 → ℝ)
    (gradA₁ gradA₂ gradB₁ gradB₂ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dtTheta₁ dtTheta₂ ρ : ℝ) (gradTheta₁ gradTheta₂ dtLam₁ dtLam₂ v : Fin 3 → ℝ)
    (gradLam₁ gradLam₂ : Fin 3 → Fin 3 → ℝ) :
    nonlinearDislocDualPairing ψ' V
      (fun i j ↦ dtA₁ i j + dtA₂ i j) (fun i j ↦ A₁ i j + A₂ i j)
      (fun i j ↦ B₁ i j + B₂ i j) W α
      (fun j i l ↦ gradA₁ j i l + gradA₂ j i l) (fun r i j ↦ gradB₁ r i j + gradB₂ r i j)
      (dtTheta₁ + dtTheta₂) ρ (fun k ↦ gradTheta₁ k + gradTheta₂ k)
      (fun i ↦ dtLam₁ i + dtLam₂ i) v (fun j i ↦ gradLam₁ j i + gradLam₂ j i) =
    nonlinearDislocDualPairing ψ' V dtA₁ A₁ B₁ W α gradA₁ gradB₁
      dtTheta₁ ρ gradTheta₁ dtLam₁ v gradLam₁ +
    nonlinearDislocDualPairing ψ' V dtA₂ A₂ B₂ W α gradA₂ gradB₂
      dtTheta₂ ρ gradTheta₂ dtLam₂ v gradLam₂ := by
  simp only [nonlinearDislocDualPairing_apply, Fin.sum_univ_three]; ring

/-- Scalar homogeneity of `nonlinearDislocDualPairing` in the dual jet argument. -/
theorem nonlinearDislocDualPairing_smul (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (c : ℝ) (dtA A B W α : Fin 3 → Fin 3 → ℝ) (gradA gradB : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dtTheta ρ : ℝ) (gradTheta dtLam v : Fin 3 → ℝ) (gradLam : Fin 3 → Fin 3 → ℝ) :
    nonlinearDislocDualPairing ψ' V
      (fun i j ↦ c * dtA i j) (fun i j ↦ c * A i j) (fun i j ↦ c * B i j) W α
      (fun j i l ↦ c * gradA j i l) (fun r i j ↦ c * gradB r i j)
      (c * dtTheta) ρ (fun k ↦ c * gradTheta k) (fun i ↦ c * dtLam i) v
      (fun j i ↦ c * gradLam j i) =
    c * nonlinearDislocDualPairing ψ' V dtA A B W α gradA gradB
      dtTheta ρ gradTheta dtLam v gradLam := by
  simp only [nonlinearDislocDualPairing_apply, Fin.sum_univ_three]; ring

/-- Pointwise Lagrangian $\mathcal{L}_H(\mathcal{D}, U)$ of the nonlinear dislocation
pre-action. -/
def nonlinearDislocLagrangian (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (H : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (dtA A B W α : Fin 3 → Fin 3 → ℝ) (gradA gradB : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dtTheta ρ : ℝ) (gradTheta dtLam v : Fin 3 → ℝ) (gradLam : Fin 3 → Fin 3 → ℝ) : ℝ :=
  nonlinearDislocDualPairing ψ' V dtA A B W α gradA gradB dtTheta ρ gradTheta dtLam v gradLam +
    H W ρ v α

theorem nonlinearDislocLagrangian_def (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (H : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ) :
    nonlinearDislocLagrangian ψ' V H =
      fun dtA A B W α gradA gradB dtTheta ρ gradTheta dtLam v gradLam ↦
        nonlinearDislocLagrangian ψ' V H dtA A B W α gradA gradB
          dtTheta ρ gradTheta dtLam v gradLam := by rfl

@[simp, grind =] theorem nonlinearDislocLagrangian_apply
    (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (H : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (dtA A B W α : Fin 3 → Fin 3 → ℝ) (gradA gradB : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dtTheta ρ : ℝ) (gradTheta dtLam v : Fin 3 → ℝ) (gradLam : Fin 3 → Fin 3 → ℝ) :
    nonlinearDislocLagrangian ψ' V H dtA A B W α gradA gradB dtTheta ρ gradTheta dtLam v gradLam =
      nonlinearDislocDualPairing ψ' V dtA A B W α gradA gradB
        dtTheta ρ gradTheta dtLam v gradLam + H W ρ v α := by rfl

/-- Auxiliary pre-action functional $\widehat{S}_H[A, W, \theta, \rho, \lambda, v, B, \alpha]$
integrated over $\Omega \times (0, T)$. -/
def nonlinearDislocPreAction (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (H : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (A W B α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (θ ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (lam v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ p in Ω ×ˢ Ioo 0 T,
    nonlinearDislocLagrangian ψ' V H
      (fun i j ↦ timePartial (fun q ↦ A q i j) p) (A p) (B p) (W p) (α p)
      (fun j i l ↦ spacePartial j (fun q ↦ A q i l) p)
      (fun r i j ↦ spacePartial r (fun q ↦ B q i j) p)
      (timePartial θ p) (ρ p) (fun k ↦ spacePartial k θ p)
      (fun i ↦ timePartial (fun q ↦ lam q i) p) (v p)
      (fun j i ↦ spacePartial j (fun q ↦ lam q i) p)

theorem nonlinearDislocPreAction_def (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (H : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ) :
    nonlinearDislocPreAction ψ' V H Ω T =
      fun A W B α θ ρ lam v ↦
        nonlinearDislocPreAction ψ' V H Ω T A W B α θ ρ lam v := by rfl

@[simp, grind =] theorem nonlinearDislocPreAction_apply
    (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (H : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (A W B α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (θ ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (lam v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) :
    nonlinearDislocPreAction ψ' V H Ω T A W B α θ ρ lam v =
      ∫ p in Ω ×ˢ Ioo 0 T,
        nonlinearDislocLagrangian ψ' V H
          (fun i j ↦ timePartial (fun q ↦ A q i j) p) (A p) (B p) (W p) (α p)
          (fun j i l ↦ spacePartial j (fun q ↦ A q i l) p)
          (fun r i j ↦ spacePartial r (fun q ↦ B q i j) p)
          (timePartial θ p) (ρ p) (fun k ↦ spacePartial k θ p)
          (fun i ↦ timePartial (fun q ↦ lam q i) p) (v p)
          (fun j i ↦ spacePartial j (fun q ↦ lam q i) p) := by rfl

/-- Pointwise algebraic identity expressing the difference between `nonlinearDislocDualPairing`
and the primal residual pairing as a negative sum of spacetime product-derivative terms. -/
theorem dualPairing_sub_residualPairing_eq_productRules
    (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (A W B α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (θ ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (lam v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    nonlinearDislocDualPairing ψ' V
      (fun i j ↦ timePartial (fun q ↦ A q i j) p) (A p) (B p) (W p) (α p)
      (fun j i l ↦ spacePartial j (fun q ↦ A q i l) p)
      (fun r i j ↦ spacePartial r (fun q ↦ B q i j) p)
      (timePartial θ p) (ρ p) (fun k ↦ spacePartial k θ p)
      (fun i ↦ timePartial (fun q ↦ lam q i) p) (v p)
      (fun j i ↦ spacePartial j (fun q ↦ lam q i) p) -
    ((∑ i : Fin 3, ∑ j : Fin 3, A p i j * distortionEvolutionResidual V W α ρ v p i j) +
      θ p * massBalanceResidual ρ v p +
      (∑ i : Fin 3, lam p i * momentumBalanceResidual ψ' ρ v W p i) +
      (∑ i : Fin 3, ∑ j : Fin 3, B p i j * incompatibilityResidual W α p i j)) =
    -((∑ i : Fin 3, ∑ j : Fin 3,
        (W p i j * timePartial (fun q ↦ A q i j) p + timePartial (fun q ↦ W q i j) p * A p i j)) +
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (W p i k * v p k * spacePartial j (fun q ↦ A q i j) p +
          spacePartial j (fun q ↦ W q i k * v q k) p * A p i j)) +
      (ρ p * timePartial θ p + timePartial ρ p * θ p) +
      (∑ k : Fin 3,
        (ρ p * v p k * spacePartial k θ p + spacePartial k (fun q ↦ ρ q * v q k) p * θ p)) +
      (∑ i : Fin 3,
        (ρ p * v p i * timePartial (fun q ↦ lam q i) p +
          timePartial (fun q ↦ ρ q * v q i) p * lam p i)) +
      (∑ i : Fin 3, ∑ j : Fin 3,
        (ρ p * v p i * v p j * spacePartial j (fun q ↦ lam q i) p +
          spacePartial j (fun q ↦ ρ q * v q i * v q j) p * lam p i)) +
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (ρ p * W p k i * ψ' (W p) k j * spacePartial j (fun q ↦ lam q i) p +
          spacePartial j (fun q ↦ ρ q * W q k i * ψ' (W q) k j) p * lam p i)) +
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
        (leviCivita j r s * W p i s * spacePartial r (fun q ↦ B q i j) p +
          spacePartial r (fun q ↦ leviCivita j r s * W q i s) p * B p i j))) := by
  have hconst : ∀ i j r s,
      spacePartial r (fun q ↦ leviCivita j r s * W q i s) p =
        leviCivita j r s * spacePartial r (fun q ↦ W q i s) p := fun i j r s ↦
    spacePartial_const_mul r (leviCivita j r s) (fun q ↦ W q i s) p
  simp only [nonlinearDislocDualPairing_apply, distortionEvolutionResidual_apply,
    massBalanceResidual_apply, momentumBalanceResidual_apply, incompatibilityResidual_apply,
    hconst, Fin.sum_univ_three]
  ring

/-- Continuity of both the dual pairing integrand and the primal residual pairing integrand on an
open spacetime product `U ×ˢ J` for `C¹` fields. -/
theorem continuousOn_dualPairing_and_residualPairing
    {U : Set (EuclideanSpace ℝ (Fin 3))} {J : Set ℝ} (hU : IsOpen U) (hJ : IsOpen J)
    {ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    {V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    (hψ' : ContDiff ℝ 1 ψ') (hV : ContDiff ℝ 1 (fun q :
      (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × ℝ ↦ V q.1 q.2.1 q.2.2))
    {A W B α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
    {θ ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {lam v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ A q i j) (U ×ˢ J))
    (hW : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ W q i j) (U ×ˢ J))
    (hθ : ContDiffOn ℝ 1 θ (U ×ˢ J)) (hρ : ContDiffOn ℝ 1 ρ (U ×ˢ J))
    (hlam : ∀ i, ContDiffOn ℝ 1 (fun q ↦ lam q i) (U ×ˢ J))
    (hv : ∀ i, ContDiffOn ℝ 1 (fun q ↦ v q i) (U ×ˢ J))
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ B q i j) (U ×ˢ J))
    (hα : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ α q i j) (U ×ˢ J)) :
    ContinuousOn (fun p ↦ nonlinearDislocDualPairing ψ' V
      (fun i j ↦ timePartial (fun q ↦ A q i j) p) (A p) (B p) (W p) (α p)
      (fun j i l ↦ spacePartial j (fun q ↦ A q i l) p)
      (fun r i j ↦ spacePartial r (fun q ↦ B q i j) p)
      (timePartial θ p) (ρ p) (fun k ↦ spacePartial k θ p)
      (fun i ↦ timePartial (fun q ↦ lam q i) p) (v p)
      (fun j i ↦ spacePartial j (fun q ↦ lam q i) p)) (U ×ˢ J) ∧
    ContinuousOn (fun p ↦
      (∑ i : Fin 3, ∑ j : Fin 3, A p i j * distortionEvolutionResidual V W α ρ v p i j) +
        θ p * massBalanceResidual ρ v p +
        (∑ i : Fin 3, lam p i * momentumBalanceResidual ψ' ρ v W p i) +
        (∑ i : Fin 3, ∑ j : Fin 3, B p i j * incompatibilityResidual W α p i j)) (U ×ˢ J) := by
  have hW_cd : ContDiffOn ℝ 1 W (U ×ˢ J) :=
    contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ hW i j
  have hα_cd : ContDiffOn ℝ 1 α (U ×ˢ J) :=
    contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ hα i j
  have hψ'W : ∀ k j, ContDiffOn ℝ 1 (fun q ↦ ψ' (W q) k j) (U ×ˢ J) := fun k j ↦
    (contDiff_pi.1 (contDiff_pi.1 hψ' k) j).comp_contDiffOn hW_cd
  have hV_c : ∀ s, ContinuousOn (fun q ↦ V (α q) (W q) (ρ q) s) (U ×ˢ J) := fun s ↦
    (contDiffOn_pi.1 (hV.comp_contDiffOn (hα_cd.prodMk (hW_cd.prodMk hρ))) s).continuousOn
  have hmul : ∀ {f g : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      ContDiffOn ℝ 1 f (U ×ˢ J) → ContDiffOn ℝ 1 g (U ×ˢ J) →
      ContDiffOn ℝ 1 (fun q ↦ f q * g q) (U ×ˢ J) := fun hf hg ↦ hf.mul hg
  have hdt_A : ∀ i j, ContinuousOn (timePartial (fun q ↦ A q i j)) (U ×ˢ J) :=
    fun i j ↦ continuousOn_timePartial hU hJ (hA i j)
  have hsp_A : ∀ r i j, ContinuousOn (spacePartial r (fun q ↦ A q i j)) (U ×ˢ J) :=
    fun r i j ↦ continuousOn_spacePartial r hU hJ (hA i j)
  have hsp_B : ∀ r i j, ContinuousOn (spacePartial r (fun q ↦ B q i j)) (U ×ˢ J) :=
    fun r i j ↦ continuousOn_spacePartial r hU hJ (hB i j)
  have hdt_θ : ContinuousOn (timePartial θ) (U ×ˢ J) := continuousOn_timePartial hU hJ hθ
  have hsp_θ : ∀ r, ContinuousOn (spacePartial r θ) (U ×ˢ J) :=
    fun r ↦ continuousOn_spacePartial r hU hJ hθ
  have hdt_lam : ∀ i, ContinuousOn (timePartial (fun q ↦ lam q i)) (U ×ˢ J) :=
    fun i ↦ continuousOn_timePartial hU hJ (hlam i)
  have hsp_lam : ∀ r i, ContinuousOn (spacePartial r (fun q ↦ lam q i)) (U ×ˢ J) :=
    fun r i ↦ continuousOn_spacePartial r hU hJ (hlam i)
  have hdt_W : ∀ i j, ContinuousOn (timePartial (fun q ↦ W q i j)) (U ×ˢ J) :=
    fun i j ↦ continuousOn_timePartial hU hJ (hW i j)
  have hsp_W : ∀ r i j, ContinuousOn (spacePartial r (fun q ↦ W q i j)) (U ×ˢ J) :=
    fun r i j ↦ continuousOn_spacePartial r hU hJ (hW i j)
  have hsp_Wv : ∀ i j k, ContinuousOn (spacePartial j (fun q ↦ W q i k * v q k)) (U ×ˢ J) :=
    fun i j k ↦ continuousOn_spacePartial j hU hJ (hmul (hW i k) (hv k))
  have hdt_ρ : ContinuousOn (timePartial ρ) (U ×ˢ J) := continuousOn_timePartial hU hJ hρ
  have hsp_ρv : ∀ k, ContinuousOn (spacePartial k (fun q ↦ ρ q * v q k)) (U ×ˢ J) :=
    fun k ↦ continuousOn_spacePartial k hU hJ (hmul hρ (hv k))
  have hdt_ρv : ∀ i, ContinuousOn (timePartial (fun q ↦ ρ q * v q i)) (U ×ˢ J) :=
    fun i ↦ continuousOn_timePartial hU hJ (hmul hρ (hv i))
  have hsp_ρvv : ∀ i j, ContinuousOn (spacePartial j (fun q ↦ ρ q * v q i * v q j)) (U ×ˢ J) :=
    fun i j ↦ continuousOn_spacePartial j hU hJ (hmul (hmul hρ (hv i)) (hv j))
  have hsp_ρWψ : ∀ i j k,
      ContinuousOn (spacePartial j (fun q ↦ ρ q * W q k i * ψ' (W q) k j)) (U ×ˢ J) :=
    fun i j k ↦ continuousOn_spacePartial j hU hJ (hmul (hmul hρ (hW k i)) (hψ'W k j))
  have hsum3 : ∀ {f : Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      (∀ i, ContinuousOn (f i) (U ×ˢ J)) →
      ContinuousOn (fun p ↦ ∑ i : Fin 3, f i p) (U ×ˢ J) := fun hf ↦ by
    simp only [Fin.sum_univ_three]; exact ((hf 0).add (hf 1)).add (hf 2)
  refine ⟨?_, ?_⟩
  · simp only [nonlinearDislocDualPairing_apply]
    refine ((((((((((hsum3 fun i ↦ hsum3 fun j ↦
          (hW i j).continuousOn.mul (hdt_A i j)).neg.sub
        (hsum3 fun i ↦ hsum3 fun j ↦ hsum3 fun k ↦
          ((hW i k).continuousOn.mul (hv k).continuousOn).mul (hsp_A j i j))).sub
        (hsum3 fun i ↦ hsum3 fun j ↦ hsum3 fun k ↦ hsum3 fun r ↦
          (((hA i j).continuousOn.mul (hv k).continuousOn).mul continuousOn_const).mul
            (hα i r).continuousOn)).sub
        (hsum3 fun i ↦ hsum3 fun j ↦ hsum3 fun r ↦ hsum3 fun s ↦
          (((hA i j).continuousOn.mul continuousOn_const).mul (hα i r).continuousOn).mul
            (hV_c s))).sub
        (hρ.continuousOn.mul hdt_θ)).sub
        (hsum3 fun k ↦ (hρ.continuousOn.mul (hv k).continuousOn).mul (hsp_θ k))).sub
        (hsum3 fun i ↦ (hρ.continuousOn.mul (hv i).continuousOn).mul (hdt_lam i))).sub
        (hsum3 fun i ↦ hsum3 fun j ↦
          ((hρ.continuousOn.mul (hv i).continuousOn).mul (hv j).continuousOn).mul
            (hsp_lam j i))).sub
        (hsum3 fun i ↦ hsum3 fun j ↦ hsum3 fun k ↦
          ((hρ.continuousOn.mul (hW k i).continuousOn).mul (hψ'W k j).continuousOn).mul
            (hsp_lam j i))).sub
        (hsum3 fun i ↦ hsum3 fun j ↦ hsum3 fun r ↦ hsum3 fun s ↦
          (continuousOn_const.mul (hW i s).continuousOn).mul (hsp_B r i j))).add
        (hsum3 fun i ↦ hsum3 fun j ↦ (hB i j).continuousOn.mul (hα i j).continuousOn)
  · simp only [distortionEvolutionResidual_apply, massBalanceResidual_apply,
      momentumBalanceResidual_apply, incompatibilityResidual_apply]
    refine (((hsum3 fun i ↦ hsum3 fun j ↦ (hA i j).continuousOn.mul
          ((((hdt_W i j).add (hsum3 fun k ↦ hsp_Wv i j k)).sub
            (hsum3 fun k ↦ hsum3 fun r ↦
              ((hv k).continuousOn.mul continuousOn_const).mul (hα i r).continuousOn)).sub
            (hsum3 fun r ↦ hsum3 fun s ↦
              (continuousOn_const.mul (hα i r).continuousOn).mul (hV_c s)))).add
        (hθ.continuousOn.mul (hdt_ρ.add (hsum3 fun k ↦ hsp_ρv k)))).add
        (hsum3 fun i ↦ (hlam i).continuousOn.mul
          (((hdt_ρv i).add (hsum3 fun j ↦ hsp_ρvv i j)).add
            (hsum3 fun j ↦ hsum3 fun k ↦ hsp_ρWψ i j k)))).add
        (hsum3 fun i ↦ hsum3 fun j ↦ (hB i j).continuousOn.mul
          ((hsum3 fun r ↦ hsum3 fun s ↦ continuousOn_const.mul (hsp_W r i s)).add
            (hα i j).continuousOn))

/-- **Integration-by-parts equivalence for the pre-action**: when the dual fields
$D = (A, \theta, \lambda, B)$ vanish at $t = 0, T$ on $\overline{\Omega}$ and on
$\partial\Omega \times (0, T)$, $\widehat{S}_H$ equals the spacetime integral of the primal PDE
residuals paired with $D$ plus $H(W, \rho, v, \alpha)$. -/
theorem nonlinearDislocPreAction_eq_integral_residual_pairing
    {Ω U : Set (EuclideanSpace ℝ (Fin 3))} {D_gg : MeasureTheory.GaussGreenBundle 3}
    {J : Set ℝ} {T : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hD_gg : MeasureTheory.IsGaussGreenBoundaryDomain Ω D_gg)
    (hT : 0 < T) (hU : IsOpen U) (hJ : IsOpen J)
    (hsub : closure Ω ×ˢ Icc 0 T ⊆ U ×ˢ J)
    {ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    {V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    {H : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ}
    (hψ' : ContDiff ℝ 1 ψ') (hV : ContDiff ℝ 1 (fun q :
      (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × ℝ ↦ V q.1 q.2.1 q.2.2))
    (hH : ContDiff ℝ 1 (fun q :
      (Fin 3 → Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦ H q.1 q.2.1 q.2.2.1 q.2.2.2))
    {A W B α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
    {θ ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {lam v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ A q i j) (U ×ˢ J))
    (hW : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ W q i j) (U ×ˢ J))
    (hθ : ContDiffOn ℝ 1 θ (U ×ˢ J)) (hρ : ContDiffOn ℝ 1 ρ (U ×ˢ J))
    (hlam : ∀ i, ContDiffOn ℝ 1 (fun q ↦ lam q i) (U ×ˢ J))
    (hv : ∀ i, ContDiffOn ℝ 1 (fun q ↦ v q i) (U ×ˢ J))
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ B q i j) (U ×ˢ J))
    (hα : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ α q i j) (U ×ˢ J))
    (hA0 : ∀ i j, ∀ x ∈ closure Ω, A (x, 0) i j = 0)
    (hAT : ∀ i j, ∀ x ∈ closure Ω, A (x, T) i j = 0)
    (hAb : ∀ i j, ∀ y ∈ frontier Ω, ∀ t ∈ Ioo 0 T, A (y, t) i j = 0)
    (hθ0 : ∀ x ∈ closure Ω, θ (x, 0) = 0) (hθT : ∀ x ∈ closure Ω, θ (x, T) = 0)
    (hθb : ∀ y ∈ frontier Ω, ∀ t ∈ Ioo 0 T, θ (y, t) = 0)
    (hlam0 : ∀ i, ∀ x ∈ closure Ω, lam (x, 0) i = 0)
    (hlamT : ∀ i, ∀ x ∈ closure Ω, lam (x, T) i = 0)
    (hlam_b : ∀ i, ∀ y ∈ frontier Ω, ∀ t ∈ Ioo 0 T, lam (y, t) i = 0)
    (hBb : ∀ i j, ∀ y ∈ frontier Ω, ∀ t ∈ Ioo 0 T, B (y, t) i j = 0) :
    nonlinearDislocPreAction ψ' V H Ω T A W B α θ ρ lam v =
      ∫ p in Ω ×ˢ Ioo 0 T,
        ((∑ i : Fin 3, ∑ j : Fin 3,
            A p i j * distortionEvolutionResidual V W α ρ v p i j) +
          θ p * massBalanceResidual ρ v p +
          (∑ i : Fin 3, lam p i * momentumBalanceResidual ψ' ρ v W p i) +
          (∑ i : Fin 3, ∑ j : Fin 3, B p i j * incompatibilityResidual W α p i j) +
          H (W p) (ρ p) (v p) (α p)) := by
  have hint_fn : ∀ {f : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      ContinuousOn f (U ×ˢ J) → IntegrableOn f (Ω ×ˢ Ioo 0 T) volume :=
    fun hf ↦ integrableOn_prod_of_continuousOn hΩ_bdd (hf.mono hsub)
  have hint_t : ∀ {u d_ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      ContDiffOn ℝ 1 u (U ×ˢ J) → ContDiffOn ℝ 1 d_ (U ×ˢ J) →
      IntegrableOn (fun p ↦ u p * timePartial d_ p + timePartial u p * d_ p)
        (Ω ×ˢ Ioo 0 T) volume := fun hu hd ↦
    (hint_fn (hu.continuousOn.mul (continuousOn_timePartial hU hJ hd))).add
      (hint_fn ((continuousOn_timePartial hU hJ hu).mul hd.continuousOn))
  have hint_s : ∀ (r : Fin 3) {u d_ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      ContDiffOn ℝ 1 u (U ×ˢ J) → ContDiffOn ℝ 1 d_ (U ×ˢ J) →
      IntegrableOn (fun p ↦ u p * spacePartial r d_ p + spacePartial r u p * d_ p)
        (Ω ×ˢ Ioo 0 T) volume := fun r {u d_} hu hd ↦
    (hint_fn (hu.continuousOn.mul (continuousOn_spacePartial r hU hJ hd))).add
      (hint_fn ((continuousOn_spacePartial r hU hJ hu).mul hd.continuousOn))
  have hz_t : ∀ {u d_ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      ContDiffOn ℝ 1 u (U ×ˢ J) → ContDiffOn ℝ 1 d_ (U ×ˢ J) →
      (∀ x ∈ closure Ω, d_ (x, 0) = 0) → (∀ x ∈ closure Ω, d_ (x, T) = 0) →
      (∫ p in Ω ×ˢ Ioo 0 T, (u p * timePartial d_ p + timePartial u p * d_ p)) = 0 := by
    intro u d_ hu hd hd0 hdT
    rw [integral_prod_timePartial_add hΩ_bdd hT hU hJ hsub hu hd,
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hdT x (subset_closure hx)],
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hd0 x (subset_closure hx)],
      sub_self]
  have hz_s : ∀ (r : Fin 3) {u d_ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      ContDiffOn ℝ 1 u (U ×ˢ J) → ContDiffOn ℝ 1 d_ (U ×ˢ J) →
      (∀ y ∈ frontier Ω, ∀ t ∈ Ioo 0 T, d_ (y, t) = 0) →
      (∫ p in Ω ×ˢ Ioo 0 T, (u p * spacePartial r d_ p + spacePartial r u p * d_ p)) = 0 := by
    intro r u d_ hu hd hdb
    rw [integral_prod_spacePartial_add hΩ_bdd hD_gg hT hU hJ hsub r hu hd]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ setIntegral_eq_zero_of_forall_eq_zero
      fun y hy ↦ by simp [hdb y hy t ht]
  have hW_cd : ContDiffOn ℝ 1 W (U ×ˢ J) :=
    contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ hW i j
  have hv_cd : ContDiffOn ℝ 1 v (U ×ˢ J) := contDiffOn_pi.2 fun i ↦ hv i
  have hα_cd : ContDiffOn ℝ 1 α (U ×ˢ J) :=
    contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ hα i j
  have hψ'W : ∀ k j, ContDiffOn ℝ 1 (fun q ↦ ψ' (W q) k j) (U ×ˢ J) := fun k j ↦
    (contDiff_pi.1 (contDiff_pi.1 hψ' k) j).comp_contDiffOn hW_cd
  have hH_c : ContinuousOn (fun q ↦ H (W q) (ρ q) (v q) (α q)) (U ×ˢ J) :=
    (hH.comp_contDiffOn (hW_cd.prodMk (hρ.prodMk (hv_cd.prodMk hα_cd)))).continuousOn
  obtain ⟨hcL, hcR⟩ := continuousOn_dualPairing_and_residualPairing
    hU hJ hψ' hV hA hW hθ hρ hlam hv hB hα
  rw [nonlinearDislocPreAction_apply, ← sub_eq_zero]
  simp_rw [nonlinearDislocLagrangian_apply]
  rw [← integral_sub]
  swap
  · exact hint_fn (hcL.add hH_c)
  swap
  · exact hint_fn (hcR.add hH_c)
  simp_rw [add_sub_add_right_eq_sub,
    dualPairing_sub_residualPairing_eq_productRules ψ' V A W B α θ ρ lam v]
  rw [integral_neg, neg_eq_zero]
  have hint_add2 : ∀ {f g : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      IntegrableOn f (Ω ×ˢ Ioo 0 T) volume → IntegrableOn g (Ω ×ˢ Ioo 0 T) volume →
      (∫ p in Ω ×ˢ Ioo 0 T, f p) = 0 → (∫ p in Ω ×ˢ Ioo 0 T, g p) = 0 →
      (∫ p in Ω ×ˢ Ioo 0 T, (f p + g p)) = 0 := fun hf hg hzf hzg ↦ by
    rw [integral_add hf hg, hzf, hzg, add_zero]
  have hi1 := integrableOn_sum2 fun i j ↦ hint_t (hW i j) (hA i j)
  have hi2 := integrableOn_sum3 fun i j k ↦ hint_s j ((hW i k).mul (hv k)) (hA i j)
  have hi3 := hint_t hρ hθ
  have hi4 := integrableOn_sum1 fun k ↦ hint_s k (hρ.mul (hv k)) hθ
  have hi5 := integrableOn_sum1 fun i ↦ hint_t (hρ.mul (hv i)) (hlam i)
  have hi6 := integrableOn_sum2 fun i j ↦ hint_s j ((hρ.mul (hv i)).mul (hv j)) (hlam i)
  have hi7 := integrableOn_sum3 fun i j k ↦ hint_s j ((hρ.mul (hW k i)).mul (hψ'W k j)) (hlam i)
  have hi8 := integrableOn_sum4 fun i j r s ↦
    hint_s r ((contDiffOn_const (c := leviCivita j r s)).mul (hW i s)) (hB i j)
  have hz1 := integral_sum2_eq_zero (fun i j ↦ hint_t (hW i j) (hA i j))
    (fun i j ↦ hz_t (hW i j) (hA i j) (hA0 i j) (hAT i j))
  have hz2 := integral_sum3_eq_zero (fun i j k ↦ hint_s j ((hW i k).mul (hv k)) (hA i j))
    (fun i j k ↦ hz_s j ((hW i k).mul (hv k)) (hA i j) (hAb i j))
  have hz3 := hz_t hρ hθ hθ0 hθT
  have hz4 := integral_sum1_eq_zero (fun k ↦ hint_s k (hρ.mul (hv k)) hθ)
    (fun k ↦ hz_s k (hρ.mul (hv k)) hθ hθb)
  have hz5 := integral_sum1_eq_zero (fun i ↦ hint_t (hρ.mul (hv i)) (hlam i))
    (fun i ↦ hz_t (hρ.mul (hv i)) (hlam i) (hlam0 i) (hlamT i))
  have hz6 := integral_sum2_eq_zero (fun i j ↦ hint_s j ((hρ.mul (hv i)).mul (hv j)) (hlam i))
    (fun i j ↦ hz_s j ((hρ.mul (hv i)).mul (hv j)) (hlam i) (hlam_b i))
  have hz7 := integral_sum3_eq_zero
    (fun i j k ↦ hint_s j ((hρ.mul (hW k i)).mul (hψ'W k j)) (hlam i))
    (fun i j k ↦ hz_s j ((hρ.mul (hW k i)).mul (hψ'W k j)) (hlam i) (hlam_b i))
  have hz8 := integral_sum4_eq_zero
    (fun i j r s ↦ hint_s r ((contDiffOn_const (c := leviCivita j r s)).mul (hW i s)) (hB i j))
    (fun i j r s ↦
      hz_s r ((contDiffOn_const (c := leviCivita j r s)).mul (hW i s)) (hB i j) (hBb i j))
  exact hint_add2
    ((((((hi1.add hi2).add hi3).add hi4).add hi5).add hi6).add hi7) hi8
    (hint_add2
      (((((hi1.add hi2).add hi3).add hi4).add hi5).add hi6) hi7
      (hint_add2
        ((((hi1.add hi2).add hi3).add hi4).add hi5) hi6
        (hint_add2
          (((hi1.add hi2).add hi3).add hi4) hi5
          (hint_add2
            ((hi1.add hi2).add hi3) hi4
            (hint_add2
              (hi1.add hi2) hi3
              (hint_add2 hi1 hi2 hz1 hz2)
              hz3)
            hz4)
          hz5)
        hz6)
      hz7)
    hz8

end PreAction

/-! ### Stationarity System `\eqref{eq:invert}` and Reduced Dual Action `S_H` -/

section DualAction

/-- Partial derivative $\partial_{W_{lp}} \mathcal{L}_H$ in `\eqref{eq:invert}`. -/
def lagrangianPartialW (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ψ'' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dVdW : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dHdW : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (dtA : Fin 3 → Fin 3 → ℝ) (gradA : Fin 3 → Fin 3 → Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℝ)
    (gradLam : Fin 3 → Fin 3 → ℝ) (gradB : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (W : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (v : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ) (l p : Fin 3) : ℝ :=
  -dtA l p - v p * (∑ j : Fin 3, gradA j l j) -
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
      A i j * leviCivita j r s * α i r * dVdW α W ρ s l p) -
    (∑ j : Fin 3, ∑ r : Fin 3, leviCivita j r p * gradB r l j) -
    ρ * ((∑ j : Fin 3, ψ' W l j * gradLam j p) +
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, W k i * ψ'' W k j l p * gradLam j i)) +
    dHdW W ρ v α l p

theorem lagrangianPartialW_def (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ψ'' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dVdW : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dHdW : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) :
    lagrangianPartialW ψ' ψ'' dVdW dHdW =
      fun dtA gradA A gradLam gradB W ρ v α l p ↦
        lagrangianPartialW ψ' ψ'' dVdW dHdW dtA gradA A gradLam gradB W ρ v α l p := by rfl

@[simp, grind =] theorem lagrangianPartialW_apply (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ψ'' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dVdW : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dHdW : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (dtA : Fin 3 → Fin 3 → ℝ) (gradA : Fin 3 → Fin 3 → Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℝ)
    (gradLam : Fin 3 → Fin 3 → ℝ) (gradB : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (W : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (v : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ) (l p : Fin 3) :
    lagrangianPartialW ψ' ψ'' dVdW dHdW dtA gradA A gradLam gradB W ρ v α l p =
      -dtA l p - v p * (∑ j : Fin 3, gradA j l j) -
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
          A i j * leviCivita j r s * α i r * dVdW α W ρ s l p) -
        (∑ j : Fin 3, ∑ r : Fin 3, leviCivita j r p * gradB r l j) -
        ρ * ((∑ j : Fin 3, ψ' W l j * gradLam j p) +
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, W k i * ψ'' W k j l p * gradLam j i)) +
        dHdW W ρ v α l p := by rfl

/-- Partial derivative $\partial_\rho \mathcal{L}_H$ in `\eqref{eq:invert}`. -/
def lagrangianPartialRho (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (dVdρ : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (dHdρ : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (A : Fin 3 → Fin 3 → ℝ) (dtTheta : ℝ) (gradTheta : Fin 3 → ℝ)
    (dtLam : Fin 3 → ℝ) (gradLam : Fin 3 → Fin 3 → ℝ)
    (W : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (v : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ) : ℝ :=
  -(∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
      A i j * leviCivita j r s * α i r * dVdρ α W ρ s) -
    dtTheta - (∑ k : Fin 3, v k * gradTheta k) -
    (∑ i : Fin 3, v i * dtLam i) -
    (∑ i : Fin 3, ∑ j : Fin 3, v i * v j * gradLam j i) -
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, W k i * ψ' W k j * gradLam j i) +
    dHdρ W ρ v α

theorem lagrangianPartialRho_def (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (dVdρ : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (dHdρ : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ) :
    lagrangianPartialRho ψ' dVdρ dHdρ =
      fun A dtTheta gradTheta dtLam gradLam W ρ v α ↦
        lagrangianPartialRho ψ' dVdρ dHdρ A dtTheta gradTheta dtLam gradLam W ρ v α := by rfl

@[simp, grind =] theorem lagrangianPartialRho_apply (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (dVdρ : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (dHdρ : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (A : Fin 3 → Fin 3 → ℝ) (dtTheta : ℝ) (gradTheta : Fin 3 → ℝ)
    (dtLam : Fin 3 → ℝ) (gradLam : Fin 3 → Fin 3 → ℝ)
    (W : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (v : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ) :
    lagrangianPartialRho ψ' dVdρ dHdρ A dtTheta gradTheta dtLam gradLam W ρ v α =
      -(∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
          A i j * leviCivita j r s * α i r * dVdρ α W ρ s) -
        dtTheta - (∑ k : Fin 3, v k * gradTheta k) -
        (∑ i : Fin 3, v i * dtLam i) -
        (∑ i : Fin 3, ∑ j : Fin 3, v i * v j * gradLam j i) -
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, W k i * ψ' W k j * gradLam j i) +
        dHdρ W ρ v α := by rfl

/-- Partial derivative $\partial_{v_p} \mathcal{L}_H$ in `\eqref{eq:invert}`. -/
def lagrangianPartialV
    (dHdv : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ)
    (gradA : Fin 3 → Fin 3 → Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℝ)
    (gradTheta : Fin 3 → ℝ) (dtLam : Fin 3 → ℝ) (gradLam : Fin 3 → Fin 3 → ℝ)
    (W : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (v : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ)
    (p : Fin 3) : ℝ :=
  -(∑ i : Fin 3, ∑ j : Fin 3, W i p * gradA j i j) -
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, A i j * leviCivita r p j * α i r) -
    ρ * gradTheta p - ρ * dtLam p -
    (∑ j : Fin 3, ρ * v j * gradLam j p) -
    (∑ i : Fin 3, ρ * v i * gradLam p i) +
    dHdv W ρ v α p

theorem lagrangianPartialV_def
    (dHdv : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ) :
    lagrangianPartialV dHdv =
      fun gradA A gradTheta dtLam gradLam W ρ v α p ↦
        lagrangianPartialV dHdv gradA A gradTheta dtLam gradLam W ρ v α p := by rfl

@[simp, grind =] theorem lagrangianPartialV_apply
    (dHdv : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ)
    (gradA : Fin 3 → Fin 3 → Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℝ)
    (gradTheta : Fin 3 → ℝ) (dtLam : Fin 3 → ℝ) (gradLam : Fin 3 → Fin 3 → ℝ)
    (W : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (v : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ)
    (p : Fin 3) :
    lagrangianPartialV dHdv gradA A gradTheta dtLam gradLam W ρ v α p =
      -(∑ i : Fin 3, ∑ j : Fin 3, W i p * gradA j i j) -
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, A i j * leviCivita r p j * α i r) -
        ρ * gradTheta p - ρ * dtLam p -
        (∑ j : Fin 3, ρ * v j * gradLam j p) -
        (∑ i : Fin 3, ρ * v i * gradLam p i) +
        dHdv W ρ v α p := by rfl

/-- Partial derivative $\partial_{\alpha_{lp}} \mathcal{L}_H$ in `\eqref{eq:invert}`. -/
def lagrangianPartialAlpha
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (dVdα : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dHdα : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (A : Fin 3 → Fin 3 → ℝ) (B : Fin 3 → Fin 3 → ℝ)
    (W : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (v : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ)
    (l p : Fin 3) : ℝ :=
  -(∑ j : Fin 3, ∑ k : Fin 3, A l j * v k * leviCivita p k j) -
    (∑ j : Fin 3, ∑ s : Fin 3, A l j * leviCivita j p s * V α W ρ s) -
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
      A i j * leviCivita j r s * α i r * dVdα α W ρ s l p) +
    B l p + dHdα W ρ v α l p

theorem lagrangianPartialAlpha_def
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (dVdα : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dHdα : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) :
    lagrangianPartialAlpha V dVdα dHdα =
      fun A B W ρ v α l p ↦
        lagrangianPartialAlpha V dVdα dHdα A B W ρ v α l p := by rfl

@[simp, grind =] theorem lagrangianPartialAlpha_apply
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (dVdα : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dHdα : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (A : Fin 3 → Fin 3 → ℝ) (B : Fin 3 → Fin 3 → ℝ)
    (W : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (v : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ)
    (l p : Fin 3) :
    lagrangianPartialAlpha V dVdα dHdα A B W ρ v α l p =
      -(∑ j : Fin 3, ∑ k : Fin 3, A l j * v k * leviCivita p k j) -
        (∑ j : Fin 3, ∑ s : Fin 3, A l j * leviCivita j p s * V α W ρ s) -
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
          A i j * leviCivita j r s * α i r * dVdα α W ρ s l p) +
        B l p + dHdα W ρ v α l p := by rfl

/-- Algebraic stationarity / inversion system $\partial_U \mathcal{L}_H(\mathcal{D}, U) = 0$. -/
def IsNonlinearDislocStationary (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ψ'' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (dVdα dVdW : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dVdρ : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (dHdW dHdα : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (dHdρ : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (dHdv : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ)
    (dtA : Fin 3 → Fin 3 → ℝ) (gradA : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (A : Fin 3 → Fin 3 → ℝ) (dtTheta : ℝ) (gradTheta : Fin 3 → ℝ)
    (dtLam : Fin 3 → ℝ) (gradLam : Fin 3 → Fin 3 → ℝ)
    (gradB : Fin 3 → Fin 3 → Fin 3 → ℝ) (B : Fin 3 → Fin 3 → ℝ)
    (W : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (v : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ l p : Fin 3, lagrangianPartialW ψ' ψ'' dVdW dHdW dtA gradA A gradLam gradB W ρ v α l p = 0) ∧
  lagrangianPartialRho ψ' dVdρ dHdρ A dtTheta gradTheta dtLam gradLam W ρ v α = 0 ∧
  (∀ p : Fin 3, lagrangianPartialV dHdv gradA A gradTheta dtLam gradLam W ρ v α p = 0) ∧
  (∀ l p : Fin 3, lagrangianPartialAlpha V dVdα dHdα A B W ρ v α l p = 0)

theorem isNonlinearDislocStationary_def (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ψ'' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (dVdα dVdW : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dVdρ : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (dHdW dHdα : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (dHdρ : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (dHdv : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ) :
    IsNonlinearDislocStationary ψ' ψ'' V dVdα dVdW dVdρ dHdW dHdα dHdρ dHdv =
      fun dtA gradA A dtTheta gradTheta dtLam gradLam gradB B W ρ v α ↦
        IsNonlinearDislocStationary ψ' ψ'' V dVdα dVdW dVdρ dHdW dHdα dHdρ dHdv
          dtA gradA A dtTheta gradTheta dtLam gradLam gradB B W ρ v α := by rfl

@[simp, grind =] theorem isNonlinearDislocStationary_iff
    {ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    {ψ'' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    {V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    {dVdα dVdW : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ}
    {dVdρ : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    {dHdW dHdα : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    {dHdρ : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ}
    {dHdv : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ}
    {dtA : Fin 3 → Fin 3 → ℝ} {gradA : Fin 3 → Fin 3 → Fin 3 → ℝ}
    {A : Fin 3 → Fin 3 → ℝ} {dtTheta : ℝ} {gradTheta : Fin 3 → ℝ}
    {dtLam : Fin 3 → ℝ} {gradLam : Fin 3 → Fin 3 → ℝ}
    {gradB : Fin 3 → Fin 3 → Fin 3 → ℝ} {B : Fin 3 → Fin 3 → ℝ}
    {W : Fin 3 → Fin 3 → ℝ} {ρ : ℝ} {v : Fin 3 → ℝ} {α : Fin 3 → Fin 3 → ℝ} :
    IsNonlinearDislocStationary ψ' ψ'' V dVdα dVdW dVdρ dHdW dHdα dHdρ dHdv
      dtA gradA A dtTheta gradTheta dtLam gradLam gradB B W ρ v α ↔
      (∀ l p : Fin 3,
        lagrangianPartialW ψ' ψ'' dVdW dHdW dtA gradA A gradLam gradB W ρ v α l p = 0) ∧
      lagrangianPartialRho ψ' dVdρ dHdρ A dtTheta gradTheta dtLam gradLam W ρ v α = 0 ∧
      (∀ p : Fin 3, lagrangianPartialV dHdv gradA A gradTheta dtLam gradLam W ρ v α p = 0) ∧
      (∀ l p : Fin 3, lagrangianPartialAlpha V dVdα dHdα A B W ρ v α l p = 0) := by rfl

/-- Reduced dual action functional $S_H[A, \theta, \lambda, B]$ obtained by substituting the
inversion maps $U_H(\mathcal{D}) = (W_H(\mathcal{D}), \rho_H(\mathcal{D}), v_H(\mathcal{D}),
\alpha_H(\mathcal{D}))$ into $\widehat{S}_H$. -/
def nonlinearDislocDualAction (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (H : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (WH αH : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) →
      ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) →
      (Fin 3 → Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ))
    (ρH : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) →
      ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) →
      (Fin 3 → Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (vH : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) →
      ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) →
      (Fin 3 → Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → ℝ))
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (θ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) : ℝ :=
  let ev := fun {Y : Type} (F : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → Fin 3 → ℝ) →
      (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) →
      (Fin 3 → Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Y) p ↦
    F (fun i j ↦ timePartial (fun q ↦ A q i j) p)
      (fun j i l ↦ spacePartial j (fun q ↦ A q i l) p) (A p) (timePartial θ p)
      (fun k ↦ spacePartial k θ p) (fun i ↦ timePartial (fun q ↦ lam q i) p)
      (fun j i ↦ spacePartial j (fun q ↦ lam q i) p)
      (fun r i j ↦ spacePartial r (fun q ↦ B q i j) p) (B p)
  nonlinearDislocPreAction ψ' V H Ω T A (ev WH) B (ev αH) θ (ev ρH) lam (ev vH)

theorem nonlinearDislocDualAction_def (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (H : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ) :
    nonlinearDislocDualAction ψ' V H Ω T =
      fun WH αH ρH vH A B θ lam ↦
        nonlinearDislocDualAction ψ' V H Ω T WH αH ρH vH A B θ lam := by rfl

@[simp, grind =] theorem nonlinearDislocDualAction_apply
    (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (H : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (WH αH : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) →
      ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) →
      (Fin 3 → Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ))
    (ρH : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) →
      ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) →
      (Fin 3 → Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (vH : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) →
      ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) →
      (Fin 3 → Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → ℝ))
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (θ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) :
    nonlinearDislocDualAction ψ' V H Ω T WH αH ρH vH A B θ lam =
      nonlinearDislocPreAction ψ' V H Ω T A
        (fun p ↦ WH (fun i j ↦ timePartial (fun q ↦ A q i j) p)
          (fun j i l ↦ spacePartial j (fun q ↦ A q i l) p) (A p) (timePartial θ p)
          (fun k ↦ spacePartial k θ p) (fun i ↦ timePartial (fun q ↦ lam q i) p)
          (fun j i ↦ spacePartial j (fun q ↦ lam q i) p)
          (fun r i j ↦ spacePartial r (fun q ↦ B q i j) p) (B p))
        B
        (fun p ↦ αH (fun i j ↦ timePartial (fun q ↦ A q i j) p)
          (fun j i l ↦ spacePartial j (fun q ↦ A q i l) p) (A p) (timePartial θ p)
          (fun k ↦ spacePartial k θ p) (fun i ↦ timePartial (fun q ↦ lam q i) p)
          (fun j i ↦ spacePartial j (fun q ↦ lam q i) p)
          (fun r i j ↦ spacePartial r (fun q ↦ B q i j) p) (B p))
        θ
        (fun p ↦ ρH (fun i j ↦ timePartial (fun q ↦ A q i j) p)
          (fun j i l ↦ spacePartial j (fun q ↦ A q i l) p) (A p) (timePartial θ p)
          (fun k ↦ spacePartial k θ p) (fun i ↦ timePartial (fun q ↦ lam q i) p)
          (fun j i ↦ spacePartial j (fun q ↦ lam q i) p)
          (fun r i j ↦ spacePartial r (fun q ↦ B q i j) p) (B p))
        lam
        (fun p ↦ vH (fun i j ↦ timePartial (fun q ↦ A q i j) p)
          (fun j i l ↦ spacePartial j (fun q ↦ A q i l) p) (A p) (timePartial θ p)
          (fun k ↦ spacePartial k θ p) (fun i ↦ timePartial (fun q ↦ lam q i) p)
          (fun j i ↦ spacePartial j (fun q ↦ lam q i) p)
          (fun r i j ↦ spacePartial r (fun q ↦ B q i j) p) (B p)) := by rfl

/-- Chain-rule derivative of $\mathcal{L}_H(\mathcal{D}, U(\varepsilon))$ along a smooth curve
$\varepsilon \mapsto (W(\varepsilon), \rho(\varepsilon), v(\varepsilon), \alpha(\varepsilon))$
with fixed dual jet $\mathcal{D}$. -/
theorem hasDerivAt_nonlinearDislocLagrangian_primal
    {ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    {ψ'' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    {V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    {dVdα dVdW : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ}
    {dVdρ : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    {H : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ}
    {dHdW dHdα : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    {dHdρ : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ}
    {dHdv : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ}
    (dtA A B : Fin 3 → Fin 3 → ℝ) (gradA gradB : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dtTheta : ℝ) (gradTheta dtLam : Fin 3 → ℝ) (gradLam : Fin 3 → Fin 3 → ℝ)
    {W α : ℝ → Fin 3 → Fin 3 → ℝ} {ρ : ℝ → ℝ} {v : ℝ → Fin 3 → ℝ}
    {W' α' : Fin 3 → Fin 3 → ℝ} {ρ' : ℝ} {v' : Fin 3 → ℝ} {ε₀ : ℝ}
    (hW : ∀ i j, HasDerivAt (fun ε ↦ W ε i j) (W' i j) ε₀) (hρ : HasDerivAt ρ ρ' ε₀)
    (hv : ∀ i, HasDerivAt (fun ε ↦ v ε i) (v' i) ε₀)
    (hα : ∀ i j, HasDerivAt (fun ε ↦ α ε i j) (α' i j) ε₀)
    (hψ' : ∀ k j, HasDerivAt (fun ε ↦ ψ' (W ε) k j)
      (∑ l : Fin 3, ∑ p : Fin 3, ψ'' (W ε₀) k j l p * W' l p) ε₀)
    (hV : ∀ s, HasDerivAt (fun ε ↦ V (α ε) (W ε) (ρ ε) s)
      ((∑ l : Fin 3, ∑ p : Fin 3, dVdα (α ε₀) (W ε₀) (ρ ε₀) s l p * α' l p) +
        (∑ l : Fin 3, ∑ p : Fin 3, dVdW (α ε₀) (W ε₀) (ρ ε₀) s l p * W' l p) +
        dVdρ (α ε₀) (W ε₀) (ρ ε₀) s * ρ') ε₀)
    (hH : HasDerivAt (fun ε ↦ H (W ε) (ρ ε) (v ε) (α ε))
      ((∑ l : Fin 3, ∑ p : Fin 3, dHdW (W ε₀) (ρ ε₀) (v ε₀) (α ε₀) l p * W' l p) +
        dHdρ (W ε₀) (ρ ε₀) (v ε₀) (α ε₀) * ρ' +
        (∑ p : Fin 3, dHdv (W ε₀) (ρ ε₀) (v ε₀) (α ε₀) p * v' p) +
        (∑ l : Fin 3, ∑ p : Fin 3, dHdα (W ε₀) (ρ ε₀) (v ε₀) (α ε₀) l p * α' l p)) ε₀) :
    HasDerivAt
      (fun ε ↦ nonlinearDislocLagrangian ψ' V H dtA A B (W ε) (α ε) gradA gradB
        dtTheta (ρ ε) gradTheta dtLam (v ε) gradLam)
      ((∑ l : Fin 3, ∑ p : Fin 3, lagrangianPartialW ψ' ψ'' dVdW dHdW
          dtA gradA A gradLam gradB (W ε₀) (ρ ε₀) (v ε₀) (α ε₀) l p * W' l p) +
        lagrangianPartialRho ψ' dVdρ dHdρ
          A dtTheta gradTheta dtLam gradLam (W ε₀) (ρ ε₀) (v ε₀) (α ε₀) * ρ' +
        (∑ p : Fin 3, lagrangianPartialV dHdv
          gradA A gradTheta dtLam gradLam (W ε₀) (ρ ε₀) (v ε₀) (α ε₀) p * v' p) +
        (∑ l : Fin 3, ∑ p : Fin 3, lagrangianPartialAlpha V dVdα dHdα
          A B (W ε₀) (ρ ε₀) (v ε₀) (α ε₀) l p * α' l p)) ε₀ := by
  have hasDerivAt_sum3 : ∀ {f : Fin 3 → ℝ → ℝ} {f' : Fin 3 → ℝ},
      (∀ i, HasDerivAt (f i) (f' i) ε₀) →
      HasDerivAt (fun ε ↦ ∑ i : Fin 3, f i ε) (∑ i : Fin 3, f' i) ε₀ := by
    intro f f' hf
    simp only [Fin.sum_univ_three]
    exact ((hf 0).fun_add (hf 1)).fun_add (hf 2)
  have hd1 := (hasDerivAt_sum3 fun i ↦ hasDerivAt_sum3 fun j ↦
    (hW i j).mul_const (dtA i j)).neg
  have hd2 := hasDerivAt_sum3 fun i ↦ hasDerivAt_sum3 fun j ↦
    hasDerivAt_sum3 fun k ↦ ((hW i k).fun_mul (hv k)).mul_const (gradA j i j)
  have hd3 := hasDerivAt_sum3 fun i ↦ hasDerivAt_sum3 fun j ↦
    hasDerivAt_sum3 fun k ↦ hasDerivAt_sum3 fun r ↦
      ((((hasDerivAt_const ε₀ (A i j)).fun_mul (hv k)).mul_const (leviCivita r k j)).fun_mul
        (hα i r))
  have hd4 := hasDerivAt_sum3 fun i ↦ hasDerivAt_sum3 fun j ↦
    hasDerivAt_sum3 fun r ↦ hasDerivAt_sum3 fun s ↦
      (((hα i r).const_mul (A i j * leviCivita j r s)).fun_mul (hV s))
  have hd5 := hρ.mul_const dtTheta
  have hd6 := hasDerivAt_sum3 fun k ↦
    ((hρ.fun_mul (hv k)).mul_const (gradTheta k))
  have hd7 := hasDerivAt_sum3 fun i ↦ ((hρ.fun_mul (hv i)).mul_const (dtLam i))
  have hd8 := hasDerivAt_sum3 fun i ↦ hasDerivAt_sum3 fun j ↦
    (((hρ.fun_mul (hv i)).fun_mul (hv j)).mul_const (gradLam j i))
  have hd9 := hasDerivAt_sum3 fun i ↦ hasDerivAt_sum3 fun j ↦
    hasDerivAt_sum3 fun k ↦ (((hρ.fun_mul (hW k i)).fun_mul (hψ' k j)).mul_const (gradLam j i))
  have hd10 := hasDerivAt_sum3 fun i ↦ hasDerivAt_sum3 fun j ↦
    hasDerivAt_sum3 fun r ↦ hasDerivAt_sum3 fun s ↦
      (((hW i s).const_mul (leviCivita j r s)).mul_const (gradB r i j))
  have hd11 := hasDerivAt_sum3 fun i ↦ hasDerivAt_sum3 fun j ↦ (hα i j).const_mul (B i j)
  have htot := ((((((((((hd1.fun_sub hd2).fun_sub hd3).fun_sub
    hd4).fun_sub hd5).fun_sub hd6).fun_sub
    hd7).fun_sub hd8).fun_sub hd9).fun_sub
    hd10).fun_add hd11).fun_add hH
  convert htot using 1
  · ext ε
    simp only [nonlinearDislocLagrangian_apply, nonlinearDislocDualPairing_apply, Pi.neg_apply]
  · have s2_congr : ∀ {f g : Fin 3 → Fin 3 → ℝ}, (∀ i j, f i j = g i j) →
        (∑ i : Fin 3, ∑ j : Fin 3, f i j) = ∑ i : Fin 3, ∑ j : Fin 3, g i j :=
      fun h ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h i j
    have s3_congr : ∀ {f g : Fin 3 → Fin 3 → Fin 3 → ℝ}, (∀ i j k, f i j k = g i j k) →
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, f i j k) =
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, g i j k :=
      fun h ↦ s2_congr fun i j ↦ Finset.sum_congr rfl fun k _ ↦ h i j k
    have s4_congr : ∀ {f g : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ},
        (∀ i j r s, f i j r s = g i j r s) →
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3, f i j r s) =
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3, g i j r s :=
      fun h ↦ s3_congr fun i j r ↦ Finset.sum_congr rfl fun s _ ↦ h i j r s
    have s2_comm : ∀ f : Fin 3 → Fin 3 → ℝ,
        (∑ i : Fin 3, ∑ j : Fin 3, f i j) = ∑ j : Fin 3, ∑ i : Fin 3, f i j :=
      fun f ↦ Finset.sum_comm (f := f)
    have s3_move3 : ∀ f : Fin 3 → Fin 3 → Fin 3 → ℝ,
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, f i j k) =
          ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, f i j k := fun f ↦ by
      rw [Finset.sum_congr rfl fun i _ ↦ s2_comm (f i), s2_comm]
    have s4_move4 : ∀ f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3, f i j r s) =
          ∑ s : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, f i j r s := fun f ↦ by
      rw [Finset.sum_congr rfl fun i _ ↦ s3_move3 (f i), s2_comm]
    have s5_move5 : ∀ f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3, ∑ l : Fin 3, f i j r s l) =
          ∑ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3, f i j r s l := fun f ↦ by
      rw [Finset.sum_congr rfl fun i _ ↦ s4_move4 (f i), s2_comm]
    have heq1 : (∑ i : Fin 3, ∑ j : Fin 3, W' i j * dtA i j) =
        ∑ l : Fin 3, ∑ p : Fin 3, dtA l p * W' l p :=
      s2_congr fun l p ↦ mul_comm _ _
    have heq2 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (W' i k * v ε₀ k + W ε₀ i k * v' k) * gradA j i j) =
        (∑ l : Fin 3, ∑ p : Fin 3, v ε₀ p * (∑ j : Fin 3, gradA j l j) * W' l p) +
          (∑ p : Fin 3, (∑ i : Fin 3, ∑ j : Fin 3, W ε₀ i p * gradA j i j) * v' p) := by
      simp only [add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun i _ ↦ s2_comm (fun j k ↦ W' i k * v ε₀ k * gradA j i j),
        s3_move3 (fun i j k ↦ W ε₀ i k * v' k * gradA j i j)]
      simp only [Finset.sum_mul, Finset.mul_sum]; congr 1
      · refine s3_congr fun l p j ↦ ?_; ring
      · refine s3_congr fun p i j ↦ ?_; ring
    have heq3 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ r : Fin 3,
        ((0 * v ε₀ k + A i j * v' k) * leviCivita r k j * α ε₀ i r +
          A i j * v ε₀ k * leviCivita r k j * α' i r)) =
        (∑ p : Fin 3, (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3,
          A i j * leviCivita r p j * α ε₀ i r) * v' p) +
          (∑ l : Fin 3, ∑ p : Fin 3, (∑ j : Fin 3, ∑ k : Fin 3,
            A l j * v ε₀ k * leviCivita p k j) * α' l p) := by
      simp only [Finset.sum_add_distrib]
      rw [s3_move3 (fun i j k ↦ ∑ r, (0 * v ε₀ k + A i j * v' k) * leviCivita r k j * α ε₀ i r),
        Finset.sum_congr rfl fun l _ ↦
          s3_move3 (fun j k r ↦ A l j * v ε₀ k * leviCivita r k j * α' l r)]
      simp only [Finset.sum_mul]
      refine congrArg₂ (· + ·) (s4_congr fun p i j r ↦ ?_) (s4_congr fun l p j k ↦ ?_) <;> ring
    have heq4 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
        (A i j * leviCivita j r s * α' i r * V (α ε₀) (W ε₀) (ρ ε₀) s +
          A i j * leviCivita j r s * α ε₀ i r *
            ((∑ l : Fin 3, ∑ p : Fin 3, dVdα (α ε₀) (W ε₀) (ρ ε₀) s l p * α' l p) +
              (∑ l : Fin 3, ∑ p : Fin 3, dVdW (α ε₀) (W ε₀) (ρ ε₀) s l p * W' l p) +
              dVdρ (α ε₀) (W ε₀) (ρ ε₀) s * ρ'))) =
        (∑ l : Fin 3, ∑ p : Fin 3, (∑ j : Fin 3, ∑ s : Fin 3,
          A l j * leviCivita j p s * V (α ε₀) (W ε₀) (ρ ε₀) s) * α' l p) +
        (∑ l : Fin 3, ∑ p : Fin 3, (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
          A i j * leviCivita j r s * α ε₀ i r * dVdα (α ε₀) (W ε₀) (ρ ε₀) s l p) * α' l p) +
        (∑ l : Fin 3, ∑ p : Fin 3, (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
          A i j * leviCivita j r s * α ε₀ i r * dVdW (α ε₀) (W ε₀) (ρ ε₀) s l p) * W' l p) +
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
          A i j * leviCivita j r s * α ε₀ i r * dVdρ (α ε₀) (W ε₀) (ρ ε₀) s) * ρ' := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, ← add_assoc]
      rw [Finset.sum_congr rfl fun l _ ↦ s2_comm (fun j r ↦
        ∑ s, A l j * leviCivita j r s * α' l r * V (α ε₀) (W ε₀) (ρ ε₀) s)]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
      · refine s4_congr fun l p j s ↦ by ring
      · rw [s5_move5 (fun i j r s l ↦ ∑ p,
            A i j * leviCivita j r s * α ε₀ i r * (dVdα (α ε₀) (W ε₀) (ρ ε₀) s l p * α' l p)),
          Finset.sum_congr rfl fun l _ ↦ s5_move5 (fun i j r s p ↦
            A i j * leviCivita j r s * α ε₀ i r * (dVdα (α ε₀) (W ε₀) (ρ ε₀) s l p * α' l p))]
        exact s4_congr fun l p i j ↦ s2_congr fun r s ↦ by ring
      · rw [s5_move5 (fun i j r s l ↦ ∑ p,
            A i j * leviCivita j r s * α ε₀ i r * (dVdW (α ε₀) (W ε₀) (ρ ε₀) s l p * W' l p)),
          Finset.sum_congr rfl fun l _ ↦ s5_move5 (fun i j r s p ↦
            A i j * leviCivita j r s * α ε₀ i r * (dVdW (α ε₀) (W ε₀) (ρ ε₀) s l p * W' l p))]
        exact s4_congr fun l p i j ↦ s2_congr fun r s ↦ by ring
      · exact s4_congr fun i j r s ↦ by ring
    have heq6 : (∑ k : Fin 3, (ρ' * v ε₀ k + ρ ε₀ * v' k) * gradTheta k) =
        (∑ k : Fin 3, v ε₀ k * gradTheta k) * ρ' + (∑ p : Fin 3, ρ ε₀ * gradTheta p * v' p) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
    have heq7 : (∑ i : Fin 3, (ρ' * v ε₀ i + ρ ε₀ * v' i) * dtLam i) =
        (∑ i : Fin 3, v ε₀ i * dtLam i) * ρ' + (∑ p : Fin 3, ρ ε₀ * dtLam p * v' p) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    have heq8 : (∑ i : Fin 3, ∑ j : Fin 3,
        ((ρ' * v ε₀ i + ρ ε₀ * v' i) * v ε₀ j + ρ ε₀ * v ε₀ i * v' j) * gradLam j i) =
        (∑ i : Fin 3, ∑ j : Fin 3, v ε₀ i * v ε₀ j * gradLam j i) * ρ' +
          (∑ p : Fin 3, (∑ j : Fin 3, ρ ε₀ * v ε₀ j * gradLam j p) * v' p) +
          (∑ p : Fin 3, (∑ i : Fin 3, ρ ε₀ * v ε₀ i * gradLam p i) * v' p) := by
      simp only [add_mul, Finset.sum_add_distrib]
      rw [s2_comm (fun i j ↦ ρ ε₀ * v ε₀ i * v' j * gradLam j i)]
      simp only [Finset.sum_mul]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · exact s2_congr fun i j ↦ by ring
      · exact s2_congr fun p j ↦ by ring
      · exact s2_congr fun p i ↦ by ring
    have heq9a : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        ρ' * W ε₀ k i * ψ' (W ε₀) k j * gradLam j i) =
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, W ε₀ k i * ψ' (W ε₀) k j * gradLam j i) * ρ' := by
      simp only [Finset.sum_mul]; exact s3_congr fun i j k ↦ by ring
    have heq9b : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        ρ ε₀ * W' k i * ψ' (W ε₀) k j * gradLam j i) =
        ∑ l : Fin 3, ∑ p : Fin 3, ρ ε₀ * (∑ j : Fin 3, ψ' (W ε₀) l j * gradLam j p) * W' l p := by
      rw [s3_move3 (fun i j k ↦ ρ ε₀ * W' k i * ψ' (W ε₀) k j * gradLam j i)]
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact s3_congr fun l p j ↦ by ring
    have heq9c : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        ρ ε₀ * W ε₀ k i * (∑ l : Fin 3, ∑ p : Fin 3, ψ'' (W ε₀) k j l p * W' l p) *
          gradLam j i) =
        ∑ l : Fin 3, ∑ p : Fin 3, ρ ε₀ * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          W ε₀ k i * ψ'' (W ε₀) k j l p * gradLam j i) * W' l p := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [s4_move4 (fun i j k l ↦ ∑ p,
          ρ ε₀ * W ε₀ k i * (ψ'' (W ε₀) k j l p * W' l p) * gradLam j i),
        Finset.sum_congr rfl fun l _ ↦ s4_move4 (fun i j k p ↦
          ρ ε₀ * W ε₀ k i * (ψ'' (W ε₀) k j l p * W' l p) * gradLam j i)]
      exact s3_congr fun l p i ↦ s2_congr fun j k ↦ by ring
    have heq9 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        ((ρ' * W ε₀ k i + ρ ε₀ * W' k i) * ψ' (W ε₀) k j +
          ρ ε₀ * W ε₀ k i * ∑ l : Fin 3, ∑ p : Fin 3, ψ'' (W ε₀) k j l p * W' l p) *
          gradLam j i) =
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, W ε₀ k i * ψ' (W ε₀) k j * gradLam j i) * ρ' +
          (∑ l : Fin 3, ∑ p : Fin 3,
            ρ ε₀ * ((∑ j : Fin 3, ψ' (W ε₀) l j * gradLam j p) +
              (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
                W ε₀ k i * ψ'' (W ε₀) k j l p * gradLam j i)) * W' l p) := by
      simp only [add_mul, mul_add, Finset.sum_add_distrib, heq9a, heq9b, heq9c]
      ring
    have heq10 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
        leviCivita j r s * W' i s * gradB r i j) =
        ∑ l : Fin 3, ∑ p : Fin 3, (∑ j : Fin 3, ∑ r : Fin 3, leviCivita j r p * gradB r l j) *
          W' l p := by
      rw [Finset.sum_congr rfl fun l _ ↦ s3_move3 _]
      simp only [Finset.sum_mul]; exact s4_congr fun l p j r ↦ by ring
    rw [heq1, heq2, heq3, heq4, heq6, heq7, heq8, heq9, heq10]
    simp only [lagrangianPartialW_apply, lagrangianPartialRho_apply, lagrangianPartialV_apply,
      lagrangianPartialAlpha_apply, add_mul, sub_mul, neg_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring

end DualAction

end Papers.arxiv_2211_00079

end
