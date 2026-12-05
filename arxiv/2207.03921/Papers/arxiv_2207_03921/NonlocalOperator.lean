module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manuel Klar, Christian Vollmann, Volker Schulz, "nlfem: A flexible 2d FEM Code for Nonlocal
Convection--Diffusion and Mechanics", arXiv:2207.03921 (v1), https://arxiv.org/abs/2207.03921.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.Basic

/-!
# Nonlocal Operators, Weak Bilinear Forms, and Dirichlet Splitting

This module formalizes the nonlocal operator, interaction neighborhood, truncated kernel,
weak-singularity assumption, weak and approximate bilinear forms, symmetrified indicator
reformulation, symmetry and Neumann constant null-space properties, energy norm, and
Dirichlet volume-constraint splitting from Sections 2.1, 2.2, and 3 of Manuel Klar, Christian
Vollmann, and Volker Schulz, *`nlfem`: A flexible 2d FEM Code for Nonlocal Convection--Diffusion
and Mechanics* (`arXiv:2207.03921v1`) on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Papers.«arxiv-2207.03921».interactionBall`: interaction neighborhood
  `B_δ(x) = {y | N (x - y) ≤ δ}` for a seminorm `N` on `EuclideanSpace ℝ (Fin d)`.
- `Papers.«arxiv-2207.03921».truncatedKernel`: truncated matrix-valued kernel
  `C_δ(x, y) = Ψ_δ(x, y) · 𝟙_{B_δ(x)}(y)`.
- `Papers.«arxiv-2207.03921».HasWeakSingularity`: weak-singularity bound for `Ψ_δ` on
  interaction neighborhoods `B` with exponent `d + 2s`, `s ∈ (0, 1)`.
- `Papers.«arxiv-2207.03921».hasWeakSingularity_of_bounded`: every kernel uniformly bounded on
  bounded neighborhoods satisfies `HasWeakSingularity`.
- `Papers.«arxiv-2207.03921».puncturedNonlocalOp`, `Papers.«arxiv-2207.03921».nonlocalOpPV`,
  `Papers.«arxiv-2207.03921».nonlocalOp`: punctured operator, Cauchy principal-value operator,
  and Bochner-integral strong operator.
- `Papers.«arxiv-2207.03921».nonlocalOpPV_eq_nonlocalOp`: agreement of the Cauchy principal
  value with the Bochner integral when `d ≥ 1` and the integrand is integrable.
- `Papers.«arxiv-2207.03921».nonlocalIntegrand`, `Papers.«arxiv-2207.03921».weakBilinearForm`,
  `Papers.«arxiv-2207.03921».approxBilinearForm`,
  `Papers.«arxiv-2207.03921».symmetrifiedIndicator`: weak and approximate bilinear forms and
  symmetrified indicator function.
- `Papers.«arxiv-2207.03921».weakBilinearForm_eq_strong_pairing`,
  `Papers.«arxiv-2207.03921».weakBilinearForm_eq_strong_pairing_pv`,
  `Papers.«arxiv-2207.03921».weakBilinearForm_truncatedKernel_interactionBall`,
  `Papers.«arxiv-2207.03921».approxBilinearForm_eq_symmetrified_strong`: strong-to-weak and
  symmetrified indicator identities via Fubini's theorem.
- `Papers.«arxiv-2207.03921».nonlocalIntegrand_symm`,
  `Papers.«arxiv-2207.03921».approxBilinearForm_symm`,
  `Papers.«arxiv-2207.03921».approxBilinearForm_const_left`,
  `Papers.«arxiv-2207.03921».approxBilinearForm_const_right`,
  `Papers.«arxiv-2207.03921».approxBilinearForm_self_nonneg`: symmetry, Neumann constant
  null-space, and nonnegativity properties for arbitrary (possibly asymmetric) approximate
  indicators.
- `Papers.«arxiv-2207.03921».energyNormSq`, `Papers.«arxiv-2207.03921».nonlocalEnergySpace`,
  `Papers.«arxiv-2207.03921».nonlocalConstrainedSpace`,
  `Papers.«arxiv-2207.03921».IsWeakNonlocalDirichletSol`,
  `Papers.«arxiv-2207.03921».dirichletDomainForm`,
  `Papers.«arxiv-2207.03921».dirichletBoundaryForm`, `Papers.«arxiv-2207.03921».l2Pairing`,
  `Papers.«arxiv-2207.03921».weakBilinearForm_eq_dirichlet_split`,
  `Papers.«arxiv-2207.03921».weakBilinearForm_eq_l2Pairing_iff_dirichlet_split`,
  `Papers.«arxiv-2207.03921».benchmark_isWeakNonlocalDirichletSol_witness`: energy norm,
  weak Dirichlet energy spaces, weak solution predicate, Dirichlet volume-constraint splitting,
  and benchmark non-vacuity witnesses.

## Source correspondence

Formalizes definitions and identities from Sections 2.1, 2.2, and 3 of Klar, Vollmann, and
Schulz (`arXiv:2207.03921v1`):
- Assumption `\label{assump:kernelFunction}` and `\label{ass:singularity}`:
  `Papers.«arxiv-2207.03921».HasWeakSingularity`,
  `Papers.«arxiv-2207.03921».hasWeakSingularity_of_bounded`.
- Equation `\label{eq:defiKernel}`: `Papers.«arxiv-2207.03921».interactionBall`,
  `Papers.«arxiv-2207.03921».truncatedKernel`.
- Equation `\label{def:strongL}`: `Papers.«arxiv-2207.03921».puncturedNonlocalOp`,
  `Papers.«arxiv-2207.03921».nonlocalOpPV`, `Papers.«arxiv-2207.03921».nonlocalOp`,
  `Papers.«arxiv-2207.03921».nonlocalOpPV_eq_nonlocalOp`.
- Equations `\label{eq:biFormDef}` and `\label{def:weakL}`:
  `Papers.«arxiv-2207.03921».nonlocalIntegrand`,
  `Papers.«arxiv-2207.03921».weakBilinearForm`,
  `Papers.«arxiv-2207.03921».weakBilinearForm_eq_strong_pairing`.
- Equations `\label{def:integrand}`, `\label{eq:biFormApprox}`, and
  `\label{eq:symmetrifiedIndicator}`: `Papers.«arxiv-2207.03921».approxBilinearForm`,
  `Papers.«arxiv-2207.03921».symmetrifiedIndicator`,
  `Papers.«arxiv-2207.03921».approxBilinearForm_eq_symmetrified_strong`.
- Remark `\label{rem:assymmetryDueToQuadrature}`:
  `Papers.«arxiv-2207.03921».approxBilinearForm_symm`,
  `Papers.«arxiv-2207.03921».approxBilinearForm_const_left`,
  `Papers.«arxiv-2207.03921».approxBilinearForm_const_right`.
- Problem `\label{prob:weakNonlocalDirichlet}` and equation
  `\label{eq:inhomogeneousDirichletData}`: `Papers.«arxiv-2207.03921».energyNormSq`,
  `Papers.«arxiv-2207.03921».nonlocalEnergySpace`,
  `Papers.«arxiv-2207.03921».nonlocalConstrainedSpace`,
  `Papers.«arxiv-2207.03921».IsWeakNonlocalDirichletSol`,
  `Papers.«arxiv-2207.03921».dirichletDomainForm`,
  `Papers.«arxiv-2207.03921».dirichletBoundaryForm`,
  `Papers.«arxiv-2207.03921».l2Pairing`,
  `Papers.«arxiv-2207.03921».weakBilinearForm_eq_dirichlet_split`,
  `Papers.«arxiv-2207.03921».weakBilinearForm_eq_l2Pairing_iff_dirichlet_split`,
  `Papers.«arxiv-2207.03921».benchmark_isWeakNonlocalDirichletSol_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_03921

open Filter MeasureTheory Set
open scoped Topology

/-! ### Interaction neighborhoods, truncated kernels, and weak singularity -/

section InteractionNeighborhood

variable {d n : ℕ}

/-- The interaction neighborhood `B_δ(x) = {y ∈ ℝ^d | N (x - y) ≤ δ}` determined by a seminorm
`N` on `EuclideanSpace ℝ (Fin d)` and an interaction horizon `δ : ℝ`. -/
def interactionBall (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | N (x - y) ≤ δ}

lemma interactionBall_def (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    interactionBall N δ x = {y | N (x - y) ≤ δ} := rfl

@[simp, grind =]
lemma mem_interactionBall_iff (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    y ∈ interactionBall N δ x ↔ N (x - y) ≤ δ := Iff.rfl

lemma interactionBall_symm (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    y ∈ interactionBall N δ x ↔ x ∈ interactionBall N δ y := by
  simp only [mem_interactionBall_iff]
  rw [← neg_sub x y, map_neg_eq_map]

lemma self_mem_interactionBall (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) {δ : ℝ} (hδ : 0 ≤ δ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ interactionBall N δ x := by
  simpa [mem_interactionBall_iff] using hδ

lemma indicator_interactionBall_symm {α : Type*} [Zero α]
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (δ : ℝ) (f : EuclideanSpace ℝ (Fin d) → α)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (interactionBall N δ x).indicator (fun _ ↦ f x) y =
      (interactionBall N δ y).indicator (fun _ ↦ f x) x := by
  by_cases hy : y ∈ interactionBall N δ x
  · have hx : x ∈ interactionBall N δ y := (interactionBall_symm N δ x y).mp hy
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
  · have hx : x ∉ interactionBall N δ y := mt (interactionBall_symm N δ x y).mpr hy
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]

/-- The truncated matrix-valued kernel `C_δ(x, y) = Ψ_δ(x, y) · 𝟙_{B(x)}(y)` obtained by
restricting `Ψ` to the interaction neighborhood `B x`. -/
noncomputable def truncatedKernel
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  (B x).indicator (fun z ↦ Ψ x z) y

lemma truncatedKernel_def
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) :
    truncatedKernel Ψ B x y = (B x).indicator (fun z ↦ Ψ x z) y := rfl

@[simp, grind =]
lemma truncatedKernel_of_mem
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    {x y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ B x) :
    truncatedKernel Ψ B x y = Ψ x y :=
  Set.indicator_of_mem hy _

@[simp, grind =]
lemma truncatedKernel_of_notMem
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    {x y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ B x) :
    truncatedKernel Ψ B x y = 0 :=
  Set.indicator_of_notMem hy _

@[simp, grind =]
lemma truncatedKernel_apply
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    truncatedKernel Ψ B x y i j = (B x).indicator (fun z ↦ Ψ x z i j) y := by
  by_cases hy : y ∈ B x
  · simp [truncatedKernel_of_mem, hy]
  · simp [truncatedKernel_of_notMem, hy]

/-- Weak-singularity assumption on a matrix-valued kernel `Ψ` with respect to interaction
neighborhoods `B`: there exist `s ∈ (0, 1)` and `M : ℝ` such that
`|Ψ(x, y)_{i,j}| · ‖x - y‖^(d + 2s) ≤ M` for all `x`, `y ∈ B x`, and `i, j : Fin n`. -/
def HasWeakSingularity
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ M : ℝ,
    ∀ x y i j, y ∈ B x → |Ψ x y i j| * ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≤ M

lemma hasWeakSingularity_iff
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))) :
    HasWeakSingularity Ψ B ↔
      ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ M : ℝ,
        ∀ x y i j, y ∈ B x → |Ψ x y i j| * ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≤ M :=
  Iff.rfl

/-- Any kernel that is uniformly bounded on uniformly bounded interaction neighborhoods `B`
satisfies `HasWeakSingularity`. -/
theorem hasWeakSingularity_of_bounded
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (B : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    {C R : ℝ} (hC : 0 ≤ C)
    (hΨ : ∀ x y i j, y ∈ B x → |Ψ x y i j| ≤ C)
    (hB : ∀ x y, y ∈ B x → ‖x - y‖ ≤ R) :
    HasWeakSingularity Ψ B := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, C * (max R 0) ^ ((d : ℝ) + 2 * (1 / 2 : ℝ)), ?_⟩
  intro x y i j hy
  have hexp : 0 ≤ (d : ℝ) + 2 * (1 / 2 : ℝ) := by positivity
  have hpow : ‖x - y‖ ^ ((d : ℝ) + 2 * (1 / 2 : ℝ)) ≤
      (max R 0) ^ ((d : ℝ) + 2 * (1 / 2 : ℝ)) :=
    Real.rpow_le_rpow (norm_nonneg _) ((hB x y hy).trans (le_max_left R 0)) hexp
  exact mul_le_mul (hΨ x y i j hy) hpow (Real.rpow_nonneg (norm_nonneg _) _) hC

end InteractionNeighborhood

/-! ### Strong nonlocal operator and Cauchy principal value -/

section StrongOperator

variable {d n : ℕ}

/-- The punctured nonlocal operator at radius `ε`, obtained by excising the neighborhood
`B_eps ε x` around `x` from the base domain `Ωtilde`. -/
noncomputable def puncturedNonlocalOp
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (B_eps : ℝ → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : Fin n → ℝ :=
  (2 : ℝ) • ∫ y in Ωtilde \ B_eps ε x, (C x y).mulVec (u x) - (C y x).mulVec (u y)

lemma puncturedNonlocalOp_def
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (B_eps : ℝ → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    puncturedNonlocalOp Ωtilde B_eps C u x ε =
      (2 : ℝ) • ∫ y in Ωtilde \ B_eps ε x, (C x y).mulVec (u x) - (C y x).mulVec (u y) := rfl

/-- The Cauchy principal-value nonlocal operator `(-L_δ u)(x)` defined as the limit as `ε → 0⁺`
of the integral over `Ωtilde \ Metric.closedBall x ε`. -/
noncomputable def nonlocalOpPV
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin n → ℝ :=
  Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (puncturedNonlocalOp Ωtilde (fun ε x ↦ Metric.closedBall x ε) C u x)

lemma nonlocalOpPV_def
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalOpPV Ωtilde C u x =
      Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (puncturedNonlocalOp Ωtilde (fun ε x ↦ Metric.closedBall x ε) C u x) := rfl

/-- The Bochner-integral strong nonlocal operator
`(-L_δ u)(x) = 2 ∫_{Ωtilde} (C(x, y) u(x) - C(y, x) u(y)) dy`. -/
noncomputable def nonlocalOp
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin n → ℝ :=
  (2 : ℝ) • ∫ y in Ωtilde, (C x y).mulVec (u x) - (C y x).mulVec (u y)

lemma nonlocalOp_def
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalOp Ωtilde C u x =
      (2 : ℝ) • ∫ y in Ωtilde, (C x y).mulVec (u x) - (C y x).mulVec (u y) := rfl

/-- When `d ≥ 1` and the integrand `y ↦ C(x, y) u(x) - C(y, x) u(y)` is integrable on `Ωtilde`,
the Cauchy principal value `nonlocalOpPV` agrees with the Bochner integral `nonlocalOp`. -/
theorem nonlocalOpPV_eq_nonlocalOp
    (hd : 0 < d)
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hint : IntegrableOn (fun y ↦ (C x y).mulVec (u x) - (C y x).mulVec (u y)) Ωtilde volume) :
    nonlocalOpPV Ωtilde C u x = nonlocalOp Ωtilde C u x := by
  let f : EuclideanSpace ℝ (Fin d) → Fin n → ℝ :=
    fun y ↦ (C x y).mulVec (u x) - (C y x).mulVec (u y)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), ?_⟩
    intro h
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, hd⟩) h
    simp at h0
  have hsingle : (volume : Measure (EuclideanSpace ℝ (Fin d))) {x} = 0 :=
    measure_singleton x
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ωtilde
  have hμx : μ {x} = 0 := by
    have hle : μ {x} ≤ volume {x} := Measure.restrict_le_self {x}
    exact nonpos_iff_eq_zero.mp (hle.trans_eq hsingle)
  let F : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ :=
    fun ε ↦ (Metric.closedBall x ε)ᶜ.indicator f
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) μ :=
    Eventually.of_forall fun ε ↦
      hint.aestronglyMeasurable.indicator (Metric.isClosed_closedBall.measurableSet.compl)
  have h_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ y ∂μ, ‖F ε y‖ ≤ ‖f y‖ :=
    Eventually.of_forall fun ε ↦ Eventually.of_forall fun y ↦ by
      by_cases hy : y ∈ (Metric.closedBall x ε)ᶜ
      · simp [F, Set.indicator_of_mem hy]
      · simp [F, Set.indicator_of_notMem hy]
  have h_lim : ∀ᵐ y ∂μ, Tendsto (fun ε ↦ F ε y) (𝓝[>] (0 : ℝ)) (𝓝 (f y)) := by
    have hne : ∀ᵐ y ∂μ, y ≠ x := by
      rw [ae_iff]
      have hset : {y : EuclideanSpace ℝ (Fin d) | ¬y ≠ x} = {x} := by
        ext y
        simp
      rw [hset]
      exact hμx
    filter_upwards [hne] with y hy
    have hpos : 0 < dist y x := dist_pos.mpr hy
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε y = f y := by
      have hmem : Set.Ioo (0 : ℝ) (dist y x) ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT hpos
      filter_upwards [hmem] with ε hε
      have hnot : y ∉ Metric.closedBall x ε := by
        simp only [Metric.mem_closedBall, not_le]
        exact hε.2
      exact Set.indicator_of_mem hnot f
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have htend_int :
      Tendsto (fun ε ↦ ∫ y, F ε y ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (∫ y, f y ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
      hF_meas h_bound hint.norm h_lim
  have hEq : ∀ ε : ℝ,
      ∫ y in Ωtilde \ Metric.closedBall x ε, f y = ∫ y, F ε y ∂μ := by
    intro ε
    simp only [F, μ]
    rw [integral_indicator (Metric.isClosed_closedBall.measurableSet.compl),
      Measure.restrict_restrict (Metric.isClosed_closedBall.measurableSet.compl), Set.inter_comm,
      ← Set.sdiff_eq]
  have htend :
      Tendsto (puncturedNonlocalOp Ωtilde (fun ε x ↦ Metric.closedBall x ε) C u x)
        (𝓝[>] (0 : ℝ)) (𝓝 (nonlocalOp Ωtilde C u x)) := by
    have hsmul : Tendsto (fun ε ↦ (2 : ℝ) • ∫ y, F ε y ∂μ) (𝓝[>] (0 : ℝ))
        (𝓝 ((2 : ℝ) • ∫ y, f y ∂μ)) :=
      tendsto_const_nhds.smul htend_int
    refine hsmul.congr fun ε ↦ ?_
    rw [puncturedNonlocalOp_def]
    exact congrArg ((2 : ℝ) • ·) (hEq ε).symm
  exact htend.limUnder_eq

end StrongOperator

/-! ### Weak and approximate bilinear forms, symmetrification, and symmetry -/

section BilinearForms

variable {d n : ℕ}

/-- The nonlocal weak-form integrand
`(v(x) - v(y))ᵀ (Ψ(x, y) u(x) - Ψ(y, x) u(y))`. -/
def nonlocalIntegrand
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dotProduct (v x - v y) ((Ψ x y).mulVec (u x) - (Ψ y x).mulVec (u y))

lemma nonlocalIntegrand_def
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    nonlocalIntegrand Ψ u v x y =
      dotProduct (v x - v y) ((Ψ x y).mulVec (u x) - (Ψ y x).mulVec (u y)) := rfl

/-- The exact weak bilinear form
`A(u, v) = ∫_{Ωtilde} ∫_{Ωtilde} (v(x) - v(y))ᵀ (C(x, y) u(x) - C(y, x) u(y)) dy dx`. -/
noncomputable def weakBilinearForm
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) : ℝ :=
  ∫ x in Ωtilde, ∫ y in Ωtilde, nonlocalIntegrand C u v x y

lemma weakBilinearForm_def
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    weakBilinearForm Ωtilde C u v =
      ∫ x in Ωtilde, ∫ y in Ωtilde, nonlocalIntegrand C u v x y := rfl

/-- The approximate bilinear form
`A_h^#(u, v) = ∫_{Ωtilde} ∫_{Ωtilde} ind(x, y) · nonlocalIntegrand Ψ u v x y dy dx`
associated with an arbitrary (possibly asymmetric) indicator `ind`. -/
noncomputable def approxBilinearForm
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) : ℝ :=
  ∫ x in Ωtilde, ∫ y in Ωtilde, ind x y * nonlocalIntegrand Ψ u v x y

lemma approxBilinearForm_def
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    approxBilinearForm Ωtilde ind Ψ u v =
      ∫ x in Ωtilde, ∫ y in Ωtilde, ind x y * nonlocalIntegrand Ψ u v x y := rfl

/-- The symmetrified indicator function `𝟙^S(x, y) = (1 / 2) * (ind x y + ind y x)`. -/
noncomputable def symmetrifiedIndicator {α : Type*} (ind : α → α → ℝ) (x y : α) : ℝ :=
  (1 / 2 : ℝ) * (ind x y + ind y x)

lemma symmetrifiedIndicator_def {α : Type*} (ind : α → α → ℝ) (x y : α) :
    symmetrifiedIndicator ind x y = (1 / 2 : ℝ) * (ind x y + ind y x) := rfl

lemma symmetrifiedIndicator_symm {α : Type*} (ind : α → α → ℝ) (x y : α) :
    symmetrifiedIndicator ind y x = symmetrifiedIndicator ind x y := by
  simp [symmetrifiedIndicator_def, add_comm]

private lemma integral_dotProduct_eq
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (a : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (hf : IntegrableOn f Ωtilde volume) :
    ∫ y in Ωtilde, dotProduct a (f y) = dotProduct a (∫ y in Ωtilde, f y) := by
  have hcomp : ∀ i : Fin n, IntegrableOn (fun y ↦ f y i) Ωtilde volume :=
    fun i ↦ (MeasureTheory.integrable_pi_iff.mp hf) i
  have hmul : ∀ i : Fin n, IntegrableOn (fun y ↦ a i * f y i) Ωtilde volume :=
    fun i ↦ (hcomp i).const_mul (a i)
  simp only [dotProduct]
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hmul i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, MeasureTheory.eval_integral hcomp i]

/-- Equivalence between the weak bilinear form and the strong-operator `L²` pairing on `Ω`
for test functions `v` vanishing on `Ωtilde \ Ω`. -/
theorem weakBilinearForm_eq_strong_pairing
    (Ω Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (hsub : Ω ⊆ Ωtilde)
    (hΩ : MeasurableSet Ω)
    (hΩtilde : MeasurableSet Ωtilde)
    (hv : ∀ x ∈ Ωtilde \ Ω, v x = 0)
    (hint : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        dotProduct (v p.1) ((C p.1 p.2).mulVec (u p.1) - (C p.2 p.1).mulVec (u p.2)))
      (Ωtilde ×ˢ Ωtilde) volume)
    (hint_vec : ∀ x ∈ Ω,
      IntegrableOn (fun y ↦ (C x y).mulVec (u x) - (C y x).mulVec (u y)) Ωtilde volume) :
    weakBilinearForm Ωtilde C u v =
      ∫ x in Ω, dotProduct (v x) (nonlocalOp Ωtilde C u x) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ωtilde
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x y ↦ dotProduct (v x) ((C x y).mulVec (u x) - (C y x).mulVec (u y))
  have hg_prod : Integrable (Function.uncurry g) (μ.prod μ) := by
    change Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2)
      ((volume.restrict Ωtilde).prod (volume.restrict Ωtilde))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hint
  have hg_swap : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g p.2 p.1) (μ.prod μ) := hg_prod.swap
  have hsplit : ∀ x y, nonlocalIntegrand C u v x y = g x y + g y x := by
    intro x y
    simp only [nonlocalIntegrand_def, g, sub_dotProduct, dotProduct_sub]
    ring
  have hsum : weakBilinearForm Ωtilde C u v =
      (∫ x, ∫ y, g x y ∂μ ∂μ) + (∫ x, ∫ y, g y x ∂μ ∂μ) := by
    rw [weakBilinearForm_def]
    have hfun : ∀ x, (∫ y, nonlocalIntegrand C u v x y ∂μ) = ∫ y, (g x y + g y x) ∂μ := by
      intro x
      exact integral_congr_ae (Eventually.of_forall fun y ↦ hsplit x y)
    change (∫ x, ∫ y, nonlocalIntegrand C u v x y ∂μ ∂μ) = _
    simp_rw [hfun]
    have hadd : ∫ p, (Function.uncurry g p + g p.2 p.1) ∂(μ.prod μ) =
        (∫ p, Function.uncurry g p ∂(μ.prod μ)) + ∫ p, g p.2 p.1 ∂(μ.prod μ) :=
      integral_add hg_prod hg_swap
    rw [integral_prod (fun p ↦ Function.uncurry g p + g p.2 p.1) (hg_prod.add hg_swap),
      integral_prod _ hg_prod, integral_prod _ hg_swap] at hadd
    exact hadd
  have hswap : (∫ x, ∫ y, g y x ∂μ ∂μ) = ∫ x, ∫ y, g x y ∂μ ∂μ :=
    integral_integral_swap hg_swap
  have htwo : weakBilinearForm Ωtilde C u v = 2 * ∫ x in Ωtilde, ∫ y in Ωtilde, g x y := by
    rw [hsum, hswap, two_mul]
  have hrestrict : ∫ x in Ωtilde, ∫ y in Ωtilde, g x y =
      ∫ x in Ω, ∫ y in Ωtilde, g x y := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩtilde hsub ?_
    intro x hx
    simp [g, hv x hx]
  rw [htwo, hrestrict, ← integral_const_mul]
  refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
  rw [nonlocalOp_def, dotProduct_smul, smul_eq_mul,
    integral_dotProduct_eq Ωtilde (v x) _ (hint_vec x hx)]

/-- Equivalence between the weak bilinear form and the Cauchy principal-value strong-operator `L²`
pairing on `Ω` when `0 < d` and `v = 0` on `Ωtilde \ Ω`. -/
theorem weakBilinearForm_eq_strong_pairing_pv
    (hd : 0 < d)
    (Ω Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (hsub : Ω ⊆ Ωtilde)
    (hΩ : MeasurableSet Ω)
    (hΩtilde : MeasurableSet Ωtilde)
    (hv : ∀ x ∈ Ωtilde \ Ω, v x = 0)
    (hint : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        dotProduct (v p.1) ((C p.1 p.2).mulVec (u p.1) - (C p.2 p.1).mulVec (u p.2)))
      (Ωtilde ×ˢ Ωtilde) volume)
    (hint_vec : ∀ x ∈ Ω,
      IntegrableOn (fun y ↦ (C x y).mulVec (u x) - (C y x).mulVec (u y)) Ωtilde volume) :
    weakBilinearForm Ωtilde C u v =
      ∫ x in Ω, dotProduct (v x) (nonlocalOpPV Ωtilde C u x) := by
  rw [weakBilinearForm_eq_strong_pairing Ω Ωtilde C u v hsub hΩ hΩtilde hv hint hint_vec]
  refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
  rw [nonlocalOpPV_eq_nonlocalOp hd Ωtilde C u x (hint_vec x hx)]

/-- Explicit symmetric-indicator representation of the exact weak bilinear form with truncated
kernel `truncatedKernel Ψ (interactionBall N δ)`. -/
theorem weakBilinearForm_truncatedKernel_interactionBall
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    weakBilinearForm Ωtilde (truncatedKernel Ψ (interactionBall N δ)) u v =
      approxBilinearForm Ωtilde
        (fun x y ↦ (interactionBall N δ x).indicator (fun _ ↦ (1 : ℝ)) y) Ψ u v := by
  rw [weakBilinearForm_def, approxBilinearForm_def]
  congr 1 with x
  congr 1 with y
  by_cases hy : y ∈ interactionBall N δ x
  · have hx : x ∈ interactionBall N δ y := (interactionBall_symm N δ x y).mp hy
    simp [nonlocalIntegrand_def, hy, hx]
  · have hx : x ∉ interactionBall N δ y := mt (interactionBall_symm N δ x y).mpr hy
    simp [nonlocalIntegrand_def, hy, hx]

/-- Symmetrified-indicator reformulation of the approximate bilinear form: for `v` vanishing on
`Ωtilde \ Ω`, `approxBilinearForm Ωtilde ind Ψ u v` equals twice the integral over `Ω × Ωtilde`
weighted by `symmetrifiedIndicator ind`. -/
theorem approxBilinearForm_eq_symmetrified_strong
    (Ω Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (hsub : Ω ⊆ Ωtilde)
    (hΩ : MeasurableSet Ω)
    (hΩtilde : MeasurableSet Ωtilde)
    (hv : ∀ x ∈ Ωtilde \ Ω, v x = 0)
    (hint₁ : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ind p.1 p.2 *
          dotProduct (v p.1) ((Ψ p.1 p.2).mulVec (u p.1) - (Ψ p.2 p.1).mulVec (u p.2)))
      (Ωtilde ×ˢ Ωtilde) volume)
    (hint₂ : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ind p.2 p.1 *
          dotProduct (v p.1) ((Ψ p.1 p.2).mulVec (u p.1) - (Ψ p.2 p.1).mulVec (u p.2)))
      (Ωtilde ×ˢ Ωtilde) volume) :
    approxBilinearForm Ωtilde ind Ψ u v =
      2 * ∫ x in Ω, ∫ y in Ωtilde,
        symmetrifiedIndicator ind x y *
          dotProduct (v x) ((Ψ x y).mulVec (u x) - (Ψ y x).mulVec (u y)) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ωtilde
  let g₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x y ↦ ind x y *
      dotProduct (v x) ((Ψ x y).mulVec (u x) - (Ψ y x).mulVec (u y))
  let g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x y ↦ ind y x *
      dotProduct (v x) ((Ψ x y).mulVec (u x) - (Ψ y x).mulVec (u y))
  have hg₁ : Integrable (Function.uncurry g₁) (μ.prod μ) := by
    change Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g₁ p.1 p.2)
      ((volume.restrict Ωtilde).prod (volume.restrict Ωtilde))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hint₁
  have hg₂ : Integrable (Function.uncurry g₂) (μ.prod μ) := by
    change Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g₂ p.1 p.2)
      ((volume.restrict Ωtilde).prod (volume.restrict Ωtilde))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hint₂
  have hg₂_swap : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g₂ p.2 p.1) (μ.prod μ) := hg₂.swap
  have hsplit : ∀ x y, ind x y * nonlocalIntegrand Ψ u v x y = g₁ x y + g₂ y x := by
    intro x y
    simp only [nonlocalIntegrand_def, g₁, g₂, sub_dotProduct, dotProduct_sub]
    ring
  have hsum : approxBilinearForm Ωtilde ind Ψ u v =
      (∫ x, ∫ y, g₁ x y ∂μ ∂μ) + (∫ x, ∫ y, g₂ y x ∂μ ∂μ) := by
    rw [approxBilinearForm_def]
    have hfun : ∀ x, (∫ y, ind x y * nonlocalIntegrand Ψ u v x y ∂μ) =
        ∫ y, (g₁ x y + g₂ y x) ∂μ := by
      intro x
      exact integral_congr_ae (Eventually.of_forall fun y ↦ hsplit x y)
    change (∫ x, ∫ y, ind x y * nonlocalIntegrand Ψ u v x y ∂μ ∂μ) = _
    simp_rw [hfun]
    have hadd : ∫ p, (Function.uncurry g₁ p + g₂ p.2 p.1) ∂(μ.prod μ) =
        (∫ p, Function.uncurry g₁ p ∂(μ.prod μ)) + ∫ p, g₂ p.2 p.1 ∂(μ.prod μ) :=
      integral_add hg₁ hg₂_swap
    rw [integral_prod (fun p ↦ Function.uncurry g₁ p + g₂ p.2 p.1) (hg₁.add hg₂_swap),
      integral_prod _ hg₁, integral_prod _ hg₂_swap] at hadd
    exact hadd
  have hswap : (∫ x, ∫ y, g₂ y x ∂μ ∂μ) = ∫ x, ∫ y, g₂ x y ∂μ ∂μ :=
    integral_integral_swap hg₂_swap
  have hcomb : approxBilinearForm Ωtilde ind Ψ u v =
      ∫ x, ∫ y, (g₁ x y + g₂ x y) ∂μ ∂μ := by
    rw [hsum, hswap]
    have hadd : ∫ p, (Function.uncurry g₁ p + Function.uncurry g₂ p) ∂(μ.prod μ) =
        (∫ p, Function.uncurry g₁ p ∂(μ.prod μ)) + ∫ p, Function.uncurry g₂ p ∂(μ.prod μ) :=
      integral_add hg₁ hg₂
    rw [integral_prod (fun p ↦ Function.uncurry g₁ p + Function.uncurry g₂ p) (hg₁.add hg₂),
      integral_prod _ hg₁, integral_prod _ hg₂] at hadd
    exact hadd.symm
  have hpoint : ∀ x y, g₁ x y + g₂ x y =
      2 * (symmetrifiedIndicator ind x y *
        dotProduct (v x) ((Ψ x y).mulVec (u x) - (Ψ y x).mulVec (u y))) := by
    intro x y
    simp only [g₁, g₂, symmetrifiedIndicator_def]
    ring
  rw [hcomb]
  have hrestrict : ∫ x in Ωtilde, ∫ y in Ωtilde, (g₁ x y + g₂ x y) =
      ∫ x in Ω, ∫ y in Ωtilde, (g₁ x y + g₂ x y) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩtilde hsub ?_
    intro x hx
    simp [g₁, g₂, hv x hx]
  calc
    (∫ x, ∫ y, (g₁ x y + g₂ x y) ∂μ ∂μ) = ∫ x in Ω, ∫ y in Ωtilde, (g₁ x y + g₂ x y) := hrestrict
    _ = ∫ x in Ω, ∫ y in Ωtilde,
          2 * (symmetrifiedIndicator ind x y *
            dotProduct (v x) ((Ψ x y).mulVec (u x) - (Ψ y x).mulVec (u y))) := by
        refine setIntegral_congr_fun hΩ fun x _ ↦ ?_
        refine setIntegral_congr_fun hΩtilde fun y _ ↦ hpoint x y
    _ = 2 * ∫ x in Ω, ∫ y in Ωtilde,
          symmetrifiedIndicator ind x y *
            dotProduct (v x) ((Ψ x y).mulVec (u x) - (Ψ y x).mulVec (u y)) := by
        simp_rw [integral_const_mul]

/-- Pointwise symmetry of `nonlocalIntegrand` when the kernel satisfies `Ψ x y = Ψ y x` and
`(Ψ x y).IsSymm`. -/
theorem nonlocalIntegrand_symm
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x y : EuclideanSpace ℝ (Fin d))
    (hswap : Ψ x y = Ψ y x)
    (hsymm : (Ψ x y).IsSymm) :
    nonlocalIntegrand Ψ u v x y = nonlocalIntegrand Ψ v u x y := by
  simp only [nonlocalIntegrand_def, ← hswap, ← Matrix.mulVec_sub]
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.vecMul_transpose, hsymm.eq]

/-- Symmetry of the approximate bilinear form for an arbitrary (possibly asymmetric) indicator
`ind`, whenever `Ψ` is symmetric in both arguments and matrix-valued symmetric. -/
theorem approxBilinearForm_symm
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (hswap : ∀ x y, Ψ x y = Ψ y x)
    (hsymm : ∀ x y, (Ψ x y).IsSymm) :
    approxBilinearForm Ωtilde ind Ψ u v = approxBilinearForm Ωtilde ind Ψ v u := by
  simp only [approxBilinearForm_def]
  congr 1 with x
  congr 1 with y
  rw [nonlocalIntegrand_symm Ψ u v x y (hswap x y) (hsymm x y)]

/-- Constant vector fields lie in the left null space of `approxBilinearForm` for any indicator
`ind` whenever `Ψ x y = Ψ y x`. -/
theorem approxBilinearForm_const_left
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (hswap : ∀ x y, Ψ x y = Ψ y x) :
    approxBilinearForm Ωtilde ind Ψ (fun _ ↦ c) v = 0 := by
  simp [approxBilinearForm_def, nonlocalIntegrand_def, hswap]

/-- Constant vector fields lie in the right null space of `approxBilinearForm` for any indicator
`ind` and any kernel `Ψ`. -/
theorem approxBilinearForm_const_right
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (c : Fin n → ℝ) :
    approxBilinearForm Ωtilde ind Ψ u (fun _ ↦ c) = 0 := by
  simp [approxBilinearForm_def, nonlocalIntegrand_def]

/-- Nonnegativity of the quadratic form `approxBilinearForm Ωtilde ind Ψ u u` for a nonnegative
indicator `ind` and a symmetric positive semidefinite kernel `Ψ`. -/
theorem approxBilinearForm_self_nonneg
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (hind : ∀ x y, 0 ≤ ind x y)
    (hswap : ∀ x y, Ψ x y = Ψ y x)
    (hpsd : ∀ x y (w : Fin n → ℝ), 0 ≤ dotProduct w ((Ψ x y).mulVec w)) :
    0 ≤ approxBilinearForm Ωtilde ind Ψ u u := by
  rw [approxBilinearForm_def]
  refine integral_nonneg fun x ↦ integral_nonneg fun y ↦ ?_
  have hterm : nonlocalIntegrand Ψ u u x y =
      dotProduct (u x - u y) ((Ψ x y).mulVec (u x - u y)) := by
    simp only [nonlocalIntegrand_def, ← hswap x y, ← Matrix.mulVec_sub]
  rw [hterm]
  exact mul_nonneg (hind x y) (hpsd x y (u x - u y))

end BilinearForms

/-! ### Energy norm and Dirichlet volume-constraint splitting -/

section DirichletSplitting

variable {d n : ℕ}

/-- The squared nonlocal energy norm
`‖u‖_V^2 = A(u, u) + ∫_{Ωtilde} ∑ i, (u(x)_i)^2 dx`. -/
noncomputable def energyNormSq
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) : ℝ :=
  weakBilinearForm Ωtilde C u u + ∫ x in Ωtilde, ∑ i : Fin n, (u x i) ^ 2

lemma energyNormSq_def
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    energyNormSq Ωtilde C u =
      weakBilinearForm Ωtilde C u u + ∫ x in Ωtilde, ∑ i : Fin n, (u x i) ^ 2 := rfl

/-- The interior bilinear form `A_{ΩΩ}(u, v)` appearing in the Dirichlet volume-constraint
splitting. -/
noncomputable def dirichletDomainForm
    (Ω Ω_D : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) : ℝ :=
  (∫ x in Ω, ∫ y in Ω, nonlocalIntegrand C u v x y) +
    2 * ∫ x in Ω, ∫ y in Ω_D, dotProduct (v x) ((C x y).mulVec (u x))

lemma dirichletDomainForm_def
    (Ω Ω_D : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    dirichletDomainForm Ω Ω_D C u v =
      (∫ x in Ω, ∫ y in Ω, nonlocalIntegrand C u v x y) +
        2 * ∫ x in Ω, ∫ y in Ω_D, dotProduct (v x) ((C x y).mulVec (u x)) := rfl

/-- The boundary data bilinear form `A_{ΩΩ_D}(g, v)` appearing on the right-hand side of the
inhomogeneous nonlocal Dirichlet problem. -/
noncomputable def dirichletBoundaryForm
    (Ω Ω_D : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (g v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) : ℝ :=
  -2 * ∫ x in Ω, ∫ y in Ω_D, dotProduct (v x) ((C y x).mulVec (g y))

lemma dirichletBoundaryForm_def
    (Ω Ω_D : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (g v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    dirichletBoundaryForm Ω Ω_D C g v =
      -2 * ∫ x in Ω, ∫ y in Ω_D, dotProduct (v x) ((C y x).mulVec (g y)) := rfl

/-- The `L²(Ω, ℝ^n)` inner-product pairing `(f, v) = ∫_Ω f(x)ᵀ v(x) dx`. -/
noncomputable def l2Pairing
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) : ℝ :=
  ∫ x in Ω, dotProduct (f x) (v x)

lemma l2Pairing_def
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    l2Pairing Ω f v = ∫ x in Ω, dotProduct (f x) (v x) := rfl

/-- The nonlocal energy function space `V(Ωtilde, ℝ^n)` consisting of `L²(Ωtilde, ℝ^n)` vector
fields `u` (a.e. strongly measurable with integrable squared `L²` density on `Ωtilde`) having
integrable nonlocal energy integrand on `Ωtilde × Ωtilde`. -/
def nonlocalEnergySpace
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :=
  {u | AEStronglyMeasurable u (volume.restrict Ωtilde) ∧
    IntegrableOn (fun x ↦ ∑ i : Fin n, (u x i) ^ 2) Ωtilde volume ∧
    IntegrableOn (Function.uncurry (nonlocalIntegrand C u u)) (Ωtilde ×ˢ Ωtilde) volume}

lemma nonlocalEnergySpace_def
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ) :
    nonlocalEnergySpace Ωtilde C =
      {u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ |
        AEStronglyMeasurable u (volume.restrict Ωtilde) ∧
        IntegrableOn (fun x ↦ ∑ i : Fin n, (u x i) ^ 2) Ωtilde volume ∧
        IntegrableOn (Function.uncurry (nonlocalIntegrand C u u))
          (Ωtilde ×ˢ Ωtilde) volume} := rfl

@[simp, grind =]
lemma mem_nonlocalEnergySpace_iff
    (Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    u ∈ nonlocalEnergySpace Ωtilde C ↔
      AEStronglyMeasurable u (volume.restrict Ωtilde) ∧
        IntegrableOn (fun x ↦ ∑ i : Fin n, (u x i) ^ 2) Ωtilde volume ∧
        IntegrableOn (Function.uncurry (nonlocalIntegrand C u u))
          (Ωtilde ×ˢ Ωtilde) volume := Iff.rfl

/-- The constrained nonlocal energy space `V_c(Ωtilde, ℝ^n)` of fields in
`nonlocalEnergySpace Ωtilde C` that vanish on the Dirichlet interaction domain `Ω_D`. -/
def nonlocalConstrainedSpace
    (Ωtilde Ω_D : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :=
  {u ∈ nonlocalEnergySpace Ωtilde C | ∀ x ∈ Ω_D, u x = 0}

lemma nonlocalConstrainedSpace_def
    (Ωtilde Ω_D : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ) :
    nonlocalConstrainedSpace Ωtilde Ω_D C =
      {u ∈ nonlocalEnergySpace Ωtilde C | ∀ x ∈ Ω_D, u x = 0} := rfl

@[simp, grind =]
lemma mem_nonlocalConstrainedSpace_iff
    (Ωtilde Ω_D : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    u ∈ nonlocalConstrainedSpace Ωtilde Ω_D C ↔
      u ∈ nonlocalEnergySpace Ωtilde C ∧ ∀ x ∈ Ω_D, u x = 0 := Iff.rfl

/-- Weak solution predicate for the inhomogeneous nonlocal Dirichlet problem: `u` belongs to
`nonlocalEnergySpace Ωtilde C`, agrees with the volume constraint `g` on `Ω_D`, and satisfies
`weakBilinearForm Ωtilde C u v = l2Pairing Ω f v` for every `v` in
`nonlocalConstrainedSpace Ωtilde Ω_D C`. -/
def IsWeakNonlocalDirichletSol
    (Ω Ω_D Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (f g u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) : Prop :=
  u ∈ nonlocalEnergySpace Ωtilde C ∧
    (∀ x ∈ Ω_D, u x = g x) ∧
    ∀ v ∈ nonlocalConstrainedSpace Ωtilde Ω_D C,
      weakBilinearForm Ωtilde C u v = l2Pairing Ω f v

lemma isWeakNonlocalDirichletSol_iff
    (Ω Ω_D Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (f g u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    IsWeakNonlocalDirichletSol Ω Ω_D Ωtilde C f g u ↔
      u ∈ nonlocalEnergySpace Ωtilde C ∧
        (∀ x ∈ Ω_D, u x = g x) ∧
        ∀ v ∈ nonlocalConstrainedSpace Ωtilde Ω_D C,
          weakBilinearForm Ωtilde C u v = l2Pairing Ω f v := Iff.rfl

/-- Dirichlet volume-constraint splitting of the weak bilinear form: if `Ωtilde = Ω ∪ Ω_D` is a
disjoint measurable decomposition, `v = 0` on `Ω_D`, and `u = g` on `Ω_D`, then
`weakBilinearForm Ωtilde C u v` equals
`dirichletDomainForm Ω Ω_D C u v + dirichletBoundaryForm Ω Ω_D C g v`. -/
theorem weakBilinearForm_eq_dirichlet_split
    (Ω Ω_D Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u v g : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (hunion : Ωtilde = Ω ∪ Ω_D)
    (hdisj : Disjoint Ω Ω_D)
    (hΩ : MeasurableSet Ω)
    (hΩD : MeasurableSet Ω_D)
    (hv : ∀ x ∈ Ω_D, v x = 0)
    (hu : ∀ x ∈ Ω_D, u x = g x)
    (hint : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        nonlocalIntegrand C u v p.1 p.2)
      (Ωtilde ×ˢ Ωtilde) volume)
    (hint_dom : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        dotProduct (v p.1) ((C p.1 p.2).mulVec (u p.1)))
      (Ω ×ˢ Ω_D) volume)
    (hint_bdy : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        dotProduct (v p.1) ((C p.2 p.1).mulVec (g p.2)))
      (Ω ×ˢ Ω_D) volume) :
    weakBilinearForm Ωtilde C u v =
      dirichletDomainForm Ω Ω_D C u v + dirichletBoundaryForm Ω Ω_D C g v := by
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x y ↦ nonlocalIntegrand C u v x y
  have hΦ_prod : IntegrableOn (Function.uncurry Φ) ((Ω ∪ Ω_D) ×ˢ (Ω ∪ Ω_D)) volume := by
    rw [← hunion]
    exact hint
  have hprod_eq : ∀ s t : Set (EuclideanSpace ℝ (Fin d)),
      IntegrableOn (Function.uncurry Φ) (s ×ˢ t) volume →
      ∫ p in s ×ˢ t, Function.uncurry Φ p = ∫ x in s, ∫ y in t, Φ x y := by
    intro s t hst
    have hst' : IntegrableOn (Function.uncurry Φ) (s ×ˢ t) (volume.prod volume) := by
      simpa [Measure.volume_eq_prod] using hst
    simpa [Measure.volume_eq_prod] using setIntegral_prod (Function.uncurry Φ) hst'
  have hsub_OO : Ω ×ˢ Ω ⊆ (Ω ∪ Ω_D) ×ˢ (Ω ∪ Ω_D) :=
    Set.prod_mono Set.subset_union_left Set.subset_union_left
  have hsub_OD : Ω ×ˢ Ω_D ⊆ (Ω ∪ Ω_D) ×ˢ (Ω ∪ Ω_D) :=
    Set.prod_mono Set.subset_union_left Set.subset_union_right
  have hsub_DO : Ω_D ×ˢ Ω ⊆ (Ω ∪ Ω_D) ×ˢ (Ω ∪ Ω_D) :=
    Set.prod_mono Set.subset_union_right Set.subset_union_left
  have hsub_DD : Ω_D ×ˢ Ω_D ⊆ (Ω ∪ Ω_D) ×ˢ (Ω ∪ Ω_D) :=
    Set.prod_mono Set.subset_union_right Set.subset_union_right
  have hint_OO : IntegrableOn (Function.uncurry Φ) (Ω ×ˢ Ω) volume := hΦ_prod.mono_set hsub_OO
  have hint_OD : IntegrableOn (Function.uncurry Φ) (Ω ×ˢ Ω_D) volume := hΦ_prod.mono_set hsub_OD
  have hint_DO : IntegrableOn (Function.uncurry Φ) (Ω_D ×ˢ Ω) volume := hΦ_prod.mono_set hsub_DO
  have hint_DD : IntegrableOn (Function.uncurry Φ) (Ω_D ×ˢ Ω_D) volume := hΦ_prod.mono_set hsub_DD
  have hdecomp : (Ω ∪ Ω_D) ×ˢ (Ω ∪ Ω_D) =
      ((Ω ×ˢ Ω) ∪ (Ω ×ˢ Ω_D)) ∪ ((Ω_D ×ˢ Ω) ∪ (Ω_D ×ˢ Ω_D)) := by
    rw [Set.union_prod, Set.prod_union, Set.prod_union]
  have hdisj_OO_OD : Disjoint (Ω ×ˢ Ω) (Ω ×ˢ Ω_D) :=
    Set.disjoint_prod.mpr (Or.inr hdisj)
  have hdisj_DO_DD : Disjoint (Ω_D ×ˢ Ω) (Ω_D ×ˢ Ω_D) :=
    Set.disjoint_prod.mpr (Or.inr hdisj)
  have hdisj_LR : Disjoint ((Ω ×ˢ Ω) ∪ (Ω ×ˢ Ω_D)) ((Ω_D ×ˢ Ω) ∪ (Ω_D ×ˢ Ω_D)) := by
    rw [← Set.prod_union, ← Set.prod_union]
    exact Set.disjoint_prod.mpr (Or.inl hdisj)
  have hmeas_OD : MeasurableSet (Ω ×ˢ Ω_D) := hΩ.prod hΩD
  have hmeas_DO : MeasurableSet (Ω_D ×ˢ Ω) := hΩD.prod hΩ
  have hmeas_DD : MeasurableSet (Ω_D ×ˢ Ω_D) := hΩD.prod hΩD
  have hweak : weakBilinearForm Ωtilde C u v =
      (∫ x in Ω, ∫ y in Ω, Φ x y) +
      (∫ x in Ω, ∫ y in Ω_D, Φ x y) +
      (∫ x in Ω_D, ∫ y in Ω, Φ x y) +
      (∫ x in Ω_D, ∫ y in Ω_D, Φ x y) := by
    rw [weakBilinearForm_def, hunion, ← hprod_eq (Ω ∪ Ω_D) (Ω ∪ Ω_D) hΦ_prod, hdecomp,
      setIntegral_union hdisj_LR (hmeas_DO.union hmeas_DD) (hint_OO.union hint_OD)
        (hint_DO.union hint_DD),
      setIntegral_union hdisj_OO_OD hmeas_OD hint_OO hint_OD,
      setIntegral_union hdisj_DO_DD hmeas_DD hint_DO hint_DD,
      hprod_eq Ω Ω hint_OO, hprod_eq Ω Ω_D hint_OD,
      hprod_eq Ω_D Ω hint_DO, hprod_eq Ω_D Ω_D hint_DD]
    ring
  have hDD : ∫ x in Ω_D, ∫ y in Ω_D, Φ x y = 0 := by
    have hzero : ∀ x ∈ Ω_D, ∫ y in Ω_D, Φ x y = 0 := by
      intro x hx
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      simp [Φ, nonlocalIntegrand_def, hv x hx, hv y hy]
    exact setIntegral_eq_zero_of_forall_eq_zero hzero
  have hΦ_symm : ∀ x y, Φ y x = Φ x y := by
    intro x y
    simp only [Φ, nonlocalIntegrand_def, sub_dotProduct, dotProduct_sub]
    ring
  have hDO_eq_OD : ∫ x in Ω_D, ∫ y in Ω, Φ x y = ∫ x in Ω, ∫ y in Ω_D, Φ x y := by
    have hint_DO' : Integrable (Function.uncurry Φ)
        ((volume.restrict Ω_D).prod (volume.restrict Ω)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hint_DO
    rw [integral_integral_swap hint_DO']
    refine setIntegral_congr_fun hΩ fun x _ ↦ ?_
    refine setIntegral_congr_fun hΩD fun y _ ↦ hΦ_symm x y
  have hOD_split : ∫ x in Ω, ∫ y in Ω_D, Φ x y =
      (∫ x in Ω, ∫ y in Ω_D, dotProduct (v x) ((C x y).mulVec (u x))) -
        ∫ x in Ω, ∫ y in Ω_D, dotProduct (v x) ((C y x).mulVec (g y)) := by
    let f₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ dotProduct (v p.1) ((C p.1 p.2).mulVec (u p.1))
    let f₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ dotProduct (v p.1) ((C p.2 p.1).mulVec (g p.2))
    have hf₁ : IntegrableOn f₁ (Ω ×ˢ Ω_D) (volume.prod volume) := by
      simpa [Measure.volume_eq_prod] using hint_dom
    have hf₂ : IntegrableOn f₂ (Ω ×ˢ Ω_D) (volume.prod volume) := by
      simpa [Measure.volume_eq_prod] using hint_bdy
    have hcongr : ∫ p in Ω ×ˢ Ω_D, Function.uncurry Φ p =
        ∫ p in Ω ×ˢ Ω_D, (f₁ p - f₂ p) := by
      refine setIntegral_congr_fun hmeas_OD fun p hp ↦ ?_
      simp only [Function.uncurry, Φ, nonlocalIntegrand_def, f₁, f₂,
        hv p.2 hp.2, hu p.2 hp.2, sub_zero, dotProduct_sub]
    have hsub_int : ∫ p in Ω ×ˢ Ω_D, (f₁ p - f₂ p) =
        (∫ p in Ω ×ˢ Ω_D, f₁ p) - ∫ p in Ω ×ˢ Ω_D, f₂ p :=
      integral_sub hint_dom hint_bdy
    rw [← hprod_eq Ω Ω_D hint_OD, hcongr, hsub_int]
    have hp₁ : ∫ p in Ω ×ˢ Ω_D, f₁ p = ∫ x in Ω, ∫ y in Ω_D, f₁ (x, y) := by
      simpa [Measure.volume_eq_prod] using setIntegral_prod f₁ hf₁
    have hp₂ : ∫ p in Ω ×ˢ Ω_D, f₂ p = ∫ x in Ω, ∫ y in Ω_D, f₂ (x, y) := by
      simpa [Measure.volume_eq_prod] using setIntegral_prod f₂ hf₂
    rw [hp₁, hp₂]
  rw [hweak, hDD, hDO_eq_OD, hOD_split, dirichletDomainForm_def, dirichletBoundaryForm_def]
  ring

/-- Equivalent variational formulation of the inhomogeneous nonlocal Dirichlet problem using
`dirichletDomainForm` and `dirichletBoundaryForm`. -/
theorem weakBilinearForm_eq_l2Pairing_iff_dirichlet_split
    (Ω Ω_D Ωtilde : Set (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u v g f : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (hunion : Ωtilde = Ω ∪ Ω_D)
    (hdisj : Disjoint Ω Ω_D)
    (hΩ : MeasurableSet Ω)
    (hΩD : MeasurableSet Ω_D)
    (hv : ∀ x ∈ Ω_D, v x = 0)
    (hu : ∀ x ∈ Ω_D, u x = g x)
    (hint : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        nonlocalIntegrand C u v p.1 p.2)
      (Ωtilde ×ˢ Ωtilde) volume)
    (hint_dom : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        dotProduct (v p.1) ((C p.1 p.2).mulVec (u p.1)))
      (Ω ×ˢ Ω_D) volume)
    (hint_bdy : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        dotProduct (v p.1) ((C p.2 p.1).mulVec (g p.2)))
      (Ω ×ˢ Ω_D) volume) :
    weakBilinearForm Ωtilde C u v = l2Pairing Ω f v ↔
      dirichletDomainForm Ω Ω_D C u v =
        l2Pairing Ω f v - dirichletBoundaryForm Ω Ω_D C g v := by
  rw [weakBilinearForm_eq_dirichlet_split Ω Ω_D Ωtilde C u v g hunion hdisj hΩ hΩD hv hu
    hint hint_dom hint_bdy]
  exact eq_sub_iff_add_eq.symm

end DirichletSplitting

/-! ### Non-vacuity witness on the 2D benchmark domain -/

section ConcreteWitness

/-- The 2D open square `(0, 1/2)^2 ⊆ ℝ^2` used as the interior domain in the benchmark
Dirichlet setup. -/
def unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Ioo (0 : ℝ) (1 / 2)}

lemma unitSquareDomain_def :
    unitSquareDomain =
      {x : EuclideanSpace ℝ (Fin 2) |
        x 0 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Ioo (0 : ℝ) (1 / 2)} := rfl

/-- The compact 2D base domain `[-1/10, 6/10]^2 ⊆ ℝ^2` enclosing `unitSquareDomain` with
horizon `δ = 1/10`. -/
def benchmarkBaseDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-1 / 10 : ℝ) (6 / 10) ∧ x 1 ∈ Set.Icc (-1 / 10 : ℝ) (6 / 10)}

lemma benchmarkBaseDomain_def :
    benchmarkBaseDomain =
      {x : EuclideanSpace ℝ (Fin 2) |
        x 0 ∈ Set.Icc (-1 / 10 : ℝ) (6 / 10) ∧ x 1 ∈ Set.Icc (-1 / 10 : ℝ) (6 / 10)} := rfl

/-- Constant symmetric `1 × 1` matrix kernel `(x, y) ↦ [[1]]` on `ℝ^2 × ℝ^2`. -/
def constantScalarKernel :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ)

lemma constantScalarKernel_def (x y : EuclideanSpace ℝ (Fin 2)) :
    constantScalarKernel x y = Matrix.of fun _ _ ↦ (1 : ℝ) := rfl

/-- Concrete intended-domain non-vacuity witness: on `d = 2, n = 1` with the 2D benchmark
domains and the Euclidean interaction ball of radius `δ = 1/10`, `constantScalarKernel` satisfies
`HasWeakSingularity`, `approxBilinearForm` is symmetric for any indicator `ind`, and constant
fields lie in its left null space. -/
theorem benchmark_constantKernel_properties
    (ind : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
    (c : Fin 1 → ℝ) :
    unitSquareDomain ⊆ benchmarkBaseDomain ∧
      HasWeakSingularity constantScalarKernel
        (interactionBall (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) (1 / 10)) ∧
      approxBilinearForm benchmarkBaseDomain ind constantScalarKernel u v =
        approxBilinearForm benchmarkBaseDomain ind constantScalarKernel v u ∧
      approxBilinearForm benchmarkBaseDomain ind constantScalarKernel (fun _ ↦ c) v = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
      ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  · refine hasWeakSingularity_of_bounded constantScalarKernel
      (interactionBall (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) (1 / 10))
      (C := 1) (R := 1 / 10) (by norm_num) ?_ ?_
    · intro x y i j _
      simp [constantScalarKernel_def]
    · intro x y hy
      simpa [mem_interactionBall_iff, coe_normSeminorm] using hy
  · refine approxBilinearForm_symm benchmarkBaseDomain ind constantScalarKernel u v
      (fun _ _ ↦ rfl) (fun _ _ ↦ ?_)
    ext i j
    simp [constantScalarKernel_def]
  · exact approxBilinearForm_const_left benchmarkBaseDomain ind constantScalarKernel c v
      (fun _ _ ↦ rfl)

/-- Concrete non-vacuity witness of Dirichlet volume-constraint splitting on the 2D benchmark
domains `unitSquareDomain ⊆ benchmarkBaseDomain`. -/
theorem benchmark_dirichlet_split_witness :
    let Ω := unitSquareDomain
    let Ωtilde := benchmarkBaseDomain
    let Ω_D := benchmarkBaseDomain \ unitSquareDomain
    let u : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ :=
      unitSquareDomain.indicator (fun _ _ ↦ (1 : ℝ))
    let g : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun _ _ ↦ 0
    Ωtilde = Ω ∪ Ω_D ∧
      Disjoint Ω Ω_D ∧
      weakBilinearForm Ωtilde constantScalarKernel u u =
        dirichletDomainForm Ω Ω_D constantScalarKernel u u +
          dirichletBoundaryForm Ω Ω_D constantScalarKernel g u := by
  intro Ω Ωtilde Ω_D u g
  have hsub : Ω ⊆ Ωtilde := fun x hx ↦
    ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
      ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  have hΩ : MeasurableSet Ω :=
    (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 1).measurable)
  have hΩtilde : MeasurableSet Ωtilde :=
    (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 1).measurable)
  have hΩD : MeasurableSet Ω_D := hΩtilde.diff hΩ
  have hcomp : IsCompact Ωtilde := by
    let e := EuclideanSpace.equiv (Fin 2) ℝ
    have himg : Ωtilde =
        e.symm '' Set.pi Set.univ ![Set.Icc (-1 / 10 : ℝ) (6 / 10),
          Set.Icc (-1 / 10 : ℝ) (6 / 10)] := by
      ext y
      simp only [Ωtilde, benchmarkBaseDomain_def, Set.mem_image, Set.mem_univ_pi,
        Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_ofPred_eq]
      constructor
      · intro hy
        exact ⟨e y, hy, e.symm_apply_apply y⟩
      · rintro ⟨z, hz, rfl⟩
        simpa [e] using hz
    rw [himg]
    refine (isCompact_univ_pi fun i ↦ ?_).image e.symm.continuous
    fin_cases i <;> exact isCompact_Icc
  have hfin : volume Ωtilde ≠ ⊤ := hcomp.measure_lt_top.ne
  have hfin_prod : volume (Ωtilde ×ˢ Ωtilde) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hfin hfin
  have hfin_OD : volume (Ω ×ˢ Ω_D) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (Set.prod_mono hsub Set.sdiff_subset)) hfin_prod.lt_top).ne
  have hu_meas : Measurable u := measurable_const.indicator hΩ
  have hu0_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ u x 0) :=
    (measurable_pi_apply 0).comp hu_meas
  have hker_meas : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      nonlocalIntegrand constantScalarKernel u u p.1 p.2) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        nonlocalIntegrand constantScalarKernel u u p.1 p.2) =
        fun p ↦ (u p.1 0 - u p.2 0) * (u p.1 0 - u p.2 0) := by
      funext p
      simp [nonlocalIntegrand_def, dotProduct, Matrix.mulVec, constantScalarKernel_def]
    rw [heq]
    have hd : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        u p.1 0 - u p.2 0) :=
      (hu0_meas.comp measurable_fst).sub (hu0_meas.comp measurable_snd)
    exact hd.mul hd
  have hu_bound : ∀ x : EuclideanSpace ℝ (Fin 2), |u x 0| ≤ 1 := by
    intro x
    dsimp only [u]
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx]
      norm_num
    · rw [Set.indicator_of_notMem hx]
      simp
  have hint : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        nonlocalIntegrand constantScalarKernel u u p.1 p.2)
      (Ωtilde ×ˢ Ωtilde) volume := by
    refine Integrable.mono' (g := fun _ ↦ (4 : ℝ)) (integrableOn_const hfin_prod)
      hker_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    have hval : nonlocalIntegrand constantScalarKernel u u p.1 p.2 =
        (u p.1 0 - u p.2 0) * (u p.1 0 - u p.2 0) := by
      simp [nonlocalIntegrand_def, dotProduct, Matrix.mulVec, constantScalarKernel_def]
    rw [hval, Real.norm_eq_abs, abs_mul]
    have hd : |u p.1 0 - u p.2 0| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (hu_bound p.1) (hu_bound p.2)).trans_eq (by norm_num))
    nlinarith [abs_nonneg (u p.1 0 - u p.2 0)]
  have hint_dom : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        dotProduct (u p.1) ((constantScalarKernel p.1 p.2).mulVec (u p.1)))
      (Ω ×ˢ Ω_D) volume := by
    have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        dotProduct (u p.1) ((constantScalarKernel p.1 p.2).mulVec (u p.1))) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          dotProduct (u p.1) ((constantScalarKernel p.1 p.2).mulVec (u p.1))) =
          fun p ↦ u p.1 0 * u p.1 0 := by
        funext p; simp [dotProduct, Matrix.mulVec, constantScalarKernel_def]
      rw [heq]
      exact (hu0_meas.comp measurable_fst).mul (hu0_meas.comp measurable_fst)
    refine Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrableOn_const hfin_OD)
      hmeas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    have hval : dotProduct (u p.1) ((constantScalarKernel p.1 p.2).mulVec (u p.1)) =
        u p.1 0 * u p.1 0 := by
      simp [dotProduct, Matrix.mulVec, constantScalarKernel_def]
    rw [hval, Real.norm_eq_abs, abs_mul]
    nlinarith [hu_bound p.1, abs_nonneg (u p.1 0)]
  have hint_bdy : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        dotProduct (u p.1) ((constantScalarKernel p.2 p.1).mulVec (g p.2)))
      (Ω ×ˢ Ω_D) volume := by
    have h0 : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        dotProduct (u p.1) ((constantScalarKernel p.2 p.1).mulVec (g p.2))) = fun _ ↦ 0 := by
      funext p
      change dotProduct (u p.1) ((constantScalarKernel p.2 p.1).mulVec 0) = 0
      simp
    rw [h0]
    exact integrableOn_zero
  refine ⟨(Set.union_sdiff_cancel hsub).symm, disjoint_sdiff_self_right, ?_⟩
  exact weakBilinearForm_eq_dirichlet_split Ω Ω_D Ωtilde constantScalarKernel u u g
    (Set.union_sdiff_cancel hsub).symm disjoint_sdiff_self_right hΩ hΩD
    (fun x hx ↦ Set.indicator_of_notMem hx.2 _)
    (fun x hx ↦ Set.indicator_of_notMem hx.2 _)
    hint hint_dom hint_bdy

private lemma isCompact_benchmarkBaseDomain : IsCompact benchmarkBaseDomain := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  have himg : benchmarkBaseDomain =
      e.symm '' Set.pi Set.univ ![Set.Icc (-1 / 10 : ℝ) (6 / 10),
        Set.Icc (-1 / 10 : ℝ) (6 / 10)] := by
    ext y
    simp only [benchmarkBaseDomain_def, Set.mem_image, Set.mem_univ_pi,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_ofPred_eq]
    constructor
    · intro hy
      exact ⟨e y, hy, e.symm_apply_apply y⟩
    · rintro ⟨z, hz, rfl⟩
      simpa [e] using hz
  rw [himg]
  refine (isCompact_univ_pi fun i ↦ ?_).image e.symm.continuous
  fin_cases i <;> exact isCompact_Icc

/-- Concrete non-vacuity witness for `IsWeakNonlocalDirichletSol`: on the 2D benchmark domains
with `constantScalarKernel`, the nonzero constant field `u = g = 1` is a weak solution for
`f = 0`, and the nonzero interior indicator `𝟙_Ω` belongs to `nonlocalConstrainedSpace`. -/
theorem benchmark_isWeakNonlocalDirichletSol_witness :
    let Ω := unitSquareDomain
    let Ωtilde := benchmarkBaseDomain
    let Ω_D := benchmarkBaseDomain \ unitSquareDomain
    let u : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun _ _ ↦ (1 : ℝ)
    let f : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun _ _ ↦ 0
    let v₀ : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ :=
      unitSquareDomain.indicator (fun _ _ ↦ (1 : ℝ))
    u ≠ 0 ∧
      v₀ ≠ 0 ∧
      v₀ ∈ nonlocalConstrainedSpace Ωtilde Ω_D constantScalarKernel ∧
      IsWeakNonlocalDirichletSol Ω Ω_D Ωtilde constantScalarKernel f u u := by
  intro Ω Ωtilde Ω_D u f v₀
  have hΩ : MeasurableSet Ω :=
    (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 1).measurable)
  have hfin : volume Ωtilde ≠ ⊤ := isCompact_benchmarkBaseDomain.measure_lt_top.ne
  have hfin_prod : volume (Ωtilde ×ˢ Ωtilde) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hfin hfin
  have hu_ne : u ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [u] at h0
  have hv₀_ne : v₀ ≠ 0 := by
    intro h
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 4 : ℝ))
    have hx₀ : x₀ ∈ unitSquareDomain := by
      change (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2)
      constructor <;> constructor <;> norm_num
    have h0 := congrFun (congrFun h x₀) 0
    have h1 : v₀ x₀ 0 = 1 := by
      simp [v₀, Set.indicator_of_mem hx₀]
    rw [h1] at h0
    norm_num at h0
  have hv₀_meas : Measurable v₀ := measurable_const.indicator hΩ
  have hv₀0_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ v₀ x 0) :=
    (measurable_pi_apply 0).comp hv₀_meas
  have hv₀_bound : ∀ x : EuclideanSpace ℝ (Fin 2), |v₀ x 0| ≤ 1 := by
    intro x
    dsimp only [v₀]
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx]
      norm_num
    · rw [Set.indicator_of_notMem hx]
      simp
  have hv₀_l2 : IntegrableOn (fun x ↦ ∑ i : Fin 1, (v₀ x i) ^ 2) Ωtilde volume := by
    have heq : (fun x ↦ ∑ i : Fin 1, (v₀ x i) ^ 2) = fun x ↦ (v₀ x 0) ^ 2 := by
      funext x
      simp
    rw [heq]
    refine Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrableOn_const hfin)
      (hv₀0_meas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    nlinarith [hv₀_bound x, abs_nonneg (v₀ x 0)]
  have hv₀_ker : IntegrableOn
      (Function.uncurry (nonlocalIntegrand constantScalarKernel v₀ v₀))
      (Ωtilde ×ˢ Ωtilde) volume := by
    have heq : Function.uncurry (nonlocalIntegrand constantScalarKernel v₀ v₀) =
        fun p ↦ (v₀ p.1 0 - v₀ p.2 0) * (v₀ p.1 0 - v₀ p.2 0) := by
      funext p
      simp [Function.uncurry, nonlocalIntegrand_def, dotProduct, Matrix.mulVec,
        constantScalarKernel_def]
    rw [heq]
    have hd_meas : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        v₀ p.1 0 - v₀ p.2 0) :=
      (hv₀0_meas.comp measurable_fst).sub (hv₀0_meas.comp measurable_snd)
    refine Integrable.mono' (g := fun _ ↦ (4 : ℝ)) (integrableOn_const hfin_prod)
      (hd_meas.mul hd_meas).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hd : |v₀ p.1 0 - v₀ p.2 0| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (hv₀_bound p.1) (hv₀_bound p.2)).trans_eq (by norm_num))
    nlinarith [abs_nonneg (v₀ p.1 0 - v₀ p.2 0)]
  have hv₀_mem : v₀ ∈ nonlocalConstrainedSpace Ωtilde Ω_D constantScalarKernel :=
    ⟨⟨hv₀_meas.aestronglyMeasurable, hv₀_l2, hv₀_ker⟩, fun x hx ↦ Set.indicator_of_notMem hx.2 _⟩
  have hu_l2 : IntegrableOn (fun x ↦ ∑ i : Fin 1, (u x i) ^ 2) Ωtilde volume := by
    have heq : (fun x ↦ ∑ i : Fin 1, (u x i) ^ 2) = fun _ ↦ (1 : ℝ) := by
      funext x
      simp [u]
    rw [heq]
    exact integrableOn_const hfin
  have hu_ker : IntegrableOn
      (Function.uncurry (nonlocalIntegrand constantScalarKernel u u))
      (Ωtilde ×ˢ Ωtilde) volume := by
    have heq : Function.uncurry (nonlocalIntegrand constantScalarKernel u u) = fun _ ↦ 0 := by
      funext p
      simp [Function.uncurry, nonlocalIntegrand_def, constantScalarKernel_def, u]
    rw [heq]
    exact integrableOn_zero
  refine ⟨hu_ne, hv₀_ne, hv₀_mem, ⟨aestronglyMeasurable_const, hu_l2, hu_ker⟩, fun _ _ ↦ rfl, ?_⟩
  intro v _
  have hA : weakBilinearForm Ωtilde constantScalarKernel u v = 0 := by
    simp [weakBilinearForm_def, nonlocalIntegrand_def, constantScalarKernel_def, u]
  have hf : l2Pairing Ω f v = 0 := by
    simp [l2Pairing_def, f, dotProduct]
  rw [hA, hf]

end ConcreteWitness

end Papers.arxiv_2207_03921
