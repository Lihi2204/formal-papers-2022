module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Maciel, Inocencio Ortiz, Christian E.
   Schaerer, "A Herglotz-based integrator for nonholonomic mechanical systems",
   arXiv:2210.07388 (arXiv:2210.07388v1), https://arxiv.org/abs/2210.07388. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ContactIntegrator

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Product Discretization and Constrained Discrete Herglotz Integrators

Product discretization, constrained discrete generalized Euler–Lagrange variational principles,
and coordinate bridges for Maciel–Ortiz–Schaerer (`arXiv:2210.07388v1`, Section 2 and
Sections 3.2–3.3):
1. Product discretization `contactProductDiscretize` ($\Psi = \Psi_1 \otimes \Psi_2$), induced
   discrete contact Lagrangians `inducedDiscreteContactLagrangian`, left-point and midpoint spatial
   and action discretizations (`leftPointDiscretization`, `midpointDiscretization`,
   `leftPointActionDiscretization`, `midpointActionDiscretization`), linear velocity constraint
   discretization `discreteLinearConstraintSet`, and unconditional diagonal compatibility.
2. Constrained (nonholonomic) discrete Herglotz generalized Euler–Lagrange equations
   `IsConstrainedDiscreteHerglotzEL` (`\eqref{constrained-discrete-GEL-eq}`), local and terminal
   constrained discrete Herglotz variational principles
   (`isConstrainedDiscreteHerglotzLocalStationary_iff`,
   `isConstrainedDiscreteHerglotzStationary_iff`), and coordinate characterizations for both
   general affine velocity constraints ($A(q)\dot{q} + b(q) = 0$) and homogeneous linear velocity
   constraints ($A(q)\dot{q} = 0$), including first-order ($z_j$-only) discretizations.

## Main declarations
- Product & constraint discretization: `contactProductDiscretize`,
  `inducedDiscreteContactLagrangian`, `leftPointDiscretization`, `midpointDiscretization`,
  `leftPointActionDiscretization`, `midpointActionDiscretization`,
  `discreteHerglotzD4_induced_leftPointAction`, `discreteLinearConstraintSet`,
  `mem_discreteConstraintSet_leftPoint_diag`, `mem_discreteConstraintSet_midpoint_diag`.
- Constrained discrete Herglotz principle & coordinate bridges:
  `IsConstrainedDiscreteHerglotzEL`, `isConstrainedDiscreteHerglotzLocalStationary_iff`,
  `isConstrainedDiscreteHerglotzStationary_iff`, `isNonholonomicForcedDiscreteEL_iff_coord`,
  `isStationary_nonholonomicForcedDiscreteLA_iff_coord`,
  `isNonholonomicForcedDiscreteEL_linear_iff_coord`,
  `isStationary_nonholonomicForcedDiscreteLA_linear_iff_coord`,
  `isConstrainedDiscreteHerglotzEL_iff_coord`,
  `isConstrainedDiscreteHerglotzLocalStationary_iff_coord`,
  `isConstrainedDiscreteHerglotzStationary_iff_coord`,
  `isConstrainedDiscreteHerglotzEL_linear_iff_coord`,
  `isConstrainedDiscreteHerglotzLocalStationary_linear_iff_coord`,
  `isConstrainedDiscreteHerglotzStationary_linear_iff_coord`,
  `isConstrainedDiscreteHerglotzEL_of_indep_sndAction`,
  `isConstrainedDiscreteHerglotzEL_of_indep_sndAction_iff_coord`,
  `isConstrainedDiscreteHerglotzStationary_of_indep_sndAction_iff_coord`,
  `isConstrainedDiscreteHerglotzStationary_of_indep_sndAction_linear_iff_coord`,
  `isConstrainedDiscreteHerglotzEL_induced_leftPointAction_iff`.

## Source correspondence
- `Article-NonHolonomic_corrected_ARXIV.tex` (`arXiv:2210.07388v1`):
  Section 2 (`\eqref{Discrete-Const-Forced-EL}`), Section 3.2 (`\eqref{eq:discrete-action}`,
  `\eqref{Discrete-Gen-EL}`, Remark 3.1), and Section 3.3 ($\Psi = \Psi_1 \otimes \Psi_2$,
  diagonal compatibility $(q, q) \in \Delta_d$, and `\eqref{constrained-discrete-GEL-eq}`).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2210_07388

open Filter VariationalIntegrator
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

/-! ### Shared Coordinate Derivative Helpers -/

private lemma fderiv_pi_single_eq_deriv_update' {n : ℕ} {f : (Fin n → ℝ) → ℝ} {q : Fin n → ℝ}
    (i : Fin n) (hf : DifferentiableAt ℝ f q) :
    fderiv ℝ f q (Pi.single i 1) = deriv (fun x ↦ f (Function.update q i x)) (q i) := by
  have hupd : HasDerivAt (fun x : ℝ ↦ Function.update q i x) (Pi.single i 1) (q i) := by
    have heq : (fun x : ℝ ↦ Function.update q i x) =
        fun x : ℝ ↦ q + (x - q i) • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
      funext x; ext k; by_cases hk : k = i <;> simp [Function.update, hk]
    rw [heq]; simpa using (((hasDerivAt_id (q i)).sub_const (q i)).smul_const
      (Pi.single i (1 : ℝ) : Fin n → ℝ)).const_add q
  have hf' : HasFDerivAt f (fderiv ℝ f q) (Function.update q i (q i)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (q i) hupd).deriv.symm

private lemma twoPoint_D1_single {n : ℕ} {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {q₀ q₁ : Fin n → ℝ} (i : Fin n) (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁)) :
    fderiv ℝ (fun x ↦ Ld x q₁) q₀ (Pi.single i 1) =
      deriv (fun x ↦ Ld (Function.update q₀ i x) q₁) (q₀ i) :=
  fderiv_pi_single_eq_deriv_update' i (hLd.comp (f := fun x : Fin n → ℝ ↦ (x, q₁)) q₀
    (differentiableAt_id.prodMk (differentiableAt_const q₁)))

private lemma twoPoint_D2_single {n : ℕ} {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {q₀ q₁ : Fin n → ℝ} (i : Fin n) (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁)) :
    fderiv ℝ (fun y ↦ Ld q₀ y) q₁ (Pi.single i 1) =
      deriv (fun y ↦ Ld q₀ (Function.update q₁ i y)) (q₁ i) :=
  fderiv_pi_single_eq_deriv_update' i (hLd.comp (f := fun y : Fin n → ℝ ↦ (q₀, y)) q₁
    ((differentiableAt_const q₀).prodMk differentiableAt_id))

private lemma transpose_mulVec_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : Fin m → ℝ) (i : Fin n) : Aᵀ.mulVec lam i = ∑ r : Fin m, lam r * A r i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm (A r i) (lam r)

/-! ### 1. Product Discretization and Compatible Constraint Discretization -/

section ProductDiscretization

/-- Product discretization map $\Psi = \Psi_1 \otimes \Psi_2$ mapping `(q, q', z, z')` to
`(Ψ₁ q q', Ψ₂ z z')`. -/
def contactProductDiscretize {Q V Z W : Type*} (Ψ₁ : Q → Q → V) (Ψ₂ : Z → Z → W)
    (q q' : Q) (z z' : Z) : V × W := (Ψ₁ q q', Ψ₂ z z')
lemma contactProductDiscretize_def {Q V Z W : Type*} (Ψ₁ : Q → Q → V) (Ψ₂ : Z → Z → W)
    (q q' : Q) (z z' : Z) :
    contactProductDiscretize Ψ₁ Ψ₂ q q' z z' = (Ψ₁ q q', Ψ₂ z z') := rfl
@[simp, grind =] lemma contactProductDiscretize_fst {Q V Z W : Type*} (Ψ₁ : Q → Q → V)
    (Ψ₂ : Z → Z → W) (q q' : Q) (z z' : Z) :
    (contactProductDiscretize Ψ₁ Ψ₂ q q' z z').1 = Ψ₁ q q' := rfl
@[simp, grind =] lemma contactProductDiscretize_snd {Q V Z W : Type*} (Ψ₁ : Q → Q → V)
    (Ψ₂ : Z → Z → W) (q q' : Q) (z z' : Z) :
    (contactProductDiscretize Ψ₁ Ψ₂ q q' z z').2 = Ψ₂ z z' := rfl

/-- Induced discrete contact Lagrangian $L_d = L_c \circ (\Psi_1 \otimes \Psi_2)$. -/
def inducedDiscreteContactLagrangian {Q V Z W : Type*} (Lc : V × W → ℝ)
    (Ψ₁ : Q → Q → V) (Ψ₂ : Z → Z → W) (q₀ q₁ : Q) (z₀ z₁ : Z) : ℝ :=
  Lc (contactProductDiscretize Ψ₁ Ψ₂ q₀ q₁ z₀ z₁)
lemma inducedDiscreteContactLagrangian_def {Q V Z W : Type*} (Lc : V × W → ℝ)
    (Ψ₁ : Q → Q → V) (Ψ₂ : Z → Z → W) (q₀ q₁ : Q) (z₀ z₁ : Z) :
    inducedDiscreteContactLagrangian Lc Ψ₁ Ψ₂ q₀ q₁ z₀ z₁ =
      Lc (contactProductDiscretize Ψ₁ Ψ₂ q₀ q₁ z₀ z₁) := rfl
@[simp, grind =] lemma inducedDiscreteContactLagrangian_apply {Q V Z W : Type*} (Lc : V × W → ℝ)
    (Ψ₁ : Q → Q → V) (Ψ₂ : Z → Z → W) (q₀ q₁ : Q) (z₀ z₁ : Z) :
    inducedDiscreteContactLagrangian Lc Ψ₁ Ψ₂ q₀ q₁ z₀ z₁ = Lc (Ψ₁ q₀ q₁, Ψ₂ z₀ z₁) := rfl

/-- Left-point spatial discretization `(q₀, q₁) ↦ (q₀, h⁻¹ • (q₁ - q₀))` on a real module. -/
noncomputable def leftPointDiscretization {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (q₀ q₁ : E) : E × E := (q₀, h⁻¹ • (q₁ - q₀))
lemma leftPointDiscretization_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (q₀ q₁ : E) : leftPointDiscretization h q₀ q₁ = (q₀, h⁻¹ • (q₁ - q₀)) := rfl
@[simp, grind =] lemma leftPointDiscretization_fst {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (q₀ q₁ : E) : (leftPointDiscretization h q₀ q₁).1 = q₀ := rfl
@[simp, grind =] lemma leftPointDiscretization_snd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (q₀ q₁ : E) : (leftPointDiscretization h q₀ q₁).2 = h⁻¹ • (q₁ - q₀) := rfl
@[simp, grind =] lemma leftPointDiscretization_diag {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (q : E) : leftPointDiscretization h q q = (q, 0) := by
  simp [leftPointDiscretization_def]

/-- Midpoint spatial discretization `(q₀, q₁) ↦ ((2 : ℝ)⁻¹ • (q₀ + q₁), h⁻¹ • (q₁ - q₀))`. -/
noncomputable def midpointDiscretization {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (q₀ q₁ : E) : E × E := ((2 : ℝ)⁻¹ • (q₀ + q₁), h⁻¹ • (q₁ - q₀))
lemma midpointDiscretization_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (q₀ q₁ : E) :
    midpointDiscretization h q₀ q₁ = ((2 : ℝ)⁻¹ • (q₀ + q₁), h⁻¹ • (q₁ - q₀)) := rfl
@[simp, grind =] lemma midpointDiscretization_fst {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (q₀ q₁ : E) : (midpointDiscretization h q₀ q₁).1 = (2 : ℝ)⁻¹ • (q₀ + q₁) := rfl
@[simp, grind =] lemma midpointDiscretization_snd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (q₀ q₁ : E) : (midpointDiscretization h q₀ q₁).2 = h⁻¹ • (q₁ - q₀) := rfl
@[simp, grind =] lemma midpointDiscretization_diag {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (q : E) : midpointDiscretization h q q = (q, 0) := by
  ext
  · simp [midpointDiscretization_def, ← two_smul ℝ q, smul_smul]
  · simp [midpointDiscretization_def]

/-- First-order (`z₀`-only) action discretization `(z₀, z₁) ↦ z₀`. -/
def leftPointActionDiscretization : ℝ → ℝ → ℝ := fun z₀ _ ↦ z₀
lemma leftPointActionDiscretization_def (z₀ z₁ : ℝ) :
    leftPointActionDiscretization z₀ z₁ = z₀ := rfl
@[simp, grind =] lemma leftPointActionDiscretization_apply (z₀ z₁ : ℝ) :
    leftPointActionDiscretization z₀ z₁ = z₀ := rfl

/-- Second-order (midpoint) action discretization `(z₀, z₁) ↦ (z₀ + z₁) / 2`. -/
noncomputable def midpointActionDiscretization (z₀ z₁ : ℝ) : ℝ := (z₀ + z₁) / 2
lemma midpointActionDiscretization_def (z₀ z₁ : ℝ) :
    midpointActionDiscretization z₀ z₁ = (z₀ + z₁) / 2 := rfl
@[simp, grind =] lemma midpointActionDiscretization_apply (z₀ z₁ : ℝ) :
    midpointActionDiscretization z₀ z₁ = (z₀ + z₁) / 2 := rfl

/-- For any discrete Lagrangian induced by `leftPointActionDiscretization`, `discreteHerglotzD4`
vanishes identically. -/
@[simp, grind =] theorem discreteHerglotzD4_induced_leftPointAction {E V : Type*}
    (Lc : V × ℝ → ℝ) (Ψ₁ : E → E → V) (q₀ q₁ : E) (z₀ z₁ : ℝ) :
    discreteHerglotzD4
      (inducedDiscreteContactLagrangian Lc Ψ₁ leftPointActionDiscretization)
      q₀ q₁ z₀ z₁ = 0 := by
  simp [discreteHerglotzD4_def]

end ProductDiscretization

section LinearConstraintCompatibility

/-- Linear velocity constraint discretization set `discreteConstraintSet A 0 Ψ₁` on `Fin n → ℝ`. -/
def discreteLinearConstraintSet {m n : ℕ} (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  discreteConstraintSet A 0 Ψ₁
lemma discreteLinearConstraintSet_def {m n : ℕ} (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)) :
    discreteLinearConstraintSet A Ψ₁ = discreteConstraintSet A 0 Ψ₁ := rfl
@[simp, grind =] lemma mem_discreteLinearConstraintSet_iff {m n : ℕ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {p : (Fin n → ℝ) × (Fin n → ℝ)} :
    p ∈ discreteLinearConstraintSet A Ψ₁ ↔
      (A (Ψ₁ p.1 p.2).1).mulVec (Ψ₁ p.1 p.2).2 = 0 := by
  simp [discreteLinearConstraintSet_def, mem_discreteConstraintSet_iff, discreteConstraintMap_def]

/-- Coordinate form of `discreteLinearConstraintSet` membership. -/
theorem mem_discreteLinearConstraintSet_coord_iff {m n : ℕ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {p : (Fin n → ℝ) × (Fin n → ℝ)} :
    p ∈ discreteLinearConstraintSet A Ψ₁ ↔
      ∀ r : Fin m, ∑ i : Fin n, A (Ψ₁ p.1 p.2).1 r i * (Ψ₁ p.1 p.2).2 i = 0 := by
  simp [mem_discreteLinearConstraintSet_iff, funext_iff, Matrix.mulVec, dotProduct]

/-- Unconditional diagonal compatibility for `leftPointDiscretization`: `(q, q)` always lies in
`discreteConstraintSet A 0 (leftPointDiscretization h)`. -/
theorem mem_discreteConstraintSet_leftPoint_diag {m n : ℕ}
    (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) (h : ℝ) (q : Fin n → ℝ) :
    (q, q) ∈ discreteConstraintSet A 0 (leftPointDiscretization h) :=
  mem_discreteConstraintSet_diag A 0 (leftPointDiscretization h) q
    (by simp [leftPointDiscretization_diag]) rfl

/-- Unconditional diagonal compatibility for `midpointDiscretization`: `(q, q)` always lies in
`discreteConstraintSet A 0 (midpointDiscretization h)`. -/
theorem mem_discreteConstraintSet_midpoint_diag {m n : ℕ}
    (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) (h : ℝ) (q : Fin n → ℝ) :
    (q, q) ∈ discreteConstraintSet A 0 (midpointDiscretization h) :=
  mem_discreteConstraintSet_diag A 0 (midpointDiscretization h) q
    (by simp [midpointDiscretization_diag]) rfl

end LinearConstraintCompatibility

/-! ### 2. Coordinate Bridges for Affine and Linear Nonholonomic Integrators -/

section CoordinateBridges

private lemma linearConstraint_feas_iff {m n N : ℕ}
    (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ))
    (q : Fin (N + 1) → Fin n → ℝ) :
    (∀ j : Fin N, (q j.castSucc, q j.succ) ∈ discreteLinearConstraintSet A Ψ₁) ↔
      (∀ j : Fin N, discreteConstraintMap A 0 Ψ₁ (q j.castSucc) (q j.succ) = 0) :=
  forall_congr' fun j ↦ by simp [mem_discreteLinearConstraintSet_iff, discreteConstraintMap_def]

/-- Coordinate characterization of `IsNonholonomicForcedDiscreteEL` for general affine velocity
constraints $A(q)\dot{q} + b(q) = 0$. -/
theorem isNonholonomicForcedDiscreteEL_iff_coord {m n N : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {FdMinus FdPlus : (Fin n → ℝ) → (Fin n → ℝ) → StrongDual ℝ (Fin n → ℝ)}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {b : (Fin n → ℝ) → (Fin m → ℝ)}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {q : Fin (N + 1) → Fin n → ℝ}
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    IsNonholonomicForcedDiscreteEL Ld FdMinus FdPlus A b Ψ₁ q ↔
      (∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
        ∀ (j : Fin N) (hj : j.1 + 1 < N), ∃ lam : Fin m → ℝ, ∀ i : Fin n,
          deriv (fun y ↦ Ld (q j.castSucc) (Function.update (q j.succ) i y)) (q j.succ i) +
            deriv (fun x ↦ Ld (Function.update (q j.succ) i x) (q ⟨j.1 + 2, by omega⟩))
              (q j.succ i) +
            FdPlus (q j.castSucc) (q j.succ) (Pi.single i 1) +
            FdMinus (q j.succ) (q ⟨j.1 + 2, by omega⟩) (Pi.single i 1) =
              ∑ r : Fin m, lam r * A (q j.succ) r i := by
  rw [isNonholonomicForcedDiscreteEL_iff]
  refine and_congr Iff.rfl
    (forall₂_congr fun j hj ↦ exists_congr fun lam ↦ forall_congr' fun i ↦ ?_)
  have hD2 := twoPoint_D2_single i (hLd j)
  have hD1 := twoPoint_D1_single i (hLd ⟨j.1 + 1, hj⟩)
  rw [(Fin.ext rfl : (⟨j.1 + 1, hj⟩ : Fin N).castSucc = j.succ),
    (Fin.ext rfl : (⟨j.1 + 1, hj⟩ : Fin N).succ = ⟨j.1 + 2, by omega⟩)] at hD1
  simp only [add_apply, hD1, hD2, transpose_mulVec_eq_sum]

/-- Direct bridge from the forced nonholonomic discrete Lagrange–d'Alembert variational principle
(`isStationary_nonholonomicForcedDiscreteLA_iff`) to coordinate equations for general affine
constraints. -/
theorem isStationary_nonholonomicForcedDiscreteLA_iff_coord {m n N : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {FdMinus FdPlus : (Fin n → ℝ) → (Fin n → ℝ) → StrongDual ℝ (Fin n → ℝ)}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {b : (Fin n → ℝ) → (Fin m → ℝ)}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {q : Fin (N + 1) → Fin n → ℝ}
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    ((∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
      ∀ δq : Fin (N + 1) → Fin n → ℝ, IsAdmissibleVariation A q δq →
        HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i))
          (-(∑ j : Fin N, (FdMinus (q j.castSucc) (q j.succ) (δq j.castSucc) +
            FdPlus (q j.castSucc) (q j.succ) (δq j.succ)))) 0) ↔
      (∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
        ∀ (j : Fin N) (hj : j.1 + 1 < N), ∃ lam : Fin m → ℝ, ∀ i : Fin n,
          deriv (fun y ↦ Ld (q j.castSucc) (Function.update (q j.succ) i y)) (q j.succ i) +
            deriv (fun x ↦ Ld (Function.update (q j.succ) i x) (q ⟨j.1 + 2, by omega⟩))
              (q j.succ i) +
            FdPlus (q j.castSucc) (q j.succ) (Pi.single i 1) +
            FdMinus (q j.succ) (q ⟨j.1 + 2, by omega⟩) (Pi.single i 1) =
              ∑ r : Fin m, lam r * A (q j.succ) r i :=
  (isStationary_nonholonomicForcedDiscreteLA_iff hLd).trans
    (isNonholonomicForcedDiscreteEL_iff_coord hLd)

/-- Coordinate characterization of `IsNonholonomicForcedDiscreteEL` in the homogeneous linear
constraint (`b = 0`) case. -/
theorem isNonholonomicForcedDiscreteEL_linear_iff_coord {m n N : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {FdMinus FdPlus : (Fin n → ℝ) → (Fin n → ℝ) → StrongDual ℝ (Fin n → ℝ)}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {q : Fin (N + 1) → Fin n → ℝ}
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    IsNonholonomicForcedDiscreteEL Ld FdMinus FdPlus A 0 Ψ₁ q ↔
      (∀ j : Fin N, (q j.castSucc, q j.succ) ∈ discreteLinearConstraintSet A Ψ₁) ∧
        ∀ (j : Fin N) (hj : j.1 + 1 < N), ∃ lam : Fin m → ℝ, ∀ i : Fin n,
          deriv (fun y ↦ Ld (q j.castSucc) (Function.update (q j.succ) i y)) (q j.succ i) +
            deriv (fun x ↦ Ld (Function.update (q j.succ) i x) (q ⟨j.1 + 2, by omega⟩))
              (q j.succ i) +
            FdPlus (q j.castSucc) (q j.succ) (Pi.single i 1) +
            FdMinus (q j.succ) (q ⟨j.1 + 2, by omega⟩) (Pi.single i 1) =
              ∑ r : Fin m, lam r * A (q j.succ) r i :=
  (isNonholonomicForcedDiscreteEL_iff_coord hLd).trans
    (and_congr_left fun _ ↦ (linearConstraint_feas_iff A Ψ₁ q).symm)

/-- Direct bridge from the forced nonholonomic discrete Lagrange–d'Alembert variational principle
to coordinate equations in the homogeneous linear (`b = 0`) case. -/
theorem isStationary_nonholonomicForcedDiscreteLA_linear_iff_coord {m n N : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {FdMinus FdPlus : (Fin n → ℝ) → (Fin n → ℝ) → StrongDual ℝ (Fin n → ℝ)}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {q : Fin (N + 1) → Fin n → ℝ}
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    ((∀ j : Fin N, (q j.castSucc, q j.succ) ∈ discreteLinearConstraintSet A Ψ₁) ∧
      ∀ δq : Fin (N + 1) → Fin n → ℝ, IsAdmissibleVariation A q δq →
        HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i))
          (-(∑ j : Fin N, (FdMinus (q j.castSucc) (q j.succ) (δq j.castSucc) +
            FdPlus (q j.castSucc) (q j.succ) (δq j.succ)))) 0) ↔
      (∀ j : Fin N, (q j.castSucc, q j.succ) ∈ discreteLinearConstraintSet A Ψ₁) ∧
        ∀ (j : Fin N) (hj : j.1 + 1 < N), ∃ lam : Fin m → ℝ, ∀ i : Fin n,
          deriv (fun y ↦ Ld (q j.castSucc) (Function.update (q j.succ) i y)) (q j.succ i) +
            deriv (fun x ↦ Ld (Function.update (q j.succ) i x) (q ⟨j.1 + 2, by omega⟩))
              (q j.succ i) +
            FdPlus (q j.castSucc) (q j.succ) (Pi.single i 1) +
            FdMinus (q j.succ) (q ⟨j.1 + 2, by omega⟩) (Pi.single i 1) =
              ∑ r : Fin m, lam r * A (q j.succ) r i :=
  (and_congr_left fun _ ↦ linearConstraint_feas_iff A Ψ₁ q).trans
    ((isStationary_nonholonomicForcedDiscreteLA_iff hLd).trans
      (isNonholonomicForcedDiscreteEL_linear_iff_coord hLd))

private lemma strongDual_pi_apply' {n : ℕ} (φ : StrongDual ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    φ v = ∑ i : Fin n, φ (Pi.single i 1) * v i := by
  conv_lhs => rw [show v = ∑ i : Fin n, v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) by
    ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma exists_transpose_mulVec_strongDual_iff' {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (φ : StrongDual ℝ (Fin n → ℝ)) :
    (∃ lam : Fin m → ℝ, ∀ i : Fin n, φ (Pi.single i 1) = Aᵀ.mulVec lam i) ↔
      ∀ v : Fin n → ℝ, A.mulVec v = 0 → φ v = 0 :=
  (exists_congr fun _ ↦ funext_iff).symm.trans
    ((exists_transpose_mulVec_iff_forall_mulVec_eq_zero A (fun i ↦ φ (Pi.single i 1))).trans
      (forall₂_congr fun v _ ↦ by rw [strongDual_pi_apply']))

/-- Constrained (nonholonomic) discrete Herglotz generalized Euler–Lagrange equations
(`\eqref{constrained-discrete-GEL-eq}`) on `Fin n → ℝ`: every panel satisfies
`discreteConstraintMap = 0`, and at every interior node `q_{j+1}` the discrete Herglotz
Euler–Lagrange residual lies in the range of `A(q_{j+1})ᵀ`. -/
def IsConstrainedDiscreteHerglotzEL {m n N : ℕ}
    (Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ → ℝ) (h : ℝ)
    (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) (b : (Fin n → ℝ) → (Fin m → ℝ))
    (Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ))
    (q : Fin (N + 1) → Fin n → ℝ) (z : Fin (N + 1) → ℝ) : Prop :=
  (∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
    ∀ (j : Fin N) (hj : j.1 + 1 < N), ∃ lam : Fin m → ℝ, ∀ i : Fin n,
      (discreteHerglotzD1 Ld (q j.succ) (q ⟨j.1 + 2, by omega⟩) (z j.succ) (z ⟨j.1 + 2, by omega⟩) +
        ((1 + h * discreteHerglotzD3 Ld (q j.succ) (q ⟨j.1 + 2, by omega⟩)
            (z j.succ) (z ⟨j.1 + 2, by omega⟩)) /
          (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ)
            (z j.castSucc) (z j.succ))) •
          discreteHerglotzD2 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ))
        (Pi.single i 1) = (A (q j.succ))ᵀ.mulVec lam i

@[simp, grind =] lemma isConstrainedDiscreteHerglotzEL_iff {m n N : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ → ℝ} {h : ℝ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {b : (Fin n → ℝ) → (Fin m → ℝ)}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {q : Fin (N + 1) → Fin n → ℝ} {z : Fin (N + 1) → ℝ} :
    IsConstrainedDiscreteHerglotzEL Ld h A b Ψ₁ q z ↔
      (∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
        ∀ (j : Fin N) (hj : j.1 + 1 < N), ∃ lam : Fin m → ℝ, ∀ i : Fin n,
          (discreteHerglotzD1 Ld (q j.succ) (q ⟨j.1 + 2, by omega⟩)
              (z j.succ) (z ⟨j.1 + 2, by omega⟩) +
            ((1 + h * discreteHerglotzD3 Ld (q j.succ) (q ⟨j.1 + 2, by omega⟩)
                (z j.succ) (z ⟨j.1 + 2, by omega⟩)) /
              (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ)
                (z j.castSucc) (z j.succ))) •
              discreteHerglotzD2 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ))
            (Pi.single i 1) = (A (q j.succ))ᵀ.mulVec lam i := Iff.rfl

/-- Local Constrained Discrete Herglotz Principle (Section 3.3,
`\eqref{constrained-discrete-GEL-eq}`): discrete constraint feasibility together with local
stationarity of `z_{j+2}` under all admissible single-node bumps `v ∈ ker A(q_{j+1})` is
equivalent to `IsConstrainedDiscreteHerglotzEL`. -/
theorem isConstrainedDiscreteHerglotzLocalStationary_iff {m n N : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ → ℝ} {h : ℝ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {b : (Fin n → ℝ) → (Fin m → ℝ)}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {q : Fin (N + 1) → Fin n → ℝ} {z : Fin (N + 1) → ℝ} (hh : h ≠ 0)
    (hact : IsDiscreteHerglotzAction Ld h q z)
    (hLd : ∀ j : Fin N, ∃ L' : ((Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt
      (fun t : (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2) L'
      (q j.castSucc, q j.succ, z j.castSucc, z j.succ))
    (hD4 : ∀ j : Fin N,
      1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0) :
    ((∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
      ∀ (j : Fin N) (hj : j.1 + 1 < N) (v : Fin n → ℝ), (A (q j.succ)).mulVec v = 0 →
        ∀ (zFam : ℝ → Fin (N + 1) → ℝ), zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
          (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld h
            (fun i ↦ q i + ε • (Pi.single j.succ v : Fin (N + 1) → Fin n → ℝ) i) (zFam ε)) →
          (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
          HasDerivAt (fun ε ↦ zFam ε ⟨j.1 + 2, by omega⟩) 0 0) ↔
      IsConstrainedDiscreteHerglotzEL Ld h A b Ψ₁ q z :=
  and_congr_right fun _ ↦
    ⟨fun hstat j hj ↦ (exists_transpose_mulVec_strongDual_iff' _ _).mpr fun v hv ↦ by
        obtain ⟨zFam, hz0, hinit, hact', hdiff⟩ :=
          exists_discreteHerglotzAction_family hact hLd hD4 (Pi.single j.succ v)
        obtain ⟨_, h2, _⟩ := hasDerivAt_discreteHerglotzAction_single hj v hz0 hinit hact' hdiff
          (fun k ↦ (hLd k).choose_spec.hasFDerivAt.differentiableAt) hD4
        exact (mul_eq_zero.mp (h2.unique (hstat j hj v hv zFam hz0 hinit hact' hdiff))).resolve_left
          (div_ne_zero hh (hD4 ⟨j.1 + 1, hj⟩)),
     fun hel j hj v hv zFam hz0 hinit hact' hdiff ↦ by
        obtain ⟨_, h2, _⟩ := hasDerivAt_discreteHerglotzAction_single hj v hz0 hinit hact' hdiff
          (fun k ↦ (hLd k).choose_spec.hasFDerivAt.differentiableAt) hD4
        simpa [(exists_transpose_mulVec_strongDual_iff' _ _).mp (hel j hj) v hv] using h2⟩

/-- Terminal Constrained Discrete Herglotz Principle (Section 3.3,
`\eqref{constrained-discrete-GEL-eq}`): discrete constraint feasibility together with stationarity
of the terminal action `z_N` under all admissible variations `IsAdmissibleVariation A q δq` is
equivalent to `IsConstrainedDiscreteHerglotzEL`. -/
theorem isConstrainedDiscreteHerglotzStationary_iff {m n N : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ → ℝ} {h : ℝ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {b : (Fin n → ℝ) → (Fin m → ℝ)}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {q : Fin (N + 1) → Fin n → ℝ} {z : Fin (N + 1) → ℝ} (hh : h ≠ 0)
    (hact : IsDiscreteHerglotzAction Ld h q z)
    (hLd : ∀ j : Fin N, ∃ L' : ((Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt
      (fun t : (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2) L'
      (q j.castSucc, q j.succ, z j.castSucc, z j.succ))
    (hD3 : ∀ j : Fin N,
      1 + h * discreteHerglotzD3 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0)
    (hD4 : ∀ j : Fin N,
      1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0) :
    ((∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
      ∀ (δq : Fin (N + 1) → Fin n → ℝ), IsAdmissibleVariation A q δq →
        ∀ (zFam : ℝ → Fin (N + 1) → ℝ), zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
          (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld h (fun i ↦ q i + ε • δq i) (zFam ε)) →
          (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
          HasDerivAt (fun ε ↦ zFam ε (Fin.last N)) 0 0) ↔
      IsConstrainedDiscreteHerglotzEL Ld h A b Ψ₁ q z :=
  and_congr_right fun _ ↦
    ⟨fun hstat j hj ↦ (exists_transpose_mulVec_strongDual_iff' _ _).mpr fun v hv ↦ by
        obtain ⟨zFam, hz0, hinit, hact', hdiff⟩ :=
          exists_discreteHerglotzAction_family hact hLd hD4 (Pi.single j.succ v)
        obtain ⟨_, _, hlast⟩ := hasDerivAt_discreteHerglotzAction_single hj v hz0 hinit hact' hdiff
          (fun k ↦ (hLd k).choose_spec.hasFDerivAt.differentiableAt) hD4
        have hprod : (∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ j.1 + 1 < k.1),
            (1 + h * discreteHerglotzD3 Ld (q k.castSucc) (q k.succ) (z k.castSucc) (z k.succ)) /
              (1 - h * discreteHerglotzD4 Ld (q k.castSucc) (q k.succ)
                (z k.castSucc) (z k.succ))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k _ ↦ div_ne_zero (hD3 k) (hD4 k)
        have hadm : IsAdmissibleVariation A q (Pi.single j.succ v) :=
          ⟨isFixedEndpointVariation_single (by simp [Fin.val_succ])
            (by simpa [Fin.val_succ] using hj) v, fun k ↦ by
            by_cases hk : k = j.succ
            · subst hk; simpa using hv
            · simp [Pi.single_eq_of_ne hk]⟩
        have hmul0 := (mul_eq_zero.mp
          (hlast.unique (hstat _ hadm zFam hz0 hinit hact' hdiff))).resolve_left hprod
        exact (mul_eq_zero.mp hmul0).resolve_left (div_ne_zero hh (hD4 ⟨j.1 + 1, hj⟩)),
     fun hel δq hadm zFam hz0 hinit hact' hdiff ↦
        hasDerivAt_discreteHerglotzAction_last_of_pairing_zero hz0 hinit hact' hdiff
          (fun k ↦ (hLd k).choose_spec.hasFDerivAt.differentiableAt) hD4 hadm.1 fun j hj ↦
          (exists_transpose_mulVec_strongDual_iff' _ _).mp (hel j hj) (δq j.succ) (hadm.2 j.succ)⟩

/-- Coordinate characterization of `IsConstrainedDiscreteHerglotzEL` for general affine velocity
constraints $A(q)\dot{q} + b(q) = 0$. -/
theorem isConstrainedDiscreteHerglotzEL_iff_coord {m n N : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ → ℝ} {h : ℝ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {b : (Fin n → ℝ) → (Fin m → ℝ)}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {q : Fin (N + 1) → Fin n → ℝ} {z : Fin (N + 1) → ℝ}
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (fun t : (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ ↦
      Ld t.1 t.2.1 t.2.2.1 t.2.2.2) (q j.castSucc, q j.succ, z j.castSucc, z j.succ)) :
    IsConstrainedDiscreteHerglotzEL Ld h A b Ψ₁ q z ↔
      (∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
        ∀ (j : Fin N) (hj : j.1 + 1 < N), ∃ lam : Fin m → ℝ, ∀ i : Fin n,
          deriv (fun x ↦ Ld (Function.update (q j.succ) i x) (q ⟨j.1 + 2, by omega⟩)
              (z j.succ) (z ⟨j.1 + 2, by omega⟩)) (q j.succ i) +
            ((1 + h * discreteHerglotzD3 Ld (q j.succ) (q ⟨j.1 + 2, by omega⟩)
                (z j.succ) (z ⟨j.1 + 2, by omega⟩)) /
              (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ)
                (z j.castSucc) (z j.succ))) *
              deriv (fun y ↦ Ld (q j.castSucc) (Function.update (q j.succ) i y)
                (z j.castSucc) (z j.succ)) (q j.succ i) =
            ∑ r : Fin m, lam r * A (q j.succ) r i := by
  rw [isConstrainedDiscreteHerglotzEL_iff]
  refine and_congr Iff.rfl
    (forall₂_congr fun j hj ↦ exists_congr fun lam ↦ forall_congr' fun i ↦ ?_)
  have hD1 := discreteHerglotzD1_single (Ld := Ld) i (hLd ⟨j.1 + 1, hj⟩)
  rw [(Fin.ext rfl : (⟨j.1 + 1, hj⟩ : Fin N).castSucc = j.succ),
    (Fin.ext rfl : (⟨j.1 + 1, hj⟩ : Fin N).succ = ⟨j.1 + 2, by omega⟩)] at hD1
  have hD2 := discreteHerglotzD2_single (Ld := Ld) i (hLd j)
  simp only [add_apply, smul_apply, smul_eq_mul, hD1, hD2, transpose_mulVec_eq_sum]

/-- Local constrained discrete Herglotz principle for general affine constraints bridged to
coordinate equations. -/
theorem isConstrainedDiscreteHerglotzLocalStationary_iff_coord {m n N : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ → ℝ} {h : ℝ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {b : (Fin n → ℝ) → (Fin m → ℝ)}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {q : Fin (N + 1) → Fin n → ℝ} {z : Fin (N + 1) → ℝ} (hh : h ≠ 0)
    (hact : IsDiscreteHerglotzAction Ld h q z)
    (hLd : ∀ j : Fin N, ∃ L' : ((Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt
      (fun t : (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2) L'
      (q j.castSucc, q j.succ, z j.castSucc, z j.succ))
    (hD4 : ∀ j : Fin N,
      1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0) :
    ((∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
      ∀ (j : Fin N) (hj : j.1 + 1 < N) (v : Fin n → ℝ), (A (q j.succ)).mulVec v = 0 →
        ∀ (zFam : ℝ → Fin (N + 1) → ℝ), zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
          (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld h
            (fun i ↦ q i + ε • (Pi.single j.succ v : Fin (N + 1) → Fin n → ℝ) i) (zFam ε)) →
          (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
          HasDerivAt (fun ε ↦ zFam ε ⟨j.1 + 2, by omega⟩) 0 0) ↔
      (∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
        ∀ (j : Fin N) (hj : j.1 + 1 < N), ∃ lam : Fin m → ℝ, ∀ i : Fin n,
          deriv (fun x ↦ Ld (Function.update (q j.succ) i x) (q ⟨j.1 + 2, by omega⟩)
              (z j.succ) (z ⟨j.1 + 2, by omega⟩)) (q j.succ i) +
            ((1 + h * discreteHerglotzD3 Ld (q j.succ) (q ⟨j.1 + 2, by omega⟩)
                (z j.succ) (z ⟨j.1 + 2, by omega⟩)) /
              (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ)
                (z j.castSucc) (z j.succ))) *
              deriv (fun y ↦ Ld (q j.castSucc) (Function.update (q j.succ) i y)
                (z j.castSucc) (z j.succ)) (q j.succ i) =
            ∑ r : Fin m, lam r * A (q j.succ) r i :=
  (isConstrainedDiscreteHerglotzLocalStationary_iff hh hact hLd hD4).trans
    (isConstrainedDiscreteHerglotzEL_iff_coord fun j ↦
      (hLd j).choose_spec.hasFDerivAt.differentiableAt)

/-- Terminal constrained discrete Herglotz principle for general affine constraints bridged to
coordinate equations. -/
theorem isConstrainedDiscreteHerglotzStationary_iff_coord {m n N : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ → ℝ} {h : ℝ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {b : (Fin n → ℝ) → (Fin m → ℝ)}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {q : Fin (N + 1) → Fin n → ℝ} {z : Fin (N + 1) → ℝ} (hh : h ≠ 0)
    (hact : IsDiscreteHerglotzAction Ld h q z)
    (hLd : ∀ j : Fin N, ∃ L' : ((Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt
      (fun t : (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2) L'
      (q j.castSucc, q j.succ, z j.castSucc, z j.succ))
    (hD3 : ∀ j : Fin N,
      1 + h * discreteHerglotzD3 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0)
    (hD4 : ∀ j : Fin N,
      1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0) :
    ((∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
      ∀ (δq : Fin (N + 1) → Fin n → ℝ), IsAdmissibleVariation A q δq →
        ∀ (zFam : ℝ → Fin (N + 1) → ℝ), zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
          (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld h (fun i ↦ q i + ε • δq i) (zFam ε)) →
          (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
          HasDerivAt (fun ε ↦ zFam ε (Fin.last N)) 0 0) ↔
      (∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
        ∀ (j : Fin N) (hj : j.1 + 1 < N), ∃ lam : Fin m → ℝ, ∀ i : Fin n,
          deriv (fun x ↦ Ld (Function.update (q j.succ) i x) (q ⟨j.1 + 2, by omega⟩)
              (z j.succ) (z ⟨j.1 + 2, by omega⟩)) (q j.succ i) +
            ((1 + h * discreteHerglotzD3 Ld (q j.succ) (q ⟨j.1 + 2, by omega⟩)
                (z j.succ) (z ⟨j.1 + 2, by omega⟩)) /
              (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ)
                (z j.castSucc) (z j.succ))) *
              deriv (fun y ↦ Ld (q j.castSucc) (Function.update (q j.succ) i y)
                (z j.castSucc) (z j.succ)) (q j.succ i) =
            ∑ r : Fin m, lam r * A (q j.succ) r i :=
  (isConstrainedDiscreteHerglotzStationary_iff hh hact hLd hD3 hD4).trans
    (isConstrainedDiscreteHerglotzEL_iff_coord fun j ↦
      (hLd j).choose_spec.hasFDerivAt.differentiableAt)

/-- Coordinate characterization of `IsConstrainedDiscreteHerglotzEL` in the homogeneous linear
constraint (`b = 0`) case. -/
theorem isConstrainedDiscreteHerglotzEL_linear_iff_coord {m n N : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ → ℝ} {h : ℝ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {q : Fin (N + 1) → Fin n → ℝ} {z : Fin (N + 1) → ℝ}
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (fun t : (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ ↦
      Ld t.1 t.2.1 t.2.2.1 t.2.2.2) (q j.castSucc, q j.succ, z j.castSucc, z j.succ)) :
    IsConstrainedDiscreteHerglotzEL Ld h A 0 Ψ₁ q z ↔
      (∀ j : Fin N, (q j.castSucc, q j.succ) ∈ discreteLinearConstraintSet A Ψ₁) ∧
        ∀ (j : Fin N) (hj : j.1 + 1 < N), ∃ lam : Fin m → ℝ, ∀ i : Fin n,
          deriv (fun x ↦ Ld (Function.update (q j.succ) i x) (q ⟨j.1 + 2, by omega⟩)
              (z j.succ) (z ⟨j.1 + 2, by omega⟩)) (q j.succ i) +
            ((1 + h * discreteHerglotzD3 Ld (q j.succ) (q ⟨j.1 + 2, by omega⟩)
                (z j.succ) (z ⟨j.1 + 2, by omega⟩)) /
              (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ)
                (z j.castSucc) (z j.succ))) *
              deriv (fun y ↦ Ld (q j.castSucc) (Function.update (q j.succ) i y)
                (z j.castSucc) (z j.succ)) (q j.succ i) =
            ∑ r : Fin m, lam r * A (q j.succ) r i :=
  (isConstrainedDiscreteHerglotzEL_iff_coord hLd).trans
    (and_congr_left fun _ ↦ (linearConstraint_feas_iff A Ψ₁ q).symm)

/-- Local constrained discrete Herglotz variational principle (`b = 0`) bridged to coordinates. -/
theorem isConstrainedDiscreteHerglotzLocalStationary_linear_iff_coord {m n N : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ → ℝ} {h : ℝ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {q : Fin (N + 1) → Fin n → ℝ} {z : Fin (N + 1) → ℝ} (hh : h ≠ 0)
    (hact : IsDiscreteHerglotzAction Ld h q z)
    (hLd : ∀ j : Fin N, ∃ L' : ((Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt
      (fun t : (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2) L'
      (q j.castSucc, q j.succ, z j.castSucc, z j.succ))
    (hD4 : ∀ j : Fin N,
      1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0) :
    ((∀ j : Fin N, (q j.castSucc, q j.succ) ∈ discreteLinearConstraintSet A Ψ₁) ∧
      ∀ (j : Fin N) (hj : j.1 + 1 < N) (v : Fin n → ℝ), (A (q j.succ)).mulVec v = 0 →
        ∀ (zFam : ℝ → Fin (N + 1) → ℝ), zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
          (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld h
            (fun i ↦ q i + ε • (Pi.single j.succ v : Fin (N + 1) → Fin n → ℝ) i) (zFam ε)) →
          (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
          HasDerivAt (fun ε ↦ zFam ε ⟨j.1 + 2, by omega⟩) 0 0) ↔
      (∀ j : Fin N, (q j.castSucc, q j.succ) ∈ discreteLinearConstraintSet A Ψ₁) ∧
        ∀ (j : Fin N) (hj : j.1 + 1 < N), ∃ lam : Fin m → ℝ, ∀ i : Fin n,
          deriv (fun x ↦ Ld (Function.update (q j.succ) i x) (q ⟨j.1 + 2, by omega⟩)
              (z j.succ) (z ⟨j.1 + 2, by omega⟩)) (q j.succ i) +
            ((1 + h * discreteHerglotzD3 Ld (q j.succ) (q ⟨j.1 + 2, by omega⟩)
                (z j.succ) (z ⟨j.1 + 2, by omega⟩)) /
              (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ)
                (z j.castSucc) (z j.succ))) *
              deriv (fun y ↦ Ld (q j.castSucc) (Function.update (q j.succ) i y)
                (z j.castSucc) (z j.succ)) (q j.succ i) =
            ∑ r : Fin m, lam r * A (q j.succ) r i :=
  (and_congr_left fun _ ↦ linearConstraint_feas_iff A Ψ₁ q).trans
    ((isConstrainedDiscreteHerglotzLocalStationary_iff hh hact hLd hD4).trans
      (isConstrainedDiscreteHerglotzEL_linear_iff_coord fun j ↦
        (hLd j).choose_spec.hasFDerivAt.differentiableAt))

/-- Terminal constrained discrete Herglotz principle (`b = 0`) bridged to coordinates. -/
theorem isConstrainedDiscreteHerglotzStationary_linear_iff_coord {m n N : ℕ}
    {Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ → ℝ} {h : ℝ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {q : Fin (N + 1) → Fin n → ℝ} {z : Fin (N + 1) → ℝ} (hh : h ≠ 0)
    (hact : IsDiscreteHerglotzAction Ld h q z)
    (hLd : ∀ j : Fin N, ∃ L' : ((Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt
      (fun t : (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2) L'
      (q j.castSucc, q j.succ, z j.castSucc, z j.succ))
    (hD3 : ∀ j : Fin N,
      1 + h * discreteHerglotzD3 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0)
    (hD4 : ∀ j : Fin N,
      1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ) (z j.castSucc) (z j.succ) ≠ 0) :
    ((∀ j : Fin N, (q j.castSucc, q j.succ) ∈ discreteLinearConstraintSet A Ψ₁) ∧
      ∀ (δq : Fin (N + 1) → Fin n → ℝ), IsAdmissibleVariation A q δq →
        ∀ (zFam : ℝ → Fin (N + 1) → ℝ), zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
          (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld h (fun i ↦ q i + ε • δq i) (zFam ε)) →
          (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
          HasDerivAt (fun ε ↦ zFam ε (Fin.last N)) 0 0) ↔
      (∀ j : Fin N, (q j.castSucc, q j.succ) ∈ discreteLinearConstraintSet A Ψ₁) ∧
        ∀ (j : Fin N) (hj : j.1 + 1 < N), ∃ lam : Fin m → ℝ, ∀ i : Fin n,
          deriv (fun x ↦ Ld (Function.update (q j.succ) i x) (q ⟨j.1 + 2, by omega⟩)
              (z j.succ) (z ⟨j.1 + 2, by omega⟩)) (q j.succ i) +
            ((1 + h * discreteHerglotzD3 Ld (q j.succ) (q ⟨j.1 + 2, by omega⟩)
                (z j.succ) (z ⟨j.1 + 2, by omega⟩)) /
              (1 - h * discreteHerglotzD4 Ld (q j.castSucc) (q j.succ)
                (z j.castSucc) (z j.succ))) *
              deriv (fun y ↦ Ld (q j.castSucc) (Function.update (q j.succ) i y)
                (z j.castSucc) (z j.succ)) (q j.succ i) =
            ∑ r : Fin m, lam r * A (q j.succ) r i :=
  (and_congr_left fun _ ↦ linearConstraint_feas_iff A Ψ₁ q).trans
    ((isConstrainedDiscreteHerglotzStationary_iff hh hact hLd hD3 hD4).trans
      (isConstrainedDiscreteHerglotzEL_linear_iff_coord fun j ↦
        (hLd j).choose_spec.hasFDerivAt.differentiableAt))

private def dropSndActionProj (n : ℕ) :
    ((Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ) →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ) × ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))

private lemma hasStrictFDerivAt_lift_indep_sndAction {n : ℕ}
    {L0 : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q₀ q₁ : Fin n → ℝ} {z₀ z₁ : ℝ}
    (hL0 : ∃ L' : ((Fin n → ℝ) × (Fin n → ℝ) × ℝ) →L[ℝ] ℝ,
      HasStrictFDerivAt (fun t : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L0 t.1 t.2.1 t.2.2)
        L' (q₀, q₁, z₀)) :
    ∃ L'' : ((Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ) →L[ℝ] ℝ,
      HasStrictFDerivAt (fun t : (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ ↦ L0 t.1 t.2.1 t.2.2.1)
        L'' (q₀, q₁, z₀, z₁) :=
  let ⟨L', hL'⟩ := hL0
  ⟨L'.comp (dropSndActionProj n), hL'.comp (q₀, q₁, z₀, z₁) (dropSndActionProj n).hasStrictFDerivAt⟩

/-- First-order (`z_j`-only, independent of `z_{j+1}`) specialization of
`IsConstrainedDiscreteHerglotzEL`: the `1 - h * ∂₄ Ld` denominator reduces identically to `1`. -/
theorem isConstrainedDiscreteHerglotzEL_of_indep_sndAction {m n N : ℕ}
    (L0 : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (h : ℝ)
    (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) (b : (Fin n → ℝ) → (Fin m → ℝ))
    (Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ))
    (q : Fin (N + 1) → Fin n → ℝ) (z : Fin (N + 1) → ℝ) :
    IsConstrainedDiscreteHerglotzEL (fun q₀ q₁ z₀ _ ↦ L0 q₀ q₁ z₀) h A b Ψ₁ q z ↔
      (∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
        ∀ (j : Fin N) (hj : j.1 + 1 < N), ∃ lam : Fin m → ℝ, ∀ i : Fin n,
          (fderiv ℝ (fun x ↦ L0 x (q ⟨j.1 + 2, by omega⟩) (z j.succ)) (q j.succ) +
            (1 + h * deriv (fun w ↦ L0 (q j.succ) (q ⟨j.1 + 2, by omega⟩) w) (z j.succ)) •
              fderiv ℝ (fun y ↦ L0 (q j.castSucc) y (z j.castSucc)) (q j.succ))
            (Pi.single i 1) = (A (q j.succ))ᵀ.mulVec lam i := by
  simp only [isConstrainedDiscreteHerglotzEL_iff, discreteHerglotzD1_def, discreteHerglotzD2_def,
    discreteHerglotzD3_def, discreteHerglotzD4_def, deriv_const, mul_zero, sub_zero, div_one]

/-- Coordinate specialization of `IsConstrainedDiscreteHerglotzEL` for action-explicit (`z_j`-only)
discrete Lagrangians and general affine constraints (`b` arbitrary). -/
theorem isConstrainedDiscreteHerglotzEL_of_indep_sndAction_iff_coord {m n N : ℕ}
    {L0 : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {h : ℝ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {b : (Fin n → ℝ) → (Fin m → ℝ)}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {q : Fin (N + 1) → Fin n → ℝ} {z : Fin (N + 1) → ℝ}
    (hL0 : ∀ j : Fin N, DifferentiableAt ℝ (fun t : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦
      L0 t.1 t.2.1 t.2.2) (q j.castSucc, q j.succ, z j.castSucc)) :
    IsConstrainedDiscreteHerglotzEL (fun q₀ q₁ z₀ _ ↦ L0 q₀ q₁ z₀) h A b Ψ₁ q z ↔
      (∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
        ∀ (j : Fin N) (hj : j.1 + 1 < N), ∃ lam : Fin m → ℝ, ∀ i : Fin n,
          deriv (fun x ↦ L0 (Function.update (q j.succ) i x) (q ⟨j.1 + 2, by omega⟩)
              (z j.succ)) (q j.succ i) +
            (1 + h * deriv (fun w ↦ L0 (q j.succ) (q ⟨j.1 + 2, by omega⟩) w) (z j.succ)) *
              deriv (fun y ↦ L0 (q j.castSucc) (Function.update (q j.succ) i y)
                (z j.castSucc)) (q j.succ i) =
            ∑ r : Fin m, lam r * A (q j.succ) r i := by
  let F : ((Fin n → ℝ) × (Fin n → ℝ) × ℝ) → ℝ := fun t ↦ L0 t.1 t.2.1 t.2.2
  have hLd : ∀ j : Fin N, DifferentiableAt ℝ (F ∘ ⇑(dropSndActionProj n))
      (q j.castSucc, q j.succ, z j.castSucc, z j.succ) := fun j ↦
    (hL0 j).comp (q j.castSucc, q j.succ, z j.castSucc, z j.succ)
      (dropSndActionProj n).differentiableAt
  simpa only [F, dropSndActionProj, Function.comp_def, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
    discreteHerglotzD3_def, discreteHerglotzD4_def, deriv_const, mul_zero, sub_zero, div_one] using
    isConstrainedDiscreteHerglotzEL_iff_coord
      (Ld := fun q₀ q₁ z₀ z₁ ↦ F (dropSndActionProj n (q₀, q₁, z₀, z₁)))
      (h := h) (A := A) (b := b) (Ψ₁ := Ψ₁) hLd

/-- Terminal constrained discrete Herglotz principle for action-explicit (`z_j`-only) Lagrangians
with general affine constraints (`b` arbitrary). -/
theorem isConstrainedDiscreteHerglotzStationary_of_indep_sndAction_iff_coord {m n N : ℕ}
    {L0 : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {h : ℝ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {b : (Fin n → ℝ) → (Fin m → ℝ)}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {q : Fin (N + 1) → Fin n → ℝ} {z : Fin (N + 1) → ℝ} (hh : h ≠ 0)
    (hact : IsDiscreteHerglotzAction (fun q₀ q₁ z₀ _ ↦ L0 q₀ q₁ z₀) h q z)
    (hL0 : ∀ j : Fin N, ∃ L' : ((Fin n → ℝ) × (Fin n → ℝ) × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt
      (fun t : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L0 t.1 t.2.1 t.2.2) L'
      (q j.castSucc, q j.succ, z j.castSucc))
    (hD3 : ∀ j : Fin N, 1 + h * deriv (fun w ↦ L0 (q j.castSucc) (q j.succ) w)
      (z j.castSucc) ≠ 0) :
    ((∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
      ∀ (δq : Fin (N + 1) → Fin n → ℝ), IsAdmissibleVariation A q δq →
        ∀ (zFam : ℝ → Fin (N + 1) → ℝ), zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
          (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction
            (fun q₀ q₁ z₀ _ ↦ L0 q₀ q₁ z₀) h (fun i ↦ q i + ε • δq i) (zFam ε)) →
          (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
          HasDerivAt (fun ε ↦ zFam ε (Fin.last N)) 0 0) ↔
      (∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
        ∀ (j : Fin N) (hj : j.1 + 1 < N), ∃ lam : Fin m → ℝ, ∀ i : Fin n,
          deriv (fun x ↦ L0 (Function.update (q j.succ) i x) (q ⟨j.1 + 2, by omega⟩)
              (z j.succ)) (q j.succ i) +
            (1 + h * deriv (fun w ↦ L0 (q j.succ) (q ⟨j.1 + 2, by omega⟩) w) (z j.succ)) *
              deriv (fun y ↦ L0 (q j.castSucc) (Function.update (q j.succ) i y)
                (z j.castSucc)) (q j.succ i) =
            ∑ r : Fin m, lam r * A (q j.succ) r i := by
  simpa only [discreteHerglotzD3_def, discreteHerglotzD4_def, deriv_const, mul_zero, sub_zero,
    div_one] using isConstrainedDiscreteHerglotzStationary_iff_coord
    (A := A) (b := b) (Ψ₁ := Ψ₁) hh hact (fun j ↦ hasStrictFDerivAt_lift_indep_sndAction (hL0 j))
    (fun j ↦ by simpa [discreteHerglotzD3_def] using hD3 j)
    (fun j ↦ by simp [discreteHerglotzD4_def])

/-- Terminal constrained discrete Herglotz principle for action-explicit (`z_j`-only) Lagrangians
with linear constraints (`b = 0`). -/
theorem isConstrainedDiscreteHerglotzStationary_of_indep_sndAction_linear_iff_coord {m n N : ℕ}
    {L0 : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {h : ℝ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ}
    {Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {q : Fin (N + 1) → Fin n → ℝ} {z : Fin (N + 1) → ℝ} (hh : h ≠ 0)
    (hact : IsDiscreteHerglotzAction (fun q₀ q₁ z₀ _ ↦ L0 q₀ q₁ z₀) h q z)
    (hL0 : ∀ j : Fin N, ∃ L' : ((Fin n → ℝ) × (Fin n → ℝ) × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt
      (fun t : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L0 t.1 t.2.1 t.2.2) L'
      (q j.castSucc, q j.succ, z j.castSucc))
    (hD3 : ∀ j : Fin N, 1 + h * deriv (fun w ↦ L0 (q j.castSucc) (q j.succ) w)
      (z j.castSucc) ≠ 0) :
    ((∀ j : Fin N, (q j.castSucc, q j.succ) ∈ discreteLinearConstraintSet A Ψ₁) ∧
      ∀ (δq : Fin (N + 1) → Fin n → ℝ), IsAdmissibleVariation A q δq →
        ∀ (zFam : ℝ → Fin (N + 1) → ℝ), zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
          (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction
            (fun q₀ q₁ z₀ _ ↦ L0 q₀ q₁ z₀) h (fun i ↦ q i + ε • δq i) (zFam ε)) →
          (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
          HasDerivAt (fun ε ↦ zFam ε (Fin.last N)) 0 0) ↔
      (∀ j : Fin N, (q j.castSucc, q j.succ) ∈ discreteLinearConstraintSet A Ψ₁) ∧
        ∀ (j : Fin N) (hj : j.1 + 1 < N), ∃ lam : Fin m → ℝ, ∀ i : Fin n,
          deriv (fun x ↦ L0 (Function.update (q j.succ) i x) (q ⟨j.1 + 2, by omega⟩)
              (z j.succ)) (q j.succ i) +
            (1 + h * deriv (fun w ↦ L0 (q j.succ) (q ⟨j.1 + 2, by omega⟩) w) (z j.succ)) *
              deriv (fun y ↦ L0 (q j.castSucc) (Function.update (q j.succ) i y)
                (z j.castSucc)) (q j.succ i) =
            ∑ r : Fin m, lam r * A (q j.succ) r i := by
  simpa only [discreteHerglotzD3_def, discreteHerglotzD4_def, deriv_const, mul_zero, sub_zero,
    div_one] using isConstrainedDiscreteHerglotzStationary_linear_iff_coord
    (A := A) (Ψ₁ := Ψ₁) hh hact (fun j ↦ hasStrictFDerivAt_lift_indep_sndAction (hL0 j))
    (fun j ↦ by simpa [discreteHerglotzD3_def] using hD3 j)
    (fun j ↦ by simp [discreteHerglotzD4_def])

/-- Product-discretization link: `IsConstrainedDiscreteHerglotzEL` for an induced first-order
discrete Lagrangian `inducedDiscreteContactLagrangian Lc Ψ₁ leftPointActionDiscretization` reduces
directly to the `z_j`-only constrained discrete generalized Euler–Lagrange equations. -/
theorem isConstrainedDiscreteHerglotzEL_induced_leftPointAction_iff {m n N : ℕ}
    (Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ) (h : ℝ)
    (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) (b : (Fin n → ℝ) → (Fin m → ℝ))
    (Ψ₁ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ))
    (q : Fin (N + 1) → Fin n → ℝ) (z : Fin (N + 1) → ℝ) :
    IsConstrainedDiscreteHerglotzEL
        (inducedDiscreteContactLagrangian Lc Ψ₁ leftPointActionDiscretization) h A b Ψ₁ q z ↔
      (∀ j : Fin N, discreteConstraintMap A b Ψ₁ (q j.castSucc) (q j.succ) = 0) ∧
        ∀ (j : Fin N) (hj : j.1 + 1 < N), ∃ lam : Fin m → ℝ, ∀ i : Fin n,
          (fderiv ℝ (fun x ↦ Lc (Ψ₁ x (q ⟨j.1 + 2, by omega⟩), z j.succ)) (q j.succ) +
            (1 + h * deriv (fun w ↦ Lc (Ψ₁ (q j.succ) (q ⟨j.1 + 2, by omega⟩), w))
                (z j.succ)) •
              fderiv ℝ (fun y ↦ Lc (Ψ₁ (q j.castSucc) y, z j.castSucc)) (q j.succ))
            (Pi.single i 1) = (A (q j.succ))ᵀ.mulVec lam i := by
  have heq : inducedDiscreteContactLagrangian Lc Ψ₁ leftPointActionDiscretization =
      fun q₀ q₁ z₀ _ ↦ Lc (Ψ₁ q₀ q₁, z₀) := by funext q₀ q₁ z₀ z₁; simp
  rw [heq]
  exact isConstrainedDiscreteHerglotzEL_of_indep_sndAction
    (fun q₀ q₁ z₀ ↦ Lc (Ψ₁ q₀ q₁, z₀)) h A b Ψ₁ q z

end CoordinateBridges

end Papers.arxiv_2210_07388
