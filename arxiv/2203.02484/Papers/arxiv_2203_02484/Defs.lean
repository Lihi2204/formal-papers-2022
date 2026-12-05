module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Panagiotopoulos, Jens Starke, Jan
   Sieber, Wolfram Just, "Continuation with Non-invasive Control Schemes: Revealing Unstable
   States in a Pedestrian Evacuation Scenario", arXiv:2203.02484,
   https://arxiv.org/abs/2203.02484, DOI: https://doi.org/10.1137/22m1482032. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Core Definitions for Control-Based Continuation with Inherently Non-invasive Feedback

This module introduces the shared mathematical objects, linearized augmented systems, nonlinear
closed-loop vector fields, matrix-pencil regularity predicate, single-slow-dimension assumptions,
and reduced planar slow-manifold Jacobians used throughout the formalization of
`arXiv:2203.02484`.

## Main declarations

- `Papers.arxiv_2203_02484.pencilDetPoly`, `Papers.arxiv_2203_02484.IsRegularMatrixPair`,
  `Papers.arxiv_2203_02484.isRegularMatrixPair_iff_exists_det_ne_zero`,
  `Papers.arxiv_2203_02484.finite_singular_pencil_params`,
  `Papers.arxiv_2203_02484.not_isRegularMatrixPair_iff_forall_coeff_eq_zero`:
  regularity of a matrix pair `(A₀, A₁)` via `det (A₀ + X • A₁) ≠ 0` and its codimension
  `n + 1` singularity characterization.
- `Papers.arxiv_2203_02484.IsEquilibriumBranch`: one-parameter equilibrium branch predicate.
- `Papers.arxiv_2203_02484.washoutA`, `Papers.arxiv_2203_02484.washoutB`,
  `Papers.arxiv_2203_02484.washoutFeedback`, `Papers.arxiv_2203_02484.washoutClosedLoopField`:
  linearized and nonlinear washout-filter augmented systems.
- `Papers.arxiv_2203_02484.paramControlA`, `Papers.arxiv_2203_02484.paramControlBVec`,
  `Papers.arxiv_2203_02484.paramControlB`, `Papers.arxiv_2203_02484.paramFeedback`,
  `Papers.arxiv_2203_02484.paramControlClosedLoopField`:
  linearized and nonlinear parameter-control augmented systems.
- `Papers.arxiv_2203_02484.zieA`, `Papers.arxiv_2203_02484.zieBVec`,
  `Papers.arxiv_2203_02484.zieB`, `Papers.arxiv_2203_02484.zieFeedback`,
  `Papers.arxiv_2203_02484.zieClosedLoopField`, `Papers.arxiv_2203_02484.stateParamEquiv`:
  linearized and nonlinear zero-in-equilibrium (ZIE) feedback control systems.
- `Papers.arxiv_2203_02484.stableProj`, `Papers.arxiv_2203_02484.HasSingleSlowMode`,
  `Papers.arxiv_2203_02484.HasPartialObservability`,
  `Papers.arxiv_2203_02484.washoutSlowJac`, `Papers.arxiv_2203_02484.paramSlowJac`,
  `Papers.arxiv_2203_02484.zieSlowJac`:
  single-slow-dimension spectral splitting, partial observability, and reduced 2D Jacobians.
- `Papers.arxiv_2203_02484.pitchfork1DA`, `Papers.arxiv_2203_02484.pitchfork1DBVec`,
  `Papers.arxiv_2203_02484.pitchfork1DB`:
  extended symmetry-enforcing washout linearization at a 1D pitchfork bifurcation.

## Source correspondence

Compiled source `Pedestrian_flows_revised.tex` (`arXiv:2203.02484`):
- ,  (L427–440): `IsEquilibriumBranch`.
- , ,  (L626–668):
  `washoutA`, `washoutB`, `washoutFeedback`, `washoutClosedLoopField`.
- , ,  (L769–825):
  `paramControlA`, `paramControlBVec`, `paramControlB`, `paramFeedback`,
  `paramControlClosedLoopField`.
- ,  (L904–985):
  `zieA`, `zieBVec`, `zieB`, `zieFeedback`, `zieClosedLoopField`, `pencilDetPoly`,
  `IsRegularMatrixPair`.
- , ,  (L1058–1257):
  `stableProj`, `HasSingleSlowMode`, `HasPartialObservability`.
- , ,  (L1163–1351):
  `washoutSlowJac`, `paramSlowJac`, `zieSlowJac`.
-  (L1971–1984): `pitchfork1DA`, `pitchfork1DBVec`, `pitchfork1DB`.

## Formalization Notes

None in the definitions themselves; statement discrepancies discovered during formalization are
documented in `README.md#formalization-notes`.
-/

public section

open Polynomial Matrix

namespace Papers.arxiv_2203_02484

/-! ### 1. Matrix-Pencil Determinant Polynomial and Regularity -/

section MatrixPencil

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The determinant polynomial `λ ↦ det (A₀ + λ • A₁)` associated with a matrix pair `(A₀, A₁)`
of `n × n` matrices over a commutative ring `R`. -/
noncomputable def pencilDetPoly (A₀ A₁ : Matrix n n R) : R[X] :=
  (A₀.map (Polynomial.C : R → R[X]) + (Polynomial.X : R[X]) • A₁.map (Polynomial.C : R → R[X])).det

/-- Definitional unfolding of `pencilDetPoly`. -/
theorem pencilDetPoly_def (A₀ A₁ : Matrix n n R) :
    pencilDetPoly A₀ A₁ =
      (A₀.map (Polynomial.C : R → R[X]) +
        (Polynomial.X : R[X]) • A₁.map (Polynomial.C : R → R[X])).det := by
  rfl

/-- Evaluating `pencilDetPoly A₀ A₁` at `a : R` yields `(A₀ + a • A₁).det`. -/
@[simp]
theorem eval_pencilDetPoly (A₀ A₁ : Matrix n n R) (a : R) :
    (pencilDetPoly A₀ A₁).eval a = (A₀ + a • A₁).det := by
  rw [pencilDetPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp
  ring

/-- The degree of `pencilDetPoly A₀ A₁` is at most `Fintype.card n`. -/
theorem natDegree_pencilDetPoly_le (A₀ A₁ : Matrix n n R) :
    (pencilDetPoly A₀ A₁).natDegree ≤ Fintype.card n := by
  rw [pencilDetPoly, Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    ∑ i : n, ((A₀.map (Polynomial.C : R → R[X]) +
        (Polynomial.X : R[X]) • A₁.map (Polynomial.C : R → R[X])) (σ i) i).natDegree
      ≤ ∑ _i : n, 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hlin : (A₀.map (Polynomial.C : R → R[X]) +
              (Polynomial.X : R[X]) • A₁.map (Polynomial.C : R → R[X])) (σ i) i =
            Polynomial.C (A₀ (σ i) i) + Polynomial.X * Polynomial.C (A₁ (σ i) i) := by
          simp [smul_eq_mul]
        rw [hlin]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_mul_le).trans (by simpa using Polynomial.natDegree_X_le)
    _ = Fintype.card n := by simp

/-- A pair `(A₀, A₁)` of `n × n` matrices over `R` is **regular** if its pencil determinant
polynomial `λ ↦ det (A₀ + λ • A₁)` is not identically zero. -/
def IsRegularMatrixPair (A₀ A₁ : Matrix n n R) : Prop :=
  pencilDetPoly A₀ A₁ ≠ 0

/-- Definitional unfolding of `IsRegularMatrixPair`. -/
theorem isRegularMatrixPair_def (A₀ A₁ : Matrix n n R) :
    IsRegularMatrixPair A₀ A₁ = (pencilDetPoly A₀ A₁ ≠ 0) := by
  rfl

/-- Characterization of `IsRegularMatrixPair`. -/
@[simp]
theorem isRegularMatrixPair_iff {A₀ A₁ : Matrix n n R} :
    IsRegularMatrixPair A₀ A₁ ↔ pencilDetPoly A₀ A₁ ≠ 0 := by
  rfl

/-- A matrix pair `(A₀, A₁)` fails to be regular if and only if all `Fintype.card n + 1`
coefficients of `pencilDetPoly A₀ A₁` up to degree `Fintype.card n` vanish (codimension
`Fintype.card n + 1` singularity condition). -/
theorem not_isRegularMatrixPair_iff_forall_coeff_eq_zero {A₀ A₁ : Matrix n n R} :
    ¬ IsRegularMatrixPair A₀ A₁ ↔
      ∀ k : Fin (Fintype.card n + 1), (pencilDetPoly A₀ A₁).coeff k = 0 := by
  rw [isRegularMatrixPair_iff, not_not]
  constructor
  · intro h k
    simp [h]
  · intro h
    ext k
    by_cases hk : k < Fintype.card n + 1
    · exact h ⟨k, hk⟩
    · have hgt : (pencilDetPoly A₀ A₁).natDegree < k :=
        lt_of_le_of_lt (natDegree_pencilDetPoly_le A₀ A₁) (by omega)
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- Over an integral domain `R`, a regular matrix pair `(A₀, A₁)` has at most `Fintype.card n`
singular parameter values `a` with `(A₀ + a • A₁).det = 0`, so the singular set is finite. -/
theorem finite_singular_pencil_params [IsDomain R] {A₀ A₁ : Matrix n n R}
    (hreg : IsRegularMatrixPair A₀ A₁) :
    {a : R | (A₀ + a • A₁).det = 0}.Finite := by
  classical
  have hsub : {a : R | (A₀ + a • A₁).det = 0} ⊆
      ((pencilDetPoly A₀ A₁).roots.toFinset : Set R) := by
    intro a ha
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hreg, Polynomial.IsRoot.def,
      eval_pencilDetPoly]
    exact ha
  exact (Finset.finite_toSet _).subset hsub

/-- Over an infinite integral domain `R` (in particular over `ℝ`), a matrix pair `(A₀, A₁)` is
regular if and only if there exists `a : R` such that `(A₀ + a • A₁).det ≠ 0`. -/
theorem isRegularMatrixPair_iff_exists_det_ne_zero [IsDomain R] [Infinite R]
    {A₀ A₁ : Matrix n n R} :
    IsRegularMatrixPair A₀ A₁ ↔ ∃ a : R, (A₀ + a • A₁).det ≠ 0 := by
  constructor
  · intro hreg
    have hfin := finite_singular_pencil_params hreg
    obtain ⟨a, ha⟩ := hfin.exists_notMem
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩ hzero
    apply ha
    rw [← eval_pencilDetPoly, hzero, Polynomial.eval_zero]

end MatrixPencil

/-! ### 2. Equilibrium Branches and Augmented Non-invasive Control Systems -/

section EquilibriumBranch

/-- An equilibrium branch `(xEq, μEq)` on `[sMin, sMax]` for the uncontrolled system
`x' = f(x, μ, 0)`. -/
def IsEquilibriumBranch {n_x n_u : Type*}
    (f : (n_x → ℝ) → ℝ → (n_u → ℝ) → (n_x → ℝ))
    (sMin sMax : ℝ) (xEq : ℝ → n_x → ℝ) (μEq : ℝ → ℝ) : Prop :=
  ∀ s ∈ Set.Icc sMin sMax, f (xEq s) (μEq s) 0 = 0

/-- Definitional unfolding of `IsEquilibriumBranch`. -/
theorem isEquilibriumBranch_def {n_x n_u : Type*}
    (f : (n_x → ℝ) → ℝ → (n_u → ℝ) → (n_x → ℝ))
    (sMin sMax : ℝ) (xEq : ℝ → n_x → ℝ) (μEq : ℝ → ℝ) :
    IsEquilibriumBranch f sMin sMax xEq μEq =
      ∀ s ∈ Set.Icc sMin sMax, f (xEq s) (μEq s) 0 = 0 := by
  rfl

/-- Characterization of `IsEquilibriumBranch`. -/
@[simp]
theorem isEquilibriumBranch_iff {n_x n_u : Type*}
    {f : (n_x → ℝ) → ℝ → (n_u → ℝ) → (n_x → ℝ)}
    {sMin sMax : ℝ} {xEq : ℝ → n_x → ℝ} {μEq : ℝ → ℝ} :
    IsEquilibriumBranch f sMin sMax xEq μEq ↔
      ∀ s ∈ Set.Icc sMin sMax, f (xEq s) (μEq s) 0 = 0 := by
  rfl

end EquilibriumBranch

section WashoutSystem

variable {R n_x n_u : Type*}

/-- Augmented state matrix `diag(A, 0)` of the washout-filter LTI system `x' = A x + B u`,
`x_wo' = u`. -/
def washoutA [Zero R] (A : Matrix n_x n_x R) (n_u : Type*) :
    Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) R :=
  Matrix.fromBlocks A 0 0 0

/-- Definitional unfolding of `washoutA`. -/
theorem washoutA_def [Zero R] (A : Matrix n_x n_x R) (n_u : Type*) :
    washoutA A n_u = Matrix.fromBlocks A 0 0 0 := by
  rfl

@[simp]
theorem washoutA_inl_inl [Zero R] (A : Matrix n_x n_x R) (n_u : Type*) (i j : n_x) :
    washoutA A n_u (Sum.inl i) (Sum.inl j) = A i j := by
  rfl

@[simp]
theorem washoutA_inl_inr [Zero R] (A : Matrix n_x n_x R) (i : n_x) (j : n_u) :
    washoutA A n_u (Sum.inl i) (Sum.inr j) = 0 := by
  rfl

@[simp]
theorem washoutA_inr_inl [Zero R] (A : Matrix n_x n_x R) (i : n_u) (j : n_x) :
    washoutA A n_u (Sum.inr i) (Sum.inl j) = 0 := by
  rfl

@[simp]
theorem washoutA_inr_inr [Zero R] (A : Matrix n_x n_x R) (i j : n_u) :
    washoutA A n_u (Sum.inr i) (Sum.inr j) = 0 := by
  rfl

/-- Augmented input matrix `[B; I]` of the washout-filter LTI system `x' = A x + B u`,
`x_wo' = u`. -/
def washoutB [Zero R] [One R] [DecidableEq n_u] (B : Matrix n_x n_u R) :
    Matrix (n_x ⊕ n_u) n_u R :=
  Matrix.of (Sum.elim B (1 : Matrix n_u n_u R))

/-- Definitional unfolding of `washoutB`. -/
theorem washoutB_def [Zero R] [One R] [DecidableEq n_u] (B : Matrix n_x n_u R) :
    washoutB B = Matrix.of (Sum.elim B (1 : Matrix n_u n_u R)) := by
  rfl

@[simp]
theorem washoutB_inl [Zero R] [One R] [DecidableEq n_u] (B : Matrix n_x n_u R)
    (i : n_x) (j : n_u) :
    washoutB B (Sum.inl i) j = B i j := by
  rfl

@[simp]
theorem washoutB_inr [Zero R] [One R] [DecidableEq n_u] (B : Matrix n_x n_u R)
    (i j : n_u) :
    washoutB B (Sum.inr i) j = (1 : Matrix n_u n_u R) i j := by
  rfl

/-- Linear washout feedback input `u = kSt (x - xRef) + kWo (xWo - xWoRef)`. -/
def washoutFeedback [Fintype n_x] [Fintype n_u]
    (kSt : Matrix n_u n_x ℝ) (kWo : Matrix n_u n_u ℝ)
    (xRef : n_x → ℝ) (xWoRef : n_u → ℝ) (x : n_x → ℝ) (xWo : n_u → ℝ) : n_u → ℝ :=
  kSt *ᵥ (x - xRef) + kWo *ᵥ (xWo - xWoRef)

/-- Definitional unfolding of `washoutFeedback`. -/
theorem washoutFeedback_def [Fintype n_x] [Fintype n_u]
    (kSt : Matrix n_u n_x ℝ) (kWo : Matrix n_u n_u ℝ)
    (xRef : n_x → ℝ) (xWoRef : n_u → ℝ) :
    washoutFeedback kSt kWo xRef xWoRef =
      fun x xWo ↦ kSt *ᵥ (x - xRef) + kWo *ᵥ (xWo - xWoRef) := by
  rfl

@[simp]
theorem washoutFeedback_apply [Fintype n_x] [Fintype n_u]
    (kSt : Matrix n_u n_x ℝ) (kWo : Matrix n_u n_u ℝ)
    (xRef : n_x → ℝ) (xWoRef : n_u → ℝ) (x : n_x → ℝ) (xWo : n_u → ℝ) :
    washoutFeedback kSt kWo xRef xWoRef x xWo =
      kSt *ᵥ (x - xRef) + kWo *ᵥ (xWo - xWoRef) := by
  rfl

/-- At the reference point `(xRef, xWoRef)`, the washout feedback input vanishes. -/
theorem washoutFeedback_self [Fintype n_x] [Fintype n_u]
    (kSt : Matrix n_u n_x ℝ) (kWo : Matrix n_u n_u ℝ)
    (xRef : n_x → ℝ) (xWoRef : n_u → ℝ) :
    washoutFeedback kSt kWo xRef xWoRef xRef xWoRef = 0 := by
  simp [washoutFeedback]

/-- Nonlinear closed-loop vector field `(x, x_wo) ↦ (f(x, μ, u), u)` for washout-filter feedback
control with fixed parameter `μ`. -/
def washoutClosedLoopField [Fintype n_x] [Fintype n_u]
    (f : (n_x → ℝ) → ℝ → (n_u → ℝ) → (n_x → ℝ)) (μ : ℝ)
    (kSt : Matrix n_u n_x ℝ) (kWo : Matrix n_u n_u ℝ)
    (xRef : n_x → ℝ) (xWoRef : n_u → ℝ) (z : (n_x → ℝ) × (n_u → ℝ)) :
    (n_x → ℝ) × (n_u → ℝ) :=
  (f z.1 μ (washoutFeedback kSt kWo xRef xWoRef z.1 z.2),
    washoutFeedback kSt kWo xRef xWoRef z.1 z.2)

/-- Definitional unfolding of `washoutClosedLoopField`. -/
theorem washoutClosedLoopField_def [Fintype n_x] [Fintype n_u]
    (f : (n_x → ℝ) → ℝ → (n_u → ℝ) → (n_x → ℝ)) (μ : ℝ)
    (kSt : Matrix n_u n_x ℝ) (kWo : Matrix n_u n_u ℝ)
    (xRef : n_x → ℝ) (xWoRef : n_u → ℝ) :
    washoutClosedLoopField f μ kSt kWo xRef xWoRef =
      fun z ↦ (f z.1 μ (washoutFeedback kSt kWo xRef xWoRef z.1 z.2),
        washoutFeedback kSt kWo xRef xWoRef z.1 z.2) := by
  rfl

@[simp]
theorem washoutClosedLoopField_apply [Fintype n_x] [Fintype n_u]
    (f : (n_x → ℝ) → ℝ → (n_u → ℝ) → (n_x → ℝ)) (μ : ℝ)
    (kSt : Matrix n_u n_x ℝ) (kWo : Matrix n_u n_u ℝ)
    (xRef : n_x → ℝ) (xWoRef : n_u → ℝ) (x : n_x → ℝ) (xWo : n_u → ℝ) :
    washoutClosedLoopField f μ kSt kWo xRef xWoRef (x, xWo) =
      (f x μ (washoutFeedback kSt kWo xRef xWoRef x xWo),
        washoutFeedback kSt kWo xRef xWoRef x xWo) := by
  rfl

end WashoutSystem

section ParameterAndZIESystem

variable {R n_x : Type*}

/-- Augmented state matrix `[fx, fμ; 0, 0]` shared by parameter control and zero-in-equilibrium
feedback control. -/
def paramControlA [Zero R] (fx : Matrix n_x n_x R) (fμ : n_x → R) :
    Matrix (n_x ⊕ Fin 1) (n_x ⊕ Fin 1) R :=
  Matrix.fromBlocks fx (Matrix.replicateCol (Fin 1) fμ) 0 0

/-- Definitional unfolding of `paramControlA`. -/
theorem paramControlA_def [Zero R] (fx : Matrix n_x n_x R) (fμ : n_x → R) :
    paramControlA fx fμ = Matrix.fromBlocks fx (Matrix.replicateCol (Fin 1) fμ) 0 0 := by
  rfl

@[simp]
theorem paramControlA_inl_inl [Zero R] (fx : Matrix n_x n_x R) (fμ : n_x → R) (i j : n_x) :
    paramControlA fx fμ (Sum.inl i) (Sum.inl j) = fx i j := by
  rfl

@[simp]
theorem paramControlA_inl_inr [Zero R] (fx : Matrix n_x n_x R) (fμ : n_x → R)
    (i : n_x) (j : Fin 1) :
    paramControlA fx fμ (Sum.inl i) (Sum.inr j) = fμ i := by
  rfl

@[simp]
theorem paramControlA_inr_inl [Zero R] (fx : Matrix n_x n_x R) (fμ : n_x → R)
    (i : Fin 1) (j : n_x) :
    paramControlA fx fμ (Sum.inr i) (Sum.inl j) = 0 := by
  rfl

@[simp]
theorem paramControlA_inr_inr [Zero R] (fx : Matrix n_x n_x R) (fμ : n_x → R)
    (i j : Fin 1) :
    paramControlA fx fμ (Sum.inr i) (Sum.inr j) = 0 := by
  rfl

/-- Augmented input vector `[0; 1]` for parameter control `x' = f(x, μ)`, `μ' = u`. -/
def paramControlBVec (n_x : Type*) [Zero R] [One R] : n_x ⊕ Fin 1 → R :=
  Sum.elim (0 : n_x → R) (fun _ ↦ 1)

/-- Definitional unfolding of `paramControlBVec`. -/
theorem paramControlBVec_def (n_x : Type*) [Zero R] [One R] :
    (paramControlBVec n_x : n_x ⊕ Fin 1 → R) = Sum.elim (0 : n_x → R) (fun _ ↦ 1) := by
  rfl

@[simp]
theorem paramControlBVec_inl [Zero R] [One R] (i : n_x) :
    (paramControlBVec n_x : n_x ⊕ Fin 1 → R) (Sum.inl i) = 0 := by
  rfl

@[simp]
theorem paramControlBVec_inr [Zero R] [One R] (i : Fin 1) :
    (paramControlBVec n_x : n_x ⊕ Fin 1 → R) (Sum.inr i) = 1 := by
  rfl

/-- Augmented single-column input matrix `[0; 1]` for parameter control. -/
def paramControlB (n_x : Type*) [Zero R] [One R] : Matrix (n_x ⊕ Fin 1) (Fin 1) R :=
  Matrix.replicateCol (Fin 1) (paramControlBVec n_x)

/-- Definitional unfolding of `paramControlB`. -/
theorem paramControlB_def (n_x : Type*) [Zero R] [One R] :
    (paramControlB n_x : Matrix (n_x ⊕ Fin 1) (Fin 1) R) =
      Matrix.replicateCol (Fin 1) (paramControlBVec n_x) := by
  rfl

@[simp]
theorem paramControlB_inl [Zero R] [One R] (i : n_x) (j : Fin 1) :
    (paramControlB n_x : Matrix (n_x ⊕ Fin 1) (Fin 1) R) (Sum.inl i) j = 0 := by
  rfl

@[simp]
theorem paramControlB_inr [Zero R] [One R] (i j : Fin 1) :
    (paramControlB n_x : Matrix (n_x ⊕ Fin 1) (Fin 1) R) (Sum.inr i) j = 1 := by
  rfl

/-- Linear parameter-control feedback input `u = kStX · (x - xRef) + kStμ (μ - μRef)`. -/
def paramFeedback [Fintype n_x]
    (kStX : n_x → ℝ) (kStμ : ℝ) (xRef : n_x → ℝ) (μRef : ℝ) (x : n_x → ℝ) (μ : ℝ) : ℝ :=
  kStX ⬝ᵥ (x - xRef) + kStμ * (μ - μRef)

/-- Definitional unfolding of `paramFeedback`. -/
theorem paramFeedback_def [Fintype n_x]
    (kStX : n_x → ℝ) (kStμ : ℝ) (xRef : n_x → ℝ) (μRef : ℝ) :
    paramFeedback kStX kStμ xRef μRef =
      fun x μ ↦ kStX ⬝ᵥ (x - xRef) + kStμ * (μ - μRef) := by
  rfl

@[simp]
theorem paramFeedback_apply [Fintype n_x]
    (kStX : n_x → ℝ) (kStμ : ℝ) (xRef : n_x → ℝ) (μRef : ℝ) (x : n_x → ℝ) (μ : ℝ) :
    paramFeedback kStX kStμ xRef μRef x μ = kStX ⬝ᵥ (x - xRef) + kStμ * (μ - μRef) := by
  rfl

/-- At the reference point `(xRef, μRef)`, the parameter-control feedback input vanishes. -/
theorem paramFeedback_self [Fintype n_x]
    (kStX : n_x → ℝ) (kStμ : ℝ) (xRef : n_x → ℝ) (μRef : ℝ) :
    paramFeedback kStX kStμ xRef μRef xRef μRef = 0 := by
  simp [paramFeedback]

/-- Nonlinear closed-loop vector field `(x, μ) ↦ (f(x, μ), u)` for feedback control through the
bifurcation parameter `μ`. -/
def paramControlClosedLoopField [Fintype n_x]
    (f : (n_x → ℝ) → ℝ → (n_x → ℝ))
    (kStX : n_x → ℝ) (kStμ : ℝ) (zRef : (n_x → ℝ) × ℝ) (z : (n_x → ℝ) × ℝ) :
    (n_x → ℝ) × ℝ :=
  (f z.1 z.2, paramFeedback kStX kStμ zRef.1 zRef.2 z.1 z.2)

/-- Definitional unfolding of `paramControlClosedLoopField`. -/
theorem paramControlClosedLoopField_def [Fintype n_x]
    (f : (n_x → ℝ) → ℝ → (n_x → ℝ))
    (kStX : n_x → ℝ) (kStμ : ℝ) (zRef : (n_x → ℝ) × ℝ) :
    paramControlClosedLoopField f kStX kStμ zRef =
      fun z ↦ (f z.1 z.2, paramFeedback kStX kStμ zRef.1 zRef.2 z.1 z.2) := by
  rfl

@[simp]
theorem paramControlClosedLoopField_apply [Fintype n_x]
    (f : (n_x → ℝ) → ℝ → (n_x → ℝ))
    (kStX : n_x → ℝ) (kStμ : ℝ) (zRef : (n_x → ℝ) × ℝ) (x : n_x → ℝ) (μ : ℝ) :
    paramControlClosedLoopField f kStX kStμ zRef (x, μ) =
      (f x μ, paramFeedback kStX kStμ zRef.1 zRef.2 x μ) := by
  rfl

/-- Augmented state matrix `[fx, fμ; 0, 0]` of zero-in-equilibrium (ZIE) feedback control. -/
def zieA [Zero R] (fx : Matrix n_x n_x R) (fμ : n_x → R) :
    Matrix (n_x ⊕ Fin 1) (n_x ⊕ Fin 1) R :=
  paramControlA fx fμ

/-- Definitional unfolding of `zieA`. -/
theorem zieA_def [Zero R] (fx : Matrix n_x n_x R) (fμ : n_x → R) :
    zieA fx fμ = paramControlA fx fμ := by
  rfl

@[simp]
theorem zieA_inl_inl [Zero R] (fx : Matrix n_x n_x R) (fμ : n_x → R) (i j : n_x) :
    zieA fx fμ (Sum.inl i) (Sum.inl j) = fx i j := by
  rfl

@[simp]
theorem zieA_inl_inr [Zero R] (fx : Matrix n_x n_x R) (fμ : n_x → R) (i : n_x) (j : Fin 1) :
    zieA fx fμ (Sum.inl i) (Sum.inr j) = fμ i := by
  rfl

@[simp]
theorem zieA_inr_inl [Zero R] (fx : Matrix n_x n_x R) (fμ : n_x → R) (i : Fin 1) (j : n_x) :
    zieA fx fμ (Sum.inr i) (Sum.inl j) = 0 := by
  rfl

@[simp]
theorem zieA_inr_inr [Zero R] (fx : Matrix n_x n_x R) (fμ : n_x → R) (i j : Fin 1) :
    zieA fx fμ (Sum.inr i) (Sum.inr j) = 0 := by
  rfl

/-- Augmented input vector `[a • fu; 1]` of zero-in-equilibrium (ZIE) feedback control. -/
def zieBVec [Semiring R] (fu : n_x → R) (a : R) : n_x ⊕ Fin 1 → R :=
  Sum.elim (a • fu) (fun _ ↦ 1)

/-- Definitional unfolding of `zieBVec`. -/
theorem zieBVec_def [Semiring R] (fu : n_x → R) (a : R) :
    zieBVec fu a = Sum.elim (a • fu) (fun _ ↦ 1) := by
  rfl

@[simp]
theorem zieBVec_inl [Semiring R] (fu : n_x → R) (a : R) (i : n_x) :
    zieBVec fu a (Sum.inl i) = a * fu i := by
  rfl

@[simp]
theorem zieBVec_inr [Semiring R] (fu : n_x → R) (a : R) (i : Fin 1) :
    zieBVec fu a (Sum.inr i) = 1 := by
  rfl

/-- Setting `a = 0` recovers parameter control's input vector `paramControlBVec`. -/
theorem zieBVec_zero [Semiring R] (fu : n_x → R) :
    zieBVec fu 0 = paramControlBVec n_x := by
  ext i
  cases i <;> simp

/-- Augmented single-column input matrix `[a • fu; 1]` of ZIE feedback control. -/
def zieB [Semiring R] (fu : n_x → R) (a : R) : Matrix (n_x ⊕ Fin 1) (Fin 1) R :=
  Matrix.replicateCol (Fin 1) (zieBVec fu a)

/-- Definitional unfolding of `zieB`. -/
theorem zieB_def [Semiring R] (fu : n_x → R) (a : R) :
    zieB fu a = Matrix.replicateCol (Fin 1) (zieBVec fu a) := by
  rfl

@[simp]
theorem zieB_inl [Semiring R] (fu : n_x → R) (a : R) (i : n_x) (j : Fin 1) :
    zieB fu a (Sum.inl i) j = a * fu i := by
  rfl

@[simp]
theorem zieB_inr [Semiring R] (fu : n_x → R) (a : R) (i j : Fin 1) :
    zieB fu a (Sum.inr i) j = 1 := by
  rfl

/-- Setting `a = 0` recovers parameter control's input matrix `paramControlB`. -/
theorem zieB_zero [Semiring R] (fu : n_x → R) :
    zieB fu 0 = paramControlB n_x := by
  ext i j
  cases i <;> simp

/-- Linear ZIE state feedback input `u = kStX · (xRef - x) + kStμ (μRef - μ)`, matching the
sign convention of `combi:u` in `arXiv:2203.02484`. -/
def zieFeedback [Fintype n_x]
    (kStX : n_x → ℝ) (kStμ : ℝ) (xRef : n_x → ℝ) (μRef : ℝ) (x : n_x → ℝ) (μ : ℝ) : ℝ :=
  kStX ⬝ᵥ (xRef - x) + kStμ * (μRef - μ)

/-- Definitional unfolding of `zieFeedback`. -/
theorem zieFeedback_def [Fintype n_x]
    (kStX : n_x → ℝ) (kStμ : ℝ) (xRef : n_x → ℝ) (μRef : ℝ) :
    zieFeedback kStX kStμ xRef μRef =
      fun x μ ↦ kStX ⬝ᵥ (xRef - x) + kStμ * (μRef - μ) := by
  rfl

@[simp]
theorem zieFeedback_apply [Fintype n_x]
    (kStX : n_x → ℝ) (kStμ : ℝ) (xRef : n_x → ℝ) (μRef : ℝ) (x : n_x → ℝ) (μ : ℝ) :
    zieFeedback kStX kStμ xRef μRef x μ = kStX ⬝ᵥ (xRef - x) + kStμ * (μRef - μ) := by
  rfl

/-- At the reference point `(xRef, μRef)`, the ZIE feedback input vanishes. -/
theorem zieFeedback_self [Fintype n_x]
    (kStX : n_x → ℝ) (kStμ : ℝ) (xRef : n_x → ℝ) (μRef : ℝ) :
    zieFeedback kStX kStμ xRef μRef xRef μRef = 0 := by
  simp [zieFeedback]

/-- Nonlinear closed-loop vector field `(x, μ) ↦ (f(x, μ, a u), u)` for ZIE feedback control. -/
def zieClosedLoopField [Fintype n_x]
    (f : (n_x → ℝ) × ℝ × ℝ → (n_x → ℝ)) (a : ℝ)
    (kStX : n_x → ℝ) (kStμ : ℝ) (zRef : (n_x → ℝ) × ℝ) (z : (n_x → ℝ) × ℝ) :
    (n_x → ℝ) × ℝ :=
  (f (z.1, z.2, a * zieFeedback kStX kStμ zRef.1 zRef.2 z.1 z.2),
    zieFeedback kStX kStμ zRef.1 zRef.2 z.1 z.2)

/-- Definitional unfolding of `zieClosedLoopField`. -/
theorem zieClosedLoopField_def [Fintype n_x]
    (f : (n_x → ℝ) × ℝ × ℝ → (n_x → ℝ)) (a : ℝ)
    (kStX : n_x → ℝ) (kStμ : ℝ) (zRef : (n_x → ℝ) × ℝ) :
    zieClosedLoopField f a kStX kStμ zRef =
      fun z ↦ (f (z.1, z.2, a * zieFeedback kStX kStμ zRef.1 zRef.2 z.1 z.2),
        zieFeedback kStX kStμ zRef.1 zRef.2 z.1 z.2) := by
  rfl

@[simp]
theorem zieClosedLoopField_apply [Fintype n_x]
    (f : (n_x → ℝ) × ℝ × ℝ → (n_x → ℝ)) (a : ℝ)
    (kStX : n_x → ℝ) (kStμ : ℝ) (zRef : (n_x → ℝ) × ℝ) (x : n_x → ℝ) (μ : ℝ) :
    zieClosedLoopField f a kStX kStμ zRef (x, μ) =
      (f (x, μ, a * zieFeedback kStX kStμ zRef.1 zRef.2 x μ),
        zieFeedback kStX kStμ zRef.1 zRef.2 x μ) := by
  rfl

/-- Canonical continuous linear equivalence between the product state-parameter space
`(n_x → ℝ) × ℝ` and the block-indexed vector space `n_x ⊕ Fin 1 → ℝ`. -/
noncomputable def stateParamEquiv (n_x : Type*) [Fintype n_x] :
    ((n_x → ℝ) × ℝ) ≃L[ℝ] (n_x ⊕ Fin 1 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ Sum.elim z.1 (fun _ ↦ z.2)
      invFun := fun v ↦ (fun i ↦ v (Sum.inl i), v (Sum.inr 0))
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun v ↦ by
        ext i
        cases i with
        | inl j => rfl
        | inr j => fin_cases j; rfl
      map_add' := fun z₁ z₂ ↦ by
        ext i
        cases i <;> rfl
      map_smul' := fun c z ↦ by
        ext i
        cases i <;> rfl }

@[simp]
theorem stateParamEquiv_apply_inl [Fintype n_x] (z : (n_x → ℝ) × ℝ) (i : n_x) :
    stateParamEquiv n_x z (Sum.inl i) = z.1 i := by
  rfl

@[simp]
theorem stateParamEquiv_apply_inr [Fintype n_x] (z : (n_x → ℝ) × ℝ) (j : Fin 1) :
    stateParamEquiv n_x z (Sum.inr j) = z.2 := by
  rfl

@[simp]
theorem stateParamEquiv_symm_apply_fst [Fintype n_x] (v : n_x ⊕ Fin 1 → ℝ) (i : n_x) :
    ((stateParamEquiv n_x).symm v).1 i = v (Sum.inl i) := by
  rfl

@[simp]
theorem stateParamEquiv_symm_apply_snd [Fintype n_x] (v : n_x ⊕ Fin 1 → ℝ) :
    ((stateParamEquiv n_x).symm v).2 = v (Sum.inr 0) := by
  rfl

end ParameterAndZIESystem

/-! ### 3. Single Slow Dimension and Reduced 2D Slow-Manifold Jacobians -/

section SlowDimensionDefs

variable {R n : Type*}

/-- Spectral projection `I - v_c w_cᵀ` onto `ker w_cᵀ` along `span {v_c}`. -/
def stableProj [CommRing R] [DecidableEq n] (vC wC : n → R) : Matrix n n R :=
  1 - Matrix.vecMulVec vC wC

/-- Definitional unfolding of `stableProj`. -/
theorem stableProj_def [CommRing R] [DecidableEq n] (vC wC : n → R) :
    stableProj vC wC = 1 - Matrix.vecMulVec vC wC := by
  rfl

@[simp]
theorem stableProj_apply [CommRing R] [DecidableEq n] (vC wC : n → R) (i j : n) :
    stableProj vC wC i j = (1 : Matrix n n R) i j - vC i * wC j := by
  rfl

/-- Action of `stableProj vC wC` on a vector `x`: `(I - v_c w_cᵀ) x = x - (w_c · x) v_c`. -/
theorem stableProj_mulVec [CommRing R] [Fintype n] [DecidableEq n] (vC wC x : n → R) :
    stableProj vC wC *ᵥ x = x - (wC ⬝ᵥ x) • vC := by
  rw [stableProj, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Time-scale separation and single slow (center) direction assumption (`ass:1d`):
`fx` has real eigenpair `(lamC, vC)` and left eigenvector `wC` scaled by `wC · vC = 1`, while
the restriction of `fx` to `ker wCᵀ` has spectrum in `{Re μ < -cSpec / eps}` and inverse norm
bounded by `eps * cSt` (equivalently `‖v‖ ≤ eps * cSt * ‖fx *ᵥ v‖` on `ker wCᵀ`). -/
def HasSingleSlowMode [Fintype n]
    (fx : Matrix n n ℝ) (lamC : ℝ) (vC wC : n → ℝ) (cSpec cSt eps : ℝ) : Prop :=
  fx *ᵥ vC = lamC • vC ∧
  wC ᵥ* fx = lamC • wC ∧
  wC ⬝ᵥ vC = 1 ∧
  0 < cSpec ∧ 0 < cSt ∧ 0 < eps ∧
  (∀ (μ : ℂ) (v : n → ℂ), v ≠ 0 →
    (algebraMap ℝ ℂ ∘ wC) ⬝ᵥ v = 0 →
    (fx.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v →
    μ.re < -(cSpec / eps)) ∧
  (∀ v : n → ℝ, wC ⬝ᵥ v = 0 → ‖v‖ ≤ eps * cSt * ‖fx *ᵥ v‖)

/-- Definitional unfolding of `HasSingleSlowMode`. -/
theorem hasSingleSlowMode_def [Fintype n]
    (fx : Matrix n n ℝ) (lamC : ℝ) (vC wC : n → ℝ) (cSpec cSt eps : ℝ) :
    HasSingleSlowMode fx lamC vC wC cSpec cSt eps =
      (fx *ᵥ vC = lamC • vC ∧
        wC ᵥ* fx = lamC • wC ∧
        wC ⬝ᵥ vC = 1 ∧
        0 < cSpec ∧ 0 < cSt ∧ 0 < eps ∧
        (∀ (μ : ℂ) (v : n → ℂ), v ≠ 0 →
          (algebraMap ℝ ℂ ∘ wC) ⬝ᵥ v = 0 →
          (fx.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v →
          μ.re < -(cSpec / eps)) ∧
        (∀ v : n → ℝ, wC ⬝ᵥ v = 0 → ‖v‖ ≤ eps * cSt * ‖fx *ᵥ v‖)) := by
  rfl

/-- Characterization of `HasSingleSlowMode`. -/
@[simp]
theorem hasSingleSlowMode_iff [Fintype n]
    {fx : Matrix n n ℝ} {lamC : ℝ} {vC wC : n → ℝ} {cSpec cSt eps : ℝ} :
    HasSingleSlowMode fx lamC vC wC cSpec cSt eps ↔
      fx *ᵥ vC = lamC • vC ∧
      wC ᵥ* fx = lamC • wC ∧
      wC ⬝ᵥ vC = 1 ∧
      0 < cSpec ∧ 0 < cSt ∧ 0 < eps ∧
      (∀ (μ : ℂ) (v : n → ℂ), v ≠ 0 →
        (algebraMap ℝ ℂ ∘ wC) ⬝ᵥ v = 0 →
        (fx.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v →
        μ.re < -(cSpec / eps)) ∧
      (∀ v : n → ℝ, wC ⬝ᵥ v = 0 → ‖v‖ ≤ eps * cSt * ‖fx *ᵥ v‖) := by
  rfl

/-- Partial linear observability of the slow direction `vC` through output gradient `gx`
(`ass:1d:obs:cont`): `gx · vC ≠ 0`. -/
def HasPartialObservability [Fintype n] (gx vC : n → ℝ) : Prop :=
  gx ⬝ᵥ vC ≠ 0

/-- Definitional unfolding of `HasPartialObservability`. -/
theorem hasPartialObservability_def [Fintype n] (gx vC : n → ℝ) :
    HasPartialObservability gx vC = (gx ⬝ᵥ vC ≠ 0) := by
  rfl

/-- Characterization of `HasPartialObservability`. -/
@[simp]
theorem hasPartialObservability_iff [Fintype n] {gx vC : n → ℝ} :
    HasPartialObservability gx vC ↔ gx ⬝ᵥ vC ≠ 0 := by
  rfl

/-- Reduced 2D slow-manifold Jacobian `A_wo` for washout-filter output feedback (`sec:1d:SO`). -/
def washoutSlowJac (lamC wFu kSt kWo : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => lamC + wFu * kSt
    | 0, 1 => wFu * kWo
    | 1, 0 => kSt
    | 1, 1 => kWo

/-- Definitional unfolding of `washoutSlowJac`. -/
theorem washoutSlowJac_def (lamC wFu kSt kWo : ℝ) :
    washoutSlowJac lamC wFu kSt kWo =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => lamC + wFu * kSt
        | 0, 1 => wFu * kWo
        | 1, 0 => kSt
        | 1, 1 => kWo := by
  rfl

@[simp]
theorem washoutSlowJac_zero_zero (lamC wFu kSt kWo : ℝ) :
    washoutSlowJac lamC wFu kSt kWo 0 0 = lamC + wFu * kSt := by
  rfl

@[simp]
theorem washoutSlowJac_zero_one (lamC wFu kSt kWo : ℝ) :
    washoutSlowJac lamC wFu kSt kWo 0 1 = wFu * kWo := by
  rfl

@[simp]
theorem washoutSlowJac_one_zero (lamC wFu kSt kWo : ℝ) :
    washoutSlowJac lamC wFu kSt kWo 1 0 = kSt := by
  rfl

@[simp]
theorem washoutSlowJac_one_one (lamC wFu kSt kWo : ℝ) :
    washoutSlowJac lamC wFu kSt kWo 1 1 = kWo := by
  rfl

/-- Exact trace of `washoutSlowJac`: `tr A_wo = lamC + kWo + wFu * kSt`. -/
@[simp]
theorem trace_washoutSlowJac (lamC wFu kSt kWo : ℝ) :
    (washoutSlowJac lamC wFu kSt kWo).trace = lamC + kWo + wFu * kSt := by
  simp [Matrix.trace, Fin.sum_univ_two]
  ring

/-- Exact determinant of `washoutSlowJac`: `det A_wo = lamC * kWo`. -/
@[simp]
theorem det_washoutSlowJac (lamC wFu kSt kWo : ℝ) :
    (washoutSlowJac lamC wFu kSt kWo).det = lamC * kWo := by
  simp [Matrix.det_fin_two]
  ring

/-- Reduced 2D slow-manifold Jacobian `A_μ` for output feedback through the bifurcation parameter
(`sec:1d:SP`). -/
def paramSlowJac (lamC wFμ kStY kStμ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => lamC
    | 0, 1 => wFμ
    | 1, 0 => kStY
    | 1, 1 => kStμ

/-- Definitional unfolding of `paramSlowJac`. -/
theorem paramSlowJac_def (lamC wFμ kStY kStμ : ℝ) :
    paramSlowJac lamC wFμ kStY kStμ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => lamC
        | 0, 1 => wFμ
        | 1, 0 => kStY
        | 1, 1 => kStμ := by
  rfl

@[simp]
theorem paramSlowJac_zero_zero (lamC wFμ kStY kStμ : ℝ) :
    paramSlowJac lamC wFμ kStY kStμ 0 0 = lamC := by
  rfl

@[simp]
theorem paramSlowJac_zero_one (lamC wFμ kStY kStμ : ℝ) :
    paramSlowJac lamC wFμ kStY kStμ 0 1 = wFμ := by
  rfl

@[simp]
theorem paramSlowJac_one_zero (lamC wFμ kStY kStμ : ℝ) :
    paramSlowJac lamC wFμ kStY kStμ 1 0 = kStY := by
  rfl

@[simp]
theorem paramSlowJac_one_one (lamC wFμ kStY kStμ : ℝ) :
    paramSlowJac lamC wFμ kStY kStμ 1 1 = kStμ := by
  rfl

/-- Exact trace of `paramSlowJac`: `tr A_μ = lamC + kStμ`. -/
@[simp]
theorem trace_paramSlowJac (lamC wFμ kStY kStμ : ℝ) :
    (paramSlowJac lamC wFμ kStY kStμ).trace = lamC + kStμ := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Exact determinant of `paramSlowJac`: `det A_μ = lamC * kStμ - wFμ * kStY`. -/
@[simp]
theorem det_paramSlowJac (lamC wFμ kStY kStμ : ℝ) :
    (paramSlowJac lamC wFμ kStY kStμ).det = lamC * kStμ - wFμ * kStY := by
  simp [Matrix.det_fin_two]

/-- Reduced 2D slow-manifold Jacobian `A_ZIE` for zero-in-equilibrium output feedback
(`sec:1d:combi`). -/
def zieSlowJac (lamC wFμ wFu a kStY kStμ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => lamC + a * wFu * kStY
    | 0, 1 => wFμ + a * wFu * kStμ
    | 1, 0 => kStY
    | 1, 1 => kStμ

/-- Definitional unfolding of `zieSlowJac`. -/
theorem zieSlowJac_def (lamC wFμ wFu a kStY kStμ : ℝ) :
    zieSlowJac lamC wFμ wFu a kStY kStμ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => lamC + a * wFu * kStY
        | 0, 1 => wFμ + a * wFu * kStμ
        | 1, 0 => kStY
        | 1, 1 => kStμ := by
  rfl

@[simp]
theorem zieSlowJac_zero_zero (lamC wFμ wFu a kStY kStμ : ℝ) :
    zieSlowJac lamC wFμ wFu a kStY kStμ 0 0 = lamC + a * wFu * kStY := by
  rfl

@[simp]
theorem zieSlowJac_zero_one (lamC wFμ wFu a kStY kStμ : ℝ) :
    zieSlowJac lamC wFμ wFu a kStY kStμ 0 1 = wFμ + a * wFu * kStμ := by
  rfl

@[simp]
theorem zieSlowJac_one_zero (lamC wFμ wFu a kStY kStμ : ℝ) :
    zieSlowJac lamC wFμ wFu a kStY kStμ 1 0 = kStY := by
  rfl

@[simp]
theorem zieSlowJac_one_one (lamC wFμ wFu a kStY kStμ : ℝ) :
    zieSlowJac lamC wFμ wFu a kStY kStμ 1 1 = kStμ := by
  rfl

/-- Exact trace of `zieSlowJac`: `tr A_ZIE = lamC + kStμ + a * wFu * kStY`. -/
@[simp]
theorem trace_zieSlowJac (lamC wFμ wFu a kStY kStμ : ℝ) :
    (zieSlowJac lamC wFμ wFu a kStY kStμ).trace = lamC + kStμ + a * wFu * kStY := by
  simp [Matrix.trace, Fin.sum_univ_two]
  ring

/-- Exact determinant of `zieSlowJac`: `det A_ZIE = lamC * kStμ - wFμ * kStY` (the terms
involving `a * wFu` cancel identically). -/
@[simp]
theorem det_zieSlowJac (lamC wFμ wFu a kStY kStμ : ℝ) :
    (zieSlowJac lamC wFμ wFu a kStY kStμ).det = lamC * kStμ - wFμ * kStY := by
  simp [Matrix.det_fin_two]
  ring

/-- Setting `a = 0` in `zieSlowJac` recovers `paramSlowJac`. -/
@[simp]
theorem zieSlowJac_zero (lamC wFμ wFu kStY kStμ : ℝ) :
    zieSlowJac lamC wFμ wFu 0 kStY kStμ = paramSlowJac lamC wFμ kStY kStμ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end SlowDimensionDefs

/-! ### 4. Extended Symmetry-Enforcing Linearization at a 1D Pitchfork Bifurcation -/

section PitchforkDefs

/-- Linearized state matrix of the symmetry-enforcing control law `out:pitchfork`
(`x' = f(x, μ, a_u u + a_wo x_wo)`, `μ' = u`, `x_wo' = p (r - 1) x`) at a 1D pitchfork point
where `f_x = 0` and `f_μ = 0`. -/
def pitchfork1DA (fu aWo r p : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 2 => fu * aWo
    | 2, 0 => p * (r - 1)
    | _, _ => 0

/-- Definitional unfolding of `pitchfork1DA`. -/
theorem pitchfork1DA_def (fu aWo r p : ℝ) :
    pitchfork1DA fu aWo r p =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 2 => fu * aWo
        | 2, 0 => p * (r - 1)
        | _, _ => 0 := by
  rfl

@[simp]
theorem pitchfork1DA_apply (fu aWo r p : ℝ) (i j : Fin 3) :
    pitchfork1DA fu aWo r p i j =
      match i, j with
      | 0, 2 => fu * aWo
      | 2, 0 => p * (r - 1)
      | _, _ => 0 := by
  rfl

/-- Linearized input vector `[f_u a_u, 1, 0]ᵀ` of `out:pitchfork` at a 1D pitchfork point. -/
def pitchfork1DBVec (fu aU : ℝ) : Fin 3 → ℝ :=
  fun i ↦
    match i with
    | 0 => fu * aU
    | 1 => 1
    | 2 => 0

/-- Definitional unfolding of `pitchfork1DBVec`. -/
theorem pitchfork1DBVec_def (fu aU : ℝ) :
    pitchfork1DBVec fu aU = fun i ↦
      match i with
      | 0 => fu * aU
      | 1 => 1
      | 2 => 0 := by
  rfl

@[simp]
theorem pitchfork1DBVec_apply (fu aU : ℝ) (i : Fin 3) :
    pitchfork1DBVec fu aU i =
      match i with
      | 0 => fu * aU
      | 1 => 1
      | 2 => 0 := by
  rfl

/-- Single-column linearized input matrix of `out:pitchfork` at a 1D pitchfork point. -/
def pitchfork1DB (fu aU : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.replicateCol (Fin 1) (pitchfork1DBVec fu aU)

/-- Definitional unfolding of `pitchfork1DB`. -/
theorem pitchfork1DB_def (fu aU : ℝ) :
    pitchfork1DB fu aU = Matrix.replicateCol (Fin 1) (pitchfork1DBVec fu aU) := by
  rfl

@[simp]
theorem pitchfork1DB_apply (fu aU : ℝ) (i : Fin 3) (j : Fin 1) :
    pitchfork1DB fu aU i j = pitchfork1DBVec fu aU i := by
  rfl

end PitchforkDefs

end Papers.arxiv_2203_02484
