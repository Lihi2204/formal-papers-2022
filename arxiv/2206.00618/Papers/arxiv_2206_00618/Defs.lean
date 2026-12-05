module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ewa M. Bednarczuk and Giovanni Bruccola, "Finding global solutions for a class of possibly
nonconvex QCQP problems through the S-lemma", arXiv:2206.00618 (v1),
https://arxiv.org/abs/2206.00618. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.Conic.YakubovichSLemma

/-!
# Core Definitions for QCQP and S-QCQP Global Optimality

Core data structures and predicates for quadratically constrained quadratic programming (`QCQP`),
scalar QCQP (`ScalarQCQP`), quadratic functionals (`QuadFunc`, `ScalarQuadFunc`), and separating
hyperplanes (`HyperplaneSeparates`, `HyperplaneProperlySeparates`) in `Papers.arxiv_2206_00618`.

## Source correspondence

`BednarczukBruccola.tex` (`arXiv:2206.00618v1`), Sections 1–2:
- `\eqref{QCQP1}`, `\eqref{fuctional}`: `QuadFunc`, `QuadFunc.eval`, `QuadFunc.grad`,
  `QuadFunc.homogMatrix`, `QCQP`, `QCQP.IsFeasible`, `QCQP.feasibleSet`, `QCQP.IsGlobalMin`,
  `QCQP.HasSlater`.
- `\label{assumaI}`, `\eqref{QCQP2}`: `QCQP.IsScalar`, `ScalarQuadFunc`, `ScalarQCQP`,
  `ScalarQCQP.toQCQP`.
- `\label{hypersep}` (Definition 2): `HyperplaneSeparates`, `HyperplaneProperlySeparates`.
-/

public section

namespace Papers.arxiv_2206_00618

noncomputable section

open scoped Matrix MatrixOrder

section QuadFunc

variable {n : Type*}

/-- A real inhomogeneous quadratic functional `f(x) = xᵀ A x + 2 bᵀ x + c` on `n → ℝ`
determined by a symmetric matrix `A`, linear vector `b`, and constant `c`. -/
@[ext]
structure QuadFunc (n : Type*) where
  /-- The symmetric quadratic matrix `A ∈ Sⁿ`. -/
  quad : Matrix n n ℝ
  /-- Symmetry of the quadratic matrix `Aᵀ = A`. -/
  isSymm : quad.IsSymm
  /-- The linear coefficient vector `b ∈ ℝⁿ`. -/
  lin : n → ℝ
  /-- The constant term `c ∈ ℝ`. -/
  const : ℝ

/-- Evaluation of a quadratic functional `f(x) = x ⬝ᵥ A *ᵥ x + 2 * (b ⬝ᵥ x) + c`. -/
@[expose]
def QuadFunc.eval [Fintype n] (f : QuadFunc n) (x : n → ℝ) : ℝ :=
  Matrix.inhomogQuad f.quad f.lin f.const x

/-- Definitional expansion of `QuadFunc.eval`. -/
lemma QuadFunc.eval_def [Fintype n] (f : QuadFunc n) :
    f.eval = fun x ↦ x ⬝ᵥ f.quad *ᵥ x + 2 * (f.lin ⬝ᵥ x) + f.const := by
  ext x
  exact Matrix.inhomogQuad_apply f.quad f.lin f.const x

/-- Evaluation formula for `QuadFunc.eval`. -/
@[simp, grind =]
lemma QuadFunc.eval_apply [Fintype n] (f : QuadFunc n) (x : n → ℝ) :
    f.eval x = x ⬝ᵥ f.quad *ᵥ x + 2 * (f.lin ⬝ᵥ x) + f.const :=
  Matrix.inhomogQuad_apply f.quad f.lin f.const x

/-- The gradient `∇ f(x) = 2 (A x + b)` of a quadratic functional `f` at `x`. -/
@[expose]
def QuadFunc.grad [Fintype n] (f : QuadFunc n) (x : n → ℝ) : n → ℝ :=
  2 • (f.quad *ᵥ x + f.lin)

/-- Definitional expansion of `QuadFunc.grad`. -/
lemma QuadFunc.grad_def [Fintype n] (f : QuadFunc n) :
    f.grad = fun x ↦ 2 • (f.quad *ᵥ x + f.lin) :=
  rfl

/-- Evaluation formula for `QuadFunc.grad`. -/
@[simp, grind =]
lemma QuadFunc.grad_apply [Fintype n] (f : QuadFunc n) (x : n → ℝ) :
    f.grad x = 2 • (f.quad *ᵥ x + f.lin) :=
  rfl

/-- The homogenized `(n ⊕ Unit) × (n ⊕ Unit)` symmetric block matrix `H = [A, b; bᵀ, c]`
associated with a quadratic functional `f`. -/
@[expose]
def QuadFunc.homogMatrix (f : QuadFunc n) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.homogQuadMatrix f.quad f.lin f.const

/-- Definitional expansion of `QuadFunc.homogMatrix`. -/
lemma QuadFunc.homogMatrix_def (f : QuadFunc n) :
    f.homogMatrix = Matrix.homogQuadMatrix f.quad f.lin f.const :=
  rfl

/-- The homogenized matrix of a `QuadFunc` is symmetric. -/
lemma QuadFunc.isSymm_homogMatrix (f : QuadFunc n) : f.homogMatrix.IsSymm :=
  f.isSymm.homogQuadMatrix f.lin f.const

/-- A scalar quadratic functional `f(x) = a ‖x‖² + 2 bᵀ x + c` on `n → ℝ` whose quadratic
matrix is a scalar multiple `a • I` of the identity. -/
@[ext]
structure ScalarQuadFunc (n : Type*) where
  /-- The scalar coefficient `a ∈ ℝ` of `‖x‖² = x ⬝ᵥ x`. -/
  quadCoeff : ℝ
  /-- The linear coefficient vector `b ∈ ℝⁿ`. -/
  lin : n → ℝ
  /-- The constant term `c ∈ ℝ`. -/
  const : ℝ

/-- Evaluation of a scalar quadratic functional `f(x) = a (x ⬝ᵥ x) + 2 (b ⬝ᵥ x) + c`. -/
@[expose]
def ScalarQuadFunc.eval [Fintype n] (f : ScalarQuadFunc n) (x : n → ℝ) : ℝ :=
  f.quadCoeff * (x ⬝ᵥ x) + 2 * (f.lin ⬝ᵥ x) + f.const

/-- Definitional expansion of `ScalarQuadFunc.eval`. -/
lemma ScalarQuadFunc.eval_def [Fintype n] (f : ScalarQuadFunc n) :
    f.eval = fun x ↦ f.quadCoeff * (x ⬝ᵥ x) + 2 * (f.lin ⬝ᵥ x) + f.const :=
  rfl

/-- Evaluation formula for `ScalarQuadFunc.eval`. -/
@[simp, grind =]
lemma ScalarQuadFunc.eval_apply [Fintype n] (f : ScalarQuadFunc n) (x : n → ℝ) :
    f.eval x = f.quadCoeff * (x ⬝ᵥ x) + 2 * (f.lin ⬝ᵥ x) + f.const :=
  rfl

/-- Conversion of a `ScalarQuadFunc` into a general `QuadFunc` with quadratic matrix `a • 1`. -/
@[expose]
def ScalarQuadFunc.toQuadFunc [DecidableEq n] (f : ScalarQuadFunc n) : QuadFunc n where
  quad := f.quadCoeff • (1 : Matrix n n ℝ)
  isSymm := Matrix.isSymm_one.smul f.quadCoeff
  lin := f.lin
  const := f.const

@[simp, grind =]
lemma ScalarQuadFunc.toQuadFunc_quad [DecidableEq n] (f : ScalarQuadFunc n) :
    f.toQuadFunc.quad = f.quadCoeff • (1 : Matrix n n ℝ) := rfl

@[simp, grind =]
lemma ScalarQuadFunc.toQuadFunc_lin [DecidableEq n] (f : ScalarQuadFunc n) :
    f.toQuadFunc.lin = f.lin := rfl

@[simp, grind =]
lemma ScalarQuadFunc.toQuadFunc_const [DecidableEq n] (f : ScalarQuadFunc n) :
    f.toQuadFunc.const = f.const := rfl

/-- `ScalarQuadFunc.toQuadFunc` has the same evaluation as `ScalarQuadFunc.eval`. -/
@[grind =]
lemma ScalarQuadFunc.toQuadFunc_eval [Fintype n] [DecidableEq n] (f : ScalarQuadFunc n)
    (x : n → ℝ) :
    f.toQuadFunc.eval x = f.eval x := by
  simp [QuadFunc.eval_apply, ScalarQuadFunc.toQuadFunc, ScalarQuadFunc.eval_apply,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- A general quadratically constrained quadratic programming (QCQP) problem:
minimize `J(x)` subject to `f_k(x) ≤ 0` for `k : m`. -/
@[ext]
structure QCQP (n m : Type*) where
  /-- The objective quadratic functional `J`. -/
  obj : QuadFunc n
  /-- The family of inequality constraint quadratic functionals `f_k`. -/
  con : m → QuadFunc n

/-- Primal feasibility of `x : n → ℝ` for a QCQP problem. -/
@[expose]
def QCQP.IsFeasible [Fintype n] {m : Type*} (P : QCQP n m) (x : n → ℝ) : Prop :=
  ∀ k : m, (P.con k).eval x ≤ 0

/-- Definitional unfolding of `QCQP.IsFeasible`. -/
lemma QCQP.isFeasible_def [Fintype n] {m : Type*} (P : QCQP n m) (x : n → ℝ) :
    P.IsFeasible x = ∀ k : m, (P.con k).eval x ≤ 0 :=
  rfl

/-- Characterization of `QCQP.IsFeasible`. -/
@[simp, grind =]
lemma QCQP.isFeasible_iff [Fintype n] {m : Type*} (P : QCQP n m) (x : n → ℝ) :
    P.IsFeasible x ↔ ∀ k : m, (P.con k).eval x ≤ 0 :=
  Iff.rfl

/-- The feasible set `{x | P.IsFeasible x}` of a QCQP problem. -/
@[expose]
def QCQP.feasibleSet [Fintype n] {m : Type*} (P : QCQP n m) : Set (n → ℝ) :=
  {x | P.IsFeasible x}

/-- Membership in `QCQP.feasibleSet`. -/
@[simp, grind =]
lemma QCQP.mem_feasibleSet_iff [Fintype n] {m : Type*} (P : QCQP n m) (x : n → ℝ) :
    x ∈ P.feasibleSet ↔ P.IsFeasible x :=
  Iff.rfl

/-- Global minimality of `xStar` for a QCQP problem. -/
@[expose]
def QCQP.IsGlobalMin [Fintype n] {m : Type*} (P : QCQP n m) (xStar : n → ℝ) : Prop :=
  P.IsFeasible xStar ∧ ∀ x : n → ℝ, P.IsFeasible x → P.obj.eval xStar ≤ P.obj.eval x

/-- Definitional unfolding of `QCQP.IsGlobalMin`. -/
lemma QCQP.isGlobalMin_def [Fintype n] {m : Type*} (P : QCQP n m) (xStar : n → ℝ) :
    P.IsGlobalMin xStar =
      (P.IsFeasible xStar ∧ ∀ x : n → ℝ, P.IsFeasible x → P.obj.eval xStar ≤ P.obj.eval x) :=
  rfl

/-- Characterization of `QCQP.IsGlobalMin`. -/
@[simp, grind =]
lemma QCQP.isGlobalMin_iff [Fintype n] {m : Type*} (P : QCQP n m) (xStar : n → ℝ) :
    P.IsGlobalMin xStar ↔
      P.IsFeasible xStar ∧ ∀ x : n → ℝ, P.IsFeasible x → P.obj.eval xStar ≤ P.obj.eval x :=
  Iff.rfl

/-- Slater strict feasibility condition: `∃ x₀, ∀ k, (P.con k).eval x₀ < 0`. -/
@[expose]
def QCQP.HasSlater [Fintype n] {m : Type*} (P : QCQP n m) : Prop :=
  ∃ x₀ : n → ℝ, ∀ k : m, (P.con k).eval x₀ < 0

/-- Definitional unfolding of `QCQP.HasSlater`. -/
lemma QCQP.hasSlater_def [Fintype n] {m : Type*} (P : QCQP n m) :
    P.HasSlater = ∃ x₀ : n → ℝ, ∀ k : m, (P.con k).eval x₀ < 0 :=
  rfl

/-- Characterization of `QCQP.HasSlater`. -/
@[simp, grind =]
lemma QCQP.hasSlater_iff [Fintype n] {m : Type*} (P : QCQP n m) :
    P.HasSlater ↔ ∃ x₀ : n → ℝ, ∀ k : m, (P.con k).eval x₀ < 0 :=
  Iff.rfl

/-- Scalar-matrix property: `A_J` and every `A_k` are scalar multiples of the identity matrix. -/
@[expose]
def QCQP.IsScalar [DecidableEq n] {m : Type*} (P : QCQP n m) : Prop :=
  (∃ aJ : ℝ, P.obj.quad = aJ • (1 : Matrix n n ℝ)) ∧
    ∀ k : m, ∃ ak : ℝ, (P.con k).quad = ak • (1 : Matrix n n ℝ)

/-- Definitional unfolding of `QCQP.IsScalar`. -/
lemma QCQP.isScalar_def [DecidableEq n] {m : Type*} (P : QCQP n m) :
    P.IsScalar =
      ((∃ aJ : ℝ, P.obj.quad = aJ • (1 : Matrix n n ℝ)) ∧
        ∀ k : m, ∃ ak : ℝ, (P.con k).quad = ak • (1 : Matrix n n ℝ)) :=
  rfl

/-- A scalar quadratically constrained quadratic programming (S-QCQP) problem:
minimize `a_J ‖x‖² + 2 b_Jᵀ x + c_J` subject to `a_k ‖x‖² + 2 b_kᵀ x + c_k ≤ 0`. -/
@[ext]
structure ScalarQCQP (n m : Type*) where
  /-- The scalar quadratic objective `J`. -/
  obj : ScalarQuadFunc n
  /-- The family of scalar quadratic constraints `f_k`. -/
  con : m → ScalarQuadFunc n

/-- Embedding of an S-QCQP problem as a general QCQP problem. -/
@[expose]
def ScalarQCQP.toQCQP [DecidableEq n] {m : Type*} (P : ScalarQCQP n m) : QCQP n m where
  obj := P.obj.toQuadFunc
  con := fun k ↦ (P.con k).toQuadFunc

@[simp, grind =]
lemma ScalarQCQP.toQCQP_obj [DecidableEq n] {m : Type*} (P : ScalarQCQP n m) :
    P.toQCQP.obj = P.obj.toQuadFunc := rfl

@[simp, grind =]
lemma ScalarQCQP.toQCQP_con [DecidableEq n] {m : Type*} (P : ScalarQCQP n m) (k : m) :
    P.toQCQP.con k = (P.con k).toQuadFunc := rfl

/-- Every `ScalarQCQP` converted to a `QCQP` satisfies `QCQP.IsScalar`. -/
lemma ScalarQCQP.isScalar_toQCQP [DecidableEq n] {m : Type*} (P : ScalarQCQP n m) :
    P.toQCQP.IsScalar :=
  ⟨⟨P.obj.quadCoeff, rfl⟩, fun k ↦ ⟨(P.con k).quadCoeff, rfl⟩⟩

end QuadFunc

section Separation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A hyperplane `{x | ℓ x = α}` (with `ℓ ≠ 0`) separates two sets `C₁, C₂ ⊆ E` if `C₁` lies
in one closed half-space `{x | ℓ x ≤ α}` and `C₂` lies in the opposite closed half-space
`{y | α ≤ ℓ y}`. -/
@[expose]
def HyperplaneSeparates (C₁ C₂ : Set E) (ℓ : E →ₗ[ℝ] ℝ) (α : ℝ) : Prop :=
  ℓ ≠ 0 ∧ (∀ x ∈ C₁, ℓ x ≤ α) ∧ (∀ y ∈ C₂, α ≤ ℓ y)

/-- Definitional unfolding of `HyperplaneSeparates`. -/
lemma hyperplaneSeparates_def (C₁ C₂ : Set E) (ℓ : E →ₗ[ℝ] ℝ) (α : ℝ) :
    HyperplaneSeparates C₁ C₂ ℓ α =
      (ℓ ≠ 0 ∧ (∀ x ∈ C₁, ℓ x ≤ α) ∧ (∀ y ∈ C₂, α ≤ ℓ y)) :=
  rfl

/-- Characterization of `HyperplaneSeparates`. -/
@[simp, grind =]
lemma hyperplaneSeparates_iff (C₁ C₂ : Set E) (ℓ : E →ₗ[ℝ] ℝ) (α : ℝ) :
    HyperplaneSeparates C₁ C₂ ℓ α ↔
      ℓ ≠ 0 ∧ (∀ x ∈ C₁, ℓ x ≤ α) ∧ (∀ y ∈ C₂, α ≤ ℓ y) :=
  Iff.rfl

/-- A hyperplane `{x | ℓ x = α}` properly separates `C₁` and `C₂` if it separates them and
they are not both contained in the hyperplane itself. -/
@[expose]
def HyperplaneProperlySeparates (C₁ C₂ : Set E) (ℓ : E →ₗ[ℝ] ℝ) (α : ℝ) : Prop :=
  HyperplaneSeparates C₁ C₂ ℓ α ∧ ¬ ((∀ x ∈ C₁, ℓ x = α) ∧ (∀ y ∈ C₂, ℓ y = α))

/-- Definitional unfolding of `HyperplaneProperlySeparates`. -/
lemma hyperplaneProperlySeparates_def (C₁ C₂ : Set E) (ℓ : E →ₗ[ℝ] ℝ) (α : ℝ) :
    HyperplaneProperlySeparates C₁ C₂ ℓ α =
      (HyperplaneSeparates C₁ C₂ ℓ α ∧ ¬ ((∀ x ∈ C₁, ℓ x = α) ∧ (∀ y ∈ C₂, ℓ y = α))) :=
  rfl

/-- Characterization of `HyperplaneProperlySeparates`. -/
@[simp, grind =]
lemma hyperplaneProperlySeparates_iff (C₁ C₂ : Set E) (ℓ : E →ₗ[ℝ] ℝ) (α : ℝ) :
    HyperplaneProperlySeparates C₁ C₂ ℓ α ↔
      HyperplaneSeparates C₁ C₂ ℓ α ∧ ¬ ((∀ x ∈ C₁, ℓ x = α) ∧ (∀ y ∈ C₂, ℓ y = α)) :=
  Iff.rfl

end Separation

end

end Papers.arxiv_2206_00618
