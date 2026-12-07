module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr O. Smirnov, Aleksandra A.
   Caplieva, "The vector form of Kundu-Eckhaus equation and its simplest solutions",
   arXiv:2211.12895 (v2), https://arxiv.org/abs/2211.12895, DOI:
   https://doi.org/10.13108/2023-15-3-148. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Core Operators, Recurrence, and PDEs for the Vector Kundu–Eckhaus Hierarchy

Defines the canonical Lax operators, monodromy matrix, differential recurrence, stationary
Novikov equations, evolutionary integrable hierarchy, vector Kundu–Eckhaus PDE, Manakov system,
and one-phase reduction ODEs for `arXiv:2211.12895v2`.

## Main declarations

* `Papers.«arxiv-2211.12895».dt`, `dtt`, `dttt`, `dz`: partial-derivative operators on curried
  two-variable functions `ℝ → ℝ → E`.
* `Papers.«arxiv-2211.12895».IsScalarNLSSolution`, `IsScalarKunduEckhausSolution`: scalar
  nonlinear Schrödinger and Kundu–Eckhaus PDEs.
* `Papers.«arxiv-2211.12895».matrixJ`, `matrixQ`, `matrixU0`, `matrixU`: the $3 \times 3$ Lax
  matrices of the first spectral problem.
* `Papers.«arxiv-2211.12895».blockV0`, `matrixJn`, `matrixCn`, `IsLaxRecurrence`, `laxVk`,
  `monodromyMatrix`, `laxWk`: monodromy and auxiliary Lax operators.
* `Papers.«arxiv-2211.12895».IsStationaryEquation`, `IsHierarchyEquation`,
  `IsKunduEckhausSolution`, `IsManakovSolution`, `IsDiagonalReduction`: stationary and
  evolutionary equations of the vector Kundu–Eckhaus hierarchy.
* `Papers.«arxiv-2211.12895».IsReducedLinearODE`, `IsAppellSystem`, `IsUVSystem`,
  `IsWeierstrassODE`, `IsTwoGapODE`: one-phase reduction differential equations.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v2`):
  * Introduction (`\label{eq.Kundu}`, `\label{eq.Man}`): `IsScalarNLSSolution`,
    `IsScalarKunduEckhausSolution`, `IsManakovSolution`, `IsDiagonalReduction`.
  * Section 1 (`\label{lax.1}`–`\label{eq.rec}`): `matrixJ`, `matrixQ`, `matrixU0`, `matrixU`,
    `blockV0`, `matrixJn`, `IsLaxRecurrence`, `laxVk`, `monodromyMatrix`.
  * Section 2 (`\label{eq.stat}`–`\label{eq.man.new}`): `matrixCn`, `IsStationaryEquation`,
    `laxWk`, `IsHierarchyEquation`, `IsKunduEckhausSolution`.
  * Section 3 (`\label{wwpq.tt}`, `\label{eq.u12}`, `\label{eq.uv.t}`, `\label{eq.ut.n1}`,
    `\label{eq.stat.g2}`): `IsReducedLinearODE`, `IsAppellSystem`, `IsUVSystem`,
    `IsWeierstrassODE`, `IsTwoGapODE`.
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix

/-! ### Partial-derivative operators on curried functions -/

/-- First partial derivative with respect to the first real variable `t`. -/
noncomputable def dt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ → E) (t z : ℝ) : E :=
  deriv (fun τ ↦ f τ z) t

/-- Second partial derivative with respect to the first real variable `t`. -/
noncomputable def dtt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ → E) (t z : ℝ) : E :=
  deriv (fun τ ↦ dt f τ z) t

/-- Third partial derivative with respect to the first real variable `t`. -/
noncomputable def dttt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ → E) (t z : ℝ) : E :=
  deriv (fun τ ↦ dtt f τ z) t

/-- First partial derivative with respect to the second real variable `z`. -/
noncomputable def dz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ → E) (t z : ℝ) : E :=
  deriv (fun ζ ↦ f t ζ) z

theorem dt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ → E) (t z : ℝ) : dt f t z = deriv (fun τ ↦ f τ z) t := by rfl

theorem dtt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ → E) (t z : ℝ) : dtt f t z = deriv (fun τ ↦ dt f τ z) t := by rfl

theorem dttt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ → E) (t z : ℝ) : dttt f t z = deriv (fun τ ↦ dtt f τ z) t := by rfl

theorem dz_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ → E) (t z : ℝ) : dz f t z = deriv (fun ζ ↦ f t ζ) z := by rfl

/-! ### Scalar NLS and Kundu–Eckhaus equations (Introduction) -/

/-- The scalar nonlinear Schrödinger equation `i p_z + p_{tt} - 2 σ |p|² p = 0`. -/
def IsScalarNLSSolution (σ : ℝ) (p : ℝ → ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry p) ∧
  ∀ t z,
    Complex.I * dz p t z + dtt p t z - 2 * (σ : ℂ) * (Complex.normSq (p t z) : ℂ) * p t z = 0

/-- The scalar Kundu–Eckhaus equation
`i p_z + p_{tt} - 2 σ |p|² p + α² |p|⁴ p + 2 i α ∂_t(|p|²) p = 0`. -/
def IsScalarKunduEckhausSolution (σ α : ℝ) (p : ℝ → ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry p) ∧
  ∀ t z,
    let nsq : ℝ → ℝ → ℂ := fun τ ζ ↦ (Complex.normSq (p τ ζ) : ℂ)
    Complex.I * dz p t z + dtt p t z - 2 * (σ : ℂ) * nsq t z * p t z +
      (α : ℂ) ^ 2 * nsq t z ^ 2 * p t z +
      2 * Complex.I * (α : ℂ) * dt nsq t z * p t z = 0

theorem isScalarNLSSolution_def (σ : ℝ) (p : ℝ → ℝ → ℂ) :
    IsScalarNLSSolution σ p =
      (ContDiff ℝ 2 (Function.uncurry p) ∧
       ∀ t z,
         Complex.I * dz p t z + dtt p t z -
           2 * (σ : ℂ) * (Complex.normSq (p t z) : ℂ) * p t z = 0) := by rfl

theorem isScalarKunduEckhausSolution_def (σ α : ℝ) (p : ℝ → ℝ → ℂ) :
    IsScalarKunduEckhausSolution σ α p =
      (ContDiff ℝ 2 (Function.uncurry p) ∧
       ∀ t z,
         let nsq : ℝ → ℝ → ℂ := fun τ ζ ↦ (Complex.normSq (p τ ζ) : ℂ)
         Complex.I * dz p t z + dtt p t z - 2 * (σ : ℂ) * nsq t z * p t z +
           (α : ℂ) ^ 2 * nsq t z ^ 2 * p t z +
           2 * Complex.I * (α : ℂ) * dt nsq t z * p t z = 0) := by rfl

/-! ### Lax operators and monodromy matrix (Section 1) -/

/-- Diagonal matrix `J = (1 / 3) * diag(2, -1, -1)` in the $3 \times 3$ Lax operator. -/
noncomputable def matrixJ : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then (2 : ℂ) / 3 else (-1 : ℂ) / 3) else 0

/-- Potential matrix `Q` with top-right row `p^t` and bottom-left column `-q`. -/
def matrixQ (p q : Fin 2 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases 0 p j)
      (fun i' ↦ Fin.cases (-q i') (fun _ ↦ 0) j)
      i

/-- Unperturbed Lax matrix `U₀(λ) = -λ J + Q`. -/
noncomputable def matrixU0 (lam : ℂ) (p q : Fin 2 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (-lam) • matrixJ + matrixQ p q

/-- Full Lax matrix `U(λ, r) = U₀(λ) + r J`. -/
noncomputable def matrixU (lam r : ℂ) (p q : Fin 2 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  matrixU0 lam p q + r • matrixJ

/-- Block matrix `V_k^0` with top-left `-Ff`, top-right `H^t`, bottom-left `G`,
and bottom-right `F`. -/
def blockV0 (Ff : ℂ) (H G : Fin 2 → ℂ)
    (F : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases (-Ff) H j)
      (fun i' ↦ Fin.cases (G i') (fun j' ↦ F i' j') j)
      i

/-- Constant matrix `J_n` appearing in the polynomial monodromy matrix of order `n`. -/
def matrixJn (n : ℕ) (c : ℕ → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases (-c (n + 1) - c (n + 2)) (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦
        Fin.cases (Fin.cases (c (n + 1)) (fun _ ↦ c (n + 3)) j')
          (fun _ ↦ Fin.cases (c (n + 4)) (fun _ ↦ c (n + 2)) j') i') j)
      i

/-- Constant $2 \times 2$ matrix `C_n` appearing in the $n$-th stationary equations. -/
def matrixCn (n : ℕ) (c : ℕ → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases (2 * c (n + 1) + c (n + 2)) (fun _ ↦ c (n + 3)) j)
      (fun _ ↦ Fin.cases (c (n + 4)) (fun _ ↦ c (n + 1) + 2 * c (n + 2)) j)
      i

theorem matrixJ_def : matrixJ = Matrix.of fun i j : Fin 3 ↦
    if i = j then (if i = 0 then (2 : ℂ) / 3 else (-1 : ℂ) / 3) else 0 := by rfl

@[simp, grind =]
theorem matrixJ_apply (i j : Fin 3) :
    matrixJ i j = if i = j then (if i = 0 then (2 : ℂ) / 3 else (-1 : ℂ) / 3) else 0 := by rfl

theorem matrixQ_def (p q : Fin 2 → ℂ) : matrixQ p q = Matrix.of fun i j ↦
    Fin.cases (Fin.cases 0 p j) (fun i' ↦ Fin.cases (-q i') (fun _ ↦ 0) j) i := by rfl

@[simp, grind =]
theorem matrixQ_apply (p q : Fin 2 → ℂ) (i j : Fin 3) :
    matrixQ p q i j =
      Fin.cases (Fin.cases 0 p j) (fun i' ↦ Fin.cases (-q i') (fun _ ↦ 0) j) i := by rfl

theorem matrixU0_def (lam : ℂ) (p q : Fin 2 → ℂ) :
    matrixU0 lam p q = (-lam) • matrixJ + matrixQ p q := by rfl

@[simp, grind =]
theorem matrixU0_apply (lam : ℂ) (p q : Fin 2 → ℂ) (i j : Fin 3) :
    matrixU0 lam p q i j = (-lam) * matrixJ i j + matrixQ p q i j := by rfl

theorem matrixU_def (lam r : ℂ) (p q : Fin 2 → ℂ) :
    matrixU lam r p q = matrixU0 lam p q + r • matrixJ := by rfl

@[simp, grind =]
theorem matrixU_apply (lam r : ℂ) (p q : Fin 2 → ℂ) (i j : Fin 3) :
    matrixU lam r p q i j = matrixU0 lam p q i j + r * matrixJ i j := by rfl

theorem blockV0_def (Ff : ℂ) (H G : Fin 2 → ℂ) (F : Matrix (Fin 2) (Fin 2) ℂ) :
    blockV0 Ff H G F = Matrix.of fun i j ↦
      Fin.cases (Fin.cases (-Ff) H j) (fun i' ↦ Fin.cases (G i') (fun j' ↦ F i' j') j) i := by rfl

@[simp, grind =]
theorem blockV0_apply (Ff : ℂ) (H G : Fin 2 → ℂ) (F : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 3) :
    blockV0 Ff H G F i j =
      Fin.cases (Fin.cases (-Ff) H j) (fun i' ↦ Fin.cases (G i') (fun j' ↦ F i' j') j) i := by rfl

theorem matrixJn_def (n : ℕ) (c : ℕ → ℂ) :
    matrixJn n c = Matrix.of fun i j ↦
      Fin.cases
        (Fin.cases (-c (n + 1) - c (n + 2)) (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦
          Fin.cases (Fin.cases (c (n + 1)) (fun _ ↦ c (n + 3)) j')
            (fun _ ↦ Fin.cases (c (n + 4)) (fun _ ↦ c (n + 2)) j') i') j)
        i := by rfl

@[simp, grind =]
theorem matrixJn_apply (n : ℕ) (c : ℕ → ℂ) (i j : Fin 3) :
    matrixJn n c i j =
      Fin.cases
        (Fin.cases (-c (n + 1) - c (n + 2)) (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦
          Fin.cases (Fin.cases (c (n + 1)) (fun _ ↦ c (n + 3)) j')
            (fun _ ↦ Fin.cases (c (n + 4)) (fun _ ↦ c (n + 2)) j') i') j)
        i := by rfl

theorem matrixCn_def (n : ℕ) (c : ℕ → ℂ) :
    matrixCn n c = Matrix.of fun i j ↦
      Fin.cases
        (Fin.cases (2 * c (n + 1) + c (n + 2)) (fun _ ↦ c (n + 3)) j)
        (fun _ ↦ Fin.cases (c (n + 4)) (fun _ ↦ c (n + 1) + 2 * c (n + 2)) j)
        i := by rfl

@[simp, grind =]
theorem matrixCn_apply (n : ℕ) (c : ℕ → ℂ) (i j : Fin 2) :
    matrixCn n c i j =
      Fin.cases
        (Fin.cases (2 * c (n + 1) + c (n + 2)) (fun _ ↦ c (n + 3)) j)
        (fun _ ↦ Fin.cases (c (n + 4)) (fun _ ↦ c (n + 1) + 2 * c (n + 2)) j)
        i := by rfl

/-- Differential recurrence relation for the Lax block sequence `(H_k, G_k, F_k)` (`k ≥ 1`)
associated with potentials `p, q : ℝ → (Fin 2 → ℂ)` and functional parameter `r : ℝ → ℂ`. -/
structure IsLaxRecurrence (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ)
    (H G : ℕ → ℝ → Fin 2 → ℂ) (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  /-- `p` is differentiable everywhere on `ℝ`. -/
  diff_p : Differentiable ℝ p
  /-- `q` is differentiable everywhere on `ℝ`. -/
  diff_q : Differentiable ℝ q
  /-- Each `H k` (`k ≥ 1`) is differentiable everywhere on `ℝ`. -/
  diff_H : ∀ k ≥ 1, Differentiable ℝ (H k)
  /-- Each `G k` (`k ≥ 1`) is differentiable everywhere on `ℝ`. -/
  diff_G : ∀ k ≥ 1, Differentiable ℝ (G k)
  /-- Each `F k` (`k ≥ 1`) is differentiable everywhere on `ℝ`. -/
  diff_F : ∀ k ≥ 1, Differentiable ℝ (F k)
  /-- Base formula `H₁ = i p' + r p`. -/
  h_one : ∀ t, H 1 t = Complex.I • deriv p t + r t • p t
  /-- Base formula `G₁ = i q' - r q`. -/
  g_one : ∀ t, G 1 t = Complex.I • deriv q t - r t • q t
  /-- Base formula `F₁ = q p^t`. -/
  f_one : ∀ t, F 1 t = Matrix.vecMulVec (q t) (p t)
  /-- Differential relation `i F_k' = G_k p^t + q H_k^t` for all `k ≥ 1`. -/
  f_deriv : ∀ k ≥ 1, ∀ t,
    Complex.I • deriv (F k) t =
      Matrix.vecMulVec (G k t) (p t) + Matrix.vecMulVec (q t) (H k t)
  /-- Inductive relation `H_{k+1} = i H_k' + r H_k + (F_k^t + (Tr F_k) I) p` for `k ≥ 1`. -/
  h_succ : ∀ k ≥ 1, ∀ t,
    H (k + 1) t = Complex.I • deriv (H k) t + r t • H k t +
      ((F k t)ᵀ + (Matrix.trace (F k t)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ p t
  /-- Inductive relation `G_{k+1} = -i G_k' + r G_k - (F_k + (Tr F_k) I) q` for `k ≥ 1`. -/
  g_succ : ∀ k ≥ 1, ∀ t,
    G (k + 1) t = -Complex.I • deriv (G k) t + r t • G k t -
      (F k t + (Matrix.trace (F k t)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ q t

/-- Inductive matrix polynomials `V_k(λ, t)` with `V₀ = U₀` and `V_{k+1} = λ V_k + V_{k+1}^0`. -/
noncomputable def laxVk (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) : ℕ → ℂ → ℝ → Matrix (Fin 3) (Fin 3) ℂ
  | 0, lam, t => matrixU0 lam (p t) (q t)
  | k + 1, lam, t =>
      lam • laxVk p q H G F k lam t +
        blockV0 (Matrix.trace (F (k + 1) t)) (H (k + 1) t) (G (k + 1) t) (F (k + 1) t)

/-- Polynomial monodromy matrix `M(λ, t) = V_n + ∑_{k=1}^{n-1} c_k V_{n-k} + c_n U₀ + J_n`. -/
noncomputable def monodromyMatrix (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (c : ℕ → ℂ)
    (lam : ℂ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  laxVk p q H G F n lam t +
    (∑ k ∈ Finset.Icc 1 (n - 1), c k • laxVk p q H G F (n - k) lam t) +
    c n • matrixU0 lam (p t) (q t) + matrixJn n c

/-- Second Lax operator matrix `W_k(λ, t) = V_k(λ, t) + r_k(t) J`. -/
noncomputable def laxWk (p q : ℝ → Fin 2 → ℂ) (rk : ℝ → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) (lam : ℂ) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  laxVk p q H G F k lam t + rk t • matrixJ

@[simp, grind =]
theorem laxVk_zero (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ) (t : ℝ) :
    laxVk p q H G F 0 lam t = matrixU0 lam (p t) (q t) := by rfl

@[simp, grind =]
theorem laxVk_succ (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) (lam : ℂ) (t : ℝ) :
    laxVk p q H G F (k + 1) lam t =
      lam • laxVk p q H G F k lam t +
        blockV0 (Matrix.trace (F (k + 1) t)) (H (k + 1) t) (G (k + 1) t) (F (k + 1) t) := by rfl

theorem monodromyMatrix_def (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (c : ℕ → ℂ)
    (lam : ℂ) (t : ℝ) :
    monodromyMatrix p q H G F n c lam t =
      laxVk p q H G F n lam t +
        (∑ k ∈ Finset.Icc 1 (n - 1), c k • laxVk p q H G F (n - k) lam t) +
        c n • matrixU0 lam (p t) (q t) + matrixJn n c := by rfl

theorem laxWk_def (p q : ℝ → Fin 2 → ℂ) (rk : ℝ → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) (lam : ℂ) (t : ℝ) :
    laxWk p q rk H G F k lam t = laxVk p q H G F k lam t + rk t • matrixJ := by rfl

/-! ### Stationary and evolutionary equations (Section 2) -/

/-- The `n`-th stationary Novikov equations for `(p, q)` with constants `c`. -/
def IsStationaryEquation (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (n : ℕ) (c : ℕ → ℂ) : Prop :=
  ∀ t,
    H (n + 1) t + (∑ k ∈ Finset.Icc 1 n, c k • H (n + 1 - k) t) +
      (matrixCn n c)ᵀ *ᵥ p t = 0 ∧
    G (n + 1) t + (∑ k ∈ Finset.Icc 1 n, c k • G (n + 1 - k) t) -
      matrixCn n c *ᵥ q t = 0

/-- The `k`-th evolutionary system in the hierarchy for curried potentials `p, q`
and functional parameters `r, rk`. -/
def IsHierarchyEquation (p q : ℝ → ℝ → Fin 2 → ℂ) (r rk : ℝ → ℝ → ℂ)
    (H G : ℝ → ℕ → ℝ → Fin 2 → ℂ) (k : ℕ) : Prop :=
  (∀ z, Differentiable ℝ (fun t ↦ p t z) ∧ Differentiable ℝ (fun t ↦ q t z)) ∧
  (∀ t, Differentiable ℝ (fun z ↦ p t z) ∧ Differentiable ℝ (fun z ↦ q t z)) ∧
  (∀ z, Differentiable ℝ (fun t ↦ r t z) ∧ Differentiable ℝ (fun t ↦ rk t z)) ∧
  (∀ t, Differentiable ℝ (fun z ↦ r t z) ∧ Differentiable ℝ (fun z ↦ rk t z)) ∧
  (∀ t z,
    Complex.I • dz p t z = H z (k + 1) t - rk t z • p t z ∧
    Complex.I • dz q t z = G z (k + 1) t + rk t z • q t z ∧
    dz r t z = dt rk t z)

/-- The vector derivative nonlinear Schrödinger system (`k = 1` of the Kundu–Eckhaus hierarchy)
for potentials `p, q : ℝ → ℝ → (Fin 2 → ℂ)` and coupling parameter `α : ℂ`. -/
def IsKunduEckhausSolution (α : ℂ) (p q : ℝ → ℝ → Fin 2 → ℂ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry p) ∧
  ContDiff ℝ 2 (Function.uncurry q) ∧
  ∀ t z,
    let pq := dotProduct (p t z) (q t z)
    let pt := dt p t z
    let ptt := dtt p t z
    let pz := dz p t z
    let qt := dt q t z
    let qtt := dtt q t z
    let qz := dz q t z
    Complex.I • pz =
      -ptt + (2 * Complex.I * α * pq) • pt +
        (2 * pq - α ^ 2 * pq ^ 2 + 2 * Complex.I * α * dotProduct (p t z) qt) • p t z ∧
    Complex.I • qz =
      qtt + (2 * Complex.I * α * pq) • qt -
        (2 * pq - α ^ 2 * pq ^ 2 - 2 * Complex.I * α * dotProduct pt (q t z)) • q t z

/-- The Manakov system (`α = 0` specialization of the vector Kundu–Eckhaus system). -/
def IsManakovSolution (p q : ℝ → ℝ → Fin 2 → ℂ) : Prop :=
  IsKunduEckhausSolution 0 p q

/-- Involution reduction `q = diag(σ₁, σ₂) p^*` relating `q` and complex conjugate `p^*`. -/
def IsDiagonalReduction (σ₁ σ₂ : ℝ) (p q : ℝ → ℝ → Fin 2 → ℂ) : Prop :=
  ∀ t z, q t z 0 = (σ₁ : ℂ) * star (p t z 0) ∧ q t z 1 = (σ₂ : ℂ) * star (p t z 1)

theorem isStationaryEquation_def (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (n : ℕ) (c : ℕ → ℂ) :
    IsStationaryEquation p q H G n c =
      ∀ t,
        H (n + 1) t + (∑ k ∈ Finset.Icc 1 n, c k • H (n + 1 - k) t) +
          (matrixCn n c)ᵀ *ᵥ p t = 0 ∧
        G (n + 1) t + (∑ k ∈ Finset.Icc 1 n, c k • G (n + 1 - k) t) -
          matrixCn n c *ᵥ q t = 0 := by rfl

theorem isHierarchyEquation_def (p q : ℝ → ℝ → Fin 2 → ℂ) (r rk : ℝ → ℝ → ℂ)
    (H G : ℝ → ℕ → ℝ → Fin 2 → ℂ) (k : ℕ) :
    IsHierarchyEquation p q r rk H G k =
      ((∀ z, Differentiable ℝ (fun t ↦ p t z) ∧ Differentiable ℝ (fun t ↦ q t z)) ∧
       (∀ t, Differentiable ℝ (fun z ↦ p t z) ∧ Differentiable ℝ (fun z ↦ q t z)) ∧
       (∀ z, Differentiable ℝ (fun t ↦ r t z) ∧ Differentiable ℝ (fun t ↦ rk t z)) ∧
       (∀ t, Differentiable ℝ (fun z ↦ r t z) ∧ Differentiable ℝ (fun z ↦ rk t z)) ∧
       (∀ t z,
         Complex.I • dz p t z = H z (k + 1) t - rk t z • p t z ∧
         Complex.I • dz q t z = G z (k + 1) t + rk t z • q t z ∧
         dz r t z = dt rk t z)) := by rfl

theorem isKunduEckhausSolution_def (α : ℂ) (p q : ℝ → ℝ → Fin 2 → ℂ) :
    IsKunduEckhausSolution α p q =
      (ContDiff ℝ 2 (Function.uncurry p) ∧
       ContDiff ℝ 2 (Function.uncurry q) ∧
       ∀ t z,
         let pq := dotProduct (p t z) (q t z)
         let pt := dt p t z
         let ptt := dtt p t z
         let pz := dz p t z
         let qt := dt q t z
         let qtt := dtt q t z
         let qz := dz q t z
         Complex.I • pz =
           -ptt + (2 * Complex.I * α * pq) • pt +
             (2 * pq - α ^ 2 * pq ^ 2 + 2 * Complex.I * α * dotProduct (p t z) qt) • p t z ∧
         Complex.I • qz =
           qtt + (2 * Complex.I * α * pq) • qt -
             (2 * pq - α ^ 2 * pq ^ 2 -
               2 * Complex.I * α * dotProduct pt (q t z)) • q t z) := by rfl

theorem isManakovSolution_def (p q : ℝ → ℝ → Fin 2 → ℂ) :
    IsManakovSolution p q = IsKunduEckhausSolution 0 p q := by rfl

theorem isDiagonalReduction_def (σ₁ σ₂ : ℝ) (p q : ℝ → ℝ → Fin 2 → ℂ) :
    IsDiagonalReduction σ₁ σ₂ p q =
      ∀ t z, q t z 0 = (σ₁ : ℂ) * star (p t z 0) ∧ q t z 1 = (σ₂ : ℂ) * star (p t z 1) := by rfl

/-! ### One-phase reduction ODEs (Section 3) -/

/-- Reduced linear second-order ODE system satisfied by gauge-transformed amplitudes
`hp₁, hp₂, hq₁, hq₂ : ℝ → ℂ`. -/
def IsReducedLinearODE (c₁ c₂ c₃ : ℂ) (hp₁ hp₂ hq₁ hq₂ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 hp₁ ∧ ContDiff ℝ 2 hp₂ ∧ ContDiff ℝ 2 hq₁ ∧ ContDiff ℝ 2 hq₂ ∧
  ∀ t,
    let S := hp₁ t * hq₁ t + hp₂ t * hq₂ t
    let κ₁ := 2 * S + 2 * c₂ + c₃ - c₁ ^ 2 / 4
    let κ₂ := 2 * S + c₂ + 2 * c₃ - c₁ ^ 2 / 4
    deriv (deriv hp₁) t = κ₁ * hp₁ t ∧
    deriv (deriv hp₂) t = κ₂ * hp₂ t ∧
    deriv (deriv hq₁) t = κ₁ * hq₁ t ∧
    deriv (deriv hq₂) t = κ₂ * hq₂ t

/-- Appell's coupled third-order ODE system for `u₁ = hp₁ hq₁` and `u₂ = hp₂ hq₂`. -/
def IsAppellSystem (c₁ c₂ c₃ : ℂ) (u₁ u₂ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 3 u₁ ∧ ContDiff ℝ 3 u₂ ∧
  ∀ t,
    let u₁' := deriv u₁ t
    let u₂' := deriv u₂ t
    let u₁''' := deriv (deriv (deriv u₁)) t
    let u₂''' := deriv (deriv (deriv u₂)) t
    u₁''' - (8 * u₁ t + 8 * u₂ t + 8 * c₂ + 4 * c₃ - c₁ ^ 2) * u₁' -
      4 * (u₁' + u₂') * u₁ t = 0 ∧
    u₂''' - (8 * u₁ t + 8 * u₂ t + 4 * c₂ + 8 * c₃ - c₁ ^ 2) * u₂' -
      4 * (u₁' + u₂') * u₂ t = 0

/-- Coupled `(u, v)` third-order ODE system with `u = u₁ + u₂` and `v = u₁ - u₂`. -/
def IsUVSystem (c₁ c₂ c₃ : ℂ) (u v : ℝ → ℂ) : Prop :=
  ContDiff ℝ 3 u ∧ ContDiff ℝ 3 v ∧
  ∀ t,
    let u' := deriv u t
    let v' := deriv v t
    let u''' := deriv (deriv (deriv u)) t
    let v''' := deriv (deriv (deriv v)) t
    u''' + (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 12 * u t) * u' = 2 * (c₂ - c₃) * v' ∧
    v''' + (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 8 * u t) * v' = 2 * (c₂ - c₃ + 2 * v t) * u'

/-- First-order Weierstrass elliptic ODE `(u')² = 4 u³ - (c₁² - 6c₂ - 6c₃) u² + 2 ĉ₁ u + ĉ₂`. -/
def IsWeierstrassODE (c₁ c₂ c₃ hc₁ hc₂ : ℂ) (u : ℝ → ℂ) : Prop :=
  Differentiable ℝ u ∧
  ∀ t,
    deriv u t ^ 2 =
      4 * u t ^ 3 - (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u t ^ 2 + 2 * hc₁ * u t + hc₂

/-- Fourth-order stationary two-gap ODE `I₂ + 2 A I₁ + (A² - 4 B² + 8 C₁ B) u + C₂ = 0`
where `I₁ = u'' - 6 u²` and `I₂ = u'''' - 20 u u'' - 10 (u')² + 40 u³`. -/
def IsTwoGapODE (A B C₁ C₂ : ℂ) (u : ℝ → ℂ) : Prop :=
  ContDiff ℝ 4 u ∧
  ∀ t,
    let ut := deriv u t
    let utt := deriv (deriv u) t
    let utttt := deriv (deriv (deriv (deriv u))) t
    let I₁ := utt - 6 * u t ^ 2
    let I₂ := utttt - 20 * u t * utt - 10 * ut ^ 2 + 40 * u t ^ 3
    I₂ + 2 * A * I₁ + (A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B) * u t + C₂ = 0

theorem isReducedLinearODE_def (c₁ c₂ c₃ : ℂ) (hp₁ hp₂ hq₁ hq₂ : ℝ → ℂ) :
    IsReducedLinearODE c₁ c₂ c₃ hp₁ hp₂ hq₁ hq₂ =
      (ContDiff ℝ 2 hp₁ ∧ ContDiff ℝ 2 hp₂ ∧ ContDiff ℝ 2 hq₁ ∧ ContDiff ℝ 2 hq₂ ∧
       ∀ t,
         let S := hp₁ t * hq₁ t + hp₂ t * hq₂ t
         let κ₁ := 2 * S + 2 * c₂ + c₃ - c₁ ^ 2 / 4
         let κ₂ := 2 * S + c₂ + 2 * c₃ - c₁ ^ 2 / 4
         deriv (deriv hp₁) t = κ₁ * hp₁ t ∧
         deriv (deriv hp₂) t = κ₂ * hp₂ t ∧
         deriv (deriv hq₁) t = κ₁ * hq₁ t ∧
         deriv (deriv hq₂) t = κ₂ * hq₂ t) := by rfl

theorem isAppellSystem_def (c₁ c₂ c₃ : ℂ) (u₁ u₂ : ℝ → ℂ) :
    IsAppellSystem c₁ c₂ c₃ u₁ u₂ =
      (ContDiff ℝ 3 u₁ ∧ ContDiff ℝ 3 u₂ ∧
       ∀ t,
         let u₁' := deriv u₁ t
         let u₂' := deriv u₂ t
         let u₁''' := deriv (deriv (deriv u₁)) t
         let u₂''' := deriv (deriv (deriv u₂)) t
         u₁''' - (8 * u₁ t + 8 * u₂ t + 8 * c₂ + 4 * c₃ - c₁ ^ 2) * u₁' -
           4 * (u₁' + u₂') * u₁ t = 0 ∧
         u₂''' - (8 * u₁ t + 8 * u₂ t + 4 * c₂ + 8 * c₃ - c₁ ^ 2) * u₂' -
           4 * (u₁' + u₂') * u₂ t = 0) := by rfl

theorem isUVSystem_def (c₁ c₂ c₃ : ℂ) (u v : ℝ → ℂ) :
    IsUVSystem c₁ c₂ c₃ u v =
      (ContDiff ℝ 3 u ∧ ContDiff ℝ 3 v ∧
       ∀ t,
         let u' := deriv u t
         let v' := deriv v t
         let u''' := deriv (deriv (deriv u)) t
         let v''' := deriv (deriv (deriv v)) t
         u''' + (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 12 * u t) * u' = 2 * (c₂ - c₃) * v' ∧
         v''' + (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 8 * u t) * v' = 2 * (c₂ - c₃ + 2 * v t) * u') := by rfl

theorem isWeierstrassODE_def (c₁ c₂ c₃ hc₁ hc₂ : ℂ) (u : ℝ → ℂ) :
    IsWeierstrassODE c₁ c₂ c₃ hc₁ hc₂ u =
      (Differentiable ℝ u ∧
       ∀ t,
         deriv u t ^ 2 =
           4 * u t ^ 3 - (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u t ^ 2 +
             2 * hc₁ * u t + hc₂) := by rfl

theorem isTwoGapODE_def (A B C₁ C₂ : ℂ) (u : ℝ → ℂ) :
    IsTwoGapODE A B C₁ C₂ u =
      (ContDiff ℝ 4 u ∧
       ∀ t,
         let ut := deriv u t
         let utt := deriv (deriv u) t
         let utttt := deriv (deriv (deriv (deriv u))) t
         let I₁ := utt - 6 * u t ^ 2
         let I₂ := utttt - 20 * u t * utt - 10 * ut ^ 2 + 40 * u t ^ 3
         I₂ + 2 * A * I₁ + (A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B) * u t + C₂ = 0) := by rfl

end Papers.arxiv_2211_12895
