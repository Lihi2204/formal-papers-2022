module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Varre, Nicolas Flammarion,
   "Accelerated SGD for Non-Strongly-Convex Least Squares", arXiv:2203.01744 (v1),
   https://arxiv.org/abs/2203.01744. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Stochastic Nesterov Acceleration Setup for Least Squares

This module formalizes the mathematical setup, stochastic first-order oracle, Nesterov accelerated
stochastic gradient descent (AcSGD) recursion, time-rescaled block-matrix dynamics, and
distributional moment assumptions for non-strongly-convex least-squares regression in Lean under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2203.01744».Vec`, `Papers.«arxiv-2203.01744».Mat`,
  `Papers.«arxiv-2203.01744».BlockVec`, `Papers.«arxiv-2203.01744».BlockMat`: Euclidean feature
  vectors, covariance matrices, and $2d$-dimensional rescaled state spaces.
- `Papers.«arxiv-2203.01744».popRisk`, `Papers.«arxiv-2203.01744».covMatrix`,
  `Papers.«arxiv-2203.01744».noiseEta`: population least-squares risk, feature covariance matrix,
  and additive residual noise at an optimum.
- `Papers.«arxiv-2203.01744».HasFourthMoment`, `Papers.«arxiv-2203.01744».HasNoiseCovariance`,
  `Papers.«arxiv-2203.01744».HasStatConditionNumber`,
  `Papers.«arxiv-2203.01744».HasUniformKurtosis`: Assumptions 1–4 on fourth moments, noise level,
  statistical condition number, and uniform kurtosis.
- `Papers.«arxiv-2203.01744».sgdGrad`, `Papers.«arxiv-2203.01744».minibatchGrad`,
  `Papers.«arxiv-2203.01744».acsgdX`, `Papers.«arxiv-2203.01744».acsgdY`,
  `Papers.«arxiv-2203.01744».acsgdZ`, `Papers.«arxiv-2203.01744».acsgdAvg`: stochastic gradient
  oracles, AcSGD three-sequence recursion, and tail-weighted average estimator.
- `Papers.«arxiv-2203.01744».rescaledU`, `Papers.«arxiv-2203.01744».rescaledV`,
  `Papers.«arxiv-2203.01744».rescaledW`, `Papers.«arxiv-2203.01744».rescaledTheta`,
  `Papers.«arxiv-2203.01744».randJ`, `Papers.«arxiv-2203.01744».randEps`: time-rescaled iterates
  and linear random-matrix recursion.

## Source correspondence

- Section 2 (`\label{sec:setup}`): population risk, covariance matrix $\mathbf{H}$, Assumptions 1–3
  (`\label{asmp:fourth-moment}`, `\label{asmp:noise-covariance}`,
  `\label{asmp:stat-condition-number}`), AcSGD (`\label{alg:nesterov}`, Eqs. (4a)–(4c)),
  weighted average estimator (`\label{eq:estimator}`, Eq. (5)), and stochastic gradient oracle
  (`\label{eq:SGD-oracle}`, Eq. (6)).
- Section 3 (`\label{sec:convav}`): mini-batch stochastic gradient oracle (`\label{eq:minibatch}`,
  Eq. (7)).
- Section 4 (`\label{sec:last-iterate}`): Assumption 4 (`\label{asmp:uniform-kurtosis}`) and its
  implications for Assumptions 1 and 3.
- Appendix A.1–A.2 (`\label{subsec:prelim}`, `\label{app:rescaling}`): additive/multiplicative noise
  decomposition (`\label{eq:eta}`, `\label{eq:SGD-oracle-eta}`), time-rescaled recursion
  (`\label{eq:app-matrix-rec}`), and excess-risk quadratic-form identities
  (`\label{eq:excessRisk}`, `\label{eq:excessrisk_in_thet}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_01744

open Matrix MeasureTheory
open scoped RealInnerProductSpace

/-! ### Euclidean Vectors, Matrices, Block Matrices, Outer Products & Expectations -/

/-- The $d$-dimensional Euclidean space $\mathbb{R}^d$. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The space of $d \times d$ real matrices. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- The block index type $\mathrm{Fin}\,d \oplus \mathrm{Fin}\,d$ for $2d$-dimensional block vectors
and matrices. -/
abbrev BlockIdx (d : ℕ) := Fin d ⊕ Fin d

/-- The space of $2d \times 2d$ real block matrices indexed by `BlockIdx d`. -/
abbrev BlockMat (d : ℕ) := Matrix (BlockIdx d) (BlockIdx d) ℝ

/-- The space of $2d$-dimensional real block vectors indexed by `BlockIdx d`. -/
abbrev BlockVec (d : ℕ) := BlockIdx d → ℝ

/-- Action of a $d \times d$ matrix on a Euclidean vector in $\mathbb{R}^d$. -/
def matVec {d : ℕ} (M : Mat d) (x : Vec d) : Vec d :=
  WithLp.toLp 2 (M *ᵥ x.ofLp)

/-- Quadratic form $\langle x, M x \rangle$ associated with a matrix $M$ on $\mathbb{R}^d$. -/
def quadForm {d : ℕ} (M : Mat d) (x : Vec d) : ℝ :=
  inner ℝ x (matVec M x)

/-- Rank-one outer product $x \otimes y = x y^\top$ of two Euclidean vectors in $\mathbb{R}^d$. -/
def outer {d : ℕ} (x y : Vec d) : Mat d :=
  Matrix.of (fun i j ↦ x i * y j)

/-- Concatenation of two vectors $v, w \in \mathbb{R}^d$ into a block vector
$\begin{bmatrix} v \\ w \end{bmatrix} \in \mathbb{R}^{2d}$. -/
def toBlockVec {d : ℕ} (v w : Vec d) : BlockVec d :=
  Sum.elim v.ofLp w.ofLp

/-- Rank-one outer product $\theta_1 \otimes \theta_2 = \theta_1 \theta_2^\top$ of two block
vectors. -/
def outerBlock {d : ℕ} (θ₁ θ₂ : BlockVec d) : BlockMat d :=
  Matrix.of (fun i j ↦ θ₁ i * θ₂ j)

/-- Frobenius inner product $\langle A, B \rangle = \mathrm{Tr}(A^\top B)$ on square real
matrices. -/
def frobInner {n : Type*} [Fintype n] (A B : Matrix n n ℝ) : ℝ :=
  (Aᵀ * B).trace

/-- Kronecker product $P \otimes_k Q$ of a $2 \times 2$ matrix $P$ and a $d \times d$ matrix $Q$,
represented as a $2 \times 2$ block matrix with $d \times d$ blocks $P_{ij} Q$. -/
def kron2 {d : ℕ} (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Mat d) : BlockMat d :=
  Matrix.fromBlocks (P 0 0 • Q) (P 0 1 • Q) (P 1 0 • Q) (P 1 1 • Q)

/-- Loewner partial order $A \preccurlyeq B$ on square real matrices, defined by positive
semidefiniteness of $B - A$. -/
def LoewnerLE {n : Type*} (A B : Matrix n n ℝ) : Prop :=
  (B - A).PosSemidef

/-- Coordinatewise Bochner expectation of a random Euclidean vector with respect to a measure
$\mu$. -/
noncomputable def expectVec {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (v : Ω → Vec d) : Vec d :=
  WithLp.toLp 2 (fun i ↦ ∫ ω, v ω i ∂μ)

/-- Entrywise Bochner expectation of a random square matrix with respect to a measure $\mu$. -/
noncomputable def expectMat {n : Type*} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of (fun i j ↦ ∫ ω, F ω i j ∂μ)

/-- Coordinatewise integrability of a random Euclidean vector with respect to $\mu$. -/
def VecIntegrable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (v : Ω → Vec d) : Prop :=
  ∀ i, Integrable (fun ω ↦ v ω i) μ

/-- Entrywise integrability of a random square matrix with respect to $\mu$. -/
def MatIntegrable {n : Type*} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → Matrix n n ℝ) : Prop :=
  ∀ i j, Integrable (fun ω ↦ F ω i j) μ

@[simp, grind =]
theorem matVec_apply {d : ℕ} (M : Mat d) (x : Vec d) (i : Fin d) :
    matVec M x i = (M *ᵥ x.ofLp) i := rfl

@[simp]
theorem matVec_zero {d : ℕ} (M : Mat d) : matVec M 0 = 0 := by ext i; simp [matVec]

@[simp]
theorem matVec_add {d : ℕ} (M : Mat d) (x y : Vec d) :
    matVec M (x + y) = matVec M x + matVec M y := by ext i; simp [matVec, mulVec_add]

@[simp]
theorem matVec_sub {d : ℕ} (M : Mat d) (x y : Vec d) :
    matVec M (x - y) = matVec M x - matVec M y := by ext i; simp [matVec, mulVec_sub]

@[simp]
theorem matVec_smul {d : ℕ} (M : Mat d) (c : ℝ) (x : Vec d) :
    matVec M (c • x) = c • matVec M x := by ext i; simp [matVec, mulVec_smul]

@[simp]
theorem matVec_one {d : ℕ} (x : Vec d) : matVec (1 : Mat d) x = x := by ext i; simp [matVec]

theorem matVec_sub_left {d : ℕ} (M N : Mat d) (x : Vec d) :
    matVec (M - N) x = matVec M x - matVec N x := by ext i; simp [matVec, sub_mulVec]

theorem matVec_smul_left {d : ℕ} (c : ℝ) (M : Mat d) (x : Vec d) :
    matVec (c • M) x = c • matVec M x := by ext i; simp [matVec, smul_mulVec]

@[simp, grind =]
theorem outer_apply {d : ℕ} (x y : Vec d) (i j : Fin d) :
    outer x y i j = x i * y j := rfl

theorem outer_eq_vecMulVec {d : ℕ} (x y : Vec d) :
    outer x y = Matrix.vecMulVec x.ofLp y.ofLp := rfl

@[simp]
theorem outer_transpose {d : ℕ} (x y : Vec d) : (outer x y)ᵀ = outer y x := by
  ext i j; simp [outer, mul_comm]

theorem outer_self_isSymm {d : ℕ} (x : Vec d) : (outer x x).IsSymm :=
  outer_transpose x x

theorem outer_self_isHermitian {d : ℕ} (x : Vec d) : (outer x x).IsHermitian := by
  rw [isHermitian_iff_isSymm]; exact outer_self_isSymm x

theorem outer_self_posSemidef {d : ℕ} (x : Vec d) : (outer x x).PosSemidef := by
  simpa [outer_eq_vecMulVec] using posSemidef_vecMulVec_self_star x.ofLp

@[simp, grind =]
theorem outerBlock_apply {d : ℕ} (θ₁ θ₂ : BlockVec d) (i j : BlockIdx d) :
    outerBlock θ₁ θ₂ i j = θ₁ i * θ₂ j := rfl

theorem outerBlock_eq_vecMulVec {d : ℕ} (θ₁ θ₂ : BlockVec d) :
    outerBlock θ₁ θ₂ = Matrix.vecMulVec θ₁ θ₂ := rfl

@[simp]
theorem outerBlock_transpose {d : ℕ} (θ₁ θ₂ : BlockVec d) :
    (outerBlock θ₁ θ₂)ᵀ = outerBlock θ₂ θ₁ := by ext i j; simp [outerBlock, mul_comm]

theorem outerBlock_self_isHermitian {d : ℕ} (θ : BlockVec d) :
    (outerBlock θ θ).IsHermitian := by
  rw [isHermitian_iff_isSymm]; exact outerBlock_transpose θ θ

theorem outerBlock_self_posSemidef {d : ℕ} (θ : BlockVec d) :
    (outerBlock θ θ).PosSemidef := by
  simpa [outerBlock_eq_vecMulVec] using posSemidef_vecMulVec_self_star θ

@[simp]
theorem toBlockVec_inl {d : ℕ} (v w : Vec d) (i : Fin d) :
    toBlockVec v w (Sum.inl i) = v i := rfl

@[simp]
theorem toBlockVec_inr {d : ℕ} (v w : Vec d) (i : Fin d) :
    toBlockVec v w (Sum.inr i) = w i := rfl

@[simp]
theorem toBlockVec_add {d : ℕ} (v₁ w₁ v₂ w₂ : Vec d) :
    toBlockVec (v₁ + v₂) (w₁ + w₂) = toBlockVec v₁ w₁ + toBlockVec v₂ w₂ := by
  ext (i | i) <;> rfl

@[simp]
theorem toBlockVec_smul {d : ℕ} (c : ℝ) (v w : Vec d) :
    toBlockVec (c • v) (c • w) = c • toBlockVec v w := by ext (i | i) <;> rfl

@[simp]
theorem toBlockVec_zero {d : ℕ} : toBlockVec (0 : Vec d) (0 : Vec d) = 0 := by
  ext (i | i) <;> rfl

theorem inner_eq_sum {d : ℕ} (x y : Vec d) : ⟪x, y⟫ = ∑ i : Fin d, x i * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

theorem inner_eq_dotProduct {d : ℕ} (x y : Vec d) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [inner_eq_sum, dotProduct]

theorem norm_sq_eq_sum {d : ℕ} (x : Vec d) : ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem quadForm_def {d : ℕ} (M : Mat d) (x : Vec d) : quadForm M x = ⟪x, matVec M x⟫ := rfl

theorem quadForm_eq_dotProduct_mulVec {d : ℕ} (M : Mat d) (x : Vec d) :
    quadForm M x = x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  rw [quadForm, inner_eq_dotProduct, matVec]

theorem quadForm_eq_sum {d : ℕ} (M : Mat d) (x : Vec d) :
    quadForm M x = ∑ i : Fin d, ∑ j : Fin d, x i * M i j * x j := by
  rw [quadForm_eq_dotProduct_mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

@[simp]
theorem quadForm_zero {d : ℕ} (M : Mat d) : quadForm M 0 = 0 := by simp [quadForm]

@[simp]
theorem quadForm_smul_right {d : ℕ} (M : Mat d) (c : ℝ) (x : Vec d) :
    quadForm M (c • x) = c ^ 2 * quadForm M x := by
  rw [quadForm, matVec_smul, real_inner_smul_left, real_inner_smul_right, quadForm]; ring

@[simp]
theorem quadForm_one {d : ℕ} (x : Vec d) : quadForm (1 : Mat d) x = ‖x‖ ^ 2 := by
  rw [quadForm, matVec_one, real_inner_self_eq_norm_sq]

theorem quadForm_nonneg_of_posSemidef {d : ℕ} {M : Mat d} (hM : M.PosSemidef) (x : Vec d) :
    0 ≤ quadForm M x := by
  rw [quadForm_eq_dotProduct_mulVec]
  simpa using hM.dotProduct_mulVec_nonneg x.ofLp

theorem matVec_outer {d : ℕ} (a b x : Vec d) : matVec (outer a b) x = ⟪b, x⟫ • a := by
  ext i
  simp only [matVec_apply, mulVec, dotProduct, outer_apply, PiLp.smul_apply, smul_eq_mul,
    inner_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem quadForm_outer_self {d : ℕ} (a x : Vec d) : quadForm (outer a a) x = ⟪x, a⟫ ^ 2 := by
  rw [quadForm, matVec_outer, real_inner_smul_right, real_inner_comm a x]; ring

theorem outer_mul_mul_outer {d : ℕ} (a : Vec d) (M : Mat d) :
    outer a a * M * outer a a = quadForm M a • outer a a := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.smul_apply, outer_apply, smul_eq_mul, quadForm_eq_sum]
  calc ∑ k, (outer a a * M) i k * outer a a k j
      = ∑ k, ∑ l, a l * M l k * a k * (a i * a j) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_apply, outer_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ by rw [outer_apply]; ring
    _ = ∑ l, ∑ k, a l * M l k * a k * (a i * a j) := Finset.sum_comm
    _ = (∑ l, ∑ k, a l * M l k * a k) * (a i * a j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ by rw [Finset.sum_mul]

theorem outer_self_trace {d : ℕ} (a : Vec d) : (outer a a).trace = ‖a‖ ^ 2 := by
  rw [trace, norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by simp [outer, sq]

theorem trace_mul_outer_self {d : ℕ} (M : Mat d) (a : Vec d) :
    (M * outer a a).trace = quadForm M a := by
  rw [trace, quadForm_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [outer_apply]; ring

theorem outerBlock_toBlockVec {d : ℕ} (v w : Vec d) :
    outerBlock (toBlockVec v w) (toBlockVec v w) =
      Matrix.fromBlocks (outer v v) (outer v w) (outer w v) (outer w w) := by
  ext (i | i) (j | j) <;> rfl

theorem frobInner_def {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    frobInner A B = (Aᵀ * B).trace := rfl

theorem frobInner_eq_sum {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    frobInner A B = ∑ i : n, ∑ j : n, A j i * B j i := by
  simp only [frobInner, trace, diag_apply, Matrix.mul_apply, transpose_apply]

theorem frobInner_comm {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    frobInner A B = frobInner B A := by simp only [frobInner_eq_sum, mul_comm]

@[simp]
theorem frobInner_add_right {n : Type*} [Fintype n] (A B C : Matrix n n ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by simp [frobInner, mul_add, trace_add]

@[simp]
theorem frobInner_add_left {n : Type*} [Fintype n] (A B C : Matrix n n ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by simp [frobInner, add_mul, trace_add]

@[simp]
theorem frobInner_sub_right {n : Type*} [Fintype n] (A B C : Matrix n n ℝ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by simp [frobInner, mul_sub, trace_sub]

@[simp]
theorem frobInner_sub_left {n : Type*} [Fintype n] (A B C : Matrix n n ℝ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by simp [frobInner, sub_mul, trace_sub]

@[simp]
theorem frobInner_smul_right {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (c : ℝ) :
    frobInner A (c • B) = c * frobInner A B := by simp [frobInner, trace_smul]

@[simp]
theorem frobInner_smul_left {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (c : ℝ) :
    frobInner (c • A) B = c * frobInner A B := by simp [frobInner, smul_mul, trace_smul]

@[simp]
theorem frobInner_zero_right {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    frobInner A 0 = 0 := by simp [frobInner]

@[simp]
theorem frobInner_zero_left {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    frobInner 0 A = 0 := by simp [frobInner]

theorem frobInner_outer {d : ℕ} (H : Mat d) (x y : Vec d) :
    frobInner H (outer x y) = ⟪x, matVec H y⟫ := by
  rw [frobInner_eq_sum, Finset.sum_comm, inner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [matVec_apply, mulVec, dotProduct, outer_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem frobInner_outer_self {d : ℕ} (H : Mat d) (x : Vec d) :
    frobInner H (outer x x) = quadForm H x := frobInner_outer H x x

theorem outer_add_left {d : ℕ} (x₁ x₂ y : Vec d) :
    outer (x₁ + x₂) y = outer x₁ y + outer x₂ y := by ext i j; simp [outer, add_mul]

theorem outer_add_right {d : ℕ} (x y₁ y₂ : Vec d) :
    outer x (y₁ + y₂) = outer x y₁ + outer x y₂ := by ext i j; simp [outer, mul_add]

private lemma trace_fromBlocks {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

theorem frobInner_fromBlocks_same {d : ℕ} (H P Q R S : Mat d) :
    frobInner (Matrix.fromBlocks H H H H) (Matrix.fromBlocks P Q R S) =
      frobInner H (P + Q + R + S) := by
  simp only [frobInner, fromBlocks_transpose, fromBlocks_multiply, trace_fromBlocks,
    mul_add, trace_add]
  ring

theorem frobInner_fromBlocks_outerBlock {d : ℕ} (H : Mat d) (v w : Vec d) :
    frobInner (Matrix.fromBlocks H H H H) (outerBlock (toBlockVec v w) (toBlockVec v w)) =
      quadForm H (v + w) := by
  rw [outerBlock_toBlockVec, frobInner_fromBlocks_same]
  have hsum : outer v v + outer v w + outer w v + outer w w = outer (v + w) (v + w) := by
    simp only [outer_add_left, outer_add_right]; abel
  rw [hsum, frobInner_outer_self]

theorem kron2_mul {d : ℕ} (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ) (Q₁ Q₂ : Mat d) :
    kron2 P₁ Q₁ * kron2 P₂ Q₂ = kron2 (P₁ * P₂) (Q₁ * Q₂) := by
  simp only [kron2, fromBlocks_multiply, smul_mul_smul_comm, ← add_smul]
  rcases Matrix.two_mul_expl P₁ P₂ with ⟨h00, h01, h10, h11⟩
  rw [h00, h01, h10, h11]

theorem kron2_transpose {d : ℕ} (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Mat d) :
    (kron2 P Q)ᵀ = kron2 Pᵀ Qᵀ := by
  simp only [kron2, fromBlocks_transpose, transpose_smul, transpose_apply]

theorem kron2_add_left {d : ℕ} (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ) (Q : Mat d) :
    kron2 (P₁ + P₂) Q = kron2 P₁ Q + kron2 P₂ Q := by
  simp only [kron2, Matrix.add_apply, add_smul, fromBlocks_add]

theorem kron2_smul_left {d : ℕ} (c : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Mat d) :
    kron2 (c • P) Q = c • kron2 P Q := by
  simp only [kron2, Matrix.smul_apply, smul_eq_mul, mul_smul, fromBlocks_smul]

@[simp]
theorem kron2_one {d : ℕ} :
    kron2 (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Mat d) = (1 : BlockMat d) := by
  have h01 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := rfl
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := rfl
  simp only [kron2, one_apply_eq, one_smul, h01, h10, zero_smul, fromBlocks_one]

/-! ### Loewner Order and Frobenius Inner Product Monotonicity -/

namespace LoewnerLE

variable {n : Type*}

@[refl]
theorem refl (A : Matrix n n ℝ) : LoewnerLE A A := by
  simpa [LoewnerLE] using PosSemidef.zero

theorem rfl {A : Matrix n n ℝ} : LoewnerLE A A := refl A

theorem trans {A B C : Matrix n n ℝ} (hAB : LoewnerLE A B) (hBC : LoewnerLE B C) :
    LoewnerLE A C := by
  unfold LoewnerLE at *
  have hEq : C - A = (C - B) + (B - A) := by abel
  rw [hEq]; exact hBC.add hAB

theorem add {A B C D : Matrix n n ℝ} (hAB : LoewnerLE A B) (hCD : LoewnerLE C D) :
    LoewnerLE (A + C) (B + D) := by
  unfold LoewnerLE at *
  have hEq : (B + D) - (A + C) = (B - A) + (D - C) := by abel
  rw [hEq]; exact hAB.add hCD

theorem smul_of_nonneg {A B : Matrix n n ℝ} (hAB : LoewnerLE A B) {c : ℝ} (hc : 0 ≤ c) :
    LoewnerLE (c • A) (c • B) := by
  unfold LoewnerLE at *; rw [← smul_sub]; exact hAB.smul hc

theorem of_posSemidef {A : Matrix n n ℝ} (hA : A.PosSemidef) : LoewnerLE 0 A := by
  simpa [LoewnerLE] using hA

theorem posSemidef_of_nonneg {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hAB : LoewnerLE A B) :
    B.PosSemidef := by
  have hEq : B = (B - A) + A := by abel
  rw [hEq]; exact PosSemidef.add hAB hA

theorem conj_mul_transpose {m : Type*} [Finite m] [Fintype n] {A B : Matrix n n ℝ}
    (hAB : LoewnerLE A B) (P : Matrix m n ℝ) :
    LoewnerLE (P * A * Pᵀ) (P * B * Pᵀ) := by
  unfold LoewnerLE at *
  have hEq : P * B * Pᵀ - P * A * Pᵀ = P * (B - A) * Pᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [hEq]; exact hAB.mul_mul_conjTranspose_same P

theorem transpose_mul_conj {m : Type*} [Finite m] [Fintype n] {A B : Matrix n n ℝ}
    (hAB : LoewnerLE A B) (P : Matrix n m ℝ) :
    LoewnerLE (Pᵀ * A * P) (Pᵀ * B * P) := by
  unfold LoewnerLE at *
  have hEq : Pᵀ * B * P - Pᵀ * A * P = Pᴴ * (B - A) * P := by
    rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [hEq]; exact hAB.conjTranspose_mul_mul_same P

theorem diag_mono {A B : Matrix n n ℝ} (hAB : LoewnerLE A B) (i : n) :
    A i i ≤ B i i := by
  have h := hAB.diag_nonneg (i := i)
  rwa [Matrix.sub_apply, sub_nonneg] at h

theorem trace_mono [Fintype n] {A B : Matrix n n ℝ} (hAB : LoewnerLE A B) :
    A.trace ≤ B.trace := by
  rw [← sub_nonneg, ← trace_sub]; exact hAB.trace_nonneg

end LoewnerLE

theorem frobInner_nonneg_of_posSemidef {n : Type*} [Fintype n]
    {C D : Matrix n n ℝ} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    0 ≤ frobInner C D := by
  classical
  have hCsym : Cᵀ = C := isHermitian_iff_isSymm.mp hC.isHermitian
  rw [frobInner, hCsym]
  let U : Matrix n n ℝ := hC.isHermitian.eigenvectorUnitary
  have hTr : (C * D).trace =
      (diagonal (RCLike.ofReal ∘ hC.isHermitian.eigenvalues) * (Uᴴ * D * U)).trace := by
    conv_lhs => rw [hC.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    change (U * diagonal (RCLike.ofReal ∘ hC.isHermitian.eigenvalues) * Uᴴ * D).trace = _
    rw [Matrix.mul_assoc _ _ Uᴴ, Matrix.mul_assoc U, trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [hTr, trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [diag_apply, diagonal_mul, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
  exact mul_nonneg (hC.eigenvalues_nonneg i) ((hD.conjTranspose_mul_mul_same U).diag_nonneg)

namespace LoewnerLE

variable {n : Type*} [Fintype n]

theorem frobInner_mono_right {C A B : Matrix n n ℝ}
    (hC : C.PosSemidef) (hAB : LoewnerLE A B) :
    frobInner C A ≤ frobInner C B := by
  rw [← sub_nonneg, ← frobInner_sub_right]
  exact frobInner_nonneg_of_posSemidef hC hAB

theorem frobInner_mono_left {A B C : Matrix n n ℝ}
    (hAB : LoewnerLE A B) (hC : C.PosSemidef) :
    frobInner A C ≤ frobInner B C := by
  rw [frobInner_comm A C, frobInner_comm B C]
  exact frobInner_mono_right hC hAB

end LoewnerLE

/-! ### Expectation APIs for Random Vectors and Matrices -/

@[simp, grind =]
theorem expectVec_apply {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (v : Ω → Vec d) (i : Fin d) :
    expectVec μ v i = ∫ ω, v ω i ∂μ := rfl

@[simp, grind =]
theorem expectMat_apply {n : Type*} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → Matrix n n ℝ) (i j : n) :
    expectMat μ F i j = ∫ ω, F ω i j ∂μ := rfl

theorem MatIntegrable.add {n : Type*} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F G : Ω → Matrix n n ℝ}
    (hF : MatIntegrable μ F) (hG : MatIntegrable μ G) :
    MatIntegrable μ (fun ω ↦ F ω + G ω) := fun i j ↦ (hF i j).add (hG i j)

theorem MatIntegrable.sub {n : Type*} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F G : Ω → Matrix n n ℝ}
    (hF : MatIntegrable μ F) (hG : MatIntegrable μ G) :
    MatIntegrable μ (fun ω ↦ F ω - G ω) := fun i j ↦ (hF i j).sub (hG i j)

theorem MatIntegrable.smul {n : Type*} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : Ω → Matrix n n ℝ} (c : ℝ) (hF : MatIntegrable μ F) :
    MatIntegrable μ (fun ω ↦ c • F ω) := fun i j ↦ (hF i j).smul c

theorem MatIntegrable.transpose {n : Type*} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : Ω → Matrix n n ℝ} (hF : MatIntegrable μ F) :
    MatIntegrable μ (fun ω ↦ (F ω)ᵀ) := fun i j ↦ hF j i

theorem MatIntegrable.mul_left {n : Type*} [Fintype n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (P : Matrix n n ℝ) {F : Ω → Matrix n n ℝ} (hF : MatIntegrable μ F) :
    MatIntegrable μ (fun ω ↦ P * F ω) := by
  intro i j; simp only [Matrix.mul_apply]
  exact integrable_finsetSum _ fun k _ ↦ (hF k j).const_mul (P i k)

theorem MatIntegrable.mul_right {n : Type*} [Fintype n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : Ω → Matrix n n ℝ} (hF : MatIntegrable μ F) (Q : Matrix n n ℝ) :
    MatIntegrable μ (fun ω ↦ F ω * Q) := by
  intro i j; simp only [Matrix.mul_apply]
  exact integrable_finsetSum _ fun k _ ↦ (hF i k).mul_const (Q k j)

theorem expectMat_add {n : Type*} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {F G : Ω → Matrix n n ℝ}
    (hF : MatIntegrable μ F) (hG : MatIntegrable μ G) :
    expectMat μ (fun ω ↦ F ω + G ω) = expectMat μ F + expectMat μ G := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [expectMat_apply, Matrix.add_apply]
  exact integral_add (hF i j) (hG i j)

theorem expectMat_sub {n : Type*} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {F G : Ω → Matrix n n ℝ}
    (hF : MatIntegrable μ F) (hG : MatIntegrable μ G) :
    expectMat μ (fun ω ↦ F ω - G ω) = expectMat μ F - expectMat μ G := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [expectMat_apply, Matrix.sub_apply]
  exact integral_sub (hF i j) (hG i j)

theorem expectMat_smul {n : Type*} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (c : ℝ) (F : Ω → Matrix n n ℝ) :
    expectMat μ (fun ω ↦ c • F ω) = c • expectMat μ F := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [expectMat_apply, Matrix.smul_apply, smul_eq_mul, integral_const_mul]

@[simp]
theorem expectMat_zero {n : Type*} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    expectMat μ (fun _ ↦ (0 : Matrix n n ℝ)) = 0 := by
  refine Matrix.ext fun i j ↦ by simp [expectMat]

theorem expectMat_const {n : Type*} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Matrix n n ℝ) :
    expectMat μ (fun _ ↦ A) = A := by
  refine Matrix.ext fun i j ↦ by simp [expectMat]

theorem expectMat_transpose {n : Type*} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → Matrix n n ℝ) :
    (expectMat μ F)ᵀ = expectMat μ (fun ω ↦ (F ω)ᵀ) :=
  Matrix.ext fun _ _ ↦ rfl

theorem expectMat_mul_left {n : Type*} [Fintype n] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : Matrix n n ℝ) {F : Ω → Matrix n n ℝ} (hF : MatIntegrable μ F) :
    expectMat μ (fun ω ↦ P * F ω) = P * expectMat μ F := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [expectMat_apply, Matrix.mul_apply]
  rw [integral_finsetSum _ fun k _ ↦ (hF k j).const_mul (P i k)]
  refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul (P i k) _

theorem expectMat_mul_right {n : Type*} [Fintype n] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {F : Ω → Matrix n n ℝ} (hF : MatIntegrable μ F) (Q : Matrix n n ℝ) :
    expectMat μ (fun ω ↦ F ω * Q) = expectMat μ F * Q := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [expectMat_apply, Matrix.mul_apply]
  rw [integral_finsetSum _ fun k _ ↦ (hF i k).mul_const (Q k j)]
  refine Finset.sum_congr rfl fun k _ ↦ integral_mul_const (Q k j) _

theorem expectMat_trace {n : Type*} [Fintype n] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {F : Ω → Matrix n n ℝ} (hF : MatIntegrable μ F) :
    (expectMat μ F).trace = ∫ ω, (F ω).trace ∂μ := by
  simp only [trace, diag_apply, expectMat_apply]
  exact (integral_finsetSum _ fun i _ ↦ hF i i).symm

theorem expectMat_frobInner_right {n : Type*} [Fintype n] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C : Matrix n n ℝ) {F : Ω → Matrix n n ℝ} (hF : MatIntegrable μ F) :
    frobInner C (expectMat μ F) = ∫ ω, frobInner C (F ω) ∂μ := by
  unfold frobInner
  rw [← expectMat_mul_left μ Cᵀ hF, expectMat_trace μ (hF.mul_left Cᵀ)]

theorem expectMat_posSemidef {n : Type*} [Finite n] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {F : Ω → Matrix n n ℝ}
    (hF : ∀ ω, (F ω).PosSemidef) (hInt : MatIntegrable μ F) :
    (expectMat μ F).PosSemidef := by
  have := Fintype.ofFinite n
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [isHermitian_iff_isSymm, IsSymm]
    refine Matrix.ext fun i j ↦ ?_
    have hSym : ∀ ω, F ω j i = F ω i j := fun ω ↦
      congr_fun (congr_fun (isHermitian_iff_isSymm.mp (hF ω).isHermitian) i) j
    simp [expectMat_apply, hSym]
  · have hEq : star x ⬝ᵥ (expectMat μ F *ᵥ x) =
        ∫ ω, star x ⬝ᵥ (F ω *ᵥ x) ∂μ := by
      simp only [dotProduct, mulVec, expectMat_apply, star_trivial, Finset.mul_sum]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul, integral_mul_const]
        · exact fun j _ ↦ ((hInt i j).mul_const (x j)).const_mul (x i)
      · exact fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          ((hInt i j).mul_const (x j)).const_mul (x i)
    rw [hEq]
    exact integral_nonneg fun ω ↦ (hF ω).dotProduct_mulVec_nonneg x

theorem expectMat_loewnerLE {n : Type*} [Finite n] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {F G : Ω → Matrix n n ℝ}
    (hFG : ∀ ω, LoewnerLE (F ω) (G ω))
    (hF : MatIntegrable μ F) (hG : MatIntegrable μ G) :
    LoewnerLE (expectMat μ F) (expectMat μ G) := by
  unfold LoewnerLE
  rw [← expectMat_sub μ hG hF]
  exact expectMat_posSemidef μ hFG (hG.sub hF)

/-! ### Population Risk, Covariance Matrix & Assumptions 1–4 -/

/-- Population least-squares risk $\mathcal{R}(x) = \frac{1}{2} \mathbb{E}[(\langle x, a_0 \rangle
- b_0)^2]$. -/
noncomputable def popRisk {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) (b₀ : Ω → ℝ) (x : Vec d) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω, (⟪x, a₀ ω⟫ - b₀ ω) ^ 2 ∂μ

/-- Feature covariance matrix $\mathbf{H} = \mathbb{E}[a_0 \otimes a_0]$. -/
noncomputable def covMatrix {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) : Mat d :=
  expectMat μ (fun ω ↦ outer (a₀ ω) (a₀ ω))

/-- Additive label residual noise $\eta = b_0 - \langle x_*, a_0 \rangle$ at a reference parameter
$x_*$. -/
def noiseEta {d : ℕ} (xStar : Vec d) (a₀ : Vec d) (b₀ : ℝ) : ℝ :=
  b₀ - ⟪xStar, a₀⟫

@[simp, grind =]
theorem covMatrix_apply {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) (i j : Fin d) :
    covMatrix μ a₀ i j = ∫ ω, a₀ ω i * a₀ ω j ∂μ := rfl

theorem isSymm_covMatrix {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) : (covMatrix μ a₀).IsSymm := by
  refine Matrix.ext fun i j ↦ by simp [covMatrix_apply, mul_comm]

theorem isHermitian_covMatrix {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) : (covMatrix μ a₀).IsHermitian := by
  rw [isHermitian_iff_isSymm]; exact isSymm_covMatrix μ a₀

theorem posSemidef_covMatrix {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d)
    (hInt : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω))) :
    (covMatrix μ a₀).PosSemidef :=
  expectMat_posSemidef μ (fun ω ↦ outer_self_posSemidef (a₀ ω)) hInt

theorem integrable_inner_sq_of_matIntegrable_outer {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {a₀ : Ω → Vec d}
    (hInt : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω))) (v : Vec d) :
    Integrable (fun ω ↦ ⟪v, a₀ ω⟫ ^ 2) μ := by
  have hEq : (fun ω ↦ ⟪v, a₀ ω⟫ ^ 2) =
      fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, (v i * v j) * (a₀ ω i * a₀ ω j) := by
    ext ω
    rw [← quadForm_outer_self, quadForm_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [outer_apply]; ring
  rw [hEq]
  exact integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hInt i j).const_mul (v i * v j)

theorem quadForm_covMatrix {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d)
    (hInt : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω))) (v : Vec d) :
    quadForm (covMatrix μ a₀) v = ∫ ω, ⟪v, a₀ ω⟫ ^ 2 ∂μ := by
  rw [← frobInner_outer_self, frobInner_comm, covMatrix,
    expectMat_frobInner_right μ (outer v v) hInt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [frobInner_comm (outer v v), frobInner_outer_self, quadForm_outer_self]

theorem inner_sub_eq_inner_sub_sub_noiseEta {d : ℕ} (x xStar a : Vec d) (b : ℝ) :
    ⟪x, a⟫ - b = ⟪x - xStar, a⟫ - noiseEta xStar a b := by
  rw [noiseEta, inner_sub_left]; ring

/-- Excess risk identity decomposing $\mathcal{R}(x) - \mathcal{R}(x_*)$ as
$\frac{1}{2} \langle x - x_*, \mathbf{H} (x - x_*) \rangle$ when the first-order optimality
condition $\mathbb{E}[\eta a_0] = 0$ holds. -/
theorem popRisk_sub_popRisk_eq_half_quadForm {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) (b₀ : Ω → ℝ) (x xStar : Vec d)
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hEtaA : VecIntegrable μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω))
    (hEtaSq : Integrable (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2) μ) :
    popRisk μ a₀ b₀ x - popRisk μ a₀ b₀ xStar =
      (1 / 2 : ℝ) * quadForm (covMatrix μ a₀) (x - xStar) := by
  unfold popRisk
  rw [← mul_sub, quadForm_covMatrix μ a₀ hCov (x - xStar)]
  congr 1
  have hDiff : ∀ ω, (⟪x, a₀ ω⟫ - b₀ ω) ^ 2 - (⟪xStar, a₀ ω⟫ - b₀ ω) ^ 2 =
      ⟪x - xStar, a₀ ω⟫ ^ 2 -
        2 * ⟪x - xStar, noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω⟫ := by
    intro ω
    have h1 := inner_sub_eq_inner_sub_sub_noiseEta x xStar (a₀ ω) (b₀ ω)
    have h2 : ⟪xStar, a₀ ω⟫ - b₀ ω = -noiseEta xStar (a₀ ω) (b₀ ω) := by simp [noiseEta]
    rw [h1, h2, real_inner_smul_right]; ring
  have hCrossInt :
      Integrable (fun ω ↦ ⟪x - xStar, noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω⟫) μ := by
    have hEq : (fun ω ↦ ⟪x - xStar, noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω⟫) =
        fun ω ↦ ∑ i : Fin d, (x - xStar) i * (noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) i := by
      ext ω; exact inner_eq_sum (x - xStar) _
    rw [hEq]
    exact integrable_finsetSum _ fun i _ ↦ (hEtaA i).const_mul ((x - xStar) i)
  have hCrossZero :
      (∫ ω, ⟪x - xStar, noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω⟫ ∂μ) = 0 := by
    have hEq : (fun ω ↦ ⟪x - xStar, noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω⟫) =
        fun ω ↦ ∑ i : Fin d, (x - xStar) i * (noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) i := by
      ext ω; exact inner_eq_sum (x - xStar) _
    rw [hEq, integral_finsetSum _ fun i _ ↦ (hEtaA i).const_mul ((x - xStar) i)]
    have hSum : (∑ i : Fin d, ∫ ω, (x - xStar) i * (noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) i ∂μ) =
        ⟪x - xStar, expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω)⟫ := by
      rw [inner_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, expectVec_apply]
    rw [hSum, hOpt, inner_zero_right]
  have hQuadInt := integrable_inner_sq_of_matIntegrable_outer hCov (x - xStar)
  have hStarInt : Integrable (fun ω ↦ (⟪xStar, a₀ ω⟫ - b₀ ω) ^ 2) μ := by
    have hEq : (fun ω ↦ (⟪xStar, a₀ ω⟫ - b₀ ω) ^ 2) =
        fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 := by ext ω; simp only [noiseEta]; ring
    rwa [hEq]
  have hXInt : Integrable (fun ω ↦ (⟪x, a₀ ω⟫ - b₀ ω) ^ 2) μ := by
    have hEq : (fun ω ↦ (⟪x, a₀ ω⟫ - b₀ ω) ^ 2) =
        fun ω ↦ (⟪x - xStar, a₀ ω⟫ ^ 2 -
          2 * ⟪x - xStar, noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω⟫) +
          (⟪xStar, a₀ ω⟫ - b₀ ω) ^ 2 := by ext ω; linarith [hDiff ω]
    rw [hEq]
    exact (hQuadInt.sub (hCrossInt.const_mul 2)).add hStarInt
  rw [← integral_sub hXInt hStarInt]
  simp_rw [hDiff]
  rw [integral_sub hQuadInt (hCrossInt.const_mul 2), integral_const_mul, hCrossZero, mul_zero,
    sub_zero]

/-- Under the first-order optimality condition $\mathbb{E}[\eta a_0] = 0$, $x_*$ is a global
minimizer of the population risk $\mathcal{R}$. -/
theorem popRisk_le_popRisk {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) (b₀ : Ω → ℝ) (x xStar : Vec d)
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hEtaA : VecIntegrable μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω))
    (hEtaSq : Integrable (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2) μ) :
    popRisk μ a₀ b₀ xStar ≤ popRisk μ a₀ b₀ x := by
  rw [← sub_nonneg, popRisk_sub_popRisk_eq_half_quadForm μ a₀ b₀ x xStar hOpt hCov hEtaA hEtaSq]
  exact mul_nonneg (by positivity)
    (quadForm_nonneg_of_posSemidef (posSemidef_covMatrix μ a₀ hCov) (x - xStar))

/-- Noiseless population risk identity: when $b_0(\omega) = \langle x_*, a_0(\omega) \rangle$ for
all $\omega$, $\mathcal{R}(x) = \frac{1}{2} \langle x - x_*, \mathbf{H} (x - x_*) \rangle$. -/
theorem popRisk_eq_half_quadForm_of_noiseless {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) (b₀ : Ω → ℝ) (x xStar : Vec d)
    (hNoiseless : ∀ ω, b₀ ω = ⟪xStar, a₀ ω⟫)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω))) :
    popRisk μ a₀ b₀ x = (1 / 2 : ℝ) * quadForm (covMatrix μ a₀) (x - xStar) := by
  unfold popRisk
  rw [quadForm_covMatrix μ a₀ hCov (x - xStar)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [hNoiseless ω, inner_sub_left]

/-- Bounded fourth-moment condition on the feature distribution:
$\mathbb{E}[\|a_0\|^2 a_0 \otimes a_0] \preccurlyeq R^2 \mathbf{H}$. -/
def HasFourthMoment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) (R : ℝ) : Prop :=
  LoewnerLE (expectMat μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
    (R ^ 2 • covMatrix μ a₀)

/-- Bounded noise covariance condition at the optimum $x_*$:
$\mathbb{E}[(b_0 - \langle x_*, a_0 \rangle)^2 a_0 \otimes a_0] \preccurlyeq \sigma^2
\mathbf{H}$. -/
def HasNoiseCovariance {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) (b₀ : Ω → ℝ) (xStar : Vec d) (σ : ℝ) : Prop :=
  LoewnerLE (expectMat μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)))
    (σ ^ 2 • covMatrix μ a₀)

/-- Bounded statistical condition number $\tilde{\kappa}$:
$\mathbb{E}[\langle a_0, \mathbf{H}^{-1} a_0 \rangle a_0 \otimes a_0] \preccurlyeq \tilde{\kappa}
\mathbf{H}$. -/
def HasStatConditionNumber {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) (κTil : ℝ) : Prop :=
  LoewnerLE (expectMat μ (fun ω ↦ quadForm (covMatrix μ a₀)⁻¹ (a₀ ω) • outer (a₀ ω) (a₀ ω)))
    (κTil • covMatrix μ a₀)

/-- Uniformly bounded fourth-order kurtosis condition with constant $\kappa$: for every positive
semidefinite matrix $M$,
$\mathbb{E}[\langle a_0, M a_0 \rangle a_0 \otimes a_0] \preccurlyeq \kappa \mathrm{Tr}(M
\mathbf{H}) \mathbf{H}$. -/
def HasUniformKurtosis {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) (κ : ℝ) : Prop :=
  ∀ M : Mat d, M.PosSemidef →
    LoewnerLE (expectMat μ (fun ω ↦ quadForm M (a₀ ω) • outer (a₀ ω) (a₀ ω)))
      ((κ * (M * covMatrix μ a₀).trace) • covMatrix μ a₀)

/-- Bounded feature norms $\|a_0(\omega)\|^2 \le R^2$ imply the fourth-moment condition with
constant $R$. -/
theorem hasFourthMoment_of_norm_sq_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) (R : ℝ)
    (hBound : ∀ ω, ‖a₀ ω‖ ^ 2 ≤ R ^ 2)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω))) :
    HasFourthMoment μ a₀ R := by
  unfold HasFourthMoment covMatrix
  rw [← expectMat_smul]
  refine expectMat_loewnerLE μ (fun ω ↦ ?_) hFourth (hCov.smul (R ^ 2))
  unfold LoewnerLE; rw [← sub_smul]
  exact (outer_self_posSemidef (a₀ ω)).smul (sub_nonneg.mpr (hBound ω))

/-- Uniform kurtosis with constant $\kappa \ge 0$ implies the fourth-moment condition with
$R^2 = \kappa \mathrm{Tr}(\mathbf{H})$. -/
theorem hasFourthMoment_of_hasUniformKurtosis {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) (κ : ℝ)
    (hKurt : HasUniformKurtosis μ a₀ κ) (hκ : 0 ≤ κ)
    (hH : (covMatrix μ a₀).PosSemidef) :
    HasFourthMoment μ a₀ (Real.sqrt (κ * (covMatrix μ a₀).trace)) := by
  have h1 := hKurt (1 : Mat d) PosSemidef.one
  simp only [quadForm_one, one_mul] at h1
  unfold HasFourthMoment
  rw [Real.sq_sqrt (mul_nonneg hκ hH.trace_nonneg)]
  exact h1

/-- Uniform kurtosis with constant $\kappa$ for a positive definite covariance matrix $\mathbf{H}$
implies a statistical condition number bound $\tilde{\kappa} = \kappa d$. -/
theorem hasStatConditionNumber_of_hasUniformKurtosis {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) (κ : ℝ)
    (hKurt : HasUniformKurtosis μ a₀ κ)
    (hH : (covMatrix μ a₀).PosDef) :
    HasStatConditionNumber μ a₀ (κ * (d : ℝ)) := by
  have h1 := hKurt (covMatrix μ a₀)⁻¹ hH.posSemidef.inv
  have hDet : IsUnit (covMatrix μ a₀).det :=
    (isUnit_iff_isUnit_det (covMatrix μ a₀)).mp hH.isUnit
  have hMul : (covMatrix μ a₀)⁻¹ * covMatrix μ a₀ = 1 :=
    nonsing_inv_mul (covMatrix μ a₀) hDet
  have hTr : ((1 : Mat d)).trace = (d : ℝ) := by simp [trace]
  rwa [hMul, hTr] at h1

/-- Excess risk identity under explicit second-moment integrability of features and labels. -/
theorem popRisk_sub_popRisk_eq_half_quadForm_of_moments {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) (b₀ : Ω → ℝ) (x xStar : Vec d)
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hBA : VecIntegrable μ (fun ω ↦ b₀ ω • a₀ ω))
    (hBSq : Integrable (fun ω ↦ (b₀ ω) ^ 2) μ) :
    popRisk μ a₀ b₀ x - popRisk μ a₀ b₀ xStar =
      (1 / 2 : ℝ) * quadForm (covMatrix μ a₀) (x - xStar) := by
  have hEtaA : VecIntegrable μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) := by
    intro i
    have hEq : (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) i) =
        fun ω ↦ (b₀ ω • a₀ ω) i - ∑ j : Fin d, xStar j * (a₀ ω j * a₀ ω i) := by
      ext ω
      simp only [PiLp.smul_apply, smul_eq_mul, noiseEta, sub_mul, inner_eq_sum, Finset.sum_mul,
        mul_assoc]
    rw [hEq]
    exact (hBA i).sub (integrable_finsetSum _ fun j _ ↦ (hCov j i).const_mul (xStar j))
  have hEtaSq : Integrable (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2) μ := by
    have hEq : (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2) =
        fun ω ↦ (b₀ ω) ^ 2 - 2 * (∑ j : Fin d, xStar j * (b₀ ω • a₀ ω) j) +
          ⟪xStar, a₀ ω⟫ ^ 2 := by
      ext ω
      have hSum : ⟪xStar, a₀ ω⟫ * b₀ ω = ∑ j : Fin d, xStar j * (b₀ ω • a₀ ω) j := by
        rw [inner_eq_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [PiLp.smul_apply, smul_eq_mul]; ring
      simp only [noiseEta]; linarith [hSum]
    rw [hEq]
    refine (hBSq.sub ((integrable_finsetSum _ fun j _ ↦
      (hBA j).const_mul (xStar j)).const_mul 2)).add
      (integrable_inner_sq_of_matIntegrable_outer hCov xStar)
  exact popRisk_sub_popRisk_eq_half_quadForm μ a₀ b₀ x xStar hOpt hCov hEtaA hEtaSq

/-! ### AcSGD, Weighted Average Estimator, Mini-Batch Oracle & Time Rescaling -/

/-- Single-sample stochastic gradient oracle $\nabla \mathcal{R}(x; a, b) = (\langle a, x \rangle
- b) a$ for least squares. -/
def sgdGrad {d : ℕ} (a : Vec d) (b : ℝ) (x : Vec d) : Vec d :=
  (⟪a, x⟫ - b) • a

/-- Additive-multiplicative noise decomposition of the stochastic gradient oracle:
$(\langle a, x \rangle - b) a = (a \otimes a)(x - x_*) - \eta a$. -/
theorem sgdGrad_eq_matVec_outer_sub_noiseEta {d : ℕ} (xStar a : Vec d) (b : ℝ) (x : Vec d) :
    sgdGrad a b x = matVec (outer a a) (x - xStar) - noiseEta xStar a b • a := by
  rw [sgdGrad, matVec_outer, noiseEta, ← sub_smul, inner_sub_right, real_inner_comm xStar a]
  congr 1; ring

/-- Mini-batch stochastic gradient oracle returning the average of $m$ single-sample stochastic
gradients. -/
noncomputable def minibatchGrad {d : ℕ} (m : ℕ) (a : Fin m → Vec d) (b : Fin m → ℝ)
    (x : Vec d) : Vec d :=
  (1 / (m : ℝ)) • ∑ i : Fin m, sgdGrad (a i) (b i) x

/-- One iteration step of Nesterov accelerated stochastic gradient descent (AcSGD), mapping
$(x_t, z_t)$ at step $t$ to $(x_{t+1}, y_{t+1}, z_{t+1})$. -/
noncomputable def acsgdStep {d : ℕ} (α β : ℝ) (a : Vec d) (b : ℝ) (t : ℕ)
    (xz : Vec d × Vec d) : Vec d × Vec d × Vec d :=
  let g := sgdGrad a b xz.1
  let yNext := xz.1 - β • g
  let zNext := xz.2 - (α * (t + 1 : ℝ)) • g
  let xNext := (1 / (t + 2 : ℝ)) • (((t + 1 : ℝ)) • yNext + zNext)
  (xNext, yNext, zNext)

/-- Coupled three-sequence state $(x_t, y_t, z_t)$ of AcSGD started at
$(x_0, y_0, z_0) = (x_0, x_0, x_0)$. -/
noncomputable def acsgdState {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ) (x₀ : Vec d) :
    ℕ → Vec d × Vec d × Vec d
  | 0 => (x₀, x₀, x₀)
  | t + 1 =>
    let s := acsgdState α β a b x₀ t
    acsgdStep α β (a t) (b t) t (s.1, s.2.2)

/-- Primary iterate sequence $x_t$ of AcSGD. -/
noncomputable def acsgdX {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ : Vec d) (t : ℕ) : Vec d := (acsgdState α β a b x₀ t).1

/-- Gradient-step auxiliary sequence $y_t$ of AcSGD. -/
noncomputable def acsgdY {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ : Vec d) (t : ℕ) : Vec d := (acsgdState α β a b x₀ t).2.1

/-- Aggressive-step auxiliary sequence $z_t$ of AcSGD. -/
noncomputable def acsgdZ {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ : Vec d) (t : ℕ) : Vec d := (acsgdState α β a b x₀ t).2.2

@[simp]
theorem acsgdX_zero {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ) (x₀ : Vec d) :
    acsgdX α β a b x₀ 0 = x₀ := rfl

@[simp]
theorem acsgdY_zero {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ) (x₀ : Vec d) :
    acsgdY α β a b x₀ 0 = x₀ := rfl

@[simp]
theorem acsgdZ_zero {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ) (x₀ : Vec d) :
    acsgdZ α β a b x₀ 0 = x₀ := rfl

theorem acsgdY_succ {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ) (x₀ : Vec d) (t : ℕ) :
    acsgdY α β a b x₀ (t + 1) =
      acsgdX α β a b x₀ t - β • sgdGrad (a t) (b t) (acsgdX α β a b x₀ t) := rfl

theorem acsgdZ_succ {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ) (x₀ : Vec d) (t : ℕ) :
    acsgdZ α β a b x₀ (t + 1) =
      acsgdZ α β a b x₀ t -
        (α * (t + 1 : ℝ)) • sgdGrad (a t) (b t) (acsgdX α β a b x₀ t) := rfl

theorem acsgdX_succ {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ) (x₀ : Vec d) (t : ℕ) :
    acsgdX α β a b x₀ (t + 1) =
      (1 / (t + 2 : ℝ)) •
        (((t + 1 : ℝ)) • acsgdY α β a b x₀ (t + 1) + acsgdZ α β a b x₀ (t + 1)) := rfl

theorem acsgdX_succ_mul {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ) (x₀ : Vec d) (t : ℕ) :
    ((t + 2 : ℝ)) • acsgdX α β a b x₀ (t + 1) =
      ((t + 1 : ℝ)) • acsgdY α β a b x₀ (t + 1) + acsgdZ α β a b x₀ (t + 1) := by
  rw [acsgdX_succ, smul_smul]
  have hne : (t + 2 : ℝ) ≠ 0 := by positivity
  rw [mul_one_div_cancel hne, one_smul]

/-- Tail-weighted average estimator $\bar{x}_T = \frac{\sum_{t=0}^T (t+1) x_t}{\sum_{t=0}^T (t+1)}$
after $T$ iterations of AcSGD. -/
noncomputable def acsgdAvg {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ : Vec d) (T : ℕ) : Vec d :=
  (1 / (∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ))) •
    ∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ) • acsgdX α β a b x₀ t

/-- Time-rescaled primary iterate $u_t = (t + 1)(x_t - x_*)$. -/
noncomputable def rescaledU {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ xStar : Vec d) (t : ℕ) : Vec d :=
  (t + 1 : ℝ) • (acsgdX α β a b x₀ t - xStar)

/-- Time-rescaled gradient-step iterate $v_t = t(y_t - x_*)$. -/
noncomputable def rescaledV {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ xStar : Vec d) (t : ℕ) : Vec d :=
  (t : ℝ) • (acsgdY α β a b x₀ t - xStar)

/-- Time-rescaled aggressive-step iterate $w_t = z_t - x_*$. -/
noncomputable def rescaledW {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ xStar : Vec d) (t : ℕ) : Vec d :=
  acsgdZ α β a b x₀ t - xStar

/-- Stacked $2d$-dimensional rescaled state vector
$\theta_t = \begin{bmatrix} v_t \\ w_t \end{bmatrix}$. -/
noncomputable def rescaledTheta {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ xStar : Vec d) (t : ℕ) : BlockVec d :=
  toBlockVec (rescaledV α β a b x₀ xStar t) (rescaledW α β a b x₀ xStar t)

/-- Cumulative rescaled state sum $\bar{\theta}_T = \sum_{t=0}^T \theta_t$. -/
noncomputable def rescaledSumTheta {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ xStar : Vec d) (T : ℕ) : BlockVec d :=
  ∑ t ∈ Finset.range (T + 1), rescaledTheta α β a b x₀ xStar t

/-- Random $2d \times 2d$ transition matrix
$\mathbf{J}_t = \begin{bmatrix} I - \beta a a^\top & I - \beta a a^\top \\
-\alpha a a^\top & I - \alpha a a^\top \end{bmatrix}$ for the rescaled recursion. -/
def randJ {d : ℕ} (α β : ℝ) (a : Vec d) : BlockMat d :=
  Matrix.fromBlocks (1 - β • outer a a) (1 - β • outer a a)
    (- (α • outer a a)) (1 - α • outer a a)

/-- Random $2d$-dimensional additive noise vector
$\varepsilon_{t+1} = (t + 1) \eta_t \begin{bmatrix} \beta a_t \\ \alpha a_t \end{bmatrix}$. -/
def randEps {d : ℕ} (α β : ℝ) (xStar a : Vec d) (b : ℝ) (t : ℕ) : BlockVec d :=
  toBlockVec (((t + 1 : ℝ) * noiseEta xStar a b * β) • a)
    (((t + 1 : ℝ) * noiseEta xStar a b * α) • a)

/-- For all $t \ge 0$, the time-rescaled primary iterate decomposes as $u_t = v_t + w_t$. -/
theorem rescaledU_eq_add {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ xStar : Vec d) (t : ℕ) :
    rescaledU α β a b x₀ xStar t =
      rescaledV α β a b x₀ xStar t + rescaledW α β a b x₀ xStar t := by
  cases t with
  | zero => simp [rescaledU, rescaledV, rescaledW]
  | succ t =>
    simp only [rescaledU, rescaledV, rescaledW, Nat.cast_add, Nat.cast_one]
    have hX := acsgdX_succ_mul α β a b x₀ t
    have hCoef : ((t : ℝ) + 1 + 1) = (t + 2 : ℝ) := by ring
    rw [hCoef, smul_sub, hX]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem rescaledV_succ {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ xStar : Vec d) (t : ℕ) :
    rescaledV α β a b x₀ xStar (t + 1) =
      matVec (1 - β • outer (a t) (a t)) (rescaledU α β a b x₀ xStar t) +
        (((t + 1 : ℝ) * noiseEta xStar (a t) (b t) * β) • a t) := by
  simp only [rescaledV, rescaledU, Nat.cast_add, Nat.cast_one, acsgdY_succ,
    sgdGrad_eq_matVec_outer_sub_noiseEta xStar (a t) (b t),
    matVec_sub_left, matVec_one, matVec_smul_left, matVec_smul]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem rescaledW_succ {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ xStar : Vec d) (t : ℕ) :
    rescaledW α β a b x₀ xStar (t + 1) =
      rescaledW α β a b x₀ xStar t -
        matVec (α • outer (a t) (a t)) (rescaledU α β a b x₀ xStar t) +
        (((t + 1 : ℝ) * noiseEta xStar (a t) (b t) * α) • a t) := by
  simp only [rescaledW, rescaledU, acsgdZ_succ,
    sgdGrad_eq_matVec_outer_sub_noiseEta xStar (a t) (b t),
    matVec_smul_left, matVec_smul]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Linear random-matrix recursion $\theta_{t+1} = \mathbf{J}_t \theta_t + \varepsilon_{t+1}$ for
the stacked time-rescaled iterates. -/
theorem rescaledTheta_succ {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ xStar : Vec d) (t : ℕ) :
    rescaledTheta α β a b x₀ xStar (t + 1) =
      randJ α β (a t) *ᵥ rescaledTheta α β a b x₀ xStar t +
        randEps α β xStar (a t) (b t) t := by
  have hV := rescaledV_succ α β a b x₀ xStar t
  have hW := rescaledW_succ α β a b x₀ xStar t
  rw [rescaledU_eq_add] at hV hW
  ext (i | i)
  · change (rescaledV α β a b x₀ xStar (t + 1)) i = _
    rw [hV]
    simp only [randJ, rescaledTheta, toBlockVec, randEps, fromBlocks_mulVec,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Sum.elim_inl,
      PiLp.add_apply, matVec_apply, ← mulVec_add]
    rfl
  · change (rescaledW α β a b x₀ xStar (t + 1)) i = _
    rw [hW]
    simp only [randJ, rescaledTheta, toBlockVec, randEps, fromBlocks_mulVec,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Sum.elim_inr]
    have hSub : ((1 - α • outer (a t) (a t)) *ᵥ (rescaledW α β a b x₀ xStar t).ofLp) i =
        (rescaledW α β a b x₀ xStar t) i -
          ((α • outer (a t) (a t)) *ᵥ (rescaledW α β a b x₀ xStar t).ofLp) i := by
      simp [sub_mulVec, one_mulVec]
    have hNeg : ((- (α • outer (a t) (a t))) *ᵥ (rescaledV α β a b x₀ xStar t).ofLp) i =
        - (((α • outer (a t) (a t)) *ᵥ (rescaledV α β a b x₀ xStar t).ofLp) i) := by
      simp [neg_mulVec]
    have hAdd : (matVec (α • outer (a t) (a t))
        (rescaledV α β a b x₀ xStar t + rescaledW α β a b x₀ xStar t)) i =
        ((α • outer (a t) (a t)) *ᵥ (rescaledV α β a b x₀ xStar t).ofLp) i +
          ((α • outer (a t) (a t)) *ᵥ (rescaledW α β a b x₀ xStar t).ofLp) i := by
      simp [matVec, mulVec_add]
    simp only [PiLp.add_apply, PiLp.sub_apply]
    linarith

theorem sum_range_add_one_pos (T : ℕ) :
    0 < ∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ) := by
  rw [Finset.sum_range_succ']
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)

theorem sum_rescaledU_eq_smul_acsgdAvg_sub {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ xStar : Vec d) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), rescaledU α β a b x₀ xStar t =
      (∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ)) • (acsgdAvg α β a b x₀ T - xStar) := by
  have hPos : (∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ)) ≠ 0 :=
    (sum_range_add_one_pos T).ne'
  simp only [rescaledU, acsgdAvg, smul_sub, smul_smul, mul_one_div_cancel hPos, one_smul,
    Finset.sum_sub_distrib, ← Finset.sum_smul]

theorem rescaledSumTheta_eq_toBlockVec {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ xStar : Vec d) (T : ℕ) :
    rescaledSumTheta α β a b x₀ xStar T =
      toBlockVec (∑ t ∈ Finset.range (T + 1), rescaledV α β a b x₀ xStar t)
        (∑ t ∈ Finset.range (T + 1), rescaledW α β a b x₀ xStar t) := by
  ext (i | i) <;> simp [rescaledSumTheta, rescaledTheta, toBlockVec]

/-- Pointwise quadratic-form identity relating the excess risk of the weighted average estimator
$\bar{x}_T$ to the Frobenius inner product of $\begin{bmatrix} H & H \\ H & H \end{bmatrix}$ with
$\bar{\theta}_T \otimes \bar{\theta}_T$. -/
theorem sq_sum_mul_half_quadForm_acsgdAvg_sub {d : ℕ} (H : Mat d)
    (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ) (x₀ xStar : Vec d) (T : ℕ) :
    (∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ)) ^ 2 *
        ((1 / 2 : ℝ) * quadForm H (acsgdAvg α β a b x₀ T - xStar)) =
      (1 / 2 : ℝ) * frobInner (Matrix.fromBlocks H H H H)
        (outerBlock (rescaledSumTheta α β a b x₀ xStar T)
          (rescaledSumTheta α β a b x₀ xStar T)) := by
  rw [rescaledSumTheta_eq_toBlockVec, frobInner_fromBlocks_outerBlock,
    ← Finset.sum_add_distrib]
  simp_rw [← rescaledU_eq_add]
  rw [sum_rescaledU_eq_smul_acsgdAvg_sub, quadForm_smul_right]
  ring

/-- Pointwise quadratic-form identity relating the excess risk of the $t$-th iterate $x_t$ to the
Frobenius inner product of $\begin{bmatrix} H & H \\ H & H \end{bmatrix}$ with
$\theta_t \otimes \theta_t$. -/
theorem sq_succ_mul_half_quadForm_acsgdX_sub {d : ℕ} (H : Mat d)
    (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ) (x₀ xStar : Vec d) (t : ℕ) :
    (t + 1 : ℝ) ^ 2 * ((1 / 2 : ℝ) * quadForm H (acsgdX α β a b x₀ t - xStar)) =
      (1 / 2 : ℝ) * frobInner (Matrix.fromBlocks H H H H)
        (outerBlock (rescaledTheta α β a b x₀ xStar t)
          (rescaledTheta α β a b x₀ xStar t)) := by
  rw [rescaledTheta, frobInner_fromBlocks_outerBlock, ← rescaledU_eq_add,
    rescaledU, quadForm_smul_right]
  ring

/-! ### Definitional Equation API Lemmas -/

theorem matVec_def {d : ℕ} (M : Mat d) (x : Vec d) :
    matVec M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := rfl

theorem matVec_add_left {d : ℕ} (M N : Mat d) (x : Vec d) :
    matVec (M + N) x = matVec M x + matVec N x := by ext i; simp [matVec, add_mulVec]

theorem outer_def {d : ℕ} (x y : Vec d) :
    outer x y = Matrix.of (fun i j ↦ x i * y j) := rfl

theorem toBlockVec_def {d : ℕ} (v w : Vec d) :
    toBlockVec v w = Sum.elim v.ofLp w.ofLp := rfl

theorem outerBlock_def {d : ℕ} (θ₁ θ₂ : BlockVec d) :
    outerBlock θ₁ θ₂ = Matrix.of (fun i j ↦ θ₁ i * θ₂ j) := rfl

theorem kron2_def {d : ℕ} (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Mat d) :
    kron2 P Q = Matrix.fromBlocks (P 0 0 • Q) (P 0 1 • Q) (P 1 0 • Q) (P 1 1 • Q) := rfl

theorem loewnerLE_iff {n : Type*} (A B : Matrix n n ℝ) :
    LoewnerLE A B ↔ (B - A).PosSemidef := Iff.rfl

theorem expectVec_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (v : Ω → Vec d) :
    expectVec μ v = WithLp.toLp 2 (fun i ↦ ∫ ω, v ω i ∂μ) := rfl

theorem expectMat_def {n : Type*} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → Matrix n n ℝ) :
    expectMat μ F = Matrix.of (fun i j ↦ ∫ ω, F ω i j ∂μ) := rfl

theorem vecIntegrable_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (v : Ω → Vec d) :
    VecIntegrable μ v ↔ ∀ i, Integrable (fun ω ↦ v ω i) μ := Iff.rfl

theorem matIntegrable_iff {n : Type*} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → Matrix n n ℝ) :
    MatIntegrable μ F ↔ ∀ i j, Integrable (fun ω ↦ F ω i j) μ := Iff.rfl

theorem popRisk_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) (b₀ : Ω → ℝ) (x : Vec d) :
    popRisk μ a₀ b₀ x = (1 / 2 : ℝ) * ∫ ω, (⟪x, a₀ ω⟫ - b₀ ω) ^ 2 ∂μ := rfl

theorem covMatrix_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) :
    covMatrix μ a₀ = expectMat μ (fun ω ↦ outer (a₀ ω) (a₀ ω)) := rfl

theorem noiseEta_def {d : ℕ} (xStar : Vec d) (a₀ : Vec d) (b₀ : ℝ) :
    noiseEta xStar a₀ b₀ = b₀ - ⟪xStar, a₀⟫ := rfl

theorem hasFourthMoment_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) (R : ℝ) :
    HasFourthMoment μ a₀ R ↔
      LoewnerLE (expectMat μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
        (R ^ 2 • covMatrix μ a₀) := Iff.rfl

theorem hasNoiseCovariance_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) (b₀ : Ω → ℝ) (xStar : Vec d) (σ : ℝ) :
    HasNoiseCovariance μ a₀ b₀ xStar σ ↔
      LoewnerLE (expectMat μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)))
        (σ ^ 2 • covMatrix μ a₀) := Iff.rfl

theorem hasStatConditionNumber_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) (κTil : ℝ) :
    HasStatConditionNumber μ a₀ κTil ↔
      LoewnerLE (expectMat μ (fun ω ↦ quadForm (covMatrix μ a₀)⁻¹ (a₀ ω) • outer (a₀ ω) (a₀ ω)))
        (κTil • covMatrix μ a₀) := Iff.rfl

theorem hasUniformKurtosis_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a₀ : Ω → Vec d) (κ : ℝ) :
    HasUniformKurtosis μ a₀ κ ↔
      ∀ M : Mat d, M.PosSemidef →
        LoewnerLE (expectMat μ (fun ω ↦ quadForm M (a₀ ω) • outer (a₀ ω) (a₀ ω)))
          ((κ * (M * covMatrix μ a₀).trace) • covMatrix μ a₀) := Iff.rfl

theorem sgdGrad_def {d : ℕ} (a : Vec d) (b : ℝ) (x : Vec d) :
    sgdGrad a b x = (⟪a, x⟫ - b) • a := rfl

theorem minibatchGrad_def {d : ℕ} (m : ℕ) (a : Fin m → Vec d) (b : Fin m → ℝ) (x : Vec d) :
    minibatchGrad m a b x = (1 / (m : ℝ)) • ∑ i : Fin m, sgdGrad (a i) (b i) x := rfl

theorem acsgdAvg_def {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ) (x₀ : Vec d) (T : ℕ) :
    acsgdAvg α β a b x₀ T =
      (1 / (∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ))) •
        ∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ) • acsgdX α β a b x₀ t := rfl

theorem rescaledU_def {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ xStar : Vec d) (t : ℕ) :
    rescaledU α β a b x₀ xStar t = (t + 1 : ℝ) • (acsgdX α β a b x₀ t - xStar) := rfl

theorem rescaledV_def {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ xStar : Vec d) (t : ℕ) :
    rescaledV α β a b x₀ xStar t = (t : ℝ) • (acsgdY α β a b x₀ t - xStar) := rfl

theorem rescaledW_def {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ xStar : Vec d) (t : ℕ) :
    rescaledW α β a b x₀ xStar t = acsgdZ α β a b x₀ t - xStar := rfl

theorem rescaledTheta_def {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ xStar : Vec d) (t : ℕ) :
    rescaledTheta α β a b x₀ xStar t =
      toBlockVec (rescaledV α β a b x₀ xStar t) (rescaledW α β a b x₀ xStar t) := rfl

theorem rescaledSumTheta_def {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ xStar : Vec d) (T : ℕ) :
    rescaledSumTheta α β a b x₀ xStar T =
      ∑ t ∈ Finset.range (T + 1), rescaledTheta α β a b x₀ xStar t := rfl

theorem randJ_def {d : ℕ} (α β : ℝ) (a : Vec d) :
    randJ α β a =
      Matrix.fromBlocks (1 - β • outer a a) (1 - β • outer a a)
        (- (α • outer a a)) (1 - α • outer a a) := rfl

theorem randEps_def {d : ℕ} (α β : ℝ) (xStar a : Vec d) (b : ℝ) (t : ℕ) :
    randEps α β xStar a b t =
      toBlockVec (((t + 1 : ℝ) * noiseEta xStar a b * β) • a)
        (((t + 1 : ℝ) * noiseEta xStar a b * α) • a) := rfl

end Papers.arxiv_2203_01744

end
