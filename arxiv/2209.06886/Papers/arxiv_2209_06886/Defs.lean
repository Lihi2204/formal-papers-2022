module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Cai, "Vectorized Adjoint Sensitivity
   Method for Graph Convolutional Neural Ordinary Differential Equations", arXiv:2209.06886
   (v1), https://arxiv.org/abs/2209.06886. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.SemiTensorProduct.LexUnfolding
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Vectorized Adjoint Sensitivity of GCDE

Core definitions and basic algebraic identities for Jack Cai, *Vectorized Adjoint Sensitivity
Method for Graph Convolutional Neural Ordinary Differential Equations* (`arXiv:2209.06886v1`),
Sections 1.1–1.5 and 2.1–2.6.

## Main declarations

- `resNetStep`, `IsNeuralODESolution`, `IsAdjointTrajectory`, `adjointParamGrad`: discrete
  residual layer step, continuous Neural ODE trajectory, continuous-time adjoint trajectory, and
  total parameter gradient integral (Equations (1)–(5)).
- `relu`, `step`, `reluMatrix`, `stepMatrix`, `gcdeDynamics`: elementwise ReLU activation, its
  Heaviside-type step derivative, and Graph Convolutional Neural ODE vector field
  $f(H, A, W) = \mathrm{ReLU}(A H W)$ (Equations (6) and (29)).
- `jacobian`: multivariable Jacobian matrix $J_f(x) \in \mathbb{R}^{m \times n}$ defined via
  `LinearMap.toMatrix'` and `fderiv ℝ` (Equation (8)).
- `unrollRow`, `rollRow`, `unrollCol`, `rollCol`: row-major and column-major matrix
  vectorization maps built on `Matrix.lexRowMatrixEquiv` and `Matrix.lexColMatrixEquiv`
  (Equations (10)–(11)).
- `gHat`, `hHat`, `fHat`: unrolled left-multiplication, right-multiplication, and bilinear
  three-matrix multiplication maps (Equations (13)–(16) and Section 2).
- `jacLeftMulMat`, `jacRightMulMat`, `jacBilinearMat`: explicit Jacobian matrices for
  $\widehat{g}$, $\widehat{h}$, and $\widehat{h} \circ \widehat{g}$ (Equations (17), (18), (20)).
- `vectorizedColPullback`, `gcdeStateHat`, `gcdeStateRowHat`, `gcdeParamHat`, `gcdeParamRowHat`:
  column-major matrix pullback and unrolled GCDE maps with respect to hidden state $H$ and
  filter parameters $W$ (Equations (22)–(23), (28), (30)–(33)).

## Source correspondence

- `main.tex` (`arXiv:2209.06886v1`), Sections 1.1–1.5
  (Equations (1)–(12)) and Sections 2.1–2.6 (Equations (13)–(33)).
-/

public section

namespace Papers.arxiv_2209_06886

open scoped Matrix Kronecker

/-! ### Section 1.1: Residual Networks, Neural ODEs, and Adjoint Sensitivity -/

/-- Discrete residual layer update $h_{t+1} = h_t + f(h_t, \theta_t)$ (Equation (1)). -/
@[expose] def resNetStep {α β : Type*} [Add α] (f : α → β → α) (h : α) (θ : β) : α :=
  h + f h θ

lemma resNetStep_def {α β : Type*} [Add α] (f : α → β → α) (h : α) (θ : β) :
    resNetStep f h θ = h + f h θ := rfl

/-- Continuous-time Neural ODE trajectory satisfying $\frac{dh(t)}{dt} = f(h(t), t, \theta)$ on
$[t_0, t_1]$ (Equation (2)). -/
@[expose] def IsNeuralODESolution {n p : ℕ}
    (f : (Fin n → ℝ) → ℝ → (Fin p → ℝ) → (Fin n → ℝ))
    (θ : Fin p → ℝ) (t₀ t₁ : ℝ) (h : ℝ → (Fin n → ℝ)) : Prop :=
  ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt h (f (h t) t θ) t

/-- Multivariable Jacobian matrix $J_f(x) \in \mathbb{R}^{m \times n}$ with $(i, j)$ entry
$\frac{\partial f_i}{\partial x_j}(x)$, defined via `fderiv ℝ` and `LinearMap.toMatrix'`
(Equation (8)). -/
@[expose] noncomputable def jacobian {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.toMatrix' ((fderiv ℝ f x).toLinearMap)

lemma jacobian_def {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    jacobian f x = LinearMap.toMatrix' ((fderiv ℝ f x).toLinearMap) := rfl

@[simp]
lemma jacobian_apply {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ)
    (i : Fin m) (j : Fin n) :
    jacobian f x i j = fderiv ℝ f x (Pi.single j 1) i := by
  simp [jacobian_def, LinearMap.toMatrix'_apply]

/-- Continuous-time adjoint trajectory $a(t)$ satisfying the backward adjoint ODE
$\frac{da(t)}{dt} = -a(t)^T \frac{\partial f(h(t), t, \theta)}{\partial h}$ on $[t_0, t_1]$
(Equation (4)). -/
@[expose] noncomputable def IsAdjointTrajectory {n p : ℕ}
    (f : (Fin n → ℝ) → ℝ → (Fin p → ℝ) → (Fin n → ℝ))
    (h : ℝ → (Fin n → ℝ)) (θ : Fin p → ℝ) (t₀ t₁ : ℝ)
    (a : ℝ → (Fin n → ℝ)) : Prop :=
  ∀ t ∈ Set.Icc t₀ t₁,
    HasDerivAt a (-((jacobian (fun y ↦ f y t θ) (h t))ᵀ *ᵥ a t)) t

/-- Total parameter gradient integral from the continuous-time adjoint sensitivity method
$\frac{\partial L}{\partial \theta} =
-\int_{t_1}^{t_0} a(t)^T \frac{\partial f}{\partial \theta}\,dt$ (Equation (5)). -/
@[expose] noncomputable def adjointParamGrad {n p : ℕ}
    (f : (Fin n → ℝ) → ℝ → (Fin p → ℝ) → (Fin n → ℝ))
    (h a : ℝ → (Fin n → ℝ)) (θ : Fin p → ℝ) (t₀ t₁ : ℝ) : Fin p → ℝ :=
  -∫ t in t₁..t₀, (jacobian (fun φ ↦ f (h t) t φ) θ)ᵀ *ᵥ a t

lemma adjointParamGrad_def {n p : ℕ}
    (f : (Fin n → ℝ) → ℝ → (Fin p → ℝ) → (Fin n → ℝ))
    (h a : ℝ → (Fin n → ℝ)) (θ : Fin p → ℝ) (t₀ t₁ : ℝ) :
    adjointParamGrad f h a θ t₀ t₁ =
      -∫ t in t₁..t₀, (jacobian (fun φ ↦ f (h t) t φ) θ)ᵀ *ᵥ a t := rfl

/-! ### Section 1.2 & 2.5: ReLU Activation, Step Derivative, and GCDE Dynamics -/

/-- Scalar rectified linear unit $\mathrm{ReLU}(x) = \max(0, x)$. -/
@[expose] def relu (x : ℝ) : ℝ := max 0 x

lemma relu_def (x : ℝ) : relu x = max 0 x := rfl

@[simp]
lemma relu_of_pos {x : ℝ} (hx : 0 < x) : relu x = x :=
  max_eq_right (le_of_lt hx)

@[simp]
lemma relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 :=
  max_eq_left hx

lemma relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_left 0 x

/-- Binary step function $\mathrm{step}(x) = \mathbf{1}_{x > 0}$ representing the derivative of
$\mathrm{ReLU}$ (Equation (29)). -/
@[expose] noncomputable def step (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

lemma step_def (x : ℝ) : step x = if 0 < x then 1 else 0 := rfl

@[simp]
lemma step_of_pos {x : ℝ} (hx : 0 < x) : step x = 1 :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)

@[simp]
lemma step_of_nonpos {x : ℝ} (hx : x ≤ 0) : step x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ False.elim ((not_lt.mpr hx) h)

/-- Entrywise application of `relu` to a matrix. -/
@[expose] def reluMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  M.map relu

lemma reluMatrix_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    reluMatrix M = M.map relu := rfl

@[simp]
lemma reluMatrix_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    reluMatrix M i j = relu (M i j) := rfl

/-- Entrywise application of `step` to a matrix (Equation (29)). -/
@[expose] noncomputable def stepMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  M.map step

lemma stepMatrix_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    stepMatrix M = M.map step := rfl

@[simp]
lemma stepMatrix_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    stepMatrix M i j = step (M i j) := rfl

/-- Graph Convolutional Neural ODE vector field $f(H, A, W) = \mathrm{ReLU}(A H W)$
(Equation (6)). -/
@[expose] def gcdeDynamics {N C : ℕ}
    (H : Matrix (Fin N) (Fin C) ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ)
    (W : Matrix (Fin C) (Fin C) ℝ) : Matrix (Fin N) (Fin C) ℝ :=
  reluMatrix (A * H * W)

lemma gcdeDynamics_def {N C : ℕ}
    (H : Matrix (Fin N) (Fin C) ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ)
    (W : Matrix (Fin C) (Fin C) ℝ) :
    gcdeDynamics H A W = reluMatrix (A * H * W) := rfl

/-! ### Section 1.5: Row-Major and Column-Major Matrix Unrolling and Rolling -/

/-- Row-major matrix unrolling
$\mathrm{unroll}_{\mathrm{row}} : \mathbb{R}^{m \times n} \to \mathbb{R}^{mn}$
(Equations (10)–(11)). -/
@[expose] def unrollRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Fin (m * n) → ℝ :=
  Matrix.lexRowMatrixEquiv m n ℝ A

/-- Row-major vector rolling
$\mathrm{roll}_{\mathrm{row}} : \mathbb{R}^{mn} \to \mathbb{R}^{m \times n}$
(Equations (10)–(11)). -/
@[expose] def rollRow {m n : ℕ} (v : Fin (m * n) → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (Matrix.lexRowMatrixEquiv m n ℝ).symm v

/-- Column-major matrix unrolling
$\mathrm{unroll}_{\mathrm{col}} : \mathbb{R}^{m \times n} \to \mathbb{R}^{nm}$
(Equations (10)–(11)). -/
@[expose] def unrollCol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Fin (n * m) → ℝ :=
  Matrix.lexColMatrixEquiv m n ℝ A

/-- Column-major vector rolling
$\mathrm{roll}_{\mathrm{col}} : \mathbb{R}^{nm} \to \mathbb{R}^{m \times n}$
(Equations (10)–(11)). -/
@[expose] def rollCol {m n : ℕ} (v : Fin (n * m) → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (Matrix.lexColMatrixEquiv m n ℝ).symm v

@[simp]
lemma unrollRow_finProdFinEquiv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    unrollRow A (finProdFinEquiv (i, j)) = A i j := by
  simp [unrollRow]

@[simp]
lemma rollRow_apply {m n : ℕ} (v : Fin (m * n) → ℝ) (i : Fin m) (j : Fin n) :
    rollRow v i j = v (finProdFinEquiv (i, j)) := by
  simp [rollRow]

@[simp]
lemma rollRow_unrollRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    rollRow (unrollRow A) = A :=
  (Matrix.lexRowMatrixEquiv m n ℝ).symm_apply_apply A

@[simp]
lemma unrollRow_rollRow {m n : ℕ} (v : Fin (m * n) → ℝ) :
    unrollRow (rollRow v) = v :=
  (Matrix.lexRowMatrixEquiv m n ℝ).apply_symm_apply v

@[simp]
lemma unrollCol_finProdFinEquiv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (i : Fin m) :
    unrollCol A (finProdFinEquiv (j, i)) = A i j := by
  simp [unrollCol]

@[simp]
lemma rollCol_apply {m n : ℕ} (v : Fin (n * m) → ℝ) (i : Fin m) (j : Fin n) :
    rollCol v i j = v (finProdFinEquiv (j, i)) := by
  simp [rollCol]

@[simp]
lemma rollCol_unrollCol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    rollCol (unrollCol A) = A :=
  (Matrix.lexColMatrixEquiv m n ℝ).symm_apply_apply A

@[simp]
lemma unrollCol_rollCol {m n : ℕ} (v : Fin (n * m) → ℝ) :
    unrollCol (rollCol v) = v :=
  (Matrix.lexColMatrixEquiv m n ℝ).apply_symm_apply v

lemma unrollCol_eq_unrollRow_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    unrollCol A = unrollRow Aᵀ :=
  Matrix.lexColMatrixEquiv_eq_lexRowMatrixEquiv_transpose m n A

lemma rollCol_eq_transpose_rollRow {n p : ℕ} (w : Fin (p * n) → ℝ) :
    rollCol (m := n) (n := p) w = (rollRow (m := p) (n := n) w)ᵀ := by
  ext j k
  simp

/-! ### Sections 2.1–2.6: Unrolled Matrix Products and Explicit Jacobians -/

/-- Unrolled left matrix multiplication $\widehat{g}(\mathbf{a}) =
\mathrm{unroll}_{\mathrm{row}}(X \mathrm{roll}_{\mathrm{col}}(\mathbf{a}))$
for $X \in \mathbb{R}^{m \times n}$ and $A \in \mathbb{R}^{n \times p}$ (Equations (13), (15)). -/
@[expose] def gHat {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (p : ℕ) (a : Fin (p * n) → ℝ) :
    Fin (m * p) → ℝ :=
  unrollRow (X * rollCol a)

lemma gHat_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (p : ℕ) (a : Fin (p * n) → ℝ) :
    gHat X p a = unrollRow (X * rollCol a) := rfl

/-- Unrolled right matrix multiplication $\widehat{h}(\mathbf{b}) =
\mathrm{unroll}_{\mathrm{row}}(\mathrm{roll}_{\mathrm{row}}(\mathbf{b}) Y)$
for $B \in \mathbb{R}^{m \times p}$ and $Y \in \mathbb{R}^{p \times q}$ (Equations (14), (16)). -/
@[expose] def hHat (m : ℕ) {p q : ℕ} (Y : Matrix (Fin p) (Fin q) ℝ) (b : Fin (m * p) → ℝ) :
    Fin (m * q) → ℝ :=
  unrollRow (rollRow b * Y)

lemma hHat_def (m : ℕ) {p q : ℕ} (Y : Matrix (Fin p) (Fin q) ℝ) (b : Fin (m * p) → ℝ) :
    hHat m Y b = unrollRow (rollRow b * Y) := rfl

/-- Unrolled three-matrix product $\widehat{f}(\mathbf{a}) =
\mathrm{unroll}_{\mathrm{row}}(X \mathrm{roll}_{\mathrm{col}}(\mathbf{a}) Y)$
for $f(A) = X A Y$ (Section 2). -/
@[expose] def fHat {m n p q : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin p) (Fin q) ℝ)
    (a : Fin (p * n) → ℝ) : Fin (m * q) → ℝ :=
  unrollRow (X * rollCol a * Y)

lemma fHat_def {m n p q : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin p) (Fin q) ℝ)
    (a : Fin (p * n) → ℝ) :
    fHat X Y a = unrollRow (X * rollCol a * Y) := rfl

lemma hHat_comp_gHat {m n p q : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin p) (Fin q) ℝ) :
    hHat m Y ∘ gHat X p = fHat X Y := by
  ext a
  simp [hHat_def, gHat_def, fHat_def]

/-- Explicit Jacobian matrix $J_{\widehat{g}} \in \mathbb{R}^{mp \times pn}$ for $g(A) = X A$
with row-major output $B$ and column-major input $A$ (Equation (17)). -/
@[expose] def jacLeftMulMat {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (p : ℕ) :
    Matrix (Fin (m * p)) (Fin (p * n)) ℝ :=
  Matrix.of fun r c ↦
    let ik := finProdFinEquiv.symm r
    let k'j := finProdFinEquiv.symm c
    if ik.2 = k'j.1 then X ik.1 k'j.2 else 0

@[simp]
lemma jacLeftMulMat_finProdFinEquiv {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (p : ℕ)
    (i : Fin m) (k k' : Fin p) (j : Fin n) :
    jacLeftMulMat X p (finProdFinEquiv (i, k)) (finProdFinEquiv (k', j)) =
      if k = k' then X i j else 0 := by
  rw [jacLeftMulMat, Matrix.of_apply, finProdFinEquiv.symm_apply_apply,
    finProdFinEquiv.symm_apply_apply]

/-- Explicit Jacobian matrix $J_{\widehat{h}} = I_m \otimes Y^T \in \mathbb{R}^{mq \times mp}$ for
$h(B) = B Y$ with row-major $B$ and $C$ (Equation (18)). -/
@[expose] def jacRightMulMat (m : ℕ) {p q : ℕ} (Y : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin (m * q)) (Fin (m * p)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Yᵀ)

lemma jacRightMulMat_def (m : ℕ) {p q : ℕ} (Y : Matrix (Fin p) (Fin q) ℝ) :
    jacRightMulMat m Y =
      Matrix.reindex finProdFinEquiv finProdFinEquiv ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Yᵀ) :=
  rfl

@[simp]
lemma jacRightMulMat_finProdFinEquiv (m : ℕ) {p q : ℕ} (Y : Matrix (Fin p) (Fin q) ℝ)
    (i i' : Fin m) (l : Fin q) (k : Fin p) :
    jacRightMulMat m Y (finProdFinEquiv (i, l)) (finProdFinEquiv (i', k)) =
      if i = i' then Y k l else 0 := by
  simp [jacRightMulMat, Matrix.reindex_apply, Matrix.one_apply]

/-- Explicit Jacobian matrix $J_{\widehat{h} \circ \widehat{g}} \in \mathbb{R}^{mq \times pn}$ for
$f(A) = X A Y$, whose $(i, k)$ block of size $q \times n$ is $\mathbf{y}_{k,:}^T \mathbf{x}_{i,:}$
(Equation (20)). -/
@[expose] def jacBilinearMat {m n p q : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin (m * q)) (Fin (p * n)) ℝ :=
  Matrix.of fun r c ↦
    let il := finProdFinEquiv.symm r
    let kj := finProdFinEquiv.symm c
    Y kj.1 il.2 * X il.1 kj.2

@[simp]
lemma jacBilinearMat_finProdFinEquiv {m n p q : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin p) (Fin q) ℝ)
    (i : Fin m) (l : Fin q) (k : Fin p) (j : Fin n) :
    jacBilinearMat X Y (finProdFinEquiv (i, l)) (finProdFinEquiv (k, j)) =
      Y k l * X i j := by
  rw [jacBilinearMat, Matrix.of_apply, finProdFinEquiv.symm_apply_apply,
    finProdFinEquiv.symm_apply_apply]

/-- Matrix reshaping inverse to column-major unrolling: reshapes a $(p \cdot n)$-vector into
an $n \times p$ matrix via `rollCol` (equivalently `(rollRow w)ᵀ`, Equations (27)–(28), (31)). -/
@[expose] def vectorizedColPullback {n p : ℕ} (w : Fin (p * n) → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  rollCol w

lemma vectorizedColPullback_def {n p : ℕ} (w : Fin (p * n) → ℝ) :
    vectorizedColPullback w = rollCol w := rfl

lemma vectorizedColPullback_eq_transpose_rollRow {n p : ℕ} (w : Fin (p * n) → ℝ) :
    vectorizedColPullback w = (rollRow (m := p) (n := n) w)ᵀ :=
  rollCol_eq_transpose_rollRow w

/-- Unrolled GCDE dynamics as a function of column-unrolled hidden state $\mathbf{h}$
(Equation (22)). -/
@[expose] def gcdeStateHat {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (W : Matrix (Fin C) (Fin C) ℝ)
    (h : Fin (C * N) → ℝ) : Fin (N * C) → ℝ :=
  unrollRow (gcdeDynamics (rollCol h) A W)

lemma gcdeStateHat_def {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (W : Matrix (Fin C) (Fin C) ℝ)
    (h : Fin (C * N) → ℝ) :
    gcdeStateHat A W h = unrollRow (gcdeDynamics (rollCol h) A W) := rfl

/-- Unrolled GCDE dynamics as a function of row-unrolled hidden state $\mathbf{h}$
(Equation (22)). -/
@[expose] def gcdeStateRowHat {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (W : Matrix (Fin C) (Fin C) ℝ)
    (h : Fin (N * C) → ℝ) : Fin (N * C) → ℝ :=
  unrollRow (gcdeDynamics (rollRow h) A W)

lemma gcdeStateRowHat_def {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (W : Matrix (Fin C) (Fin C) ℝ)
    (h : Fin (N * C) → ℝ) :
    gcdeStateRowHat A W h = unrollRow (gcdeDynamics (rollRow h) A W) := rfl

/-- Unrolled GCDE dynamics as a function of column-unrolled filter matrix $\mathbf{w}$
(Equation (23)). -/
@[expose] def gcdeParamHat {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (H : Matrix (Fin N) (Fin C) ℝ)
    (w : Fin (C * C) → ℝ) : Fin (N * C) → ℝ :=
  unrollRow (gcdeDynamics H A (rollCol w))

lemma gcdeParamHat_def {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (H : Matrix (Fin N) (Fin C) ℝ)
    (w : Fin (C * C) → ℝ) :
    gcdeParamHat A H w = unrollRow (gcdeDynamics H A (rollCol w)) := rfl

/-- Unrolled GCDE dynamics as a function of row-unrolled filter matrix $\mathbf{w}$
(Equation (23)). -/
@[expose] def gcdeParamRowHat {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (H : Matrix (Fin N) (Fin C) ℝ)
    (w : Fin (C * C) → ℝ) : Fin (N * C) → ℝ :=
  unrollRow (gcdeDynamics H A (rollRow w))

lemma gcdeParamRowHat_def {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (H : Matrix (Fin N) (Fin C) ℝ)
    (w : Fin (C * C) → ℝ) :
    gcdeParamRowHat A H w = unrollRow (gcdeDynamics H A (rollRow w)) := rfl

end Papers.arxiv_2209_06886
