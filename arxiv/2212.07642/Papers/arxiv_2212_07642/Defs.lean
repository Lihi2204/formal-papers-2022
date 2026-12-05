module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Baranzini, Ivan Beschastnyi, "Morse
   index and determinant of block Jacobi matrices via optimal control", arXiv:2212.07642v1,
   https://arxiv.org/abs/2212.07642. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Definitions and LQR--Jacobi Correspondence (`arXiv:2212.07642v1`, Section 1)

This module formalizes Section 1 of Stefano Baranzini and Ivan Beschastnyi,
*Morse index and determinant of block Jacobi matrices via optimal control* (`arXiv:2212.07642v1`):

1. **Block Jacobi matrices** (`blockJacobiMatrix`, equation `(1)`
   `\label{eq: jacobi_matrix_blocks}`):
   $N \times N$ block-tridiagonal matrices with $n \times n$ diagonal blocks $S_k$ and
   superdiagonal blocks $R_k$ on `Fin N × Fin n`, with symmetry when every $S_k$ is symmetric.
2. **Discrete LQR systems and Assumption 1** (`LQRSystem`, `LQRSystem.InvertibilityAssumption`):
state dynamics $x_{k+1} - x_k = A_k x_k + B_k u_k$
   (equation `(3)` `\label{eq: difference eq}`), Gram matrices $\Gamma_k = B_k B_k^T$, and
   propagators $P_i^j = \prod_{r=i}^{j-1} (I + A_r)$ with full cocycle identities.
3. **Quadratic cost functionals and LQR--Jacobi correspondence** (`LQRSystem.functionalBilin`,
   `LQRSystem.functionalQuad`, `LQRSystem.jacobiS`, `LQRSystem.jacobiR`,
   `LQRSystem.ofBlockJacobi`, equations `(4)` and `(5)` `\label{eq: functional}`).
4. **Discrete Hamiltonian step matrices and flow** (`LQRSystem.stepMatrix`, `LQRSystem.flow`,
   `LQRSystem.flow1`, `LQRSystem.flow2`, `LQRSystem.flow3`, `LQRSystem.flow4`,
   `LQRSystem.QPerpMatrix`).
-/

public section

namespace Papers.arxiv_2212_07642

open Matrix Finset

noncomputable section

/-! ### 1. Block Jacobi matrices (Equation (1)) -/

/-- The $N \times N$ block Jacobi matrix $\mathcal{I}$ of order $nN \times nN$ (equation `(1)`)
with $n \times n$ diagonal blocks $S_k$, superdiagonal blocks
$R_k$ at block position $(k, k+1)$, and transposed subdiagonal blocks $R_k^T$ at $(k+1, k)$. -/
def blockJacobiMatrix {n N : ℕ} (S R : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  Matrix.of fun p q ↦
    if p.1.val = q.1.val then S p.1 p.2 q.2
    else if p.1.val + 1 = q.1.val then R p.1 p.2 q.2
    else if q.1.val + 1 = p.1.val then (R q.1)ᵀ p.2 q.2
    else 0

theorem blockJacobiMatrix_def {n N : ℕ} (S R : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    blockJacobiMatrix S R = Matrix.of fun p q ↦
      if p.1.val = q.1.val then S p.1 p.2 q.2
      else if p.1.val + 1 = q.1.val then R p.1 p.2 q.2
      else if q.1.val + 1 = p.1.val then (R q.1)ᵀ p.2 q.2
      else 0 := by rfl

@[simp]
theorem blockJacobiMatrix_apply {n N : ℕ}
    (S R : Fin N → Matrix (Fin n) (Fin n) ℝ) (p q : Fin N × Fin n) :
    blockJacobiMatrix S R p q =
      if p.1.val = q.1.val then S p.1 p.2 q.2
      else if p.1.val + 1 = q.1.val then R p.1 p.2 q.2
      else if q.1.val + 1 = p.1.val then (R q.1)ᵀ p.2 q.2
      else 0 := by rfl

/-- When every diagonal block $S_k$ is symmetric, the block Jacobi matrix $\mathcal{I}$ is
symmetric. -/
theorem isSymm_blockJacobiMatrix {n N : ℕ}
    {S R : Fin N → Matrix (Fin n) (Fin n) ℝ} (hS : ∀ k : Fin N, (S k).IsSymm) :
    (blockJacobiMatrix S R).IsSymm := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [transpose_apply, blockJacobiMatrix_apply]
  by_cases hij : j.val = i.val
  · have hij' : i = j := Fin.ext hij.symm
    subst hij'
    have hSa := congrFun (congrFun (hS i) a) b
    simp only [transpose_apply] at hSa
    simp [hSa]
  · simp only [hij, Ne.symm hij, ↓reduceIte]
    by_cases h1 : j.val + 1 = i.val
    · have h2 : i.val + 1 ≠ j.val := by omega
      simp [h1, h2]
    · by_cases h2 : i.val + 1 = j.val <;> simp [h1, h2]

/-- The blockwise quadratic form $\langle x, \mathcal{I} x \rangle$ on interior state vectors
$x = (x_1, \dots, x_N) : \text{Fin } N \to \text{Fin } n \to \mathbb{R}$. -/
def blockJacobiQuadEval {n N : ℕ}
    (S R : Fin N → Matrix (Fin n) (Fin n) ℝ) (x : Fin N → Fin n → ℝ) : ℝ :=
  dotProduct (Function.uncurry x) (blockJacobiMatrix S R *ᵥ Function.uncurry x)

theorem blockJacobiQuadEval_def {n N : ℕ}
    (S R : Fin N → Matrix (Fin n) (Fin n) ℝ) (x : Fin N → Fin n → ℝ) :
    blockJacobiQuadEval S R x =
      dotProduct (Function.uncurry x) (blockJacobiMatrix S R *ᵥ Function.uncurry x) := by rfl

/-! ### 2. Discrete LQR systems, Assumption 1, and propagators $P_i^j$ -/

/-- A discrete linear-quadratic regulator (LQR) system in $\mathbb{R}^n$ with state dynamics
$x_{k+1} - x_k = A_k x_k + B_k u_k$ (equation `(3)`) and symmetric
state-weight matrices $Q_k$ (equation `(4)`). -/
structure LQRSystem (n : ℕ) where
  /-- State transition increment matrices $A_k \in \mathrm{Mat}_{n \times n}(\mathbb{R})$. -/
  A : ℕ → Matrix (Fin n) (Fin n) ℝ
  /-- Control input matrices $B_k \in \mathrm{Mat}_{n \times n}(\mathbb{R})$. -/
  B : ℕ → Matrix (Fin n) (Fin n) ℝ
  /-- State quadratic weight matrices $Q_k \in \mathrm{Mat}_{n \times n}(\mathbb{R})$. -/
  Q : ℕ → Matrix (Fin n) (Fin n) ℝ

namespace LQRSystem

variable {n : ℕ}

/-- **Assumption 1**: the matrices $B_k$ and $I + A_k$ in
equation `(3)` are invertible for every $k$. -/
def InvertibilityAssumption (sys : LQRSystem n) : Prop :=
  ∀ k : ℕ, IsUnit (sys.B k).det ∧ IsUnit (1 + sys.A k).det

@[simp]
theorem invertibilityAssumption_iff (sys : LQRSystem n) :
    sys.InvertibilityAssumption ↔
      ∀ k : ℕ, IsUnit (sys.B k).det ∧ IsUnit (1 + sys.A k).det := by rfl

/-- Standing symmetry condition $Q_k^T = Q_k$ for the quadratic weights in equation `(4)`. -/
def IsSymmetricQ (sys : LQRSystem n) : Prop := ∀ k : ℕ, (sys.Q k).IsSymm

@[simp]
theorem isSymmetricQ_iff (sys : LQRSystem n) :
    sys.IsSymmetricQ ↔ ∀ k : ℕ, (sys.Q k).IsSymm := by rfl

theorem InvertibilityAssumption.isUnit_det_B {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (k : ℕ) : IsUnit (sys.B k).det := (h k).1

theorem InvertibilityAssumption.isUnit_det_one_add_A {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (k : ℕ) : IsUnit (1 + sys.A k).det := (h k).2

theorem InvertibilityAssumption.isUnit_B {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (k : ℕ) : IsUnit (sys.B k) :=
  (isUnit_iff_isUnit_det (sys.B k)).mpr (h.isUnit_det_B k)

theorem InvertibilityAssumption.isUnit_one_add_A {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (k : ℕ) : IsUnit (1 + sys.A k) :=
  (isUnit_iff_isUnit_det (1 + sys.A k)).mpr (h.isUnit_det_one_add_A k)

/-- The symmetric matrix $\Gamma_k := B_k B_k^T$ (Section 1.1, line 161 and Section 2, line 402). -/
def Gamma (sys : LQRSystem n) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ := sys.B k * (sys.B k)ᵀ

theorem Gamma_def (sys : LQRSystem n) (k : ℕ) : sys.Gamma k = sys.B k * (sys.B k)ᵀ := by rfl

/-- The inverse Gram matrix $\Gamma_k^{-1} := (B_k^{-1})^T B_k^{-1}$ (Section 1.1, line 161). -/
def GammaInv (sys : LQRSystem n) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ := (sys.B k)⁻¹ᵀ * (sys.B k)⁻¹

theorem GammaInv_def (sys : LQRSystem n) (k : ℕ) :
    sys.GammaInv k = (sys.B k)⁻¹ᵀ * (sys.B k)⁻¹ := by rfl

theorem isSymm_Gamma (sys : LQRSystem n) (k : ℕ) : (sys.Gamma k).IsSymm := by
  rw [IsSymm, Gamma_def, transpose_mul, transpose_transpose]

theorem isSymm_GammaInv (sys : LQRSystem n) (k : ℕ) : (sys.GammaInv k).IsSymm := by
  rw [IsSymm, GammaInv_def, transpose_mul, transpose_transpose]

theorem Gamma_mul_GammaInv {sys : LQRSystem n} (h : sys.InvertibilityAssumption) (k : ℕ) :
    sys.Gamma k * sys.GammaInv k = 1 := by
  have hB : IsUnit (sys.B k).det := h.isUnit_det_B k
  have hBt : IsUnit (sys.B k)ᵀ.det := by rw [det_transpose]; exact hB
  rw [Gamma_def, GammaInv_def, transpose_nonsing_inv]
  calc sys.B k * (sys.B k)ᵀ * ((sys.B k)ᵀ⁻¹ * (sys.B k)⁻¹)
      = sys.B k * ((sys.B k)ᵀ * (sys.B k)ᵀ⁻¹) * (sys.B k)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mul_nonsing_inv _ hBt, Matrix.mul_one, mul_nonsing_inv _ hB]

theorem GammaInv_mul_Gamma {sys : LQRSystem n} (h : sys.InvertibilityAssumption) (k : ℕ) :
    sys.GammaInv k * sys.Gamma k = 1 := by
  have hB : IsUnit (sys.B k).det := h.isUnit_det_B k
  have hBt : IsUnit (sys.B k)ᵀ.det := by rw [det_transpose]; exact hB
  rw [Gamma_def, GammaInv_def, transpose_nonsing_inv]
  calc (sys.B k)ᵀ⁻¹ * (sys.B k)⁻¹ * (sys.B k * (sys.B k)ᵀ)
      = (sys.B k)ᵀ⁻¹ * ((sys.B k)⁻¹ * sys.B k) * (sys.B k)ᵀ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul _ hB, Matrix.mul_one, nonsing_inv_mul _ hBt]

theorem Gamma_inv_eq_GammaInv {sys : LQRSystem n} (h : sys.InvertibilityAssumption) (k : ℕ) :
    (sys.Gamma k)⁻¹ = sys.GammaInv k :=
  inv_eq_right_inv (sys.Gamma_mul_GammaInv h k)

theorem isUnit_det_Gamma {sys : LQRSystem n} (h : sys.InvertibilityAssumption) (k : ℕ) :
    IsUnit (sys.Gamma k).det := by
  rw [Gamma_def, det_mul, det_transpose]
  exact (h.isUnit_det_B k).mul (h.isUnit_det_B k)

theorem isUnit_det_GammaInv {sys : LQRSystem n} (h : sys.InvertibilityAssumption) (k : ℕ) :
    IsUnit (sys.GammaInv k).det := by
  rw [← sys.Gamma_inv_eq_GammaInv h k, det_nonsing_inv]
  exact (sys.isUnit_det_Gamma h k).ringInverse

/-- Forward propagator product $\prod_{r=i}^{i+d-1} (I + A_r)$ (ordered from right to left so
step $r$ multiplies on the left). -/
def propagatorUp (sys : LQRSystem n) (i : ℕ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | d + 1 => (1 + sys.A (i + d)) * sys.propagatorUp i d

@[simp]
theorem propagatorUp_zero (sys : LQRSystem n) (i : ℕ) : sys.propagatorUp i 0 = 1 := by rfl

@[simp]
theorem propagatorUp_succ (sys : LQRSystem n) (i d : ℕ) :
    sys.propagatorUp i (d + 1) = (1 + sys.A (i + d)) * sys.propagatorUp i d := by rfl

theorem propagatorUp_one (sys : LQRSystem n) (i : ℕ) :
    sys.propagatorUp i 1 = 1 + sys.A i := by simp [propagatorUp]

theorem propagatorUp_add (sys : LQRSystem n) (i d₁ d₂ : ℕ) :
    sys.propagatorUp i (d₁ + d₂) =
      sys.propagatorUp (i + d₁) d₂ * sys.propagatorUp i d₁ := by
  induction d₂ with
  | zero => simp
  | succ d₂ ih =>
    rw [← Nat.add_assoc, propagatorUp_succ, ih, propagatorUp_succ,
      Nat.add_assoc i d₁ d₂, Matrix.mul_assoc]

theorem isUnit_det_propagatorUp {sys : LQRSystem n} (h : sys.InvertibilityAssumption)
    (i d : ℕ) : IsUnit (sys.propagatorUp i d).det := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [propagatorUp_succ, det_mul]
    exact (h.isUnit_det_one_add_A (i + d)).mul ih

/-- The transition propagator $P_i^j$ (Section 1.2, lines 183--189):
$P_i^j = \prod_{r=i}^{j-1} (I + A_r)$ for $i \le j$, and $P_i^j = (P_j^i)^{-1}$ for $j < i$. -/
def propagator (sys : LQRSystem n) (i j : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  if i ≤ j then sys.propagatorUp i (j - i) else (sys.propagatorUp j (i - j))⁻¹

theorem propagator_def (sys : LQRSystem n) (i j : ℕ) :
    sys.propagator i j =
      if i ≤ j then sys.propagatorUp i (j - i) else (sys.propagatorUp j (i - j))⁻¹ := by rfl

@[simp]
theorem propagator_self (sys : LQRSystem n) (i : ℕ) : sys.propagator i i = 1 := by
  simp [propagator_def]

theorem propagator_of_le (sys : LQRSystem n) {i j : ℕ} (hij : i ≤ j) :
    sys.propagator i j = sys.propagatorUp i (j - i) := by simp [propagator_def, hij]

@[simp]
theorem propagator_succ_right (sys : LQRSystem n) (k : ℕ) :
    sys.propagator k (k + 1) = 1 + sys.A k := by
  rw [propagator_of_le sys (Nat.le_add_right k 1), Nat.add_sub_cancel_left, propagatorUp_one]

@[simp]
theorem propagator_succ_left (sys : LQRSystem n) (k : ℕ) :
    sys.propagator (k + 1) k = (1 + sys.A k)⁻¹ := by
  simp [propagator_def, Nat.not_succ_le_self k]

theorem isUnit_det_propagator {sys : LQRSystem n} (h : sys.InvertibilityAssumption)
    (i j : ℕ) : IsUnit (sys.propagator i j).det := by
  rw [propagator_def]
  split_ifs with hij
  · exact sys.isUnit_det_propagatorUp h i (j - i)
  · rw [det_nonsing_inv]; exact (sys.isUnit_det_propagatorUp h j (i - j)).ringInverse

theorem propagator_mul_of_le (sys : LQRSystem n) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    sys.propagator j k * sys.propagator i j = sys.propagator i k := by
  rw [sys.propagator_of_le hij, sys.propagator_of_le hjk, sys.propagator_of_le (hij.trans hjk),
    show k - i = (j - i) + (k - j) by omega, sys.propagatorUp_add i (j - i) (k - j),
    show i + (j - i) = j by omega]

theorem propagator_inv {sys : LQRSystem n} (h : sys.InvertibilityAssumption) (i j : ℕ) :
    (sys.propagator i j)⁻¹ = sys.propagator j i := by
  by_cases hij : i ≤ j
  · by_cases heq : i = j
    · subst heq; simp
    · have hnot : ¬ j ≤ i := by omega
      simp [propagator_def, hij, hnot]
  · rw [sys.propagator_of_le (by omega : j ≤ i)]
    simp only [propagator_def, hij, ↓reduceIte]
    exact nonsing_inv_nonsing_inv (sys.propagatorUp j (i - j))
      (sys.isUnit_det_propagatorUp h j (i - j))

theorem propagator_mul_cancel {sys : LQRSystem n} (h : sys.InvertibilityAssumption) (i j : ℕ) :
    sys.propagator j i * sys.propagator i j = 1 := by
  rw [← sys.propagator_inv h i j, nonsing_inv_mul _ (sys.isUnit_det_propagator h i j)]

private theorem propagator_eq_mul_inv_of_le {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {m i j : ℕ} (hmi : m ≤ i) (hmj : m ≤ j) :
    sys.propagator i j = sys.propagator m j * (sys.propagator m i)⁻¹ := by
  by_cases h1 : i ≤ j
  · rw [← sys.propagator_mul_of_le hmi h1, Matrix.mul_assoc,
      mul_nonsing_inv _ (sys.isUnit_det_propagator h m i), Matrix.mul_one]
  · rw [← sys.propagator_mul_of_le hmj (by omega : j ≤ i), Matrix.mul_inv_rev,
      sys.propagator_inv h j i, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (sys.isUnit_det_propagator h m j), Matrix.one_mul]

/-- Cocycle identity $P_j^k P_i^j = P_i^k$ for all $i, j, k \in \mathbb{N}$ under Assumption 1. -/
theorem propagator_mul {sys : LQRSystem n} (h : sys.InvertibilityAssumption) (i j k : ℕ) :
    sys.propagator j k * sys.propagator i j = sys.propagator i k := by
  let m := min i (min j k)
  have hmi : m ≤ i := Nat.min_le_left i (min j k)
  have hmj : m ≤ j := (Nat.min_le_right i (min j k)).trans (Nat.min_le_left j k)
  have hmk : m ≤ k := (Nat.min_le_right i (min j k)).trans (Nat.min_le_right j k)
  rw [sys.propagator_eq_mul_inv_of_le h hmj hmk, sys.propagator_eq_mul_inv_of_le h hmi hmj,
    sys.propagator_eq_mul_inv_of_le h hmi hmk]
  calc sys.propagator m k * (sys.propagator m j)⁻¹ *
        (sys.propagator m j * (sys.propagator m i)⁻¹)
      = sys.propagator m k * ((sys.propagator m j)⁻¹ * sys.propagator m j) *
          (sys.propagator m i)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = sys.propagator m k * (sys.propagator m i)⁻¹ := by
        rw [nonsing_inv_mul _ (sys.isUnit_det_propagator h m j), Matrix.mul_one]

/-! ### 3. Control space, state trajectories, endpoint map, and functional $\mathcal{J}$ -/

/-- The finite-dimensional space of discrete controls
$u = (u_0, \dots, u_N) \in (\mathbb{R}^n)^{N+1}$ on horizon $N$ (Section 1.1, line 147). -/
abbrev ControlSpace (n N : ℕ) : Type := Fin (N + 1) → Fin n → ℝ

/-- Component $k \in \mathbb{N}$ of a control $u \in \text{ControlSpace } n\; N$ (zero for
$k > N$). -/
def controlAt {N : ℕ} (u : ControlSpace n N) (k : ℕ) : Fin n → ℝ :=
  if h : k < N + 1 then u ⟨k, h⟩ else 0

@[simp]
theorem controlAt_fin {N : ℕ} (u : ControlSpace n N) (k : Fin (N + 1)) :
    controlAt u k.val = u k := by simp [controlAt, k.isLt]

theorem controlAt_of_lt {N : ℕ} (u : ControlSpace n N) {k : ℕ} (hk : k < N + 1) :
    controlAt u k = u ⟨k, hk⟩ := by simp [controlAt, hk]

theorem controlAt_of_ge {N : ℕ} (u : ControlSpace n N) {k : ℕ} (hk : N + 1 ≤ k) :
    controlAt u k = 0 := by
  have hnot : ¬ k < N + 1 := by omega
  simp [controlAt, hnot]

@[simp]
theorem controlAt_zero_control {N : ℕ} (k : ℕ) :
    controlAt (0 : ControlSpace n N) k = 0 := by simp [controlAt]

@[simp]
theorem controlAt_add {N : ℕ} (u v : ControlSpace n N) (k : ℕ) :
    controlAt (u + v) k = controlAt u k + controlAt v k := by
  by_cases hk : k < N + 1 <;> simp [controlAt, hk]

@[simp]
theorem controlAt_smul {N : ℕ} (c : ℝ) (u : ControlSpace n N) (k : ℕ) :
    controlAt (c • u) k = c • controlAt u k := by
  by_cases hk : k < N + 1 <;> simp [controlAt, hk]

/-- The state trajectory $x_k(u)$ starting from $x_0 = 0$ and evolving by equation `(3)`
$x_{k+1} - x_k = A_k x_k + B_k u_k$, i.e. $x_{k+1} = (I + A_k) x_k + B_k u_k$. -/
def stateTrajectory {N : ℕ} (sys : LQRSystem n) (u : ControlSpace n N) : ℕ → Fin n → ℝ
  | 0 => 0
  | k + 1 => (1 + sys.A k) *ᵥ sys.stateTrajectory u k + sys.B k *ᵥ controlAt u k

@[simp]
theorem stateTrajectory_zero {N : ℕ} (sys : LQRSystem n) (u : ControlSpace n N) :
    sys.stateTrajectory u 0 = 0 := by rfl

@[simp]
theorem stateTrajectory_succ {N : ℕ} (sys : LQRSystem n) (u : ControlSpace n N) (k : ℕ) :
    sys.stateTrajectory u (k + 1) =
      (1 + sys.A k) *ᵥ sys.stateTrajectory u k + sys.B k *ᵥ controlAt u k := by rfl

/-- The difference equation `(3)`:
$x_{k+1} - x_k = A_k x_k + B_k u_k$. -/
theorem stateTrajectory_sub {N : ℕ} (sys : LQRSystem n) (u : ControlSpace n N) (k : ℕ) :
    sys.stateTrajectory u (k + 1) - sys.stateTrajectory u k =
      sys.A k *ᵥ sys.stateTrajectory u k + sys.B k *ᵥ controlAt u k := by
  rw [stateTrajectory_succ, add_mulVec, one_mulVec]; ext i; simp; ring

/-- The explicit endpoint map $E^k : \text{ControlSpace } n\; N \to_{\mathbb{R}} \mathbb{R}^n$
(equation `(8)`): $E^k(u) = \sum_{j=0}^{k-1} P_{j+1}^k B_j u_j$. -/
def endpointMap (sys : LQRSystem n) (N k : ℕ) : ControlSpace n N →ₗ[ℝ] (Fin n → ℝ) where
  toFun u := ∑ j ∈ Finset.range k, (sys.propagator (j + 1) k * sys.B j) *ᵥ controlAt u j
  map_add' u v := by simp only [controlAt_add, mulVec_add, Finset.sum_add_distrib]
  map_smul' c u := by simp only [controlAt_smul, mulVec_smul, RingHom.id_apply, Finset.smul_sum]

theorem endpointMap_apply (sys : LQRSystem n) (N k : ℕ) (u : ControlSpace n N) :
    sys.endpointMap N k u =
      ∑ j ∈ Finset.range k, (sys.propagator (j + 1) k * sys.B j) *ᵥ controlAt u j := by rfl

@[simp]
theorem endpointMap_zero (sys : LQRSystem n) (N : ℕ) (u : ControlSpace n N) :
    sys.endpointMap N 0 u = 0 := by simp [endpointMap_apply]

/-- Recurrence relation $E^{k+1}(u) = P_k^{k+1} E^k(u) + B_k u_k$ (equation `(15)`). -/
theorem endpointMap_succ (sys : LQRSystem n) (N k : ℕ) (u : ControlSpace n N) :
    sys.endpointMap N (k + 1) u =
      sys.propagator k (k + 1) *ᵥ sys.endpointMap N k u + sys.B k *ᵥ controlAt u k := by
  rw [endpointMap_apply, Finset.sum_range_succ, propagator_self, Matrix.one_mul,
    endpointMap_apply, mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mulVec_mulVec, ← Matrix.mul_assoc,
    sys.propagator_mul_of_le (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) (Nat.le_succ k)]

/-- The explicit sum formula `(8)` for the endpoint map coincides with the solution of the state
difference equation `(3)` with $x_0 = 0$. -/
theorem endpointMap_eq_stateTrajectory (sys : LQRSystem n) (N k : ℕ) (u : ControlSpace n N) :
    sys.endpointMap N k u = sys.stateTrajectory u k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sys.endpointMap_succ N k u, ih, stateTrajectory_succ, propagator_succ_right]

/-- The symmetric bilinear form associated to the truncated perturbed LQR functional
$\mathcal{J}_s^k(u)$ (Section 2, lines 322--323 and 359--364):
$\mathcal{J}_s^k(u, v) = \frac{1}{2}\left(\sum_{i=0}^k \langle u_i, v_i \rangle -
  s \sum_{i=1}^k \langle E^i(u), Q_i E^i(v) \rangle\right)$. -/
def functionalBilin (sys : LQRSystem n) (N : ℕ) (s : ℝ) (k : ℕ) :
    LinearMap.BilinForm ℝ (ControlSpace n N) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (1 / 2 : ℝ) *
      ((∑ i ∈ Finset.range (k + 1), dotProduct (controlAt u i) (controlAt v i)) -
        s * ∑ i ∈ Finset.Icc 1 k,
          dotProduct (sys.endpointMap N i u) (sys.Q i *ᵥ sys.endpointMap N i v)))
    (fun u₁ u₂ v ↦ by simp only [controlAt_add, add_dotProduct, map_add, sum_add_distrib]; ring)
    (fun c u v ↦ by
      simp only [controlAt_smul, smul_dotProduct, map_smul, smul_eq_mul, ← mul_sum]; ring)
    (fun u v₁ v₂ ↦ by
      simp only [controlAt_add, dotProduct_add, map_add, mulVec_add, sum_add_distrib]; ring)
    (fun c u v ↦ by
      simp only [controlAt_smul, dotProduct_smul, map_smul, mulVec_smul, smul_eq_mul,
        ← mul_sum]; ring)

@[simp]
theorem functionalBilin_apply (sys : LQRSystem n) (N : ℕ) (s : ℝ) (k : ℕ)
    (u v : ControlSpace n N) :
    sys.functionalBilin N s k u v =
      (1 / 2 : ℝ) *
        ((∑ i ∈ Finset.range (k + 1), dotProduct (controlAt u i) (controlAt v i)) -
          s * ∑ i ∈ Finset.Icc 1 k,
            dotProduct (sys.endpointMap N i u) (sys.Q i *ᵥ sys.endpointMap N i v)) := by rfl

theorem isSymm_functionalBilin {sys : LQRSystem n} (hQ : sys.IsSymmetricQ)
    (N : ℕ) (s : ℝ) (k : ℕ) : (sys.functionalBilin N s k).IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  simp only [functionalBilin_apply]
  congr 2
  · exact Finset.sum_congr rfl fun i _ ↦ dotProduct_comm _ _
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_mulVec, ← mulVec_transpose, (hQ i).eq, dotProduct_comm]

/-- The quadratic form $\mathcal{J}_s^k(u)$ on $\text{ControlSpace } n\; N$ (equations `(4)`,
`(14)`). -/
def functionalQuad (sys : LQRSystem n) (N : ℕ) (s : ℝ) (k : ℕ) :
    QuadraticForm ℝ (ControlSpace n N) :=
  (sys.functionalBilin N s k).toQuadraticMap

@[simp]
theorem functionalQuad_apply (sys : LQRSystem n) (N : ℕ) (s : ℝ) (k : ℕ)
    (u : ControlSpace n N) :
    sys.functionalQuad N s k u =
      (1 / 2 : ℝ) *
        ((∑ i ∈ Finset.range (k + 1), dotProduct (controlAt u i) (controlAt u i)) -
          s * ∑ i ∈ Finset.Icc 1 k,
            dotProduct (sys.endpointMap N i u) (sys.Q i *ᵥ sys.endpointMap N i u)) := by rfl

/-- Because $x_0 = E^0(u) = 0$, summing the state term from $i = 0$ to $k$ (equation `(4)`) agrees
with summing from $i = 1$ to $k$ (Section 2, line 323). -/
theorem functionalQuad_eq_sum_range (sys : LQRSystem n) (N : ℕ) (s : ℝ) (k : ℕ)
    (u : ControlSpace n N) :
    sys.functionalQuad N s k u =
      (1 / 2 : ℝ) *
        ((∑ i ∈ Finset.range (k + 1), dotProduct (controlAt u i) (controlAt u i)) -
          s * ∑ i ∈ Finset.range (k + 1),
            dotProduct (sys.endpointMap N i u) (sys.Q i *ᵥ sys.endpointMap N i u)) := by
  rw [functionalQuad_apply]
  congr 3
  have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), endpointMap_zero, zero_dotProduct, zero_add]

/-! ### 4. LQR-to-Jacobi transform (Equation (5)) and inverse construction -/

/-- The diagonal blocks $S_k = \Gamma_{k-1}^{-1} + (I + A_k)^T \Gamma_k^{-1} (I + A_k) - s Q_k$
associated to an LQR system (equation `(5)`, and Section 4,
line 721, 0-indexed so index $k \in \text{Fin } N$ corresponds to $k+1 \in \{1, \dots, N\}$). -/
def jacobiS (sys : LQRSystem n) (s : ℝ) {N : ℕ} (k : Fin N) : Matrix (Fin n) (Fin n) ℝ :=
  sys.GammaInv k.val +
    (sys.propagator (k.val + 1) (k.val + 2))ᵀ * sys.GammaInv (k.val + 1) *
      sys.propagator (k.val + 1) (k.val + 2) - s • sys.Q (k.val + 1)

theorem jacobiS_def (sys : LQRSystem n) (s : ℝ) {N : ℕ} (k : Fin N) :
    sys.jacobiS s k =
      sys.GammaInv k.val +
        (sys.propagator (k.val + 1) (k.val + 2))ᵀ * sys.GammaInv (k.val + 1) *
          sys.propagator (k.val + 1) (k.val + 2) - s • sys.Q (k.val + 1) := by rfl

/-- The superdiagonal blocks $R_k = -(I + A_k)^T \Gamma_k^{-1}$ associated to an LQR system
(equation `(5)`, 0-indexed so index $k \in \text{Fin } N$
corresponds to $k+1 \in \{1, \dots, N\}$). -/
def jacobiR (sys : LQRSystem n) {N : ℕ} (k : Fin N) : Matrix (Fin n) (Fin n) ℝ :=
  -((sys.propagator (k.val + 1) (k.val + 2))ᵀ * sys.GammaInv (k.val + 1))

theorem jacobiR_def (sys : LQRSystem n) {N : ℕ} (k : Fin N) :
    sys.jacobiR k =
      -((sys.propagator (k.val + 1) (k.val + 2))ᵀ * sys.GammaInv (k.val + 1)) := by rfl

/-- The block Jacobi matrix $\mathcal{I}_s = T - sQ$ associated to an LQR system at parameter $s$
(Section 1.1, equations `(1)`, `(5)` and Section 4, line 721). -/
def jacobiMatrix (sys : LQRSystem n) (N : ℕ) (s : ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  blockJacobiMatrix (sys.jacobiS s) sys.jacobiR

theorem jacobiMatrix_def (sys : LQRSystem n) (N : ℕ) (s : ℝ) :
    sys.jacobiMatrix N s = blockJacobiMatrix (sys.jacobiS s) sys.jacobiR := by rfl

theorem isSymm_jacobiS {sys : LQRSystem n} (hQ : sys.IsSymmetricQ) (s : ℝ) {N : ℕ} (k : Fin N) :
    (sys.jacobiS s k).IsSymm := by
  rw [IsSymm, jacobiS_def, transpose_sub, transpose_add, transpose_smul,
    (sys.isSymm_GammaInv k.val).eq, (hQ (k.val + 1)).eq]
  congr 2
  rw [transpose_mul, transpose_mul, transpose_transpose,
    (sys.isSymm_GammaInv (k.val + 1)).eq, Matrix.mul_assoc]

theorem isSymm_jacobiMatrix {sys : LQRSystem n} (hQ : sys.IsSymmetricQ) (N : ℕ) (s : ℝ) :
    (sys.jacobiMatrix N s).IsSymm :=
  isSymm_blockJacobiMatrix (fun k ↦ sys.isSymm_jacobiS hQ s k)

/-- Under Assumption 1, every superdiagonal block $R_k$ of the associated block Jacobi matrix is
invertible (Section 1.2, line 175). -/
theorem isUnit_det_jacobiR {sys : LQRSystem n} (h : sys.InvertibilityAssumption)
    {N : ℕ} (k : Fin N) : IsUnit (sys.jacobiR k).det := by
  rw [jacobiR_def, det_neg, Fintype.card_fin, det_mul, det_transpose]
  exact ((isUnit_neg_one.pow n).mul
    ((sys.isUnit_det_propagator h (k.val + 1) (k.val + 2)).mul
      (sys.isUnit_det_GammaInv h (k.val + 1))))

/-- The canonical LQR system associated to a block Jacobi matrix $\mathcal{I}$ with blocks $S, R$
by choosing $A_0 = 0$, $B_k = I_n$ ($\Gamma_k = I_n$), $I + A_k = -R_k^T$, and
$Q_k = I_n - S_k + R_k R_k^T$ for $1 \le k \le N$ (Section 1.2, lines 234--240). -/
def ofBlockJacobi {N : ℕ} (S R : Fin N → Matrix (Fin n) (Fin n) ℝ) : LQRSystem n where
  A k := if h : 1 ≤ k ∧ k ≤ N then -1 - (R ⟨k - 1, by omega⟩)ᵀ else 0
  B _ := 1
  Q k := if h : 1 ≤ k ∧ k ≤ N then
      1 - S ⟨k - 1, by omega⟩ + R ⟨k - 1, by omega⟩ * (R ⟨k - 1, by omega⟩)ᵀ else 0

@[simp]
theorem ofBlockJacobi_B {N : ℕ} (S R : Fin N → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (ofBlockJacobi S R).B k = 1 := by rfl

@[simp]
theorem ofBlockJacobi_Gamma {N : ℕ} (S R : Fin N → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (ofBlockJacobi S R).Gamma k = 1 := by simp [Gamma_def, ofBlockJacobi]

@[simp]
theorem ofBlockJacobi_GammaInv {N : ℕ} (S R : Fin N → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (ofBlockJacobi S R).GammaInv k = 1 := by simp [GammaInv_def, ofBlockJacobi]

@[simp]
theorem ofBlockJacobi_A_zero {N : ℕ} (S R : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    (ofBlockJacobi S R).A 0 = 0 := by simp [ofBlockJacobi]

@[simp]
theorem ofBlockJacobi_Q_zero {N : ℕ} (S R : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    (ofBlockJacobi S R).Q 0 = 0 := by simp [ofBlockJacobi]

theorem ofBlockJacobi_propagator_succ {N : ℕ} (S R : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin N) : (ofBlockJacobi S R).propagator (k.val + 1) (k.val + 2) = -(R k)ᵀ := by
  rw [propagator_succ_right]
  have hk : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ N := ⟨by omega, by omega⟩
  have hA : (ofBlockJacobi S R).A (k.val + 1) = -1 - (R k)ᵀ := by simp [ofBlockJacobi, hk]
  rw [hA]; abel

theorem ofBlockJacobi_Q_succ {N : ℕ} (S R : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin N) : (ofBlockJacobi S R).Q (k.val + 1) = 1 - S k + R k * (R k)ᵀ := by
  have hk : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ N := ⟨by omega, by omega⟩
  simp [ofBlockJacobi, hk]

/-- The LQR-to-Jacobi transform `(5)` is left-inverse to `ofBlockJacobi`: the associated block
Jacobi matrix of `ofBlockJacobi S R` at $s = 1$ recovers
$\mathcal{I} = \text{blockJacobiMatrix } S\; R$. -/
@[simp]
theorem jacobiS_ofBlockJacobi {N : ℕ} (S R : Fin N → Matrix (Fin n) (Fin n) ℝ) (k : Fin N) :
    (ofBlockJacobi S R).jacobiS 1 k = S k := by
  rw [jacobiS_def, ofBlockJacobi_GammaInv, ofBlockJacobi_GammaInv,
    ofBlockJacobi_propagator_succ, ofBlockJacobi_Q_succ, transpose_neg, transpose_transpose,
    Matrix.mul_one, neg_mul_neg, one_smul]
  ext i j; simp

@[simp]
theorem jacobiR_ofBlockJacobi {N : ℕ} (S R : Fin N → Matrix (Fin n) (Fin n) ℝ) (k : Fin N) :
    (ofBlockJacobi S R).jacobiR k = R k := by
  rw [jacobiR_def, ofBlockJacobi_GammaInv, ofBlockJacobi_propagator_succ, Matrix.mul_one,
    transpose_neg, transpose_transpose, neg_neg]

@[simp]
theorem jacobiMatrix_ofBlockJacobi {N : ℕ} (S R : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    (ofBlockJacobi S R).jacobiMatrix N 1 = blockJacobiMatrix S R := by
  rw [jacobiMatrix_def]; congr 1 <;> ext k i j <;> simp

theorem invertibilityAssumption_ofBlockJacobi {N : ℕ}
    (S R : Fin N → Matrix (Fin n) (Fin n) ℝ) (hR : ∀ k : Fin N, IsUnit (R k).det) :
    (ofBlockJacobi S R).InvertibilityAssumption := by
  intro k
  refine ⟨by simp, ?_⟩
  by_cases hk : 1 ≤ k ∧ k ≤ N
  · have hA : (ofBlockJacobi S R).A k = -1 - (R ⟨k - 1, by omega⟩)ᵀ := by simp [ofBlockJacobi, hk]
    have h1 : 1 + (ofBlockJacobi S R).A k = -(R ⟨k - 1, by omega⟩)ᵀ := by rw [hA]; abel
    rw [h1, det_neg, Fintype.card_fin, det_transpose]
    exact (isUnit_neg_one.pow n).mul (hR ⟨k - 1, by omega⟩)
  · have h0 : (ofBlockJacobi S R).A k = 0 := by simp [ofBlockJacobi, hk]
    rw [h0, add_zero, det_one]; exact isUnit_one

theorem isSymmetricQ_ofBlockJacobi {N : ℕ}
    (S R : Fin N → Matrix (Fin n) (Fin n) ℝ) (hS : ∀ k : Fin N, (S k).IsSymm) :
    (ofBlockJacobi S R).IsSymmetricQ := by
  intro k
  by_cases hk : 1 ≤ k ∧ k ≤ N
  · have hQ : (ofBlockJacobi S R).Q k =
        1 - S ⟨k - 1, by omega⟩ + R ⟨k - 1, by omega⟩ * (R ⟨k - 1, by omega⟩)ᵀ := by
      simp [ofBlockJacobi, hk]
    rw [hQ, IsSymm, transpose_add, transpose_sub, transpose_one,
      (hS ⟨k - 1, by omega⟩).eq, transpose_mul, transpose_transpose]
  · have hQ : (ofBlockJacobi S R).Q k = 0 := by simp [ofBlockJacobi, hk]
    rw [hQ, IsSymm, transpose_zero]

/-! ### 5. Symplectic step matrices $M_k(s)$, flow $\Phi_k(s)$, and $\mathcal{Q}_k^\perp$ -/

/-- The $2n \times 2n$ Hamiltonian step matrix $M_k(s)$ (Section 1.2, line 192 and Section 2,
line 423):
$$M_k(s) = \begin{pmatrix} (P_{k+1}^k)^T & 0 \\ \Gamma_k (P_{k+1}^k)^T & P_k^{k+1} \end{pmatrix}
  \begin{pmatrix} I & -s Q_k \\ 0 & I \end{pmatrix}.$$ -/
def stepMatrix (sys : LQRSystem n) (s : ℝ) (k : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (sys.propagator (k + 1) k)ᵀ 0
    (sys.Gamma k * (sys.propagator (k + 1) k)ᵀ) (sys.propagator k (k + 1)) *
  Matrix.fromBlocks 1 (-s • sys.Q k) 0 1

theorem stepMatrix_def (sys : LQRSystem n) (s : ℝ) (k : ℕ) :
    sys.stepMatrix s k =
      Matrix.fromBlocks (sys.propagator (k + 1) k)ᵀ 0
        (sys.Gamma k * (sys.propagator (k + 1) k)ᵀ) (sys.propagator k (k + 1)) *
      Matrix.fromBlocks 1 (-s • sys.Q k) 0 1 := by rfl

theorem stepMatrix_eq_fromBlocks (sys : LQRSystem n) (s : ℝ) (k : ℕ) :
    sys.stepMatrix s k =
      Matrix.fromBlocks
        (sys.propagator (k + 1) k)ᵀ
        (-s • ((sys.propagator (k + 1) k)ᵀ * sys.Q k))
        (sys.Gamma k * (sys.propagator (k + 1) k)ᵀ)
        (sys.propagator k (k + 1) -
          s • (sys.Gamma k * (sys.propagator (k + 1) k)ᵀ * sys.Q k)) := by
  rw [stepMatrix_def, fromBlocks_multiply]
  congr 1 <;> simp [sub_eq_add_neg, neg_smul, add_comm, Matrix.mul_assoc]

/-- The Hamiltonian flow matrix $\Phi_k(s) = M_{k-1}(s) \cdots M_0(s)$ (Section 1.2, line 202 and
Section 2, line 435). -/
def flow (sys : LQRSystem n) (s : ℝ) : ℕ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
  | 0 => 1
  | k + 1 => sys.stepMatrix s k * sys.flow s k

@[simp]
theorem flow_zero (sys : LQRSystem n) (s : ℝ) : sys.flow s 0 = 1 := by rfl

@[simp]
theorem flow_succ (sys : LQRSystem n) (s : ℝ) (k : ℕ) :
    sys.flow s (k + 1) = sys.stepMatrix s k * sys.flow s k := by rfl

/-- Top-left $n \times n$ block $\Phi_k^1(s)$ of $\Phi_k(s)$. -/
def flow1 (sys : LQRSystem n) (s : ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (sys.flow s k).toBlocks₁₁

/-- Top-right $n \times n$ block $\Phi_k^2(s)$ of $\Phi_k(s)$. -/
def flow2 (sys : LQRSystem n) (s : ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (sys.flow s k).toBlocks₁₂

/-- Bottom-left $n \times n$ block $\Phi_k^3(s)$ of $\Phi_k(s)$. -/
def flow3 (sys : LQRSystem n) (s : ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (sys.flow s k).toBlocks₂₁

/-- Bottom-right $n \times n$ block $\Phi_k^4(s)$ of $\Phi_k(s)$. -/
def flow4 (sys : LQRSystem n) (s : ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (sys.flow s k).toBlocks₂₂

theorem flow_eq_fromBlocks (sys : LQRSystem n) (s : ℝ) (k : ℕ) :
    sys.flow s k =
      Matrix.fromBlocks (sys.flow1 s k) (sys.flow2 s k) (sys.flow3 s k) (sys.flow4 s k) :=
  (fromBlocks_toBlocks (sys.flow s k)).symm

@[simp]
theorem flow1_zero (sys : LQRSystem n) (s : ℝ) : sys.flow1 s 0 = 1 := by
  ext i j; simp [flow1, toBlocks₁₁, Matrix.one_apply]

@[simp]
theorem flow2_zero (sys : LQRSystem n) (s : ℝ) : sys.flow2 s 0 = 0 := by
  ext i j; simp [flow2, toBlocks₁₂]

@[simp]
theorem flow3_zero (sys : LQRSystem n) (s : ℝ) : sys.flow3 s 0 = 0 := by
  ext i j; simp [flow3, toBlocks₂₁]

@[simp]
theorem flow4_zero (sys : LQRSystem n) (s : ℝ) : sys.flow4 s 0 = 1 := by
  ext i j; simp [flow4, toBlocks₂₂, Matrix.one_apply]

theorem flow1_succ (sys : LQRSystem n) (s : ℝ) (k : ℕ) :
    sys.flow1 s (k + 1) =
      (sys.propagator (k + 1) k)ᵀ * sys.flow1 s k -
        s • ((sys.propagator (k + 1) k)ᵀ * sys.Q k * sys.flow3 s k) := by
  have h := congrArg toBlocks₁₁ (sys.flow_succ s k)
  rw [sys.flow_eq_fromBlocks s k, sys.stepMatrix_eq_fromBlocks s k, fromBlocks_multiply] at h
  simpa [flow1, sub_eq_add_neg, Matrix.mul_assoc] using h

theorem flow3_succ (sys : LQRSystem n) (s : ℝ) (k : ℕ) :
    sys.flow3 s (k + 1) =
      sys.Gamma k * (sys.propagator (k + 1) k)ᵀ * sys.flow1 s k +
        (sys.propagator k (k + 1) -
          s • (sys.Gamma k * (sys.propagator (k + 1) k)ᵀ * sys.Q k)) * sys.flow3 s k := by
  have h := congrArg toBlocks₂₁ (sys.flow_succ s k)
  rw [sys.flow_eq_fromBlocks s k, sys.stepMatrix_eq_fromBlocks s k, fromBlocks_multiply] at h
  simpa [flow3, Matrix.mul_assoc] using h

@[simp]
theorem flow3_one (sys : LQRSystem n) (s : ℝ) :
    sys.flow3 s 1 = sys.Gamma 0 * (sys.propagator 1 0)ᵀ := by
  rw [sys.flow3_succ s 0, flow1_zero, flow3_zero, Matrix.mul_one, Matrix.mul_zero, add_zero]

/-- The $n \times n$ matrix $\mathcal{Q}_k^\perp$ appearing in Theorem 1 (Section 1.2, line 218
and Section 3, line 702):
$$\mathcal{Q}_k^\perp = (\Phi_k^3)^T \left((P_k^{k+1})^T \Gamma_k^{-1} P_k^{k+1} - Q_k\right)
  \Phi_k^3 + (\Phi_k^3)^T \Phi_k^1.$$ -/
def QPerpMatrix (sys : LQRSystem n) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (sys.flow3 1 k)ᵀ *
    ((sys.propagator k (k + 1))ᵀ * sys.GammaInv k * sys.propagator k (k + 1) - sys.Q k) *
    sys.flow3 1 k + (sys.flow3 1 k)ᵀ * sys.flow1 1 k

theorem QPerpMatrix_def (sys : LQRSystem n) (k : ℕ) :
    sys.QPerpMatrix k =
      (sys.flow3 1 k)ᵀ *
        ((sys.propagator k (k + 1))ᵀ * sys.GammaInv k * sys.propagator k (k + 1) - sys.Q k) *
        sys.flow3 1 k + (sys.flow3 1 k)ᵀ * sys.flow1 1 k := by rfl

/-- For the canonical LQR system `ofBlockJacobi S R`, the step matrix $M_0(1)$ is
$\begin{pmatrix} I & 0 \\ I & I \end{pmatrix}$ and for $1 \le k \le N$ the step matrix $M_k(1)$
takes the form of Section 1.2, line 242:
$$M_k = \begin{pmatrix} -R_k^{-1} & R_k^{-1}(I - S_k + R_k R_k^T) \\
  -R_k^{-1} & R_k^{-1}(I - S_k) \end{pmatrix}.$$ -/
theorem stepMatrix_ofBlockJacobi_zero {N : ℕ} (S R : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    (ofBlockJacobi S R).stepMatrix 1 0 = Matrix.fromBlocks 1 0 1 1 := by
  rw [stepMatrix_eq_fromBlocks]; simp [propagator_succ_left, propagator_succ_right]

theorem stepMatrix_ofBlockJacobi_succ {N : ℕ} (S R : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (hR : ∀ k : Fin N, IsUnit (R k).det) (k : Fin N) :
    (ofBlockJacobi S R).stepMatrix 1 (k.val + 1) =
      Matrix.fromBlocks (-(R k)⁻¹) ((R k)⁻¹ * (1 - S k + R k * (R k)ᵀ))
        (-(R k)⁻¹) ((R k)⁻¹ * (1 - S k)) := by
  have hsys := invertibilityAssumption_ofBlockJacobi S R hR
  have hprop : ((ofBlockJacobi S R).propagator (k.val + 2) (k.val + 1))ᵀ = -(R k)⁻¹ := by
    rw [← (ofBlockJacobi S R).propagator_inv hsys (k.val + 1) (k.val + 2),
      ofBlockJacobi_propagator_succ, transpose_nonsing_inv, transpose_neg, transpose_transpose]
    apply inv_eq_right_inv
    rw [neg_mul_neg, mul_nonsing_inv _ (hR k)]
  rw [stepMatrix_eq_fromBlocks, ofBlockJacobi_Gamma, Matrix.one_mul, hprop,
    ofBlockJacobi_propagator_succ, ofBlockJacobi_Q_succ]
  congr 1
  · simp [neg_mul]
  · rw [one_smul, neg_mul, sub_neg_eq_add, Matrix.mul_add, ← Matrix.mul_assoc (R k)⁻¹ (R k),
      nonsing_inv_mul _ (hR k), Matrix.one_mul]; abel

/-- For `ofBlockJacobi S R`, the matrix $\mathcal{Q}_k^\perp$ reduces to the Corollary 1 formula
(Section 1.2, line 253):
$$\mathcal{Q}_{k+1}^\perp = (\Phi_{k+1}^3)^T (S_{k+1} - I) \Phi_{k+1}^3 +
  (\Phi_{k+1}^3)^T \Phi_{k+1}^1.$$ -/
theorem QPerpMatrix_ofBlockJacobi_succ {N : ℕ} (S R : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin N) :
    (ofBlockJacobi S R).QPerpMatrix (k.val + 1) =
      ((ofBlockJacobi S R).flow3 1 (k.val + 1))ᵀ * (S k - 1) *
        (ofBlockJacobi S R).flow3 1 (k.val + 1) +
      ((ofBlockJacobi S R).flow3 1 (k.val + 1))ᵀ *
        (ofBlockJacobi S R).flow1 1 (k.val + 1) := by
  rw [QPerpMatrix_def, ofBlockJacobi_GammaInv, Matrix.mul_one,
    ofBlockJacobi_propagator_succ, ofBlockJacobi_Q_succ, transpose_neg, transpose_transpose,
    neg_mul_neg, show R k * (R k)ᵀ - (1 - S k + R k * (R k)ᵀ) = S k - 1 by ext i j; simp]

end LQRSystem

end

end Papers.arxiv_2212_07642
