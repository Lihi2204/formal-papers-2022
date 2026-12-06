module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Zhang, Wing Tat Leung, Hayden
   Schaeffer, "BelNet: Basis enhanced learning, a mesh-free neural operator", arXiv:2212.07336
   (v1), https://arxiv.org/abs/2212.07336. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Defs

/-!
# Shared Definitions for BelNet (`arXiv:2212.07336v1`)

Core parameter structures and operator-evaluation definitions shared across the formalization of
Zecheng Zhang, Wing Tat Leung, and Hayden Schaeffer, *BelNet: Basis enhanced learning, a mesh-free
neural operator* (`arXiv:2212.07336v1`; *Proceedings of the Royal Society A* **479**, 20230043,
2023, DOI `10.1098/rspa.2023.0043`).
-/

public section

namespace Papers.arxiv_2212_07336

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Separable, feature-map, and quadrature-basis operators -/

/-- Rank-indexed finite separable kernel $\kappa(x, y) = \sum_k p_k(y) q_k(x)$ over `R`. -/
def separableKernel {R X Y : Type*} [Semiring R] {κ : Type*} [Fintype κ]
    (p : κ → Y → R) (q : κ → X → R) (x : X) (y : Y) : R :=
  ∑ k, p k y * q k x

theorem separableKernel_def {R X Y : Type*} [Semiring R] {κ : Type*} [Fintype κ]
    (p : κ → Y → R) (q : κ → X → R) :
    separableKernel p q = fun x y ↦ ∑ k, p k y * q k x := by rfl

@[simp, grind =]
theorem separableKernel_apply {R X Y : Type*} [Semiring R] {κ : Type*} [Fintype κ]
    (p : κ → Y → R) (q : κ → X → R) (x : X) (y : Y) :
    separableKernel p q x y = ∑ k, p k y * q k x := by rfl

/-- Real inner-product feature kernel $\kappa(x, y) = \langle \varphi(y), \varphi(x) \rangle$. -/
def featureKernel {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : X → H) (x y : X) : ℝ :=
  ⟪φ y, φ x⟫_ℝ

theorem featureKernel_def {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : X → H) : featureKernel φ = fun x y ↦ ⟪φ y, φ x⟫_ℝ := by rfl

@[simp, grind =]
theorem featureKernel_apply {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : X → H) (x y : X) : featureKernel φ x y = ⟪φ y, φ x⟫_ℝ := by rfl

/-- Linear BelNet quadrature-basis operator $\sum_k q_k(x) \sum_j p_{kj} u(y_j)$. -/
def linearBelNetEval {R X Y : Type*} [CommSemiring R] {κ ν : Type*} [Fintype κ] [Fintype ν]
    (q : κ → X → R) (p : κ → ν → R) (y : ν → Y) (u : Y → R) (x : X) : R :=
  ∑ k, q k x * ∑ j, p k j * u (y j)

theorem linearBelNetEval_def {R X Y : Type*} [CommSemiring R] {κ ν : Type*}
    [Fintype κ] [Fintype ν] (q : κ → X → R) (p : κ → ν → R) (y : ν → Y) (u : Y → R) :
    linearBelNetEval q p y u = fun x ↦ ∑ k, q k x * ∑ j, p k j * u (y j) := by rfl

theorem linearBelNetEval_apply {R X Y : Type*} [CommSemiring R] {κ ν : Type*}
    [Fintype κ] [Fintype ν] (q : κ → X → R) (p : κ → ν → R) (y : ν → Y) (u : Y → R) (x : X) :
    linearBelNetEval q p y u x = ∑ k, q k x * ∑ j, p k j * u (y j) := by rfl

/-- Nonlinear quadrature-basis operator $\sum_{k=1}^K q_k(x) g(\sum_{j=1}^N p_{kj} u(y_j))$. -/
def nonlinearBasisEval {X Y : Type*} {K N : ℕ}
    (q : Fin K → X → ℝ) (g : ℝ → ℝ) (p : Fin K → Fin N → ℝ)
    (y : Fin N → Y) (u : Y → ℝ) (x : X) : ℝ :=
  ∑ k : Fin K, q k x * g (∑ j : Fin N, p k j * u (y j))

theorem nonlinearBasisEval_def {X Y : Type*} {K N : ℕ}
    (q : Fin K → X → ℝ) (g : ℝ → ℝ) (p : Fin K → Fin N → ℝ) (y : Fin N → Y) (u : Y → ℝ) :
    nonlinearBasisEval q g p y u =
      fun x ↦ ∑ k : Fin K, q k x * g (∑ j : Fin N, p k j * u (y j)) := by rfl

@[simp, grind =]
theorem nonlinearBasisEval_apply {X Y : Type*} {K N : ℕ}
    (q : Fin K → X → ℝ) (g : ℝ → ℝ) (p : Fin K → Fin N → ℝ)
    (y : Fin N → Y) (u : Y → ℝ) (x : X) :
    nonlinearBasisEval q g p y u x =
      ∑ k : Fin K, q k x * g (∑ j : Fin N, p k j * u (y j)) := by rfl

/-! ### 2. BelNet parameter structures -/

/-- Trainable parameters of a 1D-sensor BelNet with output dimension `d`, basis width `K`,
sensor count `N`, and projection hidden width `N₁`. -/
@[ext]
structure BelNetParams (d K N N₁ : ℕ) where
  /-- Construction-layer direction vectors $q^k \in \mathbb{R}^d$. -/
  qDir : Fin K → EuclideanSpace ℝ (Fin d)
  /-- First-layer projection weights $W_y^{1, k} \in \mathbb{R}^{N_1 \times N}$. -/
  wY1 : Fin K → Matrix (Fin N₁) (Fin N) ℝ
  /-- Second-layer projection weights $W_y^{2, k} \in \mathbb{R}^{N \times N_1}$. -/
  wY2 : Fin K → Matrix (Fin N) (Fin N₁) ℝ
  /-- Construction-layer scalar biases $b_x^k \in \mathbb{R}$. -/
  bX : Fin K → ℝ
  /-- Projection-layer hidden biases $b_y^k \in \mathbb{R}^{N_1}$. -/
  bY : Fin K → Fin N₁ → ℝ

namespace BelNetParams

/-- All-zero BelNet parameter configuration. -/
noncomputable def zero (d K N N₁ : ℕ) : BelNetParams d K N N₁ := ⟨0, 0, 0, 0, 0⟩

noncomputable instance instInhabited (d K N N₁ : ℕ) : Inhabited (BelNetParams d K N N₁) :=
  ⟨zero d K N N₁⟩

@[simp, grind =] theorem zero_qDir (d K N N₁ : ℕ) : (zero d K N N₁).qDir = 0 := by rfl
@[simp, grind =] theorem zero_wY1 (d K N N₁ : ℕ) : (zero d K N N₁).wY1 = 0 := by rfl
@[simp, grind =] theorem zero_wY2 (d K N N₁ : ℕ) : (zero d K N N₁).wY2 = 0 := by rfl
@[simp, grind =] theorem zero_bX (d K N N₁ : ℕ) : (zero d K N N₁).bX = 0 := by rfl
@[simp, grind =] theorem zero_bY (d K N N₁ : ℕ) : (zero d K N N₁).bY = 0 := by rfl
@[simp, grind =] theorem default_eq_zero (d K N N₁ : ℕ) :
    (default : BelNetParams d K N N₁) = zero d K N N₁ := by rfl

/-- Projection subnetwork output $p^k = W_y^{2, k} a_y(W_y^{1, k} y + b_y^k) \in \mathbb{R}^N$. -/
def projVec {d K N N₁ : ℕ} (θ : BelNetParams d K N N₁) (aY : ℝ → ℝ)
    (y : Fin N → ℝ) (k : Fin K) : Fin N → ℝ :=
  (θ.wY2 k).mulVec (fun m ↦ aY ((θ.wY1 k).mulVec y m + θ.bY k m))

theorem projVec_def {d K N N₁ : ℕ} (θ : BelNetParams d K N N₁) (aY : ℝ → ℝ)
    (y : Fin N → ℝ) (k : Fin K) :
    θ.projVec aY y k = (θ.wY2 k).mulVec (fun m ↦ aY ((θ.wY1 k).mulVec y m + θ.bY k m)) := by rfl

@[simp, grind =]
theorem projVec_apply {d K N N₁ : ℕ} (θ : BelNetParams d K N N₁) (aY : ℝ → ℝ)
    (y : Fin N → ℝ) (k : Fin K) (j : Fin N) :
    θ.projVec aY y k j =
      (θ.wY2 k).mulVec (fun m ↦ aY ((θ.wY1 k).mulVec y m + θ.bY k m)) j := by rfl

/-- Coordinatewise nonlinear BelNet operator evaluation (Equation `intro_formulation3`). -/
noncomputable def eval {d K N N₁ : ℕ} (θ : BelNetParams d K N N₁) (aX aY aU : ℝ → ℝ)
    (y : Fin N → ℝ) (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin K, aX (⟪θ.qDir k, x⟫_ℝ + θ.bX k) *
    aU ((fun j ↦ u (y j)) ⬝ᵥ (θ.wY2 k).mulVec (fun m ↦ aY ((θ.wY1 k).mulVec y m + θ.bY k m)))

theorem eval_def {d K N N₁ : ℕ} (θ : BelNetParams d K N N₁) (aX aY aU : ℝ → ℝ)
    (y : Fin N → ℝ) (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    θ.eval aX aY aU y u x = ∑ k : Fin K, aX (⟪θ.qDir k, x⟫_ℝ + θ.bX k) *
      aU ((fun j ↦ u (y j)) ⬝ᵥ (θ.wY2 k).mulVec (fun m ↦ aY ((θ.wY1 k).mulVec y m + θ.bY k m))) :=
  by rfl

/-- Row-concatenated projection matrix $P \in \mathbb{R}^{K \times N}$. -/
def projMatrix {d K N N₁ : ℕ} (θ : BelNetParams d K N N₁) (aY : ℝ → ℝ) (y : Fin N → ℝ) :
    Matrix (Fin K) (Fin N) ℝ :=
  Matrix.of fun k j ↦ θ.projVec aY y k j

theorem projMatrix_def {d K N N₁ : ℕ} (θ : BelNetParams d K N N₁) (aY : ℝ → ℝ) (y : Fin N → ℝ) :
    θ.projMatrix aY y = Matrix.of fun k j ↦ θ.projVec aY y k j := by rfl

@[simp, grind =]
theorem projMatrix_apply {d K N N₁ : ℕ} (θ : BelNetParams d K N N₁) (aY : ℝ → ℝ)
    (y : Fin N → ℝ) (k : Fin K) (j : Fin N) :
    θ.projMatrix aY y k j = θ.projVec aY y k j := by rfl

/-- Construction-network matrix $Q \in \mathbb{R}^{K \times d}$ with $k$-th row $q^k$. -/
def constrMatrix {d K N N₁ : ℕ} (θ : BelNetParams d K N N₁) : Matrix (Fin K) (Fin d) ℝ :=
  Matrix.of fun k l ↦ θ.qDir k l

theorem constrMatrix_def {d K N N₁ : ℕ} (θ : BelNetParams d K N N₁) :
    θ.constrMatrix = Matrix.of fun k l ↦ θ.qDir k l := by rfl

@[simp, grind =]
theorem constrMatrix_apply {d K N N₁ : ℕ} (θ : BelNetParams d K N N₁) (k : Fin K) (l : Fin d) :
    θ.constrMatrix k l = θ.qDir k l := by rfl

/-- Stacked matrix-diagram BelNet evaluation $[a_u(P \hat{u})]^\intercal a_x(Q x + b_x)$. -/
def matrixEval {d K N N₁ : ℕ} (θ : BelNetParams d K N N₁) (aX aY aU : ℝ → ℝ)
    (y : Fin N → ℝ) (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (fun k ↦ aU ((θ.projMatrix aY y).mulVec (fun j ↦ u (y j)) k)) ⬝ᵥ
    (fun k ↦ aX (θ.constrMatrix.mulVec (fun l ↦ x l) k + θ.bX k))

theorem matrixEval_def {d K N N₁ : ℕ} (θ : BelNetParams d K N N₁) (aX aY aU : ℝ → ℝ)
    (y : Fin N → ℝ) (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    θ.matrixEval aX aY aU y u x =
      (fun k ↦ aU ((θ.projMatrix aY y).mulVec (fun j ↦ u (y j)) k)) ⬝ᵥ
        (fun k ↦ aX (θ.constrMatrix.mulVec (fun l ↦ x l) k + θ.bX k)) := by rfl

end BelNetParams

/-- Multi-dimensional sensor generalization of `BelNetParams` with input dimension `d₁` and
output dimension `d`. -/
@[ext]
structure BelNetSpatialParams (d₁ d K N N₁ : ℕ) where
  /-- Construction-layer direction vectors $q^k \in \mathbb{R}^d$. -/
  qDir : Fin K → EuclideanSpace ℝ (Fin d)
  /-- First-layer spatial projection weights $W_y^{1, k} \in \mathbb{R}^{N_1 \times (N d_1)}$. -/
  wY1 : Fin K → Matrix (Fin N₁) (Fin N × Fin d₁) ℝ
  /-- Second-layer spatial projection weights $W_y^{2, k} \in \mathbb{R}^{N \times N_1}$. -/
  wY2 : Fin K → Matrix (Fin N) (Fin N₁) ℝ
  /-- Construction-layer scalar biases $b_x^k \in \mathbb{R}$. -/
  bX : Fin K → ℝ
  /-- Projection-layer hidden biases $b_y^k \in \mathbb{R}^{N_1}$. -/
  bY : Fin K → Fin N₁ → ℝ

namespace BelNetSpatialParams

/-- All-zero multi-dimensional BelNet parameter configuration. -/
noncomputable def zero (d₁ d K N N₁ : ℕ) : BelNetSpatialParams d₁ d K N N₁ := ⟨0, 0, 0, 0, 0⟩

noncomputable instance instInhabited (d₁ d K N N₁ : ℕ) :
    Inhabited (BelNetSpatialParams d₁ d K N N₁) := ⟨zero d₁ d K N N₁⟩

@[simp, grind =] theorem zero_qDir (d₁ d K N N₁ : ℕ) : (zero d₁ d K N N₁).qDir = 0 := by rfl
@[simp, grind =] theorem zero_wY1 (d₁ d K N N₁ : ℕ) : (zero d₁ d K N N₁).wY1 = 0 := by rfl
@[simp, grind =] theorem zero_wY2 (d₁ d K N N₁ : ℕ) : (zero d₁ d K N N₁).wY2 = 0 := by rfl
@[simp, grind =] theorem zero_bX (d₁ d K N N₁ : ℕ) : (zero d₁ d K N N₁).bX = 0 := by rfl
@[simp, grind =] theorem zero_bY (d₁ d K N N₁ : ℕ) : (zero d₁ d K N N₁).bY = 0 := by rfl

/-- Projection-subnetwork output $p^k \in \mathbb{R}^N$ for $d_1$-dimensional sensors. -/
def projVec {d₁ d K N N₁ : ℕ} (θ : BelNetSpatialParams d₁ d K N N₁)
    (aY : ℝ → ℝ) (y : Fin N → EuclideanSpace ℝ (Fin d₁)) (k : Fin K) : Fin N → ℝ :=
  (θ.wY2 k).mulVec (fun m ↦ aY ((θ.wY1 k).mulVec (fun idx ↦ y idx.1 idx.2) m + θ.bY k m))

theorem projVec_def {d₁ d K N N₁ : ℕ} (θ : BelNetSpatialParams d₁ d K N N₁)
    (aY : ℝ → ℝ) (y : Fin N → EuclideanSpace ℝ (Fin d₁)) (k : Fin K) :
    θ.projVec aY y k =
      (θ.wY2 k).mulVec (fun m ↦ aY ((θ.wY1 k).mulVec (fun idx ↦ y idx.1 idx.2) m + θ.bY k m)) :=
  by rfl

@[simp, grind =]
theorem projVec_apply {d₁ d K N N₁ : ℕ} (θ : BelNetSpatialParams d₁ d K N N₁)
    (aY : ℝ → ℝ) (y : Fin N → EuclideanSpace ℝ (Fin d₁)) (k : Fin K) (j : Fin N) :
    θ.projVec aY y k j =
      (θ.wY2 k).mulVec (fun m ↦ aY ((θ.wY1 k).mulVec (fun idx ↦ y idx.1 idx.2) m + θ.bY k m)) j :=
  by rfl

/-- Domain-independent BelNet evaluation for input dimension `d₁` and output dimension `d`. -/
noncomputable def eval {d₁ d K N N₁ : ℕ} (θ : BelNetSpatialParams d₁ d K N N₁)
    (aX aY aU : ℝ → ℝ) (y : Fin N → EuclideanSpace ℝ (Fin d₁))
    (u : EuclideanSpace ℝ (Fin d₁) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin K, aX (⟪θ.qDir k, x⟫_ℝ + θ.bX k) * aU ((fun j ↦ u (y j)) ⬝ᵥ θ.projVec aY y k)

theorem eval_def {d₁ d K N N₁ : ℕ} (θ : BelNetSpatialParams d₁ d K N N₁)
    (aX aY aU : ℝ → ℝ) (y : Fin N → EuclideanSpace ℝ (Fin d₁))
    (u : EuclideanSpace ℝ (Fin d₁) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    θ.eval aX aY aU y u x =
      ∑ k : Fin K, aX (⟪θ.qDir k, x⟫_ℝ + θ.bX k) * aU ((fun j ↦ u (y j)) ⬝ᵥ θ.projVec aY y k) :=
  by rfl

/-- Row-concatenated projection matrix $P \in \mathbb{R}^{K \times N}$. -/
def projMatrix {d₁ d K N N₁ : ℕ} (θ : BelNetSpatialParams d₁ d K N N₁)
    (aY : ℝ → ℝ) (y : Fin N → EuclideanSpace ℝ (Fin d₁)) : Matrix (Fin K) (Fin N) ℝ :=
  Matrix.of fun k j ↦ θ.projVec aY y k j

theorem projMatrix_def {d₁ d K N N₁ : ℕ} (θ : BelNetSpatialParams d₁ d K N N₁)
    (aY : ℝ → ℝ) (y : Fin N → EuclideanSpace ℝ (Fin d₁)) :
    θ.projMatrix aY y = Matrix.of fun k j ↦ θ.projVec aY y k j := by rfl

@[simp, grind =]
theorem projMatrix_apply {d₁ d K N N₁ : ℕ} (θ : BelNetSpatialParams d₁ d K N N₁)
    (aY : ℝ → ℝ) (y : Fin N → EuclideanSpace ℝ (Fin d₁)) (k : Fin K) (j : Fin N) :
    θ.projMatrix aY y k j = θ.projVec aY y k j := by rfl

/-- Construction-network matrix $Q \in \mathbb{R}^{K \times d}$. -/
def constrMatrix {d₁ d K N N₁ : ℕ} (θ : BelNetSpatialParams d₁ d K N N₁) :
    Matrix (Fin K) (Fin d) ℝ :=
  Matrix.of fun k l ↦ θ.qDir k l

theorem constrMatrix_def {d₁ d K N N₁ : ℕ} (θ : BelNetSpatialParams d₁ d K N N₁) :
    θ.constrMatrix = Matrix.of fun k l ↦ θ.qDir k l := by rfl

@[simp, grind =]
theorem constrMatrix_apply {d₁ d K N N₁ : ℕ} (θ : BelNetSpatialParams d₁ d K N N₁)
    (k : Fin K) (l : Fin d) : θ.constrMatrix k l = θ.qDir k l := by rfl

/-- Stacked matrix evaluation $[a_u(P \hat{u})]^\intercal a_x(Q x + b_x)$. -/
def matrixEval {d₁ d K N N₁ : ℕ} (θ : BelNetSpatialParams d₁ d K N N₁)
    (aX aY aU : ℝ → ℝ) (y : Fin N → EuclideanSpace ℝ (Fin d₁))
    (u : EuclideanSpace ℝ (Fin d₁) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (fun k ↦ aU ((θ.projMatrix aY y).mulVec (fun j ↦ u (y j)) k)) ⬝ᵥ
    (fun k ↦ aX (θ.constrMatrix.mulVec (fun l ↦ x l) k + θ.bX k))

theorem matrixEval_def {d₁ d K N N₁ : ℕ} (θ : BelNetSpatialParams d₁ d K N N₁)
    (aX aY aU : ℝ → ℝ) (y : Fin N → EuclideanSpace ℝ (Fin d₁))
    (u : EuclideanSpace ℝ (Fin d₁) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    θ.matrixEval aX aY aU y u x =
      (fun k ↦ aU ((θ.projMatrix aY y).mulVec (fun j ↦ u (y j)) k)) ⬝ᵥ
        (fun k ↦ aX (θ.constrMatrix.mulVec (fun l ↦ x l) k + θ.bX k)) := by rfl

end BelNetSpatialParams

/-! ### 3. FNO layer parameter structure -/

/-- Trainable parameters $(W_l, b_l, P_l)$ of a single scalar-channel FNO layer on `ZMod M`. -/
@[ext]
structure FnoLayerParams (M : ℕ) where
  /-- Scalar local skip-connection weight $W_l \in \mathbb{C}$. -/
  weight : ℂ
  /-- Physical-space bias vector $b_l : \mathbb{Z}/M\mathbb{Z} \to \mathbb{C}$. -/
  bias : ZMod M → ℂ
  /-- Fourier-domain spectral multiplier $P_l : \mathbb{Z}/M\mathbb{Z} \to \mathbb{C}$. -/
  multiplier : ZMod M → ℂ

namespace FnoLayerParams

/-- All-zero FNO layer parameter tuple. -/
def zero (M : ℕ) : FnoLayerParams M := ⟨0, 0, 0⟩

instance instInhabited (M : ℕ) : Inhabited (FnoLayerParams M) := ⟨zero M⟩

@[simp, grind =] theorem zero_weight (M : ℕ) : (zero M).weight = 0 := by rfl
@[simp, grind =] theorem zero_bias (M : ℕ) : (zero M).bias = 0 := by rfl
@[simp, grind =] theorem zero_multiplier (M : ℕ) : (zero M).multiplier = 0 := by rfl

end FnoLayerParams

/-- $d$-dimensional discrete periodic torus grid $\prod_{i=1}^d \mathbb{Z}/M_i\mathbb{Z}$. -/
abbrev TorusGrid {d : ℕ} (dims : Fin d → ℕ) : Type :=
  (i : Fin d) → ZMod (dims i)

/-- Trainable parameters $(W_l, b_l, P_l)$ of a multi-channel FNO layer on a discrete periodic
group `G` with `C` channels (Equation `intro_fno`, `main.tex` lines 153–162). -/
@[ext]
structure MultiFnoLayerParams (G : Type*) [AddMonoid G] (C : ℕ) where
  /-- Local channel-mixing weight matrix $W_l \in \mathbb{C}^{C \times C}$. -/
  weight : Matrix (Fin C) (Fin C) ℂ
  /-- Physical-space channel bias $b_l : G \to \mathbb{C}^C$. -/
  bias : G → Fin C → ℂ
  /-- Fourier-domain matrix multiplier $P_l(k) \in \mathbb{C}^{C \times C}$ at mode
  $k \in \widehat{G}$. -/
  multiplier : AddChar G ℂ → Matrix (Fin C) (Fin C) ℂ

namespace MultiFnoLayerParams

/-- All-zero multi-channel FNO layer parameter tuple. -/
def zero (G : Type*) [AddMonoid G] (C : ℕ) : MultiFnoLayerParams G C := ⟨0, 0, 0⟩

instance instInhabited (G : Type*) [AddMonoid G] (C : ℕ) :
    Inhabited (MultiFnoLayerParams G C) :=
  ⟨zero G C⟩

@[simp, grind =] theorem zero_weight (G : Type*) [AddMonoid G] (C : ℕ) :
    (zero G C).weight = 0 := by rfl
@[simp, grind =] theorem zero_bias (G : Type*) [AddMonoid G] (C : ℕ) :
    (zero G C).bias = 0 := by rfl
@[simp, grind =] theorem zero_multiplier (G : Type*) [AddMonoid G] (C : ℕ) :
    (zero G C).multiplier = 0 := by rfl

end MultiFnoLayerParams

end Papers.arxiv_2212_07336
