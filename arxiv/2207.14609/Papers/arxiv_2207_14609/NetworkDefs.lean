module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, Yurii
   Kolomoitsev, "Spline Representation and Redundancies of One-Dimensional ReLU Neural Network
   Models", arXiv:2207.14609, https://arxiv.org/abs/2207.14609. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2207_14609.Defs
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

/-!
# Source-Channel ReLU Neural Network Models

This module defines the one-dimensional ReLU neural network models with source channels studied in
Plonka, Riebe, and Kolomoitsev (`arXiv:2207.14609`), built on top of `FreeKnotSpline.relu`,
`Matrix`, `Real.sign`, `TauCeti.Neuromanifold.realizedFunctions`, and
`TauCeti.Neuromanifold.MLPSpec`:

1. Sign-normalized vectors `IsSignVector` ($\mathbf{c} = \mathrm{sign}(\mathbf{c})$).
2. Explicit shallow ($L = 2$, `shallowEval` / `shallowSpace`), two-hidden-layer ($L = 3$,
   `twoHiddenEval` / `twoHiddenSpace` and `FirstLayerNonDegenerate`), and three-hidden-layer
   ($L = 4$, `threeHiddenEval` / `threeHiddenSpace`) models.
3. General $(m+1)$-layer ($m = L - 1$ hidden layers) `SourceReLUNetwork` and `deepSpace`, layer
   pre-activation recurrence lemmas, and the zero-source-channel equivalence with
   `TauCeti.Neuromanifold.MLPSpec.realize`.

## Main declarations

* `Papers.arxiv_2207_14609.IsSignVector`, `Papers.arxiv_2207_14609.FirstLayerNonDegenerate`
* `Papers.arxiv_2207_14609.shallowEval`, `Papers.arxiv_2207_14609.shallowSpace`,
  `Papers.arxiv_2207_14609.twoHiddenEval`, `Papers.arxiv_2207_14609.twoHiddenSpace`,
  `Papers.arxiv_2207_14609.threeHiddenEval`, `Papers.arxiv_2207_14609.threeHiddenSpace`
* `Papers.arxiv_2207_14609.SourceReLUNetwork`, `Papers.arxiv_2207_14609.deepSpace`,
  `Papers.arxiv_2207_14609.reluMLPSpec`,
  `Papers.arxiv_2207_14609.SourceReLUNetwork.eval_zeroSource_eq_mlpRealize`

## Source correspondence

* `Relu_spline.tex`, lines 161–188, 246–250, 330–343, 953–985: Equations `\label{DNN}`, and the
  Section 3 standing assumption.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_14609

open FreeKnotSpline Matrix

/-! ### Sign Normalization and Explicit Shallow / Two-Hidden / Three-Hidden Models -/

/-- Predicate expressing that a vector $\mathbf{c} \in \mathbb{R}^n$ is sign-normalized, i.e.
$c_j = \mathrm{sign}(c_j) \in \{-1, 0, 1\}$ for all $j$. -/
def IsSignVector {n : ℕ} (c : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, c j = -1 ∨ c j = 0 ∨ c j = 1

theorem isSignVector_def {n : ℕ} (c : Fin n → ℝ) :
    IsSignVector c = ∀ j : Fin n, c j = -1 ∨ c j = 0 ∨ c j = 1 := by
  rfl

@[simp]
theorem isSignVector_iff {n : ℕ} {c : Fin n → ℝ} :
    IsSignVector c ↔ ∀ j : Fin n, c j = -1 ∨ c j = 0 ∨ c j = 1 := by
  rfl

theorem isSignVector_sign {n : ℕ} (c : Fin n → ℝ) :
    IsSignVector (fun j ↦ Real.sign (c j)) :=
  fun j ↦ Real.sign_apply_eq (c j)

theorem sign_eq_self_iff_mem {r : ℝ} :
    Real.sign r = r ↔ r = -1 ∨ r = 0 ∨ r = 1 := by
  constructor
  · intro h
    rw [← h]
    exact Real.sign_apply_eq r
  · rintro (rfl | rfl | rfl) <;> norm_num [Real.sign_of_neg, Real.sign_zero, Real.sign_one]

/-- Evaluation of a shallow ($L=2$) source-channel ReLU network:
$f_2(t) = c^{(2)} t + b^{(2)} + \sum_{j=1}^n a_j^{(2)} \sigma(a_j^{(1)} t + b_j^{(1)})$. -/
noncomputable def shallowEval {n : ℕ} (c₂ b₂ : ℝ) (A₁ A₂ b₁ : Fin n → ℝ) (t : ℝ) : ℝ :=
  c₂ * t + b₂ + ∑ j : Fin n, A₂ j * relu (A₁ j * t + b₁ j)

theorem shallowEval_def {n : ℕ} (c₂ b₂ : ℝ) (A₁ A₂ b₁ : Fin n → ℝ) :
    shallowEval c₂ b₂ A₁ A₂ b₁ =
      fun t ↦ c₂ * t + b₂ + ∑ j : Fin n, A₂ j * relu (A₁ j * t + b₁ j) := by
  rfl

@[simp]
theorem shallowEval_apply {n : ℕ} (c₂ b₂ : ℝ) (A₁ A₂ b₁ : Fin n → ℝ) (t : ℝ) :
    shallowEval c₂ b₂ A₁ A₂ b₁ t =
      c₂ * t + b₂ + ∑ j : Fin n, A₂ j * relu (A₁ j * t + b₁ j) := by
  rfl

/-- The shallow ReLU function space $\mathcal{Y}_n$. -/
def shallowSpace (n : ℕ) : Set (ℝ → ℝ) :=
  {f | ∃ (c₂ b₂ : ℝ) (A₁ A₂ b₁ : Fin n → ℝ), f = shallowEval c₂ b₂ A₁ A₂ b₁}

theorem shallowSpace_def (n : ℕ) :
    shallowSpace n =
      {f | ∃ (c₂ b₂ : ℝ) (A₁ A₂ b₁ : Fin n → ℝ), f = shallowEval c₂ b₂ A₁ A₂ b₁} := by
  rfl

@[simp]
theorem mem_shallowSpace_iff {n : ℕ} {f : ℝ → ℝ} :
    f ∈ shallowSpace n ↔
      ∃ (c₂ b₂ : ℝ) (A₁ A₂ b₁ : Fin n → ℝ), f = shallowEval c₂ b₂ A₁ A₂ b₁ := by
  rfl

/-- Evaluation of a two-hidden-layer ($L=3$) source-channel ReLU network. -/
noncomputable def twoHiddenEval {n₁ n₂ : ℕ} (c₃ b₃ : ℝ) (A₁ b₁ : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₃ c₂ b₂ : Fin n₂ → ℝ) (t : ℝ) : ℝ :=
  c₃ * t + b₃ +
    ∑ j : Fin n₂, A₃ j *
      relu ((∑ k : Fin n₁, A₂ j k * relu (A₁ k * t + b₁ k)) + c₂ j * t + b₂ j)

theorem twoHiddenEval_def {n₁ n₂ : ℕ} (c₃ b₃ : ℝ) (A₁ b₁ : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₃ c₂ b₂ : Fin n₂ → ℝ) :
    twoHiddenEval c₃ b₃ A₁ b₁ A₂ A₃ c₂ b₂ = fun t ↦
      c₃ * t + b₃ +
        ∑ j : Fin n₂, A₃ j *
          relu ((∑ k : Fin n₁, A₂ j k * relu (A₁ k * t + b₁ k)) + c₂ j * t + b₂ j) := by
  rfl

@[simp]
theorem twoHiddenEval_apply {n₁ n₂ : ℕ} (c₃ b₃ : ℝ) (A₁ b₁ : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₃ c₂ b₂ : Fin n₂ → ℝ) (t : ℝ) :
    twoHiddenEval c₃ b₃ A₁ b₁ A₂ A₃ c₂ b₂ t =
      c₃ * t + b₃ +
        ∑ j : Fin n₂, A₃ j *
          relu ((∑ k : Fin n₁, A₂ j k * relu (A₁ k * t + b₁ k)) + c₂ j * t + b₂ j) := by
  rfl

/-- Matrix-vector form of `twoHiddenEval` matching the first line of `\label{twol}`. -/
theorem twoHiddenEval_eq_mulVec {n₁ n₂ : ℕ} (c₃ b₃ : ℝ) (A₁ b₁ : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₃ c₂ b₂ : Fin n₂ → ℝ) (t : ℝ) :
    twoHiddenEval c₃ b₃ A₁ b₁ A₂ A₃ c₂ b₂ t =
      c₃ * t + b₃ + A₃ ⬝ᵥ reluVec (A₂ *ᵥ reluVec (t • A₁ + b₁) + t • c₂ + b₂) := by
  simp [twoHiddenEval_apply, dotProduct, Matrix.mulVec, mul_comm t]

/-- The two-hidden-layer ReLU function space $\mathcal{Y}_{n_1,n_2}$. -/
def twoHiddenSpace (n₁ n₂ : ℕ) : Set (ℝ → ℝ) :=
  {f | ∃ (c₃ b₃ : ℝ) (A₁ b₁ : Fin n₁ → ℝ) (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ)
      (A₃ c₂ b₂ : Fin n₂ → ℝ), f = twoHiddenEval c₃ b₃ A₁ b₁ A₂ A₃ c₂ b₂}

theorem twoHiddenSpace_def (n₁ n₂ : ℕ) :
    twoHiddenSpace n₁ n₂ =
      {f | ∃ (c₃ b₃ : ℝ) (A₁ b₁ : Fin n₁ → ℝ) (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ)
          (A₃ c₂ b₂ : Fin n₂ → ℝ), f = twoHiddenEval c₃ b₃ A₁ b₁ A₂ A₃ c₂ b₂} := by
  rfl

@[simp]
theorem mem_twoHiddenSpace_iff {n₁ n₂ : ℕ} {f : ℝ → ℝ} :
    f ∈ twoHiddenSpace n₁ n₂ ↔
      ∃ (c₃ b₃ : ℝ) (A₁ b₁ : Fin n₁ → ℝ) (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ)
        (A₃ c₂ b₂ : Fin n₂ → ℝ), f = twoHiddenEval c₃ b₃ A₁ b₁ A₂ A₃ c₂ b₂ := by
  rfl

/-- Standing first-layer non-degeneracy assumption of Section 3 (`Relu_spline.tex`, lines 342–343):
$a_k^{(1)} \neq 0$ for all $k$ and the knots $-b_k^{(1)}/a_k^{(1)}$ are pairwise distinct. -/
def FirstLayerNonDegenerate {n₁ : ℕ} (A₁ b₁ : Fin n₁ → ℝ) : Prop :=
  (∀ k : Fin n₁, A₁ k ≠ 0) ∧ Function.Injective (fun k : Fin n₁ ↦ -b₁ k / A₁ k)

theorem firstLayerNonDegenerate_def {n₁ : ℕ} (A₁ b₁ : Fin n₁ → ℝ) :
    FirstLayerNonDegenerate A₁ b₁ =
      ((∀ k : Fin n₁, A₁ k ≠ 0) ∧ Function.Injective (fun k : Fin n₁ ↦ -b₁ k / A₁ k)) := by
  rfl

@[simp]
theorem firstLayerNonDegenerate_iff {n₁ : ℕ} {A₁ b₁ : Fin n₁ → ℝ} :
    FirstLayerNonDegenerate A₁ b₁ ↔
      (∀ k : Fin n₁, A₁ k ≠ 0) ∧ Function.Injective (fun k : Fin n₁ ↦ -b₁ k / A₁ k) := by
  rfl

/-- Evaluation of a three-hidden-layer ($L=4$) source-channel ReLU network (`Relu_spline.tex`,
line 1125 and `\label{twol3}`). -/
noncomputable def threeHiddenEval {n₁ n₂ n₃ : ℕ} (c₄ b₄ : ℝ) (A₁ b₁ : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (c₂ b₂ : Fin n₂ → ℝ)
    (A₃ : Matrix (Fin n₃) (Fin n₂) ℝ) (A₄ c₃ b₃ : Fin n₃ → ℝ) (t : ℝ) : ℝ :=
  c₄ * t + b₄ + ∑ r : Fin n₃, A₄ r * relu (
    (∑ j : Fin n₂, A₃ r j * relu ((∑ k : Fin n₁, A₂ j k * relu (A₁ k * t + b₁ k)) +
      c₂ j * t + b₂ j)) + c₃ r * t + b₃ r)

theorem threeHiddenEval_def {n₁ n₂ n₃ : ℕ} (c₄ b₄ : ℝ) (A₁ b₁ : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (c₂ b₂ : Fin n₂ → ℝ)
    (A₃ : Matrix (Fin n₃) (Fin n₂) ℝ) (A₄ c₃ b₃ : Fin n₃ → ℝ) :
    threeHiddenEval c₄ b₄ A₁ b₁ A₂ c₂ b₂ A₃ A₄ c₃ b₃ = fun t ↦
      c₄ * t + b₄ + ∑ r : Fin n₃, A₄ r * relu (
        (∑ j : Fin n₂, A₃ r j * relu ((∑ k : Fin n₁, A₂ j k * relu (A₁ k * t + b₁ k)) +
          c₂ j * t + b₂ j)) + c₃ r * t + b₃ r) := by
  rfl

@[simp]
theorem threeHiddenEval_apply {n₁ n₂ n₃ : ℕ} (c₄ b₄ : ℝ) (A₁ b₁ : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (c₂ b₂ : Fin n₂ → ℝ)
    (A₃ : Matrix (Fin n₃) (Fin n₂) ℝ) (A₄ c₃ b₃ : Fin n₃ → ℝ) (t : ℝ) :
    threeHiddenEval c₄ b₄ A₁ b₁ A₂ c₂ b₂ A₃ A₄ c₃ b₃ t =
      c₄ * t + b₄ + ∑ r : Fin n₃, A₄ r * relu (
        (∑ j : Fin n₂, A₃ r j * relu ((∑ k : Fin n₁, A₂ j k * relu (A₁ k * t + b₁ k)) +
          c₂ j * t + b₂ j)) + c₃ r * t + b₃ r) := by
  rfl

/-- The three-hidden-layer ReLU function space $\mathcal{Y}_{n_1,n_2,n_3}$. -/
def threeHiddenSpace (n₁ n₂ n₃ : ℕ) : Set (ℝ → ℝ) :=
  {f | ∃ (c₄ b₄ : ℝ) (A₁ b₁ : Fin n₁ → ℝ) (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ)
      (c₂ b₂ : Fin n₂ → ℝ) (A₃ : Matrix (Fin n₃) (Fin n₂) ℝ) (A₄ c₃ b₃ : Fin n₃ → ℝ),
      f = threeHiddenEval c₄ b₄ A₁ b₁ A₂ c₂ b₂ A₃ A₄ c₃ b₃}

theorem threeHiddenSpace_def (n₁ n₂ n₃ : ℕ) :
    threeHiddenSpace n₁ n₂ n₃ =
      {f | ∃ (c₄ b₄ : ℝ) (A₁ b₁ : Fin n₁ → ℝ) (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ)
          (c₂ b₂ : Fin n₂ → ℝ) (A₃ : Matrix (Fin n₃) (Fin n₂) ℝ) (A₄ c₃ b₃ : Fin n₃ → ℝ),
          f = threeHiddenEval c₄ b₄ A₁ b₁ A₂ c₂ b₂ A₃ A₄ c₃ b₃} := by
  rfl

@[simp]
theorem mem_threeHiddenSpace_iff {n₁ n₂ n₃ : ℕ} {f : ℝ → ℝ} :
    f ∈ threeHiddenSpace n₁ n₂ n₃ ↔
      ∃ (c₄ b₄ : ℝ) (A₁ b₁ : Fin n₁ → ℝ) (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ)
        (c₂ b₂ : Fin n₂ → ℝ) (A₃ : Matrix (Fin n₃) (Fin n₂) ℝ) (A₄ c₃ b₃ : Fin n₃ → ℝ),
        f = threeHiddenEval c₄ b₄ A₁ b₁ A₂ c₂ b₂ A₃ A₄ c₃ b₃ := by
  rfl

/-! ### General $(m+1)$-Layer ($m = L-1$ Hidden Layers) Source-Channel ReLU Networks -/

/-- Layer width profile $(n_0, n_1, \ldots, n_m, n_{m+1})$ with $n_0 = n_{m+1} = 1$ for a network
with $m = L - 1$ hidden layers. -/
@[expose]
def netWidth {m : ℕ} (n : Fin m → ℕ) : Fin (m + 2) → ℕ :=
  Fin.cases 1 (Fin.lastCases 1 n)

@[simp]
theorem netWidth_zero {m : ℕ} (n : Fin m → ℕ) :
    netWidth n 0 = 1 := rfl

@[simp]
theorem netWidth_last {m : ℕ} (n : Fin m → ℕ) :
    netWidth n (Fin.last (m + 1)) = 1 := by
  rw [← Fin.succ_last, netWidth, Fin.cases_succ, Fin.lastCases_last]

@[simp]
theorem netWidth_hidden {m : ℕ} (n : Fin m → ℕ) (j : Fin m) :
    netWidth n j.castSucc.succ = n j := by
  rw [netWidth, Fin.cases_succ, Fin.lastCases_castSucc]

/-- Maximal breakpoint upper bound $N_{L,\max} = \prod_{\ell=1}^{m} (n_\ell + 1) - 1$ for $m = L-1$
hidden layers (`Relu_spline.tex`, lines 228 and 985). -/
@[expose]
def maxSplineKnots {m : ℕ} (n : Fin m → ℕ) : ℕ :=
  (∏ j : Fin m, (n j + 1)) - 1

@[simp]
theorem maxSplineKnots_one (n : Fin 1 → ℕ) :
    maxSplineKnots n = n 0 := by
  simp [maxSplineKnots]

@[simp]
theorem maxSplineKnots_two (n : Fin 2 → ℕ) :
    maxSplineKnots n = (n 0 + 1) * (n 1 + 1) - 1 := by
  simp [maxSplineKnots, Fin.prod_univ_two]

theorem maxSplineKnots_succ {k : ℕ} (n : Fin (k + 1) → ℕ) :
    maxSplineKnots n = (maxSplineKnots (Fin.init n) + 1) * (n (Fin.last k) + 1) - 1 := by
  simp only [maxSplineKnots, Fin.prod_univ_castSucc, Fin.init]
  have hpos : 1 ≤ ∏ i : Fin k, (n i.castSucc + 1) :=
    Finset.one_le_prod fun _ _ ↦ Nat.succ_pos _
  rw [Nat.sub_add_cancel hpos]

/-- A general $(m+1)$-layer ($m = L-1$ hidden layers of widths $n_1, \ldots, n_m$) one-dimensional
ReLU neural network with source channels $\mathbf{c}^{(2)}, \ldots, \mathbf{c}^{(m+1)}$, weight
matrices $\mathbf{A}^{(1)}, \ldots, \mathbf{A}^{(m+1)}$, and biases
$\mathbf{b}^{(1)}, \ldots, \mathbf{b}^{(m+1)}$. -/
@[ext]
structure SourceReLUNetwork {m : ℕ} (n : Fin m → ℕ) where
  /-- Weight matrices $\mathbf{A}^{(\ell)} \in \mathbb{R}^{n_\ell \times n_{\ell-1}}$ for
  $\ell = 1, \ldots, m + 1$. -/
  weight : (i : Fin (m + 1)) → Matrix (Fin (netWidth n i.succ)) (Fin (netWidth n i.castSucc)) ℝ
  /-- Bias vectors $\mathbf{b}^{(\ell)} \in \mathbb{R}^{n_\ell}$ for $\ell = 1, \ldots, m + 1$. -/
  bias : (i : Fin (m + 1)) → Fin (netWidth n i.succ) → ℝ
  /-- Source-channel vectors $\mathbf{c}^{(\ell)} \in \mathbb{R}^{n_\ell}$ for
  $\ell = 2, \ldots, m + 1$. -/
  source : (j : Fin m) → Fin (netWidth n j.succ.succ) → ℝ

/-- Source-channel vector at layer $i \in \{0, \ldots, m\}$, equal to $0$ on the first layer
($i = 0$) and `net.source j` on layer $i = j + 1$. -/
def SourceReLUNetwork.layerSource {m : ℕ} {n : Fin m → ℕ} (net : SourceReLUNetwork n) :
    (i : Fin (m + 1)) → Fin (netWidth n i.succ) → ℝ :=
  Fin.cases 0 net.source

@[simp]
theorem SourceReLUNetwork.layerSource_zero {m : ℕ} {n : Fin m → ℕ} (net : SourceReLUNetwork n) :
    net.layerSource 0 = 0 := by
  rfl

@[simp]
theorem SourceReLUNetwork.layerSource_succ {m : ℕ} {n : Fin m → ℕ} (net : SourceReLUNetwork n)
    (j : Fin m) :
    net.layerSource j.succ = net.source j := by
  rw [SourceReLUNetwork.layerSource, Fin.cases_succ]

/-- Pre-activation vector $\mathbf{F}_\ell(t) \in \mathbb{R}^{n_\ell}$ at layer $\ell = 1, \dots,
m + 1$ defined recursively via `Fin.induction` as in `\label{DNN}`. -/
noncomputable def SourceReLUNetwork.preActivation {m : ℕ} {n : Fin m → ℕ}
    (net : SourceReLUNetwork n) (t : ℝ) (ℓ : Fin (m + 2)) : Fin (netWidth n ℓ) → ℝ :=
  Fin.induction (fun _ ↦ t) (fun i prev ↦
    if i.val = 0 then
      net.weight i *ᵥ prev + net.bias i
    else
      net.weight i *ᵥ reluVec prev + t • net.layerSource i + net.bias i) ℓ

@[simp]
theorem SourceReLUNetwork.preActivation_zero {m : ℕ} {n : Fin m → ℕ}
    (net : SourceReLUNetwork n) (t : ℝ) :
    net.preActivation t 0 = fun _ ↦ t :=
  Fin.induction_zero _ _

theorem SourceReLUNetwork.preActivation_first {m : ℕ} {n : Fin m → ℕ}
    (net : SourceReLUNetwork n) (t : ℝ) :
    net.preActivation t (0 : Fin (m + 1)).succ = net.weight 0 *ᵥ (fun _ ↦ t) + net.bias 0 := by
  rw [SourceReLUNetwork.preActivation, Fin.induction_succ, Fin.val_zero]
  simp only [↓reduceIte]
  rfl

theorem SourceReLUNetwork.preActivation_succ_succ {m : ℕ} {n : Fin m → ℕ}
    (net : SourceReLUNetwork n) (t : ℝ) (j : Fin m) :
    net.preActivation t j.succ.succ =
      net.weight j.succ *ᵥ reluVec (net.preActivation t j.succ.castSucc) +
        t • net.source j + net.bias j.succ := by
  rw [SourceReLUNetwork.preActivation, Fin.induction_succ]
  have hne : j.succ.val ≠ 0 := by simp
  simp only [hne, ↓reduceIte, SourceReLUNetwork.layerSource_succ]
  rfl

theorem SourceReLUNetwork.preActivation_first_apply {m : ℕ} {n : Fin m → ℕ}
    (net : SourceReLUNetwork n) (t : ℝ) (r : Fin (netWidth n (0 : Fin (m + 1)).succ)) :
    net.preActivation t (0 : Fin (m + 1)).succ r =
      net.weight 0 r ((0 : Fin 1).cast (netWidth_zero n).symm) * t + net.bias 0 r := by
  rw [SourceReLUNetwork.preActivation_first]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  congr 1
  let z₀ : Fin (netWidth n (0 : Fin (m + 1)).castSucc) :=
    (0 : Fin 1).cast (netWidth_zero n).symm
  refine Finset.sum_eq_single z₀ (fun b _ hb ↦ ?_)
    (fun h ↦ False.elim (h (Finset.mem_univ _)))
  exfalso
  apply hb
  ext
  have hb_lt : b.val < 1 := by
    have := b.isLt
    simpa using this
  have hz0 : z₀.val = 0 := by simp [z₀]
  omega

theorem SourceReLUNetwork.preActivation_succ_succ_apply {m : ℕ} {n : Fin m → ℕ}
    (net : SourceReLUNetwork n) (t : ℝ) (j : Fin m) (r : Fin (netWidth n j.succ.succ)) :
    net.preActivation t j.succ.succ r =
      (∑ k : Fin (n j),
        net.weight j.succ r (k.cast (netWidth_hidden n j).symm) *
          relu (net.preActivation t j.castSucc.succ (k.cast (netWidth_hidden n j).symm))) +
        net.source j r * t + net.bias j.succ r := by
  rw [SourceReLUNetwork.preActivation_succ_succ]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  have heq : j.succ.castSucc = j.castSucc.succ := rfl
  have hsum : (∑ c : Fin (netWidth n j.succ.castSucc),
      net.weight j.succ r c * reluVec (net.preActivation t j.succ.castSucc) c) =
      ∑ k : Fin (n j),
        net.weight j.succ r (k.cast (netWidth_hidden n j).symm) *
          relu (net.preActivation t j.castSucc.succ (k.cast (netWidth_hidden n j).symm)) := by
    refine Finset.sum_bij (fun c _ ↦ c.cast (by rw [heq, netWidth_hidden])) ?_ ?_ ?_ ?_
    · intro c _; exact Finset.mem_univ _
    · intro c₁ _ c₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro k _
      exact ⟨k.cast (by rw [heq, netWidth_hidden]), Finset.mem_univ _, by ext; simp⟩
    · intro c _
      rw [reluVec_apply]
      rfl
  rw [hsum]
  ring

/-- Scalar output $f_L(t)$ ($L = m + 1$) of an $(m+1)$-layer source-channel ReLU network. -/
noncomputable def SourceReLUNetwork.eval {m : ℕ} {n : Fin m → ℕ}
    (net : SourceReLUNetwork n) (t : ℝ) : ℝ :=
  net.preActivation t (Fin.last (m + 1)) ((0 : Fin 1).cast (netWidth_last n).symm)

theorem SourceReLUNetwork.eval_def {m : ℕ} {n : Fin m → ℕ}
    (net : SourceReLUNetwork n) (t : ℝ) :
    net.eval t =
      net.preActivation t (Fin.last (m + 1)) ((0 : Fin 1).cast (netWidth_last n).symm) := by
  rfl

/-- The general $(m+1)$-layer ($m = L-1$ hidden layers) source-channel ReLU function space
$\mathcal{Y}_{n_1,\ldots,n_m}$, defined via
`TauCeti.Neuromanifold.realizedFunctions`. -/
noncomputable def deepSpace {m : ℕ} (n : Fin m → ℕ) : Set (ℝ → ℝ) :=
  TauCeti.Neuromanifold.realizedFunctions (SourceReLUNetwork.eval (n := n))

theorem deepSpace_def {m : ℕ} (n : Fin m → ℕ) :
    deepSpace n = TauCeti.Neuromanifold.realizedFunctions (SourceReLUNetwork.eval (n := n)) := by
  rfl

@[simp]
theorem mem_deepSpace_iff {m : ℕ} {n : Fin m → ℕ} {f : ℝ → ℝ} :
    f ∈ deepSpace n ↔ ∃ net : SourceReLUNetwork n, net.eval = f := by
  rw [deepSpace_def, TauCeti.Neuromanifold.mem_realizedFunctions]

/-- Standard `TauCeti.Neuromanifold.MLPSpec` corresponding to a zero-source-channel 1D ReLU DNN of
depth $m + 1$ and hidden widths $n_1, \ldots, n_m$. -/
@[expose]
noncomputable def reluMLPSpec {m : ℕ} (n : Fin m → ℕ) :
    TauCeti.Neuromanifold.MLPSpec ℝ (m + 1) where
  width := netWidth n
  activation := fun _ ↦ relu

/-- When all source channels vanish ($\mathbf{c}^{(\ell)} = \mathbf{0}$), `SourceReLUNetwork.eval`
agrees identically with `TauCeti.Neuromanifold.MLPSpec.realize` (`Relu_spline.tex`, line 173). -/
theorem SourceReLUNetwork.eval_zeroSource_eq_mlpRealize {m : ℕ} (hm : 1 ≤ m) {n : Fin m → ℕ}
    (net : SourceReLUNetwork n) (hsrc : net.source = 0) (t : ℝ) :
    net.eval t =
      (reluMLPSpec n).realize (fun i ↦ (net.weight i, net.bias i)) (fun _ ↦ t)
        ((0 : Fin 1).cast (netWidth_last n).symm) := by
  let θ : (reluMLPSpec n).Parameters := fun i ↦ (net.weight i, net.bias i)
  let x₀ : Fin ((reluMLPSpec n).width 0) → ℝ := fun _ ↦ t
  have hw : ∀ ℓ : Fin (m + 2), netWidth n ℓ = (reluMLPSpec n).width ℓ := fun _ ↦ rfl
  have hpref : ∀ ℓ : Fin (m + 2),
      (if ℓ.val = 0 ∨ ℓ.val = m + 1 then net.preActivation t ℓ
       else reluVec (net.preActivation t ℓ)) =
        fun r : Fin (netWidth n ℓ) ↦ (reluMLPSpec n).evalPrefix θ x₀ ℓ (r.cast (hw ℓ)) := by
    intro ℓ
    refine Fin.induction ?_ ?_ ℓ
    · simp only [Fin.val_zero, true_or, ↓reduceIte, SourceReLUNetwork.preActivation_zero]
      ext r
      rw [(reluMLPSpec n).evalPrefix_zero]
    · intro idx ih
      have ih' : (if idx.castSucc.val = 0 ∨ idx.castSucc.val = m + 1 then
          net.preActivation t idx.castSucc
        else reluVec (net.preActivation t idx.castSucc)) =
          (reluMLPSpec n).evalPrefix θ x₀ idx.castSucc := ih
      by_cases h0 : idx = 0
      · subst h0
        have hlt : (0 : Fin (m + 1)).val + 1 < m + 1 := by simp; omega
        have hcond : ¬ ((0 : Fin (m + 1)).succ.val = 0 ∨ (0 : Fin (m + 1)).succ.val = m + 1) := by
          simp; omega
        simp only [Fin.val_castSucc, Fin.val_zero, true_or, ↓reduceIte] at ih'
        simp only [hcond, ↓reduceIte]
        ext r
        rw [reluVec_apply, SourceReLUNetwork.preActivation_first,
          (reluMLPSpec n).evalPrefix_succ θ x₀ 0,
          TauCeti.Neuromanifold.MLPSpec.layerActivation_of_lt _ 0 hlt, ← ih']
        rfl
      · obtain ⟨jfin, rfl⟩ := Fin.eq_succ_of_ne_zero h0
        have hmnot : ¬ (jfin.succ.castSucc.val = 0 ∨ jfin.succ.castSucc.val = m + 1) := by
          simp only [Fin.val_castSucc, Fin.val_succ]
          have := jfin.isLt
          omega
        simp only [hmnot, ↓reduceIte] at ih'
        by_cases hlast : jfin.succ.val + 1 = m + 1
        · have cond : jfin.succ.succ.val = 0 ∨ jfin.succ.succ.val = m + 1 := Or.inr hlast
          simp only [cond, ↓reduceIte, SourceReLUNetwork.preActivation_succ_succ, hsrc,
            Pi.zero_apply, smul_zero, add_zero]
          ext r
          rw [(reluMLPSpec n).evalPrefix_succ θ x₀ jfin.succ,
            TauCeti.Neuromanifold.MLPSpec.layerActivation_of_val_add_one_eq _ jfin.succ hlast,
            ← ih']
          rfl
        · have cond : ¬ (jfin.succ.succ.val = 0 ∨ jfin.succ.succ.val = m + 1) := by
            simp only [Fin.val_succ] at hlast ⊢
            omega
          have hlt : jfin.succ.val + 1 < m + 1 := by
            have := jfin.isLt
            simp only [Fin.val_succ] at hlast ⊢
            omega
          simp only [cond, ↓reduceIte, SourceReLUNetwork.preActivation_succ_succ, hsrc,
            Pi.zero_apply, smul_zero, add_zero]
          ext r
          rw [reluVec_apply, (reluMLPSpec n).evalPrefix_succ θ x₀ jfin.succ,
            TauCeti.Neuromanifold.MLPSpec.layerActivation_of_lt _ jfin.succ hlt, ← ih']
          rfl
  have hlast := hpref (Fin.last (m + 1))
  simp only [Fin.val_last, or_true, ↓reduceIte] at hlast
  rw [SourceReLUNetwork.eval_def, TauCeti.Neuromanifold.MLPSpec.realize_def]
  exact congrFun hlast _

end Papers.arxiv_2207_14609
