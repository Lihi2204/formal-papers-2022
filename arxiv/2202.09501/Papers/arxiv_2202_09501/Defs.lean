module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bian Li, Yi-An Ma, J. Nathan Kutz, Xiu
   Yang, "The Adaptive Spectral Koopman Method for Dynamical Systems", arXiv:2202.09501,
   https://arxiv.org/abs/2202.09501. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.NodalAdvection

/-!
# Shared Definitions for the Adaptive Spectral Koopman (ASK) Method

Core reusable definitions for the Adaptive Spectral Koopman method across dimensions `d = 1, 2, 3`:
collocation node types (Chebyshev–Gauss–Lobatto and Legendre–Gauss–Lobatto), mode-`1, 2, 3`
tensor-matrix contractions and slice-by-slice tensor vectorization, acceptable intervals and spatial
regions, and the multi-step adaptive algorithm state.

## Main declarations

* `Papers.arxiv_2202_09501.CollocKind`: choice of Gauss–Lobatto collocation points
  (`chebyshevLobatto` or `legendreLobatto`).
* `Papers.arxiv_2202_09501.chebLobattoRefNode`,
  `Papers.arxiv_2202_09501.collocNode`: ordered reference Chebyshev–Lobatto nodes on
  `[-1, 1]` and physical collocation nodes on `[L, U]`.
* `Papers.arxiv_2202_09501.mode1Mul`, `Papers.arxiv_2202_09501.mode2Mul`,
  `Papers.arxiv_2202_09501.mode3Mul`, `Papers.arxiv_2202_09501.hadamard3`,
  `Papers.arxiv_2202_09501.vecTensor3`: 3D tensor-matrix contractions, Hadamard
  product, and slice-by-slice column vectorization equivalence.
* `Papers.arxiv_2202_09501.acceptableInterval`,
  `Papers.arxiv_2202_09501.inAcceptableRegion`: acceptable coordinate intervals
  `[L_i + γ r_i, U_i - γ r_i]` and product regions for adaptive domain updates.
* `Papers.arxiv_2202_09501.AskState`: state carried across checkpoints of the adaptive
  spectral Koopman loop.

## Source correspondence

* `method.tex` (Section 3):
  - Section 3.1 (`d = 3` mode-`p` products & vectorization):
    `mode1Mul`, `mode2Mul`, `mode3Mul`, `hadamard3`, `vecTensor3`.
  - Section 3.3 (Chebyshev/Legendre–Gauss–Lobatto nodes):
    `CollocKind`, `chebLobattoRefNode`, `collocNode`.
  - Section 3.4 (acceptable range): `acceptableInterval`, `inAcceptableRegion`.
  - Section 3.6, Algorithm 1: `AskState`.
-/

@[expose] public section

namespace Papers.arxiv_2202_09501

open NumericalAnalysis.DiscontinuousGalerkin

/-! ### 1. Gauss–Lobatto Collocation Nodes -/

/-- Choice of Gauss–Lobatto collocation family on an interval. -/
inductive CollocKind
  /-- Chebyshev–Gauss–Lobatto collocation family (reference nodes `-clenshawCurtisNode N j`
  mapped affinely to the target interval). -/
  | chebyshevLobatto
  /-- Legendre–Gauss–Lobatto collocation family mapped affinely to the target interval. -/
  | legendreLobatto
  deriving DecidableEq

/-- Ordered Chebyshev–Gauss–Lobatto reference node on `[-1, 1]`, defined as
`-Polynomial.Chebyshev.clenshawCurtisNode N j` (strictly increasing from `-1` to `1` for
`1 ≤ N`). -/
noncomputable def chebLobattoRefNode (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  -Polynomial.Chebyshev.clenshawCurtisNode N j

/-- Definitional expansion of `chebLobattoRefNode`. -/
theorem chebLobattoRefNode_def (N : ℕ) :
    chebLobattoRefNode N = fun j ↦ -Polynomial.Chebyshev.clenshawCurtisNode N j := rfl

/-- Evaluation formula for `chebLobattoRefNode N j`. -/
@[simp, grind =]
theorem chebLobattoRefNode_apply (N : ℕ) (j : Fin (N + 1)) :
    chebLobattoRefNode N j = -Polynomial.Chebyshev.clenshawCurtisNode N j := rfl

/-- Physical `(N + 1)`-point Gauss–Lobatto collocation node `j` with interval endpoints `L` and
`U` for the collocation family `kind`. -/
noncomputable def collocNode (kind : CollocKind) (L U : ℝ) (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  match kind with
  | .chebyshevLobatto => affineFromRef L U (chebLobattoRefNode N j)
  | .legendreLobatto => gllPhysNodes L U N j

/-- Definitional expansion of `collocNode` for `CollocKind.chebyshevLobatto`. -/
@[simp, grind =]
theorem collocNode_chebyshevLobatto (L U : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    collocNode .chebyshevLobatto L U N j = affineFromRef L U (chebLobattoRefNode N j) := rfl

/-- Definitional expansion of `collocNode` for `CollocKind.legendreLobatto`. -/
@[simp, grind =]
theorem collocNode_legendreLobatto (L U : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    collocNode .legendreLobatto L U N j = gllPhysNodes L U N j := rfl

/-! ### 2. Three-Dimensional Tensor Contractions and Vectorization -/

section Tensor3

/-- Mode-1 tensor-matrix multiplication `Φ ×₁ A`: contracts index `1` of `Φ` against columns of
`A`. -/
def mode1Mul {l m n p R : Type*} [Fintype l] [Mul R] [AddCommMonoid R]
    (Φ : l → m → n → R) (A : Matrix p l R) : p → m → n → R :=
  fun i j k ↦ ∑ r : l, A i r * Φ r j k

/-- Definitional expansion of `mode1Mul`. -/
theorem mode1Mul_def {l m n p R : Type*} [Fintype l] [Mul R] [AddCommMonoid R]
    (Φ : l → m → n → R) (A : Matrix p l R) :
    mode1Mul Φ A = fun i j k ↦ ∑ r : l, A i r * Φ r j k := rfl

/-- Entrywise evaluation of `mode1Mul`. -/
@[simp, grind =]
theorem mode1Mul_apply {l m n p R : Type*} [Fintype l] [Mul R] [AddCommMonoid R]
    (Φ : l → m → n → R) (A : Matrix p l R) (i : p) (j : m) (k : n) :
    mode1Mul Φ A i j k = ∑ r : l, A i r * Φ r j k := rfl

/-- Mode-2 tensor-matrix multiplication `Φ ×₂ B`: contracts index `2` of `Φ` against columns of
`B`. -/
def mode2Mul {l m n q R : Type*} [Fintype m] [Mul R] [AddCommMonoid R]
    (Φ : l → m → n → R) (B : Matrix q m R) : l → q → n → R :=
  fun i j k ↦ ∑ r : m, B j r * Φ i r k

/-- Definitional expansion of `mode2Mul`. -/
theorem mode2Mul_def {l m n q R : Type*} [Fintype m] [Mul R] [AddCommMonoid R]
    (Φ : l → m → n → R) (B : Matrix q m R) :
    mode2Mul Φ B = fun i j k ↦ ∑ r : m, B j r * Φ i r k := rfl

/-- Entrywise evaluation of `mode2Mul`. -/
@[simp, grind =]
theorem mode2Mul_apply {l m n q R : Type*} [Fintype m] [Mul R] [AddCommMonoid R]
    (Φ : l → m → n → R) (B : Matrix q m R) (i : l) (j : q) (k : n) :
    mode2Mul Φ B i j k = ∑ r : m, B j r * Φ i r k := rfl

/-- Mode-3 tensor-matrix multiplication `Φ ×₃ C`: contracts index `3` of `Φ` against columns of
`C`. -/
def mode3Mul {l m n s R : Type*} [Fintype n] [Mul R] [AddCommMonoid R]
    (Φ : l → m → n → R) (C : Matrix s n R) : l → m → s → R :=
  fun i j k ↦ ∑ r : n, C k r * Φ i j r

/-- Definitional expansion of `mode3Mul`. -/
theorem mode3Mul_def {l m n s R : Type*} [Fintype n] [Mul R] [AddCommMonoid R]
    (Φ : l → m → n → R) (C : Matrix s n R) :
    mode3Mul Φ C = fun i j k ↦ ∑ r : n, C k r * Φ i j r := rfl

/-- Entrywise evaluation of `mode3Mul`. -/
@[simp, grind =]
theorem mode3Mul_apply {l m n s R : Type*} [Fintype n] [Mul R] [AddCommMonoid R]
    (Φ : l → m → n → R) (C : Matrix s n R) (i : l) (j : m) (k : s) :
    mode3Mul Φ C i j k = ∑ r : n, C k r * Φ i j r := rfl

/-- Pointwise Hadamard product of two third-order tensors. -/
def hadamard3 {l m n R : Type*} [Mul R] (A B : l → m → n → R) : l → m → n → R :=
  fun i j k ↦ A i j k * B i j k

/-- Definitional expansion of `hadamard3`. -/
theorem hadamard3_def {l m n R : Type*} [Mul R] (A B : l → m → n → R) :
    hadamard3 A B = fun i j k ↦ A i j k * B i j k := rfl

/-- Entrywise evaluation of `hadamard3`. -/
@[simp, grind =]
theorem hadamard3_apply {l m n R : Type*} [Mul R] (A B : l → m → n → R) (i : l) (j : m) (k : n) :
    hadamard3 A B i j k = A i j k * B i j k := rfl

/-- Slice-by-slice column vectorization `vect(Φ)` for third-order tensors
`Φ : l → m → n → R`, indexing flat coordinates as `(k, (j, i)) : n × (m × l)` (outer slice `k`,
middle column `j`, inner row `i`). -/
def vecTensor3 (l m n R : Type*) [Semiring R] : (l → m → n → R) ≃ₗ[R] (n × (m × l) → R) where
  toFun Φ p := Φ p.2.2 p.2.1 p.1
  invFun v i j k := v (k, (j, i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional expansion of `vecTensor3`. -/
theorem vecTensor3_def (l m n R : Type*) [Semiring R] :
    ⇑(vecTensor3 l m n R) = fun (Φ : l → m → n → R) p ↦ Φ p.2.2 p.2.1 p.1 := rfl

/-- Entrywise evaluation of `vecTensor3`. -/
@[simp, grind =]
theorem vecTensor3_apply {l m n R : Type*} [Semiring R]
    (Φ : l → m → n → R) (k : n) (j : m) (i : l) :
    vecTensor3 l m n R Φ (k, (j, i)) = Φ i j k := rfl

/-- Inverse evaluation of `vecTensor3`. -/
@[simp, grind =]
theorem vecTensor3_symm_apply {l m n R : Type*} [Semiring R]
    (v : n × (m × l) → R) (i : l) (j : m) (k : n) :
    (vecTensor3 l m n R).symm v i j k = v (k, (j, i)) := rfl

end Tensor3

/-! ### 3. Acceptable Regions and Adaptive Method State -/

section AdaptiveState

/-- Closed interval `[L + γ * r, U - γ * r]` representing the interior acceptability margin from
endpoints `L` and `U` at radius `r` and threshold `γ`. -/
def acceptableInterval (L U r γ : ℝ) : Set ℝ :=
  Set.Icc (L + γ * r) (U - γ * r)

/-- Definitional expansion of `acceptableInterval`. -/
theorem acceptableInterval_def (L U r γ : ℝ) :
    acceptableInterval L U r γ = Set.Icc (L + γ * r) (U - γ * r) := rfl

/-- Membership characterization for `acceptableInterval`. -/
@[simp, grind =]
theorem mem_acceptableInterval_iff {L U r γ x : ℝ} :
    x ∈ acceptableInterval L U r γ ↔ L + γ * r ≤ x ∧ x ≤ U - γ * r := Iff.rfl

/-- Coordinatewise acceptability predicate `∀ i, x i ∈ acceptableInterval (L i) (U i) (r i) γ`
on `Fin d → ℝ`. -/
def inAcceptableRegion {d : ℕ} (x L U r : Fin d → ℝ) (γ : ℝ) : Prop :=
  ∀ i : Fin d, x i ∈ acceptableInterval (L i) (U i) (r i) γ

/-- Definitional expansion of `inAcceptableRegion`. -/
theorem inAcceptableRegion_def {d : ℕ} (x L U r : Fin d → ℝ) (γ : ℝ) :
    inAcceptableRegion x L U r γ = ∀ i : Fin d, x i ∈ acceptableInterval (L i) (U i) (r i) γ := rfl

/-- Membership characterization for `inAcceptableRegion`. -/
@[simp, grind =]
theorem inAcceptableRegion_iff {d : ℕ} {x L U r : Fin d → ℝ} {γ : ℝ} :
    inAcceptableRegion x L U r γ ↔ ∀ i : Fin d, L i + γ * r i ≤ x i ∧ x i ≤ U i - γ * r i :=
  Iff.rfl

/-- State maintained across checkpoints of a `d`-dimensional adaptive spectral Koopman solver:
the reference time `baseTime` of the active local domain, active box center `center`, current
state approximation `state`, and cumulative spectral decomposition count `decompCount`. -/
@[ext]
structure AskState (d : ℕ) where
  /-- Reference time of the active local collocation domain. -/
  baseTime : ℝ
  /-- Center `c : Fin d → ℝ` of the active local collocation box `[c_i - r_i, c_i + r_i]`. -/
  center : Fin d → ℝ
  /-- Current `d`-dimensional state vector approximation. -/
  state : Fin d → ℝ
  /-- Cumulative number of local spectral decompositions performed. -/
  decompCount : ℕ

/-- Left endpoints `L_i = center_i - r_i` of the active local domain for `s : AskState d`. -/
def AskState.lower {d : ℕ} (s : AskState d) (r : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ s.center i - r i

/-- Right endpoints `U_i = center_i + r_i` of the active local domain for `s : AskState d`. -/
def AskState.upper {d : ℕ} (s : AskState d) (r : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ s.center i + r i

/-- Definitional expansion of `AskState.lower`. -/
theorem AskState.lower_def {d : ℕ} (s : AskState d) (r : Fin d → ℝ) :
    s.lower r = fun i ↦ s.center i - r i := rfl

/-- Definitional expansion of `AskState.upper`. -/
theorem AskState.upper_def {d : ℕ} (s : AskState d) (r : Fin d → ℝ) :
    s.upper r = fun i ↦ s.center i + r i := rfl

/-- Coordinatewise evaluation of `AskState.lower`. -/
@[simp, grind =]
theorem AskState.lower_apply {d : ℕ} (s : AskState d) (r : Fin d → ℝ) (i : Fin d) :
    s.lower r i = s.center i - r i := rfl

/-- Coordinatewise evaluation of `AskState.upper`. -/
@[simp, grind =]
theorem AskState.upper_apply {d : ℕ} (s : AskState d) (r : Fin d → ℝ) (i : Fin d) :
    s.upper r i = s.center i + r i := rfl

end AdaptiveState

end Papers.arxiv_2202_09501
