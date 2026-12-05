module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Ide, Masayuki Ohzeki, "Sparse Signal
   Reconstruction with QUBO Formulation in l0-regularized Linear Regression", arXiv:2202.00452,
   https://arxiv.org/abs/2202.00452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import PaperLib.Statistics.HighDimensional.GroupLassoOracle
public import PaperLib.Statistics.HighDimensional.SparseRegression

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for QUBO-Based $\ell_0$-Regularized Sparse Signal Reconstruction

This module defines the mathematical objects studied in Naoki Ide and Masayuki Ohzeki,
*"Sparse Signal Reconstruction with QUBO Formulation in $l_0$-regularized Linear Regression"*
(`arXiv:2202.00452`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Binary and spin variable predicates (`IsBit`, `IsBinary`, `IsSpinVal`, `IsSpin`, `IsBinaryMat`,
  `IsBinaryTensor`) and the binary-spin bijection `bitOfSpin` / `spinOfBit` (Section II.A).
* $\ell_0$- and $\ell_1$-regularized regression objectives `l0RegObj` and `l1RegObj` (Eq. (1)),
  QUBO objective `quboObj` (Eq. (2)), and Ising Hamiltonian `isingObj` (Eq. (3)).
* $K$-bit quantization weights `unsignedWeights` and `signedWeights` (Eq. (5)), unique zero
  representation `HasUniqueZeroRep`, single-observation quantized objective `quantizedL0Obj`
  (Eq. (6)), binary $\ell_0$ product formula `binaryL0Formula` (Eq. (7)), auxiliary variables
  and constraints `SatisfiesSingleConstraints` (Eqs. (8)–(9)), the Rosenberg quadratic penalty
  `rosenbergPenalty` (Eq. (10)), and the penalized objective `singlePenaltyObj` (Eq. (11)).
* Multiple-observation tensor representation `tensorMulVec` (Eq. (13)), row-$\ell_2$ support count
  `rowL2L0Norm`, group-LASSO objective `groupLassoObj` (Eq. (12), reusing
  `Optimization.groupLassoNorm`), group-$\ell_0$ objective `groupL0Obj` (Eq. (14)), literal and
  repaired group-$\ell_0$ binary/QUBO formulations (Eqs. (15)–(16)).
* DOA steering-vector entries `doaSteeringEntry` (Eq. (17)), nonuniform azimuth grid
  `nonuniformAzimuth`, signed DFT entries `signedDftEntry` (Eq. (18)), and perturbation
  difference `lossDelta` (Eq. (19)).
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_2202_00452

open PaperLib

/-! ### 1. Binary and spin variable domains -/

section BinarySpin

/-- Predicate asserting that a real scalar is binary, $x \in \{0, 1\}$. -/
def IsBit (x : ℝ) : Prop := x = 0 ∨ x = 1

/-- Predicate asserting that every entry of a vector $b \in \mathbb{R}^\iota$ lies in
$\{0, 1\}$. -/
def IsBinary {ι : Type*} (b : ι → ℝ) : Prop := ∀ i, IsBit (b i)

/-- Predicate asserting that a real scalar is an Ising spin, $s \in \{-1, 1\}$. -/
def IsSpinVal (s : ℝ) : Prop := s = -1 ∨ s = 1

/-- Predicate asserting that every entry of a vector $s \in \mathbb{R}^\iota$ lies in
$\{-1, 1\}$. -/
def IsSpin {ι : Type*} (s : ι → ℝ) : Prop := ∀ i, IsSpinVal (s i)

/-- Predicate asserting that every entry of a matrix $B \in \mathbb{R}^{m \times n}$ lies in
$\{0, 1\}$. -/
def IsBinaryMat {m n : Type*} (B : Matrix m n ℝ) : Prop := ∀ i j, IsBit (B i j)

/-- Predicate asserting that every entry of a 3-index tensor
$B \in \mathbb{R}^{m \times l \times k}$ lies in $\{0, 1\}$. -/
def IsBinaryTensor {m l k : Type*} (B : m → l → k → ℝ) : Prop :=
  ∀ i j r, IsBit (B i j r)

/-- Characterization of `IsBit`. -/
lemma isBit_iff {x : ℝ} : IsBit x ↔ x = 0 ∨ x = 1 := by rfl

/-- Characterization of `IsBinary`. -/
lemma isBinary_iff {ι : Type*} {b : ι → ℝ} : IsBinary b ↔ ∀ i, IsBit (b i) := by rfl

/-- Characterization of `IsSpinVal`. -/
lemma isSpinVal_iff {s : ℝ} : IsSpinVal s ↔ s = -1 ∨ s = 1 := by rfl

/-- Characterization of `IsSpin`. -/
lemma isSpin_iff {ι : Type*} {s : ι → ℝ} : IsSpin s ↔ ∀ i, IsSpinVal (s i) := by rfl

/-- Characterization of `IsBinaryMat`. -/
lemma isBinaryMat_iff {m n : Type*} {B : Matrix m n ℝ} :
    IsBinaryMat B ↔ ∀ i j, IsBit (B i j) := by rfl

/-- Characterization of `IsBinaryTensor`. -/
lemma isBinaryTensor_iff {m l k : Type*} {B : m → l → k → ℝ} :
    IsBinaryTensor B ↔ ∀ i j r, IsBit (B i j r) := by rfl

/-- `0` is a valid binary value. -/
@[simp] lemma isBit_zero : IsBit 0 := Or.inl rfl

/-- `1` is a valid binary value. -/
@[simp] lemma isBit_one : IsBit 1 := Or.inr rfl

/-- `-1` is a valid spin value. -/
@[simp] lemma isSpinVal_neg_one : IsSpinVal (-1) := Or.inl rfl

/-- `1` is a valid spin value. -/
@[simp] lemma isSpinVal_one : IsSpinVal 1 := Or.inr rfl

/-- The zero vector is binary. -/
@[simp] lemma isBinary_zero {ι : Type*} : IsBinary (0 : ι → ℝ) := fun _ ↦ isBit_zero

/-- The constant-one vector is binary. -/
@[simp] lemma isBinary_const_one {ι : Type*} : IsBinary (fun _ : ι ↦ (1 : ℝ)) :=
  fun _ ↦ isBit_one

/-- The zero matrix is binary. -/
@[simp] lemma isBinaryMat_zero {m n : Type*} : IsBinaryMat (0 : Matrix m n ℝ) :=
  fun _ _ ↦ isBit_zero

/-- Any binary scalar satisfies $x^2 = x$. -/
lemma IsBit.sq {x : ℝ} (hx : IsBit x) : x ^ 2 = x := by
  rcases hx with rfl | rfl <;> norm_num

/-- Any binary scalar satisfies $x \cdot x = x$. -/
lemma IsBit.mul_self {x : ℝ} (hx : IsBit x) : x * x = x := by
  rcases hx with rfl | rfl <;> norm_num

/-- Any binary scalar is nonnegative. -/
lemma IsBit.nonneg {x : ℝ} (hx : IsBit x) : 0 ≤ x := by
  rcases hx with rfl | rfl <;> norm_num

/-- Any binary scalar is at most $1$. -/
lemma IsBit.le_one {x : ℝ} (hx : IsBit x) : x ≤ 1 := by
  rcases hx with rfl | rfl <;> norm_num

/-- Complementation $1 - x$ preserves $\{0, 1\}$. -/
lemma IsBit.one_sub {x : ℝ} (hx : IsBit x) : IsBit (1 - x) := by
  rcases hx with rfl | rfl <;> simp [IsBit]

/-- Multiplication preserves $\{0, 1\}$. -/
lemma IsBit.mul {x y : ℝ} (hx : IsBit x) (hy : IsBit y) : IsBit (x * y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [IsBit]

/-- Finite products of binary scalars lie in $\{0, 1\}$. -/
lemma isBit_prod {α : Type*} (s : Finset α) {f : α → ℝ} (hf : ∀ a ∈ s, IsBit (f a)) :
    IsBit (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- A product of binary factors equals $1$ iff every factor equals $1$. -/
lemma prod_eq_one_iff_of_isBit {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, IsBit (f a)) :
    (∏ a ∈ s, f a = 1) ↔ ∀ a ∈ s, f a = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, IsBit (f b) := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    constructor
    · intro h
      rcases hfa with h0 | h1
      · simp [h0] at h
      · rw [h1, one_mul] at h
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact h1
        · exact (ih hfs).mp h b hbs
    · intro h
      rw [h a (Finset.mem_insert_self a s), one_mul]
      exact (ih hfs).mpr fun b hb ↦ h b (Finset.mem_insert_of_mem hb)

/-- Any spin scalar satisfies $s^2 = 1$. -/
lemma IsSpinVal.sq {s : ℝ} (hs : IsSpinVal s) : s ^ 2 = 1 := by
  rcases hs with rfl | rfl <;> norm_num

/-- Any spin scalar satisfies $s \cdot s = 1$. -/
lemma IsSpinVal.mul_self {s : ℝ} (hs : IsSpinVal s) : s * s = 1 := by
  rcases hs with rfl | rfl <;> norm_num

/-- Linear bijection $b = (1 - s) / 2$ from spin vectors $s \in \{-1, 1\}^\iota$ to binary
vectors $b \in \{0, 1\}^\iota$ (Section II.A, above Eq. (3)). -/
noncomputable def bitOfSpin {ι : Type*} (s : ι → ℝ) : ι → ℝ := fun i ↦ (1 - s i) / 2

/-- Inverse linear bijection $s = 1 - 2 b$ from binary vectors $b \in \{0, 1\}^\iota$ to spin
vectors $s \in \{-1, 1\}^\iota$. -/
def spinOfBit {ι : Type*} (b : ι → ℝ) : ι → ℝ := fun i ↦ 1 - 2 * b i

/-- Evaluation of `bitOfSpin`. -/
lemma bitOfSpin_apply {ι : Type*} (s : ι → ℝ) (i : ι) : bitOfSpin s i = (1 - s i) / 2 := by rfl

/-- Evaluation of `spinOfBit`. -/
lemma spinOfBit_apply {ι : Type*} (b : ι → ℝ) (i : ι) : spinOfBit b i = 1 - 2 * b i := by rfl

/-- `bitOfSpin` maps spin vectors to binary vectors. -/
lemma isBinary_bitOfSpin {ι : Type*} {s : ι → ℝ} (hs : IsSpin s) : IsBinary (bitOfSpin s) := by
  intro i
  rcases hs i with h | h
  · right; simp [bitOfSpin, h]
  · left; simp [bitOfSpin, h]

/-- `spinOfBit` maps binary vectors to spin vectors. -/
lemma isSpin_spinOfBit {ι : Type*} {b : ι → ℝ} (hb : IsBinary b) : IsSpin (spinOfBit b) := by
  intro i
  rcases hb i with h | h
  · right; simp [spinOfBit, h]
  · left; simp [spinOfBit, h]; norm_num

/-- `bitOfSpin` is left-inverse to `spinOfBit`. -/
@[simp] lemma bitOfSpin_spinOfBit {ι : Type*} (b : ι → ℝ) : bitOfSpin (spinOfBit b) = b := by
  ext i
  simp only [bitOfSpin, spinOfBit]
  ring

/-- `spinOfBit` is left-inverse to `bitOfSpin`. -/
@[simp] lemma spinOfBit_bitOfSpin {ι : Type*} (s : ι → ℝ) : spinOfBit (bitOfSpin s) = s := by
  ext i
  simp only [spinOfBit, bitOfSpin]
  ring

end BinarySpin

/-! ### 2. $\ell_0$/$\ell_1$ objectives, QUBO, and Ising Hamiltonian (Eqs. (1)–(3)) -/

section CoreObjectives

/-- Coordinate $\ell_0$ pseudonorm $\|z\|_0 = |\{i \in \iota \mid z_i \neq 0\}|$ for a vector over
any type with zero (Section I, Eq. (1)). -/
noncomputable def vecL0 {ι 𝕜 : Type*} [Fintype ι] [Zero 𝕜] (z : ι → 𝕜) : ℕ := by
  classical exact (Finset.univ.filter fun i ↦ z i ≠ 0).card

/-- Characterization of `vecL0` as the cardinality of the nonzero support. -/
lemma vecL0_eq_card {ι 𝕜 : Type*} [Fintype ι] [Zero 𝕜] [DecidableEq 𝕜] (z : ι → 𝕜) :
    vecL0 z = (Finset.univ.filter fun i ↦ z i ≠ 0).card := by
  classical
  simp only [vecL0]
  congr 1
  ext i
  simp

/-- The $\ell_0$ pseudonorm of the zero vector is $0$. -/
@[simp] lemma vecL0_zero {ι 𝕜 : Type*} [Fintype ι] [Zero 𝕜] : vecL0 (0 : ι → 𝕜) = 0 := by
  classical simp [vecL0]

/-- `vecL0` vanishes iff the vector is identically zero. -/
@[simp] lemma vecL0_eq_zero_iff {ι 𝕜 : Type*} [Fintype ι] [Zero 𝕜] {z : ι → 𝕜} :
    vecL0 z = 0 ↔ z = 0 := by
  classical
  simp [vecL0, Finset.filter_eq_empty_iff, funext_iff]

/-- The $\ell_0$ pseudonorm is invariant under real-to-`𝕜` coercion for any `[RCLike 𝕜]`. -/
lemma vecL0_ofReal {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (z : ι → ℝ) :
    vecL0 (fun i ↦ (z i : 𝕜)) = vecL0 z := by
  classical
  simp only [vecL0]
  congr 1
  ext i
  simp

/-- Squared Euclidean $\ell_2$ norm $\|v\|_2^2 = \| \mathrm{toLp}_2(v) \|^2$ on `ι → 𝕜`. -/
noncomputable def vecL2Sq {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v : ι → 𝕜) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace 𝕜 ι)‖ ^ 2

/-- Evaluation of `vecL2Sq` as the coordinate sum $\sum_i \|v_i\|^2$. -/
lemma vecL2Sq_eq_sum {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v : ι → 𝕜) :
    vecL2Sq v = ∑ i : ι, ‖v i‖ ^ 2 := by
  rw [vecL2Sq, EuclideanSpace.norm_sq_eq]

/-- Over `ℝ`, `vecL2Sq` coincides with `PaperLib`'s `Matrix.vecL2NormSq`. -/
lemma vecL2Sq_eq_vecL2NormSq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecL2Sq v = Matrix.vecL2NormSq v := by
  rw [vecL2Sq_eq_sum, Matrix.vecL2NormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- `vecL2Sq` is nonnegative. -/
lemma vecL2Sq_nonneg {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v : ι → 𝕜) : 0 ≤ vecL2Sq v :=
  sq_nonneg _

/-- $\ell_0$-regularized linear regression objective $L_0(z) = \frac{1}{2\gamma_0}\|x - A z\|_2^2
+ \|z\|_0$ (Section I, Eq. (1) at $p = 0$). -/
noncomputable def l0RegObj {N M : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin M) 𝕜) (x : Fin N → 𝕜) (γ₀ : ℝ) (z : Fin M → 𝕜) : ℝ :=
  (1 / (2 * γ₀)) * vecL2Sq (x - A.mulVec z) + (vecL0 z : ℝ)

/-- Evaluation of `l0RegObj`. -/
lemma l0RegObj_eq {N M : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin M) 𝕜) (x : Fin N → 𝕜) (γ₀ : ℝ) (z : Fin M → 𝕜) :
    l0RegObj A x γ₀ z = (1 / (2 * γ₀)) * vecL2Sq (x - A.mulVec z) + (vecL0 z : ℝ) := by rfl

/-- $\ell_1$-regularized linear regression (LASSO) objective $L_1(z) = \frac{1}{2\gamma_1}
\|x - A z\|_2^2 + \|z\|_1$ (Section I, Eq. (1) at $p = 1$). -/
noncomputable def l1RegObj {N M : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin M) 𝕜) (x : Fin N → 𝕜) (γ₁ : ℝ) (z : Fin M → 𝕜) : ℝ :=
  (1 / (2 * γ₁)) * vecL2Sq (x - A.mulVec z) + ∑ i : Fin M, ‖z i‖

/-- Over `ℝ`, the $\ell_1$ penalty in `l1RegObj` coincides with `Matrix.vecL1Norm`. -/
lemma l1RegObj_real_eq {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (x : Fin N → ℝ)
    (γ₁ : ℝ) (z : Fin M → ℝ) :
    l1RegObj A x γ₁ z =
      (1 / (2 * γ₁)) * Matrix.vecL2NormSq (x - A.mulVec z) + Matrix.vecL1Norm z := by
  rw [l1RegObj, vecL2Sq_eq_vecL2NormSq, Matrix.vecL1Norm_def]
  rfl

/-- QUBO objective $L(b) = b^T Q b$ (Section I, Eq. (2)). -/
def quboObj {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (b : ι → ℝ) : ℝ :=
  dotProduct b (Q.mulVec b)

/-- Explicit double-sum expansion of `quboObj`. -/
lemma quboObj_eq_sum {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (b : ι → ℝ) :
    quboObj Q b = ∑ i : ι, ∑ j : ι, Q i j * b i * b j := by
  simp only [quboObj, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Additivity of `quboObj` in the matrix $Q$. -/
lemma quboObj_add {ι : Type*} [Fintype ι] (Q₁ Q₂ : Matrix ι ι ℝ) (b : ι → ℝ) :
    quboObj (Q₁ + Q₂) b = quboObj Q₁ b + quboObj Q₂ b := by
  simp only [quboObj_eq_sum, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `quboObj` in the matrix $Q$. -/
lemma quboObj_smul {ι : Type*} [Fintype ι] (c : ℝ) (Q : Matrix ι ι ℝ) (b : ι → ℝ) :
    quboObj (c • Q) b = c * quboObj Q b := by
  simp only [quboObj_eq_sum, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Ising spin-system Hamiltonian
$H(s) = -\sum_{i=1}^n \sum_{j < i} J_{ij} s_i s_j - \sum_{k=1}^n h_k s_k$
(Section II.A, Eq. (3)). -/
def isingObj {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (s : Fin n → ℝ) : ℝ :=
  -(∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), J i j * s i * s j) - ∑ k : Fin n, h k * s k

/-- Evaluation of `isingObj`. -/
lemma isingObj_eq {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (s : Fin n → ℝ) :
    isingObj J h s =
      -(∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), J i j * s i * s j) -
        ∑ k : Fin n, h k * s k := by rfl

end CoreObjectives

/-! ### 3. Quantization weights, Rosenberg penalty, and single-observation QUBO (Eqs. (5)–(11)) -/

section SingleObservationDefs

/-- Predicate asserting that the binary weight vector $w \in \mathbb{R}^K$ uniquely represents $0$:
for every binary vector $b \in \{0, 1\}^K$, $b \cdot w = 0 \iff b = 0$. -/
def HasUniqueZeroRep {K : ℕ} (w : Fin K → ℝ) : Prop :=
  ∀ b : Fin K → ℝ, IsBinary b → (dotProduct b w = 0 ↔ b = 0)

/-- Characterization of `HasUniqueZeroRep`. -/
lemma hasUniqueZeroRep_iff {K : ℕ} {w : Fin K → ℝ} :
    HasUniqueZeroRep w ↔ ∀ b : Fin K → ℝ, IsBinary b → (dotProduct b w = 0 ↔ b = 0) := by rfl

/-- Unsigned $K$-bit quantization weights $w_k = 2^{-k}$ for $k = 1, \dots, K$, covering $[0, 1)$
with $2^K$ uniform grid points (Section II.B, line 80). -/
noncomputable def unsignedWeights (K : ℕ) : Fin K → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (k.1 + 1)

/-- Signed (two's-complement) $K$-bit quantization weights $w_1 = -2^{-1}$ and $w_k = 2^{-k}$ for
$k = 2, \dots, K$, covering $[-1/2, 1/2)$ with $2^K$ uniform grid points
(Section II.B, line 80). -/
noncomputable def signedWeights (K : ℕ) : Fin K → ℝ :=
  fun k ↦ if k.1 = 0 then -(2 : ℝ)⁻¹ else (2 : ℝ)⁻¹ ^ (k.1 + 1)

/-- Evaluation of `unsignedWeights`. -/
lemma unsignedWeights_apply (K : ℕ) (k : Fin K) :
    unsignedWeights K k = (2 : ℝ)⁻¹ ^ (k.1 + 1) := by rfl

/-- Evaluation of `signedWeights` at index $0$. -/
lemma signedWeights_zero {K : ℕ} (hK : 0 < K) :
    signedWeights K ⟨0, hK⟩ = -(2 : ℝ)⁻¹ := by
  simp [signedWeights]

/-- Evaluation of `signedWeights` at positive indices. -/
lemma signedWeights_of_pos {K : ℕ} {k : Fin K} (hk : 0 < k.1) :
    signedWeights K k = (2 : ℝ)⁻¹ ^ (k.1 + 1) := by
  simp [signedWeights, Nat.ne_of_gt hk]

/-- Rosenberg quadratic penalty $p(a, b, c) = 3c + ab - 2ac - 2bc$ enforcing the binary product
constraint $c = ab$ (Section II.B, Eq. (10)). -/
def rosenbergPenalty (a b c : ℝ) : ℝ := 3 * c + a * b - 2 * a * c - 2 * b * c

/-- Evaluation of `rosenbergPenalty`. -/
lemma rosenbergPenalty_eq (a b c : ℝ) :
    rosenbergPenalty a b c = 3 * c + a * b - 2 * a * c - 2 * b * c := by rfl

/-- Quantized $\ell_0$-regularized linear regression objective
$L(B) = \frac{1}{2\gamma_0}\|x - A B w\|_2^2 + \|B w\|_0$
(Section II.B, Eq. (6)), allowing complex or real observations $A \in \mathbb{k}^{N \times M}$
and real quantized vector $B w \in \mathbb{R}^M$. -/
noncomputable def quantizedL0Obj {N M K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin M) 𝕜) (x : Fin N → 𝕜) (w : Fin K → ℝ) (γ₀ : ℝ)
    (B : Matrix (Fin M) (Fin K) ℝ) : ℝ :=
  l0RegObj A x γ₀ (fun i ↦ ((B.mulVec w) i : 𝕜))

/-- Evaluation of `quantizedL0Obj`. -/
lemma quantizedL0Obj_eq {N M K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin M) 𝕜) (x : Fin N → 𝕜) (w : Fin K → ℝ) (γ₀ : ℝ)
    (B : Matrix (Fin M) (Fin K) ℝ) :
    quantizedL0Obj A x w γ₀ B =
      (1 / (2 * γ₀)) * vecL2Sq (x - A.mulVec (fun i ↦ ((B.mulVec w) i : 𝕜))) +
        (vecL0 (B.mulVec w) : ℝ) := by
  rw [quantizedL0Obj, l0RegObj_eq, vecL0_ofReal]

/-- Binary product formula $\sum_{i=1}^M \left(1 - \prod_{k=1}^K (1 - b_{ik})\right)$
representing the quantized $\ell_0$ norm (Section II.B, Eq. (7)). -/
def binaryL0Formula {M K : ℕ} (B : Matrix (Fin M) (Fin K) ℝ) : ℝ :=
  ∑ i : Fin M, (1 - ∏ k : Fin K, (1 - B i k))

/-- Evaluation of `binaryL0Formula`. -/
lemma binaryL0Formula_eq {M K : ℕ} (B : Matrix (Fin M) (Fin K) ℝ) :
    binaryL0Formula B = ∑ i : Fin M, (1 - ∏ k : Fin K, (1 - B i k)) := by rfl

/-- Unified accessor $c_{i, k}$ ($k = 0, \dots, K - 2$) for the single-observation auxiliary
variables in Eqs. (8)–(9): $c_{i, 0} = 1 - b_{i, 1}$ and $c_{i, k} = C_{i, k-1}$ for
$1 \le k \le K - 2$. -/
def singleAuxVal {M K : ℕ} (hK : 2 ≤ K) (B : Matrix (Fin M) (Fin K) ℝ)
    (C : Matrix (Fin M) (Fin (K - 2)) ℝ) (i : Fin M) (k : Fin (K - 1)) : ℝ :=
  if hk : k.1 = 0 then 1 - B i ⟨0, by omega⟩ else C i ⟨k.1 - 1, by omega⟩

/-- At $k = 0$, `singleAuxVal` returns $c_{i, 0} = 1 - b_{i, 1}$. -/
@[simp] lemma singleAuxVal_zero {M K : ℕ} (hK : 2 ≤ K) (B : Matrix (Fin M) (Fin K) ℝ)
    (C : Matrix (Fin M) (Fin (K - 2)) ℝ) (i : Fin M) :
    singleAuxVal hK B C i ⟨0, by omega⟩ = 1 - B i ⟨0, by omega⟩ := by
  simp [singleAuxVal]

/-- At any index with `k.1 = 0`, `singleAuxVal` returns $1 - b_{i, 1}$. -/
lemma singleAuxVal_of_eq_zero {M K : ℕ} (hK : 2 ≤ K) (B : Matrix (Fin M) (Fin K) ℝ)
    (C : Matrix (Fin M) (Fin (K - 2)) ℝ) (i : Fin M) {k : Fin (K - 1)} (hk : k.1 = 0) :
    singleAuxVal hK B C i k = 1 - B i ⟨0, by omega⟩ := by
  simp [singleAuxVal, hk]

/-- At positive index $k + 1$, `singleAuxVal` returns $C_{i, k}$. -/
@[simp] lemma singleAuxVal_succ {M K : ℕ} (hK : 2 ≤ K) (B : Matrix (Fin M) (Fin K) ℝ)
    (C : Matrix (Fin M) (Fin (K - 2)) ℝ) (i : Fin M) (k : Fin (K - 2)) :
    singleAuxVal hK B C i ⟨k.1 + 1, by omega⟩ = C i k := by
  simp [singleAuxVal]

/-- At any positive index `k.1 ≠ 0`, `singleAuxVal` returns $C_{i, k - 1}$. -/
lemma singleAuxVal_of_ne_zero {M K : ℕ} (hK : 2 ≤ K) (B : Matrix (Fin M) (Fin K) ℝ)
    (C : Matrix (Fin M) (Fin (K - 2)) ℝ) (i : Fin M) {k : Fin (K - 1)} (hk : k.1 ≠ 0) :
    singleAuxVal hK B C i k = C i ⟨k.1 - 1, by omega⟩ := by
  simp [singleAuxVal, hk]

/-- Auxiliary-variable equality constraints $c_{i, k} = c_{i, k-1} (1 - b_{i, k+1})$ for all
$i \in \mathrm{Fin}\, M$ and $k = 1, \dots, K - 2$ (Section II.B, Eq. (9)). -/
def SatisfiesSingleConstraints {M K : ℕ} (hK : 2 ≤ K)
    (B : Matrix (Fin M) (Fin K) ℝ) (C : Matrix (Fin M) (Fin (K - 2)) ℝ) : Prop :=
  ∀ (i : Fin M) (k : Fin (K - 2)),
    C i k = singleAuxVal hK B C i ⟨k.1, by omega⟩ * (1 - B i ⟨k.1 + 1, by omega⟩)

/-- Characterization of `SatisfiesSingleConstraints`. -/
lemma satisfiesSingleConstraints_iff {M K : ℕ} (hK : 2 ≤ K)
    {B : Matrix (Fin M) (Fin K) ℝ} {C : Matrix (Fin M) (Fin (K - 2)) ℝ} :
    SatisfiesSingleConstraints hK B C ↔
      ∀ (i : Fin M) (k : Fin (K - 2)),
        C i k = singleAuxVal hK B C i ⟨k.1, by omega⟩ * (1 - B i ⟨k.1 + 1, by omega⟩) := by
  rfl

/-- Canonical feasible auxiliary matrix $C^*(B)$ with
$c^*_{i, k} = \prod_{j = 0}^{k + 1} (1 - b_{i, j})$ satisfying Eq. (9). -/
def canonicalAuxC {M K : ℕ} (hK : 2 ≤ K) (B : Matrix (Fin M) (Fin K) ℝ) :
    Matrix (Fin M) (Fin (K - 2)) ℝ :=
  Matrix.of fun i k ↦ ∏ j : Fin (k.1 + 2), (1 - B i ⟨j.1, by omega⟩)

/-- Entrywise evaluation of `canonicalAuxC`. -/
lemma canonicalAuxC_apply {M K : ℕ} (hK : 2 ≤ K) (B : Matrix (Fin M) (Fin K) ℝ)
    (i : Fin M) (k : Fin (K - 2)) :
    canonicalAuxC hK B i k = ∏ j : Fin (k.1 + 2), (1 - B i ⟨j.1, by omega⟩) := by rfl

/-- Single-observation penalized QUBO objective $L_p(B, C)$ (Section II.B, Eq. (11)). -/
noncomputable def singlePenaltyObj {N M K : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hK : 2 ≤ K)
    (A : Matrix (Fin N) (Fin M) 𝕜) (x : Fin N → 𝕜) (w : Fin K → ℝ) (γ₀ lamC : ℝ)
    (B : Matrix (Fin M) (Fin K) ℝ) (C : Matrix (Fin M) (Fin (K - 2)) ℝ) : ℝ :=
  (1 / (2 * γ₀)) * vecL2Sq (x - A.mulVec (fun i ↦ ((B.mulVec w) i : 𝕜))) +
    ∑ i : Fin M,
      (1 - singleAuxVal hK B C i ⟨K - 2, by omega⟩ * (1 - B i ⟨K - 1, by omega⟩) +
        ∑ k : Fin (K - 2),
          lamC * rosenbergPenalty (1 - B i ⟨k.1 + 1, by omega⟩)
            (singleAuxVal hK B C i ⟨k.1, by omega⟩) (C i k))

/-- Evaluation of `singlePenaltyObj`. -/
lemma singlePenaltyObj_eq {N M K : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hK : 2 ≤ K)
    (A : Matrix (Fin N) (Fin M) 𝕜) (x : Fin N → 𝕜) (w : Fin K → ℝ) (γ₀ lamC : ℝ)
    (B : Matrix (Fin M) (Fin K) ℝ) (C : Matrix (Fin M) (Fin (K - 2)) ℝ) :
    singlePenaltyObj hK A x w γ₀ lamC B C =
      (1 / (2 * γ₀)) * vecL2Sq (x - A.mulVec (fun i ↦ ((B.mulVec w) i : 𝕜))) +
        ∑ i : Fin M,
          (1 - singleAuxVal hK B C i ⟨K - 2, by omega⟩ * (1 - B i ⟨K - 1, by omega⟩) +
            ∑ k : Fin (K - 2),
              lamC * rosenbergPenalty (1 - B i ⟨k.1 + 1, by omega⟩)
                (singleAuxVal hK B C i ⟨k.1, by omega⟩) (C i k)) := by rfl

end SingleObservationDefs

/-! ### 4. Multiple-observation group-$\ell_0$ & group-LASSO definitions (Eqs. (12)–(16)) -/

section MultipleObservationDefs

/-- Contraction $Z = B w \in \mathbb{R}^{M \times L}$ of a binary 3-tensor
$B \in \{0, 1\}^{M \times L \times K}$ with weight vector $w \in \mathbb{R}^K$
(Section II.C, Eq. (13)). -/
def tensorMulVec {M L K : ℕ} (B : Fin M → Fin L → Fin K → ℝ) (w : Fin K → ℝ) :
    Matrix (Fin M) (Fin L) ℝ :=
  Matrix.of fun i l ↦ dotProduct (B i l) w

/-- Entrywise evaluation of `tensorMulVec`. -/
lemma tensorMulVec_apply {M L K : ℕ} (B : Fin M → Fin L → Fin K → ℝ) (w : Fin K → ℝ)
    (i : Fin M) (l : Fin L) :
    tensorMulVec B w i l = dotProduct (B i l) w := by rfl

/-- Row-wise $\ell_2$ norm vector $l_2(Z)_i = \|Z_{i, \cdot}\|_2$ for
$Z \in \mathbb{k}^{M \times L}$ (Section II.C, below Eq. (12)). -/
noncomputable def rowL2Vec {M L : ℕ} {𝕜 : Type*} [RCLike 𝕜] (Z : Matrix (Fin M) (Fin L) 𝕜) :
    Fin M → ℝ :=
  fun i ↦ ‖(WithLp.toLp 2 (Z i) : EuclideanSpace 𝕜 (Fin L))‖

/-- Row-wise $\ell_2$ norm vanishes iff the row is identically zero. -/
lemma rowL2Vec_eq_zero_iff {M L : ℕ} {𝕜 : Type*} [RCLike 𝕜] (Z : Matrix (Fin M) (Fin L) 𝕜)
    (i : Fin M) :
    rowL2Vec Z i = 0 ↔ ∀ l : Fin L, Z i l = 0 := by
  rw [rowL2Vec, norm_eq_zero]
  constructor
  · intro h l
    have := congr_arg (fun v : EuclideanSpace 𝕜 (Fin L) ↦ v l) h
    simpa using this
  · intro h
    ext l
    simpa using h l

/-- Row support $\mathrm{rowSupp}(Z) = \{i \in \mathrm{Fin}\, M \mid \exists l, Z_{i, l} \neq 0\}$.
-/
noncomputable def rowSupport {M L : ℕ} {𝕜 : Type*} [RCLike 𝕜] (Z : Matrix (Fin M) (Fin L) 𝕜) :
    Finset (Fin M) := by
  classical exact Finset.univ.filter fun i ↦ rowL2Vec Z i ≠ 0

/-- Membership in `rowSupport`. -/
lemma mem_rowSupport_iff {M L : ℕ} {𝕜 : Type*} [RCLike 𝕜] (Z : Matrix (Fin M) (Fin L) 𝕜)
    (i : Fin M) :
    i ∈ rowSupport Z ↔ ∃ l : Fin L, Z i l ≠ 0 := by
  classical
  simp only [rowSupport, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
    rowL2Vec_eq_zero_iff, not_forall]

/-- Group-$\ell_0$ pseudonorm $\|l_2(Z)\|_0 = |\{i \mid \|Z_{i, \cdot}\|_2 \neq 0\}|$
counting the number of nonzero rows of $Z \in \mathbb{k}^{M \times L}$ (Section II.C, Eq. (14)). -/
noncomputable def rowL2L0Norm {M L : ℕ} {𝕜 : Type*} [RCLike 𝕜] (Z : Matrix (Fin M) (Fin L) 𝕜) :
    ℕ :=
  vecL0 (rowL2Vec Z)

/-- `rowL2L0Norm` equals the cardinality of `rowSupport`. -/
lemma rowL2L0Norm_eq_card_rowSupport {M L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Z : Matrix (Fin M) (Fin L) 𝕜) :
    rowL2L0Norm Z = (rowSupport Z).card := by
  classical
  simp only [rowL2L0Norm, vecL0, rowSupport]

/-- Group-LASSO objective $L(Z) = \frac{1}{2\gamma_1}\|X - A Z\|_F^2 + \|l_2(Z)\|_1$
(Section II.C, Eq. (12)), reusing `Optimization.groupLassoNorm` from `PaperLib`. -/
noncomputable def groupLassoObj {N M S : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin M) 𝕜) (X : Matrix (Fin N) (Fin S) 𝕜) (γ₁ : ℝ)
    (Z : Matrix (Fin M) (Fin S) 𝕜) : ℝ :=
  (1 / (2 * γ₁)) * ‖X - A * Z‖ ^ 2 +
    Optimization.groupLassoNorm (G := Fin M) (E := fun _ ↦ EuclideanSpace 𝕜 (Fin S))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ WithLp.toLp 2 (Z i))

/-- Evaluation of `groupLassoObj` using `rowL2Vec`. -/
lemma groupLassoObj_eq {N M S : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin M) 𝕜) (X : Matrix (Fin N) (Fin S) 𝕜) (γ₁ : ℝ)
    (Z : Matrix (Fin M) (Fin S) 𝕜) :
    groupLassoObj A X γ₁ Z =
      (1 / (2 * γ₁)) * ‖X - A * Z‖ ^ 2 + ∑ i : Fin M, rowL2Vec Z i := by
  rw [groupLassoObj, Optimization.groupLassoNorm_def]
  simp [rowL2Vec]

/-- Multiple-observation quantized group-$\ell_0$ objective
$L(B) = \frac{1}{2\gamma_0}\|X - A (B w)\|_F^2 + \|l_2(B w)\|_0$
(Section II.C, Eq. (14)). -/
noncomputable def groupL0Obj {N M L K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin M) 𝕜) (X : Matrix (Fin N) (Fin L) 𝕜) (w : Fin K → ℝ) (γ₀ : ℝ)
    (B : Fin M → Fin L → Fin K → ℝ) : ℝ :=
  (1 / (2 * γ₀)) * ‖X - A * (tensorMulVec B w).map (RCLike.ofReal (K := 𝕜))‖ ^ 2 +
    (rowL2L0Norm (tensorMulVec B w) : ℝ)

/-- Evaluation of `groupL0Obj`. -/
lemma groupL0Obj_eq {N M L K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin M) 𝕜) (X : Matrix (Fin N) (Fin L) 𝕜) (w : Fin K → ℝ) (γ₀ : ℝ)
    (B : Fin M → Fin L → Fin K → ℝ) :
    groupL0Obj A X w γ₀ B =
      (1 / (2 * γ₀)) * ‖X - A * (tensorMulVec B w).map (RCLike.ofReal (K := 𝕜))‖ ^ 2 +
        (rowL2L0Norm (tensorMulVec B w) : ℝ) := by rfl

/-- Unified accessor $c_{i, l, k}$ ($k = 0, \dots, K - 1$) for the multiple-observation auxiliary
tensor $C \in \{0, 1\}^{M \times L \times (K - 1)}$: $c_{i, l, 0} = 1 - b_{i, l, 1}$ and
$c_{i, l, k} = C_{i, l, k-1}$ for $1 \le k \le K - 1$. -/
def groupAuxCVal {M L K : ℕ} (hK : 2 ≤ K) (B : Fin M → Fin L → Fin K → ℝ)
    (C : Fin M → Fin L → Fin (K - 1) → ℝ) (i : Fin M) (l : Fin L) (k : Fin K) : ℝ :=
  if hk : k.1 = 0 then 1 - B i l ⟨0, by omega⟩ else C i l ⟨k.1 - 1, by omega⟩

/-- At $k = 0$, `groupAuxCVal` returns $1 - b_{i, l, 1}$. -/
@[simp] lemma groupAuxCVal_zero {M L K : ℕ} (hK : 2 ≤ K) (B : Fin M → Fin L → Fin K → ℝ)
    (C : Fin M → Fin L → Fin (K - 1) → ℝ) (i : Fin M) (l : Fin L) :
    groupAuxCVal hK B C i l ⟨0, by omega⟩ = 1 - B i l ⟨0, by omega⟩ := by
  simp [groupAuxCVal]

/-- At any index with `k.1 = 0`, `groupAuxCVal` returns $1 - b_{i, l, 1}$. -/
lemma groupAuxCVal_of_eq_zero {M L K : ℕ} (hK : 2 ≤ K) (B : Fin M → Fin L → Fin K → ℝ)
    (C : Fin M → Fin L → Fin (K - 1) → ℝ) (i : Fin M) (l : Fin L) {k : Fin K} (hk : k.1 = 0) :
    groupAuxCVal hK B C i l k = 1 - B i l ⟨0, by omega⟩ := by
  simp [groupAuxCVal, hk]

/-- At positive index $k + 1$, `groupAuxCVal` returns $C_{i, l, k}$. -/
@[simp] lemma groupAuxCVal_succ {M L K : ℕ} (hK : 2 ≤ K) (B : Fin M → Fin L → Fin K → ℝ)
    (C : Fin M → Fin L → Fin (K - 1) → ℝ) (i : Fin M) (l : Fin L) (k : Fin (K - 1)) :
    groupAuxCVal hK B C i l ⟨k.1 + 1, by omega⟩ = C i l k := by
  simp [groupAuxCVal]

/-- At any positive index `k.1 ≠ 0`, `groupAuxCVal` returns $C_{i, l, k - 1}$. -/
lemma groupAuxCVal_of_ne_zero {M L K : ℕ} (hK : 2 ≤ K) (B : Fin M → Fin L → Fin K → ℝ)
    (C : Fin M → Fin L → Fin (K - 1) → ℝ) (i : Fin M) (l : Fin L) {k : Fin K} (hk : k.1 ≠ 0) :
    groupAuxCVal hK B C i l k = C i l ⟨k.1 - 1, by omega⟩ := by
  simp [groupAuxCVal, hk]

/-- Terminal bit-product auxiliary variable $c_{i, l, K - 1}$ in $C$. -/
def groupAuxCLast {M L K : ℕ} (hK : 2 ≤ K) (C : Fin M → Fin L → Fin (K - 1) → ℝ)
    (i : Fin M) (l : Fin L) : ℝ :=
  C i l ⟨K - 2, by omega⟩

/-- Evaluation of `groupAuxCLast`. -/
lemma groupAuxCLast_eq {M L K : ℕ} (hK : 2 ≤ K) (C : Fin M → Fin L → Fin (K - 1) → ℝ)
    (i : Fin M) (l : Fin L) :
    groupAuxCLast hK C i l = C i l ⟨K - 2, by omega⟩ := by rfl

/-- Bit-product constraints $c_{i, l, k} = c_{i, l, k-1} (1 - b_{i, l, k+1})$ for all
$i \in \mathrm{Fin}\, M$, $l \in \mathrm{Fin}\, L$, and $k = 1, \dots, K - 1$. -/
def SatisfiesGroupCConstraints {M L K : ℕ} (hK : 2 ≤ K)
    (B : Fin M → Fin L → Fin K → ℝ) (C : Fin M → Fin L → Fin (K - 1) → ℝ) : Prop :=
  ∀ (i : Fin M) (l : Fin L) (k : Fin (K - 1)),
    C i l k = groupAuxCVal hK B C i l ⟨k.1, by omega⟩ * (1 - B i l ⟨k.1 + 1, by omega⟩)

/-- Characterization of `SatisfiesGroupCConstraints`. -/
lemma satisfiesGroupCConstraints_iff {M L K : ℕ} (hK : 2 ≤ K)
    {B : Fin M → Fin L → Fin K → ℝ} {C : Fin M → Fin L → Fin (K - 1) → ℝ} :
    SatisfiesGroupCConstraints hK B C ↔
      ∀ (i : Fin M) (l : Fin L) (k : Fin (K - 1)),
        C i l k = groupAuxCVal hK B C i l ⟨k.1, by omega⟩ * (1 - B i l ⟨k.1 + 1, by omega⟩) := by
  rfl

/-- `groupAuxCLast` is binary whenever `C` is binary. -/
lemma groupAuxCLast_isBit {M L K : ℕ} (hK : 2 ≤ K)
    {C : Fin M → Fin L → Fin (K - 1) → ℝ} (hC : IsBinaryTensor C) (i : Fin M) (l : Fin L) :
    IsBit (groupAuxCLast hK C i l) := by
  rw [groupAuxCLast_eq]
  exact (isBinaryTensor_iff.mp hC) i l ⟨K - 2, by omega⟩

/-- Canonical feasible $C$-tensor $c^*_{i, l, k} = \prod_{j=0}^{k+1} (1 - b_{i, l, j})$. -/
def canonicalGroupC {M L K : ℕ} (hK : 2 ≤ K) (B : Fin M → Fin L → Fin K → ℝ) :
    Fin M → Fin L → Fin (K - 1) → ℝ :=
  fun i l k ↦ ∏ j : Fin (k.1 + 2), (1 - B i l ⟨j.1, by omega⟩)

/-- Evaluation of `canonicalGroupC`. -/
lemma canonicalGroupC_apply {M L K : ℕ} (hK : 2 ≤ K) (B : Fin M → Fin L → Fin K → ℝ)
    (i : Fin M) (l : Fin L) (k : Fin (K - 1)) :
    canonicalGroupC hK B i l k = ∏ j : Fin (k.1 + 2), (1 - B i l ⟨j.1, by omega⟩) := by rfl

/-- Literal RHS of Eq. (15): $\sum_{i=1}^M \left(1 - \prod_{l=1}^L (1 - c_{i, l, K-1})\right)$,
kept for documenting the sign-inversion discrepancy in Section II.C. -/
def literalGroupL0Formula {M L K : ℕ} (hK : 2 ≤ K) (C : Fin M → Fin L → Fin (K - 1) → ℝ) : ℝ :=
  ∑ i : Fin M, (1 - ∏ l : Fin L, (1 - groupAuxCLast hK C i l))

/-- Evaluation of `literalGroupL0Formula`. -/
lemma literalGroupL0Formula_eq {M L K : ℕ} (hK : 2 ≤ K) (C : Fin M → Fin L → Fin (K - 1) → ℝ) :
    literalGroupL0Formula hK C =
      ∑ i : Fin M, (1 - ∏ l : Fin L, (1 - groupAuxCLast hK C i l)) := by rfl

/-- Repaired Eq. (15) formula $\sum_{i=1}^M \left(1 - \prod_{l=1}^L c_{i, l, K-1}\right)$,
which equals $\|l_2(B w)\|_0$ when $C$ satisfies the bit-product constraints. -/
def repairedGroupL0Formula {M L K : ℕ} (hK : 2 ≤ K) (C : Fin M → Fin L → Fin (K - 1) → ℝ) : ℝ :=
  ∑ i : Fin M, (1 - ∏ l : Fin L, groupAuxCLast hK C i l)

/-- Evaluation of `repairedGroupL0Formula`. -/
lemma repairedGroupL0Formula_eq {M L K : ℕ} (hK : 2 ≤ K) (C : Fin M → Fin L → Fin (K - 1) → ℝ) :
    repairedGroupL0Formula hK C =
      ∑ i : Fin M, (1 - ∏ l : Fin L, groupAuxCLast hK C i l) := by rfl

/-- Unified accessor $d_{i, l}$ ($l = 0, \dots, L - 2$) for the repaired group-$\ell_0$ auxiliary
matrix $D \in \{0, 1\}^{M \times (L - 2)}$: $d_{i, 0} = c_{i, 1, K-1}$ and $d_{i, l} = D_{i, l-1}$
for $1 \le l \le L - 2$. -/
def groupAuxDVal {M L K : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (C : Fin M → Fin L → Fin (K - 1) → ℝ) (D : Matrix (Fin M) (Fin (L - 2)) ℝ)
    (i : Fin M) (l : Fin (L - 1)) : ℝ :=
  if hl : l.1 = 0 then groupAuxCLast hK C i ⟨0, by omega⟩ else D i ⟨l.1 - 1, by omega⟩

/-- At $l = 0$, `groupAuxDVal` returns $c_{i, 1, K-1}$. -/
@[simp] lemma groupAuxDVal_zero {M L K : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (C : Fin M → Fin L → Fin (K - 1) → ℝ) (D : Matrix (Fin M) (Fin (L - 2)) ℝ) (i : Fin M) :
    groupAuxDVal hK hL C D i ⟨0, by omega⟩ = groupAuxCLast hK C i ⟨0, by omega⟩ := by
  simp [groupAuxDVal]

/-- At any index with `l.1 = 0`, `groupAuxDVal` returns $c_{i, 1, K-1}$. -/
lemma groupAuxDVal_of_eq_zero {M L K : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (C : Fin M → Fin L → Fin (K - 1) → ℝ) (D : Matrix (Fin M) (Fin (L - 2)) ℝ) (i : Fin M)
    {l : Fin (L - 1)} (hl : l.1 = 0) :
    groupAuxDVal hK hL C D i l = groupAuxCLast hK C i ⟨0, by omega⟩ := by
  simp [groupAuxDVal, hl]

/-- At positive index $l + 1$, `groupAuxDVal` returns $D_{i, l}$. -/
@[simp] lemma groupAuxDVal_succ {M L K : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (C : Fin M → Fin L → Fin (K - 1) → ℝ) (D : Matrix (Fin M) (Fin (L - 2)) ℝ)
    (i : Fin M) (l : Fin (L - 2)) :
    groupAuxDVal hK hL C D i ⟨l.1 + 1, by omega⟩ = D i l := by
  simp [groupAuxDVal]

/-- At any positive index `l.1 ≠ 0`, `groupAuxDVal` returns $D_{i, l - 1}$. -/
lemma groupAuxDVal_of_ne_zero {M L K : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (C : Fin M → Fin L → Fin (K - 1) → ℝ) (D : Matrix (Fin M) (Fin (L - 2)) ℝ) (i : Fin M)
    {l : Fin (L - 1)} (hl : l.1 ≠ 0) :
    groupAuxDVal hK hL C D i l = D i ⟨l.1 - 1, by omega⟩ := by
  simp [groupAuxDVal, hl]

/-- Observation-product constraints $d_{i, l} = d_{i, l-1} c_{i, l+1, K-1}$ for all
$i \in \mathrm{Fin}\, M$ and $l = 1, \dots, L - 2$ (repaired Section II.C). -/
def SatisfiesGroupDConstraints {M L K : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (C : Fin M → Fin L → Fin (K - 1) → ℝ) (D : Matrix (Fin M) (Fin (L - 2)) ℝ) : Prop :=
  ∀ (i : Fin M) (l : Fin (L - 2)),
    D i l = groupAuxDVal hK hL C D i ⟨l.1, by omega⟩ * groupAuxCLast hK C i ⟨l.1 + 1, by omega⟩

/-- Characterization of `SatisfiesGroupDConstraints`. -/
lemma satisfiesGroupDConstraints_iff {M L K : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {C : Fin M → Fin L → Fin (K - 1) → ℝ} {D : Matrix (Fin M) (Fin (L - 2)) ℝ} :
    SatisfiesGroupDConstraints hK hL C D ↔
      ∀ (i : Fin M) (l : Fin (L - 2)),
        D i l = groupAuxDVal hK hL C D i ⟨l.1, by omega⟩ *
          groupAuxCLast hK C i ⟨l.1 + 1, by omega⟩ := by
  rfl

/-- Canonical feasible $D$-matrix $d^*_{i, l} = \prod_{r=0}^{l+1} c_{i, r, K-1}$. -/
def canonicalGroupD {M L K : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (C : Fin M → Fin L → Fin (K - 1) → ℝ) : Matrix (Fin M) (Fin (L - 2)) ℝ :=
  Matrix.of fun i l ↦ ∏ r : Fin (l.1 + 2), groupAuxCLast hK C i ⟨r.1, by omega⟩

/-- Entrywise evaluation of `canonicalGroupD`. -/
lemma canonicalGroupD_apply {M L K : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (C : Fin M → Fin L → Fin (K - 1) → ℝ) (i : Fin M) (l : Fin (L - 2)) :
    canonicalGroupD hK hL C i l =
      ∏ r : Fin (l.1 + 2), groupAuxCLast hK C i ⟨r.1, by omega⟩ := by rfl

/-- Repaired multiple-observation penalized QUBO objective $L_p^{\mathrm{rep}}(B, C, D)$
(repaired Section II.C, Eq. (16)), correcting the sign of $c_{i, l, K-1}$, the $D$-indexing
(`Fin (L - 2)` with quadratic tail `1 - d_{i, L-2} c_{i, L, K-1}`), and summing the $C$-penalties
over all $L$ observations. -/
noncomputable def repairedGroupPenaltyObj {N M L K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (hK : 2 ≤ K) (hL : 2 ≤ L)
    (A : Matrix (Fin N) (Fin M) 𝕜) (X : Matrix (Fin N) (Fin L) 𝕜) (w : Fin K → ℝ)
    (γ₀ lamC lamD : ℝ)
    (B : Fin M → Fin L → Fin K → ℝ) (C : Fin M → Fin L → Fin (K - 1) → ℝ)
    (D : Matrix (Fin M) (Fin (L - 2)) ℝ) : ℝ :=
  (1 / (2 * γ₀)) * ‖X - A * (tensorMulVec B w).map (RCLike.ofReal (K := 𝕜))‖ ^ 2 +
    ∑ i : Fin M,
      (1 - groupAuxDVal hK hL C D i ⟨L - 2, by omega⟩ * groupAuxCLast hK C i ⟨L - 1, by omega⟩ +
        (∑ l : Fin (L - 2),
          lamC * rosenbergPenalty (groupAuxCLast hK C i ⟨l.1 + 1, by omega⟩)
            (groupAuxDVal hK hL C D i ⟨l.1, by omega⟩) (D i l)) +
        ∑ l : Fin L, ∑ k : Fin (K - 1),
          lamD * rosenbergPenalty (1 - B i l ⟨k.1 + 1, by omega⟩)
            (groupAuxCVal hK B C i l ⟨k.1, by omega⟩) (C i l k))

/-- Evaluation of `repairedGroupPenaltyObj`. -/
lemma repairedGroupPenaltyObj_eq {N M L K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (hK : 2 ≤ K) (hL : 2 ≤ L)
    (A : Matrix (Fin N) (Fin M) 𝕜) (X : Matrix (Fin N) (Fin L) 𝕜) (w : Fin K → ℝ)
    (γ₀ lamC lamD : ℝ)
    (B : Fin M → Fin L → Fin K → ℝ) (C : Fin M → Fin L → Fin (K - 1) → ℝ)
    (D : Matrix (Fin M) (Fin (L - 2)) ℝ) :
    repairedGroupPenaltyObj hK hL A X w γ₀ lamC lamD B C D =
      (1 / (2 * γ₀)) * ‖X - A * (tensorMulVec B w).map (RCLike.ofReal (K := 𝕜))‖ ^ 2 +
        ∑ i : Fin M,
          (1 - groupAuxDVal hK hL C D i ⟨L - 2, by omega⟩ *
              groupAuxCLast hK C i ⟨L - 1, by omega⟩ +
            (∑ l : Fin (L - 2),
              lamC * rosenbergPenalty (groupAuxCLast hK C i ⟨l.1 + 1, by omega⟩)
                (groupAuxDVal hK hL C D i ⟨l.1, by omega⟩) (D i l)) +
            ∑ l : Fin L, ∑ k : Fin (K - 1),
              lamD * rosenbergPenalty (1 - B i l ⟨k.1 + 1, by omega⟩)
                (groupAuxCVal hK B C i l ⟨k.1, by omega⟩) (C i l k)) := by rfl

/-- Literal Eq. (16) objective with $D \in \{0, 1\}^{M \times (L - 1)}$ (needed to make
$d_{i, L-1}$ well-typed) and the paper's literal `1 - c_{i, l, K-1}` and `l = 1..L-1` summation,
retained solely to state the counterexample in `MultipleObservations.lean`. -/
noncomputable def literalGroupPenaltyObj {N M L K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (hK : 2 ≤ K) (hL : 2 ≤ L)
    (A : Matrix (Fin N) (Fin M) 𝕜) (X : Matrix (Fin N) (Fin L) 𝕜) (w : Fin K → ℝ)
    (γ₀ lamC lamD : ℝ)
    (B : Fin M → Fin L → Fin K → ℝ) (C : Fin M → Fin L → Fin (K - 1) → ℝ)
    (D : Matrix (Fin M) (Fin (L - 1)) ℝ) : ℝ :=
  (1 / (2 * γ₀)) * ‖X - A * (tensorMulVec B w).map (RCLike.ofReal (K := 𝕜))‖ ^ 2 +
    ∑ i : Fin M,
      (1 - D i ⟨L - 2, by omega⟩ +
        ∑ l : Fin (L - 1),
          (lamC * rosenbergPenalty (1 - groupAuxCLast hK C i ⟨l.1, by omega⟩)
              (if hl : l.1 = 0 then 1 - groupAuxCLast hK C i ⟨0, by omega⟩
               else D i ⟨l.1 - 1, by omega⟩)
              (D i l) +
            ∑ k : Fin (K - 1),
              lamD * rosenbergPenalty (1 - B i ⟨l.1, by omega⟩ ⟨k.1 + 1, by omega⟩)
                (groupAuxCVal hK B C i ⟨l.1, by omega⟩ ⟨k.1, by omega⟩)
                (C i ⟨l.1, by omega⟩ k)))

/-- Evaluation of `literalGroupPenaltyObj`. -/
lemma literalGroupPenaltyObj_eq {N M L K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (hK : 2 ≤ K) (hL : 2 ≤ L)
    (A : Matrix (Fin N) (Fin M) 𝕜) (X : Matrix (Fin N) (Fin L) 𝕜) (w : Fin K → ℝ)
    (γ₀ lamC lamD : ℝ)
    (B : Fin M → Fin L → Fin K → ℝ) (C : Fin M → Fin L → Fin (K - 1) → ℝ)
    (D : Matrix (Fin M) (Fin (L - 1)) ℝ) :
    literalGroupPenaltyObj hK hL A X w γ₀ lamC lamD B C D =
      (1 / (2 * γ₀)) * ‖X - A * (tensorMulVec B w).map (RCLike.ofReal (K := 𝕜))‖ ^ 2 +
        ∑ i : Fin M,
          (1 - D i ⟨L - 2, by omega⟩ +
            ∑ l : Fin (L - 1),
              (lamC * rosenbergPenalty (1 - groupAuxCLast hK C i ⟨l.1, by omega⟩)
                  (if hl : l.1 = 0 then 1 - groupAuxCLast hK C i ⟨0, by omega⟩
                   else D i ⟨l.1 - 1, by omega⟩)
                  (D i l) +
                ∑ k : Fin (K - 1),
                  lamD * rosenbergPenalty (1 - B i ⟨l.1, by omega⟩ ⟨k.1 + 1, by omega⟩)
                    (groupAuxCVal hK B C i ⟨l.1, by omega⟩ ⟨k.1, by omega⟩)
                    (C i ⟨l.1, by omega⟩ k))) := by rfl

end MultipleObservationDefs

/-! ### 5. DOA steering matrix and quantization perturbation definitions (Eqs. (17)–(19)) -/

section DoaAndPerturbationDefs

/-- DOA steering-vector entry $a_{n m} = \exp(2 \pi i \frac{n d}{\lambda} \sin \phi_m)$
(Section III.A, Eq. (17)). -/
noncomputable def doaSteeringEntry (d lam : ℝ) (n : ℕ) (φ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (d : ℂ) / (lam : ℂ)) * (Real.sin φ : ℂ))

/-- Evaluation of `doaSteeringEntry`. -/
lemma doaSteeringEntry_eq (d lam : ℝ) (n : ℕ) (φ : ℝ) :
    doaSteeringEntry d lam n φ =
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (d : ℂ) / (lam : ℂ)) *
        (Real.sin φ : ℂ)) := by rfl

/-- Nonuniform azimuth angle grid $\phi_m = \arcsin(2 m / M - 1)$ for $m = 0, \dots, M - 1$
(Section III.A, above Eq. (18)). -/
noncomputable def nonuniformAzimuth (M m : ℕ) : ℝ :=
  Real.arcsin (2 * (m : ℝ) / (M : ℝ) - 1)

/-- Evaluation of `nonuniformAzimuth`. -/
lemma nonuniformAzimuth_eq (M m : ℕ) :
    nonuniformAzimuth M m = Real.arcsin (2 * (m : ℝ) / (M : ℝ) - 1) := by rfl

/-- Signed DFT entry $a_{n m} = (-1)^n \exp(2 n \pi i m / M)$ (Section III.A, Eq. (18)). -/
noncomputable def signedDftEntry (M n m : ℕ) : ℂ :=
  ((-1 : ℂ) ^ n) * Complex.exp (2 * (n : ℂ) * Real.pi * Complex.I * ((m : ℂ) / (M : ℂ)))

/-- Evaluation of `signedDftEntry`. -/
lemma signedDftEntry_eq (M n m : ℕ) :
    signedDftEntry M n m =
      ((-1 : ℂ) ^ n) * Complex.exp (2 * (n : ℂ) * Real.pi * Complex.I *
        ((m : ℂ) / (M : ℂ))) := by rfl

/-- Loss perturbation $\delta = L_0(s) - L_0(z)$ (Section IV.A, above Eq. (19)). -/
noncomputable def lossDelta {N M : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin M) 𝕜) (x : Fin N → 𝕜) (γ₀ : ℝ) (z s : Fin M → 𝕜) : ℝ :=
  l0RegObj A x γ₀ s - l0RegObj A x γ₀ z

/-- Evaluation of `lossDelta`. -/
lemma lossDelta_eq {N M : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin M) 𝕜) (x : Fin N → 𝕜) (γ₀ : ℝ) (z s : Fin M → 𝕜) :
    lossDelta A x γ₀ z s = l0RegObj A x γ₀ s - l0RegObj A x γ₀ z := by rfl

end DoaAndPerturbationDefs

end Papers.arxiv_2202_00452
