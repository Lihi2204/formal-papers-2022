module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongdong Liu, Ting Hu, and Xifu Liu,
   "Restarted Nonnegativity Preserving Tensor Splitting Methods via Relaxed Anderson
   Acceleration for Solving Multi-linear Systems", arXiv:2211.10857v2,
   https://arxiv.org/abs/2211.10857v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Surface.ZariskiDecomposition
public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic
public import PaperLib.LinearAlgebra.NonnegativeTensor.Primitivity
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tensor Splittings and Nonnegativity-Preserving Fixed-Point Iteration

Basic tensor operations, $\mathcal{Z}$-tensors, $\mathcal{M}$-tensors, strong $\mathcal{M}$-tensors,
left-nonsingular tensors, regular and weak regular tensor splittings, and positivity and
monotonicity of the tensor splitting iteration map $g_{\mathcal{E}}$ from Sections 1, 2, and 4 of
*Restarted Nonnegativity Preserving Tensor Splitting Methods via Relaxed Anderson Acceleration
for Solving Multilinear Systems* (`arXiv:2211.10857`).

## Main declarations

- `majorizationMatrix`, `mode1Mul`, `rpowVec`: majorization matrix $M(\mathcal{A})$, mode-$1$
  matrix–tensor product $A\mathcal{B}$, and componentwise real power $\mathbf{y}^{[p]}$.
- `IsZTensor`, `IsMTensor`, `IsStrongMTensor`: $\mathcal{Z}$-tensors, $\mathcal{M}$-tensors, and
  strong $\mathcal{M}$-tensors on `Hypermatrix r (Fin n) ℝ`.
- `IsLeftNonsingular`, `IsTensorSplitting`, `IsRegularSplitting`, `IsWeakRegularSplitting`,
  `IsConvergentSplitting`: left-nonsingular tensors and tensor splittings (Definition 2.1).
- `tsmStep`, `tsmResidual`, `tsmStep_eq_self_iff_contract_eq`: tensor splitting iteration map
  $g_{\mathcal{E}}(\mathbf{x}) = (M(\mathcal{E})^{-1}\mathcal{F}\mathbf{x}^{l-1} +
  M(\mathcal{E})^{-1}\mathbf{b})^{[\frac{1}{l-1}]}$, residual $f_{\mathcal{E}}(\mathbf{x}) =
  g_{\mathcal{E}}(\mathbf{x}) - \mathbf{x}$, and fixed-point equivalence
  ((1.1)–(1.4)).
- `tsmStep_mem_posOrthant`, `tsmStep_monotoneOn_nonnegOrthant`: strict positivity and monotonicity
  of $g_{\mathcal{E}}$ on $\mathbb{R}_+^n$ (Lemma 4.1).

## Source correspondence

- Equations (1.1)–(1.4) (`anderson.tex`, Section 1):
  `majorizationMatrix`, `rpowVec`, `tsmStep`, `tsmStep_eq_self_iff_contract_eq`.
- Section 2 definitions & Definition 2.1 (`anderson.tex`, Section 2, lines 203–212):
  `IsZTensor`, `IsMTensor`, `IsStrongMTensor`, `mode1Mul`, `IsLeftNonsingular`,
  `IsTensorSplitting`, `IsRegularSplitting`, `IsWeakRegularSplitting`, `IsConvergentSplitting`.
- Lemma 4.1 (`anderson.tex`, Section 4, lines 314–320):
  `tsmStep_mem_posOrthant`, `tsmStep_monotoneOn_nonnegOrthant`.
-/

public section

namespace Papers.arxiv_2211_10857

open scoped BigOperators Matrix
open Hypermatrix

/-! ### 1. Mode-1 matrix–tensor product and componentwise powers -/

section BasicOperations

/-- Mode-$1$ matrix–tensor product $(M \mathcal{B})_{j i_2 \cdots i_{k+1}} =
\sum_{j_2} M_{j, j_2} b_{j_2 i_2 \cdots i_{k+1}}$ for $M \in \mathbb{R}^{n \times n}$ and
$\mathcal{B} \in \mathbb{R}^{[k+1, n]}$. -/
@[expose, nolint defsWithUnderscore]
def mode1Mul {k n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Hypermatrix (k + 1) (Fin n) ℝ) : Hypermatrix (k + 1) (Fin n) ℝ :=
  fun idx ↦ ∑ j₂ : Fin n, M (idx 0) j₂ * B (Fin.cons j₂ (Fin.tail idx))

/-- Definitional unfolding of `mode1Mul`. -/
lemma mode1Mul_def {k n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Hypermatrix (k + 1) (Fin n) ℝ) :
    mode1Mul M B = fun idx ↦ ∑ j₂ : Fin n, M (idx 0) j₂ * B (Fin.cons j₂ (Fin.tail idx)) := by
  rfl

/-- Entrywise evaluation of `mode1Mul` on a `Fin.cons` multi-index. -/
@[simp, grind =]
lemma mode1Mul_apply_cons {k n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Hypermatrix (k + 1) (Fin n) ℝ) (i : Fin n) (t : Fin k → Fin n) :
    mode1Mul M B (Fin.cons i t) = ∑ j₂ : Fin n, M i j₂ * B (Fin.cons j₂ t) := by
  rfl

/-- Associativity of `mode1Mul` with matrix multiplication: `(M₁ * M₂) ℬ = M₁ (M₂ ℬ)`. -/
theorem mode1Mul_mul {k n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ)
    (B : Hypermatrix (k + 1) (Fin n) ℝ) :
    mode1Mul (M₁ * M₂) B = mode1Mul M₁ (mode1Mul M₂ B) := by
  ext idx
  simp only [mode1Mul_def, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Fin.cons_zero, Fin.tail_cons, mul_assoc]

/-- Left identity for `mode1Mul`: `1 ℬ = ℬ`. -/
@[simp]
theorem one_mode1Mul {k n : ℕ} (B : Hypermatrix (k + 1) (Fin n) ℝ) :
    mode1Mul (1 : Matrix (Fin n) (Fin n) ℝ) B = B := by
  ext idx
  simp [mode1Mul_def, Matrix.one_apply, Fin.cons_self_tail]

/-- Compatibility of `mode1Mul` with `(k)`-fold vector contraction:
`(M ℬ) x^k = M *ᵥ (ℬ x^k)`. -/
theorem contract_mode1Mul {k n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Hypermatrix (k + 1) (Fin n) ℝ) (x : Fin n → ℝ) :
    contract (mode1Mul M B) x = M *ᵥ contract B x := by
  ext i
  simp only [contract_apply_succ, mode1Mul_apply_cons, Matrix.mulVec, dotProduct, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Contracting `M ℐ_{k+1}` with `x` equals `M *ᵥ x^{[k]}`. -/
theorem contract_mode1Mul_unitTensor {k n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    contract (mode1Mul M (unitTensor (k + 1) (Fin n))) x = M *ᵥ powVec k x := by
  rw [contract_mode1Mul]
  congr 1
  ext i
  rw [contract_unitTensor_apply (Nat.succ_pos k), Nat.succ_sub_one, powVec_apply]

/-- Majorization matrix of `M ℐ_{m+2}` is `M`. -/
@[simp]
theorem majorizationMatrix_mode1Mul_unitTensor {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    majorizationMatrix (mode1Mul M (unitTensor (m + 2) (Fin n))) = M := by
  ext i₁ i₂
  simp only [majorizationMatrix_succ_apply, mode1Mul_apply_cons,
    unitTensor_apply_of_pos (Nat.succ_pos _)]
  rw [Finset.sum_eq_single i₂]
  · have hall : ∀ j : Fin (m + 2),
        (Fin.cons i₂ (fun _ : Fin (m + 1) ↦ i₂) : Fin (m + 2) → Fin n) j =
          (Fin.cons i₂ (fun _ : Fin (m + 1) ↦ i₂) : Fin (m + 2) → Fin n)
            ⟨0, Nat.succ_pos _⟩ :=
      fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
    simp [hall]
  · intro j _ hji
    have hnot : ¬ ∀ s : Fin (m + 2),
        (Fin.cons j (fun _ : Fin (m + 1) ↦ i₂) : Fin (m + 2) → Fin n) s =
          (Fin.cons j (fun _ : Fin (m + 1) ↦ i₂) : Fin (m + 2) → Fin n)
            ⟨0, Nat.succ_pos _⟩ := by
      intro hall
      have h1 := hall ⟨1, by omega⟩
      simp at h1
      exact hji h1.symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
  · intro hi₂
    exact absurd (Finset.mem_univ i₂) hi₂

/-- Entrywise nonnegativity of `mode1Mul M B` when `M ≥ 0` and `B ≥ 0`. -/
theorem isNonneg_mode1Mul {k n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {B : Hypermatrix (k + 1) (Fin n) ℝ} (hB : B.IsNonneg) :
    (mode1Mul M B).IsNonneg := fun _ ↦
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM _ j) (hB _)

/-- Componentwise real power $\mathbf{y}^{[p]} = (y_1^p, \dots, y_n^p)^T$ for $y \in \mathbb{R}^n$
and $p \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rpowVec {n : ℕ} (p : ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (y i) ^ p

/-- Definitional unfolding of `rpowVec`. -/
lemma rpowVec_def {n : ℕ} (p : ℝ) (y : Fin n → ℝ) :
    rpowVec p y = fun i ↦ (y i) ^ p := by
  rfl

/-- Coordinate evaluation of `rpowVec`. -/
@[simp, grind =]
lemma rpowVec_apply {n : ℕ} (p : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    rpowVec p y i = (y i) ^ p := by
  rfl

/-- Raising `rpowVec (1 / (k : ℝ)) y` entrywise to the `k`-th natural power recovers `y` when
`y ≥ 0` and `1 ≤ k`. -/
theorem powVec_rpowVec_inv {k n : ℕ} (hk : 1 ≤ k) {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i) :
    powVec k (rpowVec ((1 : ℝ) / (k : ℝ)) y) = y := by
  ext i
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [powVec_apply, rpowVec_apply, ← Real.rpow_natCast, ← Real.rpow_mul (hy i),
    one_div_mul_cancel hk_ne, Real.rpow_one]

/-- Extracting the `(1 / (k : ℝ))`-th root of `powVec k x` recovers `x` when `x ≥ 0` and
`1 ≤ k`. -/
theorem rpowVec_inv_powVec {k n : ℕ} (hk : 1 ≤ k) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    rpowVec ((1 : ℝ) / (k : ℝ)) (powVec k x) = x := by
  ext i
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [rpowVec_apply, powVec_apply, ← Real.rpow_natCast, ← Real.rpow_mul (hx i),
    mul_one_div_cancel hk_ne, Real.rpow_one]

end BasicOperations

/-! ### 2. Z-tensors, M-tensors, strong M-tensors, and tensor splittings -/

section MTensorsAndSplittings

/-- An order-`r` real hypermatrix $\mathcal{A}$ is a **$\mathcal{Z}$-tensor** if all its
off-diagonal entries are nonpositive: $a_{i_1 \cdots i_r} \le 0$ whenever not all indices are
equal. -/
@[expose, nolint defsWithUnderscore]
def IsZTensor {r n : ℕ} (A : Hypermatrix r (Fin n) ℝ) : Prop :=
  ∀ m : Fin r → Fin n, (∃ j k : Fin r, m j ≠ m k) → A m ≤ 0

/-- Characterization of `IsZTensor`. -/
@[simp, grind =]
lemma isZTensor_iff {r n : ℕ} {A : Hypermatrix r (Fin n) ℝ} :
    IsZTensor A ↔ ∀ m : Fin r → Fin n, (∃ j k : Fin r, m j ≠ m k) → A m ≤ 0 :=
  Iff.rfl

/-- The majorization matrix of a $\mathcal{Z}$-tensor is a $\mathcal{Z}$-matrix. -/
theorem IsZTensor.isZMatrix_majorizationMatrix {m n : ℕ} {A : Hypermatrix (m + 2) (Fin n) ℝ}
    (hA : IsZTensor A) : (majorizationMatrix A).IsZMatrix :=
  Matrix.isZMatrix_iff.mpr fun i j hij ↦ by
    rw [majorizationMatrix_succ_apply]
    exact hA (Fin.cons i (fun _ : Fin (m + 1) ↦ j)) ⟨0, ⟨1, by omega⟩, by simpa using hij⟩

/-- An order-`r` real hypermatrix $\mathcal{A}$ is an **$\mathcal{M}$-tensor** if it is a
$\mathcal{Z}$-tensor and $\mathcal{A} = \eta \mathcal{I}_r - \mathcal{B}$ for some nonnegative
hypermatrix $\mathcal{B}$ and $\eta > 0$ with $\eta \ge \rho(\mathcal{B})$. -/
@[expose, nolint defsWithUnderscore]
def IsMTensor {r n : ℕ} (A : Hypermatrix r (Fin n) ℝ) : Prop :=
  IsZTensor A ∧
    ∃ (B : Hypermatrix r (Fin n) ℝ) (η : ℝ),
      B.IsNonneg ∧ 0 < η ∧ B.spectralRadius ≤ η ∧ A = η • unitTensor r (Fin n) - B

/-- Characterization of `IsMTensor`. -/
@[simp, grind =]
lemma isMTensor_iff {r n : ℕ} {A : Hypermatrix r (Fin n) ℝ} :
    IsMTensor A ↔
      IsZTensor A ∧
        ∃ (B : Hypermatrix r (Fin n) ℝ) (η : ℝ),
          B.IsNonneg ∧ 0 < η ∧ B.spectralRadius ≤ η ∧ A = η • unitTensor r (Fin n) - B :=
  Iff.rfl

/-- An order-`r` real hypermatrix $\mathcal{A}$ is a **strong $\mathcal{M}$-tensor** if it is a
$\mathcal{Z}$-tensor and $\mathcal{A} = \eta \mathcal{I}_r - \mathcal{B}$ for some nonnegative
hypermatrix $\mathcal{B}$ and $\eta > 0$ with $\eta > \rho(\mathcal{B})$. -/
@[expose, nolint defsWithUnderscore]
def IsStrongMTensor {r n : ℕ} (A : Hypermatrix r (Fin n) ℝ) : Prop :=
  IsZTensor A ∧
    ∃ (B : Hypermatrix r (Fin n) ℝ) (η : ℝ),
      B.IsNonneg ∧ 0 < η ∧ B.spectralRadius < η ∧ A = η • unitTensor r (Fin n) - B

/-- Characterization of `IsStrongMTensor`. -/
@[simp, grind =]
lemma isStrongMTensor_iff {r n : ℕ} {A : Hypermatrix r (Fin n) ℝ} :
    IsStrongMTensor A ↔
      IsZTensor A ∧
        ∃ (B : Hypermatrix r (Fin n) ℝ) (η : ℝ),
          B.IsNonneg ∧ 0 < η ∧ B.spectralRadius < η ∧ A = η • unitTensor r (Fin n) - B :=
  Iff.rfl

/-- Every strong $\mathcal{M}$-tensor is an $\mathcal{M}$-tensor. -/
theorem IsStrongMTensor.isMTensor {r n : ℕ} {A : Hypermatrix r (Fin n) ℝ}
    (hA : IsStrongMTensor A) : IsMTensor A :=
  let ⟨hZ, B, η, hB, hη, hρ, hEq⟩ := hA
  ⟨hZ, B, η, hB, hη, hρ.le, hEq⟩

/-- An order-$(m + 2)$ tensor $\mathcal{E}$ is **left-nonsingular** if
$\mathcal{E} = M(\mathcal{E}) \mathcal{I}_{m+2}$ and $M(\mathcal{E})$ is nonsingular. -/
@[expose, nolint defsWithUnderscore]
def IsLeftNonsingular {m n : ℕ} (E : Hypermatrix (m + 2) (Fin n) ℝ) : Prop :=
  E = mode1Mul (majorizationMatrix E) (unitTensor (m + 2) (Fin n)) ∧
    IsUnit (majorizationMatrix E)

/-- Characterization of `IsLeftNonsingular`. -/
@[simp, grind =]
lemma isLeftNonsingular_iff {m n : ℕ} {E : Hypermatrix (m + 2) (Fin n) ℝ} :
    IsLeftNonsingular E ↔
      E = mode1Mul (majorizationMatrix E) (unitTensor (m + 2) (Fin n)) ∧
        IsUnit (majorizationMatrix E) :=
  Iff.rfl

/-- Left-nonsingularity of `M ℐ_{m+2}` whenever `M` is nonsingular (`IsUnit M`). -/
theorem isLeftNonsingular_mode1Mul_unitTensor {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M) : IsLeftNonsingular (mode1Mul M (unitTensor (m + 2) (Fin n))) := by
  refine ⟨?_, ?_⟩ <;> simp [hM]

/-- Definition 2.1 (1): $\mathcal{A} = \mathcal{E} - \mathcal{F}$ is a
**splitting** of $\mathcal{A}$ if $\mathcal{E}$ is left-nonsingular. -/
@[expose, nolint defsWithUnderscore]
def IsTensorSplitting {m n : ℕ} (A E F : Hypermatrix (m + 2) (Fin n) ℝ) : Prop :=
  A = E - F ∧ IsLeftNonsingular E

/-- Characterization of `IsTensorSplitting`. -/
@[simp, grind =]
lemma isTensorSplitting_iff {m n : ℕ} {A E F : Hypermatrix (m + 2) (Fin n) ℝ} :
    IsTensorSplitting A E F ↔ A = E - F ∧ IsLeftNonsingular E :=
  Iff.rfl

/-- Definition 2.1 (2): $\mathcal{A} = \mathcal{E} - \mathcal{F}$ is a
**regular splitting** of $\mathcal{A}$ if $\mathcal{E}$ is left-nonsingular,
$M(\mathcal{E})^{-1} \ge 0$ entrywise, and $\mathcal{F} \ge 0$ entrywise. -/
@[expose, nolint defsWithUnderscore]
def IsRegularSplitting {m n : ℕ} (A E F : Hypermatrix (m + 2) (Fin n) ℝ) : Prop :=
  IsTensorSplitting A E F ∧
    (∀ i j : Fin n, 0 ≤ (majorizationMatrix E)⁻¹ i j) ∧ F.IsNonneg

/-- Characterization of `IsRegularSplitting`. -/
@[simp, grind =]
lemma isRegularSplitting_iff {m n : ℕ} {A E F : Hypermatrix (m + 2) (Fin n) ℝ} :
    IsRegularSplitting A E F ↔
      IsTensorSplitting A E F ∧
        (∀ i j : Fin n, 0 ≤ (majorizationMatrix E)⁻¹ i j) ∧ F.IsNonneg :=
  Iff.rfl

/-- Definition 2.1 (3): $\mathcal{A} = \mathcal{E} - \mathcal{F}$ is a
**weak regular splitting** of $\mathcal{A}$ if $\mathcal{E}$ is left-nonsingular,
$M(\mathcal{E})^{-1} \ge 0$ entrywise, and $M(\mathcal{E})^{-1} \mathcal{F} \ge 0$ entrywise. -/
@[expose, nolint defsWithUnderscore]
def IsWeakRegularSplitting {m n : ℕ} (A E F : Hypermatrix (m + 2) (Fin n) ℝ) : Prop :=
  IsTensorSplitting A E F ∧
    (∀ i j : Fin n, 0 ≤ (majorizationMatrix E)⁻¹ i j) ∧
    (mode1Mul (majorizationMatrix E)⁻¹ F).IsNonneg

/-- Characterization of `IsWeakRegularSplitting`. -/
@[simp, grind =]
lemma isWeakRegularSplitting_iff {m n : ℕ} {A E F : Hypermatrix (m + 2) (Fin n) ℝ} :
    IsWeakRegularSplitting A E F ↔
      IsTensorSplitting A E F ∧
        (∀ i j : Fin n, 0 ≤ (majorizationMatrix E)⁻¹ i j) ∧
        (mode1Mul (majorizationMatrix E)⁻¹ F).IsNonneg :=
  Iff.rfl

/-- Every regular splitting is a weak regular splitting. -/
theorem IsRegularSplitting.isWeakRegularSplitting {m n : ℕ}
    {A E F : Hypermatrix (m + 2) (Fin n) ℝ} (h : IsRegularSplitting A E F) :
    IsWeakRegularSplitting A E F :=
  ⟨h.1, h.2.1, isNonneg_mode1Mul h.2.1 h.2.2⟩

/-- Definition 2.1 (4): $\mathcal{A} = \mathcal{E} - \mathcal{F}$ is a
**convergent splitting** if $\mathcal{E}$ is left-nonsingular and
$\rho(M(\mathcal{E})^{-1}\mathcal{F}) < 1$. -/
@[expose, nolint defsWithUnderscore]
def IsConvergentSplitting {m n : ℕ} (A E F : Hypermatrix (m + 2) (Fin n) ℝ) : Prop :=
  IsTensorSplitting A E F ∧ (mode1Mul (majorizationMatrix E)⁻¹ F).spectralRadius < 1

/-- Characterization of `IsConvergentSplitting`. -/
@[simp, grind =]
lemma isConvergentSplitting_iff {m n : ℕ} {A E F : Hypermatrix (m + 2) (Fin n) ℝ} :
    IsConvergentSplitting A E F ↔
      IsTensorSplitting A E F ∧ (mode1Mul (majorizationMatrix E)⁻¹ F).spectralRadius < 1 :=
  Iff.rfl

end MTensorsAndSplittings

/-! ### 3. Tensor splitting iteration map and Lemma 4.1 -/

section SplittingIteration

/-- The tensor splitting iteration function ((1.4))
$$g_{\mathcal{E}}(\mathbf{x}) = \left( M(\mathcal{E})^{-1}\mathcal{F}\mathbf{x}^{m+1} +
M(\mathcal{E})^{-1}\mathbf{b} \right)^{[\frac{1}{m+1}]}$$
associated to a splitting $\mathcal{A} = \mathcal{E} - \mathcal{F}$ of an order-$(m + 2)$ tensor. -/
@[expose, nolint defsWithUnderscore]
noncomputable def tsmStep {m n : ℕ} (E F : Hypermatrix (m + 2) (Fin n) ℝ)
    (b x : Fin n → ℝ) : Fin n → ℝ :=
  rpowVec ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
    (contract (mode1Mul (majorizationMatrix E)⁻¹ F) x + (majorizationMatrix E)⁻¹ *ᵥ b)

/-- Definitional unfolding of `tsmStep`. -/
lemma tsmStep_def {m n : ℕ} (E F : Hypermatrix (m + 2) (Fin n) ℝ) (b x : Fin n → ℝ) :
    tsmStep E F b x =
      rpowVec ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
        (contract (mode1Mul (majorizationMatrix E)⁻¹ F) x + (majorizationMatrix E)⁻¹ *ᵥ b) := by
  rfl

/-- Fixed-point residual $f_{\mathcal{E}}(\mathbf{x}) = g_{\mathcal{E}}(\mathbf{x}) - \mathbf{x}$
of the tensor splitting map (Section 3). -/
@[expose, nolint defsWithUnderscore]
noncomputable def tsmResidual {m n : ℕ} (E F : Hypermatrix (m + 2) (Fin n) ℝ)
    (b x : Fin n → ℝ) : Fin n → ℝ :=
  tsmStep E F b x - x

/-- Definitional unfolding of `tsmResidual`. -/
lemma tsmResidual_def {m n : ℕ} (E F : Hypermatrix (m + 2) (Fin n) ℝ) (b x : Fin n → ℝ) :
    tsmResidual E F b x = tsmStep E F b x - x := by
  rfl

/-- Coordinate evaluation of `tsmResidual`. -/
@[simp, grind =]
lemma tsmResidual_apply {m n : ℕ} (E F : Hypermatrix (m + 2) (Fin n) ℝ) (b x : Fin n → ℝ)
    (i : Fin n) :
    tsmResidual E F b x i = tsmStep E F b x i - x i := by
  rfl

/-- For any weak regular splitting $\mathcal{A} = \mathcal{E} - \mathcal{F}$, nonnegative right-hand
side $\mathbf{b} \ge 0$, and nonnegative vector $\mathbf{x} \ge 0$, the inner argument of
$g_{\mathcal{E}}(\mathbf{x})$ is componentwise nonnegative. -/
lemma tsmStep_inner_nonneg {m n : ℕ} {A E F : Hypermatrix (m + 2) (Fin n) ℝ}
    (hsplit : IsWeakRegularSplitting A E F) {b : Fin n → ℝ} (hb : b ∈ nonnegOrthant (Fin n))
    {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant (Fin n)) (i : Fin n) :
    0 ≤ (contract (mode1Mul (majorizationMatrix E)⁻¹ F) x + (majorizationMatrix E)⁻¹ *ᵥ b) i := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  refine add_nonneg (contract_nonneg hsplit.2.2 hx i) ?_
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hsplit.2.1 i j) (hb j)

/-- Fixed points of $g_{\mathcal{E}}$ in $\mathbb{R}_+^n$ coincide with nonnegative solutions of
the multilinear system $\mathcal{A}\mathbf{x}^{m+1} = \mathbf{b}$. -/
theorem tsmStep_eq_self_iff_contract_eq {m n : ℕ} {A E F : Hypermatrix (m + 2) (Fin n) ℝ}
    (hsplit : IsWeakRegularSplitting A E F) {b : Fin n → ℝ} (hb : b ∈ nonnegOrthant (Fin n))
    {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant (Fin n)) :
    tsmStep E F b x = x ↔ contract A x = b := by
  have hunit : IsUnit (majorizationMatrix E) := hsplit.1.2.2
  have hME_eq : E = mode1Mul (majorizationMatrix E) (unitTensor (m + 2) (Fin n)) := hsplit.1.2.1
  have hA_eq : A = E - F := hsplit.1.1
  have hEx : contract E x = majorizationMatrix E *ᵥ powVec (m + 1) x := by
    calc contract E x = contract (mode1Mul (majorizationMatrix E) (unitTensor (m + 2) (Fin n))) x :=
          congrFun (congrArg contract hME_eq) x
      _ = majorizationMatrix E *ᵥ powVec (m + 1) x := contract_mode1Mul_unitTensor _ x
  set w : Fin n → ℝ :=
    contract (mode1Mul (majorizationMatrix E)⁻¹ F) x + (majorizationMatrix E)⁻¹ *ᵥ b
  have hw_nn : ∀ i, 0 ≤ w i := tsmStep_inner_nonneg hsplit hb hx
  have hw_eq : w = (majorizationMatrix E)⁻¹ *ᵥ (contract F x + b) := by
    simp only [w, contract_mode1Mul, Matrix.mulVec_add]
  constructor
  · intro hfix
    have hpow : powVec (m + 1) x = w := by
      calc powVec (m + 1) x = powVec (m + 1) (tsmStep E F b x) := by rw [hfix]
        _ = w := powVec_rpowVec_inv (Nat.succ_pos m) hw_nn
    rw [hw_eq] at hpow
    have hmul : majorizationMatrix E *ᵥ powVec (m + 1) x = contract F x + b := by
      calc majorizationMatrix E *ᵥ powVec (m + 1) x
          = majorizationMatrix E *ᵥ ((majorizationMatrix E)⁻¹ *ᵥ (contract F x + b)) := by
            rw [hpow]
        _ = (majorizationMatrix E * (majorizationMatrix E)⁻¹) *ᵥ (contract F x + b) := by
            rw [Matrix.mulVec_mulVec]
        _ = contract F x + b := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
              Matrix.one_mulVec]
    rw [hA_eq, contract_sub, hEx, hmul]
    exact add_sub_cancel_left _ _
  · intro hsol
    have hmul : majorizationMatrix E *ᵥ powVec (m + 1) x = contract F x + b := by
      rw [← hEx, ← hsol, hA_eq, contract_sub]
      exact (add_sub_cancel _ _).symm
    have hw_pow : w = powVec (m + 1) x := by
      rw [hw_eq, ← hmul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
    rw [tsmStep_def]
    change rpowVec ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) w = x
    rw [hw_pow]
    exact rpowVec_inv_powVec (Nat.succ_pos m) hx

/-- If $M \in \mathbb{R}^{n \times n}$ is nonsingular with $M \ge 0$ entrywise and
$\mathbf{b} \in \mathbb{R}_{++}^n$, then $M *ᵥ \mathbf{b} \in \mathbb{R}_{++}^n$. -/
theorem mulVec_mem_posOrthant_of_isUnit_of_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hunit : IsUnit M) (hM_nn : ∀ i j : Fin n, 0 ≤ M i j)
    {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n)) :
    M *ᵥ b ∈ posOrthant (Fin n) := by
  intro i
  have hrow_ne : ∃ j : Fin n, M i j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hdet0 : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ hall j
    exact ((Matrix.isUnit_iff_isUnit_det M).mp hunit).ne_zero hdet0
  obtain ⟨j₀, hj₀⟩ := hrow_ne
  have hj₀_pos : 0 < M i j₀ := lt_of_le_of_ne (hM_nn i j₀) (Ne.symm hj₀)
  refine lt_of_lt_of_le (mul_pos hj₀_pos (hb j₀)) ?_
  exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hM_nn i j) (hb j).le) (Finset.mem_univ j₀)

/-- **Lemma 4.1 (1)**: For any weak regular splitting $\mathcal{A} = \mathcal{E} -
\mathcal{F}$ and $\mathbf{b} \in \mathbb{R}_{++}^n$, $g_{\mathcal{E}}(\mathbf{x}) \in
\mathbb{R}_{++}^n$ for every $\mathbf{x} \in \mathbb{R}_+^n$. -/
theorem tsmStep_mem_posOrthant {m n : ℕ} {A E F : Hypermatrix (m + 2) (Fin n) ℝ}
    (hsplit : IsWeakRegularSplitting A E F) {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n))
    {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant (Fin n)) :
    tsmStep E F b x ∈ posOrthant (Fin n) := by
  intro i
  have hinv_unit : IsUnit (majorizationMatrix E)⁻¹ :=
    (Matrix.isUnit_nonsing_inv_iff).mpr hsplit.1.2.2
  have hMb_pos : 0 < ((majorizationMatrix E)⁻¹ *ᵥ b) i :=
    mulVec_mem_posOrthant_of_isUnit_of_nonneg hinv_unit hsplit.2.1 hb i
  have hFx_nn : 0 ≤ contract (mode1Mul (majorizationMatrix E)⁻¹ F) x i :=
    contract_nonneg hsplit.2.2 hx i
  rw [tsmStep_def, rpowVec_apply]
  exact Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos hFx_nn hMb_pos) _

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- **Lemma 4.1 (2)**: For any weak regular splitting $\mathcal{A} = \mathcal{E} -
\mathcal{F}$ and $\mathbf{b} \in \mathbb{R}_{++}^n$, $g_{\mathcal{E}}$ is monotone increasing on
$\mathbb{R}_+^n$: if $0 \le \mathbf{x} \le \mathbf{y}$ componentwise, then
$g_{\mathcal{E}}(\mathbf{x}) \le g_{\mathcal{E}}(\mathbf{y})$ componentwise. -/
theorem tsmStep_monotoneOn_nonnegOrthant {m n : ℕ} {A E F : Hypermatrix (m + 2) (Fin n) ℝ}
    (hsplit : IsWeakRegularSplitting A E F) {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n))
    {x y : Fin n → ℝ} (hx : x ∈ nonnegOrthant (Fin n)) (hxy : ∀ i, x i ≤ y i) (i : Fin n) :
    tsmStep E F b x i ≤ tsmStep E F b y i := by
  have hb_nn : b ∈ nonnegOrthant (Fin n) := fun j ↦ (hb j).le
  have hw_nn : 0 ≤ (contract (mode1Mul (majorizationMatrix E)⁻¹ F) x +
      (majorizationMatrix E)⁻¹ *ᵥ b) i := tsmStep_inner_nonneg hsplit hb_nn hx i
  have hcontract_le :
      contract (mode1Mul (majorizationMatrix E)⁻¹ F) x i ≤
        contract (mode1Mul (majorizationMatrix E)⁻¹ F) y i := by
    simp only [contract_apply_succ]
    refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (hsplit.2.2 _)
    exact prod_le_prod_of_nonneg Finset.univ (fun j _ ↦ hx (t j)) (fun j _ ↦ hxy (t j))
  have hinner_le :
      (contract (mode1Mul (majorizationMatrix E)⁻¹ F) x + (majorizationMatrix E)⁻¹ *ᵥ b) i ≤
        (contract (mode1Mul (majorizationMatrix E)⁻¹ F) y + (majorizationMatrix E)⁻¹ *ᵥ b) i := by
    simp only [Pi.add_apply]
    exact add_le_add_left hcontract_le _
  rw [tsmStep_def, tsmStep_def, rpowVec_apply, rpowVec_apply]
  exact Real.rpow_le_rpow hw_nn hinner_le (by positivity)

end SplittingIteration

end Papers.arxiv_2211_10857
