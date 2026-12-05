module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chun-Hua Guo, Wen-Wei Lin, Ching-Sung Liu,
"A new modified Newton iteration for computing nonnegative Z-eigenpairs of nonnegative tensors",
arXiv:2207.07772 (v1), https://arxiv.org/abs/2207.07772v1. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.StructuredTensor.Eigenvalue
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Nonnegative Z-Eigenpairs, Bordered Contraction Jacobians, and Simplex Projection

Core definitions, calculus identities, componentwise ratio bounds, and positive-part simplex
projection properties for computing nonnegative `Z`-eigenpairs of nonnegative real cubic tensors
(`arXiv:2207.07772v1`).

## Main declarations

* `Papers.arxiv_2207_07772.CubicTensor.IsNonneg`,
  `Papers.arxiv_2207_07772.CubicTensor.IsIrreducible`,
  `Papers.arxiv_2207_07772.CubicTensor.onesVec`, `Papers.arxiv_2207_07772.CubicTensor.l1Norm`,
  `Papers.arxiv_2207_07772.CubicTensor.l2Norm`,
  `Papers.arxiv_2207_07772.CubicTensor.pairL1Norm`: nonnegative and Chang–Pearson–Zhang
  irreducible tensors, the all-ones vector, `ℓ₁` and `ℓ₂` vector norms, and the `ℓ₁` product norm
  on `(Fin n → ℝ) × ℝ` with `WithLp` bridges and topological convergence equivalence
  `Papers.arxiv_2207_07772.CubicTensor.tendsto_iff_pairL1Norm_sub_tendsto_zero`.
* `Papers.arxiv_2207_07772.CubicTensor.IsZ1Eigenpair`,
  `Papers.arxiv_2207_07772.CubicTensor.IsZ2Eigenpair`,
  `Papers.arxiv_2207_07772.CubicTensor.IsNonnegZEigenpair`: `Z₁`-, `Z₂`-, and nonnegative
  `Z`-eigenpairs, `Z₁ ↔ Z₂` normalization equivalence
  `Papers.arxiv_2207_07772.CubicTensor.isZ1Eigenpair_iff_isZ2Eigenpair`, nonnegativity of the
  eigenvalue, and positivity of nonnegative `Z`-eigenvectors for irreducible nonnegative tensors
  (`Papers.arxiv_2207_07772.CubicTensor.IsNonnegZEigenpair.pos_of_isIrreducible`).
* `Papers.arxiv_2207_07772.CubicTensor.zEigenpairMap`,
  `Papers.arxiv_2207_07772.CubicTensor.contractJacobian`,
  `Papers.arxiv_2207_07772.CubicTensor.contractJacobianCLM`,
  `Papers.arxiv_2207_07772.CubicTensor.zJacobian`,
  `Papers.arxiv_2207_07772.CubicTensor.sumUnitEquiv`: the nonlinear residual map `f(x, λ)`,
  contraction Jacobian `T(x)` for arbitrary (not necessarily symmetric) tensors, partial and
  Fréchet derivative formulas
  (`Papers.arxiv_2207_07772.CubicTensor.hasDerivAt_vecContract_update`,
  `Papers.arxiv_2207_07772.CubicTensor.hasFDerivAt_vecContract_general`), Euler's homogeneous
  identity (`Papers.arxiv_2207_07772.CubicTensor.contractJacobian_mulVec_self`), symmetry
  specialization, smoothness, and the bordered Jacobian `Jf(x, λ)` with Fréchet derivative bridge
  `Papers.arxiv_2207_07772.CubicTensor.zJacobian_mulVec_sumUnitEquiv`.
* `Papers.arxiv_2207_07772.CubicTensor.maxVecRatio`,
  `Papers.arxiv_2207_07772.CubicTensor.minVecRatio`,
  `Papers.arxiv_2207_07772.CubicTensor.nzSupport`,
  `Papers.arxiv_2207_07772.CubicTensor.bllxMaxRatio`,
  `Papers.arxiv_2207_07772.CubicTensor.bllxMinRatio`,
  `Papers.arxiv_2207_07772.CubicTensor.posPartVec`,
  `Papers.arxiv_2207_07772.CubicTensor.simplexPosProj`: positive and Bi–Li–Liu–Xiao nonnegative
  componentwise ratio bounds, eigenpair gap characterization, positive-part simplex projection
  `proj`, and the nonexpansiveness inequality
  `Papers.arxiv_2207_07772.CubicTensor.l1Norm_simplexPosProj_sub_le`.

## Source correspondence

* `main.tex` (`arXiv:2207.07772v1`):
  - Section 1 (`main.tex:63-93`) -> `IsNonneg`, `IsIrreducible`, `l1Norm`,
    `l2Norm`, `IsZ1Eigenpair`, `IsZ2Eigenpair`, `isZ2Eigenpair_iff_isZEigenpair`,
    `isZ1Eigenpair_iff_isZ2Eigenpair`, `IsNonnegZEigenpair`,
    `IsNonnegZEigenpair.pos_of_isIrreducible`
  - Section 2 (`main.tex:104-128`) -> `onesVec`,
    `pairL1Norm`, `tendsto_iff_pairL1Norm_sub_tendsto_zero`, `zEigenpairMap`,
    `zEigenpairMap_eq_zero_iff_of_nonneg`, `contractJacobian`, `hasDerivAt_vecContract_update`,
    `deriv_vecContract_update`, `hasFDerivAt_vecContract_general`, `contractJacobian_mulVec_self`,
    `IsSymmetric.contractJacobian_eq_smul_matContract`, `zJacobian`, `fderiv_zEigenpairMap_apply`,
    `sumUnitEquiv`, `zJacobian_mulVec_sumUnitEquiv`
  - Section 2 (`main.tex:200-215, 255, 262-278`) -> `maxVecRatio`,
    `minVecRatio`, `minVecRatio_eq_maxVecRatio_iff_isZ1Eigenpair`,
    `minVecRatio_lt_maxVecRatio_iff_not_isZ1Eigenpair`, `bllxMaxRatio`, `bllxMinRatio`,
    `bllxMaxRatio_eq_maxVecRatio`, `bllxMinRatio_eq_minVecRatio`
  - Section 2 (`main.tex:341-345, 436`) -> `posPartVec`, `simplexPosProj`,
    `l1Norm_posPartVec_pos_iff`, `one_le_l1Norm_posPartVec_of_dotProduct_onesVec_eq_one`,
    `l1Norm_simplexPosProj_eq_one`, `l1Norm_simplexPosProj_sub_le`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_07772

open _root_.CubicTensor
open scoped Matrix Matrix.Norms.Elementwise

namespace CubicTensor

/-! ### Private combinatorial and analytic helpers -/

private lemma exists_coord_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ i : Fin n, x i ≠ 0 := by
  by_contra hall; push Not at hall; exact hx (funext hall)

private lemma sum_filter_index {α β R : Type*} [Fintype β] [DecidableEq β] [AddCommMonoid R]
    (s : Finset α) (g : α → β) (f : α → R) :
    ∑ j : β, ∑ k ∈ s.filter (fun k ↦ g k = j), f k = ∑ k ∈ s, f k := by
  simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by simp

private lemma contDiff_coord {n : ℕ} (i : Fin n) : ContDiff ℝ ⊤ (fun y : Fin n → ℝ ↦ y i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff

private lemma hasFDerivAt_coord {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt

private def matrixCLE (ι κ : Type*) :
    (ι → κ → ℝ) ≃L[ℝ] Matrix ι κ ℝ where
  toLinearEquiv := Matrix.ofLinearEquiv ℝ
  continuous_toFun := continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_id.matrix_elem i j

private lemma contDiff_matrix {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Fintype κ] {f : E → Matrix ι κ ℝ}
    (hf : ∀ i j, ContDiff ℝ ⊤ (fun x ↦ f x i j)) : ContDiff ℝ ⊤ f :=
  (matrixCLE ι κ).comp_contDiff_iff.mp <|
    contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ hf i j

/-! ### Section 1: Nonnegative and irreducible tensors, vectors, and `ℓ₁`/`ℓ₂` norms -/

section NormsAndTensors
variable {m n : ℕ}

/-- A real cubic tensor `A` is entrywise nonnegative (`A ∈ ℝ₊^{[m, n]}`). -/
def IsNonneg (A : CubicTensor m n ℝ) : Prop := ∀ idx : Fin m → Fin n, 0 ≤ A idx

theorem isNonneg_def (A : CubicTensor m n ℝ) :
    IsNonneg A = ∀ idx : Fin m → Fin n, 0 ≤ A idx := rfl
@[simp, grind =] theorem isNonneg_iff (A : CubicTensor m n ℝ) :
    IsNonneg A ↔ ∀ idx : Fin m → Fin n, 0 ≤ A idx := Iff.rfl

/-- Contraction `A.vecContract x` of a nonnegative tensor `A` against `x ≥ 0` is nonnegative. -/
theorem IsNonneg.vecContract_nonneg {A : CubicTensor m n ℝ} (hA : IsNonneg A)
    {x : Fin n → ℝ} (hx : 0 ≤ x) : 0 ≤ A.vecContract x := by
  intro i; simp only [Pi.zero_apply, vecContract_apply]
  split_ifs with hm
  · refine Finset.sum_nonneg fun idx _ ↦ ?_
    split_ifs
    · exact mul_nonneg (hA idx) (Finset.prod_nonneg fun k _ ↦ hx (idx k))
    · exact le_rfl
  · exact le_rfl

/-- The identity cubic tensor `identity m n` is entrywise nonnegative. -/
theorem isNonneg_identity (m n : ℕ) : IsNonneg (identity m n : CubicTensor m n ℝ) := by
  intro idx; simp only [identity_apply]; split_ifs <;> norm_num

/-- Chang–Pearson–Zhang irreducibility of an order-`m`, dimension-`n` real cubic tensor: for
every nonempty proper index subset `I ⊂ Fin n`, there exists a multi-index `idx` with `A idx > 0`
whose first mode index belongs to `I` and whose remaining mode indices lie outside `I`. -/
def IsIrreducible (A : CubicTensor m n ℝ) : Prop :=
  ∀ I : Set (Fin n), I.Nonempty → I ≠ Set.univ →
    ∃ idx : Fin m → Fin n, 0 < A idx ∧ (∃ h : 0 < m, idx ⟨0, h⟩ ∈ I) ∧
      ∀ k : Fin m, (∀ h : 0 < m, k ≠ ⟨0, h⟩) → idx k ∉ I

theorem isIrreducible_def (A : CubicTensor m n ℝ) :
    IsIrreducible A = ∀ I : Set (Fin n), I.Nonempty → I ≠ Set.univ →
      ∃ idx : Fin m → Fin n, 0 < A idx ∧ (∃ h : 0 < m, idx ⟨0, h⟩ ∈ I) ∧
        ∀ k : Fin m, (∀ h : 0 < m, k ≠ ⟨0, h⟩) → idx k ∉ I := rfl
@[simp, grind =] theorem isIrreducible_iff (A : CubicTensor m n ℝ) :
    IsIrreducible A ↔ ∀ I : Set (Fin n), I.Nonempty → I ≠ Set.univ →
      ∃ idx : Fin m → Fin n, 0 < A idx ∧ (∃ h : 0 < m, idx ⟨0, h⟩ ∈ I) ∧
        ∀ k : Fin m, (∀ h : 0 < m, k ≠ ⟨0, h⟩) → idx k ∉ I := Iff.rfl

/-- Characterization of `IsIrreducible` when `0 < m`. -/
theorem isIrreducible_iff_of_pos (hm : 0 < m) (A : CubicTensor m n ℝ) :
    IsIrreducible A ↔ ∀ I : Set (Fin n), I.Nonempty → I ≠ Set.univ →
      ∃ idx : Fin m → Fin n, 0 < A idx ∧ idx ⟨0, hm⟩ ∈ I ∧
        ∀ k : Fin m, k ≠ ⟨0, hm⟩ → idx k ∉ I := by
  rw [isIrreducible_iff]
  refine forall₃_congr fun I _ _ ↦ exists_congr fun idx ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨⟨_, hi⟩, hk⟩ ↦ ⟨hi, fun k hne ↦ hk k fun _ ↦ hne⟩,
    fun ⟨hi, hk⟩ ↦ ⟨⟨hm, hi⟩, fun k hne ↦ hk k (hne hm)⟩⟩

/-- The all-ones vector `e = (1, ..., 1)` in `Fin n → ℝ`. -/
noncomputable def onesVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

theorem onesVec_def (n : ℕ) : onesVec n = fun _ ↦ 1 := rfl
@[simp, grind =] theorem onesVec_apply (i : Fin n) : onesVec n i = 1 := rfl
@[simp] theorem onesVec_dotProduct (x : Fin n → ℝ) :
    onesVec n ⬝ᵥ x = ∑ i : Fin n, x i := by simp [dotProduct]
@[simp] theorem dotProduct_onesVec (x : Fin n → ℝ) :
    x ⬝ᵥ onesVec n = ∑ i : Fin n, x i := by simp [dotProduct]

/-- The `ℓ₁` vector norm `‖x‖₁ = ∑ i, |x i|` on `Fin n → ℝ`. -/
noncomputable def l1Norm (x : Fin n → ℝ) : ℝ := ∑ i : Fin n, |x i|

theorem l1Norm_def (x : Fin n → ℝ) : l1Norm x = ∑ i : Fin n, |x i| := rfl
@[simp] theorem l1Norm_zero : l1Norm (0 : Fin n → ℝ) = 0 := by simp [l1Norm_def]
@[simp] theorem l1Norm_neg (x : Fin n → ℝ) : l1Norm (-x) = l1Norm x := by simp [l1Norm_def]

/-- `l1Norm x` is always nonnegative. -/
theorem l1Norm_nonneg (x : Fin n → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)
/-- `l1Norm x = 0` if and only if `x = 0`. -/
theorem l1Norm_eq_zero_iff {x : Fin n → ℝ} : l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (x i)]
  exact ⟨fun h ↦ funext fun i ↦ abs_eq_zero.mp (h i (Finset.mem_univ i)), fun h i _ ↦ by simp [h]⟩
/-- `0 < l1Norm x` if and only if `x ≠ 0`. -/
theorem l1Norm_pos_iff {x : Fin n → ℝ} : 0 < l1Norm x ↔ x ≠ 0 :=
  ⟨fun h hx ↦ by simp [hx] at h,
    fun hx ↦ lt_of_le_of_ne (l1Norm_nonneg x) (Ne.symm (l1Norm_eq_zero_iff.not.mpr hx))⟩
/-- Homogeneous scaling law `l1Norm (c • x) = |c| * l1Norm x`. -/
theorem l1Norm_smul (c : ℝ) (x : Fin n → ℝ) : l1Norm (c • x) = |c| * l1Norm x := by
  simp only [l1Norm_def, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le (x y : Fin n → ℝ) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  simpa only [l1Norm_def, Pi.add_apply, ← Finset.sum_add_distrib] using
    Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)
/-- Symmetry `l1Norm (x - y) = l1Norm (y - x)`. -/
theorem l1Norm_sub_comm (x y : Fin n → ℝ) : l1Norm (x - y) = l1Norm (y - x) := by
  simp only [l1Norm_def, Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm (x i) (y i)
/-- For a nonnegative vector `x ≥ 0`, `l1Norm x` equals `onesVec n ⬝ᵥ x`. -/
theorem l1Norm_eq_dotProduct_onesVec_of_nonneg {x : Fin n → ℝ} (hx : 0 ≤ x) :
    l1Norm x = onesVec n ⬝ᵥ x := by
  simp only [l1Norm_def, onesVec_dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx i)
@[simp] theorem norm_toLp_one (x : Fin n → ℝ) : ‖WithLp.toLp 1 x‖ = l1Norm x := by
  simp [PiLp.norm_eq_of_L1, l1Norm_def]

/-- The Euclidean `ℓ₂` vector norm `‖x‖₂ = √(∑ i, x i ^ 2)` on `Fin n → ℝ`. -/
noncomputable def l2Norm (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ i : Fin n, x i ^ 2)
theorem l2Norm_def (x : Fin n → ℝ) : l2Norm x = Real.sqrt (∑ i : Fin n, x i ^ 2) := rfl
@[simp] theorem l2Norm_zero : l2Norm (0 : Fin n → ℝ) = 0 := by simp [l2Norm_def]
@[simp] theorem l2Norm_neg (x : Fin n → ℝ) : l2Norm (-x) = l2Norm x := by simp [l2Norm_def]
/-- `l2Norm x` is always nonnegative. -/
theorem l2Norm_nonneg (x : Fin n → ℝ) : 0 ≤ l2Norm x := Real.sqrt_nonneg _
/-- Squaring `l2Norm x` recovers `∑ i, x i ^ 2`. -/
theorem sq_l2Norm (x : Fin n → ℝ) : l2Norm x ^ 2 = ∑ i : Fin n, x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))
/-- `l2Norm x = 0` if and only if `x = 0`. -/
theorem l2Norm_eq_zero_iff {x : Fin n → ℝ} : l2Norm x = 0 ↔ x = 0 := by
  rw [l2Norm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (x i)]
  exact ⟨fun h ↦ funext fun i ↦ sq_eq_zero_iff.mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ by simp [h]⟩
/-- `0 < l2Norm x` if and only if `x ≠ 0`. -/
theorem l2Norm_pos_iff {x : Fin n → ℝ} : 0 < l2Norm x ↔ x ≠ 0 :=
  ⟨fun h hx ↦ by simp [hx] at h,
    fun hx ↦ lt_of_le_of_ne (l2Norm_nonneg x) (Ne.symm (l2Norm_eq_zero_iff.not.mpr hx))⟩
/-- Homogeneous scaling law `l2Norm (c • x) = |c| * l2Norm x`. -/
theorem l2Norm_smul (c : ℝ) (x : Fin n → ℝ) : l2Norm (c • x) = |c| * l2Norm x := by
  simp_rw [l2Norm_def, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
/-- `l2Norm x = 1` if and only if `x ⬝ᵥ x = 1`. -/
theorem l2Norm_eq_one_iff_dotProduct {x : Fin n → ℝ} : l2Norm x = 1 ↔ x ⬝ᵥ x = 1 := by
  rw [l2Norm_def, ← sum_sq_eq_dotProduct, Real.sqrt_eq_one]
@[simp] theorem norm_toLp_two (x : Fin n → ℝ) : ‖WithLp.toLp 2 x‖ = l2Norm x := by
  simp [PiLp.norm_eq_of_L2, l2Norm_def]

/-- The `ℓ₁` product norm `‖(x, λ)‖₁ = ‖x‖₁ + |λ|` on `(Fin n → ℝ) × ℝ`. -/
noncomputable def pairL1Norm (z : (Fin n → ℝ) × ℝ) : ℝ := l1Norm z.1 + |z.2|

theorem pairL1Norm_def (z : (Fin n → ℝ) × ℝ) : pairL1Norm z = l1Norm z.1 + |z.2| := rfl
@[simp, grind =] theorem pairL1Norm_mk (x : Fin n → ℝ) (lam : ℝ) :
    pairL1Norm (x, lam) = l1Norm x + |lam| := rfl
@[simp] theorem pairL1Norm_zero : pairL1Norm (0 : (Fin n → ℝ) × ℝ) = 0 := by simp [pairL1Norm_def]
@[simp] theorem pairL1Norm_neg (z : (Fin n → ℝ) × ℝ) : pairL1Norm (-z) = pairL1Norm z := by
  simp [pairL1Norm_def]

/-- `pairL1Norm z` is always nonnegative. -/
theorem pairL1Norm_nonneg (z : (Fin n → ℝ) × ℝ) : 0 ≤ pairL1Norm z :=
  add_nonneg (l1Norm_nonneg z.1) (abs_nonneg z.2)
/-- `pairL1Norm z = 0` if and only if `z = 0`. -/
theorem pairL1Norm_eq_zero_iff {z : (Fin n → ℝ) × ℝ} : pairL1Norm z = 0 ↔ z = 0 := by
  rw [pairL1Norm_def, add_eq_zero_iff_of_nonneg (l1Norm_nonneg z.1) (abs_nonneg z.2),
    l1Norm_eq_zero_iff, abs_eq_zero, Prod.ext_iff]
  rfl
/-- `0 < pairL1Norm z` if and only if `z ≠ 0`. -/
theorem pairL1Norm_pos_iff {z : (Fin n → ℝ) × ℝ} : 0 < pairL1Norm z ↔ z ≠ 0 :=
  ⟨fun h hz ↦ by simp [hz] at h,
    fun hz ↦ lt_of_le_of_ne (pairL1Norm_nonneg z) (Ne.symm (pairL1Norm_eq_zero_iff.not.mpr hz))⟩
/-- Homogeneous scaling law `pairL1Norm (c • z) = |c| * pairL1Norm z`. -/
theorem pairL1Norm_smul (c : ℝ) (z : (Fin n → ℝ) × ℝ) :
    pairL1Norm (c • z) = |c| * pairL1Norm z := by
  simp only [pairL1Norm_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, l1Norm_smul, abs_mul,
    mul_add]
/-- Triangle inequality for `pairL1Norm`. -/
theorem pairL1Norm_add_le (z w : (Fin n → ℝ) × ℝ) :
    pairL1Norm (z + w) ≤ pairL1Norm z + pairL1Norm w := by
  have h1 := l1Norm_add_le z.1 w.1
  have h2 := abs_add_le z.2 w.2
  simp only [pairL1Norm_def, Prod.fst_add, Prod.snd_add]; linarith
/-- Symmetry `pairL1Norm (z - w) = pairL1Norm (w - z)`. -/
theorem pairL1Norm_sub_comm (z w : (Fin n → ℝ) × ℝ) :
    pairL1Norm (z - w) = pairL1Norm (w - z) := by
  simp only [pairL1Norm_def, Prod.fst_sub, Prod.snd_sub, l1Norm_sub_comm, abs_sub_comm]
@[simp] theorem norm_toLp_pair (z : (Fin n → ℝ) × ℝ) :
    ‖WithLp.toLp 1 (WithLp.toLp 1 z.1, z.2)‖ = pairL1Norm z := by
  rw [WithLp.prod_norm_eq_of_L1]; simp [pairL1Norm_def]

/-- Convergence in `(Fin n → ℝ) × ℝ` is equivalent to `pairL1Norm (seq k - z) → 0`. -/
theorem tendsto_iff_pairL1Norm_sub_tendsto_zero {seq : ℕ → (Fin n → ℝ) × ℝ}
    {z : (Fin n → ℝ) × ℝ} :
    Filter.Tendsto seq Filter.atTop (nhds z) ↔
      Filter.Tendsto (fun k ↦ pairL1Norm (seq k - z)) Filter.atTop (nhds 0) := by
  have hcont : Continuous (pairL1Norm (n := n)) := by unfold pairL1Norm l1Norm; fun_prop
  constructor
  · intro h
    have hsub : Filter.Tendsto (fun k ↦ seq k - z) Filter.atTop (nhds 0) := by
      simpa using h.sub_const z
    have hcomp := (hcont.tendsto 0).comp hsub
    rwa [pairL1Norm_zero] at hcomp
  · intro h
    rw [Prod.tendsto_iff, tendsto_pi_nhds]
    refine ⟨fun i ↦ ?_, ?_⟩
    · have habs : Filter.Tendsto (fun k ↦ |(seq k).1 i - z.1 i|) Filter.atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
          (fun k ↦ abs_nonneg _) fun k ↦ (Finset.single_le_sum
            (fun j _ ↦ abs_nonneg ((seq k - z).1 j)) (Finset.mem_univ i)).trans
              (le_add_of_nonneg_right (abs_nonneg _))
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr habs).add_const (z.1 i)
    · have habs : Filter.Tendsto (fun k ↦ |(seq k).2 - z.2|) Filter.atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
          (fun k ↦ abs_nonneg _) fun k ↦ le_add_of_nonneg_left (l1Norm_nonneg _)
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr habs).add_const z.2

end NormsAndTensors

/-! ### Section 2: `Z₁`-eigenpairs, `Z₂`-eigenpairs, and nonnegative `Z`-eigenpairs -/

section ZEigenpairs
variable {m n : ℕ}

/-- `(x, λ)` is a `Z₁`-eigenpair of `A` if `A x^{m-1} = λ x` and `‖x‖₁ = 1`. -/
def IsZ1Eigenpair (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) : Prop :=
  A.vecContract x = lam • x ∧ l1Norm x = 1

theorem isZ1Eigenpair_def (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    IsZ1Eigenpair A x lam = (A.vecContract x = lam • x ∧ l1Norm x = 1) := rfl
@[simp, grind =] theorem isZ1Eigenpair_iff (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    IsZ1Eigenpair A x lam ↔ A.vecContract x = lam • x ∧ l1Norm x = 1 := Iff.rfl

/-- Every `Z₁`-eigenvector is nonzero. -/
theorem IsZ1Eigenpair.ne_zero {A : CubicTensor m n ℝ} {x : Fin n → ℝ} {lam : ℝ}
    (h : IsZ1Eigenpair A x lam) : x ≠ 0 := l1Norm_pos_iff.mp (by linarith [h.2])
/-- Existence of a `Z₁`-eigenpair implies positive ambient dimension `0 < n`. -/
theorem IsZ1Eigenpair.nontrivial_dim {A : CubicTensor m n ℝ} {x : Fin n → ℝ} {lam : ℝ}
    (h : IsZ1Eigenpair A x lam) : 0 < n := (exists_coord_ne_zero h.ne_zero).choose.pos

/-- `(x, λ)` is a `Z₂`-eigenpair of `A` if `A x^{m-1} = λ x` and `‖x‖₂ = 1`. -/
def IsZ2Eigenpair (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) : Prop :=
  A.vecContract x = lam • x ∧ l2Norm x = 1

theorem isZ2Eigenpair_def (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    IsZ2Eigenpair A x lam = (A.vecContract x = lam • x ∧ l2Norm x = 1) := rfl
@[simp, grind =] theorem isZ2Eigenpair_iff (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    IsZ2Eigenpair A x lam ↔ A.vecContract x = lam • x ∧ l2Norm x = 1 := Iff.rfl

/-- Every `Z₂`-eigenvector is nonzero. -/
theorem IsZ2Eigenpair.ne_zero {A : CubicTensor m n ℝ} {x : Fin n → ℝ} {lam : ℝ}
    (h : IsZ2Eigenpair A x lam) : x ≠ 0 := l2Norm_pos_iff.mp (by linarith [h.2])
/-- `IsZ2Eigenpair A x lam` coincides with `A.IsZEigenpair lam x`. -/
theorem isZ2Eigenpair_iff_isZEigenpair (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    IsZ2Eigenpair A x lam ↔ A.IsZEigenpair lam x := by
  rw [isZ2Eigenpair_iff, isZEigenpair_iff, l2Norm_eq_one_iff_dotProduct, and_comm]

/-- Chang–Zhang equivalence between `Z₁`-eigenpairs and normalized `Z₂`-eigenpairs: for `2 ≤ m`
and `‖x‖₁ = 1`, `(x, λ)` is a `Z₁`-eigenpair of `A` if and only if
`(x / ‖x‖₂, λ / ‖x‖₂^{m-2})` is a `Z₂`-eigenpair of `A`. -/
theorem isZ1Eigenpair_iff_isZ2Eigenpair (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    {x : Fin n → ℝ} {lam : ℝ} (hx : l1Norm x = 1) :
    IsZ1Eigenpair A x lam ↔
      IsZ2Eigenpair A ((l2Norm x)⁻¹ • x) (lam / l2Norm x ^ (m - 2)) := by
  have hx_ne : x ≠ 0 := l1Norm_pos_iff.mp (by linarith)
  have hr : 0 < l2Norm x := l2Norm_pos_iff.mpr hx_ne
  have hnorm2 : l2Norm ((l2Norm x)⁻¹ • x) = 1 := by
    rw [l2Norm_smul, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  have hsmul : (lam / l2Norm x ^ (m - 2)) • ((l2Norm x)⁻¹ • x) =
      ((l2Norm x)⁻¹ ^ (m - 1)) • (lam • x) := by
    rw [smul_smul, smul_smul, div_eq_mul_inv, ← inv_pow]
    congr 1
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]; ring
  have hc_ne : (l2Norm x)⁻¹ ^ (m - 1) ≠ 0 := pow_ne_zero _ (inv_ne_zero hr.ne')
  rw [isZ1Eigenpair_iff, isZ2Eigenpair_iff, vecContract_smul, hsmul]
  exact ⟨fun ⟨heq, _⟩ ↦ ⟨congrArg _ heq, hnorm2⟩,
    fun ⟨heq, _⟩ ↦ ⟨(smul_right_inj hc_ne).mp heq, hx⟩⟩

/-- `(x, λ)` is a nonnegative `Z`-eigenpair of `A` if `x ≥ 0` and `(x, λ)` is a `Z₁`-eigenpair. -/
def IsNonnegZEigenpair (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) : Prop :=
  0 ≤ x ∧ IsZ1Eigenpair A x lam

theorem isNonnegZEigenpair_def (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    IsNonnegZEigenpair A x lam = (0 ≤ x ∧ IsZ1Eigenpair A x lam) := rfl
@[simp, grind =] theorem isNonnegZEigenpair_iff (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    IsNonnegZEigenpair A x lam ↔ 0 ≤ x ∧ IsZ1Eigenpair A x lam := Iff.rfl

/-- For a nonnegative `Z`-eigenpair `(x, λ)`, `onesVec n ⬝ᵥ x = 1`. -/
theorem IsNonnegZEigenpair.dotProduct_onesVec_eq_one {A : CubicTensor m n ℝ}
    {x : Fin n → ℝ} {lam : ℝ} (h : IsNonnegZEigenpair A x lam) : onesVec n ⬝ᵥ x = 1 := by
  rw [← l1Norm_eq_dotProduct_onesVec_of_nonneg h.1, h.2.2]
/-- For a nonnegative `Z`-eigenpair `(x, λ)`, `λ = onesVec n ⬝ᵥ A.vecContract x`. -/
theorem IsNonnegZEigenpair.lam_eq_dotProduct_onesVec {A : CubicTensor m n ℝ}
    {x : Fin n → ℝ} {lam : ℝ} (h : IsNonnegZEigenpair A x lam) :
    lam = onesVec n ⬝ᵥ A.vecContract x := by
  rw [h.2.1, dotProduct_smul, h.dotProduct_onesVec_eq_one, smul_eq_mul, mul_one]
/-- Every nonnegative `Z`-eigenpair of a nonnegative tensor has `0 ≤ λ`. -/
theorem IsNonnegZEigenpair.lam_nonneg {A : CubicTensor m n ℝ} {x : Fin n → ℝ} {lam : ℝ}
    (h : IsNonnegZEigenpair A x lam) (hA : IsNonneg A) : 0 ≤ lam := by
  rw [h.lam_eq_dotProduct_onesVec, onesVec_dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ hA.vecContract_nonneg h.1 i

/-- Chang–Pearson–Zhang positivity: every nonnegative `Z`-eigenvector of an irreducible
nonnegative tensor of order `m ≥ 1` is strictly positive in every component. -/
theorem IsNonnegZEigenpair.pos_of_isIrreducible (hm : 1 ≤ m) {A : CubicTensor m n ℝ}
    (hA : IsNonneg A) (hIrr : IsIrreducible A) {x : Fin n → ℝ} {lam : ℝ}
    (heig : IsNonnegZEigenpair A x lam) (i : Fin n) : 0 < x i := by
  by_contra hnp
  have hi0 : x i = 0 := le_antisymm (not_lt.mp hnp) (heig.1 i)
  let I : Set (Fin n) := {j | x j = 0}
  have hI_ne : I.Nonempty := ⟨i, hi0⟩
  have hI_univ : I ≠ Set.univ := fun huniv ↦ heig.2.ne_zero <| funext fun j ↦ by
    have hj : j ∈ I := by rw [huniv]; trivial
    exact hj
  obtain ⟨idx, hA_pos, h0, hrest⟩ := (isIrreducible_iff_of_pos hm A).mp hIrr I hI_ne hI_univ
  have hprod_pos : 0 < ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k) :=
    Finset.prod_pos fun k hk ↦ lt_of_le_of_ne (heig.1 (idx k))
      (Ne.symm (hrest k (Finset.mem_erase.mp hk).1))
  have hterm_pos : 0 < A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k) :=
    mul_pos hA_pos hprod_pos
  have hle : A idx * (∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k)) ≤
      A.vecContract x (idx ⟨0, hm⟩) := by
    rw [vecContract_apply_of_pos hm]
    refine le_trans (by simp) (Finset.single_le_sum (f := fun jdx : Fin m → Fin n ↦
      if jdx ⟨0, hm⟩ = idx ⟨0, hm⟩ then
        A jdx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (jdx k) else 0) (fun jdx _ ↦ ?_)
      (Finset.mem_univ idx))
    split_ifs
    · exact mul_nonneg (hA jdx) (Finset.prod_nonneg fun k _ ↦ heig.1 (jdx k))
    · exact le_rfl
  have hval0 : A.vecContract x (idx ⟨0, hm⟩) = 0 := by
    have h1 := congrFun heig.2.1 (idx ⟨0, hm⟩)
    have h0' : x (idx ⟨0, hm⟩) = 0 := h0
    simp only [Pi.smul_apply, smul_eq_mul, h0', mul_zero] at h1; exact h1
  linarith

end ZEigenpairs

/-! ### Section 3: Nonlinear system `f(x, λ)`, contraction Jacobian `T(x)`, and `Jf(x, λ)` -/

section NonlinearSystem
variable {m n : ℕ}

/-- Nonlinear residual map `f(x, λ) = (λ x - A x^{m-1}, eᵀ x - 1)` for nonnegative
`Z₁`-eigenpairs of `A`. -/
noncomputable def zEigenpairMap (A : CubicTensor m n ℝ) (z : (Fin n → ℝ) × ℝ) :
    (Fin n → ℝ) × ℝ :=
  (z.2 • z.1 - A.vecContract z.1, onesVec n ⬝ᵥ z.1 - 1)

theorem zEigenpairMap_def (A : CubicTensor m n ℝ) (z : (Fin n → ℝ) × ℝ) :
    zEigenpairMap A z = (z.2 • z.1 - A.vecContract z.1, onesVec n ⬝ᵥ z.1 - 1) := rfl
@[simp, grind =] theorem zEigenpairMap_fst (A : CubicTensor m n ℝ) (z : (Fin n → ℝ) × ℝ) :
    (zEigenpairMap A z).1 = z.2 • z.1 - A.vecContract z.1 := rfl
@[simp, grind =] theorem zEigenpairMap_snd (A : CubicTensor m n ℝ) (z : (Fin n → ℝ) × ℝ) :
    (zEigenpairMap A z).2 = onesVec n ⬝ᵥ z.1 - 1 := rfl

/-- For `x ≥ 0`, `(x, λ)` is a root of `zEigenpairMap A` iff it is a nonnegative `Z`-eigenpair. -/
theorem zEigenpairMap_eq_zero_iff_of_nonneg {A : CubicTensor m n ℝ} {x : Fin n → ℝ}
    (hx : 0 ≤ x) (lam : ℝ) :
    zEigenpairMap A (x, lam) = 0 ↔ IsNonnegZEigenpair A x lam := by
  rw [Prod.ext_iff, isNonnegZEigenpair_iff, isZ1Eigenpair_iff,
    l1Norm_eq_dotProduct_onesVec_of_nonneg hx]
  simp only [zEigenpairMap_fst, zEigenpairMap_snd, Prod.fst_zero, Prod.snd_zero, sub_eq_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hx, h1.symm, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1.symm, h2⟩⟩

/-- Contraction Jacobian `T(x)` of an arbitrary (not necessarily symmetric) real cubic tensor `A`,
whose `(i, j)`-entry is `∂(A x^{m-1})_i / ∂x_j`. -/
noncomputable def contractJacobian (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : 0 < m then ∑ idx : Fin m → Fin n,
    if idx ⟨0, h⟩ = i then
      A idx * ∑ k ∈ (Finset.univ.erase ⟨0, h⟩).filter (fun k ↦ idx k = j),
        ∏ l ∈ (Finset.univ.erase ⟨0, h⟩).erase k, x (idx l)
    else 0 else 0

theorem contractJacobian_def (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    contractJacobian A x = Matrix.of fun i j ↦ if h : 0 < m then ∑ idx : Fin m → Fin n,
      if idx ⟨0, h⟩ = i then
        A idx * ∑ k ∈ (Finset.univ.erase ⟨0, h⟩).filter (fun k ↦ idx k = j),
          ∏ l ∈ (Finset.univ.erase ⟨0, h⟩).erase k, x (idx l)
      else 0 else 0 := rfl
@[simp, grind =] theorem contractJacobian_apply (A : CubicTensor m n ℝ) (x : Fin n → ℝ)
    (i j : Fin n) :
    contractJacobian A x i j = if h : 0 < m then ∑ idx : Fin m → Fin n,
      if idx ⟨0, h⟩ = i then
        A idx * ∑ k ∈ (Finset.univ.erase ⟨0, h⟩).filter (fun k ↦ idx k = j),
          ∏ l ∈ (Finset.univ.erase ⟨0, h⟩).erase k, x (idx l)
      else 0 else 0 := rfl

/-- Explicit entry formula for `contractJacobian` when `0 < m`. -/
theorem contractJacobian_apply_of_pos (hm : 0 < m) (A : CubicTensor m n ℝ) (x : Fin n → ℝ)
    (i j : Fin n) :
    contractJacobian A x i j = ∑ idx : Fin m → Fin n,
      if idx ⟨0, hm⟩ = i then
        A idx * ∑ k ∈ (Finset.univ.erase ⟨0, hm⟩).filter (fun k ↦ idx k = j),
          ∏ l ∈ (Finset.univ.erase ⟨0, hm⟩).erase k, x (idx l)
      else 0 := by simp only [contractJacobian_apply, hm, ↓reduceDIte]

private lemma contractJacobian_mulVec_apply_of_pos (hm : 0 < m) (A : CubicTensor m n ℝ)
    (x v : Fin n → ℝ) (i : Fin n) :
    (contractJacobian A x *ᵥ v) i = ∑ idx : Fin m → Fin n,
      if idx ⟨0, hm⟩ = i then
        A idx * ∑ k ∈ Finset.univ.erase ⟨0, hm⟩,
          (∏ l ∈ (Finset.univ.erase ⟨0, hm⟩).erase k, x (idx l)) * v (idx k)
      else 0 := by
  set s := Finset.univ.erase (⟨0, hm⟩ : Fin m)
  simp only [Matrix.mulVec, dotProduct, contractJacobian_apply_of_pos hm]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  by_cases hi : idx ⟨0, hm⟩ = i
  · simp only [hi, ↓reduceIte]
    have hmul (j : Fin n) :
        (A idx * ∑ k ∈ s.filter (fun k ↦ idx k = j), ∏ l ∈ s.erase k, x (idx l)) * v j =
          A idx * ∑ k ∈ s.filter (fun k ↦ idx k = j), (∏ l ∈ s.erase k, x (idx l)) * v (idx k) := by
      rw [mul_assoc, Finset.sum_mul]
      exact congrArg (A idx * ·) <|
        Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
    rw [Finset.sum_congr rfl fun j _ ↦ hmul j, ← Finset.mul_sum, sum_filter_index]
  · simp only [hi, ↓reduceIte, zero_mul, Finset.sum_const_zero]

/-- Bundled continuous linear map `v ↦ contractJacobian A x *ᵥ v`, the Fréchet derivative of
`A.vecContract` at `x` for an arbitrary real cubic tensor `A`. -/
noncomputable def contractJacobianCLM (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j : Fin n,
    (contractJacobian A x i j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j

theorem contractJacobianCLM_def (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    contractJacobianCLM A x = ContinuousLinearMap.pi fun i ↦ ∑ j : Fin n,
      (contractJacobian A x i j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j :=
  rfl
@[simp, grind =] theorem contractJacobianCLM_apply (A : CubicTensor m n ℝ) (x v : Fin n → ℝ) :
    contractJacobianCLM A x v = contractJacobian A x *ᵥ v := by
  funext i
  simp only [contractJacobianCLM, ContinuousLinearMap.pi_apply, _root_.sum_apply,
    _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.mulVec, dotProduct]

/-- Exact Fréchet derivative of `A.vecContract` at `x` for an arbitrary (not necessarily symmetric)
real cubic tensor `A`, acting on `v` as `contractJacobian A x *ᵥ v`. -/
theorem hasFDerivAt_vecContract_general (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    HasFDerivAt A.vecContract (contractJacobianCLM A x) x := by
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  by_cases hm : 0 < m
  · set s := Finset.univ.erase (⟨0, hm⟩ : Fin m)
    rw [show (fun y : Fin n → ℝ ↦ A.vecContract y i) = fun y ↦ ∑ idx : Fin m → Fin n,
        if idx ⟨0, hm⟩ = i then A idx * ∏ k ∈ s, y (idx k) else 0 from
      funext fun y ↦ vecContract_apply_of_pos hm A y i]
    have hterm (idx : Fin m → Fin n) : HasFDerivAt (fun y : Fin n → ℝ ↦
        if idx ⟨0, hm⟩ = i then A idx * ∏ k ∈ s, y (idx k) else 0)
        (if idx ⟨0, hm⟩ = i then A idx • ∑ k ∈ s, (∏ l ∈ s.erase k, x (idx l)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (idx k) else 0) x := by
      by_cases hi : idx ⟨0, hm⟩ = i
      · simp only [hi, ↓reduceIte]
        exact (HasFDerivAt.finsetProd fun k _ ↦ hasFDerivAt_coord (idx k) x).const_smul (A idx)
      · simp only [hi, ↓reduceIte]; exact hasFDerivAt_const 0 x
    refine (HasFDerivAt.fun_sum fun idx _ ↦ hterm idx).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      contractJacobianCLM_apply, contractJacobian_mulVec_apply_of_pos hm, _root_.sum_apply]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    by_cases hi : idx ⟨0, hm⟩ = i
    · simp only [hi, ↓reduceIte, _root_.smul_apply, _root_.sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]; rfl
    · simp only [hi, ↓reduceIte, _root_.zero_apply]
  · rw [show (fun y : Fin n → ℝ ↦ A.vecContract y i) = fun _ ↦ 0 from
      funext fun y ↦ by simp [vecContract_apply, hm]]
    refine (hasFDerivAt_const (0 : ℝ) x).congr_fderiv ?_
    ext v; simp [contractJacobianCLM_apply, Matrix.mulVec, dotProduct, contractJacobian_apply, hm]

/-- Evaluating `fderiv ℝ A.vecContract x` on `v` gives `contractJacobian A x *ᵥ v`. -/
theorem fderiv_vecContract_apply (A : CubicTensor m n ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ A.vecContract x v = contractJacobian A x *ᵥ v := by
  rw [(hasFDerivAt_vecContract_general A x).fderiv, contractJacobianCLM_apply]

/-- Exact partial derivative identity `∂(A x^{m-1})_i / ∂x_j = T(x)_{i j}` for any cubic tensor
`A`. -/
theorem hasDerivAt_vecContract_update (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ A.vecContract (Function.update x j t) i)
      (contractJacobian A x i j) (x j) := by
  let L : ℝ →L[ℝ] (Fin n → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single j (1 : ℝ))
  have hupd_eq : Function.update x j = fun t : ℝ ↦ Function.update x j 0 + L t := by
    ext t l; by_cases hlj : l = j
    · subst hlj; simp [L]
    · simp [L, Function.update_of_ne hlj, Pi.single_eq_of_ne hlj]
  have hupd_fderiv : HasFDerivAt (Function.update x j) L (x j) := by
    rw [hupd_eq]; exact L.hasFDerivAt.const_add (Function.update x j 0)
  have h1 : HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
      (A.vecContract (Function.update x j (x j))) := hasFDerivAt_coord i _
  have h2 : HasFDerivAt A.vecContract (contractJacobianCLM A x) (Function.update x j (x j)) := by
    rw [Function.update_eq_self j x]; exact hasFDerivAt_vecContract_general A x
  refine ((h1.comp (Function.update x j (x j)) h2).comp (x j) hupd_fderiv).hasDerivAt.congr_deriv ?_
  simp [L]

/-- Partial derivative formula `deriv (t ↦ (A (update x j t)^{m-1})_i) (x j) = T(x)_{i j}`. -/
theorem deriv_vecContract_update (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    deriv (fun t : ℝ ↦ A.vecContract (Function.update x j t) i) (x j) =
      contractJacobian A x i j :=
  (hasDerivAt_vecContract_update A x i j).deriv

/-- Euler's homogeneous function identity `T(x) x = (m - 1) A x^{m-1}` for `1 ≤ m`. -/
theorem contractJacobian_mulVec_self (hm : 1 ≤ m) (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    contractJacobian A x *ᵥ x = ((m - 1 : ℕ) : ℝ) • A.vecContract x := by
  funext i
  rw [contractJacobian_mulVec_apply_of_pos hm, Pi.smul_apply, smul_eq_mul,
    vecContract_apply_of_pos hm, Finset.mul_sum]
  set s := Finset.univ.erase (⟨0, hm⟩ : Fin m)
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  by_cases hi : idx ⟨0, hm⟩ = i
  · simp only [hi, ↓reduceIte]
    have hprod : ∑ k ∈ s, (∏ l ∈ s.erase k, x (idx l)) * x (idx k) =
        ((m - 1 : ℕ) : ℝ) * ∏ l ∈ s, x (idx l) := by
      rw [Finset.sum_congr rfl fun k hk ↦ Finset.prod_erase_mul s (fun l ↦ x (idx l)) hk,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hprod]; ring
  · simp only [hi, ↓reduceIte, mul_zero]

/-- For a symmetric tensor `A` of order `m ≥ 2`, `T(x) = (m - 1) • A.matContract x`. -/
theorem IsSymmetric.contractJacobian_eq_smul_matContract (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (x : Fin n → ℝ) :
    contractJacobian A x = ((m - 1 : ℕ) : ℝ) • A.matContract x := by
  have heq := (hasFDerivAt_vecContract_general A x).unique (hA.hasFDerivAt_vecContract hm x)
  ext i j
  have hij := congrFun (DFunLike.congr_fun heq (Pi.single j (1 : ℝ))) i
  simp only [contractJacobianCLM_apply, vecContractFDeriv_apply, Matrix.mulVec_single_one,
    Matrix.col_apply, Pi.smul_apply, smul_eq_mul] at hij
  rw [Matrix.smul_apply, smul_eq_mul, hij, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]

/-- `contractJacobian A` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_contractJacobian (A : CubicTensor m n ℝ) : ContDiff ℝ ⊤ (contractJacobian A) := by
  refine contDiff_matrix fun i j ↦ ?_
  by_cases hm : 0 < m
  · simp only [contractJacobian_apply, hm, ↓reduceDIte]
    refine ContDiff.sum fun idx _ ↦ ?_
    split_ifs
    · exact contDiff_const.mul <| ContDiff.sum fun k _ ↦
        contDiff_prod fun l _ ↦ contDiff_coord (idx l)
    · exact contDiff_const
  · simp only [contractJacobian_apply, hm, ↓reduceDIte]; exact contDiff_const

/-- `zEigenpairMap A` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_zEigenpairMap (A : CubicTensor m n ℝ) : ContDiff ℝ ⊤ (zEigenpairMap A) := by
  refine ContDiff.prodMk ((contDiff_snd.smul contDiff_fst).sub
    ((contDiff_vecContract A).comp contDiff_fst)) ?_
  simp only [onesVec_dotProduct]
  exact (ContDiff.sum fun i _ ↦ (contDiff_coord i).comp contDiff_fst).sub contDiff_const

/-- Bordered `(n + 1) × (n + 1)` Jacobian matrix
`Jf(x, λ) = [[λ I - T(x), x], [eᵀ, 0]]` of `zEigenpairMap`, indexed by `Fin n ⊕ Unit`. -/
noncomputable def zJacobian (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - contractJacobian A x)
    (Matrix.replicateCol Unit x) (Matrix.replicateRow Unit (onesVec n)) 0

theorem zJacobian_def (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    zJacobian A x lam =
      Matrix.fromBlocks (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - contractJacobian A x)
        (Matrix.replicateCol Unit x) (Matrix.replicateRow Unit (onesVec n)) 0 := rfl
@[simp, grind =] theorem zJacobian_inl_inl (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ)
    (i j : Fin n) :
    zJacobian A x lam (Sum.inl i) (Sum.inl j) =
      (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - contractJacobian A x) i j := rfl
@[simp, grind =] theorem zJacobian_inl_inr (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ)
    (i : Fin n) (u : Unit) : zJacobian A x lam (Sum.inl i) (Sum.inr u) = x i := rfl
@[simp, grind =] theorem zJacobian_inr_inl (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ)
    (u : Unit) (j : Fin n) : zJacobian A x lam (Sum.inr u) (Sum.inl j) = 1 := rfl
@[simp, grind =] theorem zJacobian_inr_inr (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ)
    (u v : Unit) : zJacobian A x lam (Sum.inr u) (Sum.inr v) = 0 := rfl
@[simp] theorem toBlocks₁₁_zJacobian (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    (zJacobian A x lam).toBlocks₁₁ =
      lam • (1 : Matrix (Fin n) (Fin n) ℝ) - contractJacobian A x := rfl
@[simp] theorem toBlocks₁₂_zJacobian (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    (zJacobian A x lam).toBlocks₁₂ = Matrix.replicateCol Unit x := rfl
@[simp] theorem toBlocks₂₁_zJacobian (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    (zJacobian A x lam).toBlocks₂₁ = Matrix.replicateRow Unit (onesVec n) := rfl
@[simp] theorem toBlocks₂₂_zJacobian (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    (zJacobian A x lam).toBlocks₂₂ = 0 := rfl

/-- Uncurried `zJacobian` `(x, λ) ↦ zJacobian A x λ` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_zJacobian (A : CubicTensor m n ℝ) :
    ContDiff ℝ ⊤ (fun z : (Fin n → ℝ) × ℝ ↦ zJacobian A z.1 z.2) := by
  refine contDiff_matrix ?_; rintro (i | u) (j | v)
  · simp only [zJacobian_inl_inl, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hmat := (matrixCLE (Fin n) (Fin n)).symm.contDiff.comp (contDiff_contractJacobian A)
    exact (contDiff_snd.mul contDiff_const).sub
      ((contDiff_pi.mp (contDiff_pi.mp hmat i) j).comp contDiff_fst)
  · simp only [zJacobian_inl_inr]; exact (contDiff_coord i).comp contDiff_fst
  · simp only [zJacobian_inr_inl]; exact contDiff_const
  · simp only [zJacobian_inr_inr]; exact contDiff_const

/-- Exact Fréchet derivative evaluation for `zEigenpairMap` at `(x, λ)` in direction `(d, δ)`. -/
theorem fderiv_zEigenpairMap_apply (A : CubicTensor m n ℝ) (x d : Fin n → ℝ) (lam δ : ℝ) :
    fderiv ℝ (zEigenpairMap A) (x, lam) (d, δ) =
      ((lam • (1 : Matrix (Fin n) (Fin n) ℝ) - contractJacobian A x) *ᵥ d + δ • x,
        onesVec n ⬝ᵥ d) := by
  let fstCLM := ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ
  let sndCLM := ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ
  have hsmul : HasFDerivAt (fun z : (Fin n → ℝ) × ℝ ↦ z.2 • z.1)
      (lam • fstCLM + sndCLM.smulRight x) (x, lam) :=
    (sndCLM.hasFDerivAt (x := (x, lam))).smul (fstCLM.hasFDerivAt (x := (x, lam)))
  have hvec : HasFDerivAt (fun z : (Fin n → ℝ) × ℝ ↦ A.vecContract z.1)
      ((contractJacobianCLM A x).comp fstCLM) (x, lam) :=
    (hasFDerivAt_vecContract_general A (fstCLM (x, lam))).comp (x, lam)
      (fstCLM.hasFDerivAt (x := (x, lam)))
  let sumCLM : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ :=
    (∑ i : Fin n, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp fstCLM
  have hsum : HasFDerivAt (fun z : (Fin n → ℝ) × ℝ ↦ onesVec n ⬝ᵥ z.1) sumCLM (x, lam) := by
    rw [show (fun z : (Fin n → ℝ) × ℝ ↦ onesVec n ⬝ᵥ z.1) = sumCLM by ext z; simp [sumCLM, fstCLM]]
    exact sumCLM.hasFDerivAt
  have hmap : HasFDerivAt (zEigenpairMap A)
      (((lam • fstCLM + sndCLM.smulRight x) - (contractJacobianCLM A x).comp fstCLM).prod
        sumCLM) (x, lam) := (hsmul.sub hvec).prodMk (hsum.sub_const 1)
  rw [hmap.fderiv]; ext i
  · simp only [fstCLM, sndCLM, ContinuousLinearMap.prod_apply, _root_.sub_apply, _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', contractJacobianCLM_apply,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    ring
  · simp [sumCLM, fstCLM, dotProduct]

/-- Canonical `ℝ`-linear equivalence between `((Fin n → ℝ) × ℝ)` and `(Fin n ⊕ Unit → ℝ)`. -/
def sumUnitEquiv (n : ℕ) : ((Fin n → ℝ) × ℝ) ≃ₗ[ℝ] (Fin n ⊕ Unit → ℝ) where
  toFun z := Sum.elim z.1 (fun _ ↦ z.2)
  invFun u := (u ∘ Sum.inl, u (Sum.inr ()))
  map_add' _ _ := by ext (_ | ⟨⟩) <;> rfl
  map_smul' _ _ := by ext (_ | ⟨⟩) <;> rfl
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext (_ | ⟨⟩) <;> rfl

theorem sumUnitEquiv_def (n : ℕ) (z : (Fin n → ℝ) × ℝ) :
    sumUnitEquiv n z = Sum.elim z.1 (fun _ ↦ z.2) := rfl
@[simp, grind =] theorem sumUnitEquiv_apply_inl (z : (Fin n → ℝ) × ℝ) (i : Fin n) :
    sumUnitEquiv n z (Sum.inl i) = z.1 i := rfl
@[simp, grind =] theorem sumUnitEquiv_apply_inr (z : (Fin n → ℝ) × ℝ) (u : Unit) :
    sumUnitEquiv n z (Sum.inr u) = z.2 := rfl
@[simp, grind =] theorem sumUnitEquiv_symm_apply (u : Fin n ⊕ Unit → ℝ) :
    (sumUnitEquiv n).symm u = (u ∘ Sum.inl, u (Sum.inr ())) := rfl

/-- Matrix-vector multiplication by `zJacobian A x lam` under `sumUnitEquiv` coincides with
the Fréchet derivative `fderiv ℝ (zEigenpairMap A) (x, lam)`. -/
theorem zJacobian_mulVec_sumUnitEquiv (A : CubicTensor m n ℝ) (x d : Fin n → ℝ) (lam δ : ℝ) :
    zJacobian A x lam *ᵥ sumUnitEquiv n (d, δ) =
      sumUnitEquiv n (fderiv ℝ (zEigenpairMap A) (x, lam) (d, δ)) := by
  rw [fderiv_zEigenpairMap_apply]; ext (i | ⟨⟩)
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, zJacobian_inl_inl, zJacobian_inl_inr,
      sumUnitEquiv_apply_inl, sumUnitEquiv_apply_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

end NonlinearSystem

/-! ### Section 4: Componentwise ratio bounds and simplex positive-part projection -/

section RatioAndProjection
variable {m n : ℕ}

/-- Maximum componentwise ratio `max_i (w_i / v_i)` of two `n`-vectors (`n > 0`). -/
noncomputable def maxVecRatio [NeZero n] (w v : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w i / v i)
theorem maxVecRatio_def [NeZero n] (w v : Fin n → ℝ) :
    maxVecRatio w v = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w i / v i) := rfl

/-- Minimum componentwise ratio `min_i (w_i / v_i)` of two `n`-vectors (`n > 0`). -/
noncomputable def minVecRatio [NeZero n] (w v : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ w i / v i)
theorem minVecRatio_def [NeZero n] (w v : Fin n → ℝ) :
    minVecRatio w v = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ w i / v i) := rfl

/-- `minVecRatio w v` bounds every coordinate ratio `w i / v i` from below. -/
theorem minVecRatio_le_ratio [NeZero n] (w v : Fin n → ℝ) (i : Fin n) :
    minVecRatio w v ≤ w i / v i := Finset.inf'_le (fun j ↦ w j / v j) (Finset.mem_univ i)
/-- `maxVecRatio w v` bounds every coordinate ratio `w i / v i` from above. -/
theorem ratio_le_maxVecRatio [NeZero n] (w v : Fin n → ℝ) (i : Fin n) :
    w i / v i ≤ maxVecRatio w v := Finset.le_sup' (fun j ↦ w j / v j) (Finset.mem_univ i)
/-- `minVecRatio w v ≤ maxVecRatio w v` for all `w, v : Fin n → ℝ` (`n > 0`). -/
theorem minVecRatio_le_maxVecRatio [NeZero n] (w v : Fin n → ℝ) :
    minVecRatio w v ≤ maxVecRatio w v :=
  (minVecRatio_le_ratio w v 0).trans (ratio_le_maxVecRatio w v 0)
/-- `0 ≤ minVecRatio w v` whenever `w ≥ 0` and `v > 0` componentwise. -/
theorem minVecRatio_nonneg [NeZero n] {w v : Fin n → ℝ} (hw : 0 ≤ w) (hv : ∀ i, 0 < v i) :
    0 ≤ minVecRatio w v := Finset.le_inf' _ _ fun i _ ↦ div_nonneg (hw i) (hv i).le

/-- For `x > 0` with `‖x‖₁ = 1` and `λ ∈ [minVecRatio (A x^{m-1}) x, maxVecRatio (A x^{m-1}) x]`,
the lower and upper Collatz–Wielandt ratio bounds coincide iff `(x, λ)` is a `Z₁`-eigenpair. -/
theorem minVecRatio_eq_maxVecRatio_iff_isZ1Eigenpair [NeZero n] {A : CubicTensor m n ℝ}
    {x : Fin n → ℝ} {lam : ℝ} (hv : ∀ i, 0 < x i) (hx1 : l1Norm x = 1)
    (hlam : lam ∈ Set.Icc (minVecRatio (A.vecContract x) x) (maxVecRatio (A.vecContract x) x)) :
    minVecRatio (A.vecContract x) x = maxVecRatio (A.vecContract x) x ↔
      IsZ1Eigenpair A x lam := by
  rcases hlam with ⟨hlo, hhi⟩
  constructor
  · intro heq; refine ⟨funext fun i ↦ ?_, hx1⟩
    have hri : A.vecContract x i / x i = lam :=
      le_antisymm ((ratio_le_maxVecRatio _ _ i).trans (by linarith))
        ((by linarith : lam ≤ minVecRatio (A.vecContract x) x).trans (minVecRatio_le_ratio _ _ i))
    simpa [Pi.smul_apply, smul_eq_mul] using (div_eq_iff (hv i).ne').mp hri
  · rintro ⟨heig, _⟩
    have hconst : (fun i : Fin n ↦ A.vecContract x i / x i) = fun _ ↦ lam := by
      ext i; have hi := congrFun heig i; simp only [Pi.smul_apply, smul_eq_mul] at hi
      rw [hi, mul_div_cancel_right₀ lam (hv i).ne']
    rw [minVecRatio_def, maxVecRatio_def, hconst]; simp

/-- For `x > 0` with `‖x‖₁ = 1` and `λ ∈ [minVecRatio (A x^{m-1}) x, maxVecRatio (A x^{m-1}) x]`,
`minVecRatio (A x^{m-1}) x < maxVecRatio (A x^{m-1}) x` holds iff `(x, λ)` is not a
`Z₁`-eigenpair. -/
theorem minVecRatio_lt_maxVecRatio_iff_not_isZ1Eigenpair [NeZero n] {A : CubicTensor m n ℝ}
    {x : Fin n → ℝ} {lam : ℝ} (hv : ∀ i, 0 < x i) (hx1 : l1Norm x = 1)
    (hlam : lam ∈ Set.Icc (minVecRatio (A.vecContract x) x) (maxVecRatio (A.vecContract x) x)) :
    minVecRatio (A.vecContract x) x < maxVecRatio (A.vecContract x) x ↔
      ¬ IsZ1Eigenpair A x lam := by
  rw [← minVecRatio_eq_maxVecRatio_iff_isZ1Eigenpair hv hx1 hlam, lt_iff_le_and_ne]
  exact ⟨fun h ↦ h.2, fun hne ↦ ⟨minVecRatio_le_maxVecRatio _ _, hne⟩⟩

/-- Finite index set `{i : Fin n | v i ≠ 0}` of nonzero coordinates of `v`. -/
noncomputable def nzSupport (v : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ v i ≠ 0)

theorem nzSupport_def (v : Fin n → ℝ) : nzSupport v = Finset.univ.filter (fun i ↦ v i ≠ 0) := rfl
@[simp, grind =] theorem mem_nzSupport_iff {v : Fin n → ℝ} {i : Fin n} :
    i ∈ nzSupport v ↔ v i ≠ 0 := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))
/-- `nzSupport v` is nonempty if and only if `v ≠ 0`. -/
theorem nzSupport_nonempty_iff {v : Fin n → ℝ} : (nzSupport v).Nonempty ↔ v ≠ 0 := by
  refine ⟨fun ⟨i, hi⟩ hv ↦ mem_nzSupport_iff.mp hi (by simp [hv]), fun hv ↦ ?_⟩
  obtain ⟨i, hi⟩ := exists_coord_ne_zero hv; exact ⟨i, mem_nzSupport_iff.mpr hi⟩

/-- Bi–Li–Liu–Xiao generalized upper ratio bound `max(w / v)` for nonnegative vectors
`w, v : Fin n → ℝ` using `S₁ = nzSupport w` and `S₂ = nzSupport v` (guarded by `0` when `v = 0`). -/
noncomputable def bllxMaxRatio (w v : Fin n → ℝ) : ℝ :=
  if h₂ : (nzSupport v).Nonempty then
    if h₁₂ : (nzSupport w \ (nzSupport w ∩ nzSupport v)).Nonempty then
      max ((nzSupport v).sup' h₂ (fun i ↦ w i / v i))
        ((nzSupport w \ (nzSupport w ∩ nzSupport v)).sup' h₁₂ (fun i ↦ w i))
    else (nzSupport v).sup' h₂ (fun i ↦ w i / v i)
  else 0

theorem bllxMaxRatio_def (w v : Fin n → ℝ) :
    bllxMaxRatio w v =
      if h₂ : (nzSupport v).Nonempty then
        if h₁₂ : (nzSupport w \ (nzSupport w ∩ nzSupport v)).Nonempty then
          max ((nzSupport v).sup' h₂ (fun i ↦ w i / v i))
            ((nzSupport w \ (nzSupport w ∩ nzSupport v)).sup' h₁₂ (fun i ↦ w i))
        else (nzSupport v).sup' h₂ (fun i ↦ w i / v i)
      else 0 := rfl

/-- Bi–Li–Liu–Xiao generalized lower ratio bound `min(w / v)` for nonnegative vectors
`w, v : Fin n → ℝ` using `S₁ = nzSupport w` and `S₂ = nzSupport v` (guarded by `0` when `v = 0`). -/
noncomputable def bllxMinRatio (w v : Fin n → ℝ) : ℝ :=
  if h₂ : (nzSupport v).Nonempty then
    if (nzSupport w \ (nzSupport w ∩ nzSupport v)).Nonempty then 0
    else (nzSupport v).inf' h₂ (fun i ↦ w i / v i)
  else 0

theorem bllxMinRatio_def (w v : Fin n → ℝ) :
    bllxMinRatio w v =
      if h₂ : (nzSupport v).Nonempty then
        if (nzSupport w \ (nzSupport w ∩ nzSupport v)).Nonempty then 0
        else (nzSupport v).inf' h₂ (fun i ↦ w i / v i)
      else 0 := rfl

/-- First branch of `bllxMaxRatio` when `v ≠ 0` and `S₁ \ (S₁ ∩ S₂)` is nonempty. -/
theorem bllxMaxRatio_of_sdiff_nonempty {w v : Fin n → ℝ} (hv : v ≠ 0)
    (h₁₂ : (nzSupport w \ (nzSupport w ∩ nzSupport v)).Nonempty) :
    bllxMaxRatio w v =
      max ((nzSupport v).sup' (nzSupport_nonempty_iff.mpr hv) (fun i ↦ w i / v i))
        ((nzSupport w \ (nzSupport w ∩ nzSupport v)).sup' h₁₂ (fun i ↦ w i)) := by
  have h₂ := nzSupport_nonempty_iff.mpr hv; rw [bllxMaxRatio_def]; split_ifs; rfl
/-- Second branch of `bllxMaxRatio` when `v ≠ 0` and `S₁ \ (S₁ ∩ S₂) = ∅`. -/
theorem bllxMaxRatio_of_sdiff_eq_empty {w v : Fin n → ℝ} (hv : v ≠ 0)
    (h₁₂ : nzSupport w \ (nzSupport w ∩ nzSupport v) = ∅) :
    bllxMaxRatio w v =
      (nzSupport v).sup' (nzSupport_nonempty_iff.mpr hv) (fun i ↦ w i / v i) := by
  have h₂ := nzSupport_nonempty_iff.mpr hv
  have hne : ¬ (nzSupport w \ (nzSupport w ∩ nzSupport v)).Nonempty := by simp [h₁₂]
  rw [bllxMaxRatio_def]; split_ifs; rfl
/-- First branch of `bllxMinRatio` when `v ≠ 0` and `S₁ \ (S₁ ∩ S₂)` is nonempty. -/
theorem bllxMinRatio_of_sdiff_nonempty {w v : Fin n → ℝ} (hv : v ≠ 0)
    (h₁₂ : (nzSupport w \ (nzSupport w ∩ nzSupport v)).Nonempty) :
    bllxMinRatio w v = 0 := by
  have h₂ := nzSupport_nonempty_iff.mpr hv; rw [bllxMinRatio_def]; split_ifs; rfl
/-- Second branch of `bllxMinRatio` when `v ≠ 0` and `S₁ \ (S₁ ∩ S₂) = ∅`. -/
theorem bllxMinRatio_of_sdiff_eq_empty {w v : Fin n → ℝ} (hv : v ≠ 0)
    (h₁₂ : nzSupport w \ (nzSupport w ∩ nzSupport v) = ∅) :
    bllxMinRatio w v =
      (nzSupport v).inf' (nzSupport_nonempty_iff.mpr hv) (fun i ↦ w i / v i) := by
  have h₂ := nzSupport_nonempty_iff.mpr hv
  have hne : ¬ (nzSupport w \ (nzSupport w ∩ nzSupport v)).Nonempty := by simp [h₁₂]
  rw [bllxMinRatio_def]; split_ifs; rfl
/-- When `v > 0` componentwise (`n > 0`), `bllxMaxRatio w v` reduces to `maxVecRatio w v`. -/
theorem bllxMaxRatio_eq_maxVecRatio [NeZero n] (w : Fin n → ℝ) {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) : bllxMaxRatio w v = maxVecRatio w v := by
  have hS₂ : nzSupport v = Finset.univ := by ext i; simp [(hv i).ne']
  have hv_ne : v ≠ 0 := fun h0 ↦ (hv 0).ne' (by simp [h0])
  have h₁₂ : nzSupport w \ (nzSupport w ∩ nzSupport v) = ∅ := by simp [hS₂]
  rw [bllxMaxRatio_of_sdiff_eq_empty hv_ne h₁₂, maxVecRatio_def]; congr 1
/-- When `v > 0` componentwise (`n > 0`), `bllxMinRatio w v` reduces to `minVecRatio w v`. -/
theorem bllxMinRatio_eq_minVecRatio [NeZero n] (w : Fin n → ℝ) {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) : bllxMinRatio w v = minVecRatio w v := by
  have hS₂ : nzSupport v = Finset.univ := by ext i; simp [(hv i).ne']
  have hv_ne : v ≠ 0 := fun h0 ↦ (hv 0).ne' (by simp [h0])
  have h₁₂ : nzSupport w \ (nzSupport w ∩ nzSupport v) = ∅ := by simp [hS₂]
  rw [bllxMinRatio_of_sdiff_eq_empty hv_ne h₁₂, minVecRatio_def]; congr 1

/-- Elementwise positive part `max(x, 0)` of a vector `x : Fin n → ℝ`. -/
noncomputable def posPartVec (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ max (x i) 0
theorem posPartVec_def (x : Fin n → ℝ) : posPartVec x = fun i ↦ max (x i) 0 := rfl
@[simp, grind =] theorem posPartVec_apply (x : Fin n → ℝ) (i : Fin n) :
    posPartVec x i = max (x i) 0 := rfl
/-- `posPartVec x` is entrywise nonnegative. -/
theorem posPartVec_nonneg (x : Fin n → ℝ) : 0 ≤ posPartVec x := fun i ↦ le_max_right (x i) 0
/-- If `x ≥ 0`, `posPartVec x = x`. -/
theorem posPartVec_eq_self {x : Fin n → ℝ} (hx : 0 ≤ x) : posPartVec x = x :=
  funext fun i ↦ max_eq_left (hx i)

/-- Positive-part simplex projection `proj(x) = max(x, 0) / ‖max(x, 0)‖₁`. -/
noncomputable def simplexPosProj (x : Fin n → ℝ) : Fin n → ℝ :=
  (l1Norm (posPartVec x))⁻¹ • posPartVec x
theorem simplexPosProj_def (x : Fin n → ℝ) :
    simplexPosProj x = (l1Norm (posPartVec x))⁻¹ • posPartVec x := rfl
@[simp, grind =] theorem simplexPosProj_apply (x : Fin n → ℝ) (i : Fin n) :
    simplexPosProj x i = (l1Norm (posPartVec x))⁻¹ * max (x i) 0 := rfl
/-- `0 < l1Norm (posPartVec x)` if and only if `x` has at least one strictly positive entry. -/
theorem l1Norm_posPartVec_pos_iff {x : Fin n → ℝ} :
    0 < l1Norm (posPartVec x) ↔ ∃ i : Fin n, 0 < x i := by
  rw [l1Norm_pos_iff]
  constructor
  · intro hne; obtain ⟨i, hi⟩ := exists_coord_ne_zero hne
    exact ⟨i, lt_of_not_ge fun hle ↦ hi (by simp [max_eq_right hle])⟩
  · rintro ⟨i, hi⟩ h0; have hi0 := congrFun h0 i; simp [max_eq_left hi.le, hi.ne'] at hi0
/-- Whenever `onesVec n ⬝ᵥ u = 1`, `1 ≤ l1Norm (posPartVec u)`. -/
theorem one_le_l1Norm_posPartVec_of_dotProduct_onesVec_eq_one {u : Fin n → ℝ}
    (hu : onesVec n ⬝ᵥ u = 1) : 1 ≤ l1Norm (posPartVec u) := by
  rw [l1Norm_eq_dotProduct_onesVec_of_nonneg (posPartVec_nonneg u), ← hu,
    onesVec_dotProduct, onesVec_dotProduct]
  exact Finset.sum_le_sum fun i _ ↦ le_max_left (u i) 0
/-- `simplexPosProj x` is entrywise nonnegative for every `x`. -/
theorem simplexPosProj_nonneg (x : Fin n → ℝ) : 0 ≤ simplexPosProj x :=
  fun i ↦ mul_nonneg (inv_nonneg.mpr (l1Norm_nonneg _)) (le_max_right (x i) 0)
/-- When `x` has at least one positive coordinate, `l1Norm (simplexPosProj x) = 1`. -/
theorem l1Norm_simplexPosProj_eq_one {x : Fin n → ℝ} (hx : ∃ i : Fin n, 0 < x i) :
    l1Norm (simplexPosProj x) = 1 := by
  have hpos := l1Norm_posPartVec_pos_iff.mpr hx
  rw [simplexPosProj_def, l1Norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
/-- When `x` has at least one positive coordinate, `onesVec n ⬝ᵥ simplexPosProj x = 1`. -/
theorem onesVec_dotProduct_simplexPosProj {x : Fin n → ℝ} (hx : ∃ i : Fin n, 0 < x i) :
    onesVec n ⬝ᵥ simplexPosProj x = 1 := by
  rw [← l1Norm_eq_dotProduct_onesVec_of_nonneg (simplexPosProj_nonneg x),
    l1Norm_simplexPosProj_eq_one hx]
/-- `simplexPosProj` fixes every vector `x ≥ 0` with `‖x‖₁ = 1`. -/
theorem simplexPosProj_eq_self {x : Fin n → ℝ} (hx0 : 0 ≤ x) (hx1 : l1Norm x = 1) :
    simplexPosProj x = x := by
  rw [simplexPosProj_def, posPartVec_eq_self hx0, hx1, inv_one, one_smul]

/-- Liu–Li–Vong `ℓ₁` nonexpansiveness of `simplexPosProj`: if `eᵀ u = 1` and `x_star ≥ 0`, then
`‖simplexPosProj u - x_star‖₁ ≤ ‖u - x_star‖₁`. -/
theorem l1Norm_simplexPosProj_sub_le {u x_star : Fin n → ℝ}
    (hu : onesVec n ⬝ᵥ u = 1) (hx_star : 0 ≤ x_star) :
    l1Norm (simplexPosProj u - x_star) ≤ l1Norm (u - x_star) := by
  set p := posPartVec u
  set S := l1Norm p
  set N := ∑ i : Fin n, max (-u i) 0
  have hS1 : 1 ≤ S := one_le_l1Norm_posPartVec_of_dotProduct_onesVec_eq_one hu
  have hS_pos : 0 < S := zero_lt_one.trans_le hS1
  have hS_sum : S = ∑ i : Fin n, max (u i) 0 := by
    simpa [S, p] using l1Norm_eq_dotProduct_onesVec_of_nonneg (posPartVec_nonneg u)
  have hu_decomp (i : Fin n) : u i = max (u i) 0 - max (-u i) 0 := by
    rcases le_total 0 (u i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hSN : S - N = 1 := by
    have hsum : ∑ i : Fin n, u i = S - N := by
      rw [hS_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hu_decomp i
    linarith [onesVec_dotProduct u ▸ hu]
  have hproj_sub : l1Norm (simplexPosProj u - p) = N := by
    have hvec : simplexPosProj u - p = (S⁻¹ - 1) • p := by
      ext i; simp [simplexPosProj_apply, p, S, sub_mul]
    rw [hvec, l1Norm_smul, abs_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ hS1))]
    calc -(S⁻¹ - 1) * S = S - S⁻¹ * S := by ring
      _ = S - 1 := by rw [inv_mul_cancel₀ hS_pos.ne']
      _ = N := by linarith
  have habs_decomp (i : Fin n) : |u i - x_star i| = |p i - x_star i| + max (-u i) 0 := by
    have hxs : 0 ≤ x_star i := hx_star i
    rcases le_total 0 (u i) with h | h
    · simp [p, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp only [p, posPartVec_apply, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub,
        abs_neg, abs_of_nonneg hxs, abs_of_nonpos (by linarith : u i - x_star i ≤ 0)]
      ring
  have hnorm_decomp : l1Norm (u - x_star) = l1Norm (p - x_star) + N := by
    simp only [l1Norm_def, Pi.sub_apply, N, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ habs_decomp i
  calc l1Norm (simplexPosProj u - x_star)
      = l1Norm ((simplexPosProj u - p) + (p - x_star)) := by rw [sub_add_sub_cancel]
    _ ≤ l1Norm (simplexPosProj u - p) + l1Norm (p - x_star) := l1Norm_add_le _ _
    _ = l1Norm (u - x_star) := by linarith [hproj_sub, hnorm_decomp]

end RatioAndProjection

end CubicTensor

end Papers.arxiv_2207_07772

