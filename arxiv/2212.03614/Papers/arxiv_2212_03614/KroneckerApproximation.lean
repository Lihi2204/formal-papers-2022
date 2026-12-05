/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, Espen Sande, Annalisa Buffa,
   "A mathematical theory for mass lumping and its generalization with applications to
   isogeometric analysis", arXiv:2212.03614 (v1), https://arxiv.org/abs/2212.03614, DOI:
   https://doi.org/10.1016/j.cma.2023.116033. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import Papers.arxiv_2212_03614.KroneckerRearrangement
public import Papers.arxiv_2212_03614.MultidimensionalPrecond

import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Nearest Kronecker Product Approximation, Two-Level Preconditioning, and 3D Rearrangement

Formalization of Algorithm 2 (sign-oriented rank-one nearest Kronecker product approximation and
two-level banded lumped mass preconditioning), exact Frobenius and Hoffman–Wielandt eigenvalue
approximation errors, and the 3D tensor rearrangement `\mathcal{R}` preserving Frobenius norm.

## Main declarations

- **Algorithm 2 and two-level NKP preconditioning**:
  `Papers.arxiv_2212_03614.nkpUnvec`,
  `Papers.arxiv_2212_03614.nkpModeSign`,
  `Papers.arxiv_2212_03614.orderedCompactSVD_posDef_and_nearestKronecker`,
  `Papers.arxiv_2212_03614.nkpFactorLeft`,
  `Papers.arxiv_2212_03614.nkpFactorRight`,
  `Papers.arxiv_2212_03614.nkpRankOneApprox`,
  `Papers.arxiv_2212_03614.PosDef.nkpFactorLeft`,
  `Papers.arxiv_2212_03614.PosDef.nkpFactorRight`,
  `Papers.arxiv_2212_03614.PosDef.nkpRankOneApprox`,
  `Papers.arxiv_2212_03614.isNearestKroneckerPair_nkpFactor`,
  `Papers.arxiv_2212_03614.twoLevelNkpPrecond`,
  `Papers.arxiv_2212_03614.frobenius_norm_sub_nkpRankOneApprox_sq`,
  `Papers.arxiv_2212_03614.sum_sq_eigenvalues_sub_nkpRankOneApprox_le`,
  `Papers.arxiv_2212_03614.twoLevelNkpPrecond_spectral_bounds`,
  `Papers.arxiv_2212_03614.twoLevelNkpPrecond_nkpRankOneApprox_spectral_bounds`.
- **3D rearrangement (`Section 4.2`)**:
  `Papers.arxiv_2212_03614.nkpRearrange3D`,
  `Papers.arxiv_2212_03614.nkpRearrange3D_kronecker`,
  `Papers.arxiv_2212_03614.frobeniusNorm_nkpRearrange3D`,
  `Papers.arxiv_2212_03614.nkpObjective3D_eq_frobeniusNorm_nkpRearrange3D`.

## Source correspondence

Corresponds to `Article.tex` (`arXiv:2212.03614v1`), Section 4.1
(`algo: Low_rank_approx`, error analysis) and Section 4.2 (`se: KP_approx_3D`):
- Algorithm 2 & two-level preconditioner: `nkpModeSign`,
  `orderedCompactSVD_posDef_and_nearestKronecker`, `nkpFactorLeft`, `nkpFactorRight`,
  `nkpRankOneApprox`, `PosDef.nkpFactorLeft`, `PosDef.nkpFactorRight`, `PosDef.nkpRankOneApprox`,
  `isNearestKroneckerPair_nkpFactor`, `twoLevelNkpPrecond`, `twoLevelNkpPrecond_spectral_bounds`,
  `twoLevelNkpPrecond_nkpRankOneApprox_spectral_bounds`.
- Frobenius truncation error and Hoffman–Wielandt bound (`Horn–Johnson Cor. 6.3.8`):
  `frobenius_norm_sub_nkpRankOneApprox_sq`, `sum_sq_eigenvalues_sub_nkpRankOneApprox_le`.
- Section 4.2 3D rearrangement: `nkpRearrange3D`, `nkpRearrange3D_kronecker`,
  `frobeniusNorm_nkpRearrange3D`, `nkpObjective3D_eq_frobeniusNorm_nkpRearrange3D`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_03614

open Matrix
open scoped Matrix ComplexOrder Kronecker InnerProductSpace MatrixOrder

/-! ### 1. Rank-One Kronecker Approximation, Frobenius Error, and Hoffman–Wielandt Bound -/

section AlgorithmTwoAndError

open scoped Matrix.Norms.Frobenius

/-- Unvectorization inverse to `nkpVec ℝ n n`: reshapes a vector `v : Fin (n * n) → ℝ` into a
square `n × n` real matrix. -/
def nkpUnvec (n : ℕ) (v : Fin (n * n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (nkpVec ℝ n n).symm v

/-- Definitional unfolding of `nkpUnvec`. -/
theorem nkpUnvec_def (n : ℕ) (v : Fin (n * n) → ℝ) :
    nkpUnvec n v = (nkpVec ℝ n n).symm v := by rfl

@[simp]
theorem nkpVec_nkpUnvec (n : ℕ) (v : Fin (n * n) → ℝ) :
    nkpVec ℝ n n (nkpUnvec n v) = v :=
  (nkpVec ℝ n n).apply_symm_apply v

@[simp]
theorem nkpUnvec_nkpVec (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    nkpUnvec n (nkpVec ℝ n n B) = B :=
  (nkpVec ℝ n n).symm_apply_apply B

@[simp]
theorem nkpUnvec_apply {n : ℕ} (v : Fin (n * n) → ℝ) (i j : Fin n) :
    nkpUnvec n v i j = v (finProdFinEquiv (j, i)) := by
  have h := congrFun (nkpVec_nkpUnvec n v) (finProdFinEquiv (j, i))
  simpa only [nkpVec_finProdFinEquiv] using h

@[simp]
theorem nkpUnvec_add {n : ℕ} (u v : Fin (n * n) → ℝ) :
    nkpUnvec n (u + v) = nkpUnvec n u + nkpUnvec n v :=
  map_add (nkpVec ℝ n n).symm u v

@[simp]
theorem nkpUnvec_smul {n : ℕ} (c : ℝ) (v : Fin (n * n) → ℝ) :
    nkpUnvec n (c • v) = c • nkpUnvec n v :=
  map_smul (nkpVec ℝ n n).symm c v

/-- Linearity of `nkpUnvec` over finite sums. -/
theorem nkpUnvec_sum {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → Fin (n * n) → ℝ) :
    nkpUnvec n (∑ k ∈ s, f k) = ∑ k ∈ s, nkpUnvec n (f k) :=
  map_sum (nkpVec ℝ n n).symm f s

/-- Flattened rearrangement of a block-indexed matrix
`M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ` to `Matrix (Fin (n₁ * n₁)) (Fin (n₂ * n₂)) ℝ`. -/
def nkpRearrangeFlat {n₁ n₂ : ℕ} (M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) :
    Matrix (Fin (n₁ * n₁)) (Fin (n₂ * n₂)) ℝ :=
  (nkpRearrange ℝ (Fin n₁) (Fin n₂) (Fin n₁) (Fin n₂) M).reindex finProdFinEquiv finProdFinEquiv

/-- Definitional unfolding of `nkpRearrangeFlat`. -/
theorem nkpRearrangeFlat_def {n₁ n₂ : ℕ} (M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) :
    nkpRearrangeFlat M =
      (nkpRearrange ℝ (Fin n₁) (Fin n₂) (Fin n₁) (Fin n₂) M).reindex
        finProdFinEquiv finProdFinEquiv := by rfl

/-- `nkpRearrangeFlat (B ⊗ₖ C) = vec(B) vec(C)ᵀ`. -/
@[simp]
theorem nkpRearrangeFlat_kronecker {n₁ n₂ : ℕ}
    (B : Matrix (Fin n₁) (Fin n₁) ℝ) (C : Matrix (Fin n₂) (Fin n₂) ℝ) :
    nkpRearrangeFlat (B ⊗ₖ C) = Matrix.vecMulVec (nkpVec ℝ n₁ n₁ B) (nkpVec ℝ n₂ n₂ C) := by
  ext p q
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨l, k⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp [nkpRearrangeFlat_def, Matrix.vecMulVec_apply]

/-- Additivity of `nkpRearrangeFlat`. -/
theorem nkpRearrangeFlat_add {n₁ n₂ : ℕ}
    (M₁ M₂ : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) :
    nkpRearrangeFlat (M₁ + M₂) = nkpRearrangeFlat M₁ + nkpRearrangeFlat M₂ := by
  ext p q
  simp [nkpRearrangeFlat_def]

/-- Subtraction compatibility of `nkpRearrangeFlat`. -/
theorem nkpRearrangeFlat_sub {n₁ n₂ : ℕ}
    (M₁ M₂ : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) :
    nkpRearrangeFlat (M₁ - M₂) = nkpRearrangeFlat M₁ - nkpRearrangeFlat M₂ := by
  ext p q
  simp [nkpRearrangeFlat_def]

/-- Scalar multiplication compatibility of `nkpRearrangeFlat`. -/
theorem nkpRearrangeFlat_smul {n₁ n₂ : ℕ} (c : ℝ)
    (M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) :
    nkpRearrangeFlat (c • M) = c • nkpRearrangeFlat M := by
  ext p q
  simp [nkpRearrangeFlat_def]

/-- Linearity of `nkpRearrangeFlat` over finite sums. -/
theorem nkpRearrangeFlat_sum {ι : Type*} {n₁ n₂ : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) :
    nkpRearrangeFlat (∑ k ∈ s, f k) = ∑ k ∈ s, nkpRearrangeFlat (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext p q; simp [nkpRearrangeFlat_def]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, nkpRearrangeFlat_add, ih, Finset.sum_insert ha]

/-- Injectivity of `nkpRearrangeFlat`. -/
theorem nkpRearrangeFlat_injective {n₁ n₂ : ℕ} :
    Function.Injective (@nkpRearrangeFlat n₁ n₂) := by
  intro M₁ M₂ h
  have h1 : nkpRearrange ℝ (Fin n₁) (Fin n₂) (Fin n₁) (Fin n₂) M₁ =
      nkpRearrange ℝ (Fin n₁) (Fin n₂) (Fin n₁) (Fin n₂) M₂ := by
    have := congrArg (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm) h
    simpa [nkpRearrangeFlat_def] using this
  exact (nkpRearrange ℝ (Fin n₁) (Fin n₂) (Fin n₁) (Fin n₂)).injective h1

/-- Exact Frobenius inner-product preservation under `nkpRearrangeFlat`. -/
theorem frobenius_inner_nkpRearrangeFlat {n₁ n₂ : ℕ}
    (M₁ M₂ : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) :
    ⟪nkpRearrangeFlat M₁, nkpRearrangeFlat M₂⟫_ℝ = ⟪M₁, M₂⟫_ℝ := by
  rw [← frobenius_inner_nkpRearrange (l₁ := Fin n₁) (l₂ := Fin n₂) (r₁ := Fin n₁) (r₂ := Fin n₂)
    M₁ M₂]
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, nkpRearrangeFlat_def, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm).sum_comp
    (fun x ↦ nkpRearrange ℝ (Fin n₁) (Fin n₂) (Fin n₁) (Fin n₂) M₁ x.1 x.2 *
      nkpRearrange ℝ (Fin n₁) (Fin n₂) (Fin n₁) (Fin n₂) M₂ x.1 x.2)

/-- Exact Frobenius norm preservation under `nkpRearrangeFlat`. -/
theorem frobenius_norm_nkpRearrangeFlat {n₁ n₂ : ℕ}
    (M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) :
    ‖nkpRearrangeFlat M‖ = ‖M‖ := by
  have hsq : ‖nkpRearrangeFlat M‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      frobenius_inner_nkpRearrangeFlat]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Sign orientation (`+1` or `-1`) of a reshaped singular-vector matrix `U`, chosen so that the
`(0, 0)` diagonal entry is nonnegative when `0 < n`. -/
def nkpModeSign {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : 0 < n then
    if 0 ≤ U ⟨0, h⟩ ⟨0, h⟩ then 1 else -1
  else 1

/-- `nkpModeSign U` is always `1` or `-1`. -/
theorem nkpModeSign_eq_one_or_neg_one {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    nkpModeSign U = 1 ∨ nkpModeSign U = -1 := by
  unfold nkpModeSign; split_ifs <;> simp

@[simp]
theorem nkpModeSign_mul_self {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    nkpModeSign U * nkpModeSign U = 1 := by
  rcases nkpModeSign_eq_one_or_neg_one U with h | h <;> rw [h] <;> norm_num

/-- Whenever `\varepsilon U` is positive definite (`0 < n`, `\varepsilon \in \{1, -1\}`),
`nkpModeSign U` recovers `\varepsilon`. -/
theorem nkpModeSign_eq_of_posDef {n : ℕ} (hn : 0 < n) {U : Matrix (Fin n) (Fin n) ℝ}
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hpd : (ε • U).PosDef) :
    nkpModeSign U = ε := by
  have hdiag := hpd.diag_pos (i := ⟨0, hn⟩)
  simp only [Matrix.smul_apply, smul_eq_mul] at hdiag
  rw [nkpModeSign, dite_eq_left_of_eq_true (eq_true hn)]
  rcases hε with rfl | rfl
  · rw [one_mul] at hdiag; simp [hdiag.le]
  · have hlt : U ⟨0, hn⟩ ⟨0, hn⟩ < 0 := by linarith
    simp [not_le.mpr hlt]

private lemma dotProduct_nkpVec_self {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    nkpVec ℝ n n X ⬝ᵥ nkpVec ℝ n n X = ‖X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, dotProduct,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [nkpVec_finProdFinEquiv]
  exact Finset.sum_comm

private lemma inner_smul_vecMulVec {m₁ m₂ : ℕ} (a b : ℝ) (u x : Fin m₁ → ℝ) (v y : Fin m₂ → ℝ) :
    ⟪a • Matrix.vecMulVec u v, b • Matrix.vecMulVec x y⟫_ℝ = a * b * (u ⬝ᵥ x) * (v ⬝ᵥ y) := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, dotProduct]
  calc
    ∑ i, ∑ l, a * (u i * v l) * (b * (x i * y l))
        = ∑ i, a * b * (u i * x i) * ∑ l, v l * y l := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = a * b * (∑ i, u i * x i) * (∑ l, v l * y l) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]

private theorem sum_sq_dotProduct_col_le {m r : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ}
    (hQ : Q.IsOrthonormalCols) (x : Fin m → ℝ) :
    ∑ k : Fin r, ((fun p ↦ Q p k) ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ x := by
  set a : Fin r → ℝ := fun k ↦ (fun p ↦ Q p k) ⬝ᵥ x
  have hQa : x ⬝ᵥ (Q *ᵥ a) = a ⬝ᵥ a := by
    simp only [a, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hQaQa : (Q *ᵥ a) ⬝ᵥ (Q *ᵥ a) = a ⬝ᵥ a := by
    have h1 : (Q *ᵥ a) ⬝ᵥ (Q *ᵥ a) = ∑ k₁, ∑ k₂, a k₁ * a k₂ * ((Q.transpose * Q) k₁ k₂) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring
    rw [h1, Matrix.isOrthonormalCols_iff.mp hQ]
    simp [dotProduct, Matrix.one_apply]
  have hnn : 0 ≤ (x - Q *ᵥ a) ⬝ᵥ (x - Q *ᵥ a) :=
    Finset.sum_nonneg fun p _ ↦ mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (Q *ᵥ a) x, hQa,
    hQaQa] at hnn
  have ha_sq : ∑ k : Fin r, ((fun p ↦ Q p k) ⬝ᵥ x) ^ 2 = a ⬝ᵥ a := by
    simp [a, dotProduct, sq]
  linarith

private theorem frobenius_inner_smul_right {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (r : ℝ) (A B : Matrix ι₁ ι₂ ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Ordered compact SVD positive-definiteness and nearest Kronecker product theorem** (from
Van Loan & Pitsianis 1993, Theorem 5.8): for any symmetric positive-definite `M` on
`Fin n₁ × Fin n₂` (`0 < n₁, 0 < n₂`) and any ordered compact SVD `D` of `\mathcal{R}(M)`
(`Antitone D.s`, `0 < r`), the leading singular value `D.s 0` is strictly positive, the
sign-oriented leading reshaped modes `\varepsilon U_1` and `\varepsilon V_1`
(`\varepsilon = \mathrm{nkpModeSign}(U_1)`) are both symmetric positive definite, and
`(\sqrt{\sigma_1} \varepsilon U_1, \sqrt{\sigma_1} \varepsilon V_1)` is a nearest Kronecker
product pair for `M`. -/
theorem orderedCompactSVD_posDef_and_nearestKronecker {n₁ n₂ r : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hr : 0 < r)
    {M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ} (hM : M.PosDef)
    {D : CompactSVD (n₁ * n₁) (n₂ * n₂) r}
    (hD : D.IsCompactSVD (nkpRearrangeFlat M)) (hD_anti : Antitone D.s) :
    let z0 : Fin r := ⟨0, hr⟩
    let U₁ := nkpUnvec n₁ (fun p ↦ D.U p z0)
    let V₁ := nkpUnvec n₂ (fun q ↦ D.V q z0)
    let ε := nkpModeSign U₁
    0 < D.s z0 ∧
    (ε • U₁).PosDef ∧
    (ε • V₁).PosDef ∧
    IsNearestKroneckerPair M
      (Real.sqrt (D.s z0) • (ε • U₁)) (Real.sqrt (D.s z0) • (ε • V₁)) := by
  let z0 : Fin r := ⟨0, hr⟩
  let u₀ : Fin (n₁ * n₁) → ℝ := fun p ↦ D.U p z0
  let v₀ : Fin (n₂ * n₂) → ℝ := fun q ↦ D.V q z0
  let U₁ := nkpUnvec n₁ u₀
  let V₁ := nkpUnvec n₂ v₀
  let ε := nkpModeSign U₁
  have hz0_le : ∀ k : Fin r, z0 ≤ k := fun k ↦ Fin.mk_le_mk.mpr (Nat.zero_le k.1)
  have hσ_pos : 0 < D.s z0 := by
    by_contra hle
    push Not at hle
    have hs_zero : ∀ k : Fin r, D.s k = 0 := fun k ↦
      le_antisymm ((hD_anti (hz0_le k)).trans hle) (hD.2.2.1 k)
    have hRM_zero : nkpRearrangeFlat M = 0 := by
      rw [hD.eq_sum_smul_vecMulVec]
      simp [hs_zero]
    have hdiag := hM.diag_pos (i := (⟨0, hn₁⟩, ⟨0, hn₂⟩))
    have hzero := congrFun (congrFun hRM_zero (finProdFinEquiv (⟨0, hn₁⟩, ⟨0, hn₁⟩)))
      (finProdFinEquiv (⟨0, hn₂⟩, ⟨0, hn₂⟩))
    simp only [nkpRearrangeFlat_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, nkpRearrange_apply, Matrix.zero_apply] at hzero
    linarith
  have hU₁_norm : ‖U₁‖ = 1 := by
    have hsq : ‖U₁‖ ^ 2 = 1 := by
      rw [← dotProduct_nkpVec_self U₁, nkpVec_nkpUnvec, hD.dotProduct_col_U z0 z0]
      simp
    nlinarith [norm_nonneg U₁]
  have hV₁_norm : ‖V₁‖ = 1 := by
    have hsq : ‖V₁‖ ^ 2 = 1 := by
      rw [← dotProduct_nkpVec_self V₁, nkpVec_nkpUnvec, hD.dotProduct_col_V z0 z0]
      simp
    nlinarith [norm_nonneg V₁]
  have hatt : ⟪M, U₁ ⊗ₖ V₁⟫_ℝ = D.s z0 := by
    rw [← frobenius_inner_nkpRearrangeFlat, hD.eq_sum_smul_vecMulVec, nkpRearrangeFlat_kronecker,
      nkpVec_nkpUnvec, nkpVec_nkpUnvec, sum_inner]
    calc
      ∑ k : Fin r, ⟪D.s k • Matrix.vecMulVec (fun p ↦ D.U p k) (fun q ↦ D.V q k),
          Matrix.vecMulVec u₀ v₀⟫_ℝ
          = ∑ k : Fin r, if k = z0 then D.s z0 else 0 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have h1 := inner_smul_vecMulVec (D.s k) 1 (fun p ↦ D.U p k) u₀ (fun q ↦ D.V q k) v₀
            rw [one_smul, mul_one] at h1
            rw [h1, hD.dotProduct_col_U k z0, hD.dotProduct_col_V k z0]
            by_cases hk : k = z0 <;> simp [hk]
      _ = D.s z0 := by simp
  have hmax : ∀ (X : Matrix (Fin n₁) (Fin n₁) ℝ) (Y : Matrix (Fin n₂) (Fin n₂) ℝ),
      ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ⟪M, X ⊗ₖ Y⟫_ℝ ≤ D.s z0 := by
    intro X Y hX hY
    let x := nkpVec ℝ n₁ n₁ X
    let y := nkpVec ℝ n₂ n₂ Y
    have hx_le : ∑ k : Fin r, ((fun p ↦ D.U p k) ⬝ᵥ x) ^ 2 ≤ 1 :=
      (sum_sq_dotProduct_col_le hD.1 x).trans
        ((dotProduct_nkpVec_self X).trans_le (by nlinarith [norm_nonneg X]))
    have hy_le : ∑ k : Fin r, ((fun q ↦ D.V q k) ⬝ᵥ y) ^ 2 ≤ 1 :=
      (sum_sq_dotProduct_col_le hD.2.1 y).trans
        ((dotProduct_nkpVec_self Y).trans_le (by nlinarith [norm_nonneg Y]))
    have hterm : ∀ k : Fin r,
        D.s k * ((fun p ↦ D.U p k) ⬝ᵥ x) * ((fun q ↦ D.V q k) ⬝ᵥ y) ≤
          (D.s z0 / 2) * (((fun p ↦ D.U p k) ⬝ᵥ x) ^ 2 + ((fun q ↦ D.V q k) ⬝ᵥ y) ^ 2) := by
      intro k
      set α := (fun p ↦ D.U p k) ⬝ᵥ x
      set β := (fun q ↦ D.V q k) ⬝ᵥ y
      have hs_nn : 0 ≤ D.s k := hD.2.2.1 k
      have hs_le : D.s k ≤ D.s z0 := hD_anti (hz0_le k)
      have hab : α * β ≤ |α| * |β| := by rw [← abs_mul]; exact le_abs_self _
      have hsq : 2 * (|α| * |β|) ≤ α ^ 2 + β ^ 2 := by
        nlinarith [sq_nonneg (|α| - |β|), sq_abs α, sq_abs β]
      have h1 : D.s k * (α * β) ≤ D.s k * (|α| * |β|) :=
        mul_le_mul_of_nonneg_left hab hs_nn
      have h2 : D.s k * (|α| * |β|) ≤ D.s z0 * (|α| * |β|) :=
        mul_le_mul_of_nonneg_right hs_le (mul_nonneg (abs_nonneg α) (abs_nonneg β))
      linarith [mul_le_mul_of_nonneg_left hsq hσ_pos.le]
    rw [← frobenius_inner_nkpRearrangeFlat, hD.eq_sum_smul_vecMulVec, nkpRearrangeFlat_kronecker,
      sum_inner]
    calc
      ∑ k : Fin r, ⟪D.s k • Matrix.vecMulVec (fun p ↦ D.U p k) (fun q ↦ D.V q k),
          Matrix.vecMulVec x y⟫_ℝ
          = ∑ k : Fin r, D.s k * ((fun p ↦ D.U p k) ⬝ᵥ x) * ((fun q ↦ D.V q k) ⬝ᵥ y) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simpa only [one_smul, mul_one] using
              inner_smul_vecMulVec (D.s k) 1 (fun p ↦ D.U p k) x (fun q ↦ D.V q k) y
      _ ≤ ∑ k : Fin r,
            (D.s z0 / 2) * (((fun p ↦ D.U p k) ⬝ᵥ x) ^ 2 + ((fun q ↦ D.V q k) ⬝ᵥ y) ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (D.s z0 / 2) *
            ((∑ k : Fin r, ((fun p ↦ D.U p k) ⬝ᵥ x) ^ 2) +
              (∑ k : Fin r, ((fun q ↦ D.V q k) ⬝ᵥ y) ^ 2)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ D.s z0 := by nlinarith [hσ_pos]
  obtain ⟨ε', hε', hU_pd, hV_pd⟩ :=
    unit_maximizer_posDef_up_to_sign hn₁ hn₂ hM hσ_pos hmax hU₁_norm hV₁_norm hatt
  have hε_eq : ε = ε' := nkpModeSign_eq_of_posDef hn₁ hε' hU_pd
  rw [← hε_eq] at hU_pd hV_pd
  refine ⟨hσ_pos, hU_pd, hV_pd, isNearestKroneckerPair_def _ _ _ |>.mpr fun X Y ↦ ?_⟩
  have hprod : (Real.sqrt (D.s z0) • (ε • U₁)) ⊗ₖ (Real.sqrt (D.s z0) • (ε • V₁)) =
      D.s z0 • (U₁ ⊗ₖ V₁) := by
    rw [smul_smul, smul_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    congr 1
    calc
      (Real.sqrt (D.s z0) * ε) * (Real.sqrt (D.s z0) * ε)
          = (Real.sqrt (D.s z0) * Real.sqrt (D.s z0)) * (ε * ε) := by ring
      _ = D.s z0 := by rw [Real.mul_self_sqrt hσ_pos.le, nkpModeSign_mul_self, mul_one]
  rw [nkpObjective_def, nkpObjective_def, hprod]
  have hinner_le : ⟪M, X ⊗ₖ Y⟫_ℝ ≤ D.s z0 * (‖X‖ * ‖Y‖) := by
    by_cases hX0 : X = 0
    · subst hX0; simp
    by_cases hY0 : Y = 0
    · subst hY0; simp
    have hXn : 0 < ‖X‖ := norm_pos_iff.mpr hX0
    have hYn : 0 < ‖Y‖ := norm_pos_iff.mpr hY0
    have hXu : ‖‖X‖⁻¹ • X‖ ≤ 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hXn.le),
      inv_mul_cancel₀ hXn.ne']
    have hYu : ‖‖Y‖⁻¹ • Y‖ ≤ 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hYn.le),
      inv_mul_cancel₀ hYn.ne']
    have hm := hmax (‖X‖⁻¹ • X) (‖Y‖⁻¹ • Y) hXu hYu
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      frobenius_inner_smul_right] at hm
    have hpos : 0 < ‖X‖ * ‖Y‖ := mul_pos hXn hYn
    have hm' := mul_le_mul_of_nonneg_left hm hpos.le
    calc
      ⟪M, X ⊗ₖ Y⟫_ℝ = (‖X‖ * ‖Y‖) * ((‖X‖⁻¹ * ‖Y‖⁻¹) * ⟪M, X ⊗ₖ Y⟫_ℝ) := by
        field_simp [hXn.ne', hYn.ne']
      _ ≤ (‖X‖ * ‖Y‖) * D.s z0 := hm'
      _ = D.s z0 * (‖X‖ * ‖Y‖) := mul_comm _ _
  have hlhs : ‖M - D.s z0 • (U₁ ⊗ₖ V₁)‖ ^ 2 = ‖M‖ ^ 2 - D.s z0 ^ 2 := by
    have hUV : ‖U₁ ⊗ₖ V₁‖ ^ 2 = 1 := by
      rw [Matrix.frobenius_norm_sq_kronecker, hU₁_norm, hV₁_norm]; norm_num
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hUV, mul_one,
      frobenius_inner_smul_right, hatt]
    ring
  have hrhs : ‖M‖ ^ 2 - D.s z0 ^ 2 ≤ ‖M - X ⊗ₖ Y‖ ^ 2 := by
    rw [norm_sub_sq_real, Matrix.frobenius_norm_sq_kronecker]
    nlinarith [sq_nonneg (‖X‖ * ‖Y‖ - D.s z0), hinner_le]
  exact le_of_sq_le_sq (hlhs.trans_le hrhs) (norm_nonneg _)

/-- Sign-oriented left factor matrix `B = \varepsilon \sqrt{\sigma_1} \mathrm{unvec}(u_1)` extracted
from the leading singular triplet of `\mathcal{R}(M)` (or `0` when `n₁ = 0` or `n₂ = 0`). -/
def nkpFactorLeft {n₁ n₂ : ℕ} (M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) :
    Matrix (Fin n₁) (Fin n₁) ℝ :=
  if h : 0 < min (n₁ * n₁) (n₂ * n₂) then
    let D := Matrix.canonicalThinSVD (nkpRearrangeFlat M)
    let U₁ := nkpUnvec n₁ (fun i ↦ D.U i ⟨0, h⟩)
    (nkpModeSign U₁ * Real.sqrt (D.s ⟨0, h⟩)) • U₁
  else 0

/-- Explicit formula for `nkpFactorLeft M` when `0 < min (n₁ * n₁) (n₂ * n₂)`. -/
theorem nkpFactorLeft_of_pos {n₁ n₂ : ℕ} (h0 : 0 < min (n₁ * n₁) (n₂ * n₂))
    (M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) :
    nkpFactorLeft M =
      (nkpModeSign
          (nkpUnvec n₁ (fun i ↦ (Matrix.canonicalThinSVD (nkpRearrangeFlat M)).U i ⟨0, h0⟩)) *
        Real.sqrt ((Matrix.canonicalThinSVD (nkpRearrangeFlat M)).s ⟨0, h0⟩)) •
        nkpUnvec n₁ (fun i ↦ (Matrix.canonicalThinSVD (nkpRearrangeFlat M)).U i ⟨0, h0⟩) := by
  simp [nkpFactorLeft, h0]

/-- Sign-oriented right factor matrix `C = \varepsilon \sqrt{\sigma_1} \mathrm{unvec}(v_1)`
extracted from the leading singular triplet of `\mathcal{R}(M)` using the common orientation sign
`\varepsilon = \mathrm{nkpModeSign}(\mathrm{unvec}(u_1))` (or `0` when `n₁ = 0` or `n₂ = 0`). -/
def nkpFactorRight {n₁ n₂ : ℕ} (M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) :
    Matrix (Fin n₂) (Fin n₂) ℝ :=
  if h : 0 < min (n₁ * n₁) (n₂ * n₂) then
    let D := Matrix.canonicalThinSVD (nkpRearrangeFlat M)
    let U₁ := nkpUnvec n₁ (fun i ↦ D.U i ⟨0, h⟩)
    let V₁ := nkpUnvec n₂ (fun j ↦ D.V j ⟨0, h⟩)
    (nkpModeSign U₁ * Real.sqrt (D.s ⟨0, h⟩)) • V₁
  else 0

/-- Explicit formula for `nkpFactorRight M` when `0 < min (n₁ * n₁) (n₂ * n₂)`. -/
theorem nkpFactorRight_of_pos {n₁ n₂ : ℕ} (h0 : 0 < min (n₁ * n₁) (n₂ * n₂))
    (M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) :
    nkpFactorRight M =
      (nkpModeSign
          (nkpUnvec n₁ (fun i ↦ (Matrix.canonicalThinSVD (nkpRearrangeFlat M)).U i ⟨0, h0⟩)) *
        Real.sqrt ((Matrix.canonicalThinSVD (nkpRearrangeFlat M)).s ⟨0, h0⟩)) •
        nkpUnvec n₂ (fun j ↦ (Matrix.canonicalThinSVD (nkpRearrangeFlat M)).V j ⟨0, h0⟩) := by
  simp [nkpFactorRight, h0]

/-- Rank-one nearest Kronecker product approximation `\tilde{M} = B \otimes C` built from the
leading singular triplet of `\mathcal{R}(M)`. -/
def nkpRankOneApprox {n₁ n₂ : ℕ} (M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) :
    Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
  nkpFactorLeft M ⊗ₖ nkpFactorRight M

/-- Definitional unfolding of `nkpRankOneApprox`. -/
theorem nkpRankOneApprox_def {n₁ n₂ : ℕ} (M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) :
    nkpRankOneApprox M = nkpFactorLeft M ⊗ₖ nkpFactorRight M := by rfl

/-- Positive definiteness of the left NKP factor `nkpFactorLeft M` for symmetric positive-definite
`M` (`0 < n₁, 0 < n₂`). -/
theorem PosDef.nkpFactorLeft {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ} (hM : M.PosDef) :
    (nkpFactorLeft M).PosDef := by
  have h0 : 0 < min (n₁ * n₁) (n₂ * n₂) := lt_min (Nat.mul_pos hn₁ hn₁) (Nat.mul_pos hn₂ hn₂)
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD (nkpRearrangeFlat M)
  obtain ⟨hs₀, hU_pd, -, -⟩ :=
    orderedCompactSVD_posDef_and_nearestKronecker hn₁ hn₂ h0 hM hD.1 hD.2
  rw [nkpFactorLeft_of_pos h0 M, mul_comm, mul_smul]
  exact hU_pd.smul (Real.sqrt_pos.mpr hs₀)

/-- Positive definiteness of the right NKP factor `nkpFactorRight M` for symmetric positive-definite
`M` (`0 < n₁, 0 < n₂`). -/
theorem PosDef.nkpFactorRight {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ} (hM : M.PosDef) :
    (nkpFactorRight M).PosDef := by
  have h0 : 0 < min (n₁ * n₁) (n₂ * n₂) := lt_min (Nat.mul_pos hn₁ hn₁) (Nat.mul_pos hn₂ hn₂)
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD (nkpRearrangeFlat M)
  obtain ⟨hs₀, -, hV_pd, -⟩ :=
    orderedCompactSVD_posDef_and_nearestKronecker hn₁ hn₂ h0 hM hD.1 hD.2
  rw [nkpFactorRight_of_pos h0 M, mul_comm, mul_smul]
  exact hV_pd.smul (Real.sqrt_pos.mpr hs₀)

/-- Positive definiteness of `nkpRankOneApprox M` for every symmetric positive-definite `M`. -/
theorem PosDef.nkpRankOneApprox {n₁ n₂ : ℕ}
    {M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ} (hM : M.PosDef) :
    (nkpRankOneApprox M).PosDef := by
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · rw [Subsingleton.elim (Papers.arxiv_2212_03614.nkpRankOneApprox M) 1]
    exact Matrix.PosDef.one
  rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
  · rw [Subsingleton.elim (Papers.arxiv_2212_03614.nkpRankOneApprox M) 1]
    exact Matrix.PosDef.one
  exact (PosDef.nkpFactorLeft hn₁ hn₂ hM).kronecker (PosDef.nkpFactorRight hn₁ hn₂ hM)

/-- Global nearest Kronecker product optimality of `(nkpFactorLeft M, nkpFactorRight M)` for
symmetric positive-definite `M`. -/
theorem isNearestKroneckerPair_nkpFactor {n₁ n₂ : ℕ}
    {M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ} (hM : M.PosDef) :
    IsNearestKroneckerPair M (nkpFactorLeft M) (nkpFactorRight M) := by
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · rw [isNearestKroneckerPair_def]
    intro X Y; simp [nkpObjective_def, Subsingleton.elim (nkpFactorLeft M ⊗ₖ nkpFactorRight M)
      (X ⊗ₖ Y)]
  rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
  · rw [isNearestKroneckerPair_def]
    intro X Y; simp [nkpObjective_def, Subsingleton.elim (nkpFactorLeft M ⊗ₖ nkpFactorRight M)
      (X ⊗ₖ Y)]
  have h0 : 0 < min (n₁ * n₁) (n₂ * n₂) := lt_min (Nat.mul_pos hn₁ hn₁) (Nat.mul_pos hn₂ hn₂)
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD (nkpRearrangeFlat M)
  obtain ⟨-, -, -, hNKP⟩ :=
    orderedCompactSVD_posDef_and_nearestKronecker hn₁ hn₂ h0 hM hD.1 hD.2
  rw [nkpFactorLeft_of_pos h0 M, nkpFactorRight_of_pos h0 M,
    mul_comm (nkpModeSign _), mul_smul, mul_smul]
  exact hNKP

/-- Two-level preconditioner `\tilde{P}_{ij} = \tilde{P}_{1,i} \otimes \tilde{P}_{2,j}` formed by
applying the banded lumped mass preconditioners to Kronecker factor matrices `B` and `C`. -/
def twoLevelNkpPrecond {n₁ n₂ : ℕ} (i j : ℕ) (B : Matrix (Fin n₁) (Fin n₁) ℝ)
    (C : Matrix (Fin n₂) (Fin n₂) ℝ) :
    Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
  lumpedPrecond2D i j B C

/-- Definitional unfolding of `twoLevelNkpPrecond`. -/
theorem twoLevelNkpPrecond_def {n₁ n₂ : ℕ} (i j : ℕ) (B : Matrix (Fin n₁) (Fin n₁) ℝ)
    (C : Matrix (Fin n₂) (Fin n₂) ℝ) :
    twoLevelNkpPrecond i j B C = lumpedPrecond2D i j B C := by rfl

/-- Positive definiteness of `twoLevelNkpPrecond` for SPD factor matrices `B, C`. -/
theorem PosDef.twoLevelNkpPrecond {n₁ n₂ : ℕ} (i j : ℕ)
    {B : Matrix (Fin n₁) (Fin n₁) ℝ} {C : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hB : B.PosDef) (hC : C.PosDef) :
    (twoLevelNkpPrecond i j B C).PosDef :=
  PosDef.lumpedPrecond2D i j hB hC

/-- Rearrangement of `nkpRankOneApprox M` equals `\sigma_1 u_1 v_1^T`. -/
theorem nkpRearrangeFlat_nkpRankOneApprox {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) :
    let h0 : 0 < min (n₁ * n₁) (n₂ * n₂) := lt_min (Nat.mul_pos hn₁ hn₁) (Nat.mul_pos hn₂ hn₂)
    let D := Matrix.canonicalThinSVD (nkpRearrangeFlat M)
    nkpRearrangeFlat (nkpRankOneApprox M) =
      D.s ⟨0, h0⟩ • Matrix.vecMulVec (fun i ↦ D.U i ⟨0, h0⟩) (fun j ↦ D.V j ⟨0, h0⟩) := by
  intro h0 D
  have hD := (Matrix.isOrderedThinSVD_canonicalThinSVD (nkpRearrangeFlat M)).1
  have hs0 : 0 ≤ D.s ⟨0, h0⟩ := hD.2.2.1 ⟨0, h0⟩
  rw [nkpRankOneApprox_def, nkpFactorLeft_of_pos h0 M, nkpFactorRight_of_pos h0 M,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, nkpRearrangeFlat_smul,
    nkpRearrangeFlat_kronecker, nkpVec_nkpUnvec, nkpVec_nkpUnvec]
  congr 1
  set ε := nkpModeSign (nkpUnvec n₁ (fun i ↦ D.U i ⟨0, h0⟩))
  calc
    (ε * Real.sqrt (D.s ⟨0, h0⟩)) * (ε * Real.sqrt (D.s ⟨0, h0⟩))
        = (ε * ε) * (Real.sqrt (D.s ⟨0, h0⟩) * Real.sqrt (D.s ⟨0, h0⟩)) := by ring
    _ = D.s ⟨0, h0⟩ := by rw [nkpModeSign_mul_self, one_mul, Real.mul_self_sqrt hs0]

/-- Exact Frobenius approximation error for the rank-one Kronecker approximation:
`\|M - \tilde{M}\|_F^2 = \sum_{j \ge 1} \sigma_j(\mathcal{R}(M))^2`. -/
theorem frobenius_norm_sub_nkpRankOneApprox_sq {n₁ n₂ : ℕ}
    (M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) :
    let D := Matrix.canonicalThinSVD (nkpRearrangeFlat M)
    ‖M - nkpRankOneApprox M‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min (n₁ * n₁) (n₂ * n₂)) ↦ 1 ≤ (j : ℕ)),
        D.s j ^ 2 := by
  intro D
  have hD := (Matrix.isOrderedThinSVD_canonicalThinSVD (nkpRearrangeFlat M)).1
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · have hsub : M - nkpRankOneApprox M = 0 := Subsingleton.elim _ _
    simp [hsub]
  rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
  · have hsub : M - nkpRankOneApprox M = 0 := Subsingleton.elim _ _
    simp [hsub]
  have h0 : 0 < min (n₁ * n₁) (n₂ * n₂) := lt_min (Nat.mul_pos hn₁ hn₁) (Nat.mul_pos hn₂ hn₂)
  rw [← frobenius_norm_nkpRearrangeFlat (M - nkpRankOneApprox M),
    nkpRearrangeFlat_sub, nkpRearrangeFlat_nkpRankOneApprox hn₁ hn₂ M]
  have hdecomp : nkpRearrangeFlat M -
      D.s ⟨0, h0⟩ • Matrix.vecMulVec (fun i ↦ D.U i ⟨0, h0⟩) (fun j ↦ D.V j ⟨0, h0⟩) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min (n₁ * n₁) (n₂ * n₂)) ↦ 1 ≤ (j : ℕ)),
        D.s j • Matrix.vecMulVec (fun i ↦ D.U i j) (fun k ↦ D.V k j) := by
    have hsum := hD.eq_sum_smul_vecMulVec
    have hsplit : Finset.univ =
        insert (⟨0, h0⟩ : Fin (min (n₁ * n₁) (n₂ * n₂)))
          (Finset.univ.filter (fun j : Fin (min (n₁ * n₁) (n₂ * n₂)) ↦ 1 ≤ (j : ℕ))) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      by_cases hj : (j : ℕ) = 0
      · left; exact Fin.ext hj
      · right; omega
    have hnotmem : (⟨0, h0⟩ : Fin (min (n₁ * n₁) (n₂ * n₂))) ∉
        Finset.univ.filter (fun j : Fin (min (n₁ * n₁) (n₂ * n₂)) ↦ 1 ≤ (j : ℕ)) := by
      simp
    conv_lhs => rw [hsum, hsplit, Finset.sum_insert hnotmem]
    abel
  rw [hdecomp, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [inner_sum]
  have horth : ∀ k ∈ Finset.univ.filter (fun j : Fin (min (n₁ * n₁) (n₂ * n₂)) ↦ 1 ≤ (j : ℕ)),
      ⟪D.s j • Matrix.vecMulVec (fun i ↦ D.U i j) (fun l ↦ D.V l j),
        D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun l ↦ D.V l k)⟫_ℝ =
        if k = j then D.s j ^ 2 else 0 := by
    intro k _
    rw [inner_smul_vecMulVec, hD.dotProduct_col_U j k, hD.dotProduct_col_V j k]
    by_cases hkj : k = j
    · subst hkj; simp [sq]
    · simp [hkj, Ne.symm hkj]
  rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq']
  simp [hj]

/-- **Hoffman–Wielandt eigenvalue error bound** (Horn & Johnson 2012, Corollary 6.3.8): for
symmetric positive-definite `M` and its nearest Kronecker product approximation
`\tilde{M} = \mathrm{nkpRankOneApprox}(M)`, the squared `\ell_2` distance between the ordered
eigenvalues of `M` and `\tilde{M}` is bounded by
`\|M - \tilde{M}\|_F^2 = \sum_{j \ge 1} \sigma_j^2`. -/
theorem sum_sq_eigenvalues_sub_nkpRankOneApprox_le {n₁ n₂ : ℕ}
    {M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ} (hM : M.PosDef) :
    let D := Matrix.canonicalThinSVD (nkpRearrangeFlat M)
    let hMh := hM.isHermitian
    let hMth := (PosDef.nkpRankOneApprox hM).isHermitian
    ∑ i, (hMh.eigenvalues₀ i - hMth.eigenvalues₀ i) ^ 2 ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min (n₁ * n₁) (n₂ * n₂)) ↦ 1 ≤ (j : ℕ)),
        D.s j ^ 2 := by
  intro D hMh hMth
  exact (hMh.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hMth).trans_eq
    (frobenius_norm_sub_nkpRankOneApprox_sq M)

/-- **Two-level Kronecker + lumped mass preconditioner spectral bounds**: if `K`, `M`, `B`, `C`
are symmetric positive definite with `\tilde{M} = B \otimes C` and
`\tilde{P}_{ij} = P_{1,i}(B) \otimes P_{2,j}(C)`, then for every mode `k`:
1. `\lambda_k(K, \tilde{P}_{ij}) \le \lambda_k(K, \tilde{M})`, and
2. `\lambda_1(M, \tilde{M}) \le \lambda_k(K, \tilde{M}) / \lambda_k(K, M) \le`
   `\lambda_n(M, \tilde{M})`. -/
theorem twoLevelNkpPrecond_spectral_bounds {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (i j : ℕ)
    {K M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ}
    {B : Matrix (Fin n₁) (Fin n₁) ℝ} {C : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hK : K.PosDef) (hM : M.PosDef) (hB : B.PosDef) (hC : C.PosDef)
    (k : Fin (Fintype.card (Fin n₁ × Fin n₂))) :
    have : Nonempty (Fin n₁ × Fin n₂) := ⟨(⟨0, hn₁⟩, ⟨0, hn₂⟩)⟩
    pencilEigenvalues K (twoLevelNkpPrecond i j B C)
        hK.isHermitian.isSymm (PosDef.twoLevelNkpPrecond i j hB hC) k ≤
      pencilEigenvalues K (B ⊗ₖ C)
        hK.isHermitian.isSymm (hB.kronecker hC) k ∧
    pencilEigenvalues M (B ⊗ₖ C) hM.isHermitian.isSymm (hB.kronecker hC) ⟨0, Fintype.card_pos⟩ ≤
      pencilEigenvalues K (B ⊗ₖ C) hK.isHermitian.isSymm (hB.kronecker hC) k /
        pencilEigenvalues K M hK.isHermitian.isSymm hM k ∧
    pencilEigenvalues K (B ⊗ₖ C) hK.isHermitian.isSymm (hB.kronecker hC) k /
        pencilEigenvalues K M hK.isHermitian.isSymm hM k ≤
      pencilEigenvalues M (B ⊗ₖ C) hM.isHermitian.isSymm (hB.kronecker hC)
        ⟨Fintype.card (Fin n₁ × Fin n₂) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have : Nonempty (Fin n₁ × Fin n₂) := ⟨(⟨0, hn₁⟩, ⟨0, hn₂⟩)⟩
  refine ⟨?_, pencilEigenvalues_div_bounds hK hM (hB.kronecker hC) k⟩
  exact loewner_imp_pencilEigenvalues_le hK (hB.kronecker hC) (PosDef.twoLevelNkpPrecond i j hB hC)
    (loewner_lumpedPrecond2D_antitone hB hC (le_refl i) (le_refl j)).2 k

/-- Direct specialization of `twoLevelNkpPrecond_spectral_bounds` to the sign-oriented nearest
Kronecker product factors `(nkpFactorLeft M, nkpFactorRight M)` of a symmetric positive-definite
mass matrix `M`. -/
theorem twoLevelNkpPrecond_nkpRankOneApprox_spectral_bounds {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (i j : ℕ)
    {K M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ}
    (hK : K.PosDef) (hM : M.PosDef)
    (k : Fin (Fintype.card (Fin n₁ × Fin n₂))) :
    have : Nonempty (Fin n₁ × Fin n₂) := ⟨(⟨0, hn₁⟩, ⟨0, hn₂⟩)⟩
    let hB := PosDef.nkpFactorLeft hn₁ hn₂ hM
    let hC := PosDef.nkpFactorRight hn₁ hn₂ hM
    pencilEigenvalues K (twoLevelNkpPrecond i j (nkpFactorLeft M) (nkpFactorRight M))
        hK.isHermitian.isSymm (PosDef.twoLevelNkpPrecond i j hB hC) k ≤
      pencilEigenvalues K (nkpRankOneApprox M)
        hK.isHermitian.isSymm (PosDef.nkpRankOneApprox hM) k ∧
    pencilEigenvalues M (nkpRankOneApprox M) hM.isHermitian.isSymm
        (PosDef.nkpRankOneApprox hM) ⟨0, Fintype.card_pos⟩ ≤
      pencilEigenvalues K (nkpRankOneApprox M) hK.isHermitian.isSymm
        (PosDef.nkpRankOneApprox hM) k /
        pencilEigenvalues K M hK.isHermitian.isSymm hM k ∧
    pencilEigenvalues K (nkpRankOneApprox M) hK.isHermitian.isSymm
        (PosDef.nkpRankOneApprox hM) k /
        pencilEigenvalues K M hK.isHermitian.isSymm hM k ≤
      pencilEigenvalues M (nkpRankOneApprox M) hM.isHermitian.isSymm
        (PosDef.nkpRankOneApprox hM)
        ⟨Fintype.card (Fin n₁ × Fin n₂) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  simpa only [nkpRankOneApprox_def] using
    twoLevelNkpPrecond_spectral_bounds hn₁ hn₂ i j hK hM
      (PosDef.nkpFactorLeft hn₁ hn₂ hM) (PosDef.nkpFactorRight hn₁ hn₂ hM) k

end AlgorithmTwoAndError

/-! ### 2. Three-Dimensional Rearrangement to Order-3 Tensors -/

section ThreeDimensionalRearrangement

open scoped Matrix.Norms.Frobenius

/-- Mode dimensions `![n₁ * n₁, n₂ * n₂, n₃ * n₃]` of the 3D Van Loan–Pitsianis /
Langville–Stewart rearranged tensor `\mathcal{R}(M)`. -/
abbrev nkpDims3D (n₁ n₂ n₃ : ℕ) : Fin 3 → ℕ :=
  ![n₁ * n₁, n₂ * n₂, n₃ * n₃]

/-- Three-dimensional rearrangement linear equivalence
`\mathcal{R} : \mathbb{R}^{((n_1 n_2) n_3) \times ((n_1 n_2) n_3)} \simeq \mathbb{R}^{n_1^2 \times
n_2^2 \times n_3^2}` mapping `(B \otimes C) \otimes D` to the rank-1 order-3 tensor
`\mathrm{vec}(B) \circ \mathrm{vec}(C) \circ \mathrm{vec}(D)`. -/
def nkpRearrange3D (R : Type*) [Semiring R] (n₁ n₂ n₃ : ℕ) :
    Matrix ((Fin n₁ × Fin n₂) × Fin n₃) ((Fin n₁ × Fin n₂) × Fin n₃) R ≃ₗ[R]
      (((k : Fin 3) → Fin (nkpDims3D n₁ n₂ n₃ k)) → R) where
  toFun A θ :=
    let p₁ := finProdFinEquiv.symm (θ 0)
    let p₂ := finProdFinEquiv.symm (θ 1)
    let p₃ := finProdFinEquiv.symm (θ 2)
    A ((p₁.2, p₂.2), p₃.2) ((p₁.1, p₂.1), p₃.1)
  invFun T r c :=
    T (Fin.cases (finProdFinEquiv (c.1.1, r.1.1))
      (Fin.cases (finProdFinEquiv (c.1.2, r.1.2))
        (Fin.cases (finProdFinEquiv (c.2, r.2)) finZeroElim)))
  map_add' A₁ A₂ := by ext θ; rfl
  map_smul' c A := by ext θ; rfl
  left_inv A := by
    ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
    change A (((finProdFinEquiv.symm (finProdFinEquiv (j₁, i₁))).2,
        (finProdFinEquiv.symm (finProdFinEquiv (j₂, i₂))).2),
        (finProdFinEquiv.symm (finProdFinEquiv (j₃, i₃))).2)
      (((finProdFinEquiv.symm (finProdFinEquiv (j₁, i₁))).1,
        (finProdFinEquiv.symm (finProdFinEquiv (j₂, i₂))).1),
        (finProdFinEquiv.symm (finProdFinEquiv (j₃, i₃))).1) =
      A ((i₁, i₂), i₃) ((j₁, j₂), j₃)
    simp
  right_inv T := by
    funext θ
    dsimp only
    congr 1
    funext k
    fin_cases k
    · exact finProdFinEquiv.apply_symm_apply (θ 0)
    · exact finProdFinEquiv.apply_symm_apply (θ 1)
    · exact finProdFinEquiv.apply_symm_apply (θ 2)

/-- Evaluation formula for `nkpRearrange3D`. -/
theorem nkpRearrange3D_apply {R : Type*} [Semiring R] {n₁ n₂ n₃ : ℕ}
    (A : Matrix ((Fin n₁ × Fin n₂) × Fin n₃) ((Fin n₁ × Fin n₂) × Fin n₃) R)
    (θ : (k : Fin 3) → Fin (nkpDims3D n₁ n₂ n₃ k)) :
    nkpRearrange3D R n₁ n₂ n₃ A θ =
      A (((finProdFinEquiv.symm (θ 0)).2, (finProdFinEquiv.symm (θ 1)).2),
          (finProdFinEquiv.symm (θ 2)).2)
        (((finProdFinEquiv.symm (θ 0)).1, (finProdFinEquiv.symm (θ 1)).1),
          (finProdFinEquiv.symm (θ 2)).1) := by rfl

/-- **Three-dimensional Kronecker-to-outer-product identity**:
`\mathcal{R}((B \otimes C) \otimes D) = \mathrm{vec}(B) \circ \mathrm{vec}(C) \circ
\mathrm{vec}(D)`. -/
theorem nkpRearrange3D_kronecker {R : Type*} [CommSemiring R] {n₁ n₂ n₃ : ℕ}
    (B : Matrix (Fin n₁) (Fin n₁) R) (C : Matrix (Fin n₂) (Fin n₂) R)
    (D : Matrix (Fin n₃) (Fin n₃) R) :
    nkpRearrange3D R n₁ n₂ n₃ ((B ⊗ₖ C) ⊗ₖ D) =
      Matrix.outerProd (Θ := fun k : Fin 3 ↦ Fin (nkpDims3D n₁ n₂ n₃ k))
        (Fin.cases (nkpVec R n₁ n₁ B)
          (Fin.cases (nkpVec R n₂ n₂ C)
            (Fin.cases (nkpVec R n₃ n₃ D) finZeroElim))) := by
  ext θ
  rw [nkpRearrange3D_apply, Matrix.outerProd_apply, Fin.prod_univ_three]
  change B (finProdFinEquiv.symm (θ 0)).2 (finProdFinEquiv.symm (θ 0)).1 *
      C (finProdFinEquiv.symm (θ 1)).2 (finProdFinEquiv.symm (θ 1)).1 *
      D (finProdFinEquiv.symm (θ 2)).2 (finProdFinEquiv.symm (θ 2)).1 =
    nkpVec R n₁ n₁ B (θ 0) * nkpVec R n₂ n₂ C (θ 1) * nkpVec R n₃ n₃ D (θ 2)
  have h1 : ∀ {m : ℕ} (X : Matrix (Fin m) (Fin m) R) (x : Fin (m * m)),
      nkpVec R m m X x = X (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1 := by
    intro m X x
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective x
    simp
  rw [h1 B (θ 0), h1 C (θ 1), h1 D (θ 2)]

/-- Exact preservation of the real Frobenius norm between `Matrix` and order-3 tensors under
`nkpRearrange3D`. -/
theorem frobeniusNorm_nkpRearrange3D {n₁ n₂ n₃ : ℕ}
    (M : Matrix ((Fin n₁ × Fin n₂) × Fin n₃) ((Fin n₁ × Fin n₂) × Fin n₃) ℝ) :
    Matrix.frobeniusNorm (nkpRearrange3D ℝ n₁ n₂ n₃ M) = ‖M‖ := by
  have hsq : Matrix.frobeniusNorm (nkpRearrange3D ℝ n₁ n₂ n₃ M) ^ 2 = ‖M‖ ^ 2 := by
    rw [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, ← Fintype.sum_prod_type']
    let e : ((k : Fin 3) → Fin (nkpDims3D n₁ n₂ n₃ k)) ≃
        (((Fin n₁ × Fin n₂) × Fin n₃) × ((Fin n₁ × Fin n₂) × Fin n₃)) :=
      { toFun := fun θ ↦
          ((((finProdFinEquiv.symm (θ 0)).2, (finProdFinEquiv.symm (θ 1)).2),
              (finProdFinEquiv.symm (θ 2)).2),
            (((finProdFinEquiv.symm (θ 0)).1, (finProdFinEquiv.symm (θ 1)).1),
              (finProdFinEquiv.symm (θ 2)).1))
        invFun := fun rc ↦
          Fin.cases (finProdFinEquiv (rc.2.1.1, rc.1.1.1))
            (Fin.cases (finProdFinEquiv (rc.2.1.2, rc.1.1.2))
              (Fin.cases (finProdFinEquiv (rc.2.2, rc.1.2)) finZeroElim))
        left_inv := fun θ ↦ by
          funext k
          fin_cases k
          · exact finProdFinEquiv.apply_symm_apply (θ 0)
          · exact finProdFinEquiv.apply_symm_apply (θ 1)
          · exact finProdFinEquiv.apply_symm_apply (θ 2)
        right_inv := fun ⟨⟨⟨i₁, i₂⟩, i₃⟩, ⟨⟨j₁, j₂⟩, j₃⟩⟩ ↦ by
          change ((((finProdFinEquiv.symm (finProdFinEquiv (j₁, i₁))).2,
              (finProdFinEquiv.symm (finProdFinEquiv (j₂, i₂))).2),
              (finProdFinEquiv.symm (finProdFinEquiv (j₃, i₃))).2),
            (((finProdFinEquiv.symm (finProdFinEquiv (j₁, i₁))).1,
              (finProdFinEquiv.symm (finProdFinEquiv (j₂, i₂))).1),
              (finProdFinEquiv.symm (finProdFinEquiv (j₃, i₃))).1)) = _
          simp }
    exact e.sum_comp fun rc ↦ M rc.1 rc.2 * M rc.1 rc.2
  exact (sq_eq_sq₀ (Matrix.frobeniusNorm_nonneg _) (norm_nonneg _)).mp hsq

/-- Reduction of the 3D NKP objective `\|M - (B \otimes C) \otimes D\|_F` to rank-1 order-3
tensor approximation of `\mathcal{R}(M)`. -/
theorem nkpObjective3D_eq_frobeniusNorm_nkpRearrange3D {n₁ n₂ n₃ : ℕ}
    (M : Matrix ((Fin n₁ × Fin n₂) × Fin n₃) ((Fin n₁ × Fin n₂) × Fin n₃) ℝ)
    (B : Matrix (Fin n₁) (Fin n₁) ℝ) (C : Matrix (Fin n₂) (Fin n₂) ℝ)
    (D : Matrix (Fin n₃) (Fin n₃) ℝ) :
    ‖M - (B ⊗ₖ C) ⊗ₖ D‖ =
      Matrix.frobeniusNorm (nkpRearrange3D ℝ n₁ n₂ n₃ M -
        Matrix.outerProd (Θ := fun k : Fin 3 ↦ Fin (nkpDims3D n₁ n₂ n₃ k))
          (Fin.cases (nkpVec ℝ n₁ n₁ B)
            (Fin.cases (nkpVec ℝ n₂ n₂ C)
              (Fin.cases (nkpVec ℝ n₃ n₃ D) finZeroElim)))) := by
  rw [← frobeniusNorm_nkpRearrange3D (M - (B ⊗ₖ C) ⊗ₖ D), map_sub, nkpRearrange3D_kronecker]

end ThreeDimensionalRearrangement

end Papers.arxiv_2212_03614
