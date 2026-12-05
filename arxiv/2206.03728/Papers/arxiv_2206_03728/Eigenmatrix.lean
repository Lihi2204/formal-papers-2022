/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Bácsi, Albert Tihamér Kocsis, "Exactly
   solvable quadratic differential equation systems through generalized inversion",
   arXiv:2206.03728 (v1), https://arxiv.org/abs/2206.03728, DOI:
   https://doi.org/10.1007/s12346-023-00738-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Real.Basic

import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Symmetric Eigenmatrices and Dyadic Basis Construction

Formalization of Section 2 (`\eqref{eq:Vcond}`) and Section 3, Step 1 of Ádám Bácsi and
Albert Tihamér Kocsis, *Exactly solvable quadratic differential equation systems through generalized
inversion* (`arXiv:2206.03728v1`), treating symmetric eigenmatrices of the linear-part matrix
`V`, their Kronecker-sum vectorization, symmetric dyadic products `P_{jm}`, and spanning / linear
independence / counting results for eigenbases of `Vᵀ`.

## Main declarations

* `Papers.arxiv_2206_03728.isEigenmatrix`, `Papers.arxiv_2206_03728.isEigenmatrix_def`,
  `Papers.arxiv_2206_03728.isEigenmatrix_iff`,
  `Papers.arxiv_2206_03728.isEigenmatrix_iff_kroneckerSum`,
  `Papers.arxiv_2206_03728.isEigenmatrix_eq_of_ne_zero`: eigenmatrix relation
  `Vᵀ * B + B * V = lam • B`, Kronecker-sum vectorization, and eigenvalue uniqueness for nonzero
  eigenmatrices.
* `Papers.arxiv_2206_03728.isSymmEigenmatrix`,
  `Papers.arxiv_2206_03728.isSymmEigenmatrix_def`,
  `Papers.arxiv_2206_03728.isSymmEigenmatrix_iff`,
  `Papers.arxiv_2206_03728.isSymmEigenmatrix_zero`,
  `Papers.arxiv_2206_03728.isSymmEigenmatrix.add`,
  `Papers.arxiv_2206_03728.isSymmEigenmatrix.smul`,
  `Papers.arxiv_2206_03728.isSymmEigenmatrix_smul_iff`,
  `Papers.arxiv_2206_03728.isSymmEigenmatrix.sub`,
  `Papers.arxiv_2206_03728.isSymmEigenmatrix.neg`,
  `Papers.arxiv_2206_03728.isSymmEigenmatrix_sub_smul_one`,
  `Papers.arxiv_2206_03728.symmEigenmatrixSubspace`,
  `Papers.arxiv_2206_03728.symmEigenmatrixSubspace_def`,
  `Papers.arxiv_2206_03728.mem_symmEigenmatrixSubspace_iff`: symmetric eigenmatrices, closure and
  scaling invariance, equivalence with `M = V - lam • 1`, and the eigenspace submodule.
* `Papers.arxiv_2206_03728.symmDyad`, `Papers.arxiv_2206_03728.symmDyad_def`,
  `Papers.arxiv_2206_03728.symmDyad_apply`, `Papers.arxiv_2206_03728.symmDyad_comm`,
  `Papers.arxiv_2206_03728.symmDyad_self`, `Papers.arxiv_2206_03728.isSymm_symmDyad`,
  `Papers.arxiv_2206_03728.symmDyad_zero_left`, `Papers.arxiv_2206_03728.symmDyad_zero_right`,
  `Papers.arxiv_2206_03728.symmDyad_smul_left`, `Papers.arxiv_2206_03728.symmDyad_smul_right`,
  `Papers.arxiv_2206_03728.symmDyad_add_left`, `Papers.arxiv_2206_03728.symmDyad_add_right`,
  `Papers.arxiv_2206_03728.symmDyad_eq_zero_iff`,
  `Papers.arxiv_2206_03728.isSymmEigenmatrix_symmDyad`,
  `Papers.arxiv_2206_03728.vec_symmDyad_kroneckerSum_eigen`,
  `Papers.arxiv_2206_03728.symmDyad_mem_symmEigenmatrixSubspace`: symmetric dyadic products
  `P_{jm}` and their eigenmatrix / Kronecker-sum properties.
* `Papers.arxiv_2206_03728.isSymmEigenmatrix_iff_mem_span_symmDyad`,
  `Papers.arxiv_2206_03728.symmEigenmatrixSubspace_eq_span_symmDyad`,
  `Papers.arxiv_2206_03728.finrank_symmEigenmatrixSubspace_eq_card`,
  `Papers.arxiv_2206_03728.isSymmEigenmatrix_exists_pair_sum_of_ne_zero`,
  `Papers.arxiv_2206_03728.linearIndependent_symmDyad_of_linearIndependent`,
  `Papers.arxiv_2206_03728.linearIndependent_symmDyad_basis`,
  `Papers.arxiv_2206_03728.card_symmPair_fin`, `Papers.arxiv_2206_03728.card_symmPair_fin_le`,
  `Papers.arxiv_2206_03728.card_symmPair_le_of_linearIndependent`: completeness of symmetric
  dyads for diagonalizable `Vᵀ`, exact subspace dimension, linear independence of upper-triangular
  dyadic pairs, and the `N * (N + 1) / 2 ≤ n * (n + 1) / 2` bound.
* `Papers.arxiv_2206_03728.ex2d_symmEigenmatrix_witness`,
  `Papers.arxiv_2206_03728.ex3d_degenerate_mem_subspace`,
  `Papers.arxiv_2206_03728.ex3d_non_eigenvalue_trivial`: concrete non-vacuity and
  degenerate-eigenspace witnesses from Sections 4 and 5.

## Source correspondence

Corresponds to `quadratic.tex`:
* Section 2, `\eqref{eq:Vcond}` (lines 187–190): `Papers.arxiv_2206_03728.isEigenmatrix`,
  `Papers.arxiv_2206_03728.isSymmEigenmatrix`,
  `Papers.arxiv_2206_03728.isSymmEigenmatrix_sub_smul_one`.
* Section 3 (`\label{sec:algo}`), Step 1 (lines 220–228):
  `Papers.arxiv_2206_03728.isSymmEigenmatrix_smul_iff`,
  `Papers.arxiv_2206_03728.symmEigenmatrixSubspace`, `Papers.arxiv_2206_03728.symmDyad`,
  `Papers.arxiv_2206_03728.isSymmEigenmatrix_symmDyad`,
  `Papers.arxiv_2206_03728.isSymmEigenmatrix_iff_mem_span_symmDyad`,
  `Papers.arxiv_2206_03728.isSymmEigenmatrix_exists_pair_sum_of_ne_zero`,
  `Papers.arxiv_2206_03728.linearIndependent_symmDyad_basis`,
  `Papers.arxiv_2206_03728.card_symmPair_fin`, `Papers.arxiv_2206_03728.card_symmPair_fin_le`.
* Sections 4–5 (lines 286–297, 437–454):
  `Papers.arxiv_2206_03728.ex2d_symmEigenmatrix_witness`,
  `Papers.arxiv_2206_03728.ex3d_degenerate_mem_subspace`,
  `Papers.arxiv_2206_03728.ex3d_non_eigenvalue_trivial`.
-/

public section

namespace Papers.arxiv_2206_03728

open scoped Matrix

/-! ### 1. Matrix Eigenmatrices and Subspace Structure -/

section Eigenmatrix

variable {ι : Type*} [Fintype ι]

/-- A matrix `B : Matrix ι ι ℝ` is an eigenmatrix of `V : Matrix ι ι ℝ` with eigenvalue `lam : ℝ`
if `Vᵀ * B + B * V = lam • B`. -/
def isEigenmatrix (V B : Matrix ι ι ℝ) (lam : ℝ) : Prop :=
  Vᵀ * B + B * V = lam • B

/-- Definitional expansion of `Papers.arxiv_2206_03728.isEigenmatrix`. -/
theorem isEigenmatrix_def (V B : Matrix ι ι ℝ) (lam : ℝ) :
    isEigenmatrix V B lam = (Vᵀ * B + B * V = lam • B) := by rfl

@[simp, grind =]
theorem isEigenmatrix_iff {V B : Matrix ι ι ℝ} {lam : ℝ} :
    isEigenmatrix V B lam ↔ Vᵀ * B + B * V = lam • B := Iff.rfl

/-- Vectorization equivalence between the eigenmatrix equation `Vᵀ * B + B * V = lam • B` and the
Kronecker-sum eigenvector equation `Matrix.kroneckerSum Vᵀ Vᵀ *ᵥ B.vec = lam • B.vec`. -/
theorem isEigenmatrix_iff_kroneckerSum [DecidableEq ι] (V B : Matrix ι ι ℝ) (lam : ℝ) :
    isEigenmatrix V B lam ↔ Matrix.kroneckerSum Vᵀ Vᵀ *ᵥ B.vec = lam • B.vec := by
  have hvec := Matrix.vec_add_mul_transpose_eq_kroneckerSum_mulVec Vᵀ Vᵀ B
  rw [Matrix.transpose_transpose] at hvec
  rw [isEigenmatrix_iff, ← Matrix.vec_inj, hvec, Matrix.vec_smul]

/-- A matrix `B : Matrix ι ι ℝ` is a symmetric eigenmatrix of `V : Matrix ι ι ℝ` with eigenvalue
`lam : ℝ` if `B` is symmetric and `Vᵀ * B + B * V = lam • B`. -/
def isSymmEigenmatrix (V B : Matrix ι ι ℝ) (lam : ℝ) : Prop :=
  B.IsSymm ∧ isEigenmatrix V B lam

/-- Definitional expansion of `Papers.arxiv_2206_03728.isSymmEigenmatrix`. -/
theorem isSymmEigenmatrix_def (V B : Matrix ι ι ℝ) (lam : ℝ) :
    isSymmEigenmatrix V B lam = (B.IsSymm ∧ isEigenmatrix V B lam) := by rfl

@[simp, grind =]
theorem isSymmEigenmatrix_iff {V B : Matrix ι ι ℝ} {lam : ℝ} :
    isSymmEigenmatrix V B lam ↔ B.IsSymm ∧ isEigenmatrix V B lam := Iff.rfl

/-- The zero matrix is a symmetric eigenmatrix of `V` for every scalar `lam`. -/
theorem isSymmEigenmatrix_zero (V : Matrix ι ι ℝ) (lam : ℝ) :
    isSymmEigenmatrix V 0 lam := by
  simp [isSymmEigenmatrix_iff, isEigenmatrix_iff]

/-- The sum of two symmetric eigenmatrices of `V` with the same eigenvalue `lam` is a symmetric
eigenmatrix of `V` with eigenvalue `lam`. -/
theorem isSymmEigenmatrix.add {V B₁ B₂ : Matrix ι ι ℝ} {lam : ℝ}
    (h₁ : isSymmEigenmatrix V B₁ lam) (h₂ : isSymmEigenmatrix V B₂ lam) :
    isSymmEigenmatrix V (B₁ + B₂) lam := by
  rw [isSymmEigenmatrix_iff] at h₁ h₂ ⊢
  refine ⟨h₁.1.add h₂.1, ?_⟩
  rw [isEigenmatrix_iff, Matrix.mul_add, Matrix.add_mul, smul_add]
  have he₁ := h₁.2
  have he₂ := h₂.2
  rw [isEigenmatrix_iff] at he₁ he₂
  calc
    Vᵀ * B₁ + Vᵀ * B₂ + (B₁ * V + B₂ * V)
      = (Vᵀ * B₁ + B₁ * V) + (Vᵀ * B₂ + B₂ * V) := by abel
    _ = lam • B₁ + lam • B₂ := by rw [he₁, he₂]

/-- Scalar multiples of a symmetric eigenmatrix of `V` with eigenvalue `lam` remain symmetric
eigenmatrices with eigenvalue `lam`. -/
theorem isSymmEigenmatrix.smul {V B : Matrix ι ι ℝ} {lam : ℝ}
    (h : isSymmEigenmatrix V B lam) (c : ℝ) :
    isSymmEigenmatrix V (c • B) lam := by
  rw [isSymmEigenmatrix_iff] at h ⊢
  refine ⟨h.1.smul c, ?_⟩
  have he := h.2
  rw [isEigenmatrix_iff] at he
  rw [isEigenmatrix_iff, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, he, smul_comm]

/-- Nonzero scalar multiplication preserves and reflects the symmetric eigenmatrix property. -/
theorem isSymmEigenmatrix_smul_iff (V B : Matrix ι ι ℝ) (lam : ℝ) {c : ℝ} (hc : c ≠ 0) :
    isSymmEigenmatrix V (c • B) lam ↔ isSymmEigenmatrix V B lam := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul c⟩
  have hinv := h.smul c⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hinv

/-- Negation preserves symmetric eigenmatrices. -/
theorem isSymmEigenmatrix.neg {V B : Matrix ι ι ℝ} {lam : ℝ}
    (h : isSymmEigenmatrix V B lam) :
    isSymmEigenmatrix V (-B) lam := by
  simpa using h.smul (-1)

/-- The difference of two symmetric eigenmatrices with the same eigenvalue is a symmetric
eigenmatrix with that eigenvalue. -/
theorem isSymmEigenmatrix.sub {V B₁ B₂ : Matrix ι ι ℝ} {lam : ℝ}
    (h₁ : isSymmEigenmatrix V B₁ lam) (h₂ : isSymmEigenmatrix V B₂ lam) :
    isSymmEigenmatrix V (B₁ - B₂) lam := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Equivalence between `Vᵀ * B + B * V = lam • B` and the shifted matrix condition
`(V - lam • 1)ᵀ * B + B * (V - lam • 1) = -(lam • B)` for `M = V - lam • 1`. -/
theorem isSymmEigenmatrix_sub_smul_one [DecidableEq ι] (V B : Matrix ι ι ℝ) (lam : ℝ) :
    isSymmEigenmatrix V B lam ↔
      B.IsSymm ∧ (V - lam • 1)ᵀ * B + B * (V - lam • 1) = -(lam • B) := by
  rw [isSymmEigenmatrix_iff, isEigenmatrix_iff, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      Vᵀ * B - lam • B + (B * V - lam • B)
        = (Vᵀ * B + B * V) - (lam • B + lam • B) := by abel
      _ = lam • B - (lam • B + lam • B) := by rw [h]
      _ = -(lam • B) := by abel
  · calc
      Vᵀ * B + B * V
        = (Vᵀ * B - lam • B + (B * V - lam • B)) + (lam • B + lam • B) := by abel
      _ = -(lam • B) + (lam • B + lam • B) := by rw [h]
      _ = lam • B := by abel

/-- The `ℝ`-subspace of symmetric eigenmatrices of `V` corresponding to eigenvalue `lam`. -/
def symmEigenmatrixSubspace (V : Matrix ι ι ℝ) (lam : ℝ) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := { B | isSymmEigenmatrix V B lam }
  zero_mem' := isSymmEigenmatrix_zero V lam
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul c

/-- Definitional carrier of `Papers.arxiv_2206_03728.symmEigenmatrixSubspace`. -/
theorem symmEigenmatrixSubspace_def (V : Matrix ι ι ℝ) (lam : ℝ) :
    (symmEigenmatrixSubspace V lam : Set (Matrix ι ι ℝ)) = { B | isSymmEigenmatrix V B lam } := by
  rfl

@[simp, grind =]
theorem mem_symmEigenmatrixSubspace_iff {V B : Matrix ι ι ℝ} {lam : ℝ} :
    B ∈ symmEigenmatrixSubspace V lam ↔ isSymmEigenmatrix V B lam := Iff.rfl

/-- A nonzero eigenmatrix determines its matrix-eigenvalue uniquely. -/
theorem isEigenmatrix_eq_of_ne_zero {V B : Matrix ι ι ℝ} {lam₁ lam₂ : ℝ} (hB : B ≠ 0)
    (h₁ : isEigenmatrix V B lam₁) (h₂ : isEigenmatrix V B lam₂) : lam₁ = lam₂ := by
  rw [isEigenmatrix_iff] at h₁ h₂
  have hdiff : (lam₁ - lam₂) • B = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact h₁.symm.trans h₂
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hB)

end Eigenmatrix

/-! ### 2. Symmetric Dyadic Product `P_{jm}` -/

section SymmDyad

/-- The symmetric dyadic product `(u ∘ vᵀ + v ∘ uᵀ) / 2` of two vectors `u, v : ι → ℝ`. -/
noncomputable def symmDyad {ι : Type*} (u v : ι → ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (Matrix.vecMulVec u v + Matrix.vecMulVec v u)

/-- Definitional expansion of `Papers.arxiv_2206_03728.symmDyad`. -/
theorem symmDyad_def {ι : Type*} (u v : ι → ℝ) :
    symmDyad u v = (1 / 2 : ℝ) • (Matrix.vecMulVec u v + Matrix.vecMulVec v u) := by rfl

@[simp, grind =]
theorem symmDyad_apply {ι : Type*} (u v : ι → ℝ) (i j : ι) :
    symmDyad u v i j = (u i * v j + v i * u j) / 2 := by
  simp only [symmDyad_def, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

/-- `Papers.arxiv_2206_03728.symmDyad` is symmetric in its two vector arguments. -/
theorem symmDyad_comm {ι : Type*} (u v : ι → ℝ) : symmDyad u v = symmDyad v u := by
  rw [symmDyad_def, add_comm, symmDyad_def]

@[simp]
theorem symmDyad_self {ι : Type*} (u : ι → ℝ) : symmDyad u u = Matrix.vecMulVec u u := by
  ext i j
  simp only [symmDyad_apply, Matrix.vecMulVec_apply]
  ring

/-- Every symmetric dyadic product `symmDyad u v` is a symmetric matrix. -/
theorem isSymm_symmDyad {ι : Type*} (u v : ι → ℝ) : (symmDyad u v).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  simp only [symmDyad_apply]
  ring

@[simp]
theorem symmDyad_zero_left {ι : Type*} (v : ι → ℝ) : symmDyad 0 v = 0 := by
  ext i j
  simp

@[simp]
theorem symmDyad_zero_right {ι : Type*} (u : ι → ℝ) : symmDyad u 0 = 0 := by
  ext i j
  simp

/-- Left scalar linearity of `Papers.arxiv_2206_03728.symmDyad`. -/
theorem symmDyad_smul_left {ι : Type*} (c : ℝ) (u v : ι → ℝ) :
    symmDyad (c • u) v = c • symmDyad u v := by
  ext i j
  simp only [symmDyad_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Right scalar linearity of `Papers.arxiv_2206_03728.symmDyad`. -/
theorem symmDyad_smul_right {ι : Type*} (c : ℝ) (u v : ι → ℝ) :
    symmDyad u (c • v) = c • symmDyad u v := by
  rw [symmDyad_comm, symmDyad_smul_left, symmDyad_comm]

/-- Left additivity of `Papers.arxiv_2206_03728.symmDyad`. -/
theorem symmDyad_add_left {ι : Type*} (u₁ u₂ v : ι → ℝ) :
    symmDyad (u₁ + u₂) v = symmDyad u₁ v + symmDyad u₂ v := by
  ext i j
  simp only [symmDyad_apply, Pi.add_apply, Matrix.add_apply]
  ring

/-- Right additivity of `Papers.arxiv_2206_03728.symmDyad`. -/
theorem symmDyad_add_right {ι : Type*} (u v₁ v₂ : ι → ℝ) :
    symmDyad u (v₁ + v₂) = symmDyad u v₁ + symmDyad u v₂ := by
  rw [symmDyad_comm, symmDyad_add_left, symmDyad_comm u v₁, symmDyad_comm u v₂]

/-- A symmetric dyadic product `symmDyad u v` vanishes if and only if `u = 0` or `v = 0`. -/
theorem symmDyad_eq_zero_iff {ι : Type*} {u v : ι → ℝ} :
    symmDyad u v = 0 ↔ u = 0 ∨ v = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra huv
    push Not at huv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp huv.1
    obtain ⟨j, hj⟩ := Function.ne_iff.mp huv.2
    have hdiag : ∀ k, u k * v k = 0 := fun k ↦ by
      have hk := Matrix.ext_iff.mpr h k k
      simp only [symmDyad_apply, Matrix.zero_apply] at hk
      linarith
    have hvi : v i = 0 := (mul_eq_zero.mp (hdiag i)).resolve_left hi
    have huj : u j = 0 := (mul_eq_zero.mp (hdiag j)).resolve_right hj
    have hij := Matrix.ext_iff.mpr h i j
    simp only [symmDyad_apply, Matrix.zero_apply, hvi, huj, mul_zero, add_zero,
      div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at hij
    exact (mul_ne_zero hi hj) hij
  · rintro (rfl | rfl) <;> simp

private lemma isEigenmatrix_vecMulVec {ι : Type*} [Fintype ι] {V : Matrix ι ι ℝ}
    {r₁ r₂ : ι → ℝ} {s₁ s₂ : ℝ} (h₁ : Vᵀ *ᵥ r₁ = s₁ • r₁) (h₂ : Vᵀ *ᵥ r₂ = s₂ • r₂) :
    isEigenmatrix V (Matrix.vecMulVec r₁ r₂) (s₁ + s₂) := by
  rw [isEigenmatrix_iff, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.mulVec_transpose, h₁, h₂, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
    ← add_smul]

/-- If `r₁` and `r₂` are right eigenvectors of `Vᵀ` with eigenvalues `s₁` and `s₂`, then
`symmDyad r₁ r₂` is a symmetric eigenmatrix of `V` with eigenvalue `s₁ + s₂`. -/
theorem isSymmEigenmatrix_symmDyad {ι : Type*} [Fintype ι] {V : Matrix ι ι ℝ}
    {r₁ r₂ : ι → ℝ} {s₁ s₂ : ℝ} (h₁ : Vᵀ *ᵥ r₁ = s₁ • r₁) (h₂ : Vᵀ *ᵥ r₂ = s₂ • r₂) :
    isSymmEigenmatrix V (symmDyad r₁ r₂) (s₁ + s₂) := by
  refine ⟨isSymm_symmDyad r₁ r₂, ?_⟩
  have he₁ := isEigenmatrix_vecMulVec h₁ h₂
  have he₂ := isEigenmatrix_vecMulVec h₂ h₁
  rw [isEigenmatrix_iff] at he₁ he₂ ⊢
  rw [symmDyad_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.mul_add, Matrix.add_mul]
  calc
    (1 / 2 : ℝ) • ((Vᵀ * Matrix.vecMulVec r₁ r₂ + Vᵀ * Matrix.vecMulVec r₂ r₁) +
        (Matrix.vecMulVec r₁ r₂ * V + Matrix.vecMulVec r₂ r₁ * V))
      = (1 / 2 : ℝ) • ((Vᵀ * Matrix.vecMulVec r₁ r₂ + Matrix.vecMulVec r₁ r₂ * V) +
          (Vᵀ * Matrix.vecMulVec r₂ r₁ + Matrix.vecMulVec r₂ r₁ * V)) := by
        congr 1; abel
    _ = (1 / 2 : ℝ) •
          ((s₁ + s₂) • Matrix.vecMulVec r₁ r₂ + (s₂ + s₁) • Matrix.vecMulVec r₂ r₁) := by
        rw [he₁, he₂]
    _ = (s₁ + s₂) • ((1 / 2 : ℝ) • (Matrix.vecMulVec r₁ r₂ + Matrix.vecMulVec r₂ r₁)) := by
        rw [add_comm s₂ s₁, ← smul_add, smul_comm]

/-- Kronecker-sum eigenvector identity for vectorized symmetric dyadic products:
if `Vᵀ *ᵥ r₁ = s₁ • r₁` and `Vᵀ *ᵥ r₂ = s₂ • r₂`, then `(symmDyad r₁ r₂).vec` is an eigenvector of
`Matrix.kroneckerSum Vᵀ Vᵀ` with eigenvalue `s₁ + s₂`. -/
theorem vec_symmDyad_kroneckerSum_eigen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} {r₁ r₂ : ι → ℝ} {s₁ s₂ : ℝ}
    (h₁ : Vᵀ *ᵥ r₁ = s₁ • r₁) (h₂ : Vᵀ *ᵥ r₂ = s₂ • r₂) :
    Matrix.kroneckerSum Vᵀ Vᵀ *ᵥ (symmDyad r₁ r₂).vec = (s₁ + s₂) • (symmDyad r₁ r₂).vec := by
  have hk₁ := Matrix.kroneckerSum_mulVec_mul_of_mulVec_eq_smul h₂ h₁
  have hk₂ := Matrix.kroneckerSum_mulVec_mul_of_mulVec_eq_smul h₁ h₂
  have hvec : (symmDyad r₁ r₂).vec =
      (1 / 2 : ℝ) • ((fun ij : ι × ι ↦ r₂ ij.1 * r₁ ij.2) +
        (fun ij : ι × ι ↦ r₁ ij.1 * r₂ ij.2)) := by
    ext ⟨j, i⟩
    simp [Matrix.vec, symmDyad_apply, mul_comm]
    ring
  rw [hvec, Matrix.mulVec_smul, Matrix.mulVec_add, hk₁, hk₂, add_comm s₂ s₁, ← smul_add,
    smul_comm]

/-- When `s₁ + s₂ = lam`, `symmDyad r₁ r₂` belongs to `symmEigenmatrixSubspace V lam`. -/
theorem symmDyad_mem_symmEigenmatrixSubspace {ι : Type*} [Fintype ι] {V : Matrix ι ι ℝ}
    {r₁ r₂ : ι → ℝ} {s₁ s₂ lam : ℝ} (h₁ : Vᵀ *ᵥ r₁ = s₁ • r₁) (h₂ : Vᵀ *ᵥ r₂ = s₂ • r₂)
    (hlam : s₁ + s₂ = lam) :
    symmDyad r₁ r₂ ∈ symmEigenmatrixSubspace V lam := by
  rw [mem_symmEigenmatrixSubspace_iff, ← hlam]
  exact isSymmEigenmatrix_symmDyad h₁ h₂

end SymmDyad

/-! ### 3. Completeness, Linear Independence, and Dimension Bounds -/

section EigenbasisSpan

private lemma mul_mul_transpose_eq_sum_symmDyad {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (ι → ℝ)) {D : Matrix ι ι ℝ} (hD : D.IsSymm) :
    ((Pi.basisFun ℝ ι).toMatrix b) * D * ((Pi.basisFun ℝ ι).toMatrix b)ᵀ =
      ∑ j, ∑ m, D j m • symmDyad (b j) (b m) := by
  have hQ : ∀ i j, ((Pi.basisFun ℝ ι).toMatrix b) i j = b j i := fun i j ↦ by
    simp [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    symmDyad_apply, smul_eq_mul, hQ]
  have hL : (∑ x, (∑ j, b j i * D j x) * b x k) = ∑ j, ∑ m, D j m * (b j i * b m k) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hR : (∑ j, ∑ m, D j m * ((b j i * b m k + b m i * b j k) / 2)) =
      (1 / 2 : ℝ) * ((∑ j, ∑ m, D j m * (b j i * b m k)) +
        (∑ j, ∑ m, D j m * (b m i * b j k))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hswap : (∑ j, ∑ m, D j m * (b m i * b j k)) = ∑ j, ∑ m, D j m * (b j i * b m k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hD.apply j m]
  rw [hL, hR, hswap]
  ring

/-- **Completeness of symmetric dyadic eigenmatrices**: if `b : Module.Basis ι ℝ (ι → ℝ)` is an
eigenbasis of `Vᵀ` with eigenvalues `s`, then the symmetric eigenmatrices of `V` with eigenvalue
`lam` are precisely the `ℝ`-linear combinations of `symmDyad (b j) (b m)` with `s j + s m = lam`. -/
theorem isSymmEigenmatrix_iff_mem_span_symmDyad {ι : Type*} [Fintype ι] {V : Matrix ι ι ℝ}
    {s : ι → ℝ} (b : Module.Basis ι ℝ (ι → ℝ)) (hb : ∀ j, Vᵀ *ᵥ b j = s j • b j)
    {B : Matrix ι ι ℝ} {lam : ℝ} :
    isSymmEigenmatrix V B lam ↔
      B ∈ Submodule.span ℝ { P | ∃ j m, s j + s m = lam ∧ P = symmDyad (b j) (b m) } := by
  classical
  let S : Set (Matrix ι ι ℝ) := { P | ∃ j m, s j + s m = lam ∧ P = symmDyad (b j) (b m) }
  refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
  · rw [isSymmEigenmatrix_iff, isEigenmatrix_iff] at hB
    let Q := (Pi.basisFun ℝ ι).toMatrix b
    let R := b.toMatrix (Pi.basisFun ℝ ι)
    have hQR : Q * R = 1 := Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun ℝ ι) b
    have hRQ : R * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b (Pi.basisFun ℝ ι)
    have hQ_apply : ∀ i j, Q i j = b j i := fun i j ↦ by
      simp [Q, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    have hVQ : Vᵀ * Q = Q * Matrix.diagonal s := by
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_diagonal]
      have hij : (∑ k, Vᵀ i k * Q k j) = (Vᵀ *ᵥ b j) i := by
        simp only [Matrix.mulVec, dotProduct, hQ_apply]
      rw [hij, hb j, Pi.smul_apply, smul_eq_mul, hQ_apply, mul_comm]
    have hRV : R * Vᵀ = Matrix.diagonal s * R := by
      calc
        R * Vᵀ = R * Vᵀ * (Q * R) := by rw [hQR, Matrix.mul_one]
        _ = R * (Vᵀ * Q) * R := by simp only [Matrix.mul_assoc]
        _ = (R * Q) * Matrix.diagonal s * R := by rw [hVQ]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal s * R := by rw [hRQ, Matrix.one_mul]
    have hVRt : V * Rᵀ = Rᵀ * Matrix.diagonal s := by
      have ht := congrArg Matrix.transpose hRV
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using ht
    let D : Matrix ι ι ℝ := R * B * Rᵀ
    have hD_symm : D.IsSymm := by
      rw [Matrix.IsSymm]
      simp only [D, Matrix.transpose_mul, Matrix.transpose_transpose, hB.1.eq, Matrix.mul_assoc]
    have hD_eig : Matrix.diagonal s * D + D * Matrix.diagonal s = lam • D := by
      calc
        Matrix.diagonal s * D + D * Matrix.diagonal s
          = (Matrix.diagonal s * R) * B * Rᵀ + R * B * (Rᵀ * Matrix.diagonal s) := by
            simp only [D, Matrix.mul_assoc]
        _ = (R * Vᵀ) * B * Rᵀ + R * B * (V * Rᵀ) := by rw [hRV, hVRt]
        _ = R * (Vᵀ * B + B * V) * Rᵀ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = R * (lam • B) * Rᵀ := by rw [hB.2]
        _ = lam • D := by simp only [D, Matrix.mul_smul, Matrix.smul_mul]
    have hD_zero : ∀ j m, s j + s m ≠ lam → D j m = 0 := by
      intro j m hne
      have he := Matrix.ext_iff.mpr hD_eig j m
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
        smul_eq_mul] at he
      have hmul : (s j + s m - lam) * D j m = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
    have hB_eq : B = Q * D * Qᵀ := by
      calc
        B = (Q * R) * B * (Q * R)ᵀ := by
              rw [hQR, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
        _ = Q * D * Qᵀ := by simp only [D, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hB_eq, mul_mul_transpose_eq_sum_symmDyad b hD_symm]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun m _ ↦ ?_
    by_cases hjm : s j + s m = lam
    · exact Submodule.smul_mem _ (D j m) (Submodule.subset_span ⟨j, m, hjm, rfl⟩)
    · rw [hD_zero j m hjm, zero_smul]
      exact Submodule.zero_mem _
  · have hle : Submodule.span ℝ S ≤ symmEigenmatrixSubspace V lam := by
      refine Submodule.span_le.mpr ?_
      rintro P ⟨j, m, hjm, rfl⟩
      exact symmDyad_mem_symmEigenmatrixSubspace (hb j) (hb m) hjm
    exact mem_symmEigenmatrixSubspace_iff.mp (hle hB)

/-- The symmetric eigenmatrix subspace equals the span of the matching symmetric dyads `P_{jm}`
whenever `Vᵀ` admits an eigenbasis `b`. -/
theorem symmEigenmatrixSubspace_eq_span_symmDyad {ι : Type*} [Fintype ι] {V : Matrix ι ι ℝ}
    {s : ι → ℝ} (b : Module.Basis ι ℝ (ι → ℝ)) (hb : ∀ j, Vᵀ *ᵥ b j = s j • b j) (lam : ℝ) :
    symmEigenmatrixSubspace V lam =
      Submodule.span ℝ { P | ∃ j m, s j + s m = lam ∧ P = symmDyad (b j) (b m) } := by
  ext B
  exact (mem_symmEigenmatrixSubspace_iff).trans (isSymmEigenmatrix_iff_mem_span_symmDyad b hb)

/-- Under an eigenbasis `b` of `Vᵀ` with eigenvalues `s`, every nonzero symmetric eigenmatrix of `V`
has eigenvalue of the form `s j + s m`. -/
theorem isSymmEigenmatrix_exists_pair_sum_of_ne_zero {ι : Type*} [Fintype ι]
    {V B : Matrix ι ι ℝ} {lam : ℝ} {s : ι → ℝ} (b : Module.Basis ι ℝ (ι → ℝ))
    (hb : ∀ j, Vᵀ *ᵥ b j = s j • b j) (hB_ne : B ≠ 0) (hB : isSymmEigenmatrix V B lam) :
    ∃ j m, s j + s m = lam := by
  by_contra hno
  push Not at hno
  have hmem := (isSymmEigenmatrix_iff_mem_span_symmDyad b hb).mp hB
  have hempty : { P : Matrix ι ι ℝ | ∃ j m, s j + s m = lam ∧ P = symmDyad (b j) (b m) } = ∅ := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨j, m, hjm, _⟩
    exact hno j m hjm
  rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hmem
  exact hB_ne hmem

/-- **Linear independence of symmetric dyadic products**: for any linearly independent family
`r : κ → (ι → ℝ)` indexed by a linear order `κ`, the symmetric dyadic matrices
`symmDyad (r j) (r m)` with `j ≤ m` are linearly independent over `ℝ`. -/
theorem linearIndependent_symmDyad_of_linearIndependent {κ ι : Type*} [LinearOrder κ]
    {r : κ → (ι → ℝ)} (hr : LinearIndependent ℝ r) :
    LinearIndependent ℝ
      (fun p : { p : κ × κ // p.1 ≤ p.2 } ↦ symmDyad (r p.1.1) (r p.1.2)) := by
  classical
  let M := Submodule.span ℝ (Set.range r)
  let b₀ : Module.Basis κ ℝ M := Module.Basis.span hr
  have hb₀ : ∀ j, (b₀ j : ι → ℝ) = r j := fun j ↦ Module.Basis.coe_span_apply hr j
  rw [linearIndependent_iff']
  intro s c hsum p₀ hp₀
  rcases p₀ with ⟨⟨j₀, m₀⟩, hj₀m₀⟩
  have hrow : ∀ i : ι,
      ∑ p ∈ s, c p • ((r p.1.1 i / 2) • b₀ p.1.2 + (r p.1.2 i / 2) • b₀ p.1.1) = 0 := by
    intro i
    apply Submodule.subtype_injective M
    simp only [map_sum, map_smul, map_add, Submodule.coe_subtype, hb₀, map_zero]
    ext k
    have hik := Matrix.ext_iff.mpr hsum i k
    simp only [Matrix.sum_apply, Matrix.smul_apply, symmDyad_apply, Matrix.zero_apply,
      Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hik ⊢
    convert hik using 2 with p _
    ring
  have hcoord₁ : ∀ i : ι,
      ∑ p ∈ s, ((if p.1.2 = m₀ then (c p / 2) * r p.1.1 i else 0) +
        (if p.1.1 = m₀ then (c p / 2) * r p.1.2 i else 0)) = 0 := by
    intro i
    have hi := congrArg (b₀.coord m₀) (hrow i)
    simp only [map_sum, map_smul, map_add, smul_eq_mul, Module.Basis.coord_apply,
      Module.Basis.repr_self_apply, map_zero] at hi
    convert hi using 2 with p _
    split_ifs <;> ring
  have hvec : (∑ p ∈ s, ((if p.1.2 = m₀ then (c p / 2) • b₀ p.1.1 else 0) +
      (if p.1.1 = m₀ then (c p / 2) • b₀ p.1.2 else 0))) = 0 := by
    apply Submodule.subtype_injective M
    rw [map_sum, map_zero]
    ext i
    rw [Finset.sum_apply, Pi.zero_apply, ← hcoord₁ i]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [map_add, Pi.add_apply]
    congr 1 <;> split_ifs <;> simp [hb₀]
  have hcoord₂ := congrArg (b₀.coord j₀) hvec
  rw [map_sum, map_zero] at hcoord₂
  have hterm : ∀ p ∈ s,
      b₀.coord j₀ ((if p.1.2 = m₀ then (c p / 2) • b₀ p.1.1 else 0) +
        (if p.1.1 = m₀ then (c p / 2) • b₀ p.1.2 else 0)) =
        if p = ⟨(j₀, m₀), hj₀m₀⟩ then (if j₀ = m₀ then c p else c p / 2) else 0 := by
    intro p _
    rcases p with ⟨⟨j, m⟩, hjm⟩
    by_cases hp : (⟨(j, m), hjm⟩ : { p : κ × κ // p.1 ≤ p.2 }) = ⟨(j₀, m₀), hj₀m₀⟩
    · rw [hp]
      simp only [ite_true]
      by_cases heq : j₀ = m₀
      · subst heq
        simp only [ite_true, map_add, map_smul, smul_eq_mul, Module.Basis.coord_apply,
          Module.Basis.repr_self_apply, mul_one]
        ring
      · simp only [heq, ite_false, ite_true, add_zero, map_smul, smul_eq_mul,
          Module.Basis.coord_apply, Module.Basis.repr_self_apply, mul_one]
    · have hne : ¬ (j = j₀ ∧ m = m₀) := fun h ↦ hp (Subtype.ext (Prod.ext h.1 h.2))
      have hne_swap : ¬ (j = m₀ ∧ m = j₀) := fun h ↦ by
        have hmle : m₀ ≤ j₀ := h.1 ▸ h.2 ▸ hjm
        have heq : j₀ = m₀ := le_antisymm hj₀m₀ hmle
        exact hne ⟨h.1.trans heq.symm, h.2.trans heq⟩
      have t1 : b₀.coord j₀ (if m = m₀ then (c ⟨(j, m), hjm⟩ / 2) • b₀ j else 0) = 0 := by
        split_ifs with hm
        · simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply,
            Module.Basis.repr_self_apply]
          split_ifs with hj
          · exact False.elim (hne ⟨hj, hm⟩)
          · simp
        · simp
      have t2 : b₀.coord j₀ (if j = m₀ then (c ⟨(j, m), hjm⟩ / 2) • b₀ m else 0) = 0 := by
        split_ifs with hj
        · simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply,
            Module.Basis.repr_self_apply]
          split_ifs with hm
          · exact False.elim (hne_swap ⟨hj, hm⟩)
          · simp
        · simp
      simp only [hp, ite_false, map_add]
      rw [t1, t2, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoord₂
  simp only [hp₀, ite_true] at hcoord₂
  split_ifs at hcoord₂
  · exact hcoord₂
  · linarith

/-- **Linear independence of basis dyads**: for any basis `b : Module.Basis ι ℝ (ι → ℝ)` indexed by
a linear order `ι`, the upper-triangular symmetric dyads `symmDyad (b p.1.1) (b p.1.2)` with
`p.1 ≤ p.2` are linearly independent over `ℝ`. -/
theorem linearIndependent_symmDyad_basis {ι : Type*} [LinearOrder ι]
    (b : Module.Basis ι ℝ (ι → ℝ)) :
    LinearIndependent ℝ
      (fun p : { p : ι × ι // p.1 ≤ p.2 } ↦ symmDyad (b p.1.1) (b p.1.2)) :=
  linearIndependent_symmDyad_of_linearIndependent b.linearIndependent

private def symmPairFinSuccEquiv (N : ℕ) :
    { p : Fin (N + 1) × Fin (N + 1) // p.1 ≤ p.2 } ≃
      { p : Fin N × Fin N // p.1 ≤ p.2 } ⊕ Fin (N + 1) where
  toFun p :=
    if h : p.1.2.1 < N then
      Sum.inl ⟨(⟨p.1.1.1, Nat.lt_of_le_of_lt p.2 h⟩, ⟨p.1.2.1, h⟩), p.2⟩
    else
      Sum.inr p.1.1
  invFun
    | Sum.inl q => ⟨(q.1.1.castSucc, q.1.2.castSucc), Fin.castSucc_le_castSucc_iff.mpr q.2⟩
    | Sum.inr i => ⟨(i, Fin.last N), Fin.le_last i⟩
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    by_cases h : j.1 < N
    · simp [h]
    · have hjlt : j.1 < N + 1 := j.isLt
      have hj : j = Fin.last N := by
        rw [Fin.ext_iff, Fin.val_last]
        omega
      subst hj
      simp
  right_inv
    | Sum.inl ⟨⟨i, j⟩, hij⟩ => by
      simp [Fin.val_castSucc]
    | Sum.inr i => by
      simp

/-- Exact count of upper-triangular index pairs `(j, m)` with `j ≤ m` in `Fin N × Fin N`:
`N * (N + 1) / 2`. -/
theorem card_symmPair_fin (N : ℕ) :
    Fintype.card { p : Fin N × Fin N // p.1 ≤ p.2 } = N * (N + 1) / 2 := by
  induction N with
  | zero =>
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun p ↦ Fin.elim0 p.1.1⟩
  | succ N ih =>
    rw [Fintype.card_congr (symmPairFinSuccEquiv N), Fintype.card_sum, Fintype.card_fin, ih]
    have hdiv : N * (N + 1) / 2 + (N + 1) = (N * (N + 1) + 2 * (N + 1)) / 2 := by
      rw [Nat.add_mul_div_left _ _ (by norm_num)]
    rw [hdiv]
    congr 1
    ring

/-- Monotonicity of the upper-triangular pair count: when `N ≤ n`,
`Fintype.card { p : Fin N × Fin N // p.1 ≤ p.2 } ≤ n * (n + 1) / 2`. -/
theorem card_symmPair_fin_le {N n : ℕ} (hN : N ≤ n) :
    Fintype.card { p : Fin N × Fin N // p.1 ≤ p.2 } ≤ n * (n + 1) / 2 := by
  rw [card_symmPair_fin N]
  exact Nat.div_le_div_right (Nat.mul_le_mul hN (Nat.add_le_add_right hN 1))

/-- Upper bound `N * (N + 1) / 2 ≤ n * (n + 1) / 2` for `N` linearly independent vectors in
`Fin n → ℝ`. -/
theorem card_symmPair_le_of_linearIndependent {N n : ℕ} {r : Fin N → (Fin n → ℝ)}
    (hr : LinearIndependent ℝ r) :
    Fintype.card { p : Fin N × Fin N // p.1 ≤ p.2 } ≤ n * (n + 1) / 2 := by
  have hle : N ≤ n := by
    simpa [Fintype.card_fin, Module.finrank_fin_fun] using hr.fintype_card_le_finrank
  exact card_symmPair_fin_le hle

/-- Exact dimension of `symmEigenmatrixSubspace V lam` when `Vᵀ` admits an eigenbasis `b`:
`Module.finrank ℝ (symmEigenmatrixSubspace V lam)` equals the number of upper-triangular pairs
`(j, m)` with `j ≤ m` and `s j + s m = lam`. -/
theorem finrank_symmEigenmatrixSubspace_eq_card {ι : Type*} [Fintype ι] [LinearOrder ι]
    {V : Matrix ι ι ℝ} {s : ι → ℝ} (b : Module.Basis ι ℝ (ι → ℝ))
    (hb : ∀ j, Vᵀ *ᵥ b j = s j • b j) (lam : ℝ) :
    Module.finrank ℝ (symmEigenmatrixSubspace V lam) =
      Fintype.card { p : ι × ι // p.1 ≤ p.2 ∧ s p.1 + s p.2 = lam } := by
  classical
  let T := { p : ι × ι // p.1 ≤ p.2 ∧ s p.1 + s p.2 = lam }
  let f : T → Matrix ι ι ℝ := fun p ↦ symmDyad (b p.1.1) (b p.1.2)
  have hli : LinearIndependent ℝ f :=
    (linearIndependent_symmDyad_basis b).comp (fun p : T ↦ ⟨p.1, p.2.1⟩)
      fun _ _ h ↦ Subtype.ext (congrArg (fun q : { p : ι × ι // p.1 ≤ p.2 } ↦ q.1) h)
  have hrange : Set.range f = { P | ∃ j m, s j + s m = lam ∧ P = symmDyad (b j) (b m) } := by
    ext P
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨j, m⟩, _, hjm⟩, rfl⟩
      exact ⟨j, m, hjm, rfl⟩
    · rintro ⟨j, m, hjm, rfl⟩
      rcases le_total j m with hle | hle
      · exact ⟨⟨(j, m), hle, hjm⟩, rfl⟩
      · exact ⟨⟨(m, j), hle, by rw [add_comm, hjm]⟩, symmDyad_comm _ _⟩
  have hspan : symmEigenmatrixSubspace V lam = Submodule.span ℝ (Set.range f) := by
    rw [hrange]
    exact symmEigenmatrixSubspace_eq_span_symmDyad b hb lam
  let bsub : Module.Basis T ℝ (symmEigenmatrixSubspace V lam) :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan.symm)
  exact Module.finrank_eq_card_basis bsub

end EigenbasisSpan

/-! ### 4. Concrete Benchmarks from Sections 4 and 5 -/

section Witnesses

/-- Concrete two-dimensional witness from Section 4: for `V` with rows `(-1, 2)` and `(1, 0)`,
the vectors `r₁ = (2, -2)` and `r₂ = (1, 2)` satisfy `Vᵀ *ᵥ r₁ = (-2) • r₁` and
`Vᵀ *ᵥ r₂ = 1 • r₂`, so `symmDyad r₁ r₂` is a nonzero symmetric eigenmatrix with eigenvalue `-1`.
-/
theorem ex2d_symmEigenmatrix_witness :
    let V : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -1 else 2) else (if j = 0 then 1 else 0)
    let r₁ : Fin 2 → ℝ := ![2, -2]
    let r₂ : Fin 2 → ℝ := ![1, 2]
    isSymmEigenmatrix V (symmDyad r₁ r₂) (-1) ∧ symmDyad r₁ r₂ ≠ 0 := by
  intro V r₁ r₂
  have h₁ : Vᵀ *ᵥ r₁ = (-2 : ℝ) • r₁ := by
    ext i
    fin_cases i
    · simp [V, r₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · simp [V, r₁, Matrix.mulVec, dotProduct]
  have h₂ : Vᵀ *ᵥ r₂ = (1 : ℝ) • r₂ := by
    ext i
    fin_cases i
    · simp [V, r₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · simp [V, r₂, Matrix.mulVec, dotProduct]
  refine ⟨?_, ?_⟩
  · convert isSymmEigenmatrix_symmDyad h₁ h₂ using 1
    norm_num
  · rw [ne_eq, symmDyad_eq_zero_iff]
    rintro (hr | hr)
    · have h0 := congrFun hr 0
      simp [r₁] at h0
    · have h0 := congrFun hr 0
      simp [r₂] at h0

/-- Concrete three-dimensional degenerate-eigenvalue witness from Section 5: for
`V = Matrix.diagonal ![5, 2, -1]`, both `P₂₂ = symmDyad (e 1) (e 1)` and
`P₁₃ = symmDyad (e 0) (e 2)` lie in `symmEigenmatrixSubspace V 4`, so `P₂₂ + b • P₁₃` lies in the
subspace for every `b : ℝ`. -/
theorem ex3d_degenerate_mem_subspace (b : ℝ) :
    let d : Fin 3 → ℝ := ![5, 2, -1]
    let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d
    let e := Pi.basisFun ℝ (Fin 3)
    symmDyad (e 1) (e 1) + b • symmDyad (e 0) (e 2) ∈ symmEigenmatrixSubspace V 4 := by
  intro d V e
  have heig : ∀ j : Fin 3, Vᵀ *ᵥ e j = d j • e j := fun j ↦ by
    ext i
    fin_cases j <;> fin_cases i <;>
      simp [d, V, e, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h22 : symmDyad (e 1) (e 1) ∈ symmEigenmatrixSubspace V 4 :=
    symmDyad_mem_symmEigenmatrixSubspace (heig 1) (heig 1) (by norm_num [d])
  have h13 : symmDyad (e 0) (e 2) ∈ symmEigenmatrixSubspace V 4 :=
    symmDyad_mem_symmEigenmatrixSubspace (heig 0) (heig 2) (by norm_num [d])
  exact Submodule.add_mem _ h22 (Submodule.smul_mem _ b h13)

/-- Negative sharpness witness on the three-dimensional diagonal matrix
`Matrix.diagonal ![5, 2, -1]`: since no pair sum of eigenvalues `{5, 2, -1}` equals `3`, the only
symmetric eigenmatrix for `lam = 3` is `0`. -/
theorem ex3d_non_eigenvalue_trivial {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : isSymmEigenmatrix (Matrix.diagonal (![5, 2, -1] : Fin 3 → ℝ)) B 3) : B = 0 := by
  by_contra hB_ne
  let d : Fin 3 → ℝ := ![5, 2, -1]
  let e := Pi.basisFun ℝ (Fin 3)
  have heig : ∀ j : Fin 3, (Matrix.diagonal d)ᵀ *ᵥ e j = d j • e j := fun j ↦ by
    ext i
    fin_cases j <;> fin_cases i <;>
      simp [d, e, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  obtain ⟨j, m, hjm⟩ := isSymmEigenmatrix_exists_pair_sum_of_ne_zero e heig hB_ne hB
  fin_cases j <;> fin_cases m <;> norm_num [d] at hjm

end Witnesses

end Papers.arxiv_2206_03728
