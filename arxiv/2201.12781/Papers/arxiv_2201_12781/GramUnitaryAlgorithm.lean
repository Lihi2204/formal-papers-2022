module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, David M. Alexander, Zhongming
   Chen, Chen Ling, Ziyan Luo, "Low Rank Approximation of Dual Complex Matrices",
   arXiv:2201.12781v1, https://arxiv.org/abs/2201.12781. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12781.EckartYoung

import PaperLib.Algebra.DualNumber.Matrix

/-!
# Unitary Spectral Decomposition Algorithm for Dual Complex Gram Matrices

This module formalizes Algorithm 1 of Section 8.1 of Qi, Alexander, Chen, Ling, and Luo
(`arXiv:2201.12781v1`) under standard Lean axioms: an explicit block-perturbation algorithm for the
unitary spectral decomposition of Hermitian dual complex matrices `B` (in particular Gram matrices
`B = Aᴴ * A`), together with a `Fin 3 × Fin 3` counterexample and sharp repair for the printed
off-diagonal typo on line 1166 of `DCMbrain.tex`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2201_12781`:

* **Algorithm 1**: `alg1DiagBlock`, `alg1BlockDiag`, `alg1SkewPerturb`, `alg1Unitary`,
  `alg1Eigenvalues`, `alg1SkewPerturb_conjTranspose`, `isDualUnitary_alg1Unitary`, `alg1_correct`,
  `alg1_gram_zero_block`, `exists_alg1_decomposition`.
* **Case 1 erratum**: `alg1PrintedSkewPerturb3`, `alg1_printed_line1166_counterexample`.

## Source correspondence

* Section 8.1 Algorithm 1 (, `DCMbrain.tex`, lines 1146–1177):
  `alg1DiagBlock` through `exists_alg1_decomposition`.
* Section 8.1 Algorithm 1 line 1166 erratum (`DCMbrain.tex`, line 1166):
  `alg1PrintedSkewPerturb3`, `alg1_printed_line1166_counterexample`.

## Formalization Notes

* **Section 8.1, Algorithm 1 (, `DCMbrain.tex` line 1166, arXiv:2201.12781v1)**:
  In the display defining `P_I`, the bottom-left `(r, 1)` block is printed as
  `-C_{12}^* / (λ₁ - λ_r)` instead of `-C_{1r}^* / (λ₁ - λ_r)`. Whenever `r ≥ 3` and
  `C_{12} ≠ C_{1r}`, this breaks `P_I^* = -P_I`, makes `U_B = S V̂_B + S P_I^* V̂_B ε` non-unitary,
  and violates `U_B Σ_B U_B^* = B`. Both the repaired algorithm (`alg1_correct`) and an explicit
  `Fin 3 × Fin 3` counterexample (`alg1_printed_line1166_counterexample`) are proved below.
-/

public section

namespace Papers.arxiv_2201_12781

open Matrix DualNumber TrivSqZeroExt
open scoped Matrix ComplexOrder Papers.arxiv_2201_12781

/-! ### 1. Algorithm 1: Unitary spectral decomposition of Hermitian dual complex matrices -/

section Algorithm1

variable {n r : ℕ} {k : Fin r → ℕ}

private lemma ext_dual_matrix {α β : Type*} {X Y : Matrix α β ℂ[ε]}
    (hf : X.map fst = Y.map fst) (hs : X.map snd = Y.map snd) : X = Y := by
  ext i j : 2
  · exact congr_fun₂ hf i j
  · exact congr_fun₂ hs i j

private lemma map_fst_inl_add_inr {α β : Type*} (X Y : Matrix α β ℂ) :
    (X.map (inl : ℂ → ℂ[ε]) + Y.map (inr : ℂ → ℂ[ε])).map fst = X :=
  Matrix.ext fun _ _ ↦ by simp

private lemma map_snd_inl_add_inr {α β : Type*} (X Y : Matrix α β ℂ) :
    (X.map (inl : ℂ → ℂ[ε]) + Y.map (inr : ℂ → ℂ[ε])).map snd = Y :=
  Matrix.ext fun _ _ ↦ by simp

private lemma reindex_conjTranspose_eq {α β : Type*} (e : α ≃ β) (M : Matrix α α ℂ) :
    (Matrix.reindex e e M)ᴴ = Matrix.reindex e e Mᴴ :=
  Matrix.ext fun _ _ ↦ by simp [reindex_apply, conjTranspose_apply]

private lemma reindex_mul_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M N : Matrix α α ℂ) :
    Matrix.reindex e e M * Matrix.reindex e e N = Matrix.reindex e e (M * N) :=
  Matrix.ext fun _ _ ↦ by
    simp only [Matrix.mul_apply, reindex_apply, submatrix_apply]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

private lemma reindex_one_eq {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    Matrix.reindex e e (1 : Matrix α α ℂ) = 1 :=
  Matrix.ext fun a b ↦ by
    by_cases h : a = b <;> simp [reindex_apply, Matrix.one_apply, h, e.symm.injective.ne]

private lemma isDualUnitary_of_fst_and_snd {U : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hf : (U.map fst)ᴴ * U.map fst = 1)
    (hs : (U.map fst)ᴴ * U.map snd + (U.map snd)ᴴ * U.map fst = 0) : IsDualUnitary U := by
  rw [isDualUnitary_def]
  exact ext_dual_matrix (by simpa [map_fst_mul, map_fst_conjTranspose] using hf)
    (by simpa [map_snd_mul, map_fst_conjTranspose, map_snd_conjTranspose] using hs)

private lemma fst_unitary_of_mem_unitary {p : ℕ} {U : Matrix (Fin p) (Fin p) ℂ[ε]}
    (hU : U ∈ unitary (Matrix (Fin p) (Fin p) ℂ[ε])) : (U.map fst)ᴴ * U.map fst = 1 := by
  have hU' := (isDualUnitary_def U).mp ((isDualUnitary_iff_mem_unitary U).mpr hU)
  simpa [map_fst_mul, map_fst_conjTranspose] using congrArg (Matrix.map · fst) hU'

section Alg1Defs
variable (e : (Σ i : Fin r, Fin (k i)) ≃ Fin n)

/-- The `i`-th diagonal block `C_{ii}` of `M` under the block partition `e`. -/
def alg1DiagBlock (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin r) :
    Matrix (Fin (k i)) (Fin (k i)) ℂ := Matrix.of fun p q ↦ M (e ⟨i, p⟩) (e ⟨i, q⟩)
/-- Definitional formula for `alg1DiagBlock`. -/
theorem alg1DiagBlock_def (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin r) :
    alg1DiagBlock e M i = Matrix.of fun p q ↦ M (e ⟨i, p⟩) (e ⟨i, q⟩) := by rfl
@[simp, grind =]
theorem alg1DiagBlock_apply (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin r) (p q : Fin (k i)) :
    alg1DiagBlock e M i p q = M (e ⟨i, p⟩) (e ⟨i, q⟩) := by rfl

/-- Block-diagonal matrix `diag(V₁, ..., V_r)` transported along `e`. -/
def alg1BlockDiag (V : (i : Fin r) → Matrix (Fin (k i)) (Fin (k i)) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := Matrix.reindex e e (Matrix.blockDiagonal' V)
/-- Definitional formula for `alg1BlockDiag`. -/
theorem alg1BlockDiag_def (V : (i : Fin r) → Matrix (Fin (k i)) (Fin (k i)) ℂ) :
    alg1BlockDiag e V = Matrix.reindex e e (Matrix.blockDiagonal' V) := by rfl
@[simp, grind =]
theorem alg1BlockDiag_apply_same (V : (i : Fin r) → Matrix (Fin (k i)) (Fin (k i)) ℂ)
    (i : Fin r) (p q : Fin (k i)) : alg1BlockDiag e V (e ⟨i, p⟩) (e ⟨i, q⟩) = V i p q := by
  simp [alg1BlockDiag_def, reindex_apply]
@[simp, grind =]
theorem alg1BlockDiag_apply_ne (V : (i : Fin r) → Matrix (Fin (k i)) (Fin (k i)) ℂ)
    {i j : Fin r} (p : Fin (k i)) (q : Fin (k j)) (hij : i ≠ j) :
    alg1BlockDiag e V (e ⟨i, p⟩) (e ⟨j, q⟩) = 0 := by
  simp [alg1BlockDiag_def, reindex_apply, blockDiagonal'_apply, hij]

/-- Repaired skew-Hermitian perturbation matrix `P_I`, with `(i, j)` block `C_{ij} / (λ_i - λ_j)`
for `i ≠ j` and zero diagonal blocks. -/
noncomputable def alg1SkewPerturb (lam : Fin r → ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b ↦
    if (e.symm a).1 = (e.symm b).1 then 0
    else M a b / ((lam (e.symm a).1 - lam (e.symm b).1 : ℝ) : ℂ)
/-- Definitional formula for `alg1SkewPerturb`. -/
theorem alg1SkewPerturb_def (lam : Fin r → ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
    alg1SkewPerturb e lam M = Matrix.of fun a b ↦
      if (e.symm a).1 = (e.symm b).1 then 0
      else M a b / ((lam (e.symm a).1 - lam (e.symm b).1 : ℝ) : ℂ) := by rfl
@[simp, grind =]
theorem alg1SkewPerturb_apply (lam : Fin r → ℝ) (M : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    alg1SkewPerturb e lam M a b =
      if (e.symm a).1 = (e.symm b).1 then 0
      else M a b / ((lam (e.symm a).1 - lam (e.symm b).1 : ℝ) : ℂ) := by rfl

/-- On any upper off-diagonal block (`i < j`), `alg1SkewPerturb` equals `C_{ij} / (λ_i - λ_j)`. -/
theorem alg1SkewPerturb_block_upper (lam : Fin r → ℝ) (M : Matrix (Fin n) (Fin n) ℂ)
    {i j : Fin r} (hij : i < j) (p : Fin (k i)) (q : Fin (k j)) :
    alg1SkewPerturb e lam M (e ⟨i, p⟩) (e ⟨j, q⟩) =
      M (e ⟨i, p⟩) (e ⟨j, q⟩) / ((lam i - lam j : ℝ) : ℂ) := by
  simp [alg1SkewPerturb_apply, hij.ne]

/-- When `M` is Hermitian, on any lower off-diagonal block (`i < j`), `alg1SkewPerturb` equals
`-C_{ij}^* / (λ_i - λ_j)`. -/
theorem alg1SkewPerturb_block_lower (lam : Fin r → ℝ) {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) {i j : Fin r} (hij : i < j) (p : Fin (k i)) (q : Fin (k j)) :
    alg1SkewPerturb e lam M (e ⟨j, q⟩) (e ⟨i, p⟩) =
      -star (M (e ⟨i, p⟩) (e ⟨j, q⟩)) / ((lam i - lam j : ℝ) : ℂ) := by
  have hMji : M (e ⟨j, q⟩) (e ⟨i, p⟩) = star (M (e ⟨i, p⟩) (e ⟨j, q⟩)) := by
    simpa [conjTranspose_apply] using (congr_fun₂ hM.eq (e ⟨j, q⟩) (e ⟨i, p⟩)).symm
  simp only [alg1SkewPerturb_apply, Equiv.symm_apply_apply, hij.ne', ↓reduceIte, hMji]
  rw [show ((lam j - lam i : ℝ) : ℂ) = -((lam i - lam j : ℝ) : ℂ) by push_cast; ring,
    div_neg, neg_div]

/-- When `M` is Hermitian, `alg1SkewPerturb e lam M` is skew-Hermitian: `P_Iᴴ = -P_I`. -/
theorem alg1SkewPerturb_conjTranspose (lam : Fin r → ℝ) {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) : (alg1SkewPerturb e lam M)ᴴ = -alg1SkewPerturb e lam M :=
  Matrix.ext fun a b ↦ by
    simp only [conjTranspose_apply, Matrix.neg_apply, alg1SkewPerturb_apply]
    split_ifs with hba hab hab
    · simp
    · exact absurd hba.symm hab
    · exact absurd hab.symm hba
    · have hMba : star (M b a) = M a b := by
        simpa [conjTranspose_apply] using congr_fun₂ hM.eq a b
      have hden : ((lam (e.symm b).1 - lam (e.symm a).1 : ℝ) : ℂ) =
          -((lam (e.symm a).1 - lam (e.symm b).1 : ℝ) : ℂ) := by push_cast; ring
      rw [star_div₀, hMba, Complex.star_def, Complex.conj_ofReal, hden, div_neg]

/-- Output dual unitary matrix `U_B = (S * hatV) + (S * P_Iᴴ * hatV) ε`. -/
noncomputable def alg1Unitary (lam : Fin r → ℝ) (S M : Matrix (Fin n) (Fin n) ℂ)
    (V : (i : Fin r) → Matrix (Fin (k i)) (Fin (k i)) ℂ) : Matrix (Fin n) (Fin n) ℂ[ε] :=
  (S * alg1BlockDiag e V).map inl + (S * (alg1SkewPerturb e lam M)ᴴ * alg1BlockDiag e V).map inr
/-- Definitional formula for `alg1Unitary`. -/
theorem alg1Unitary_def (lam : Fin r → ℝ) (S M : Matrix (Fin n) (Fin n) ℂ)
    (V : (i : Fin r) → Matrix (Fin (k i)) (Fin (k i)) ℂ) :
    alg1Unitary e lam S M V = (S * alg1BlockDiag e V).map inl +
      (S * (alg1SkewPerturb e lam M)ᴴ * alg1BlockDiag e V).map inr := by rfl
@[simp, grind =]
theorem map_fst_alg1Unitary (lam : Fin r → ℝ) (S M : Matrix (Fin n) (Fin n) ℂ)
    (V : (i : Fin r) → Matrix (Fin (k i)) (Fin (k i)) ℂ) :
    (alg1Unitary e lam S M V).map fst = S * alg1BlockDiag e V := by
  rw [alg1Unitary_def]; exact map_fst_inl_add_inr _ _
@[simp, grind =]
theorem map_snd_alg1Unitary (lam : Fin r → ℝ) (S M : Matrix (Fin n) (Fin n) ℂ)
    (V : (i : Fin r) → Matrix (Fin (k i)) (Fin (k i)) ℂ) :
    (alg1Unitary e lam S M V).map snd = S * (alg1SkewPerturb e lam M)ᴴ * alg1BlockDiag e V := by
  rw [alg1Unitary_def]; exact map_snd_inl_add_inr _ _

/-- Output dual eigenvalues `σ_B a = λ_i + λ_{i, j} ε`. -/
def alg1Eigenvalues (lam : Fin r → ℝ) (d : (i : Fin r) → Fin (k i) → ℝ) : Fin n → ℝ[ε] :=
  fun a ↦ inl (lam (e.symm a).1) + inr (d (e.symm a).1 (e.symm a).2)
/-- Definitional formula for `alg1Eigenvalues`. -/
theorem alg1Eigenvalues_def (lam : Fin r → ℝ) (d : (i : Fin r) → Fin (k i) → ℝ) :
    alg1Eigenvalues e lam d =
      fun a ↦ inl (lam (e.symm a).1) + inr (d (e.symm a).1 (e.symm a).2) := by rfl
@[simp, grind =]
theorem alg1Eigenvalues_apply (lam : Fin r → ℝ) (d : (i : Fin r) → Fin (k i) → ℝ) (a : Fin n) :
    alg1Eigenvalues e lam d a =
      inl (lam (e.symm a).1) + inr (d (e.symm a).1 (e.symm a).2) := by rfl

private lemma alg1BlockDiag_conjTranspose_mul_self
    {V : (i : Fin r) → Matrix (Fin (k i)) (Fin (k i)) ℂ} (hV : ∀ i, (V i)ᴴ * V i = 1) :
    (alg1BlockDiag e V)ᴴ * alg1BlockDiag e V = 1 := by
  rw [alg1BlockDiag_def, reindex_conjTranspose_eq, reindex_mul_reindex,
    blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
  simp only [hV]
  rw [show (fun i : Fin r ↦ (1 : Matrix (Fin (k i)) (Fin (k i)) ℂ)) = 1 from rfl,
    blockDiagonal'_one, reindex_one_eq]

/-- `alg1Unitary e lam S M V` is dual unitary whenever `S` and each `V i` are complex unitary
and `M` is Hermitian. -/
theorem isDualUnitary_alg1Unitary (lam : Fin r → ℝ) {S M : Matrix (Fin n) (Fin n) ℂ}
    {V : (i : Fin r) → Matrix (Fin (k i)) (Fin (k i)) ℂ}
    (hS : Sᴴ * S = 1) (hM : M.IsHermitian) (hV : ∀ i, (V i)ᴴ * V i = 1) :
    IsDualUnitary (alg1Unitary e lam S M V) := by
  have hhatV := alg1BlockDiag_conjTranspose_mul_self e hV
  have hP := alg1SkewPerturb_conjTranspose e lam hM
  refine isDualUnitary_of_fst_and_snd ?_ ?_
  · rw [map_fst_alg1Unitary, conjTranspose_mul]
    calc (alg1BlockDiag e V)ᴴ * Sᴴ * (S * alg1BlockDiag e V)
        = (alg1BlockDiag e V)ᴴ * (Sᴴ * S) * alg1BlockDiag e V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS, Matrix.mul_one, hhatV]
  · rw [map_fst_alg1Unitary, map_snd_alg1Unitary, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose]
    calc (alg1BlockDiag e V)ᴴ * Sᴴ * (S * (alg1SkewPerturb e lam M)ᴴ * alg1BlockDiag e V) +
          (alg1BlockDiag e V)ᴴ * (alg1SkewPerturb e lam M * Sᴴ) * (S * alg1BlockDiag e V)
        = (alg1BlockDiag e V)ᴴ * (Sᴴ * S) * ((alg1SkewPerturb e lam M)ᴴ * alg1BlockDiag e V) +
          (alg1BlockDiag e V)ᴴ * alg1SkewPerturb e lam M * (Sᴴ * S) * alg1BlockDiag e V := by
            simp only [Matrix.mul_assoc]
      _ = (alg1BlockDiag e V)ᴴ * ((alg1SkewPerturb e lam M)ᴴ + alg1SkewPerturb e lam M) *
            alg1BlockDiag e V := by
            rw [hS, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul]
            simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = 0 := by rw [hP, neg_add_cancel, Matrix.mul_zero, Matrix.zero_mul]

/-- Correctness of the block-grouped Hermitian spectral decomposition: `U_Bᴴ * B * U_B = diag(σ_B)`
and `B = U_B * diag(σ_B) * U_Bᴴ`. -/
theorem alg1_correct {lam : Fin r → ℝ} {B : Matrix (Fin n) (Fin n) ℂ[ε]}
    {S M : Matrix (Fin n) (Fin n) ℂ} {V : (i : Fin r) → Matrix (Fin (k i)) (Fin (k i)) ℂ}
    {d : (i : Fin r) → Fin (k i) → ℝ} (hB : B.IsHermitian) (hlam : Function.Injective lam)
    (hS : Sᴴ * S = 1)
    (hB_fst : B.map fst = S * diagonal (fun a : Fin n ↦ (lam (e.symm a).1 : ℂ)) * Sᴴ)
    (hM_eq : M = Sᴴ * B.map snd * S) (hV : ∀ i, (V i)ᴴ * V i = 1)
    (hC : ∀ i, alg1DiagBlock e M i = V i * diagonal (Complex.ofReal ∘ d i) * (V i)ᴴ) :
    let U_B := alg1Unitary e lam S M V
    let σ_B := alg1Eigenvalues e lam d
    U_Bᴴ * B * U_B = diagonal (ofReal ∘ σ_B) ∧ B = U_B * diagonal (ofReal ∘ σ_B) * U_Bᴴ := by
  intro U_B σ_B
  have hM_herm : M.IsHermitian := by
    have hBs := ((isHermitian_dualComplex_iff B).mp hB).2
    rw [hM_eq, Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hBs.eq, Matrix.mul_assoc]
  have hU_B := isDualUnitary_alg1Unitary e lam hS hM_herm hV
  set D : Matrix (Fin n) (Fin n) ℂ := diagonal fun a : Fin n ↦ (lam (e.symm a).1 : ℂ)
  set P : Matrix (Fin n) (Fin n) ℂ := alg1SkewPerturb e lam M
  set hatV : Matrix (Fin n) (Fin n) ℂ := alg1BlockDiag e V
  have hhatV_unit := alg1BlockDiag_conjTranspose_mul_self e hV
  have hcomm_D : D * hatV = hatV * D := Matrix.ext fun a b ↦ by
    obtain ⟨⟨i, p⟩, rfl⟩ := e.surjective a; obtain ⟨⟨j, q⟩, rfl⟩ := e.surjective b
    simp only [D, hatV, diagonal_mul, mul_diagonal, Equiv.symm_apply_apply]
    by_cases h : i = j
    · subst h; rw [mul_comm]
    · simp [alg1BlockDiag_apply_ne, h]
  have hM_diag : D * Pᴴ + M + P * D =
      Matrix.reindex e e (Matrix.blockDiagonal' fun i : Fin r ↦ alg1DiagBlock e M i) := by
    rw [alg1SkewPerturb_conjTranspose e lam hM_herm]; refine Matrix.ext fun a b ↦ ?_
    obtain ⟨⟨i, p⟩, rfl⟩ := e.surjective a; obtain ⟨⟨j, q⟩, rfl⟩ := e.surjective b
    simp only [Matrix.add_apply, Matrix.mul_neg, Matrix.neg_apply, D, diagonal_mul, mul_diagonal,
      P, alg1SkewPerturb_apply, reindex_apply, submatrix_apply, blockDiagonal'_apply,
      Equiv.symm_apply_apply]
    by_cases hblock : i = j
    · subst hblock; simp [alg1DiagBlock_apply]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hblock), dite_eq_right hblock]
      have hden : ((lam i - lam j : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦ hblock (hlam heq))
      have hsub : -((lam i : ℂ) * (M (e ⟨i, p⟩) (e ⟨j, q⟩) / ((lam i - lam j : ℝ) : ℂ))) +
            M (e ⟨i, p⟩) (e ⟨j, q⟩) +
            M (e ⟨i, p⟩) (e ⟨j, q⟩) / ((lam i - lam j : ℝ) : ℂ) * (lam j : ℂ) =
          M (e ⟨i, p⟩) (e ⟨j, q⟩) - ((lam i - lam j : ℝ) : ℂ) *
            (M (e ⟨i, p⟩) (e ⟨j, q⟩) / ((lam i - lam j : ℝ) : ℂ)) := by push_cast; ring
      rw [hsub, mul_div_cancel₀ _ hden, sub_self]
  have hdiag_fst : (U_Bᴴ * B * U_B).map fst = D := by
    simp only [U_B, map_fst_mul, map_fst_conjTranspose, map_fst_alg1Unitary, hB_fst]
    calc (S * hatV)ᴴ * (S * D * Sᴴ) * (S * hatV)
        = hatVᴴ * (Sᴴ * S) * D * (Sᴴ * S) * hatV := by
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = hatVᴴ * (D * hatV) := by rw [hS, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
      _ = D := by rw [hcomm_D, ← Matrix.mul_assoc, hhatV_unit, Matrix.one_mul]
  have hdiag_snd : (U_Bᴴ * B * U_B).map snd =
      diagonal fun a : Fin n ↦ (d (e.symm a).1 (e.symm a).2 : ℂ) := by
    simp only [U_B, map_snd_mul, map_fst_mul, map_fst_conjTranspose, map_snd_conjTranspose,
      map_fst_alg1Unitary, map_snd_alg1Unitary, hB_fst]
    have h1 : (S * hatV)ᴴ * (S * D * Sᴴ) * (S * Pᴴ * hatV) = hatVᴴ * (D * Pᴴ) * hatV := by
      rw [conjTranspose_mul]
      calc hatVᴴ * Sᴴ * (S * D * Sᴴ) * (S * Pᴴ * hatV)
          = hatVᴴ * (Sᴴ * S) * D * (Sᴴ * S) * Pᴴ * hatV := by simp only [Matrix.mul_assoc]
        _ = hatVᴴ * (D * Pᴴ) * hatV := by rw [hS]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    have h2 : (S * hatV)ᴴ * B.map snd * (S * hatV) = hatVᴴ * M * hatV := by
      rw [conjTranspose_mul, hM_eq]; simp only [Matrix.mul_assoc]
    have h3 : (S * Pᴴ * hatV)ᴴ * (S * D * Sᴴ) * (S * hatV) = hatVᴴ * (P * D) * hatV := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      calc hatVᴴ * (P * Sᴴ) * (S * D * Sᴴ) * (S * hatV)
          = hatVᴴ * P * (Sᴴ * S) * D * (Sᴴ * S) * hatV := by simp only [Matrix.mul_assoc]
        _ = hatVᴴ * (P * D) * hatV := by rw [hS]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [Matrix.add_mul, h1, h2, h3, ← add_assoc, ← Matrix.add_mul, ← Matrix.add_mul,
      ← Matrix.mul_add, ← Matrix.mul_add, hM_diag,
      show hatV = Matrix.reindex e e (Matrix.blockDiagonal' V) from alg1BlockDiag_def ..,
      reindex_conjTranspose_eq, reindex_mul_reindex, reindex_mul_reindex,
      blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
    have hblk : (fun i : Fin r ↦ (V i)ᴴ * alg1DiagBlock e M i * V i) =
        fun i : Fin r ↦ diagonal (Complex.ofReal ∘ d i) := funext fun i ↦ by
      rw [hC i]
      calc (V i)ᴴ * (V i * diagonal (Complex.ofReal ∘ d i) * (V i)ᴴ) * V i
          = ((V i)ᴴ * V i) * diagonal (Complex.ofReal ∘ d i) * ((V i)ᴴ * V i) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hV i, Matrix.one_mul, Matrix.mul_one]
    rw [hblk, blockDiagonal'_diagonal]; refine Matrix.ext fun a b ↦ ?_
    simp only [reindex_apply, submatrix_apply, diagonal_apply, Function.comp_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, e.symm.injective.ne hab]
  have hdiag : U_Bᴴ * B * U_B = diagonal (ofReal ∘ σ_B) := ext_dual_matrix
    (by rw [hdiag_fst]; ext a b; by_cases h : a = b <;> simp [D, σ_B, h])
    (by rw [hdiag_snd]; ext a b; by_cases h : a = b <;> simp [σ_B, h])
  refine ⟨hdiag, ?_⟩
  calc B = (U_B * U_Bᴴ) * B * (U_B * U_Bᴴ) := by
        rw [hU_B.mul_conjTranspose_self, Matrix.one_mul, Matrix.mul_one]
    _ = U_B * (U_Bᴴ * B * U_B) * U_Bᴴ := by simp only [Matrix.mul_assoc]
    _ = U_B * diagonal (ofReal ∘ σ_B) * U_Bᴴ := by rw [hdiag]

/-- For a Gram matrix `Aᴴ * A`, any block `i` with `lam i = 0` has `alg1DiagBlock e M i = 0`,
hence `d i = 0` and `0 ≤ alg1Eigenvalues e lam d a`. -/
theorem alg1_gram_zero_block {m : ℕ} {lam : Fin r → ℝ}
    (A : Matrix (Fin m) (Fin n) ℂ[ε]) {S M : Matrix (Fin n) (Fin n) ℂ} (hS : Sᴴ * S = 1)
    (hB_fst : (Aᴴ * A).map fst = S * diagonal (fun a : Fin n ↦ (lam (e.symm a).1 : ℂ)) * Sᴴ)
    (hM_eq : M = Sᴴ * (Aᴴ * A).map snd * S) :
    (∀ i : Fin r, 0 < k i → 0 ≤ lam i) ∧
    (∀ i : Fin r, lam i = 0 → alg1DiagBlock e M i = 0) ∧
    (∀ (V : (i : Fin r) → Matrix (Fin (k i)) (Fin (k i)) ℂ) (d : (i : Fin r) → Fin (k i) → ℝ),
      (∀ i, (V i)ᴴ * V i = 1) →
      (∀ i, alg1DiagBlock e M i = V i * diagonal (Complex.ofReal ∘ d i) * (V i)ᴴ) →
      (∀ i, lam i = 0 → d i = 0) ∧ ∀ a, 0 ≤ alg1Eigenvalues e lam d a) := by
  have hgram_st : (A.map fst * S)ᴴ * (A.map fst * S) =
      diagonal fun a : Fin n ↦ (lam (e.symm a).1 : ℂ) := by
    calc (A.map fst * S)ᴴ * (A.map fst * S)
        = Sᴴ * ((Aᴴ * A).map fst) * S := by
            rw [conjTranspose_mul, map_fst_mul, map_fst_conjTranspose]; simp only [Matrix.mul_assoc]
      _ = (Sᴴ * S) * diagonal (fun a : Fin n ↦ (lam (e.symm a).1 : ℂ)) * (Sᴴ * S) := by
            rw [hB_fst]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hS, Matrix.one_mul, Matrix.mul_one]
  have hdiag_norm : ∀ a : Fin n,
      (lam (e.symm a).1 : ℂ) = ∑ row : Fin m, (‖(A.map fst * S) row a‖ ^ 2 : ℂ) := fun a ↦ by
    have ha := (congr_fun₂ hgram_st a a).symm
    rw [diagonal_apply_eq, Matrix.mul_apply] at ha
    refine ha.trans (Finset.sum_congr rfl fun row _ ↦ ?_)
    rw [conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hlam_nn_idx : ∀ a : Fin n, 0 ≤ lam (e.symm a).1 := fun a ↦ by
    have hre := congrArg Complex.re (hdiag_norm a)
    simp only [Complex.ofReal_re, Complex.re_sum, ← Complex.ofReal_pow] at hre
    rw [hre]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcol_zero : ∀ i : Fin r, lam i = 0 → ∀ (p : Fin (k i)) (row : Fin m),
      (A.map fst * S) row (e ⟨i, p⟩) = 0 := fun i hi p row ↦ by
    have hre := congrArg Complex.re (hdiag_norm (e ⟨i, p⟩))
    simp only [Equiv.symm_apply_apply, hi, Complex.ofReal_zero, Complex.zero_re, Complex.re_sum,
      ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hre.symm row (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hzero_blk : ∀ i : Fin r, lam i = 0 → alg1DiagBlock e M i = 0 := fun i hi ↦ by
    have hM_expand : M = (A.map fst * S)ᴴ * (A.map snd * S) +
        (A.map snd * S)ᴴ * (A.map fst * S) := by
      rw [hM_eq, map_snd_mul, map_fst_conjTranspose, map_snd_conjTranspose,
        Matrix.mul_add, Matrix.add_mul, conjTranspose_mul, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    refine Matrix.ext fun p q ↦ ?_
    rw [alg1DiagBlock_apply, hM_expand, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      Matrix.zero_apply, Finset.sum_eq_zero (fun row _ ↦ by
        rw [conjTranspose_apply, hcol_zero i hi p row, star_zero, zero_mul]),
      Finset.sum_eq_zero (fun row _ ↦ by rw [hcol_zero i hi q row, mul_zero]), add_zero]
  refine ⟨fun i hk ↦ by simpa using hlam_nn_idx (e ⟨i, ⟨0, hk⟩⟩), hzero_blk, fun V d hV hC ↦ ?_⟩
  have hd_zero : ∀ i : Fin r, lam i = 0 → d i = 0 := fun i hi ↦ by
    have hdiag0 : diagonal (Complex.ofReal ∘ d i) = 0 := by
      calc diagonal (Complex.ofReal ∘ d i)
          = ((V i)ᴴ * V i) * diagonal (Complex.ofReal ∘ d i) * ((V i)ᴴ * V i) := by
              rw [hV i, Matrix.one_mul, Matrix.mul_one]
        _ = (V i)ᴴ * alg1DiagBlock e M i * V i := by rw [hC i]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hzero_blk i hi, Matrix.mul_zero, Matrix.zero_mul]
    funext p; exact Complex.ofReal_eq_zero.mp (by simpa using congr_fun₂ hdiag0 p p)
  refine ⟨hd_zero, fun a ↦ ?_⟩
  rw [alg1Eigenvalues_apply, le_iff]
  simp only [fst_zero, snd_zero, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr,
    zero_add]
  rcases (hlam_nn_idx a).lt_or_eq with hpos | h0
  · exact Or.inl hpos
  · exact Or.inr ⟨h0, by rw [hd_zero (e.symm a).1 h0.symm]; rfl⟩

end Alg1Defs

/-- Existence of grouped spectral-decomposition data for every dual complex matrix `A`. -/
theorem exists_alg1_decomposition {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    ∃ (r : ℕ) (k : Fin r → ℕ) (lam : Fin r → ℝ) (d : (i : Fin r) → Fin (k i) → ℝ)
      (e : (Σ i : Fin r, Fin (k i)) ≃ Fin n) (S : Matrix (Fin n) (Fin n) ℂ)
      (V : (i : Fin r) → Matrix (Fin (k i)) (Fin (k i)) ℂ),
      (∀ p q, Sigma.Lex (· < ·) (fun _ ↦ (· < ·)) p q ↔ e p < e q) ∧
      (∀ i, 0 < k i) ∧ ∑ i, k i = n ∧ StrictAnti lam ∧ (∀ i, 0 ≤ lam i) ∧
      (∀ i, Antitone (d i)) ∧ Sᴴ * S = 1 ∧
      (Aᴴ * A).map fst = S * diagonal (fun a : Fin n ↦ (lam (e.symm a).1 : ℂ)) * Sᴴ ∧
      (∀ i, (V i)ᴴ * V i = 1) ∧
      (∀ i, alg1DiagBlock e (Sᴴ * (Aᴴ * A).map snd * S) i =
        V i * diagonal (Complex.ofReal ∘ d i) * (V i)ᴴ) ∧
      let U_B := alg1Unitary e lam S (Sᴴ * (Aᴴ * A).map snd * S) V
      let σ_B := alg1Eigenvalues e lam d
      IsDualUnitary U_B ∧ Antitone σ_B ∧ (∀ a, 0 ≤ σ_B a) ∧
        σ_B = dualEigenvalues (isHermitian_conjTranspose_mul_self A) ∧
        Aᴴ * A = U_B * diagonal (ofReal ∘ σ_B) * U_Bᴴ := by
  set hH := isHermitian_conjTranspose_mul_self A
  obtain ⟨r, k, lam, _, e, U_ref, hU_ref, he_lex, hk_pos, hsum_k, hlam_anti, _, _, hμ_eq,
    hdiag_ref, _⟩ := exists_grouped_dualEigenvalues hH
  set S : Matrix (Fin n) (Fin n) ℂ := U_ref.map fst
  have hS : Sᴴ * S = 1 := fst_unitary_of_mem_unitary hU_ref
  have hB_fst : (Aᴴ * A).map fst = S * diagonal (fun a : Fin n ↦ (lam (e.symm a).1 : ℂ)) * Sᴴ := by
    have hfst : Sᴴ * (Aᴴ * A).map fst * S = (diagonal (ofReal ∘ dualEigenvalues hH)).map fst := by
      have h := congrArg (Matrix.map · fst) hdiag_ref
      rw [map_fst_mul, map_fst_mul, map_fst_conjTranspose] at h; exact h
    have hD_eq : (diagonal (ofReal ∘ dualEigenvalues hH)).map fst =
        diagonal (fun a : Fin n ↦ (lam (e.symm a).1 : ℂ)) := Matrix.ext fun a b ↦ by
      by_cases hab : a = b
      · subst hab
        have hmu := congrArg fst (hμ_eq (e.symm a).1 (e.symm a).2)
        simp only [e.apply_symm_apply] at hmu; simp [hmu]
      · simp [hab]
    rw [hD_eq] at hfst
    calc (Aᴴ * A).map fst = (S * Sᴴ) * (Aᴴ * A).map fst * (S * Sᴴ) := by
          rw [mul_eq_one_comm.mp hS, Matrix.one_mul, Matrix.mul_one]
      _ = S * (Sᴴ * (Aᴴ * A).map fst * S) * Sᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hfst]
  set M : Matrix (Fin n) (Fin n) ℂ := Sᴴ * (Aᴴ * A).map snd * S
  have hM_herm : M.IsHermitian := by
    have hBs := ((isHermitian_dualComplex_iff (Aᴴ * A)).mp hH).2
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hBs.eq, ← Matrix.mul_assoc]
  have hblk_diag : ∀ i : Fin r, ∃ (Vi : Matrix (Fin (k i)) (Fin (k i)) ℂ) (di : Fin (k i) → ℝ),
      Antitone di ∧ Viᴴ * Vi = 1 ∧
        alg1DiagBlock e M i = Vi * diagonal (Complex.ofReal ∘ di) * Viᴴ := fun i ↦ by
    let Ci : Matrix (Fin (k i)) (Fin (k i)) ℂ[ε] := (alg1DiagBlock e M i).map inl
    have hC_herm : (alg1DiagBlock e M i).IsHermitian := Matrix.ext fun p q ↦ by
      simpa [conjTranspose_apply] using congr_fun₂ hM_herm.eq (e ⟨i, p⟩) (e ⟨i, q⟩)
    have hCi : Ci.IsHermitian := (isHermitian_dualComplex_iff Ci).mpr ⟨by simpa [Ci] using hC_herm,
      by rw [show Ci.map snd = 0 from Matrix.ext fun _ _ ↦ by simp [Ci]]; exact isHermitian_zero⟩
    obtain ⟨Ui, hUi, hUi_diag, _⟩ := exists_unitary_conjTranspose_mul_mul_eq_diagonal hCi
    let Vi := Ui.map fst
    let di : Fin (k i) → ℝ := fun p ↦ (dualEigenvalues hCi p).fst
    have hVi : Viᴴ * Vi = 1 := fst_unitary_of_mem_unitary hUi
    have hfst_diag : Viᴴ * alg1DiagBlock e M i * Vi = diagonal (Complex.ofReal ∘ di) := by
      have h := congrArg (Matrix.map · fst) hUi_diag
      rw [map_fst_mul, map_fst_mul, map_fst_conjTranspose,
        show Ci.map fst = alg1DiagBlock e M i from Matrix.ext fun _ _ ↦ by simp [Ci]] at h
      exact h.trans (Matrix.ext fun p q ↦ by by_cases hpq : p = q <;> simp [di, hpq])
    refine ⟨Vi, di, fun _ _ hpq ↦ fst_mono (antitone_dualEigenvalues hCi hpq), hVi, ?_⟩
    calc alg1DiagBlock e M i = (Vi * Viᴴ) * alg1DiagBlock e M i * (Vi * Viᴴ) := by
          rw [mul_eq_one_comm.mp hVi, Matrix.one_mul, Matrix.mul_one]
      _ = Vi * (Viᴴ * alg1DiagBlock e M i * Vi) * Viᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hfst_diag]
  choose V d hd_anti hV hC using hblk_diag
  obtain ⟨hlam_nn, _, hgram_res⟩ := alg1_gram_zero_block e A hS hB_fst rfl
  obtain ⟨_, hσ_nn⟩ := hgram_res V d hV hC
  have hU_B := isDualUnitary_alg1Unitary e lam hS hM_herm hV
  obtain ⟨hdiag_UB, hfact_UB⟩ := alg1_correct e hH hlam_anti.injective hS hB_fst rfl hV hC
  have hσ_anti : Antitone (alg1Eigenvalues e lam d) := fun a b hab ↦ by
    rcases hab.lt_or_eq with hlt | rfl
    · rcases ha : e.symm a with ⟨i₁, j₁⟩; rcases hb : e.symm b with ⟨i₂, j₂⟩
      have hlex : Sigma.Lex (α := fun i ↦ Fin (k i)) (· < ·) (fun _ ↦ (· < ·))
          ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ := by rw [← ha, ← hb, he_lex]; simpa using hlt
      rw [alg1Eigenvalues_apply, alg1Eigenvalues_apply, ha, hb, le_iff]
      simp only [fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add]
      rcases Sigma.lex_iff.mp hlex with hi | ⟨heq, hj⟩
      · exact Or.inl (hlam_anti hi)
      · dsimp only at heq hj; subst heq; exact Or.inr ⟨rfl, hd_anti _ hj.le⟩
    · exact le_rfl
  exact ⟨r, k, lam, d, e, S, V, he_lex, hk_pos, hsum_k, hlam_anti, fun i ↦ hlam_nn i (hk_pos i),
    hd_anti, hS, hB_fst, hV, hC, hU_B, hσ_anti, hσ_nn,
    dualEigenvalues_eq_of_unitary_diagonal hH hσ_anti
      ((isDualUnitary_iff_mem_unitary _).mp hU_B) hdiag_UB, hfact_UB⟩

end Algorithm1

/-! ### 2. Case 1 erratum for Algorithm 1 (`DCMbrain.tex`, line 1166) -/

section Algorithm1Erratum

/-- Literal `3 × 3` printed skew-Hermitian perturbation matrix whose `(2, 0)` entry is
`-C_{12}^* / (λ₁ - λ₃)` instead of `-C_{13}^* / (λ₁ - λ₃)`. -/
noncomputable def alg1PrintedSkewPerturb3 (lam : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of
    ![![0, M 0 1 / ((lam 0 - lam 1 : ℝ) : ℂ), M 0 2 / ((lam 0 - lam 2 : ℝ) : ℂ)],
      ![-star (M 0 1) / ((lam 0 - lam 1 : ℝ) : ℂ), 0, M 1 2 / ((lam 1 - lam 2 : ℝ) : ℂ)],
      ![-star (M 0 1) / ((lam 0 - lam 2 : ℝ) : ℂ),
        -star (M 1 2) / ((lam 1 - lam 2 : ℝ) : ℂ), 0]]
/-- Definitional formula for `alg1PrintedSkewPerturb3`. -/
theorem alg1PrintedSkewPerturb3_def (lam : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    alg1PrintedSkewPerturb3 lam M = Matrix.of
      ![![0, M 0 1 / ((lam 0 - lam 1 : ℝ) : ℂ), M 0 2 / ((lam 0 - lam 2 : ℝ) : ℂ)],
        ![-star (M 0 1) / ((lam 0 - lam 1 : ℝ) : ℂ), 0, M 1 2 / ((lam 1 - lam 2 : ℝ) : ℂ)],
        ![-star (M 0 1) / ((lam 0 - lam 2 : ℝ) : ℂ),
          -star (M 1 2) / ((lam 1 - lam 2 : ℝ) : ℂ), 0]] := by rfl

/-- Explicit `Fin 3 × Fin 3` counterexample showing that the printed bottom-left entry
`-C_{12}^* / (λ₁ - λ₃)` breaks skew-Hermiticity, dual unitarity, and spectral reconstruction
`B = U_B * Σ_B * U_Bᴴ`, whereas the repaired `alg1SkewPerturb` succeeds. -/
theorem alg1_printed_line1166_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℂ[ε] :=
      (diagonal ![3, 2, 1] : Matrix (Fin 3) (Fin 3) ℂ).map inl +
        (Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]] : Matrix (Fin 3) (Fin 3) ℂ).map inr
    let B : Matrix (Fin 3) (Fin 3) ℂ[ε] := Aᴴ * A
    let lam : Fin 3 → ℝ := ![9, 4, 1]
    let M : Matrix (Fin 3) (Fin 3) ℂ := B.map snd
    let P_printed := alg1PrintedSkewPerturb3 lam M
    let U_printed : Matrix (Fin 3) (Fin 3) ℂ[ε] := (1 : Matrix (Fin 3) (Fin 3) ℂ).map inl +
      P_printedᴴ.map inr
    let σ_B : Fin 3 → ℝ[ε] := fun i ↦ inl (lam i)
    let e : (Σ _ : Fin 3, Fin 1) ≃ Fin 3 :=
      { toFun := fun p ↦ p.1, invFun := fun i ↦ ⟨i, 0⟩,
        left_inv := fun ⟨_, j⟩ ↦ by fin_cases j; rfl, right_inv := fun _ ↦ rfl }
    let U_repaired := alg1Unitary e lam 1 M (fun _ ↦ 1)
    B.map fst = diagonal (fun i : Fin 3 ↦ (lam i : ℂ)) ∧ P_printedᴴ ≠ -P_printed ∧
      ¬IsDualUnitary U_printed ∧ U_printed * diagonal (ofReal ∘ σ_B) * U_printedᴴ ≠ B ∧
      IsDualUnitary U_repaired ∧ B = U_repaired * diagonal (ofReal ∘ σ_B) * U_repairedᴴ := by
  intro A B lam M P_printed U_printed σ_B e U_repaired
  have hB_fst : B.map fst = diagonal (fun i : Fin 3 ↦ (lam i : ℂ)) := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [B, A, lam, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply, map_ofNat] <;>
      norm_num
  have hM_val : M = Matrix.of ![![0, 3, 0], ![3, 0, 0], ![0, 0, 0]] := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [M, B, A, map_snd_mul, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply,
        map_ofNat]
  have hP02 : P_printed 0 2 = 0 := by simp [P_printed, alg1PrintedSkewPerturb3_def, hM_val]
  have hP20 : P_printed 2 0 = -(3 : ℂ) / 8 := by
    simp only [P_printed, alg1PrintedSkewPerturb3_def, hM_val, lam]; norm_num
  have hnot_skew : P_printedᴴ ≠ -P_printed := fun h ↦ by
    have h02 := congr_fun₂ h 0 2
    simp only [conjTranspose_apply, Matrix.neg_apply, hP20, hP02, neg_zero] at h02; norm_num at h02
  have hnot_unit : ¬IsDualUnitary U_printed := fun h ↦ by
    have hsnd := congr_fun₂ (congrArg (Matrix.map · snd) ((isDualUnitary_def U_printed).mp h)) 0 2
    simp only [U_printed, map_snd_mul, map_fst_conjTranspose, map_snd_conjTranspose,
      map_fst_inl_add_inr, map_snd_inl_add_inr, conjTranspose_one, conjTranspose_conjTranspose,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, conjTranspose_apply, hP20, hP02,
      map_snd_one, Matrix.zero_apply] at hsnd
    norm_num at hsnd
  have hnot_eq : U_printed * diagonal (ofReal ∘ σ_B) * U_printedᴴ ≠ B := fun h ↦ by
    have hsnd := congr_fun₂ (congrArg (Matrix.map · snd) h) 0 2
    have hD_fst : (diagonal (ofReal ∘ σ_B)).map fst = diagonal (fun i : Fin 3 ↦ (lam i : ℂ)) :=
      Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [σ_B, hij]
    have hD_snd : (diagonal (ofReal ∘ σ_B)).map snd = 0 :=
      Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [σ_B, hij]
    simp only [U_printed, map_snd_mul, map_fst_mul, map_fst_conjTranspose, map_snd_conjTranspose,
      map_fst_inl_add_inr, map_snd_inl_add_inr, conjTranspose_one, conjTranspose_conjTranspose,
      Matrix.one_mul, Matrix.mul_one, hD_fst, hD_snd, Matrix.mul_zero, Matrix.add_apply,
      diagonal_mul, mul_diagonal, conjTranspose_apply, hP02, hP20, lam] at hsnd
    change _ = M 0 2 at hsnd; rw [hM_val] at hsnd; norm_num at hsnd
  have hB_herm := isHermitian_conjTranspose_mul_self A
  have hM_herm := ((isHermitian_dualComplex_iff B).mp hB_herm).2
  have hlam_inj : Function.Injective lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hC : ∀ i : Fin 3, alg1DiagBlock e M i =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) * diagonal (Complex.ofReal ∘ fun _ : Fin 1 ↦ (0 : ℝ)) *
        (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ := fun i ↦ Matrix.ext fun p q ↦ by
    fin_cases i <;> fin_cases p <;> fin_cases q <;> simp [e, hM_val]
  have hσ_eq : alg1Eigenvalues e lam (fun _ _ ↦ 0) = σ_B := funext fun i ↦ by
    simp [alg1Eigenvalues_apply, e, σ_B]
  refine ⟨hB_fst, hnot_skew, hnot_unit, hnot_eq,
    isDualUnitary_alg1Unitary e lam (by simp) hM_herm (fun _ ↦ by simp), ?_⟩
  rw [← hσ_eq]
  exact (alg1_correct e hB_herm hlam_inj (by simp)
    (by rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one]; exact hB_fst)
    (by rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]) (fun _ ↦ by simp) hC).2

end Algorithm1Erratum

end Papers.arxiv_2201_12781
