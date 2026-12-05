module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Benjamín A. Itzá-Ortiz and Rubén A. Martínez-Avendaño, "Matrices similar to centrosymmetric
matrices", arXiv:2210.04594 (v1), https://arxiv.org/abs/2210.04594 (published in J. Korean Math.
Soc. 59 (2022), no. 5, 997-1013, DOI: 10.4134/JKMS.j220108). Original paper copyright (c) 2022
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal
public import Papers.arxiv_2210_04594.Similarity

import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Rank Reduction, Centrosymmetric Principal Submatrices, and Dilations

This module formalizes the rank-reduction similarity theorem, the full-rank centrosymmetric
dilation theorem, and the complex unitary dilation remarks from Section 1
of Benjamín A. Itzá-Ortiz and Rubén A. Martínez-Avendaño, "Matrices similar to centrosymmetric
matrices" (`arXiv:2210.04594v1`):

1. **Rank-reduction similarity
   (`Papers.arxiv_2210_04594.exists_isConj_fromBlocks_isCentrosymmetric_of_rank`)**:
   over any field `K`, if a block matrix `(A, B; C, D)` of size `n` (with `s × s` upper-left block
   `A` and `(n - s) × (n - s)` lower-right block `D`, `s ≤ n`) admits an `(n - s) × s` matrix
   `X` of rank `r` satisfying `X * A = D * X` and `C = X * B * X`, then `2 * r ≤ n` and the
   matrix is similar to a block matrix `(U, V; W, Z)` whose upper-left `2 * r × 2 * r`
   principal submatrix `U` is centrosymmetric. A single unified block-normal-form and
   reversal-conjugation argument covers all rank regimes simultaneously.
2. **Full-rank centrosymmetric dilation
   (`Papers.arxiv_2210_04594.exists_isConj_isCentrosymmetric_dilation_of_rank`)**:
   over any field `K`, if `X` has full rank `min s (n - s)` and satisfies `X * A = D * X` and
   `C = X * B * X`, then letting `k := max s (n - s)` we have `n ≤ 2 * k` and `M` embeds as the
   upper-left `n × n` principal submatrix of a `(2 * k) × (2 * k)` matrix `(M, B'; C', D')`
   similar to a centrosymmetric matrix.
3. **Complex unitary dilations
   (`Papers.arxiv_2210_04594.exists_unitary_isCentrosymmetric_dilation_of_orthonormal_rows`,
   `Papers.arxiv_2210_04594.exists_unitary_isCentrosymmetric_dilation_of_orthonormal_cols`)**:
   over `ℂ`, when `X` has orthonormal rows (`X * Xᴴ = 1`, forcing `n ≤ 2 * s`) or orthonormal
   columns (`Xᴴ * X = 1`, forcing `s ≤ n - s` and `n ≤ 2 * (n - s)`), extending `X` to a unitary
   square matrix produces a unitary dilation conjugate to a centrosymmetric matrix.

## Main declarations

* `Papers.arxiv_2210_04594.exists_isConj_fromBlocks_isCentrosymmetric_of_rank`:
  similarity to a block matrix with a centrosymmetric `2 * r × 2 * r` principal submatrix when
  `X.rank = r`.
* `Papers.arxiv_2210_04594.exists_isConj_isCentrosymmetric_dilation_of_rank`:
  dilation of size `2 * max s (n - s)` similar to a centrosymmetric matrix when
  `X.rank = min s (n - s)`.
* `Papers.arxiv_2210_04594.exists_unitary_isCentrosymmetric_dilation_of_orthonormal_rows`:
  complex unitary dilation of size `2 * s` when `X * Xᴴ = 1`.
* `Papers.arxiv_2210_04594.exists_unitary_isCentrosymmetric_dilation_of_orthonormal_cols`:
  dual complex unitary dilation of size `2 * (n - s)` when `Xᴴ * X = 1`.

## Source correspondence

Compiled LaTeX source: `main.tex` (`arXiv:2210.04594v1`),
Section 1, lines 453–994:
* Rank-reduction theorem (lines 453–668):
  `Papers.arxiv_2210_04594.exists_isConj_fromBlocks_isCentrosymmetric_of_rank`.
* Full-rank dilation theorem (lines 672–898):
  `Papers.arxiv_2210_04594.exists_isConj_isCentrosymmetric_dilation_of_rank`.
* Complex unitary dilation remark (line 993):
  `Papers.arxiv_2210_04594.exists_unitary_isCentrosymmetric_dilation_of_orthonormal_rows`,
  `Papers.arxiv_2210_04594.exists_unitary_isCentrosymmetric_dilation_of_orthonormal_cols`.

## Formalization Notes

* In `main.tex` (line 544), the proof of the rank-reduction theorem
  prints `$C = XDX$` where `$C = XBX$` is meant.
* The informal statements in lines 453–898 assume `1 ≤ s < n` (and `0 < r` in the rank-reduction
  theorem, leaving `r = s < n - s` and `r = n - s < s` omitted); our formalization holds
  uniformly for all `s ≤ n` (including `r = 0`, `s = 0`, `s = n`, `r = s`, and `r = n - s`).
* The remark at line 993 mentions orthonormal rows of `X` (which enforces `n - s ≤ s` and
  `n ≤ 2 * s`); we formalize both this orthonormal-rows case and the dual orthonormal-columns
  case (`s ≤ n - s`, `n ≤ 2 * (n - s)`).
-/

public section

namespace Papers.arxiv_2210_04594

open Matrix
open PaperLib.Matrix (reversal reversal_mul_self)

section RankReductionHelpers

private lemma isConj_of_units_conj {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (M : Matrix m m R) (u : (Matrix m m R)ˣ) :
    IsConj M (u⁻¹.val * M * u.val) := by
  refine ⟨u⁻¹, ?_⟩
  simp [SemiconjBy, Matrix.mul_assoc]

private lemma isConj_reindex {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommRing R] (e : m ≃ n) {A B : Matrix m m R} (h : IsConj A B) :
    IsConj (A.reindex e e) (B.reindex e e) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨Units.map (reindexAlgEquiv R R e).toMonoidHom u, ?_⟩
  simpa [SemiconjBy, Units.coe_map] using congrArg (reindex e e) hu.eq

private lemma permMatrix_inv_mul_mul_permMatrix {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] (σ : Equiv.Perm α) (M : Matrix α α R) :
    σ⁻¹.permMatrix R * M * σ.permMatrix R = M.reindex σ σ := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hcol : ∀ k : α, (M * σ.permMatrix R) k j = M k (σ.symm j) := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm j)]
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · intro l _ hl
      have hne : σ l ≠ j := fun h ↦ hl ((Equiv.symm_apply_eq σ).mpr h.symm).symm
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  simp_rw [hcol]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, reindex_apply]
  · intro k _ hk
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Equiv.Perm.inv_def, hk.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private lemma isConj_reindex_perm {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (σ : Equiv.Perm α) (M : Matrix α α R) :
    IsConj M (M.reindex σ σ) := by
  let u : (Matrix α α R)ˣ :=
    ⟨σ.permMatrix R, σ⁻¹.permMatrix R,
      by rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one],
      by rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]⟩
  rw [← permMatrix_inv_mul_mul_permMatrix σ M]
  exact isConj_of_units_conj M u

private lemma isConj_reindex_equiv {α β R : Type*} [Fintype β] [DecidableEq β] [CommRing R]
    (e₁ e₂ : α ≃ β) (M : Matrix α α R) :
    IsConj (M.reindex e₁ e₁) (M.reindex e₂ e₂) := by
  let σ : Equiv.Perm β := e₁.symm.trans e₂
  have hre : (M.reindex e₁ e₁).reindex σ σ = M.reindex e₂ e₂ := by
    ext i j
    simp [σ, reindex_apply]
  rw [← hre]
  exact isConj_reindex_perm σ (M.reindex e₁ e₁)

private lemma rankNormalForm_submatrix_right {K : Type*} [Zero K] [One K] {m n d : ℕ}
    (e : Fin m ⊕ Fin d ≃ Fin n)
    (he : ∀ i : Fin m, (e (Sum.inl i) : ℕ) = i)
    (he2 : ∀ j : Fin d, (e (Sum.inr j) : ℕ) = m + j) :
    (rankNormalForm K m n m).submatrix id e =
      fromCols (1 : Matrix (Fin m) (Fin m) K) (0 : Matrix (Fin m) (Fin d) K) := by
  ext i (j | j)
  · simp [rankNormalForm_apply, Matrix.one_apply, Fin.ext_iff, he j, i.isLt]
  · have hne : (i : ℕ) ≠ m + j := by have := i.isLt; omega
    simp [rankNormalForm_apply, he2 j, hne]

private lemma rankNormalForm_submatrix_left {K : Type*} [Zero K] [One K] {m n d : ℕ}
    (e : Fin n ⊕ Fin d ≃ Fin m)
    (he : ∀ i : Fin n, (e (Sum.inl i) : ℕ) = i)
    (he2 : ∀ i : Fin d, (e (Sum.inr i) : ℕ) = n + i) :
    (rankNormalForm K m n n).submatrix e id =
      fromRows (1 : Matrix (Fin n) (Fin n) K) (0 : Matrix (Fin d) (Fin n) K) := by
  ext (i | i) j
  · simp [rankNormalForm_apply, Matrix.one_apply, Fin.ext_iff, he i]
  · have hlt : ¬ (n + i < n) := by omega
    simp [rankNormalForm_apply, he2 i, hlt]

end RankReductionHelpers

/-! ### 1. Rank-reduction similarity theorem -/

section RankReduction

private lemma fromBlocks_submatrix_sumCongr {α₁ α₂ β₁ β₂ γ₁ γ₂ δ₁ δ₂ R : Type*}
    (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) (f₁ : γ₁ ≃ δ₁) (f₂ : γ₂ ≃ δ₂)
    (A : Matrix β₁ δ₁ R) (B : Matrix β₁ δ₂ R) (C : Matrix β₂ δ₁ R) (D : Matrix β₂ δ₂ R) :
    (fromBlocks A B C D).submatrix (Equiv.sumCongr e₁ e₂) (Equiv.sumCongr f₁ f₂) =
      fromBlocks (A.submatrix e₁ f₁) (B.submatrix e₁ f₂)
        (C.submatrix e₂ f₁) (D.submatrix e₂ f₂) := by
  ext (i | i) (j | j) <;> rfl

private lemma fromBlocks_submatrix_sumSumSumComm {α₁ α₂ α₃ α₄ R : Type*}
    (A₁₁ : Matrix α₁ α₁ R) (A₁₂ : Matrix α₁ α₂ R) (A₂₁ : Matrix α₂ α₁ R) (A₂₂ : Matrix α₂ α₂ R)
    (B₁₁ : Matrix α₁ α₃ R) (B₁₂ : Matrix α₁ α₄ R) (B₂₁ : Matrix α₂ α₃ R) (B₂₂ : Matrix α₂ α₄ R)
    (C₁₁ : Matrix α₃ α₁ R) (C₁₂ : Matrix α₃ α₂ R) (C₂₁ : Matrix α₄ α₁ R) (C₂₂ : Matrix α₄ α₂ R)
    (D₁₁ : Matrix α₃ α₃ R) (D₁₂ : Matrix α₃ α₄ R) (D₂₁ : Matrix α₄ α₃ R) (D₂₂ : Matrix α₄ α₄ R) :
    (fromBlocks (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂)
        (fromBlocks C₁₁ C₁₂ C₂₁ C₂₂) (fromBlocks D₁₁ D₁₂ D₂₁ D₂₂)).submatrix
        (Equiv.sumSumSumComm α₁ α₃ α₂ α₄) (Equiv.sumSumSumComm α₁ α₃ α₂ α₄) =
      fromBlocks (fromBlocks A₁₁ B₁₁ C₁₁ D₁₁) (fromBlocks A₁₂ B₁₂ C₁₂ D₁₂)
        (fromBlocks A₂₁ B₂₁ C₂₁ D₂₁) (fromBlocks A₂₂ B₂₂ C₂₂ D₂₂) := by
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> rfl

private lemma rankNormalForm_block_equations
    {K : Type*} [Field K] {n s r : ℕ} (hrs : r ≤ s) (hrns : r ≤ n - s)
    (A : Matrix (Fin s) (Fin s) K) (B : Matrix (Fin s) (Fin (n - s)) K)
    (C : Matrix (Fin (n - s)) (Fin s) K) (D : Matrix (Fin (n - s)) (Fin (n - s)) K)
    (X : Matrix (Fin (n - s)) (Fin s) K)
    (hX : X.rank = r) (hAD : X * A = D * X) (hCB : C = X * B * X) :
    let esr : Fin r ⊕ Fin (s - r) ≃ Fin s :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hrs))
    let ensr : Fin r ⊕ Fin (n - s - r) ≃ Fin (n - s) :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hrns))
    let e_sum : (Fin r ⊕ Fin (s - r)) ⊕ (Fin r ⊕ Fin (n - s - r)) ≃ Fin s ⊕ Fin (n - s) :=
      Equiv.sumCongr esr ensr
    ∃ (A'' : Matrix (Fin r ⊕ Fin (s - r)) (Fin r ⊕ Fin (s - r)) K)
      (B'' : Matrix (Fin r ⊕ Fin (s - r)) (Fin r ⊕ Fin (n - s - r)) K)
      (C'' : Matrix (Fin r ⊕ Fin (n - s - r)) (Fin r ⊕ Fin (s - r)) K)
      (D'' : Matrix (Fin r ⊕ Fin (n - s - r)) (Fin r ⊕ Fin (n - s - r)) K),
      IsConj (fromBlocks A B C D) ((fromBlocks A'' B'' C'' D'').reindex e_sum e_sum) ∧
      A''.toBlocks₁₁ = D''.toBlocks₁₁ ∧
      C''.toBlocks₁₁ = B''.toBlocks₁₁ := by
  intro esr ensr e_sum
  obtain ⟨T, S, hT, hS, hTXS⟩ := exists_isUnit_mul_mul_eq_rankNormalForm X
  obtain ⟨uT, rfl⟩ := hT
  obtain ⟨uS, rfl⟩ := hS
  let X' : Matrix (Fin (n - s)) (Fin s) K := uT.val * X * uS.val
  let A' : Matrix (Fin s) (Fin s) K := uS⁻¹.val * A * uS.val
  let B' : Matrix (Fin s) (Fin (n - s)) K := uS⁻¹.val * B * uT⁻¹.val
  let C' : Matrix (Fin (n - s)) (Fin s) K := uT.val * C * uS.val
  let D' : Matrix (Fin (n - s)) (Fin (n - s)) K := uT.val * D * uT⁻¹.val
  let Q₁ : (Matrix (Fin s ⊕ Fin (n - s)) (Fin s ⊕ Fin (n - s)) K)ˣ :=
    ⟨fromBlocks uS.val 0 0 uT⁻¹.val, fromBlocks uS⁻¹.val 0 0 uT.val,
      by simp [fromBlocks_multiply, ← fromBlocks_one],
      by simp [fromBlocks_multiply, ← fromBlocks_one]⟩
  have hQ₁_conj : Q₁⁻¹.val * fromBlocks A B C D * Q₁.val = fromBlocks A' B' C' D' := by
    have hQ₁_inv : Q₁⁻¹.val = fromBlocks uS⁻¹.val 0 0 uT.val := rfl
    rw [hQ₁_inv]
    simp only [Q₁, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rfl
  have hconj₁ : IsConj (fromBlocks A B C D) (fromBlocks A' B' C' D') := by
    rw [← hQ₁_conj]
    exact isConj_of_units_conj (fromBlocks A B C D) Q₁
  have hAD' : X' * A' = D' * X' := by
    calc
      X' * A' = uT.val * (X * (uS.val * uS⁻¹.val) * A) * uS.val := by
        simp [X', A', Matrix.mul_assoc]
      _ = uT.val * (D * X) * uS.val := by
        rw [Units.mul_inv, Matrix.mul_one, hAD]
      _ = uT.val * D * (uT⁻¹.val * uT.val) * X * uS.val := by
        rw [Units.inv_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = D' * X' := by simp [D', X', Matrix.mul_assoc]
  have hCB' : C' = X' * B' * X' := by
    calc
      C' = uT.val * (X * B * X) * uS.val := by simp [C', hCB]
      _ = uT.val * X * (uS.val * uS⁻¹.val) * B * (uT⁻¹.val * uT.val) * X * uS.val := by
        simp [Matrix.mul_assoc]
      _ = X' * B' * X' := by simp [X', B', Matrix.mul_assoc]
  let X'' : Matrix (Fin r ⊕ Fin (n - s - r)) (Fin r ⊕ Fin (s - r)) K := X'.submatrix ensr esr
  let A'' : Matrix (Fin r ⊕ Fin (s - r)) (Fin r ⊕ Fin (s - r)) K := A'.submatrix esr esr
  let B'' : Matrix (Fin r ⊕ Fin (s - r)) (Fin r ⊕ Fin (n - s - r)) K := B'.submatrix esr ensr
  let C'' : Matrix (Fin r ⊕ Fin (n - s - r)) (Fin r ⊕ Fin (s - r)) K := C'.submatrix ensr esr
  let D'' : Matrix (Fin r ⊕ Fin (n - s - r)) (Fin r ⊕ Fin (n - s - r)) K := D'.submatrix ensr ensr
  have hX''_eq : X'' = fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 0 := by
    rw [show X'' = (rankNormalForm K (n - s) s r).submatrix ensr esr by
      simp [X'', X', hTXS, hX]]
    exact rankNormalForm_submatrix_finSumFinEquiv K hrns hrs
  have hAD'' : X'' * A'' = D'' * X'' := by
    change X'.submatrix ensr esr * A'.submatrix esr esr =
      D'.submatrix ensr ensr * X'.submatrix ensr esr
    rw [submatrix_mul_equiv, submatrix_mul_equiv, hAD']
  have hCB'' : C'' = X'' * B'' * X'' := by
    change C'.submatrix ensr esr =
      X'.submatrix ensr esr * B'.submatrix esr ensr * X'.submatrix ensr esr
    rw [submatrix_mul_equiv, submatrix_mul_equiv, hCB']
  have hA₁₁D₁₁ : A''.toBlocks₁₁ = D''.toBlocks₁₁ := by
    have hmul :
        (fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 0 :
            Matrix (Fin r ⊕ Fin (n - s - r)) (Fin r ⊕ Fin (s - r)) K) *
            fromBlocks A''.toBlocks₁₁ A''.toBlocks₁₂ A''.toBlocks₂₁ A''.toBlocks₂₂ =
          fromBlocks D''.toBlocks₁₁ D''.toBlocks₁₂ D''.toBlocks₂₁ D''.toBlocks₂₂ *
            (fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 0 :
              Matrix (Fin r ⊕ Fin (n - s - r)) (Fin r ⊕ Fin (s - r)) K) := by
      simpa [hX''_eq, fromBlocks_toBlocks] using hAD''
    simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero] at hmul
    exact (fromBlocks_inj.mp hmul).1
  have hC₁₁B₁₁ : C''.toBlocks₁₁ = B''.toBlocks₁₁ := by
    have hmul :
        fromBlocks C''.toBlocks₁₁ C''.toBlocks₁₂ C''.toBlocks₂₁ C''.toBlocks₂₂ =
          (fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 0 :
            Matrix (Fin r ⊕ Fin (n - s - r)) (Fin r ⊕ Fin (s - r)) K) *
            fromBlocks B''.toBlocks₁₁ B''.toBlocks₁₂ B''.toBlocks₂₁ B''.toBlocks₂₂ *
            (fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 0 :
              Matrix (Fin r ⊕ Fin (n - s - r)) (Fin r ⊕ Fin (s - r)) K) := by
      simpa [hX''_eq, fromBlocks_toBlocks] using hCB''
    simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero] at hmul
    exact (fromBlocks_inj.mp hmul).1
  have hsub₁ : fromBlocks A' B' C' D' = (fromBlocks A'' B'' C'' D'').reindex e_sum e_sum := by
    rw [← fromBlocks_submatrix_sumCongr esr ensr esr ensr A' B' C' D']
    ext (i | i) (j | j) <;> simp [e_sum, reindex_apply]
  exact ⟨A'', B'', C'', D'', hsub₁ ▸ hconj₁, hA₁₁D₁₁, hC₁₁B₁₁⟩

/-- **Rank-reduction similarity theorem**: over any field `K`, if a block matrix
`(fromBlocks A B C D).reindex e_s e_s` (with `s × s` block `A` and `(n - s) × (n - s)` block `D`,
`s ≤ n`) admits an `(n - s) × s` matrix `X` of rank `r` satisfying `X * A = D * X` and
`C = X * B * X`, then `2 * r ≤ n` and the matrix is similar to
`(fromBlocks U V W Z).reindex e_r e_r` for a centrosymmetric `2 * r × 2 * r` principal
submatrix `U`. -/
theorem exists_isConj_fromBlocks_isCentrosymmetric_of_rank
    {K : Type*} [Field K] {n s r : ℕ} (hs : s ≤ n)
    (A : Matrix (Fin s) (Fin s) K) (B : Matrix (Fin s) (Fin (n - s)) K)
    (C : Matrix (Fin (n - s)) (Fin s) K) (D : Matrix (Fin (n - s)) (Fin (n - s)) K)
    (X : Matrix (Fin (n - s)) (Fin s) K)
    (hX : X.rank = r) (hAD : X * A = D * X) (hCB : C = X * B * X) :
    let e_s : Fin s ⊕ Fin (n - s) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs))
    2 * r ≤ n ∧
      ∃ (U : Matrix (Fin (2 * r)) (Fin (2 * r)) K)
        (V : Matrix (Fin (2 * r)) (Fin (n - 2 * r)) K)
        (W : Matrix (Fin (n - 2 * r)) (Fin (2 * r)) K)
        (Z : Matrix (Fin (n - 2 * r)) (Fin (n - 2 * r)) K),
        U.IsCentrosymmetric ∧
          IsConj ((fromBlocks A B C D).reindex e_s e_s)
            ((fromBlocks U V W Z).reindex
              (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le
                (by have h1 := X.rank_le_width; have h2 := X.rank_le_height; omega))))
              (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le
                (by have h1 := X.rank_le_width; have h2 := X.rank_le_height; omega))))) := by
  have hrs : r ≤ s := hX ▸ X.rank_le_width
  have hrns : r ≤ n - s := hX ▸ X.rank_le_height
  have h2r : 2 * r ≤ n := by omega
  refine ⟨h2r, ?_⟩
  obtain ⟨A'', B'', C'', D'', hconj₁, hA₁₁D₁₁, hC₁₁B₁₁⟩ :=
    rankNormalForm_block_equations hrs hrns A B C D X hX hAD hCB
  let esr : Fin r ⊕ Fin (s - r) ≃ Fin s :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hrs))
  let ensr : Fin r ⊕ Fin (n - s - r) ≃ Fin (n - s) :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hrns))
  let e_sum : (Fin r ⊕ Fin (s - r)) ⊕ (Fin r ⊕ Fin (n - s - r)) ≃ Fin s ⊕ Fin (n - s) :=
    Equiv.sumCongr esr ensr
  let M_perm :=
    fromBlocks
      (fromBlocks A''.toBlocks₁₁ B''.toBlocks₁₁ C''.toBlocks₁₁ D''.toBlocks₁₁)
      (fromBlocks A''.toBlocks₁₂ B''.toBlocks₁₂ C''.toBlocks₁₂ D''.toBlocks₁₂)
      (fromBlocks A''.toBlocks₂₁ B''.toBlocks₂₁ C''.toBlocks₂₁ D''.toBlocks₂₁)
      (fromBlocks A''.toBlocks₂₂ B''.toBlocks₂₂ C''.toBlocks₂₂ D''.toBlocks₂₂)
  let e_comm : (Fin r ⊕ Fin r) ⊕ (Fin (s - r) ⊕ Fin (n - s - r)) ≃
      (Fin r ⊕ Fin (s - r)) ⊕ (Fin r ⊕ Fin (n - s - r)) :=
    Equiv.sumSumSumComm (Fin r) (Fin r) (Fin (s - r)) (Fin (n - s - r))
  have hsub₂ : (fromBlocks A'' B'' C'' D'').submatrix e_comm e_comm = M_perm := by
    rw [← fromBlocks_toBlocks A'', ← fromBlocks_toBlocks B'', ← fromBlocks_toBlocks C'',
      ← fromBlocks_toBlocks D'']
    exact fromBlocks_submatrix_sumSumSumComm
      A''.toBlocks₁₁ A''.toBlocks₁₂ A''.toBlocks₂₁ A''.toBlocks₂₂
      B''.toBlocks₁₁ B''.toBlocks₁₂ B''.toBlocks₂₁ B''.toBlocks₂₂
      C''.toBlocks₁₁ C''.toBlocks₁₂ C''.toBlocks₂₁ C''.toBlocks₂₂
      D''.toBlocks₁₁ D''.toBlocks₁₂ D''.toBlocks₂₁ D''.toBlocks₂₂
  let e_even : Fin r ⊕ Fin r ≃ Fin (2 * r) := evenBlockEquiv r
  let e_rem : Fin (s - r) ⊕ Fin (n - s - r) ≃ Fin (n - 2 * r) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let U₀ : Matrix (Fin (2 * r)) (Fin (2 * r)) K :=
    evenBlockMatrix A''.toBlocks₁₁ B''.toBlocks₁₁ C''.toBlocks₁₁ D''.toBlocks₁₁
  let V₀ : Matrix (Fin (2 * r)) (Fin (n - 2 * r)) K :=
    (fromBlocks A''.toBlocks₁₂ B''.toBlocks₁₂ C''.toBlocks₁₂ D''.toBlocks₁₂).reindex e_even e_rem
  let W₀ : Matrix (Fin (n - 2 * r)) (Fin (2 * r)) K :=
    (fromBlocks A''.toBlocks₂₁ B''.toBlocks₂₁ C''.toBlocks₂₁ D''.toBlocks₂₁).reindex e_rem e_even
  let Z₀ : Matrix (Fin (n - 2 * r)) (Fin (n - 2 * r)) K :=
    (fromBlocks A''.toBlocks₂₂ B''.toBlocks₂₂ C''.toBlocks₂₂ D''.toBlocks₂₂).reindex e_rem e_rem
  let P : Matrix (Fin (2 * r)) (Fin (2 * r)) K := evenBlockMatrix 1 0 0 (reversal r K)
  have hP_sq : P * P = 1 := by simp [P, evenBlockMatrix_mul, reversal_mul_self]
  let Q₂ : (Matrix (Fin (2 * r) ⊕ Fin (n - 2 * r)) (Fin (2 * r) ⊕ Fin (n - 2 * r)) K)ˣ :=
    ⟨fromBlocks P 0 0 1, fromBlocks P 0 0 1,
      by simp [fromBlocks_multiply, hP_sq, ← fromBlocks_one],
      by simp [fromBlocks_multiply, hP_sq, ← fromBlocks_one]⟩
  let U : Matrix (Fin (2 * r)) (Fin (2 * r)) K := P * U₀ * P
  let V : Matrix (Fin (2 * r)) (Fin (n - 2 * r)) K := P * V₀
  let W : Matrix (Fin (n - 2 * r)) (Fin (2 * r)) K := W₀ * P
  let Z : Matrix (Fin (n - 2 * r)) (Fin (n - 2 * r)) K := Z₀
  have hU_cent : U.IsCentrosymmetric := by
    have hU_eq : U = evenBlockMatrix A''.toBlocks₁₁ (B''.toBlocks₁₁ * reversal r K)
        (reversal r K * C''.toBlocks₁₁) (reversal r K * D''.toBlocks₁₁ * reversal r K) := by
      simp [U, P, U₀, evenBlockMatrix_mul, Matrix.mul_assoc]
    rw [hU_eq, isCentrosymmetric_evenBlockMatrix_iff]
    constructor <;> simp [hA₁₁D₁₁, hC₁₁B₁₁, Matrix.mul_assoc, reversal_mul_self]
  have hconj₂ : IsConj (fromBlocks U₀ V₀ W₀ Z₀) (fromBlocks U V W Z) := by
    have hmul : Q₂⁻¹.val * fromBlocks U₀ V₀ W₀ Z₀ * Q₂.val = fromBlocks U V W Z := by
      simp [Q₂, Inv.inv, fromBlocks_multiply, U, V, W, Z]
    rw [← hmul]
    exact isConj_of_units_conj (fromBlocks U₀ V₀ W₀ Z₀) Q₂
  let e_s : Fin s ⊕ Fin (n - s) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs))
  let e_r : Fin (2 * r) ⊕ Fin (n - 2 * r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h2r))
  let e_tot : (Fin r ⊕ Fin r) ⊕ (Fin (s - r) ⊕ Fin (n - s - r)) ≃ Fin n :=
    (e_comm.trans e_sum).trans e_s
  let e_tot' : (Fin r ⊕ Fin r) ⊕ (Fin (s - r) ⊕ Fin (n - s - r)) ≃ Fin n :=
    (Equiv.sumCongr e_even e_rem).trans e_r
  have hM_perm_eq : M_perm.reindex (Equiv.sumCongr e_even e_rem) (Equiv.sumCongr e_even e_rem) =
      fromBlocks U₀ V₀ W₀ Z₀ := by
    ext (i | i) (j | j) <;> rfl
  have hconj_step1 : IsConj ((fromBlocks A B C D).reindex e_s e_s)
      (((fromBlocks A'' B'' C'' D'').reindex e_sum e_sum).reindex e_s e_s) :=
    isConj_reindex e_s hconj₁
  have hconj_step2 :
      ((fromBlocks A'' B'' C'' D'').reindex e_sum e_sum).reindex e_s e_s =
        M_perm.reindex e_tot e_tot := by
    rw [← hsub₂]
    ext i j
    simp [e_tot, reindex_apply]
  have hconj_step3 : IsConj (M_perm.reindex e_tot e_tot) (M_perm.reindex e_tot' e_tot') :=
    isConj_reindex_equiv e_tot e_tot' M_perm
  have hconj_step4 : M_perm.reindex e_tot' e_tot' = (fromBlocks U₀ V₀ W₀ Z₀).reindex e_r e_r := by
    rw [← hM_perm_eq]
    ext i j
    simp [e_tot', reindex_apply]
  have hconj_step5 : IsConj ((fromBlocks U₀ V₀ W₀ Z₀).reindex e_r e_r)
      ((fromBlocks U V W Z).reindex e_r e_r) := isConj_reindex e_r hconj₂
  refine ⟨U, V, W, Z, hU_cent, ?_⟩
  exact hconj_step1.trans ((hconj_step2 ▸ hconj_step3).trans (hconj_step4 ▸ hconj_step5))

end RankReduction

/-! ### 2. Full-rank centrosymmetric dilation theorem -/

section CentrosymmetricDilation

private lemma row_extension_dilation_algebra {K : Type*} [CommRing K] {n s : ℕ}
    (hs : s ≤ n) (hsn : n - s ≤ s)
    (A : Matrix (Fin s) (Fin s) K) (B : Matrix (Fin s) (Fin (n - s)) K)
    (C : Matrix (Fin (n - s)) (Fin s) K) (D : Matrix (Fin (n - s)) (Fin (n - s)) K)
    (X : Matrix (Fin (n - s)) (Fin s) K) (hAD : X * A = D * X) (hCB : C = X * B * X)
    (Y : Matrix (Fin (2 * s - n)) (Fin s) K)
    (hXhat : IsUnit ((fromRows X Y).reindex
      (finSumFinEquiv.trans (finCongr (by omega : (n - s) + (2 * s - n) = s)))
      (Equiv.refl (Fin s)))) :
    let e_s : Fin s ⊕ Fin (n - s) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs))
    let e_s2 : Fin n ⊕ Fin (2 * s - n) ≃ Fin (2 * s) :=
      finSumFinEquiv.trans (finCongr (by omega : n + (2 * s - n) = 2 * s))
    let e₁ : Fin (n - s) ⊕ Fin (2 * s - n) ≃ Fin s :=
      finSumFinEquiv.trans (finCongr (by omega : (n - s) + (2 * s - n) = s))
    let X_hat : Matrix (Fin s) (Fin s) K := (fromRows X Y).reindex e₁ (Equiv.refl (Fin s))
    ∃ (B_hat C_hat D_hat : Matrix (Fin s) (Fin s) K)
      (B' : Matrix (Fin n) (Fin (2 * s - n)) K)
      (C' : Matrix (Fin (2 * s - n)) (Fin n) K)
      (D' : Matrix (Fin (2 * s - n)) (Fin (2 * s - n)) K),
      X_hat * A = D_hat * X_hat ∧
      C_hat = X_hat * B_hat * X_hat ∧
      (fromBlocks ((fromBlocks A B C D).reindex e_s e_s) B' C' D').reindex e_s2 e_s2 =
        evenBlockMatrix A B_hat C_hat D_hat := by
  intro e_s e_s2 e₁ X_hat
  obtain ⟨uX, huX⟩ := hXhat
  let D₂ : Matrix (Fin (2 * s - n)) (Fin (n - s) ⊕ Fin (2 * s - n)) K :=
    (Y * A * uX⁻¹.val).submatrix (Equiv.refl (Fin (2 * s - n))) e₁
  let D₂₁ : Matrix (Fin (2 * s - n)) (Fin (n - s)) K := D₂.toCols₁
  let D₂₂ : Matrix (Fin (2 * s - n)) (Fin (2 * s - n)) K := D₂.toCols₂
  let D_hat : Matrix (Fin s) (Fin s) K := (fromBlocks D 0 D₂₁ D₂₂).reindex e₁ e₁
  let B_hat : Matrix (Fin s) (Fin s) K :=
    (fromCols B (0 : Matrix (Fin s) (Fin (2 * s - n)) K)).reindex (Equiv.refl (Fin s)) e₁
  let C₂ : Matrix (Fin (2 * s - n)) (Fin s) K := Y * B * X
  let C_hat : Matrix (Fin s) (Fin s) K := (fromRows C C₂).reindex e₁ (Equiv.refl (Fin s))
  have hX_sub : X_hat.submatrix e₁ (Equiv.refl (Fin s)) = fromRows X Y := by
    ext (i | i) j <;> simp [X_hat, reindex_apply]
  have hD_sub : D_hat.submatrix e₁ e₁ = fromBlocks D 0 D₂₁ D₂₂ := by
    ext (i | i) (j | j) <;> simp [D_hat, reindex_apply]
  have hB_sub : B_hat.submatrix (Equiv.refl (Fin s)) e₁ =
      fromCols B (0 : Matrix (Fin s) (Fin (2 * s - n)) K) := by
    ext i (j | j) <;> simp [B_hat, reindex_apply]
  have hC_sub : C_hat.submatrix e₁ (Equiv.refl (Fin s)) = fromRows C C₂ := by
    ext (i | i) j <;> simp [C_hat, reindex_apply]
  have hD₂_eq : fromCols D₂₁ D₂₂ * fromRows X Y = Y * A := by
    rw [fromCols_toCols]
    have hsub : D₂ = (Y * A * uX⁻¹.val).submatrix (Equiv.refl (Fin (2 * s - n))) e₁ := rfl
    have huX_eq : X_hat = uX.val := huX.symm
    rw [hsub, ← hX_sub, submatrix_mul_equiv, huX_eq, Matrix.mul_assoc (Y * A),
      Units.inv_mul, Matrix.mul_one]
    rfl
  have hAD_hat : X_hat * A = D_hat * X_hat := by
    apply (submatrix_injective e₁.surjective (Equiv.refl (Fin s)).surjective).eq_iff.mp
    have hL : (X_hat * A).submatrix e₁ (Equiv.refl (Fin s)) = fromRows (X * A) (Y * A) := by
      rw [← submatrix_mul_equiv (M := X_hat) (N := A) e₁ (Equiv.refl (Fin s)) (Equiv.refl (Fin s)),
        hX_sub]
      ext (i | i) j <;> simp [fromRows_mul]
    have hR : (D_hat * X_hat).submatrix e₁ (Equiv.refl (Fin s)) =
        fromRows (D * X) (fromCols D₂₁ D₂₂ * fromRows X Y) := by
      rw [← submatrix_mul_equiv (M := D_hat) (N := X_hat) e₁ e₁ (Equiv.refl (Fin s)),
        hD_sub, hX_sub]
      ext (i | i) j
      · simp [fromBlocks_mul_fromRows]
      · simp [fromBlocks_mul_fromRows, fromCols_mul_fromRows]
    rw [hL, hR, hAD, hD₂_eq]
  have hBX_hat : B_hat * X_hat = B * X := by
    have hmul : (B_hat * X_hat).submatrix (Equiv.refl (Fin s)) (Equiv.refl (Fin s)) = B * X := by
      rw [← submatrix_mul_equiv (M := B_hat) (N := X_hat) (Equiv.refl _) e₁ (Equiv.refl _),
        hB_sub, hX_sub, fromCols_mul_fromRows, Matrix.zero_mul, add_zero]
    simpa using hmul
  have hCB_hat : C_hat = X_hat * B_hat * X_hat := by
    apply (submatrix_injective e₁.surjective (Equiv.refl (Fin s)).surjective).eq_iff.mp
    rw [hC_sub, Matrix.mul_assoc, hBX_hat]
    have hR : (X_hat * (B * X)).submatrix e₁ (Equiv.refl (Fin s)) =
        fromRows (X * (B * X)) (Y * (B * X)) := by
      rw [← submatrix_mul_equiv (M := X_hat) (N := B * X) e₁ (Equiv.refl _) (Equiv.refl _),
        hX_sub]
      ext (i | i) j <;> simp [fromRows_mul]
    rw [hR, ← Matrix.mul_assoc X B X, ← hCB, ← Matrix.mul_assoc Y B X]
  let B' : Matrix (Fin n) (Fin (2 * s - n)) K := 0
  let C' : Matrix (Fin (2 * s - n)) (Fin n) K :=
    (fromCols C₂ D₂₁).reindex (Equiv.refl (Fin (2 * s - n))) e_s
  let D' : Matrix (Fin (2 * s - n)) (Fin (2 * s - n)) K := D₂₂
  have hMeq : (fromBlocks ((fromBlocks A B C D).reindex e_s e_s) B' C' D').reindex e_s2 e_s2 =
      evenBlockMatrix A B_hat C_hat D_hat := by
    rw [evenBlockMatrix_def]
    ext p q
    have hrow : ∀ x : Fin (2 * s),
        (∀ h1 : x.1 < s,
          e_s2.symm x = Sum.inl (e_s (Sum.inl ⟨x.1, h1⟩)) ∧
          (evenBlockEquiv s).symm x = Sum.inl ⟨x.1, h1⟩) ∧
        (∀ (h2a : s ≤ x.1) (h2b : x.1 < n),
          e_s2.symm x = Sum.inl (e_s (Sum.inr ⟨x.1 - s, by omega⟩)) ∧
          (evenBlockEquiv s).symm x = Sum.inr ⟨x.1 - s, by have := x.isLt; omega⟩ ∧
          e₁.symm ⟨x.1 - s, by have := x.isLt; omega⟩ = Sum.inl ⟨x.1 - s, by omega⟩) ∧
        (∀ h3 : n ≤ x.1,
          e_s2.symm x = Sum.inr ⟨x.1 - n, by have := x.isLt; omega⟩ ∧
          (evenBlockEquiv s).symm x = Sum.inr ⟨x.1 - s, by have := x.isLt; omega⟩ ∧
          e₁.symm ⟨x.1 - s, by have := x.isLt; omega⟩ =
            Sum.inr ⟨x.1 - n, by have := x.isLt; omega⟩) := by
      intro x
      have hx := x.isLt
      refine ⟨fun h1 ↦ ⟨?_, ?_⟩, fun h2a h2b ↦ ⟨?_, ?_, ?_⟩, fun h3 ↦ ⟨?_, ?_, ?_⟩⟩ <;>
        (rw [Equiv.symm_apply_eq]; ext; simp [e_s2, e_s, e₁, evenBlockEquiv_def]) <;>
        omega
    rcases (by omega : p.1 < s ∨ (s ≤ p.1 ∧ p.1 < n) ∨ n ≤ p.1) with hp1 | ⟨hp1, hp2⟩ | hp2 <;>
      rcases (by omega : q.1 < s ∨ (s ≤ q.1 ∧ q.1 < n) ∨ n ≤ q.1) with hq1 | ⟨hq1, hq2⟩ | hq2
    · obtain ⟨hpL, hpR⟩ := (hrow p).1 hp1
      obtain ⟨hqL, hqR⟩ := (hrow q).1 hq1
      simp [reindex_apply, hpL, hpR, hqL, hqR]
    · obtain ⟨hpL, hpR⟩ := (hrow p).1 hp1
      obtain ⟨hqL, hqR, hqe⟩ := (hrow q).2.1 hq1 hq2
      simp [reindex_apply, hpL, hpR, hqL, hqR, hqe, B_hat]
    · obtain ⟨hpL, hpR⟩ := (hrow p).1 hp1
      obtain ⟨hqL, hqR, hqe⟩ := (hrow q).2.2 hq2
      simp [reindex_apply, hpL, hpR, hqL, hqR, hqe, B_hat, B']
    · obtain ⟨hpL, hpR, hpe⟩ := (hrow p).2.1 hp1 hp2
      obtain ⟨hqL, hqR⟩ := (hrow q).1 hq1
      simp [reindex_apply, hpL, hpR, hpe, hqL, hqR, C_hat]
    · obtain ⟨hpL, hpR, hpe⟩ := (hrow p).2.1 hp1 hp2
      obtain ⟨hqL, hqR, hqe⟩ := (hrow q).2.1 hq1 hq2
      simp [reindex_apply, hpL, hpR, hpe, hqL, hqR, hqe, D_hat]
    · obtain ⟨hpL, hpR, hpe⟩ := (hrow p).2.1 hp1 hp2
      obtain ⟨hqL, hqR, hqe⟩ := (hrow q).2.2 hq2
      simp [reindex_apply, hpL, hpR, hpe, hqL, hqR, hqe, D_hat, B']
    · obtain ⟨hpL, hpR, hpe⟩ := (hrow p).2.2 hp2
      obtain ⟨hqL, hqR⟩ := (hrow q).1 hq1
      simp [reindex_apply, hpL, hpR, hpe, hqL, hqR, C_hat, C']
    · obtain ⟨hpL, hpR, hpe⟩ := (hrow p).2.2 hp2
      obtain ⟨hqL, hqR, hqe⟩ := (hrow q).2.1 hq1 hq2
      simp [reindex_apply, hpL, hpR, hpe, hqL, hqR, hqe, D_hat, C']
    · obtain ⟨hpL, hpR, hpe⟩ := (hrow p).2.2 hp2
      obtain ⟨hqL, hqR, hqe⟩ := (hrow q).2.2 hq2
      simp [reindex_apply, hpL, hpR, hpe, hqL, hqR, hqe, D_hat, D']
  exact ⟨B_hat, C_hat, D_hat, B', C', D', hAD_hat, hCB_hat, hMeq⟩

private lemma col_extension_dilation_algebra {K : Type*} [CommRing K] {n s : ℕ}
    (hs : s ≤ n) (hns : s ≤ n - s)
    (A : Matrix (Fin s) (Fin s) K) (B : Matrix (Fin s) (Fin (n - s)) K)
    (C : Matrix (Fin (n - s)) (Fin s) K) (D : Matrix (Fin (n - s)) (Fin (n - s)) K)
    (X : Matrix (Fin (n - s)) (Fin s) K) (hAD : X * A = D * X) (hCB : C = X * B * X)
    (Y : Matrix (Fin (n - s)) (Fin (2 * (n - s) - n)) K)
    (hXhat : IsUnit ((fromCols Y X).reindex (Equiv.refl (Fin (n - s)))
      (finSumFinEquiv.trans (finCongr (by omega : (2 * (n - s) - n) + s = n - s))))) :
    let e_s : Fin s ⊕ Fin (n - s) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs))
    let e_m2 : Fin n ⊕ Fin (2 * (n - s) - n) ≃ Fin (2 * (n - s)) :=
      finSumFinEquiv.trans (finCongr (by omega : n + (2 * (n - s) - n) = 2 * (n - s)))
    let e₂ : Fin (2 * (n - s) - n) ⊕ Fin s ≃ Fin (n - s) :=
      finSumFinEquiv.trans (finCongr (by omega : (2 * (n - s) - n) + s = n - s))
    let X_hat : Matrix (Fin (n - s)) (Fin (n - s)) K :=
      (fromCols Y X).reindex (Equiv.refl (Fin (n - s))) e₂
    ∃ (A_hat B_hat C_hat : Matrix (Fin (n - s)) (Fin (n - s)) K)
      (B' : Matrix (Fin n) (Fin (2 * (n - s) - n)) K)
      (C' : Matrix (Fin (2 * (n - s) - n)) (Fin n) K)
      (D' : Matrix (Fin (2 * (n - s) - n)) (Fin (2 * (n - s) - n)) K)
      (σ : Equiv.Perm (Fin (2 * (n - s)))),
      X_hat * A_hat = D * X_hat ∧
      C_hat = X_hat * B_hat * X_hat ∧
      (fromBlocks ((fromBlocks A B C D).reindex e_s e_s) B' C' D').reindex e_m2 e_m2 =
        (evenBlockMatrix A_hat B_hat C_hat D).reindex σ σ := by
  intro e_s e_m2 e₂ X_hat
  obtain ⟨uX, huX⟩ := hXhat
  let d : ℕ := 2 * (n - s) - n
  let A₁ : Matrix (Fin d ⊕ Fin s) (Fin d) K :=
    (uX⁻¹.val * D * Y).submatrix e₂ (Equiv.refl (Fin d))
  let A₁₁ : Matrix (Fin d) (Fin d) K := A₁.toRows₁
  let A₂₁ : Matrix (Fin s) (Fin d) K := A₁.toRows₂
  let A_hat : Matrix (Fin (n - s)) (Fin (n - s)) K := (fromBlocks A₁₁ 0 A₂₁ A).reindex e₂ e₂
  let B_hat : Matrix (Fin (n - s)) (Fin (n - s)) K :=
    (fromRows (0 : Matrix (Fin d) (Fin (n - s)) K) B).reindex e₂ (Equiv.refl (Fin (n - s)))
  let C₁ : Matrix (Fin (n - s)) (Fin d) K := X * B * Y
  let C_hat : Matrix (Fin (n - s)) (Fin (n - s)) K :=
    (fromCols C₁ C).reindex (Equiv.refl (Fin (n - s))) e₂
  have hX_sub : X_hat.submatrix (Equiv.refl (Fin (n - s))) e₂ = fromCols Y X := by
    ext i (j | j) <;> simp [X_hat, reindex_apply]
  have hA_sub : A_hat.submatrix e₂ e₂ = fromBlocks A₁₁ 0 A₂₁ A := by
    ext (i | i) (j | j) <;> simp [A_hat, reindex_apply]
  have hB_sub : B_hat.submatrix e₂ (Equiv.refl (Fin (n - s))) =
      fromRows (0 : Matrix (Fin d) (Fin (n - s)) K) B := by
    ext (i | i) j <;> simp [B_hat, reindex_apply]
  have hC_sub : C_hat.submatrix (Equiv.refl (Fin (n - s))) e₂ = fromCols C₁ C := by
    ext i (j | j) <;> simp [C_hat, reindex_apply]
  have hA₁_eq : fromCols Y X * fromRows A₁₁ A₂₁ = D * Y := by
    rw [fromRows_toRows]
    have hsub : A₁ = (uX⁻¹.val * D * Y).submatrix e₂ (Equiv.refl (Fin d)) := rfl
    have huX_eq : X_hat = uX.val := huX.symm
    rw [hsub, ← hX_sub, submatrix_mul_equiv, huX_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Units.mul_inv, Matrix.one_mul]
    rfl
  have hAD_hat : X_hat * A_hat = D * X_hat := by
    apply (submatrix_injective (Equiv.refl (Fin (n - s))).surjective e₂.surjective).eq_iff.mp
    have hL : (X_hat * A_hat).submatrix (Equiv.refl (Fin (n - s))) e₂ =
        fromCols (fromCols Y X * fromRows A₁₁ A₂₁) (X * A) := by
      rw [← submatrix_mul_equiv (M := X_hat) (N := A_hat) (Equiv.refl _) e₂ e₂, hX_sub, hA_sub]
      ext i (j | j)
      · simp [fromCols_mul_fromBlocks, fromCols_mul_fromRows]
      · simp [fromCols_mul_fromBlocks]
    have hR : (D * X_hat).submatrix (Equiv.refl (Fin (n - s))) e₂ = fromCols (D * Y) (D * X) := by
      rw [← submatrix_mul_equiv (M := D) (N := X_hat) (Equiv.refl _) (Equiv.refl _) e₂, hX_sub]
      ext i (j | j) <;> simp [mul_fromCols]
    rw [hL, hR, hAD, hA₁_eq]
  have hXB_hat : X_hat * B_hat = X * B := by
    have hmul : (X_hat * B_hat).submatrix (Equiv.refl (Fin (n - s))) (Equiv.refl (Fin (n - s))) =
        X * B := by
      rw [← submatrix_mul_equiv (M := X_hat) (N := B_hat) (Equiv.refl _) e₂ (Equiv.refl _),
        hX_sub, hB_sub, fromCols_mul_fromRows, Matrix.mul_zero, zero_add]
    simpa using hmul
  have hCB_hat : C_hat = X_hat * B_hat * X_hat := by
    apply (submatrix_injective (Equiv.refl (Fin (n - s))).surjective e₂.surjective).eq_iff.mp
    rw [hC_sub, hXB_hat]
    have hR : ((X * B) * X_hat).submatrix (Equiv.refl (Fin (n - s))) e₂ =
        fromCols ((X * B) * Y) ((X * B) * X) := by
      rw [← submatrix_mul_equiv (M := X * B) (N := X_hat) (Equiv.refl _) (Equiv.refl _) e₂,
        hX_sub]
      ext i (j | j) <;> simp [mul_fromCols]
    rw [hR, ← hCB]
  let B' : Matrix (Fin n) (Fin d) K := (fromRows A₂₁ C₁).reindex e_s (Equiv.refl (Fin d))
  let C' : Matrix (Fin d) (Fin n) K := 0
  let D' : Matrix (Fin d) (Fin d) K := A₁₁
  let e_dn : Fin d ⊕ Fin n ≃ Fin (2 * (n - s)) :=
    finSumFinEquiv.trans (finCongr (by omega : d + n = 2 * (n - s)))
  let σ : Equiv.Perm (Fin (2 * (n - s))) :=
    e_dn.symm.trans ((Equiv.sumComm (Fin d) (Fin n)).trans e_m2)
  have hMeq : (fromBlocks ((fromBlocks A B C D).reindex e_s e_s) B' C' D').reindex e_m2 e_m2 =
      (evenBlockMatrix A_hat B_hat C_hat D).reindex σ σ := by
    rw [evenBlockMatrix_def]
    ext p q
    have hrow : ∀ x : Fin (2 * (n - s)),
        (∀ h1 : x.1 < s,
          e_m2.symm x = Sum.inl (e_s (Sum.inl ⟨x.1, by omega⟩)) ∧
          (evenBlockEquiv (n - s)).symm (σ.symm x) =
            Sum.inl (e₂ (Sum.inr ⟨x.1, h1⟩))) ∧
        (∀ (h2a : s ≤ x.1) (h2b : x.1 < n),
          e_m2.symm x = Sum.inl (e_s (Sum.inr ⟨x.1 - s, by omega⟩)) ∧
          (evenBlockEquiv (n - s)).symm (σ.symm x) =
            Sum.inr ⟨x.1 - s, by omega⟩) ∧
        (∀ h3 : n ≤ x.1,
          e_m2.symm x = Sum.inr ⟨x.1 - n, by have := x.isLt; omega⟩ ∧
          (evenBlockEquiv (n - s)).symm (σ.symm x) =
            Sum.inl (e₂ (Sum.inl ⟨x.1 - n, by have := x.isLt; omega⟩))) := by
      intro x
      have hx := x.isLt
      refine ⟨fun h1 ↦ ⟨?_, ?_⟩, fun h2a h2b ↦ ⟨?_, ?_⟩, fun h3 ↦ ⟨?_, ?_⟩⟩
      · rw [Equiv.symm_apply_eq]; ext; simp [e_m2, e_s]
      · rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
        have hstep : evenBlockEquiv (n - s) (Sum.inl (e₂ (Sum.inr ⟨x.1, h1⟩))) =
            e_dn (Sum.inr ⟨x.1, by omega⟩) := by
          ext; simp [evenBlockEquiv_def, e₂, e_dn, d]
        change _ = e_m2 ((Equiv.sumComm (Fin d) (Fin n)) (e_dn.symm (evenBlockEquiv (n - s) _)))
        rw [hstep, Equiv.symm_apply_apply]
        ext; simp [e_m2]
      · rw [Equiv.symm_apply_eq]; ext; simp [e_m2, e_s]; omega
      · rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
        have hstep : evenBlockEquiv (n - s) (Sum.inr ⟨x.1 - s, by omega⟩) =
            e_dn (Sum.inr ⟨x.1, by omega⟩) := by
          ext; simp [evenBlockEquiv_def, e_dn, d]; omega
        change _ = e_m2 ((Equiv.sumComm (Fin d) (Fin n)) (e_dn.symm (evenBlockEquiv (n - s) _)))
        rw [hstep, Equiv.symm_apply_apply]
        ext; simp [e_m2]
      · rw [Equiv.symm_apply_eq]; ext; simp [e_m2]; omega
      · rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
        have hstep : evenBlockEquiv (n - s) (Sum.inl (e₂ (Sum.inl ⟨x.1 - n, by omega⟩))) =
            e_dn (Sum.inl ⟨x.1 - n, by omega⟩) := by
          ext; simp [evenBlockEquiv_def, e₂, e_dn]
        change _ = e_m2 ((Equiv.sumComm (Fin d) (Fin n)) (e_dn.symm (evenBlockEquiv (n - s) _)))
        rw [hstep, Equiv.symm_apply_apply]
        ext; simp [e_m2, d]; omega
    rcases (by omega : p.1 < s ∨ (s ≤ p.1 ∧ p.1 < n) ∨ n ≤ p.1) with hp1 | ⟨hp1, hp2⟩ | hp2 <;>
      rcases (by omega : q.1 < s ∨ (s ≤ q.1 ∧ q.1 < n) ∨ n ≤ q.1) with hq1 | ⟨hq1, hq2⟩ | hq2
    · obtain ⟨hpL, hpR⟩ := (hrow p).1 hp1
      obtain ⟨hqL, hqR⟩ := (hrow q).1 hq1
      simp [reindex_apply, hpL, hpR, hqL, hqR, A_hat]
    · obtain ⟨hpL, hpR⟩ := (hrow p).1 hp1
      obtain ⟨hqL, hqR⟩ := (hrow q).2.1 hq1 hq2
      simp [reindex_apply, hpL, hpR, hqL, hqR, B_hat]
    · obtain ⟨hpL, hpR⟩ := (hrow p).1 hp1
      obtain ⟨hqL, hqR⟩ := (hrow q).2.2 hq2
      simp [reindex_apply, hpL, hpR, hqL, hqR, A_hat, B']
    · obtain ⟨hpL, hpR⟩ := (hrow p).2.1 hp1 hp2
      obtain ⟨hqL, hqR⟩ := (hrow q).1 hq1
      simp [reindex_apply, hpL, hpR, hqL, hqR, C_hat]
    · obtain ⟨hpL, hpR⟩ := (hrow p).2.1 hp1 hp2
      obtain ⟨hqL, hqR⟩ := (hrow q).2.1 hq1 hq2
      simp [reindex_apply, hpL, hpR, hqL, hqR]
    · obtain ⟨hpL, hpR⟩ := (hrow p).2.1 hp1 hp2
      obtain ⟨hqL, hqR⟩ := (hrow q).2.2 hq2
      simp [reindex_apply, hpL, hpR, hqL, hqR, C_hat, B']
    · obtain ⟨hpL, hpR⟩ := (hrow p).2.2 hp2
      obtain ⟨hqL, hqR⟩ := (hrow q).1 hq1
      simp [reindex_apply, hpL, hpR, hqL, hqR, A_hat, C']
    · obtain ⟨hpL, hpR⟩ := (hrow p).2.2 hp2
      obtain ⟨hqL, hqR⟩ := (hrow q).2.1 hq1 hq2
      simp [reindex_apply, hpL, hpR, hqL, hqR, B_hat, C']
    · obtain ⟨hpL, hpR⟩ := (hrow p).2.2 hp2
      obtain ⟨hqL, hqR⟩ := (hrow q).2.2 hq2
      simp [reindex_apply, hpL, hpR, hqL, hqR, A_hat, D']
  exact ⟨A_hat, B_hat, C_hat, B', C', D', σ, hAD_hat, hCB_hat, hMeq⟩

private lemma exists_dilation_of_eq {K : Type*} [CommRing K] {n m₁ m₂ : ℕ}
    (hm : m₁ = m₂) (h1 : n ≤ 2 * m₁) (h2 : n ≤ 2 * m₂)
    (M : Matrix (Fin n) (Fin n) K)
    (B' : Matrix (Fin n) (Fin (2 * m₁ - n)) K)
    (C' : Matrix (Fin (2 * m₁ - n)) (Fin n) K)
    (D' : Matrix (Fin (2 * m₁ - n)) (Fin (2 * m₁ - n)) K)
    (C₀ : Matrix (Fin (2 * m₁)) (Fin (2 * m₁)) K)
    (hC₀ : C₀.IsCentrosymmetric)
    (hconj : IsConj
      ((fromBlocks M B' C' D').reindex
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h1)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h1))))
      C₀) :
    ∃ (B'' : Matrix (Fin n) (Fin (2 * m₂ - n)) K)
      (C'' : Matrix (Fin (2 * m₂ - n)) (Fin n) K)
      (D'' : Matrix (Fin (2 * m₂ - n)) (Fin (2 * m₂ - n)) K)
      (C₁ : Matrix (Fin (2 * m₂)) (Fin (2 * m₂)) K),
      C₁.IsCentrosymmetric ∧
      IsConj
        ((fromBlocks M B'' C'' D'').reindex
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h2)))
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h2))))
        C₁ := by
  subst hm
  exact ⟨B', C', D', C₀, hC₀, hconj⟩

private lemma exists_isUnit_row_extension_of_rank {K : Type*} [Field K] {n s : ℕ}
    (hs : s ≤ n) (hsn : n - s ≤ s) (X : Matrix (Fin (n - s)) (Fin s) K) (hX : X.rank = n - s) :
    let e₁ : Fin (n - s) ⊕ Fin (2 * s - n) ≃ Fin s :=
      finSumFinEquiv.trans (finCongr (by omega))
    ∃ Y : Matrix (Fin (2 * s - n)) (Fin s) K,
      IsUnit ((fromRows X Y).reindex e₁ (Equiv.refl (Fin s))) := by
  intro e₁
  obtain ⟨uT, uS, hT, hS, hTXS⟩ := exists_isUnit_mul_mul_eq_rankNormalForm X
  obtain ⟨uT, rfl⟩ := hT
  obtain ⟨uS, rfl⟩ := hS
  let Y : Matrix (Fin (2 * s - n)) (Fin s) K :=
    (fromCols (0 : Matrix (Fin (2 * s - n)) (Fin (n - s)) K) 1).submatrix id e₁.symm * uS⁻¹.val
  let X_hat : Matrix (Fin s) (Fin s) K := (fromRows X Y).reindex e₁ (Equiv.refl (Fin s))
  let uT_hat : (Matrix (Fin s) (Fin s) K)ˣ :=
    ⟨(fromBlocks uT.val 0 0 (1 : Matrix (Fin (2 * s - n)) (Fin (2 * s - n)) K)).reindex e₁ e₁,
      (fromBlocks uT⁻¹.val 0 0 (1 : Matrix (Fin (2 * s - n)) (Fin (2 * s - n)) K)).reindex e₁ e₁,
      by rw [reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
         simp [← fromBlocks_one],
      by rw [reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
         simp [← fromBlocks_one]⟩
  have hprod : (uT_hat.val * X_hat * uS.val).submatrix e₁ e₁ = 1 := by
    have hX_sub : X_hat.submatrix e₁ (Equiv.refl (Fin s)) = fromRows X Y := by
      ext (i | i) j <;> simp [X_hat, reindex_apply]
    have hT_sub : uT_hat.val.submatrix e₁ e₁ =
        fromBlocks uT.val 0 0 (1 : Matrix (Fin (2 * s - n)) (Fin (2 * s - n)) K) := by
      ext (i | i) (j | j) <;> simp [uT_hat, reindex_apply]
    have h1 : (uT.val * X * uS.val).submatrix (Equiv.refl _) e₁ =
        fromCols (1 : Matrix (Fin (n - s)) (Fin (n - s)) K) 0 := by
      rw [hTXS, hX]
      exact rankNormalForm_submatrix_right e₁ (fun _ ↦ rfl) (fun _ ↦ rfl)
    have h2 : (Y * uS.val).submatrix (Equiv.refl _) e₁ =
        fromCols (0 : Matrix (Fin (2 * s - n)) (Fin (n - s)) K) 1 := by
      ext i (j | j) <;> simp [Y, Matrix.mul_assoc]
    have h1' : uT.val * (X * uS.val.submatrix (Equiv.refl (Fin s)) e₁) =
        fromCols (1 : Matrix (Fin (n - s)) (Fin (n - s)) K) 0 := by
      rw [← Matrix.mul_assoc]
      change (uT.val * X).submatrix (Equiv.refl _) (Equiv.refl _) *
        uS.val.submatrix (Equiv.refl _) e₁ = _
      rw [submatrix_mul_equiv, h1]
    have h2' : Y * uS.val.submatrix (Equiv.refl (Fin s)) e₁ =
        fromCols (0 : Matrix (Fin (2 * s - n)) (Fin (n - s)) K) 1 := by
      change Y.submatrix (Equiv.refl _) (Equiv.refl _) * uS.val.submatrix (Equiv.refl _) e₁ = _
      rw [submatrix_mul_equiv, h2]
    rw [Matrix.mul_assoc, ← submatrix_mul_equiv (M := uT_hat.val) (N := X_hat * uS.val) e₁ e₁ e₁,
      hT_sub, ← submatrix_mul_equiv (M := X_hat) (N := uS.val) e₁ (Equiv.refl _) e₁, hX_sub,
      fromRows_mul, fromBlocks_mul_fromRows]
    simp only [Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rw [h1', h2', fromRows_fromCols_eq_fromBlocks, fromBlocks_one]
  have hmul : uT_hat.val * X_hat * uS.val = 1 := by
    apply (submatrix_injective e₁.surjective e₁.surjective).eq_iff.mp
    simpa [submatrix_one_equiv] using hprod
  refine ⟨Y, ⟨X_hat, uS.val * uT_hat.val, ?_, ?_⟩, rfl⟩
  · calc
      X_hat * (uS.val * uT_hat.val)
          = uT_hat⁻¹.val * (uT_hat.val * X_hat * uS.val) * uT_hat.val := by
        simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]
      _ = 1 := by rw [hmul, Matrix.mul_one, Units.inv_mul]
  · calc
      uS.val * uT_hat.val * X_hat
          = uS.val * (uT_hat.val * X_hat * uS.val) * uS⁻¹.val := by
        simp only [Matrix.mul_assoc, Units.mul_inv_cancel_right]
      _ = 1 := by rw [hmul, Matrix.mul_one, Units.mul_inv]

private lemma exists_isUnit_col_extension_of_rank {K : Type*} [Field K] {n s : ℕ}
    (hs : s ≤ n) (hns : s ≤ n - s) (X : Matrix (Fin (n - s)) (Fin s) K) (hX : X.rank = s) :
    let e₂ : Fin (2 * (n - s) - n) ⊕ Fin s ≃ Fin (n - s) :=
      finSumFinEquiv.trans (finCongr (by omega))
    ∃ Y : Matrix (Fin (n - s)) (Fin (2 * (n - s) - n)) K,
      IsUnit ((fromCols Y X).reindex (Equiv.refl (Fin (n - s))) e₂) := by
  intro e₂
  obtain ⟨uT, uS, hT, hS, hTXS⟩ := exists_isUnit_mul_mul_eq_rankNormalForm X
  obtain ⟨uT, rfl⟩ := hT
  obtain ⟨uS, rfl⟩ := hS
  let m : ℕ := n - s
  let d : ℕ := 2 * m - n
  let e₂' : Fin s ⊕ Fin d ≃ Fin m := finSumFinEquiv.trans (finCongr (by omega))
  let Y : Matrix (Fin m) (Fin d) K :=
    uT⁻¹.val * (fromRows (0 : Matrix (Fin s) (Fin d) K) 1).submatrix e₂'.symm id
  let X_hat : Matrix (Fin m) (Fin m) K := (fromCols Y X).reindex (Equiv.refl (Fin m)) e₂
  let uS_hat : (Matrix (Fin m) (Fin m) K)ˣ :=
    ⟨(fromBlocks (1 : Matrix (Fin d) (Fin d) K) 0 0 uS.val).reindex e₂ e₂,
      (fromBlocks (1 : Matrix (Fin d) (Fin d) K) 0 0 uS⁻¹.val).reindex e₂ e₂,
      by rw [reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
         simp [← fromBlocks_one],
      by rw [reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
         simp [← fromBlocks_one]⟩
  have hprod : (uT.val * X_hat * uS_hat.val).submatrix e₂' e₂ =
      fromBlocks (0 : Matrix (Fin s) (Fin d) K) 1 1 0 := by
    have hX_sub : X_hat.submatrix (Equiv.refl (Fin m)) e₂ = fromCols Y X := by
      ext i (j | j) <;> simp [X_hat, reindex_apply]
    have hS_sub : uS_hat.val.submatrix e₂ e₂ =
        fromBlocks (1 : Matrix (Fin d) (Fin d) K) 0 0 uS.val := by
      ext (i | i) (j | j) <;> simp [uS_hat, reindex_apply]
    have h1 : (uT.val * X * uS.val).submatrix e₂' (Equiv.refl (Fin s)) =
        fromRows (1 : Matrix (Fin s) (Fin s) K) 0 := by
      rw [hTXS, hX]
      exact rankNormalForm_submatrix_left e₂' (fun _ ↦ rfl) (fun _ ↦ rfl)
    have h2 : (uT.val * Y).submatrix e₂' (Equiv.refl (Fin d)) =
        fromRows (0 : Matrix (Fin s) (Fin d) K) 1 := by
      ext (i | i) j <;> simp [Y, ← Matrix.mul_assoc]
    have h1' : uT.val.submatrix e₂' (Equiv.refl (Fin (n - s))) * (X * uS.val) =
        fromRows (1 : Matrix (Fin s) (Fin s) K) 0 := by
      change uT.val.submatrix e₂' (Equiv.refl _) *
        (X * uS.val).submatrix (Equiv.refl _) (Equiv.refl _) = _
      rw [submatrix_mul_equiv, ← Matrix.mul_assoc, h1]
    have h2' : uT.val.submatrix e₂' (Equiv.refl (Fin (n - s))) * Y =
        fromRows (0 : Matrix (Fin s) (Fin d) K) 1 := by
      change uT.val.submatrix e₂' (Equiv.refl _) * Y.submatrix (Equiv.refl _) (Equiv.refl _) = _
      rw [submatrix_mul_equiv, h2]
    rw [Matrix.mul_assoc, ← submatrix_mul_equiv (M := uT.val) (N := X_hat * uS_hat.val) e₂'
        (Equiv.refl _) e₂,
      ← submatrix_mul_equiv (M := X_hat) (N := uS_hat.val) (Equiv.refl _) e₂ e₂, hX_sub, hS_sub,
      fromCols_mul_fromBlocks]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add]
    rw [mul_fromCols, h2', h1', fromCols_fromRows_eq_fromBlocks]
  let P_swap : Matrix (Fin s ⊕ Fin d) (Fin d ⊕ Fin s) K :=
    fromBlocks (0 : Matrix (Fin s) (Fin d) K) 1 1 0
  let P_inv : Matrix (Fin d ⊕ Fin s) (Fin s ⊕ Fin d) K :=
    fromBlocks (0 : Matrix (Fin d) (Fin s) K) 1 1 0
  have hP1 : P_inv * P_swap = 1 := by simp [P_inv, P_swap, fromBlocks_multiply, ← fromBlocks_one]
  have hP2 : P_swap * P_inv = 1 := by simp [P_inv, P_swap, fromBlocks_multiply, ← fromBlocks_one]
  let X_inv : Matrix (Fin m) (Fin m) K := uS_hat.val * (P_inv.reindex e₂ e₂') * uT.val
  have hinv_sub : (P_inv.reindex e₂ e₂').submatrix e₂ e₂' = P_inv := by
    ext (i | i) (j | j) <;> simp [reindex_apply]
  have hL_core : (P_inv.reindex e₂ e₂') * (uT.val * X_hat * uS_hat.val) = 1 := by
    apply (submatrix_injective e₂.surjective e₂.surjective).eq_iff.mp
    rw [← submatrix_mul_equiv (M := P_inv.reindex e₂ e₂')
      (N := uT.val * X_hat * uS_hat.val) e₂ e₂' e₂, hinv_sub, hprod]
    simpa [P_swap, submatrix_one_equiv] using hP1
  have hR_core : (uT.val * X_hat * uS_hat.val) * (P_inv.reindex e₂ e₂') = 1 := by
    apply (submatrix_injective e₂'.surjective e₂'.surjective).eq_iff.mp
    rw [← submatrix_mul_equiv (M := uT.val * X_hat * uS_hat.val)
      (N := P_inv.reindex e₂ e₂') e₂' e₂ e₂', hinv_sub, hprod]
    simpa [P_swap, submatrix_one_equiv] using hP2
  refine ⟨Y, ⟨X_hat, X_inv, ?_, ?_⟩, rfl⟩
  · calc
      X_hat * X_inv
          = uT⁻¹.val * ((uT.val * X_hat * uS_hat.val) * (P_inv.reindex e₂ e₂')) * uT.val := by
        dsimp only [X_inv]; simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]
      _ = 1 := by rw [hR_core, Matrix.mul_one, Units.inv_mul]
  · calc
      X_inv * X_hat
          = uS_hat.val * ((P_inv.reindex e₂ e₂') * (uT.val * X_hat * uS_hat.val)) *
            uS_hat⁻¹.val := by
        dsimp only [X_inv]; simp only [Matrix.mul_assoc, Units.mul_inv_cancel_right]
      _ = 1 := by rw [hL_core, Matrix.mul_one, Units.mul_inv]

/-- **Full-rank centrosymmetric dilation theorem**: over any field `K`, if a block matrix
`M := (fromBlocks A B C D).reindex e_s e_s` (with `s ≤ n`) admits an `(n - s) × s` matrix `X`
of full rank `min s (n - s)` satisfying `X * A = D * X` and `C = X * B * X`, then letting
`k := max s (n - s)`, we have `n ≤ 2 * k` and there exist blocks `B', C', D'` extending `M` to a
`2 * k × 2 * k` matrix `(fromBlocks M B' C' D').reindex e_k e_k` similar to a centrosymmetric
matrix `C₀`. -/
theorem exists_isConj_isCentrosymmetric_dilation_of_rank
    {K : Type*} [Field K] {n s : ℕ} (hs : s ≤ n)
    (A : Matrix (Fin s) (Fin s) K) (B : Matrix (Fin s) (Fin (n - s)) K)
    (C : Matrix (Fin (n - s)) (Fin s) K) (D : Matrix (Fin (n - s)) (Fin (n - s)) K)
    (X : Matrix (Fin (n - s)) (Fin s) K)
    (hX : X.rank = min s (n - s)) (hAD : X * A = D * X) (hCB : C = X * B * X) :
    let e_s : Fin s ⊕ Fin (n - s) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs))
    let M : Matrix (Fin n) (Fin n) K := (fromBlocks A B C D).reindex e_s e_s
    let k : ℕ := max s (n - s)
    let e_k : Fin n ⊕ Fin (2 * k - n) ≃ Fin (2 * k) :=
      finSumFinEquiv.trans (finCongr (by omega))
    n ≤ 2 * k ∧
      ∃ (B' : Matrix (Fin n) (Fin (2 * k - n)) K)
        (C' : Matrix (Fin (2 * k - n)) (Fin n) K)
        (D' : Matrix (Fin (2 * k - n)) (Fin (2 * k - n)) K)
        (C₀ : Matrix (Fin (2 * k)) (Fin (2 * k)) K),
        C₀.IsCentrosymmetric ∧
          IsConj ((fromBlocks M B' C' D').reindex e_k e_k) C₀ := by
  intro e_s M k e_k
  have hnk : n ≤ 2 * k := by omega
  refine ⟨hnk, ?_⟩
  by_cases hsn : n - s ≤ s
  · have hns2 : n ≤ 2 * s := by omega
    have hks : s = k := (max_eq_left hsn).symm
    obtain ⟨Y, hXhat_unit⟩ :=
      exists_isUnit_row_extension_of_rank hs hsn X (hX.trans (min_eq_right hsn))
    obtain ⟨B_hat, C_hat, D_hat, B', C', D', hAD_hat, hCB_hat, hMeq⟩ :=
      row_extension_dilation_algebra hs hsn A B C D X hAD hCB Y hXhat_unit
    obtain ⟨C₀, hC₀, hconj⟩ :=
      exists_isConj_isCentrosymmetric_evenBlockMatrix A B_hat C_hat D_hat _
        hXhat_unit hAD_hat hCB_hat
    rw [← hMeq] at hconj
    exact exists_dilation_of_eq hks hns2 hnk M B' C' D' C₀ hC₀ hconj
  · have hns : s ≤ n - s := by omega
    have hnm2 : n ≤ 2 * (n - s) := by omega
    have hkm : n - s = k := (max_eq_right hns).symm
    obtain ⟨Y, hXhat_unit⟩ :=
      exists_isUnit_col_extension_of_rank hs hns X (hX.trans (min_eq_left hns))
    obtain ⟨A_hat, B_hat, C_hat, B', C', D', σ, hAD_hat, hCB_hat, hMeq⟩ :=
      col_extension_dilation_algebra hs hns A B C D X hAD hCB Y hXhat_unit
    obtain ⟨C₀, hC₀, hconj⟩ :=
      exists_isConj_isCentrosymmetric_evenBlockMatrix A_hat B_hat C_hat D _
        hXhat_unit hAD_hat hCB_hat
    have hconj' : IsConj
        ((fromBlocks M B' C' D').reindex
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hnm2)))
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hnm2))))
        C₀ := by
      rw [hMeq]
      exact (isConj_reindex_perm σ (evenBlockMatrix A_hat B_hat C_hat D)).symm.trans hconj
    exact exists_dilation_of_eq hkm hnm2 hnk M B' C' D' C₀ hC₀ hconj'

end CentrosymmetricDilation

/-! ### 3. Complex unitary dilations -/

section UnitaryDilation

private lemma rank_conjTranspose_mul_self_le {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (hX : X * Xᴴ = 1) : m ≤ n := by
  have h1 : (X * Xᴴ).rank = m := by rw [hX, rank_one, Fintype.card_fin]
  have h2 : (X * Xᴴ).rank ≤ X.rank := rank_mul_le_left X Xᴴ
  have h3 : X.rank ≤ n := X.rank_le_width
  omega

private lemma rank_self_conjTranspose_mul_le {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (hX : Xᴴ * X = 1) : n ≤ m := by
  have h1 : (Xᴴ * X).rank = n := by rw [hX, rank_one, Fintype.card_fin]
  have h2 : (Xᴴ * X).rank ≤ X.rank := rank_mul_le_right Xᴴ X
  have h3 : X.rank ≤ m := X.rank_le_height
  omega

/-- **Complex unitary dilation (orthonormal rows)**: for blocks `(A, B; C, D)` of complex matrices
forming `M := (fromBlocks A B C D).reindex e_s e_s` (with `s ≤ n`) and an `(n - s) × s` complex
matrix `X` with orthonormal rows (`X * Xᴴ = 1`) satisfying `X * A = D * X` and `C = X * B * X`,
we have `n ≤ 2 * s` and there exist dilation blocks `B', C', D'`, a unitary matrix
`Q ∈ Matrix.unitaryGroup (Fin (2 * s)) ℂ`, and a centrosymmetric matrix `C₀` such that
`Qᴴ * ((fromBlocks M B' C' D').reindex e_s2 e_s2) * Q = C₀`. -/
theorem exists_unitary_isCentrosymmetric_dilation_of_orthonormal_rows
    {n s : ℕ} (hs : s ≤ n)
    (A : Matrix (Fin s) (Fin s) ℂ) (B : Matrix (Fin s) (Fin (n - s)) ℂ)
    (C : Matrix (Fin (n - s)) (Fin s) ℂ) (D : Matrix (Fin (n - s)) (Fin (n - s)) ℂ)
    (X : Matrix (Fin (n - s)) (Fin s) ℂ)
    (hXorth : X * Xᴴ = 1) (hAD : X * A = D * X) (hCB : C = X * B * X) :
    let e_s : Fin s ⊕ Fin (n - s) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs))
    let M : Matrix (Fin n) (Fin n) ℂ := (fromBlocks A B C D).reindex e_s e_s
    n ≤ 2 * s ∧
      ∃ (B' : Matrix (Fin n) (Fin (2 * s - n)) ℂ)
        (C' : Matrix (Fin (2 * s - n)) (Fin n) ℂ)
        (D' : Matrix (Fin (2 * s - n)) (Fin (2 * s - n)) ℂ)
        (Q C₀ : Matrix (Fin (2 * s)) (Fin (2 * s)) ℂ),
        Q ∈ Matrix.unitaryGroup (Fin (2 * s)) ℂ ∧
          C₀.IsCentrosymmetric ∧
          Qᴴ * ((fromBlocks M B' C' D').reindex
            (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le
              (by
                have h1 : (X * Xᴴ).rank = n - s := by rw [hXorth, rank_one, Fintype.card_fin]
                have h2 : (X * Xᴴ).rank ≤ X.rank := rank_mul_le_left X Xᴴ
                have h3 : X.rank ≤ s := X.rank_le_width
                omega))))
            (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le
              (by
                have h1 : (X * Xᴴ).rank = n - s := by rw [hXorth, rank_one, Fintype.card_fin]
                have h2 : (X * Xᴴ).rank ≤ X.rank := rank_mul_le_left X Xᴴ
                have h3 : X.rank ≤ s := X.rank_le_width
                omega))))) * Q = C₀ := by
  intro e_s M
  have hsn : n - s ≤ s := rank_conjTranspose_mul_self_le X hXorth
  have hns2 : n ≤ 2 * s := by omega
  refine ⟨hns2, ?_⟩
  let e₁ : Fin (n - s) ⊕ Fin (2 * s - n) ≃ Fin s :=
    finSumFinEquiv.trans (finCongr (by omega))
  let S : Set (Fin s) := Set.range fun i : Fin (n - s) ↦ e₁ (Sum.inl i)
  let v : Fin s → EuclideanSpace ℂ (Fin s) := fun k ↦
    match e₁.symm k with
    | Sum.inl i => WithLp.toLp 2 (X i)
    | Sum.inr _ => 0
  have hv_orth : Orthonormal ℂ (S.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨a, ha⟩ ⟨b, hb⟩
    rcases ha with ⟨i, rfl⟩
    rcases hb with ⟨j, rfl⟩
    have hv_a : S.domRestrict v ⟨e₁ (Sum.inl i), ⟨i, rfl⟩⟩ = WithLp.toLp 2 (X i) := by
      simp [S, v, Equiv.symm_apply_apply]
    have hv_b : S.domRestrict v ⟨e₁ (Sum.inl j), ⟨j, rfl⟩⟩ = WithLp.toLp 2 (X j) := by
      simp [S, v, Equiv.symm_apply_apply]
    rw [hv_a, hv_b, inner_matrix_row_row, hXorth, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : (⟨e₁ (Sum.inl i), ⟨i, rfl⟩⟩ : S) ≠ ⟨e₁ (Sum.inl j), ⟨j, rfl⟩⟩ := by
        intro h
        apply hij
        exact Sum.inl.inj (e₁.injective (congrArg Subtype.val h))
      simp [hij', Ne.symm hij]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin s)) = Fintype.card (Fin s) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  let U : Matrix (Fin s) (Fin s) ℂ :=
    (EuclideanSpace.basisFun (Fin s) ℂ).toBasis.toMatrix b.toBasis
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin s) ℂ :=
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary _ b
  let X_hat_mem : Uᵀ ∈ Matrix.unitaryGroup (Fin s) ℂ :=
    transpose_mem_unitaryGroup_iff.mpr hU_mem
  have hX_hat_row : ∀ i : Fin (n - s), ∀ j : Fin s, U j (e₁ (Sum.inl i)) = X i j := by
    intro i j
    have hbi : b (e₁ (Sum.inl i)) = WithLp.toLp 2 (X i) := by
      simpa [v, Equiv.symm_apply_apply] using hb (e₁ (Sum.inl i)) ⟨i, rfl⟩
    dsimp only [U]
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_toBasis]
    have hrep := congrArg (fun x : EuclideanSpace ℂ (Fin s) ↦ x j) hbi
    simpa [PiLp.basisFun_repr] using hrep
  let Y : Matrix (Fin (2 * s - n)) (Fin s) ℂ := Matrix.of fun k j ↦ Uᵀ (e₁ (Sum.inr k)) j
  have hXhat_eq : (fromRows X Y).reindex e₁ (Equiv.refl (Fin s)) = Uᵀ := by
    ext p j
    obtain ⟨sp, rfl⟩ := e₁.surjective p
    rcases sp with i | k
    · simp [reindex_apply, hX_hat_row i j]
    · simp [reindex_apply, Y]
  have hXhat_unit : IsUnit ((fromRows X Y).reindex e₁ (Equiv.refl (Fin s))) := by
    rw [hXhat_eq]
    exact (Unitary.toUnits ⟨Uᵀ, X_hat_mem⟩).isUnit
  obtain ⟨B_hat, C_hat, D_hat, B', C', D', hAD_hat, hCB_hat, hMeq⟩ :=
    row_extension_dilation_algebra hs hsn A B C D X hAD hCB Y hXhat_unit
  have hXhat_mem :
      (fromRows X Y).reindex e₁ (Equiv.refl (Fin s)) ∈ Matrix.unitaryGroup (Fin s) ℂ := by
    rw [hXhat_eq]
    exact X_hat_mem
  obtain ⟨hQmem, hC⟩ :=
    isCentrosymmetric_unitary_conj_evenBlockMatrix A B_hat C_hat D_hat
      ((fromRows X Y).reindex e₁ (Equiv.refl (Fin s))) hXhat_mem hAD_hat hCB_hat
  refine ⟨B', C', D',
    evenBlockMatrix 1 0 0 ((fromRows X Y).reindex e₁ (Equiv.refl (Fin s)) * reversal s ℂ),
    _, hQmem, hC, ?_⟩
  rw [hMeq]

/-- **Complex unitary dilation (orthonormal columns)**: dual to the orthonormal-rows case, for
blocks `(A, B; C, D)` of complex matrices forming `M := (fromBlocks A B C D).reindex e_s e_s`
(with `s ≤ n`) and an `(n - s) × s` complex matrix `X` with orthonormal columns (`Xᴴ * X = 1`)
satisfying `X * A = D * X` and `C = X * B * X`, we have `s ≤ n - s` and `n ≤ 2 * (n - s)`, and
there exist dilation blocks `B', C', D'`, a unitary matrix
`Q ∈ Matrix.unitaryGroup (Fin (2 * (n - s))) ℂ`, and a centrosymmetric matrix `C₀` such that
`Qᴴ * ((fromBlocks M B' C' D').reindex e_m2 e_m2) * Q = C₀`. -/
theorem exists_unitary_isCentrosymmetric_dilation_of_orthonormal_cols
    {n s : ℕ} (hs : s ≤ n)
    (A : Matrix (Fin s) (Fin s) ℂ) (B : Matrix (Fin s) (Fin (n - s)) ℂ)
    (C : Matrix (Fin (n - s)) (Fin s) ℂ) (D : Matrix (Fin (n - s)) (Fin (n - s)) ℂ)
    (X : Matrix (Fin (n - s)) (Fin s) ℂ)
    (hXorth : Xᴴ * X = 1) (hAD : X * A = D * X) (hCB : C = X * B * X) :
    let e_s : Fin s ⊕ Fin (n - s) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs))
    let M : Matrix (Fin n) (Fin n) ℂ := (fromBlocks A B C D).reindex e_s e_s
    s ≤ n - s ∧ n ≤ 2 * (n - s) ∧
      ∃ (B' : Matrix (Fin n) (Fin (2 * (n - s) - n)) ℂ)
        (C' : Matrix (Fin (2 * (n - s) - n)) (Fin n) ℂ)
        (D' : Matrix (Fin (2 * (n - s) - n)) (Fin (2 * (n - s) - n)) ℂ)
        (Q C₀ : Matrix (Fin (2 * (n - s))) (Fin (2 * (n - s))) ℂ),
        Q ∈ Matrix.unitaryGroup (Fin (2 * (n - s))) ℂ ∧
          C₀.IsCentrosymmetric ∧
          Qᴴ * ((fromBlocks M B' C' D').reindex
            (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le
              (by
                have h1 : (Xᴴ * X).rank = s := by rw [hXorth, rank_one, Fintype.card_fin]
                have h2 : (Xᴴ * X).rank ≤ X.rank := rank_mul_le_right Xᴴ X
                have h3 : X.rank ≤ n - s := X.rank_le_height
                omega))))
            (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le
              (by
                have h1 : (Xᴴ * X).rank = s := by rw [hXorth, rank_one, Fintype.card_fin]
                have h2 : (Xᴴ * X).rank ≤ X.rank := rank_mul_le_right Xᴴ X
                have h3 : X.rank ≤ n - s := X.rank_le_height
                omega))))) * Q = C₀ := by
  intro e_s M
  have hns : s ≤ n - s := rank_self_conjTranspose_mul_le X hXorth
  have hnm2 : n ≤ 2 * (n - s) := by omega
  refine ⟨hns, hnm2, ?_⟩
  let m : ℕ := n - s
  let d : ℕ := 2 * m - n
  let e₂ : Fin d ⊕ Fin s ≃ Fin m := finSumFinEquiv.trans (finCongr (by omega))
  let S : Set (Fin m) := Set.range fun j : Fin s ↦ e₂ (Sum.inr j)
  let v : Fin m → EuclideanSpace ℂ (Fin m) := fun k ↦
    match e₂.symm k with
    | Sum.inl _ => 0
    | Sum.inr j => WithLp.toLp 2 (Xᵀ j)
  have hv_orth : Orthonormal ℂ (S.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨a, ha⟩ ⟨b, hb⟩
    rcases ha with ⟨i, rfl⟩
    rcases hb with ⟨j, rfl⟩
    have hv_a : S.domRestrict v ⟨e₂ (Sum.inr i), ⟨i, rfl⟩⟩ = WithLp.toLp 2 (Xᵀ i) := by
      simp [S, v, Equiv.symm_apply_apply]
    have hv_b : S.domRestrict v ⟨e₂ (Sum.inr j), ⟨j, rfl⟩⟩ = WithLp.toLp 2 (Xᵀ j) := by
      simp [S, v, Equiv.symm_apply_apply]
    rw [hv_a, hv_b, inner_matrix_col_col, hXorth, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : (⟨e₂ (Sum.inr i), ⟨i, rfl⟩⟩ : S) ≠ ⟨e₂ (Sum.inr j), ⟨j, rfl⟩⟩ := by
        intro h
        apply hij
        exact Sum.inr.inj (e₂.injective (congrArg Subtype.val h))
      simp [hij, hij']
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) = Fintype.card (Fin m) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  let U : Matrix (Fin m) (Fin m) ℂ :=
    (EuclideanSpace.basisFun (Fin m) ℂ).toBasis.toMatrix b.toBasis
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin m) ℂ :=
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary _ b
  have hU_col : ∀ i : Fin m, ∀ j : Fin s, U i (e₂ (Sum.inr j)) = X i j := by
    intro i j
    have hbj : b (e₂ (Sum.inr j)) = WithLp.toLp 2 (Xᵀ j) := by
      simpa [v, Equiv.symm_apply_apply] using hb (e₂ (Sum.inr j)) ⟨j, rfl⟩
    dsimp only [U]
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_toBasis]
    have hrep := congrArg (fun x : EuclideanSpace ℂ (Fin m) ↦ x i) hbj
    simpa [PiLp.basisFun_repr, transpose_apply] using hrep
  let Y : Matrix (Fin m) (Fin d) ℂ := Matrix.of fun i k ↦ U i (e₂ (Sum.inl k))
  have hXhat_eq : (fromCols Y X).reindex (Equiv.refl (Fin m)) e₂ = U := by
    ext i q
    obtain ⟨sq, rfl⟩ := e₂.surjective q
    rcases sq with k | j
    · simp [reindex_apply, Y]
    · simp [reindex_apply, hU_col i j]
  have hXhat_unit : IsUnit ((fromCols Y X).reindex (Equiv.refl (Fin m)) e₂) := by
    rw [hXhat_eq]
    exact (Unitary.toUnits ⟨U, hU_mem⟩).isUnit
  obtain ⟨A_hat, B_hat, C_hat, B', C', D', σ, hAD_hat, hCB_hat, hMeq⟩ :=
    col_extension_dilation_algebra hs hns A B C D X hAD hCB Y hXhat_unit
  have hXhat_mem :
      (fromCols Y X).reindex (Equiv.refl (Fin m)) e₂ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    rw [hXhat_eq]
    exact hU_mem
  let Q₁ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
    evenBlockMatrix 1 0 0 ((fromCols Y X).reindex (Equiv.refl (Fin m)) e₂ * reversal m ℂ)
  obtain ⟨hQ₁_mem, hC⟩ :=
    isCentrosymmetric_unitary_conj_evenBlockMatrix A_hat B_hat C_hat D
      ((fromCols Y X).reindex (Equiv.refl (Fin m)) e₂) hXhat_mem hAD_hat hCB_hat
  let P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := σ⁻¹.permMatrix ℂ
  have hP_mem : P ∈ Matrix.unitaryGroup (Fin (2 * m)) ℂ := permMatrix_mem_unitary σ⁻¹
  have hQ_mem : P * Q₁ ∈ Matrix.unitaryGroup (Fin (2 * m)) ℂ := mul_mem hP_mem hQ₁_mem
  have hP_conj : Pᴴ * ((evenBlockMatrix A_hat B_hat C_hat D).reindex σ σ) * P =
      evenBlockMatrix A_hat B_hat C_hat D := by
    have hP_star : Pᴴ = (σ⁻¹)⁻¹.permMatrix ℂ := conjTranspose_permMatrix σ⁻¹
    rw [hP_star]
    dsimp only [P]
    rw [permMatrix_inv_mul_mul_permMatrix σ⁻¹ ((evenBlockMatrix A_hat B_hat C_hat D).reindex σ σ)]
    ext i j
    simp [reindex_apply, Equiv.Perm.inv_def]
  refine ⟨B', C', D', P * Q₁, Q₁ᴴ * evenBlockMatrix A_hat B_hat C_hat D * Q₁, hQ_mem, hC, ?_⟩
  calc
    (P * Q₁)ᴴ * (fromBlocks M B' C' D').reindex _ _ * (P * Q₁)
        = Q₁ᴴ * (Pᴴ * ((evenBlockMatrix A_hat B_hat C_hat D).reindex σ σ) * P) * Q₁ := by
      rw [hMeq, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = Q₁ᴴ * evenBlockMatrix A_hat B_hat C_hat D * Q₁ := by rw [hP_conj]

end UnitaryDilation

end Papers.arxiv_2210_04594
