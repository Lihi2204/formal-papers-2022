/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejun Guo, Xin Li, Zhengyu Tao, Tao Wei,
   "The eigenvectors-eigenvalues identity and Sun's conjectures on determinants and permanents",
   arXiv:2206.02592 (v1), https://arxiv.org/abs/2206.02592. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.EigenvectorEigenvalue
public import PaperLib.LinearAlgebra.Matrix.PrincipalSubmatrix.OrderDeletion
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2206_02592.CalogeroPerelomovSpectrum

import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Section 2 of `arXiv:2206.02592v1`: Calogero-Perelomov Matrix and Sun's Determinant Identity

This module formalizes Section 2 ("Eigenvalues from eigenvectors") of Xuejun Guo, Xin Li,
Zhengyu Tao, and Tao Wei, *The eigenvectors-eigenvalues identity and Sun's conjectures on
determinants and permanents* (`arXiv:2206.02592v1`), under standard Lean axioms. The spectral
decomposition of `calogeroPerelomovMat` and `det_calogeroPerelomovMat_even` are
re-exported from `CalogeroPerelomovSpectrum`.

## Main declarations

- `eigenvector_eigenvalue_identity_complex`, `eigenvectorBasis_eigenvalue_identity_complex`,
  `calogeroPerelomovMat_mulVec_eigvec_descending`: complex `Fin (n + 1)` eigenvector-eigenvalue
  identities and descending-order eigenvalues `\eqref{eg2}`.
- `sun_eq_1_3`, `det_offDiagRootMat_odd`, `det_calogeroPerelomovMinor_odd`,
  `det_calogeroPerelomovMinor_deleteOrderPrincipal`: Sun's odd-order signed derangement determinant
  identity and minor determinant evaluations.
- `liuDiagMat`, `det_liuDiagMat_one`, `sun_eq_1_3_iff_det_offDiagRootMat_mul_liuDiagMat`,
  `det_offDiagRootMat_mul_liuDiagMat_one`, `det_calogeroPerelomovMinor_mul_liuDiagMat_one`,
  `liu_eq_2_3_minor_counterexample_fin3`, `not_liu_eq_2_3_for_calogeroPerelomovMinor`,
  `not_liu_eq_2_3_for_calogeroPerelomovMinor_stdRoot`,
  `not_liu_eq_2_3_for_deleteOrderPrincipal`: Keqin Liu's diagonal-matrix reduction and minor
  scaling.
- `remark_eq_2_4_repaired`, `remark_eq_2_4_descending_repaired`,
  `remark_eq_2_4_counterexample_fin3`, `not_remark_eq_2_4_literal`,
  `not_remark_eq_2_4_literal_of_one_lt_odd`, `not_remark_eq_2_4_literal_fin`,
  `calogeroPerelomov_minor_charpoly_lagrange`,
  `calogeroPerelomov_minor_charpoly_lagrange_descending`: minor characteristic polynomial
  evaluated at `λ_i(A)` and determined by Lagrange interpolation (`\eqref{eq2.4}`).
- `section2_standing_nonvacuity`: joint non-vacuity witness for all standing Section 2 hypotheses.

## Source correspondence

- `main.tex` (`arXiv:2206.02592v1`):
  - Theorem 2.1 (, lines 172-184): re-exported from `CalogeroPerelomovSpectrum`.
  - Theorem 2.2 (, `\eqref{tao2}`, lines 190-194):
    `eigenvector_eigenvalue_identity_complex`, `eigenvectorBasis_eigenvalue_identity_complex`.
  - Proof of `\eqref{eq1.3}` via `\eqref{eg2}` (lines 159-161, 196-218):
    `calogeroPerelomovMat_mulVec_eigvec_descending`, `sun_eq_1_3`, `det_offDiagRootMat_odd`,
    `det_calogeroPerelomovMinor_odd`, `det_calogeroPerelomovMinor_deleteOrderPrincipal`, and
    `det_calogeroPerelomovMat_even`.
  - Keqin Liu's reduction (`\eqref{liu}`, lines 224-233): `liuDiagMat`, `det_liuDiagMat_one`,
    `sun_eq_1_3_iff_det_offDiagRootMat_mul_liuDiagMat`, `det_offDiagRootMat_mul_liuDiagMat_one`,
    `det_calogeroPerelomovMinor_mul_liuDiagMat_one`, `liu_eq_2_3_minor_counterexample_fin3`,
    `not_liu_eq_2_3_for_calogeroPerelomovMinor`,
    `not_liu_eq_2_3_for_calogeroPerelomovMinor_stdRoot`,
    `not_liu_eq_2_3_for_deleteOrderPrincipal`.
  - Lagrange interpolation remark (`\eqref{eq2.4}`, lines 235-237): `remark_eq_2_4_repaired`,
    `remark_eq_2_4_descending_repaired`, `remark_eq_2_4_counterexample_fin3`,
    `not_remark_eq_2_4_literal`, `not_remark_eq_2_4_literal_of_one_lt_odd`,
    `not_remark_eq_2_4_literal_fin`, `calogeroPerelomov_minor_charpoly_lagrange`,
    `calogeroPerelomov_minor_charpoly_lagrange_descending`.

## Formalization notes

Two scalar-normalization discrepancies appear in the concluding remarks of Section 2 (neither
affects `\eqref{eq1.3}`): in `\eqref{liu}` (`main.tex:224-232`), `M_n` denotes
`offDiagRootMat ζ (n - 1)`, whereas the deleted principal minor of `calogeroPerelomovMat n`
carries an extra factor `2 ^ (n - 1)` (`not_liu_eq_2_3_for_calogeroPerelomovMinor`,
`not_liu_eq_2_3_for_deleteOrderPrincipal`, `liu_eq_2_3_minor_counterexample_fin3`); in
`\eqref{eq2.4}` (`main.tex:235-236`), pulling `2` out of `n - 1` factors `λ_i - λ_k = 2(k - i)`
gives `2 ^ (n - 1) / n` rather than `1 / (2n)` (`not_remark_eq_2_4_literal`,
`not_remark_eq_2_4_literal_fin`, `remark_eq_2_4_counterexample_fin3`).
-/

public section

namespace Papers.arxiv_2206_02592

open scoped BigOperators Matrix Nat

private noncomputable def stdRoot (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

private lemma stdRoot_isPrimitiveRoot {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (stdRoot n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

private lemma submatrix_succAboveLast_eq_castLE {R : Type*} {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) R) :
    A.submatrix
        (fun r : Fin (n - 1) ↦
          Fin.cast (Nat.succ_pred_eq_of_pos hn) ((Fin.last (n - 1)).succAbove r))
        (fun r : Fin (n - 1) ↦
          Fin.cast (Nat.succ_pred_eq_of_pos hn) ((Fin.last (n - 1)).succAbove r)) =
      A.submatrix (Fin.castLE (Nat.sub_le n 1)) (Fin.castLE (Nat.sub_le n 1)) := by
  ext r s
  simp only [Matrix.submatrix_apply,
    Fin.succAbove_of_castSucc_lt (Fin.last (n - 1)) r r.isLt,
    Fin.succAbove_of_castSucc_lt (Fin.last (n - 1)) s s.isLt]
  rfl

/-- Complex `Fin (n + 1)` specialization of the eigenvector-eigenvalue identity for a Hermitian
matrix `A`, an orthonormal eigenbasis `v`, and eigenvalues `lam`. -/
theorem eigenvector_eigenvalue_identity_complex {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : A.IsHermitian)
    (v : OrthonormalBasis (Fin (n + 1)) ℂ (EuclideanSpace ℂ (Fin (n + 1))))
    (lam : Fin (n + 1) → ℝ)
    (hv : ∀ i : Fin (n + 1), A *ᵥ ⇑(v i) = (lam i : ℂ) • ⇑(v i))
    (i j : Fin (n + 1)) :
    ‖⇑(v i) j‖ ^ 2 * ∏ k ∈ Finset.univ.erase i, (lam i - lam k) =
      ∏ k : Fin n, (lam i - (hA.submatrix j.succAbove).eigenvalues k) :=
  hA.eigenvector_eigenvalue_identity_fin v lam hv i j

/-- Canonical `hA.eigenvectorBasis` / `hA.eigenvalues` specialization of the complex
`Fin (n + 1)` eigenvector-eigenvalue identity. -/
theorem eigenvectorBasis_eigenvalue_identity_complex {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : A.IsHermitian)
    (i j : Fin (n + 1)) :
    ‖⇑(hA.eigenvectorBasis i) j‖ ^ 2 *
        ∏ k ∈ Finset.univ.erase i, (hA.eigenvalues i - hA.eigenvalues k) =
      ∏ k : Fin n, (hA.eigenvalues i - (hA.submatrix j.succAbove).eigenvalues k) :=
  hA.eigenvectorBasis_eigenvalue_identity_fin i j

/-- Descending-order Calogero–Perelomov eigenvalues `λ_i = n + 1 - 2(i + 1)` (`\eqref{eg2}`):
for `0 < n` and `i : Fin n`, `calogeroPerelomovEigvec n (Fin.rev i)` is an eigenvector of
`calogeroPerelomovMat n` with eigenvalue `(n : ℝ) + 1 - 2 * ((i : ℝ) + 1)`. -/
theorem calogeroPerelomovMat_mulVec_eigvec_descending {n : ℕ} (hn : 0 < n) (i : Fin n) :
    calogeroPerelomovMat n *ᵥ ⇑(calogeroPerelomovEigvec n (Fin.rev i)) =
      (((n : ℝ) + 1 - 2 * ((i : ℝ) + 1) : ℝ) : ℂ) •
        ⇑(calogeroPerelomovEigvec n (Fin.rev i)) := by
  have heig : (n : ℝ) + 1 - 2 * ((i : ℝ) + 1) = calogeroPerelomovEigval n (Fin.rev i) := by
    rw [calogeroPerelomovEigval_apply, Fin.val_rev, Nat.cast_sub i.isLt]
    push_cast
    ring
  rw [heig]
  exact calogeroPerelomovMat_mulVec_eigvec hn (Fin.rev i)

private lemma det_offDiagRootMat_std_odd (q : ℕ) (hq : 0 < q) :
    (offDiagRootMat (stdRoot (2 * q + 1)) (2 * q)).det =
      ((-1 : ℂ) ^ q / (2 * q + 1 : ℕ)) * ((q.factorial : ℕ) : ℂ) ^ 2 := by
  let A := calogeroPerelomovMat (2 * q + 1)
  have hA : A.IsHermitian := isHermitian_calogeroPerelomovMat (2 * q + 1)
  let v := calogeroPerelomovBasis (Nat.succ_pos (2 * q))
  let lam := calogeroPerelomovEigval (2 * q + 1)
  have hv : ∀ i : Fin (2 * q + 1), A *ᵥ ⇑(v i) = (lam i : ℂ) • ⇑(v i) := fun i ↦ by
    dsimp [v, lam, A]; rw [calogeroPerelomovBasis_apply]
    exact calogeroPerelomovMat_mulVec_eigvec (Nat.succ_pos (2 * q)) i
  let i₀ : Fin (2 * q + 1) := ⟨q, by omega⟩
  let j₀ : Fin (2 * q + 1) := Fin.last (2 * q)
  have hlam0 : lam i₀ = 0 := by simp only [lam, i₀, calogeroPerelomovEigval_apply]; push_cast; ring
  have hId := eigenvector_eigenvalue_identity_complex hA v lam hv i₀ j₀
  have hLHS_norm : ‖⇑(v i₀) j₀‖ ^ 2 = ((2 * q + 1 : ℕ) : ℝ)⁻¹ := by
    dsimp [v]; rw [calogeroPerelomovBasis_apply]
    exact calogeroPerelomovEigvec_norm_sq (Nat.succ_pos (2 * q)) i₀ j₀
  have hfac_nat : ∏ s : Fin q, ((s.1 + 1 : ℕ) : ℝ) = (q.factorial : ℝ) := by
    exact_mod_cast (show ∏ s : Fin q, (s.1 + 1) = q.factorial by
      rw [Fin.prod_univ_eq_prod_range (fun k ↦ k + 1), ← Nat.factorial_eq_prod_range_add_one])
  have hLHS_prod : ∏ k ∈ Finset.univ.erase i₀, (lam i₀ - lam k) =
      (2 : ℝ) ^ (2 * q) * (-1 : ℝ) ^ q * ((q.factorial : ℕ) : ℝ) ^ 2 := by
    have hbij : ∏ k ∈ Finset.univ.erase i₀, (lam i₀ - lam k) =
        ∏ r : Fin (2 * q), (2 * ((q : ℝ) - (i₀.succAbove r : ℝ))) := by
      refine (Finset.prod_bij (fun r _ ↦ i₀.succAbove r)
        (fun r _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne i₀ r, Finset.mem_univ _⟩)
        (fun _ _ _ _ hab ↦ Fin.succAbove_right_injective hab)
        (fun k hk ↦ let ⟨r, hr⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1
          ⟨r, Finset.mem_univ r, hr⟩) fun r _ ↦ ?_).symm
      rw [hlam0]; dsimp [lam]; rw [calogeroPerelomovEigval_apply]; push_cast; ring
    have hsplit : (∏ r : Fin (2 * q), (2 * ((q : ℝ) - (i₀.succAbove r : ℝ)))) =
        ∏ r : Fin (q + q), (2 * ((q : ℝ) - (i₀.succAbove (r.cast (by omega)) : ℝ))) :=
      Fintype.prod_equiv (finCongr (by omega : 2 * q = q + q))
        (fun r ↦ 2 * ((q : ℝ) - (i₀.succAbove r : ℝ)))
        (fun r ↦ 2 * ((q : ℝ) - (i₀.succAbove (r.cast (by omega)) : ℝ)))
        (fun r ↦ by simp)
    rw [hbij, hsplit, Fin.prod_univ_add]
    have hfac1 : ∏ s : Fin q,
        (2 * ((q : ℝ) - (i₀.succAbove ((Fin.castAdd q s).cast (by omega)) : ℝ))) =
        (2 : ℝ) ^ q * (q.factorial : ℝ) := by
      have hterm1 : ∀ s : Fin q,
          2 * ((q : ℝ) - (i₀.succAbove ((Fin.castAdd q s).cast (by omega)) : ℝ)) =
            2 * ((q - (s.1 + 1) + 1 : ℕ) : ℝ) := fun s ↦ by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by change s.1 < q; exact s.isLt)]
        have hqsub : ((q - (s.1 + 1) + 1 : ℕ) : ℝ) + (s.1 : ℝ) = (q : ℝ) :=
          mod_cast (by omega : q - (s.1 + 1) + 1 + s.1 = q)
        change 2 * ((q : ℝ) - (s.1 : ℝ)) = _; linear_combination -2 * hqsub
      simp_rw [hterm1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [Fintype.prod_equiv Fin.revPerm _ (fun s ↦ ((s.1 + 1 : ℕ) : ℝ))
        (fun s ↦ by simp [Fin.val_rev]), hfac_nat]
    have hfac2 : ∏ s : Fin q,
        (2 * ((q : ℝ) - (i₀.succAbove ((Fin.natAdd q s).cast (by omega)) : ℝ))) =
        (2 : ℝ) ^ q * (-1 : ℝ) ^ q * (q.factorial : ℝ) := by
      have hterm2 : ∀ s : Fin q,
          2 * ((q : ℝ) - (i₀.succAbove ((Fin.natAdd q s).cast (by omega)) : ℝ)) =
            (-(2 : ℝ)) * ((s.1 + 1 : ℕ) : ℝ) := fun s ↦ by
        rw [Fin.succAbove_of_le_castSucc _ _ (by change q ≤ q + s.1; omega)]
        change 2 * ((q : ℝ) - ((q + s.1 + 1 : ℕ) : ℝ)) = _; push_cast; ring
      simp_rw [hterm2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [show (-(2 : ℝ)) ^ q = (2 : ℝ) ^ q * (-1 : ℝ) ^ q by
        rw [← mul_pow, mul_comm (2 : ℝ) (-1), neg_one_mul], hfac_nat]
    rw [hfac1, hfac2, show (2 : ℝ) ^ (2 * q) = (2 : ℝ) ^ q * (2 : ℝ) ^ q by rw [two_mul, pow_add]]
    ring
  have hRHS_real : ∏ k : Fin (2 * q), (lam i₀ - (hA.submatrix j₀.succAbove).eigenvalues k) =
      ∏ k : Fin (2 * q), (hA.submatrix j₀.succAbove).eigenvalues k := by
    rw [Finset.prod_congr rfl (fun k _ ↦ by rw [hlam0, zero_sub]), Finset.prod_neg,
      Finset.card_univ, Fintype.card_fin,
      show (-1 : ℝ) ^ (2 * q) = 1 by rw [pow_mul, neg_one_sq, one_pow], one_mul]
  rw [hLHS_norm, hLHS_prod, hRHS_real] at hId
  have hdetM : (A.submatrix j₀.succAbove j₀.succAbove).det =
      (2 : ℂ) ^ (2 * q) * (offDiagRootMat (stdRoot (2 * q + 1)) (2 * q)).det := by
    rw [show j₀.succAbove = Fin.castLE (Nat.sub_le (2 * q + 1) 1) from by ext r; simp [j₀],
      calogeroPerelomovMat_submatrix_castLE (Nat.succ_pos (2 * q)), Matrix.det_smul,
        Fintype.card_fin]
    rfl
  have hIdC' : ((2 * q + 1 : ℕ) : ℂ)⁻¹ *
        ((2 : ℂ) ^ (2 * q) * (-1 : ℂ) ^ q * ((q.factorial : ℕ) : ℂ) ^ 2) =
      (2 : ℂ) ^ (2 * q) * (offDiagRootMat (stdRoot (2 * q + 1)) (2 * q)).det := by
    rw [← hdetM, (hA.submatrix j₀.succAbove).det_eq_prod_eigenvalues]
    simpa [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_neg, Complex.ofReal_one] using congrArg Complex.ofReal hId
  apply mul_left_cancel₀ (pow_ne_zero (2 * q) (by norm_num : (2 : ℂ) ≠ 0))
  rw [← hIdC']; ring

/-- For odd `n > 1` and any primitive `n`-th root of unity `ζ`, the signed derangement sum
`∑ τ ∈ D(n - 1), sign(τ) * ∏ j, 1 / (1 - ζ ^ (j - τ(j)))` equals
`((-1) ^ ((n - 1) / 2) / n) * (((n - 1) / 2)!) ^ 2`. -/
theorem sun_eq_1_3 {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    ∑ τ ∈ derangementsFinset (n - 1),
        (Equiv.Perm.sign τ : ℂ) * ∏ j : Fin (n - 1), 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) =
      ((-1 : ℂ) ^ ((n - 1) / 2) / n) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2 := by
  have hcoe :=
    sum_derangements_sub_inv_root_eq_of_isPrimitiveRoot hn hζ (fun s : ℤˣ ↦ ((s : ℤ) : ℂ))
  change _ = ∑ τ ∈ derangementsFinset (n - 1),
      (Equiv.Perm.sign τ : ℂ) *
        ∏ j : Fin (n - 1), 1 / (1 - (stdRoot n) ^ ((j : ℤ) - (τ j : ℤ))) at hcoe
  rw [hcoe, ← det_offDiagRootMat_eq_sum]
  obtain ⟨q, hq_eq⟩ := hodd
  rw [show (n - 1) / 2 = q by omega, show n - 1 = 2 * q by omega,
    show stdRoot n = stdRoot (2 * q + 1) by simp [stdRoot, hq_eq],
    det_offDiagRootMat_std_odd q (by omega), hq_eq]

/-- For odd `n > 1` and any primitive `n`-th root of unity `ζ`, the determinant of
`offDiagRootMat ζ (n - 1)` equals `((-1) ^ ((n - 1) / 2) / n) * (((n - 1) / 2)!) ^ 2`. -/
theorem det_offDiagRootMat_odd {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (offDiagRootMat ζ (n - 1)).det =
      ((-1 : ℂ) ^ ((n - 1) / 2) / n) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2 := by
  rw [det_offDiagRootMat_eq_sum]; exact sun_eq_1_3 hn hodd hζ

/-- For odd `n > 1`, the `(n - 1) × (n - 1)` principal minor `M_n` of `calogeroPerelomovMat n`
obtained by deleting the last row and column has determinant
`((-1) ^ ((n - 1) / 2) / n) * ((n - 1)‼) ^ 2` (`main.tex`, line 210). -/
theorem det_calogeroPerelomovMinor_odd {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    ((calogeroPerelomovMat n).submatrix
      (fun r : Fin (n - 1) ↦
        Fin.cast (Nat.succ_pred_eq_of_pos (by omega : 0 < n)) ((Fin.last (n - 1)).succAbove r))
      (fun r : Fin (n - 1) ↦
        Fin.cast (Nat.succ_pred_eq_of_pos (by omega : 0 < n))
          ((Fin.last (n - 1)).succAbove r))).det =
      ((-1 : ℂ) ^ ((n - 1) / 2) / n) * (((n - 1)‼ : ℕ) : ℂ) ^ 2 := by
  have hn0 : 0 < n := by omega
  rw [submatrix_succAboveLast_eq_castLE hn0, calogeroPerelomovMat_submatrix_castLE hn0,
    Matrix.det_smul, Fintype.card_fin,
    det_offDiagRootMat_odd hn hodd (Complex.isPrimitiveRoot_exp n hn0.ne')]
  obtain ⟨q, rfl⟩ := hodd
  rw [show (2 * q + 1 - 1) / 2 = q by omega, show 2 * q + 1 - 1 = 2 * q by omega,
    Nat.doubleFactorial_two_mul q]
  push_cast
  ring

/-- `Matrix.deleteOrderPrincipal` formulation of `det_calogeroPerelomovMinor_odd`: for odd `n > 1`
and `s : Fin 1 ↪o Fin n` deleting the last index `n - 1`, the `(n - 1) × (n - 1)` principal minor
`(calogeroPerelomovMat n).deleteOrderPrincipal s` has determinant
`((-1) ^ ((n - 1) / 2) / n) * ((n - 1)‼) ^ 2`. -/
theorem det_calogeroPerelomovMinor_deleteOrderPrincipal {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    (s : Fin 1 ↪o Fin n) (hs : s ⟨0, Nat.one_pos⟩ = ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) :
    ((calogeroPerelomovMat n).deleteOrderPrincipal s).det =
      ((-1 : ℂ) ^ ((n - 1) / 2) / n) * (((n - 1)‼ : ℕ) : ℂ) ^ 2 := by
  have hn0 : 0 < n := by omega
  have heq : (calogeroPerelomovMat n).deleteOrderPrincipal s =
      (calogeroPerelomovMat n).submatrix
        (fun r : Fin (n - 1) ↦
          Fin.cast (Nat.succ_pred_eq_of_pos hn0) ((Fin.last (n - 1)).succAbove r))
        (fun r : Fin (n - 1) ↦
          Fin.cast (Nat.succ_pred_eq_of_pos hn0) ((Fin.last (n - 1)).succAbove r)) := by
    rw [submatrix_succAboveLast_eq_castLE hn0]
    ext r c
    rw [Matrix.deleteOrderPrincipal_apply, Matrix.deleteOrderEmb_singleton_last hn0 s hs r,
      Matrix.deleteOrderEmb_singleton_last hn0 s hs c]
    rfl
  rw [heq]
  exact det_calogeroPerelomovMinor_odd hn hodd

/-- The `(n - 1) × (n - 1)` diagonal matrix with `i`-th diagonal entry
`1 - ζ ^ (((i : ℕ) + 1 : ℤ) * s)` (indexing `i : Fin (n - 1)` from `0`). -/
noncomputable def liuDiagMat (ζ : ℂ) (n : ℕ) (s : ℤ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ :=
  Matrix.diagonal fun i : Fin (n - 1) ↦ 1 - ζ ^ ((((i : ℕ) + 1 : ℤ)) * s)

/-- Definitional unfolding of `liuDiagMat`. -/
theorem liuDiagMat_def (ζ : ℂ) (n : ℕ) (s : ℤ) :
    liuDiagMat ζ n s =
      Matrix.diagonal fun i : Fin (n - 1) ↦ 1 - ζ ^ ((((i : ℕ) + 1 : ℤ)) * s) := by
  rfl

/-- Diagonal entries of `liuDiagMat ζ n s`. -/
@[simp]
theorem liuDiagMat_apply_self (ζ : ℂ) (n : ℕ) (s : ℤ) (i : Fin (n - 1)) :
    liuDiagMat ζ n s i i = 1 - ζ ^ ((((i : ℕ) + 1 : ℤ)) * s) := by
  simp [liuDiagMat_def]

/-- Off-diagonal entries of `liuDiagMat ζ n s` vanish. -/
@[simp]
theorem liuDiagMat_apply_ne (ζ : ℂ) (n : ℕ) (s : ℤ) {i j : Fin (n - 1)} (hij : i ≠ j) :
    liuDiagMat ζ n s i j = 0 := by
  simp [liuDiagMat_def, hij]

/-- For `0 < n` and any primitive `n`-th root of unity `ζ`, the determinant of
`liuDiagMat ζ n 1` equals `n`. -/
theorem det_liuDiagMat_one {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    (liuDiagMat ζ n 1).det = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [liuDiagMat_def, Matrix.det_diagonal]
  have hpow : ∀ i : Fin m, 1 - ζ ^ ((((i : ℕ) + 1 : ℤ)) * 1) = 1 - ζ ^ (i.1 + 1) := fun i ↦ by
    rw [mul_one, show ((i : ℕ) + 1 : ℤ) = ((i.1 + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  simp_rw [hpow]
  rw [Fin.prod_univ_eq_prod_range (fun k ↦ 1 - ζ ^ (k + 1)), Nat.succ_sub_one,
    hζ.prod_one_sub_pow_eq_order]
  push_cast; rfl

/-- For `1 < n` and any primitive `n`-th root of unity `ζ`, the signed derangement identity for
`offDiagRootMat ζ (n - 1)` is equivalent to `offDiagRootMat ζ (n - 1) * liuDiagMat ζ n 1` having
determinant `(-1) ^ ((n - 1) / 2) * (((n - 1) / 2)!) ^ 2`. -/
theorem sun_eq_1_3_iff_det_offDiagRootMat_mul_liuDiagMat {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (∑ τ ∈ derangementsFinset (n - 1),
        (Equiv.Perm.sign τ : ℂ) * ∏ j : Fin (n - 1), 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) =
      ((-1 : ℂ) ^ ((n - 1) / 2) / n) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2) ↔
    (offDiagRootMat ζ (n - 1) * liuDiagMat ζ n 1).det =
      (-1 : ℂ) ^ ((n - 1) / 2) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← det_offDiagRootMat_eq_sum, Matrix.det_mul, det_liuDiagMat_one (by omega) hζ,
    div_mul_eq_mul_div, eq_div_iff hnC]

/-- For odd `n > 1` and any primitive `n`-th root of unity `ζ`, the product
`offDiagRootMat ζ (n - 1) * liuDiagMat ζ n 1` has determinant
`(-1) ^ ((n - 1) / 2) * (((n - 1) / 2)!) ^ 2`. -/
theorem det_offDiagRootMat_mul_liuDiagMat_one {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (offDiagRootMat ζ (n - 1) * liuDiagMat ζ n 1).det =
      (-1 : ℂ) ^ ((n - 1) / 2) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2 :=
  (sun_eq_1_3_iff_det_offDiagRootMat_mul_liuDiagMat hn hζ).mp (sun_eq_1_3 hn hodd hζ)

/-- For odd `n > 1`, multiplying the leading `(n - 1) × (n - 1)` principal submatrix of
`calogeroPerelomovMat n` (obtained by deleting the last row and column) by
`liuDiagMat (exp (2πi / n)) n 1` gives determinant
`2 ^ (n - 1) * (-1) ^ ((n - 1) / 2) * (((n - 1) / 2)!) ^ 2`, carrying the extra factor
`2 ^ (n - 1)` relative to `offDiagRootMat`. -/
theorem det_calogeroPerelomovMinor_mul_liuDiagMat_one {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    ((calogeroPerelomovMat n).submatrix (Fin.castLE (Nat.sub_le n 1))
        (Fin.castLE (Nat.sub_le n 1)) *
      liuDiagMat (Complex.exp (2 * Real.pi * Complex.I / n)) n 1).det =
    (2 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ ((n - 1) / 2) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2 := by
  have hn0 : 0 < n := by omega
  rw [calogeroPerelomovMat_submatrix_castLE hn0, Matrix.smul_mul, Matrix.det_smul,
    Fintype.card_fin, show Complex.exp (2 * Real.pi * Complex.I / n) = stdRoot n from rfl,
    det_offDiagRootMat_mul_liuDiagMat_one hn hodd (stdRoot_isPrimitiveRoot hn0)]
  ring

/-- At `n = 3` and `ζ = exp (2πi / 3)` (inhabiting all standing hypotheses `1 < 3`, `Odd 3`,
`IsPrimitiveRoot ζ 3`), the product of the deleted last-row-and-column minor of
`calogeroPerelomovMat 3` with `liuDiagMat ζ 3 1` has determinant `-4`, differing by the factor
`2 ^ 2 = 4` from `-1 = (-1) ^ ((3 - 1) / 2) * (((3 - 1) / 2)!) ^ 2`. -/
theorem liu_eq_2_3_minor_counterexample_fin3 :
    1 < 3 ∧ Odd 3 ∧ IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 ∧
    ((calogeroPerelomovMat 3).submatrix (Fin.castLE (Nat.sub_le 3 1))
        (Fin.castLE (Nat.sub_le 3 1)) *
      liuDiagMat (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 1).det = -(4 : ℂ) ∧
    ((calogeroPerelomovMat 3).submatrix (Fin.castLE (Nat.sub_le 3 1))
        (Fin.castLE (Nat.sub_le 3 1)) *
      liuDiagMat (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 1).det ≠
      (-1 : ℂ) ^ ((3 - 1) / 2) * ((((3 - 1) / 2).factorial : ℕ) : ℂ) ^ 2 := by
  have h13 : 1 < 3 := by decide
  have hodd : Odd 3 := ⟨1, rfl⟩
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 :=
    stdRoot_isPrimitiveRoot (by decide : 0 < 3)
  have hdet : ((calogeroPerelomovMat 3).submatrix (Fin.castLE (Nat.sub_le 3 1))
      (Fin.castLE (Nat.sub_le 3 1)) *
      liuDiagMat (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 1).det = -(4 : ℂ) := by
    have h1 := det_calogeroPerelomovMinor_mul_liuDiagMat_one (n := 3) h13 hodd
    norm_num at h1 ⊢; exact h1
  exact ⟨h13, hodd, hprim, hdet, by rw [hdet]; norm_num⟩

/-- Disproof of the literal `M_n B_1` identity `\eqref{liu}` (`main.tex:224-232` of
`arXiv:2206.02592v1`) when `M_n` is the `(n - 1) × (n - 1)` last-row-and-column principal minor
of `calogeroPerelomovMat n` defined at `main.tex:188`: under all standing hypotheses (`1 < n`,
`Odd n`, `IsPrimitiveRoot ζ n`), `det (M_n * B_1)` differs from
`(-1) ^ ((n - 1) / 2) * (((n - 1) / 2)!) ^ 2` by the factor `2 ^ (n - 1)`, witnessed at `n = 3`
and `ζ = exp (2πi / 3)` (`-4 ≠ -1`). -/
theorem not_liu_eq_2_3_for_calogeroPerelomovMinor :
    ¬ (∀ {n : ℕ} (hn : 1 < n), Odd n → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ n →
      ((calogeroPerelomovMat n).submatrix
          (fun r : Fin (n - 1) ↦
            Fin.cast (Nat.succ_pred_eq_of_pos (by omega : 0 < n))
              ((Fin.last (n - 1)).succAbove r))
          (fun r : Fin (n - 1) ↦
            Fin.cast (Nat.succ_pred_eq_of_pos (by omega : 0 < n))
              ((Fin.last (n - 1)).succAbove r)) *
        liuDiagMat ζ n 1).det =
        (-1 : ℂ) ^ ((n - 1) / 2) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2) := by
  intro h
  obtain ⟨h13, hodd, hprim, _, hneq⟩ := liu_eq_2_3_minor_counterexample_fin3
  have h3 := h (n := 3) h13 hodd hprim
  rw [submatrix_succAboveLast_eq_castLE (by omega : 0 < 3)] at h3
  exact hneq h3

/-- Disproof of the literal `M_n B_1` identity `\eqref{liu}` at the standard root
`ζ = exp (2πi / n)` (`main.tex:224-232` of `arXiv:2206.02592v1`) when `M_n` is the
`(n - 1) × (n - 1)` last-row-and-column principal minor of `calogeroPerelomovMat n`. -/
theorem not_liu_eq_2_3_for_calogeroPerelomovMinor_stdRoot :
    ¬ (∀ {n : ℕ} (hn : 1 < n), Odd n →
      ((calogeroPerelomovMat n).submatrix
          (fun r : Fin (n - 1) ↦
            Fin.cast (Nat.succ_pred_eq_of_pos (by omega : 0 < n))
              ((Fin.last (n - 1)).succAbove r))
          (fun r : Fin (n - 1) ↦
            Fin.cast (Nat.succ_pred_eq_of_pos (by omega : 0 < n))
              ((Fin.last (n - 1)).succAbove r)) *
        liuDiagMat (Complex.exp (2 * Real.pi * Complex.I / n)) n 1).det =
        (-1 : ℂ) ^ ((n - 1) / 2) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2) := by
  intro h
  obtain ⟨h13, hodd, _, _, hneq⟩ := liu_eq_2_3_minor_counterexample_fin3
  have h3 := h (n := 3) h13 hodd
  rw [submatrix_succAboveLast_eq_castLE (by omega : 0 < 3)] at h3
  exact hneq h3

/-- Disproof of the literal `M_n B_1` identity `\eqref{liu}` (`main.tex:224-232` of
`arXiv:2206.02592v1`) expressed via `Matrix.deleteOrderPrincipal`: under all standing hypotheses
(`1 < n`, `Odd n`, `IsPrimitiveRoot ζ n`, and `s : Fin 1 ↪o Fin n` deleting `n - 1`),
`det ((calogeroPerelomovMat n).deleteOrderPrincipal s * liuDiagMat ζ n 1)` does not identically
equal `(-1) ^ ((n - 1) / 2) * (((n - 1) / 2)!) ^ 2`. -/
theorem not_liu_eq_2_3_for_deleteOrderPrincipal :
    ¬ (∀ {n : ℕ} (hn : 1 < n), Odd n → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ n →
      ∀ (s : Fin 1 ↪o Fin n), s ⟨0, Nat.one_pos⟩ = ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ →
      ((calogeroPerelomovMat n).deleteOrderPrincipal s * liuDiagMat ζ n 1).det =
        (-1 : ℂ) ^ ((n - 1) / 2) * ((((n - 1) / 2).factorial : ℕ) : ℂ) ^ 2) := by
  intro h
  obtain ⟨h13, hodd, hprim, _, hneq⟩ := liu_eq_2_3_minor_counterexample_fin3
  let s : Fin 1 ↪o Fin 3 :=
    ⟨⟨fun _ ↦ ⟨2, by decide⟩, fun a b _ ↦ Subsingleton.elim a b⟩,
      fun {a b} ↦ by simp [Subsingleton.elim a b]⟩
  have h3 := h (n := 3) h13 hodd hprim s rfl
  have hsub : (calogeroPerelomovMat 3).deleteOrderPrincipal s =
      (calogeroPerelomovMat 3).submatrix (Fin.castLE (Nat.sub_le 3 1))
        (Fin.castLE (Nat.sub_le 3 1)) := by
    ext r c
    rw [Matrix.deleteOrderPrincipal_apply,
      Matrix.deleteOrderEmb_singleton_last (by decide : 0 < 3) s rfl r,
      Matrix.deleteOrderEmb_singleton_last (by decide : 0 < 3) s rfl c]
    rfl
  rw [hsub] at h3
  exact hneq h3

/-- Evaluating the monic characteristic polynomial of the `j`-deleted principal minor of
`calogeroPerelomovMat n` (`0 < n`) at the `i`-th ascending eigenvalue
`calogeroPerelomovEigval n i = 2(i + 1) - n - 1` gives
`(2 ^ (n - 1) / n) * ∏ k ∈ Finset.univ.erase i, ((i : ℝ) - (k : ℝ))`. -/
theorem remark_eq_2_4_repaired {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    ∏ k : {k : Fin n // k ≠ j},
        (calogeroPerelomovEigval n i -
          ((isHermitian_calogeroPerelomovMat n).submatrix Subtype.val).eigenvalues k) =
      (2 ^ (n - 1) : ℝ) / n * ∏ k ∈ Finset.univ.erase i, ((i : ℝ) - (k : ℝ)) := by
  let hA := isHermitian_calogeroPerelomovMat n
  let v := calogeroPerelomovBasis hn
  let lam := calogeroPerelomovEigval n
  have hv : ∀ r : Fin n, calogeroPerelomovMat n *ᵥ ⇑(v r) = (lam r : ℂ) • ⇑(v r) := fun r ↦ by
    dsimp [v, lam]; rw [calogeroPerelomovBasis_apply]
    exact calogeroPerelomovMat_mulVec_eigvec hn r
  have hId := hA.eigenvector_eigenvalue_identity v lam hv i j
  have hnorm : ‖⇑(v i) j‖ ^ 2 = (n : ℝ)⁻¹ := by
    dsimp [v]; rw [calogeroPerelomovBasis_apply]; exact calogeroPerelomovEigvec_norm_sq hn i j
  have hprod : ∏ k ∈ Finset.univ.erase i, (lam i - lam k) =
      (2 ^ (n - 1) : ℝ) * ∏ k ∈ Finset.univ.erase i, ((i : ℝ) - (k : ℝ)) := by
    have hdiff : ∀ k : Fin n, lam i - lam k = 2 * ((i : ℝ) - (k : ℝ)) := fun k ↦ by
      simp only [lam, calogeroPerelomovEigval_apply]; ring
    simp_rw [hdiff, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [← hId, hnorm, hprod]; ring

/-- Evaluating the monic characteristic polynomial of the `j`-deleted principal minor of
`calogeroPerelomovMat n` (`0 < n`) at the `i`-th descending eigenvalue
`n + 1 - 2(i + 1) = calogeroPerelomovEigval n (Fin.rev i)` gives
`(2 ^ (n - 1) / n) * ∏ k ∈ Finset.univ.erase i, ((k : ℝ) - (i : ℝ))`. -/
theorem remark_eq_2_4_descending_repaired {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    ∏ k : {k : Fin n // k ≠ j},
        ((n : ℝ) + 1 - 2 * ((i : ℝ) + 1) -
          ((isHermitian_calogeroPerelomovMat n).submatrix Subtype.val).eigenvalues k) =
      (2 ^ (n - 1) : ℝ) / n * ∏ k ∈ Finset.univ.erase i, ((k : ℝ) - (i : ℝ)) := by
  have heig : (n : ℝ) + 1 - 2 * ((i : ℝ) + 1) = calogeroPerelomovEigval n (Fin.rev i) := by
    rw [calogeroPerelomovEigval_apply, Fin.val_rev, Nat.cast_sub i.isLt]; push_cast; ring
  simp_rw [heig]
  rw [remark_eq_2_4_repaired hn (Fin.rev i) j]
  congr 1
  refine Finset.prod_nbij' Fin.rev Fin.rev
    (fun k hk ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (by rw [← h, Fin.rev_rev]), Finset.mem_univ _⟩)
    (fun k hk ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.rev_injective h), Finset.mem_univ _⟩)
    (fun k _ ↦ Fin.rev_rev k) (fun k _ ↦ Fin.rev_rev k) fun k _ ↦ ?_
  simp only [Fin.val_rev, Nat.succ_eq_add_one, Nat.cast_sub i.isLt, Nat.cast_sub k.isLt,
    Nat.cast_add, Nat.cast_one]
  ring

/-- At `n = 3` and `i = 1, j = 2` (corresponding to the middle eigenvalue `0`), evaluating the
monic characteristic polynomial of the `j`-deleted principal minor of `calogeroPerelomovMat 3`
yields `-4 / 3`, which differs from `(1 / (2 * 3)) * ((1 - 2) * (3 - 2)) = -1 / 6`. -/
theorem remark_eq_2_4_counterexample_fin3 :
    let i : Fin 3 := ⟨1, by decide⟩
    let j : Fin 3 := ⟨2, by decide⟩
    (∏ k : {k : Fin 3 // k ≠ j},
        (calogeroPerelomovEigval 3 i -
          ((isHermitian_calogeroPerelomovMat 3).submatrix Subtype.val).eigenvalues k)) =
      -(4 : ℝ) / 3 ∧
    (1 / (2 * (3 : ℝ)) * (((1 : ℝ) - 2) * ((3 : ℝ) - 2))) ≠
      ∏ k : {k : Fin 3 // k ≠ j},
        (calogeroPerelomovEigval 3 i -
          ((isHermitian_calogeroPerelomovMat 3).submatrix Subtype.val).eigenvalues k) := by
  intro i j
  have hprod : ∏ k ∈ Finset.univ.erase i, ((i : ℝ) - (k : ℝ)) = -1 := by
    rw [show Finset.univ.erase i = ({0, 2} : Finset (Fin 3)) by decide,
      Finset.prod_pair (by decide)]
    norm_num [i]
  have hval : (∏ k : {k : Fin 3 // k ≠ j}, (calogeroPerelomovEigval 3 i -
      ((isHermitian_calogeroPerelomovMat 3).submatrix Subtype.val).eigenvalues k)) =
      -(4 : ℝ) / 3 := by
    rw [remark_eq_2_4_repaired (by decide : 0 < 3) i j, hprod]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Disproof of the literal prefactor `1 / (2n)` in `\eqref{eq2.4}` (`main.tex:235-236` of
`arXiv:2206.02592v1`): under all standing hypotheses (`0 < n`, `i j : Fin n`), the descending
eigenvalue evaluation `∏ k, (n + 1 - 2(i + 1) - λ_k(M_j))` does not identically equal
`(1 / (2n)) * ∏ k ≠ i, (k - i)`, witnessed at `n = 3`, `i = 1`, `j = 2` (`-4 / 3 ≠ -1 / 6`). -/
theorem not_remark_eq_2_4_literal :
    ¬ (∀ {n : ℕ}, 0 < n → ∀ (i j : Fin n),
      ∏ k : {k : Fin n // k ≠ j},
          ((n : ℝ) + 1 - 2 * ((i : ℝ) + 1) -
            ((isHermitian_calogeroPerelomovMat n).submatrix Subtype.val).eigenvalues k) =
        (1 / (2 * (n : ℝ))) * ∏ k ∈ Finset.univ.erase i, ((k : ℝ) - (i : ℝ))) := by
  intro h
  let i : Fin 3 := ⟨1, by decide⟩
  let j : Fin 3 := ⟨2, by decide⟩
  have h3 := h (by decide : 0 < 3) i j
  have heig : ((3 : ℕ) : ℝ) + 1 - 2 * ((i : ℝ) + 1) = calogeroPerelomovEigval 3 i := by
    rw [calogeroPerelomovEigval_apply]; norm_num [i]
  have hprod : ∏ k ∈ Finset.univ.erase i, ((k : ℝ) - (i : ℝ)) =
      (((1 : ℝ) - 2) * ((3 : ℝ) - 2)) := by
    rw [show Finset.univ.erase i = ({0, 2} : Finset (Fin 3)) by decide,
      Finset.prod_pair (by decide)]
    norm_num [i]
  simp_rw [heig] at h3
  rw [hprod] at h3
  exact remark_eq_2_4_counterexample_fin3.2 h3.symm

/-- Disproof of the literal prefactor `1 / (2n)` in `\eqref{eq2.4}` (`main.tex:235-236` of
`arXiv:2206.02592v1`) even under the standing hypotheses `1 < n` and `Odd n`. -/
theorem not_remark_eq_2_4_literal_of_one_lt_odd :
    ¬ (∀ {n : ℕ}, 1 < n → Odd n → ∀ (i j : Fin n),
      ∏ k : {k : Fin n // k ≠ j},
          ((n : ℝ) + 1 - 2 * ((i : ℝ) + 1) -
            ((isHermitian_calogeroPerelomovMat n).submatrix Subtype.val).eigenvalues k) =
        (1 / (2 * (n : ℝ))) * ∏ k ∈ Finset.univ.erase i, ((k : ℝ) - (i : ℝ))) := by
  intro h
  let i : Fin 3 := ⟨1, by decide⟩
  let j : Fin 3 := ⟨2, by decide⟩
  have h3 := h (by decide : 1 < 3) ⟨1, rfl⟩ i j
  have heig : ((3 : ℕ) : ℝ) + 1 - 2 * ((i : ℝ) + 1) = calogeroPerelomovEigval 3 i := by
    rw [calogeroPerelomovEigval_apply]; norm_num [i]
  have hprod : ∏ k ∈ Finset.univ.erase i, ((k : ℝ) - (i : ℝ)) =
      (((1 : ℝ) - 2) * ((3 : ℝ) - 2)) := by
    rw [show Finset.univ.erase i = ({0, 2} : Finset (Fin 3)) by decide,
      Finset.prod_pair (by decide)]
    norm_num [i]
  simp_rw [heig] at h3
  rw [hprod] at h3
  exact remark_eq_2_4_counterexample_fin3.2 h3.symm

/-- `Fin n` (`j.succAbove`) eigenvalue-indexing disproof of the literal prefactor `1 / (2n)` in
`\eqref{eq2.4}` (`main.tex:235-236` of `arXiv:2206.02592v1`). -/
theorem not_remark_eq_2_4_literal_fin :
    ¬ (∀ {n : ℕ} (i j : Fin (n + 1)),
      ∏ k : Fin n,
          (((n + 1 : ℕ) : ℝ) + 1 - 2 * ((i : ℝ) + 1) -
            ((isHermitian_calogeroPerelomovMat (n + 1)).submatrix j.succAbove).eigenvalues k) =
        (1 / (2 * ((n + 1 : ℕ) : ℝ))) * ∏ k ∈ Finset.univ.erase i, ((k : ℝ) - (i : ℝ))) := by
  intro h
  let i : Fin 3 := ⟨1, by decide⟩
  let j : Fin 3 := ⟨2, by decide⟩
  have h3 := h (n := 2) i j
  have heig : ((2 + 1 : ℕ) : ℝ) + 1 - 2 * ((i : ℝ) + 1) = calogeroPerelomovEigval 3 i := by
    rw [calogeroPerelomovEigval_apply]; norm_num [i]
  have hprod : ∏ k ∈ Finset.univ.erase i, ((k : ℝ) - (i : ℝ)) = -1 := by
    rw [show Finset.univ.erase i = ({0, 2} : Finset (Fin 3)) by decide,
      Finset.prod_pair (by decide)]
    norm_num [i]
  have hId := eigenvector_eigenvalue_identity_complex (isHermitian_calogeroPerelomovMat 3)
    (calogeroPerelomovBasis (Nat.succ_pos 2)) (calogeroPerelomovEigval 3)
    (fun r ↦ by
      rw [calogeroPerelomovBasis_apply]
      exact calogeroPerelomovMat_mulVec_eigvec (Nat.succ_pos 2) r) i j
  have hnorm : ‖⇑(calogeroPerelomovBasis (Nat.succ_pos 2) i) j‖ ^ 2 = (3 : ℝ)⁻¹ := by
    rw [calogeroPerelomovBasis_apply]
    exact calogeroPerelomovEigvec_norm_sq (Nat.succ_pos 2) i j
  have hLHS : ∏ k ∈ Finset.univ.erase i,
      (calogeroPerelomovEigval 3 i - calogeroPerelomovEigval 3 k) = -4 := by
    have hdiff : ∀ k : Fin 3,
        calogeroPerelomovEigval 3 i - calogeroPerelomovEigval 3 k = 2 * ((i : ℝ) - (k : ℝ)) :=
      fun k ↦ by simp only [calogeroPerelomovEigval_apply]; ring
    simp_rw [hdiff, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hprod' : ∏ k ∈ Finset.univ.erase i, ((i : ℝ) - (k : ℝ)) = -1 := by
      rw [show Finset.univ.erase i = ({0, 2} : Finset (Fin 3)) by decide,
        Finset.prod_pair (by decide)]
      norm_num [i]
    rw [hprod']; norm_num
  rw [hnorm, hLHS] at hId
  simp_rw [heig] at h3
  rw [hprod] at h3
  linarith

private lemma calogeroPerelomov_minor_charpoly_deg_lt {n : ℕ} (hn : 0 < n) (j : Fin n) :
    (∏ k : {k : Fin n // k ≠ j},
        (Polynomial.X -
          Polynomial.C
            (((isHermitian_calogeroPerelomovMat n).submatrix
              Subtype.val).eigenvalues k))).degree <
      ((Finset.univ : Finset (Fin n)).card : WithBot ℕ) := by
  let p : Polynomial ℝ := ∏ k : {k : Fin n // k ≠ j},
    (Polynomial.X -
      Polynomial.C (((isHermitian_calogeroPerelomovMat n).submatrix Subtype.val).eigenvalues k))
  have hmonic : p.Monic := Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _
  change p.degree < _
  rw [Polynomial.degree_eq_natDegree hmonic.ne_zero,
    Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
    Fintype.card_subtype_compl, Fintype.card_fin, smul_eq_mul, mul_one]
  exact Nat.cast_lt.mpr (Nat.sub_lt hn Nat.one_pos)

/-- For `0 < n` and `j : Fin n`, the real monic characteristic polynomial
`f(X) = ∏ k, (X - λ_k(M_j))` of the `j`-deleted principal minor `M_j` of `calogeroPerelomovMat n`
has degree `n - 1 < n` and is uniquely determined by Lagrange interpolation at the `n` distinct
eigenvalues `calogeroPerelomovEigval n i` (`i : Fin n`). -/
theorem calogeroPerelomov_minor_charpoly_lagrange {n : ℕ} (hn : 0 < n) (j : Fin n) :
    (∏ k : {k : Fin n // k ≠ j},
        (Polynomial.X -
          Polynomial.C
            (((isHermitian_calogeroPerelomovMat n).submatrix Subtype.val).eigenvalues k))) =
      Lagrange.interpolate Finset.univ (calogeroPerelomovEigval n)
        (fun i ↦ (2 ^ (n - 1) : ℝ) / n * ∏ k ∈ Finset.univ.erase i, ((i : ℝ) - (k : ℝ))) := by
  have hinj : Set.InjOn (calogeroPerelomovEigval n) (Finset.univ : Finset (Fin n)) := by
    intro i₁ _ i₂ _ h
    simp only [calogeroPerelomovEigval_apply] at h
    exact Fin.ext (Nat.cast_injective (by linarith : (i₁ : ℝ) = (i₂ : ℝ)))
  rw [Lagrange.eq_interpolate hinj (calogeroPerelomov_minor_charpoly_deg_lt hn j)]
  refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun i _ ↦ ?_
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact remark_eq_2_4_repaired hn i j

/-- Descending-node Lagrange interpolation determination of the monic characteristic
polynomial `f(X) = ∏ k, (X - λ_k(M_j))` at `λ_i(A) = n + 1 - 2(i + 1)` (`\eqref{eq2.4}`). -/
theorem calogeroPerelomov_minor_charpoly_lagrange_descending {n : ℕ} (hn : 0 < n)
    (j : Fin n) :
    (∏ k : {k : Fin n // k ≠ j},
        (Polynomial.X -
          Polynomial.C
            (((isHermitian_calogeroPerelomovMat n).submatrix
              Subtype.val).eigenvalues k))) =
      Lagrange.interpolate Finset.univ
        (fun i : Fin n ↦ (n : ℝ) + 1 - 2 * ((i : ℝ) + 1))
        (fun i : Fin n ↦
          (2 ^ (n - 1) : ℝ) / n * ∏ k ∈ Finset.univ.erase i, ((k : ℝ) - (i : ℝ))) := by
  have hinj : Set.InjOn (fun i : Fin n ↦ (n : ℝ) + 1 - 2 * ((i : ℝ) + 1))
      (Finset.univ : Finset (Fin n)) := fun i₁ _ i₂ _ h ↦
    Fin.ext (Nat.cast_injective (by linarith : (i₁ : ℝ) = (i₂ : ℝ)))
  rw [Lagrange.eq_interpolate hinj (calogeroPerelomov_minor_charpoly_deg_lt hn j)]
  refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun i _ ↦ ?_
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact remark_eq_2_4_descending_repaired hn i j

/-- Joint non-vacuity witness for all standing Section 2 hypotheses: at `n = 3`,
`ζ = exp (2πi / 3)`, `i = 1`, `j = 2`, one has `1 < n`, `Odd n`, `IsPrimitiveRoot ζ n`,
`(calogeroPerelomovMat n).IsHermitian`, `calogeroPerelomovEigval n i = 0`, and non-vanishing
off-diagonal minor determinant `det = -4 / 3 ≠ 0`. -/
theorem section2_standing_nonvacuity :
    ∃ (n : ℕ) (hn : 1 < n) (ζ : ℂ) (i j : Fin n),
      Odd n ∧ IsPrimitiveRoot ζ n ∧ (calogeroPerelomovMat n).IsHermitian ∧
        calogeroPerelomovEigval n i = 0 ∧
        (∏ k : {k : Fin n // k ≠ j},
          (calogeroPerelomovEigval n i -
            ((isHermitian_calogeroPerelomovMat n).submatrix Subtype.val).eigenvalues k)) =
          -(4 : ℝ) / 3 ∧
        ((calogeroPerelomovMat n).submatrix
          (fun r : Fin (n - 1) ↦
            Fin.cast (Nat.succ_pred_eq_of_pos (Nat.zero_lt_of_lt hn))
              ((Fin.last (n - 1)).succAbove r))
          (fun r : Fin (n - 1) ↦
            Fin.cast (Nat.succ_pred_eq_of_pos (Nat.zero_lt_of_lt hn))
              ((Fin.last (n - 1)).succAbove r))).det = -(4 : ℂ) / 3 := by
  refine ⟨3, by decide, Complex.exp (2 * Real.pi * Complex.I / 3), ⟨1, by decide⟩, ⟨2, by decide⟩,
    ⟨1, rfl⟩, stdRoot_isPrimitiveRoot (by decide : 0 < 3),
    isHermitian_calogeroPerelomovMat 3, ?_, remark_eq_2_4_counterexample_fin3.1, ?_⟩
  · simp only [calogeroPerelomovEigval_apply]; norm_num
  · have hdet := det_calogeroPerelomovMinor_odd (n := 3) (by decide) ⟨1, rfl⟩
    rw [submatrix_succAboveLast_eq_castLE (by decide : 0 < 3)] at hdet
    rw [submatrix_succAboveLast_eq_castLE (Nat.zero_lt_of_lt (by decide : 1 < 3))]
    norm_num [Nat.doubleFactorial] at hdet
    linear_combination hdet

end Papers.arxiv_2206_02592
