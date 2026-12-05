module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Liu, "Generalization and Alternative
   Proof of Two Identities Posed by Sun", arXiv:2206.05021 (v3),
   https://arxiv.org/abs/2206.05021v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Minor

import PaperLib.LinearAlgebra.Matrix.CofactorMinor
import PaperLib.LinearAlgebra.Matrix.EigenvectorEigenvalue
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.NormalOperator
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Principal Minors and the Eigenvector-Eigenvalue Identity

This module formalizes the principal minor cofactor identity and the eigenvector-eigenvalue
identity for normal matrices used in Section 2 of Keqin Liu's note (`arXiv:2206.05021v3`).

## Main declarations

- `Papers.arxiv_2206_05021.principalMinor`: $(n-1) \times (n-1)$ principal minor obtained by
  deleting row $j$ and column $j$.
- `Papers.arxiv_2206_05021.det_principalMinor_eq_tauCeti`: the determinant of `principalMinor M j`
  equals `TauCeti`'s scalar principal minor `Matrix.principalMinor M (Finset.univ.erase j)`.
- `Papers.arxiv_2206_05021.adjugate_apply_self_eq_det_principalMinor`: the $(j, j)$-entry of
  the adjugate matrix equals the determinant of `principalMinor M j`.
- `Papers.arxiv_2206_05021.adjugate_conj_unitary`: adjugate commutes with unitary conjugation.
- `Papers.arxiv_2206_05021.isStarNormal_of_unitary_diagonal`: every unitarily diagonalizable
  matrix $U \mathrm{diag}(\lambda) U^*$ is normal ($M M^* = M^* M$).
- `Papers.arxiv_2206_05021.isStarNormal_of_orthonormal_eigenvectors`: every complex matrix
  possessing an orthonormal basis of eigenvectors is normal ($M M^* = M^* M$).
- `Papers.arxiv_2206_05021.eigenvector_eigenvalue_identity`: the eigenvector-eigenvalue identity
  for normal matrices (`\label{EigenIdentity}`, unitary eigenmatrix form).
- `Papers.arxiv_2206_05021.eigenvector_eigenvalue_identity_of_orthonormalBasis`: canonical
  `OrthonormalBasis` form of the eigenvector-eigenvalue identity for normal matrices
  (`\label{EigenIdentity}`, Equation `\eqref{eqn:EigenEqual}`).
- `Papers.arxiv_2206_05021.eigenvector_eigenvalue_identity_of_isStarNormal`: general normal-matrix
  form of the eigenvector-eigenvalue identity (`\label{EigenIdentity}`, `\eqref{eqn:EigenEqual}`),
  requiring only $M M^* = M^* M$, a factored characteristic polynomial, and a single unit
  eigenvector.
- `Papers.arxiv_2206_05021.eigenvector_eigenvalue_identity_witness`: unconditional
  non-degenerate joint-hypothesis witness for `eigenvector_eigenvalue_identity`.
- `Papers.arxiv_2206_05021.eigenvector_eigenvalue_identity_of_orthonormalBasis_witness`:
  unconditional non-degenerate joint-hypothesis witness for
  `eigenvector_eigenvalue_identity_of_orthonormalBasis`.
- `Papers.arxiv_2206_05021.eigenvector_eigenvalue_identity_of_isStarNormal_witness`: unconditional
  non-degenerate joint-hypothesis witness for `eigenvector_eigenvalue_identity_of_isStarNormal`.

## Source correspondence

- `main.tex` Section 2, Theorem `\label{EigenIdentity}`, Equation `\eqref{eqn:EigenEqual}`
  (`arXiv:2206.05021v3`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_05021

open scoped Matrix

section PrincipalMinors

/-- The $m \times m$ principal minor $M_j$ obtained from an $(m + 1) \times (m + 1)$ matrix $M$
by deleting row $j$ and column $j$. -/
@[expose]
def principalMinor {R : Type*} {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (j : Fin (m + 1)) :
    Matrix (Fin m) (Fin m) R :=
  M.submatrix j.succAbove j.succAbove

@[simp]
theorem principalMinor_apply {R : Type*} {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (j : Fin (m + 1)) (a b : Fin m) :
    principalMinor M j a b = M (j.succAbove a) (j.succAbove b) :=
  rfl

/-- The determinant of the $(j, j)$-principal minor `principalMinor M j` equals `TauCeti`'s
scalar principal minor `Matrix.principalMinor M (Finset.univ.erase j)`. -/
theorem det_principalMinor_eq_tauCeti {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (j : Fin (m + 1)) :
    (principalMinor M j).det = Matrix.principalMinor M (Finset.univ.erase j) := by
  let s : Finset (Fin (m + 1)) := Finset.univ.erase j
  let f : Fin m → s := fun k ↦
    ⟨j.succAbove k, Finset.mem_erase.mpr ⟨Fin.succAbove_ne j k, Finset.mem_univ _⟩⟩
  have hf_inj : Function.Injective f := fun a b hab ↦
    Fin.succAbove_right_injective (congrArg Subtype.val hab)
  have hcard : Fintype.card (Fin m) = Fintype.card s := by
    simp [s]
  let e : Fin m ≃ s :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩)
  have hsub : principalMinor M j =
      (M.submatrix (Subtype.val : s → Fin (m + 1)) Subtype.val).submatrix e e := by
    ext a b
    rfl
  rw [Matrix.principalMinor_def, hsub, Matrix.det_submatrix_equiv_self]

/-- The diagonal entry `(M.adjugate) j j` equals the determinant of the $(j, j)$-principal
minor `principalMinor M j`. -/
theorem adjugate_apply_self_eq_det_principalMinor {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (j : Fin (m + 1)) :
    M.adjugate j j = (principalMinor M j).det := by
  rw [← Matrix.cofactor_apply, Matrix.cofactor_eq_sign_mul_minor_det]
  have hsign : (-1 : R) ^ ((j : ℕ) + (j : ℕ)) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hsign, one_mul]
  rfl

/-- Adjugate commutes with unitary conjugation:
`(U * D * star U).adjugate = U * D.adjugate * star U`. -/
theorem adjugate_conj_unitary {m : ℕ} (U : Matrix.unitaryGroup (Fin (m + 1)) ℂ)
    (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    (U.val * D * star U.val).adjugate = U.val * D.adjugate * star U.val :=
  Matrix.adjugate_conj_of_mul_eq_one U.val (star U.val) D (by simp) (by simp)

/-- The $(j, j)$-adjugate entry of a unitary conjugate `U * diagonal d * star U` is the
weighted sum of deleted products $\sum_r |U_{jr}|^2 \prod_{k \neq r} d_k$. -/
theorem adjugate_conj_unitary_diagonal_apply_self {m : ℕ}
    (U : Matrix.unitaryGroup (Fin (m + 1)) ℂ) (d : Fin (m + 1) → ℂ) (j : Fin (m + 1)) :
    (U.val * Matrix.diagonal d * star U.val).adjugate j j =
      ∑ r : Fin (m + 1), (Complex.normSq (U.val j r) : ℂ) * ∏ k : Fin m, d (r.succAbove k) := by
  rw [adjugate_conj_unitary]
  have hadj_diag : ∀ r l : Fin (m + 1),
      (Matrix.diagonal d).adjugate r l =
        if r = l then ∏ k : Fin m, d (r.succAbove k) else 0 := by
    intro r l
    split_ifs with hrl
    · subst hrl
      rw [adjugate_apply_self_eq_det_principalMinor]
      have hsub : principalMinor (Matrix.diagonal d) r = Matrix.diagonal (d ∘ r.succAbove) := by
        ext a b
        simp [principalMinor, Matrix.diagonal_apply, Fin.succAbove_inj]
      rw [hsub, Matrix.det_diagonal]
      rfl
    · rw [Matrix.adjugate_apply]
      refine Matrix.det_eq_zero_of_column_eq_zero l ?_
      intro a
      by_cases hal : a = l
      · subst hal
        simp [Matrix.updateRow_self, Pi.single_eq_of_ne (Ne.symm hrl)]
      · simp [hal]
  simp only [Matrix.mul_apply, Matrix.star_apply, hadj_diag, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hnorm : U.val j r * star (U.val j r) = (Complex.normSq (U.val j r) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  calc
    U.val j r * (∏ k : Fin m, d (r.succAbove k)) * star (U.val j r) =
        (U.val j r * star (U.val j r)) * ∏ k : Fin m, d (r.succAbove k) := by ring
    _ = (Complex.normSq (U.val j r) : ℂ) * ∏ k : Fin m, d (r.succAbove k) := by rw [hnorm]

/-- Theorem `\label{EigenIdentity}` (`\eqref{eqn:EigenEqual}`, Eigenvector-eigenvalue identity
of Denton–Parke–Tao–Zhang): for a normal matrix $M = U \mathrm{diag}(\lambda) U^*$ with unitary
eigenmatrix $U$ and principal minor $M_j$ having eigenvalues $(\lambda_k(M_j))_{1 \le k \le m}$,
$$|U_{ji}|^2 \prod_{k \neq i} (\lambda_i(M) - \lambda_k(M)) =
\prod_{k=1}^m (\lambda_i(M) - \lambda_k(M_j)).$$ -/
theorem eigenvector_eigenvalue_identity {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (U : Matrix.unitaryGroup (Fin (m + 1)) ℂ)
    (lam : Fin (m + 1) → ℂ)
    (hdiag : M = U.val * Matrix.diagonal lam * star U.val)
    (j : Fin (m + 1))
    (lamMinor : Fin m → ℂ)
    (hcharMinor : (principalMinor M j).charpoly =
      ∏ k : Fin m, (Polynomial.X - Polynomial.C (lamMinor k)))
    (i : Fin (m + 1)) :
    (Complex.normSq (U.val j i) : ℂ) * ∏ k : Fin m, (lam i - lam (i.succAbove k)) =
      ∏ k : Fin m, (lam i - lamMinor k) := by
  let S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.scalar (Fin (m + 1)) (lam i) - M
  have hS_diag : S = U.val * Matrix.diagonal (fun r ↦ lam i - lam r) * star U.val := by
    have hU1 : U.val * star U.val = 1 := by simp
    have hid : Matrix.scalar (Fin (m + 1)) (lam i) =
        U.val * Matrix.scalar (Fin (m + 1)) (lam i) * star U.val := by
      ext a b
      have h1 := congrFun (congrFun hU1 a) b
      simp only [Matrix.scalar_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1 ⊢
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, Matrix.one_apply_eq] at h1 ⊢
        calc
          lam i = lam i * 1 := (mul_one _).symm
          _ = lam i * ∑ x, U.val a x * star U.val x a := by rw [← h1]
          _ = ∑ x, U.val a x * lam i * star U.val x a := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
      · simp only [hab, ↓reduceIte, Matrix.one_apply_ne hab] at h1 ⊢
        calc
          (0 : ℂ) = lam i * 0 := (mul_zero _).symm
          _ = lam i * ∑ x, U.val a x * star U.val x b := by rw [← h1]
          _ = ∑ x, U.val a x * lam i * star U.val x b := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hsub1 : Matrix.scalar (Fin (m + 1)) (lam i) - M =
        U.val * Matrix.scalar (Fin (m + 1)) (lam i) * star U.val -
          U.val * Matrix.diagonal lam * star U.val := by
      conv_lhs => rw [hid, hdiag]
    rw [show S = Matrix.scalar (Fin (m + 1)) (lam i) - M from rfl, hsub1, ← Matrix.sub_mul,
      ← Matrix.mul_sub]
    congr 1; congr 1
    ext a b
    by_cases hab : a = b <;> simp [Matrix.scalar_apply, hab]
  have hLHS : S.adjugate j j = ∏ k : Fin m, (lam i - lamMinor k) := by
    rw [adjugate_apply_self_eq_det_principalMinor]
    have hsub : principalMinor S j = Matrix.scalar (Fin m) (lam i) - principalMinor M j := by
      ext a b
      by_cases hab : a = b <;> simp [S, principalMinor, Matrix.scalar_apply, hab, Fin.succAbove_inj]
    rw [hsub]
    have heval : (Matrix.scalar (Fin m) (lam i) - principalMinor M j).det =
        (principalMinor M j).charpoly.eval (lam i) := by
      let ev : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom (lam i)
      have hdet := RingHom.map_det ev (Matrix.scalar (Fin m) Polynomial.X -
        (Polynomial.C : ℂ →+* Polynomial ℂ).mapMatrix (principalMinor M j))
      have hmap : ev.mapMatrix (Matrix.scalar (Fin m) Polynomial.X -
          (Polynomial.C : ℂ →+* Polynomial ℂ).mapMatrix (principalMinor M j)) =
          Matrix.scalar (Fin m) (lam i) - principalMinor M j := by
        ext a b
        by_cases hab : a = b <;> simp [ev, Matrix.scalar_apply, hab]
      rw [← hmap, ← hdet]
      unfold Matrix.charpoly
      rfl
    rw [heval, hcharMinor, Polynomial.eval_prod]
    simp
  have hRHS : S.adjugate j j =
      (Complex.normSq (U.val j i) : ℂ) * ∏ k : Fin m, (lam i - lam (i.succAbove k)) := by
    rw [hS_diag, adjugate_conj_unitary_diagonal_apply_self]
    refine Finset.sum_eq_single i ?_ ?_
    · intro r _ hri
      obtain ⟨k0, hk0⟩ := Fin.exists_succAbove_eq (Ne.symm hri)
      have hprod0 : ∏ k : Fin m, (lam i - lam (r.succAbove k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k0) (by simp [hk0])
      rw [hprod0, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  exact hRHS.symm.trans hLHS

/-- Every unitarily diagonalizable complex matrix $M = U \mathrm{diag}(\lambda) U^*$ is normal:
$M M^* = M^* M$. -/
theorem isStarNormal_of_unitary_diagonal {m : ℕ}
    (U : Matrix.unitaryGroup (Fin (m + 1)) ℂ) (lam : Fin (m + 1) → ℂ) :
    let M := U.val * Matrix.diagonal lam * star U.val
    M * star M = star M * M := by
  intro M
  have hU1 : star U.val * U.val = 1 := by simp
  have hstar_diag : star (Matrix.diagonal lam) = Matrix.diagonal (star lam) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  have hstarM : star M = U.val * Matrix.diagonal (star lam) * star U.val := by
    simp only [M, star_mul, star_star, hstar_diag, Matrix.mul_assoc]
  have hMstarM : M * star M =
      U.val * Matrix.diagonal (fun i ↦ lam i * star (lam i)) * star U.val := by
    calc
      M * star M =
          (U.val * Matrix.diagonal lam * star U.val) *
            (U.val * Matrix.diagonal (star lam) * star U.val) := by
        rw [hstarM]
      _ = U.val * Matrix.diagonal lam * (star U.val * U.val) *
            Matrix.diagonal (star lam) * star U.val := by
        simp only [Matrix.mul_assoc]
      _ = U.val * (Matrix.diagonal lam * Matrix.diagonal (star lam)) * star U.val := by
        rw [hU1, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = U.val * Matrix.diagonal (fun i ↦ lam i * star (lam i)) * star U.val := by
        rw [Matrix.diagonal_mul_diagonal]
        rfl
  have hstarMM : star M * M =
      U.val * Matrix.diagonal (fun i ↦ star (lam i) * lam i) * star U.val := by
    calc
      star M * M =
          (U.val * Matrix.diagonal (star lam) * star U.val) *
            (U.val * Matrix.diagonal lam * star U.val) := by
        rw [hstarM]
      _ = U.val * Matrix.diagonal (star lam) * (star U.val * U.val) *
            Matrix.diagonal lam * star U.val := by
        simp only [Matrix.mul_assoc]
      _ = U.val * (Matrix.diagonal (star lam) * Matrix.diagonal lam) * star U.val := by
        rw [hU1, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = U.val * Matrix.diagonal (fun i ↦ star (lam i) * lam i) * star U.val := by
        rw [Matrix.diagonal_mul_diagonal]
        rfl
  rw [hMstarM, hstarMM]
  have hdiag_eq :
      Matrix.diagonal (fun i ↦ lam i * star (lam i)) =
        Matrix.diagonal (fun i ↦ star (lam i) * lam i) := by
    congr 1
    ext i
    exact mul_comm (lam i) (star (lam i))
  rw [hdiag_eq]

private noncomputable def unitaryOfOrthonormalBasis {m : ℕ}
    (v : OrthonormalBasis (Fin (m + 1)) ℂ (EuclideanSpace ℂ (Fin (m + 1)))) :
    Matrix.unitaryGroup (Fin (m + 1)) ℂ :=
  ⟨(EuclideanSpace.basisFun (Fin (m + 1)) ℂ).toBasis.toMatrix v.toBasis,
    (EuclideanSpace.basisFun (Fin (m + 1)) ℂ).toMatrix_orthonormalBasis_mem_unitary v⟩

private lemma unitaryOfOrthonormalBasis_apply {m : ℕ}
    (v : OrthonormalBasis (Fin (m + 1)) ℂ (EuclideanSpace ℂ (Fin (m + 1))))
    (j i : Fin (m + 1)) :
    (unitaryOfOrthonormalBasis v).val j i = ⇑(v i) j := by
  simp only [unitaryOfOrthonormalBasis, Module.Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis]
  rfl

private lemma eq_unitary_mul_diagonal_of_orthonormalBasis {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (v : OrthonormalBasis (Fin (m + 1)) ℂ (EuclideanSpace ℂ (Fin (m + 1))))
    (lam : Fin (m + 1) → ℂ)
    (hv : ∀ i : Fin (m + 1), M *ᵥ ⇑(v i) = lam i • ⇑(v i)) :
    M = (unitaryOfOrthonormalBasis v).val * Matrix.diagonal lam *
      star (unitaryOfOrthonormalBasis v).val := by
  let U := unitaryOfOrthonormalBasis v
  have hU1 : U.val * star U.val = 1 := by simp
  have hUcol : ∀ k : Fin (m + 1), U.val *ᵥ Pi.single k 1 = ⇑(v k) := by
    intro k
    ext r
    simp [U, unitaryOfOrthonormalBasis_apply]
  have hMU_col : ∀ k : Fin (m + 1),
      (M * U.val) *ᵥ Pi.single k 1 = (U.val * Matrix.diagonal lam) *ᵥ Pi.single k 1 := by
    intro k
    calc
      (M * U.val) *ᵥ Pi.single k 1 = M *ᵥ (U.val *ᵥ Pi.single k 1) := by
        rw [Matrix.mulVec_mulVec]
      _ = M *ᵥ ⇑(v k) := by rw [hUcol k]
      _ = lam k • ⇑(v k) := hv k
      _ = lam k • (U.val *ᵥ Pi.single k 1) := by rw [hUcol k]
      _ = U.val *ᵥ (lam k • Pi.single k 1) := (Matrix.mulVec_smul _ _ _).symm
      _ = U.val *ᵥ (Matrix.diagonal lam *ᵥ Pi.single k 1) := by
        rw [Matrix.diagonal_mulVec_single]
        congr 1
        ext r
        by_cases hr : r = k <;> simp [hr]
      _ = (U.val * Matrix.diagonal lam) *ᵥ Pi.single k 1 := by
        rw [Matrix.mulVec_mulVec]
  have hMU : M * U.val = U.val * Matrix.diagonal lam := by
    ext r k
    have h := congrFun (hMU_col k) r
    simpa [Matrix.mulVec_single_one] using h
  calc
    M = M * (U.val * star U.val) := by rw [hU1, Matrix.mul_one]
    _ = (M * U.val) * star U.val := (Matrix.mul_assoc _ _ _).symm
    _ = U.val * Matrix.diagonal lam * star U.val := by rw [hMU]

/-- Any complex $(m + 1) \times (m + 1)$ matrix $M$ possessing an orthonormal basis of
eigenvectors $(v_i)_{i}$ with eigenvalues $(\lambda_i)_{i}$ is normal: $M M^* = M^* M$. -/
theorem isStarNormal_of_orthonormal_eigenvectors {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (v : OrthonormalBasis (Fin (m + 1)) ℂ (EuclideanSpace ℂ (Fin (m + 1))))
    (lam : Fin (m + 1) → ℂ)
    (hv : ∀ i : Fin (m + 1), M *ᵥ ⇑(v i) = lam i • ⇑(v i)) :
    M * star M = star M * M := by
  rw [eq_unitary_mul_diagonal_of_orthonormalBasis M v lam hv]
  exact isStarNormal_of_unitary_diagonal (unitaryOfOrthonormalBasis v) lam

/-- Canonical `OrthonormalBasis` form of the eigenvector-eigenvalue identity
(`main.tex` Section 2, Theorem `\label{EigenIdentity}`, Equation `\eqref{eqn:EigenEqual}`):
for a complex $(m + 1) \times (m + 1)$ matrix $M$ with an orthonormal basis of eigenvectors
$(v_i)_{i}$ and corresponding eigenvalues $(\lambda_i)_{i}$, and principal minor $M_j$ having
eigenvalues $(\lambda_k(M_j))_{1 \le k \le m}$,
$$|v_{ij}|^2 \prod_{k \neq i} (\lambda_i(M) - \lambda_k(M)) =
\prod_{k=1}^m (\lambda_i(M) - \lambda_k(M_j)).$$ -/
theorem eigenvector_eigenvalue_identity_of_orthonormalBasis {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (v : OrthonormalBasis (Fin (m + 1)) ℂ (EuclideanSpace ℂ (Fin (m + 1))))
    (lam : Fin (m + 1) → ℂ)
    (hv : ∀ i : Fin (m + 1), M *ᵥ ⇑(v i) = lam i • ⇑(v i))
    (j : Fin (m + 1))
    (lamMinor : Fin m → ℂ)
    (hcharMinor : (principalMinor M j).charpoly =
      ∏ k : Fin m, (Polynomial.X - Polynomial.C (lamMinor k)))
    (i : Fin (m + 1)) :
    ((‖⇑(v i) j‖ ^ 2 : ℝ) : ℂ) * ∏ k : Fin m, (lam i - lam (i.succAbove k)) =
      ∏ k : Fin m, (lam i - lamMinor k) := by
  have hdiag := eq_unitary_mul_diagonal_of_orthonormalBasis M v lam hv
  have hid := eigenvector_eigenvalue_identity M (unitaryOfOrthonormalBasis v) lam hdiag
    j lamMinor hcharMinor i
  rwa [unitaryOfOrthonormalBasis_apply, Complex.normSq_eq_norm_sq] at hid

/-- Unconditional non-degenerate joint-hypothesis witness for `eigenvector_eigenvalue_identity`
using the non-diagonal $2 \times 2$ normal matrix $M = \begin{pmatrix} 0 & 1 \\ 1 & 0
\end{pmatrix}$, unitary Hadamard eigenmatrix $U = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\
1 & -1 \end{pmatrix}$, distinct eigenvalues $\lambda = (1, -1)$, $j = 0$, $i = 0$, principal
minor $M_0 = (0)$ with eigenvalue $0$, and $|U_{0,0}|^2 = \frac{1}{2} \neq 0$. -/
theorem eigenvector_eigenvalue_identity_witness :
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    let UMat : Matrix (Fin 2) (Fin 2) ℂ := !![c, c; c, -c]
    let lam : Fin 2 → ℂ := ![1, -1]
    let lamMinor : Fin 1 → ℂ := fun _ ↦ 0
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ,
      U.val = UMat ∧
        M = U.val * Matrix.diagonal lam * star U.val ∧
        M * star M = star M * M ∧
        (principalMinor M 0).charpoly =
          ∏ k : Fin 1, (Polynomial.X - Polynomial.C (lamMinor k)) ∧
        lam 0 ≠ lam 1 ∧
        Complex.normSq (U.val 0 0) = (1 / 2 : ℝ) ∧
        Complex.normSq (U.val 0 0) ≠ 0 ∧
        (Complex.normSq (U.val 0 0) : ℂ) *
            ∏ k : Fin 1, (lam 0 - lam ((0 : Fin 2).succAbove k)) =
          ∏ k : Fin 1, (lam 0 - lamMinor k) := by
  intro M c UMat lam lamMinor
  have hc_real : star c = c := by
    change (starRingEnd ℂ) ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  have hc_sq : c * c = (1 / 2 : ℂ) := by
    have hsqrt : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    calc
      c * c = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))⁻¹ := by
        simp only [c]
        ring
      _ = (1 / 2 : ℂ) := by rw [hsqrt]; norm_num
  have hU_mul_star : UMat * star UMat = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · change UMat 0 0 * star (UMat 0 0) + UMat 0 1 * star (UMat 1 0) = 1
      simp only [UMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hc_real]
      calc
        c * c + c * c = 2 * (c * c) := by ring
        _ = 1 := by rw [hc_sq]; norm_num
    · change UMat 0 0 * star (UMat 1 0) + UMat 0 1 * star (UMat 1 1) = 0
      simp only [UMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_neg,
        hc_real]
      ring
    · change UMat 1 0 * star (UMat 0 0) + UMat 1 1 * star (UMat 0 1) = 0
      simp only [UMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hc_real]
      ring
    · change UMat 1 0 * star (UMat 1 0) + UMat 1 1 * star (UMat 1 1) = 1
      simp only [UMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_neg,
        hc_real]
      calc
        c * c + (-c) * (-c) = 2 * (c * c) := by ring
        _ = 1 := by rw [hc_sq]; norm_num
  have hstar_mul_U : star UMat * UMat = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · change star (UMat 0 0) * UMat 0 0 + star (UMat 1 0) * UMat 1 0 = 1
      simp only [UMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hc_real]
      calc
        c * c + c * c = 2 * (c * c) := by ring
        _ = 1 := by rw [hc_sq]; norm_num
    · change star (UMat 0 0) * UMat 0 1 + star (UMat 1 0) * UMat 1 1 = 0
      simp only [UMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hc_real]
      ring
    · change star (UMat 0 1) * UMat 0 0 + star (UMat 1 1) * UMat 1 0 = 0
      simp only [UMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_neg,
        hc_real]
      ring
    · change star (UMat 0 1) * UMat 0 1 + star (UMat 1 1) * UMat 1 1 = 1
      simp only [UMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_neg,
        hc_real]
      calc
        c * c + (-c) * (-c) = 2 * (c * c) := by ring
        _ = 1 := by rw [hc_sq]; norm_num
  let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨UMat, hstar_mul_U, hU_mul_star⟩
  have hdiag : M = U.val * Matrix.diagonal lam * star U.val := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · change M 0 0 =
        (UMat 0 0 * Matrix.diagonal lam 0 0 + UMat 0 1 * Matrix.diagonal lam 1 0) *
          star (UMat 0 0) +
        (UMat 0 0 * Matrix.diagonal lam 0 1 + UMat 0 1 * Matrix.diagonal lam 1 1) *
          star (UMat 0 1)
      simp only [M, UMat, lam, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.diagonal_apply_eq, hc_real]
      have hd01 : Matrix.diagonal lam 0 1 = 0 := Matrix.diagonal_apply_ne lam (by decide)
      have hd10 : Matrix.diagonal lam 1 0 = 0 := Matrix.diagonal_apply_ne lam (by decide)
      rw [hd01, hd10]
      ring
    · change M 0 1 =
        (UMat 0 0 * Matrix.diagonal lam 0 0 + UMat 0 1 * Matrix.diagonal lam 1 0) *
          star (UMat 1 0) +
        (UMat 0 0 * Matrix.diagonal lam 0 1 + UMat 0 1 * Matrix.diagonal lam 1 1) *
          star (UMat 1 1)
      simp only [M, UMat, lam, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.diagonal_apply_eq, star_neg, hc_real]
      have hd01 : Matrix.diagonal lam 0 1 = 0 := Matrix.diagonal_apply_ne lam (by decide)
      have hd10 : Matrix.diagonal lam 1 0 = 0 := Matrix.diagonal_apply_ne lam (by decide)
      rw [hd01, hd10]
      calc
        (1 : ℂ) = 2 * (c * c) := by rw [hc_sq]; norm_num
        _ = (c * 1 + c * 0) * c + (c * 0 + c * (-1)) * (-c) := by ring
    · change M 1 0 =
        (UMat 1 0 * Matrix.diagonal lam 0 0 + UMat 1 1 * Matrix.diagonal lam 1 0) *
          star (UMat 0 0) +
        (UMat 1 0 * Matrix.diagonal lam 0 1 + UMat 1 1 * Matrix.diagonal lam 1 1) *
          star (UMat 0 1)
      simp only [M, UMat, lam, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.diagonal_apply_eq, hc_real]
      have hd01 : Matrix.diagonal lam 0 1 = 0 := Matrix.diagonal_apply_ne lam (by decide)
      have hd10 : Matrix.diagonal lam 1 0 = 0 := Matrix.diagonal_apply_ne lam (by decide)
      rw [hd01, hd10]
      calc
        (1 : ℂ) = 2 * (c * c) := by rw [hc_sq]; norm_num
        _ = (c * 1 + (-c) * 0) * c + (c * 0 + (-c) * (-1)) * c := by ring
    · change M 1 1 =
        (UMat 1 0 * Matrix.diagonal lam 0 0 + UMat 1 1 * Matrix.diagonal lam 1 0) *
          star (UMat 1 0) +
        (UMat 1 0 * Matrix.diagonal lam 0 1 + UMat 1 1 * Matrix.diagonal lam 1 1) *
          star (UMat 1 1)
      simp only [M, UMat, lam, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.diagonal_apply_eq, star_neg, hc_real]
      have hd01 : Matrix.diagonal lam 0 1 = 0 := Matrix.diagonal_apply_ne lam (by decide)
      have hd10 : Matrix.diagonal lam 1 0 = 0 := Matrix.diagonal_apply_ne lam (by decide)
      rw [hd01, hd10]
      ring
  have hnormal : M * star M = star M * M := by
    rw [hdiag]
    exact isStarNormal_of_unitary_diagonal U lam
  have hcharMinor : (principalMinor M 0).charpoly =
      ∏ k : Fin 1, (Polynomial.X - Polynomial.C (lamMinor k)) := by
    have hsub : principalMinor M 0 = 0 := by
      ext a b
      fin_cases a; fin_cases b
      simp [principalMinor, M]
    rw [hsub, Matrix.charpoly_zero, Fintype.card_fin, pow_one]
    simp [lamMinor]
  have hlam_ne : lam 0 ≠ lam 1 := by
    simp [lam]
    norm_num
  have hnormSq : Complex.normSq (U.val 0 0) = (1 / 2 : ℝ) := by
    have hmul : U.val 0 0 * star (U.val 0 0) = ((1 / 2 : ℝ) : ℂ) := by
      have hu00 : U.val 0 0 = c := rfl
      rw [hu00, hc_real, hc_sq]
      norm_num
    rw [Complex.star_def, Complex.mul_conj] at hmul
    exact Complex.ofReal_injective hmul
  have hid := eigenvector_eigenvalue_identity M U lam hdiag 0 lamMinor hcharMinor 0
  refine ⟨U, rfl, hdiag, hnormal, hcharMinor, hlam_ne, hnormSq, ?_, hid⟩
  rw [hnormSq]
  norm_num

/-- Unconditional non-degenerate joint-hypothesis witness for
`eigenvector_eigenvalue_identity_of_orthonormalBasis`, constructing the Hadamard
`OrthonormalBasis` of eigenvectors for the non-diagonal $2 \times 2$ normal matrix
$M = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ with eigenvalues $\lambda = (1, -1)$,
principal minor $M_0 = (0)$ having eigenvalue $0$, and nonzero entry norms
$\|v_i(j)\|^2 = \frac{1}{2} \neq 0$. -/
theorem eigenvector_eigenvalue_identity_of_orthonormalBasis_witness :
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let lam : Fin 2 → ℂ := ![1, -1]
    let lamMinor : Fin 1 → ℂ := fun _ ↦ 0
    ∃ v : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)),
      (∀ i : Fin 2, M *ᵥ ⇑(v i) = lam i • ⇑(v i)) ∧
        (principalMinor M 0).charpoly =
          ∏ k : Fin 1, (Polynomial.X - Polynomial.C (lamMinor k)) ∧
        lam 0 ≠ lam 1 ∧
        (∀ i j : Fin 2, ‖⇑(v i) j‖ ^ 2 = (1 / 2 : ℝ) ∧ ‖⇑(v i) j‖ ^ 2 ≠ 0) ∧
        ∀ i j : Fin 2,
          ((‖⇑(v i) j‖ ^ 2 : ℝ) : ℂ) * ∏ k : Fin 1, (lam i - lam (i.succAbove k)) =
            ∏ k : Fin 1, (lam i - lamMinor k) := by
  intro M lam lamMinor
  let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  let rawVec : Fin 2 → Fin 2 → ℂ := ![ ![c, c], ![c, -c] ]
  let vecs : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦ WithLp.toLp 2 (rawVec i)
  have hc_real : star c = c := by
    change (starRingEnd ℂ) ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  have hc_sq : c * c = (1 / 2 : ℂ) := by
    have hsqrt : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    calc
      c * c = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))⁻¹ := by
        simp only [c]
        ring
      _ = (1 / 2 : ℂ) := by rw [hsqrt]; norm_num
  have hc_normSq : Complex.normSq c = (1 / 2 : ℝ) := by
    have hmul : c * star c = ((1 / 2 : ℝ) : ℂ) := by
      rw [hc_real, hc_sq]
      norm_num
    rw [Complex.star_def, Complex.mul_conj] at hmul
    exact Complex.ofReal_injective hmul
  have hon : Orthonormal ℂ vecs := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [vecs, rawVec, Matrix.cons_val_zero, Matrix.cons_val_one, inner, hc_real,
        star_neg, ↓reduceIte, Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one, one_ne_zero]
    · calc
        c * c + c * c = 2 * (c * c) := by ring
        _ = 1 := by rw [hc_sq]; norm_num
    · ring
    · ring
    · calc
        c * c + (-c) * (-c) = 2 * (c * c) := by ring
        _ = 1 := by rw [hc_sq]; norm_num
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range vecs) := by
    intro x _
    have hx_eq : x = (c * (x 0 + x 1)) • vecs 0 + (c * (x 0 - x 1)) • vecs 1 := by
      ext r
      fin_cases r <;>
        simp only [vecs, rawVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.isValue, Fin.mk_one]
      · calc
          x 0 = (2 * (c * c)) * x 0 := by rw [hc_sq]; ring
          _ = c * (x 0 + x 1) * c + c * (x 0 - x 1) * c := by ring
      · calc
          x 1 = (2 * (c * c)) * x 1 := by rw [hc_sq]; ring
          _ = c * (x 0 + x 1) * c + c * (x 0 - x 1) * (-c) := by ring
    rw [hx_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let v : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    OrthonormalBasis.mk hon hspan
  have hv_coe : ∀ i j : Fin 2, ⇑(v i) j = rawVec i j := by
    intro i j
    rw [OrthonormalBasis.coe_mk]
  have hv_eig : ∀ i : Fin 2, M *ᵥ ⇑(v i) = lam i • ⇑(v i) := by
    intro i
    ext r
    fin_cases i <;> fin_cases r <;>
      simp only [M, lam, rawVec, hv_coe, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.zero_eta, Fin.isValue, Fin.mk_one] <;>
      ring
  have hcharMinorAll : ∀ j : Fin 2, (principalMinor M j).charpoly =
      ∏ k : Fin 1, (Polynomial.X - Polynomial.C (lamMinor k)) := by
    intro j
    have hsub : principalMinor M j = 0 := by
      ext a b
      fin_cases j <;> fin_cases a <;> fin_cases b <;>
        simp [principalMinor, M]
    rw [hsub, Matrix.charpoly_zero, Fintype.card_fin, pow_one]
    simp [lamMinor]
  have hlam_ne : lam 0 ≠ lam 1 := by
    simp [lam]
    norm_num
  have hnorm_sq : ∀ i j : Fin 2, ‖⇑(v i) j‖ ^ 2 = (1 / 2 : ℝ) ∧ ‖⇑(v i) j‖ ^ 2 ≠ 0 := by
    intro i j
    have hval : ‖⇑(v i) j‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq, hv_coe]
      fin_cases i <;> fin_cases j <;>
        simp [rawVec, hc_normSq]
    refine ⟨hval, ?_⟩
    rw [hval]
    norm_num
  refine ⟨v, hv_eig, hcharMinorAll 0, hlam_ne, hnorm_sq, ?_⟩
  intro i j
  exact eigenvector_eigenvalue_identity_of_orthonormalBasis M v lam hv_eig j lamMinor
    (hcharMinorAll j) i

private lemma exists_orthonormalBasis_eigenvectors_of_isStarNormal_unit {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hnormal : M * star M = star M * M)
    (i : Fin (m + 1))
    (v : EuclideanSpace ℂ (Fin (m + 1)))
    (hv_unit : ‖v‖ = 1)
    (μ₀ : ℂ)
    (hv_eig : M *ᵥ ⇑v = μ₀ • ⇑v) :
    ∃ (b : OrthonormalBasis (Fin (m + 1)) ℂ (EuclideanSpace ℂ (Fin (m + 1))))
      (μ : Fin (m + 1) → ℂ),
      b i = v ∧ μ i = μ₀ ∧ ∀ k : Fin (m + 1), M *ᵥ ⇑(b k) = μ k • ⇑(b k) := by
  have : IsStarNormal M := ⟨hnormal.symm⟩
  let T : EuclideanSpace ℂ (Fin (m + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (m + 1)) :=
    Matrix.toEuclideanLin M
  have hT_normal : IsStarNormal T := Matrix.isStarNormal_toEuclideanLin M
  have hTv : T v = μ₀ • v := by
    apply WithLp.ofLp_injective 2
    rw [Matrix.ofLp_toLpLin, WithLp.ofLp_smul]
    exact hv_eig
  have hTadj_v : LinearMap.adjoint T v = star μ₀ • v := by
    have hclm : IsStarNormal T.toContinuousLinearMap :=
      LinearMap.isStarNormal_toContinuousLinearMap T
    have hclm_v : T.toContinuousLinearMap v = μ₀ • v := hTv
    have hadj := (hclm.adjoint_apply_eq_smul_iff μ₀ v).2 hclm_v
    exact hadj
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin (m + 1))) := (ℂ ∙ v)ᗮ
  have hW_inv : ∀ w ∈ W, T w ∈ W := by
    intro w hw
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw ⊢
    rw [← LinearMap.adjoint_inner_left T w v, hTadj_v, inner_smul_left, hw, mul_zero]
  have hW_adj_inv : ∀ w ∈ W, LinearMap.adjoint T w ∈ W := by
    intro w hw
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw ⊢
    rw [LinearMap.adjoint_inner_right T v w, hTv, inner_smul_left, hw, mul_zero]
  let T_W : W →ₗ[ℂ] W := T.restrict hW_inv
  let S_W : W →ₗ[ℂ] W := (LinearMap.adjoint T).restrict hW_adj_inv
  have hT_W_adj : LinearMap.adjoint T_W = S_W := by
    refine ((LinearMap.eq_adjoint_iff S_W T_W).mpr fun x y ↦ ?_).symm
    change inner ℂ (LinearMap.adjoint T x.1) y.1 = inner ℂ x.1 (T y.1)
    exact LinearMap.adjoint_inner_left T y.1 x.1
  have hT_W_normal : IsStarNormal T_W := by
    refine ⟨?_⟩
    rw [commute_iff_eq, LinearMap.star_eq_adjoint, hT_W_adj]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change LinearMap.adjoint T (T x.1) = T (LinearMap.adjoint T x.1)
    exact DFunLike.congr_fun hT_normal.star_comm_self.eq x.1
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv_unit
    norm_num at hv_unit
  have : Fact (Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hW_finrank : Module.finrank ℂ W = m :=
    Submodule.finrank_orthogonal_span_singleton hv0
  obtain ⟨bW, μW, hbW⟩ := T_W.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal
    (ι := Fin m) (by rw [hW_finrank, Fintype.card_fin])
  let vecs : Fin (m + 1) → EuclideanSpace ℂ (Fin (m + 1)) :=
    i.insertNth (α := fun _ ↦ EuclideanSpace ℂ (Fin (m + 1))) v (fun k ↦ (bW k : _))
  let μ : Fin (m + 1) → ℂ := i.insertNth (α := fun _ ↦ ℂ) μ₀ μW
  have hon : Orthonormal ℂ vecs := by
    rw [orthonormal_iff_ite]
    intro a c
    refine Fin.succAboveCases
      (α := fun a ↦ ∀ c, inner ℂ (vecs a) (vecs c) = if a = c then (1 : ℂ) else 0) i ?_ ?_ a c
    · intro c
      refine Fin.succAboveCases
        (α := fun c ↦ inner ℂ (vecs i) (vecs c) = if i = c then (1 : ℂ) else 0) i ?_ ?_ c
      · simp [vecs, inner_self_eq_norm_sq_to_K, hv_unit]
      · intro k
        have hk : (bW k : EuclideanSpace ℂ (Fin (m + 1))) ∈ W := (bW k).2
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hk
        simp [vecs, (Fin.succAbove_ne i k).symm, hk]
    · intro k₁ c
      refine Fin.succAboveCases
        (α := fun c ↦ inner ℂ (vecs (i.succAbove k₁)) (vecs c) =
          if i.succAbove k₁ = c then (1 : ℂ) else 0) i ?_ ?_ c
      · have hk : (bW k₁ : EuclideanSpace ℂ (Fin (m + 1))) ∈ W := (bW k₁).2
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hk
        simp [vecs, Fin.succAbove_ne i k₁, hk]
      · intro k₂
        have hbw := (orthonormal_iff_ite.mp bW.orthonormal) k₁ k₂
        simp only [vecs, Fin.insertNth_apply_succAbove]
        have hinner : inner ℂ (bW k₁ : EuclideanSpace ℂ (Fin (m + 1)))
            (bW k₂ : EuclideanSpace ℂ (Fin (m + 1))) = inner ℂ (bW k₁) (bW k₂) := rfl
        rw [hinner, hbw]
        simp [Fin.succAbove_right_injective.eq_iff]
  have htop : Submodule.span ℂ (Set.range vecs) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace_fin]
  let b : OrthonormalBasis (Fin (m + 1)) ℂ (EuclideanSpace ℂ (Fin (m + 1))) :=
    OrthonormalBasis.mk hon htop.ge
  have hb_eig : ∀ r : Fin (m + 1), M *ᵥ ⇑(b r) = μ r • ⇑(b r) := by
    intro r
    rw [OrthonormalBasis.coe_mk]
    refine Fin.succAboveCases (α := fun r ↦ M *ᵥ ⇑(vecs r) = μ r • ⇑(vecs r)) i ?_ ?_ r
    · simp only [vecs, μ, Fin.insertNth_apply_same]
      exact hv_eig
    · intro k
      simp only [vecs, μ, Fin.insertNth_apply_succAbove]
      have hk : Matrix.toLpLin 2 2 M (bW k : EuclideanSpace ℂ (Fin (m + 1))) =
          μW k • (bW k : EuclideanSpace ℂ (Fin (m + 1))) := by
        simpa [T, T_W] using congrArg Subtype.val (hbW k)
      have hk' := congrArg WithLp.ofLp hk
      rw [Matrix.ofLp_toLpLin, WithLp.ofLp_smul] at hk'
      exact hk'
  refine ⟨b, μ, ?_, Fin.insertNth_apply_same _ _ _, hb_eig⟩
  rw [OrthonormalBasis.coe_mk]
  exact Fin.insertNth_apply_same _ _ _

/-- General normal-matrix form of Theorem `\label{EigenIdentity}` (`\eqref{eqn:EigenEqual}`,
`main.tex` lines 163–168, `arXiv:2206.05021v3`): for any complex $(m + 1) \times (m + 1)$ normal
matrix $M$ ($M M^* = M^* M$) with characteristic polynomial factored via eigenvalues
$(\lambda_k)_{k}$, principal minor $M_j$ having eigenvalues $(\lambda_k(M_j))_{k}$, and any
unit eigenvector $v$ of $M$ associated with $\lambda_i$,
$$|v_j|^2 \prod_{k \neq i} (\lambda_i - \lambda_k) =
\prod_{k=1}^m (\lambda_i - \lambda_k(M_j)).$$ -/
theorem eigenvector_eigenvalue_identity_of_isStarNormal {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hnormal : M * star M = star M * M)
    (lam : Fin (m + 1) → ℂ)
    (hcharM : M.charpoly = ∏ k : Fin (m + 1), (Polynomial.X - Polynomial.C (lam k)))
    (j : Fin (m + 1))
    (lamMinor : Fin m → ℂ)
    (hcharMinor : (principalMinor M j).charpoly =
      ∏ k : Fin m, (Polynomial.X - Polynomial.C (lamMinor k)))
    (i : Fin (m + 1))
    (v : EuclideanSpace ℂ (Fin (m + 1)))
    (hv_unit : ‖v‖ = 1)
    (hv_eig : M *ᵥ ⇑v = lam i • ⇑v) :
    ((‖⇑v j‖ ^ 2 : ℝ) : ℂ) * ∏ k : Fin m, (lam i - lam (i.succAbove k)) =
      ∏ k : Fin m, (lam i - lamMinor k) := by
  obtain ⟨b, μ, hbi, hμi, hb_eig⟩ :=
    exists_orthonormalBasis_eigenvectors_of_isStarNormal_unit M hnormal i v hv_unit (lam i) hv_eig
  have hid := eigenvector_eigenvalue_identity_of_orthonormalBasis M b μ hb_eig j lamMinor
    hcharMinor i
  rw [hbi, hμi] at hid
  have hdiag := eq_unitary_mul_diagonal_of_orthonormalBasis M b μ hb_eig
  let U := unitaryOfOrthonormalBasis b
  have hchar_mu : M.charpoly = ∏ k : Fin (m + 1), (Polynomial.X - Polynomial.C (μ k)) := by
    have hU : star U.val * U.val = 1 := by simp
    calc
      M.charpoly = (U.val * Matrix.diagonal μ * star U.val).charpoly :=
        congrArg Matrix.charpoly hdiag
      _ = (star U.val * (U.val * Matrix.diagonal μ)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = (star U.val * U.val * Matrix.diagonal μ).charpoly := by rw [Matrix.mul_assoc]
      _ = (Matrix.diagonal μ).charpoly := by rw [hU, Matrix.one_mul]
      _ = ∏ k : Fin (m + 1), (Polynomial.X - Polynomial.C (μ k)) := Matrix.charpoly_diagonal μ
  have hprod_poly :
      (Polynomial.X - Polynomial.C (lam i)) *
          ∏ k : Fin m, (Polynomial.X - Polynomial.C (μ (i.succAbove k))) =
        (Polynomial.X - Polynomial.C (lam i)) *
          ∏ k : Fin m, (Polynomial.X - Polynomial.C (lam (i.succAbove k))) := by
    have h1 := Fin.prod_univ_succAbove
      (fun k : Fin (m + 1) ↦ Polynomial.X - Polynomial.C (μ k)) i
    have h2 := Fin.prod_univ_succAbove
      (fun k : Fin (m + 1) ↦ Polynomial.X - Polynomial.C (lam k)) i
    calc
      (Polynomial.X - Polynomial.C (lam i)) *
          ∏ k : Fin m, (Polynomial.X - Polynomial.C (μ (i.succAbove k)))
        = (Polynomial.X - Polynomial.C (μ i)) *
            ∏ k : Fin m, (Polynomial.X - Polynomial.C (μ (i.succAbove k))) := by rw [hμi]
      _ = M.charpoly := by rw [← h1, hchar_mu]
      _ = (Polynomial.X - Polynomial.C (lam i)) *
            ∏ k : Fin m, (Polynomial.X - Polynomial.C (lam (i.succAbove k))) := by rw [hcharM, h2]
  have hprod_cancel :
      ∏ k : Fin m, (Polynomial.X - Polynomial.C (μ (i.succAbove k))) =
        ∏ k : Fin m, (Polynomial.X - Polynomial.C (lam (i.succAbove k))) :=
    mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (lam i)) hprod_poly
  have hprod_eval := congrArg (Polynomial.eval (lam i)) hprod_cancel
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hprod_eval
  rw [hprod_eval] at hid
  exact hid

/-- Unconditional non-degenerate joint-hypothesis witness for
`eigenvector_eigenvalue_identity_of_isStarNormal` using the non-Hermitian normal matrix
$M = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ with eigenvalues $\lambda = (i, -i)$,
principal minor $M_0 = (0)$ having eigenvalue $0$, and unit eigenvector
$v = \frac{1}{\sqrt{2}} (1, i)^T$ for $\lambda_0 = i$ satisfying $|v_0|^2 = \frac{1}{2} \neq 0$. -/
theorem eigenvector_eigenvalue_identity_of_isStarNormal_witness :
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    let lam : Fin 2 → ℂ := ![Complex.I, -Complex.I]
    let lamMinor : Fin 1 → ℂ := fun _ ↦ 0
    ∃ v : EuclideanSpace ℂ (Fin 2),
      M * star M = star M * M ∧
        M ≠ star M ∧
        M.charpoly = ∏ k : Fin 2, (Polynomial.X - Polynomial.C (lam k)) ∧
        (principalMinor M 0).charpoly =
          ∏ k : Fin 1, (Polynomial.X - Polynomial.C (lamMinor k)) ∧
        lam 0 ≠ lam 1 ∧
        ‖v‖ = 1 ∧
        M *ᵥ ⇑v = lam 0 • ⇑v ∧
        ‖⇑v 0‖ ^ 2 = (1 / 2 : ℝ) ∧
        ‖⇑v 0‖ ^ 2 ≠ 0 ∧
        ((‖⇑v 0‖ ^ 2 : ℝ) : ℂ) *
            ∏ k : Fin 1, (lam 0 - lam ((0 : Fin 2).succAbove k)) =
          ∏ k : Fin 1, (lam 0 - lamMinor k) := by
  intro M lam lamMinor
  let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![c, Complex.I * c]
  have hnormal : M * star M = star M * M := by
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;>
      simp [M, Matrix.star_apply]
  have hne_herm : M ≠ star M := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [M, Matrix.star_apply] at h01
    norm_num at h01
  have hcharM : M.charpoly = ∏ k : Fin 2, (Polynomial.X - Polynomial.C (lam k)) := by
    rw [Matrix.charpoly_fin_two, Fin.prod_univ_two]
    have htr : M.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two, M]
    have hdet : M.det = 1 := by
      rw [Matrix.det_fin_two]
      simp [M]
    rw [htr, hdet]
    simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, zero_mul, sub_zero,
      map_one, map_neg]
    calc
      Polynomial.X ^ 2 + 1 = Polynomial.X ^ 2 - (-1 : Polynomial ℂ) := by ring
      _ = Polynomial.X ^ 2 - Polynomial.C (Complex.I * Complex.I) := by
        rw [Complex.I_mul_I, map_neg, map_one]
      _ = (Polynomial.X - Polynomial.C Complex.I) * (Polynomial.X - -Polynomial.C Complex.I) := by
        rw [map_mul]
        ring
  have hcharMinor : (principalMinor M 0).charpoly =
      ∏ k : Fin 1, (Polynomial.X - Polynomial.C (lamMinor k)) := by
    have hsub : principalMinor M 0 = 0 := by
      ext a b
      fin_cases a; fin_cases b
      simp [principalMinor, M]
    rw [hsub, Matrix.charpoly_zero, Fintype.card_fin, pow_one]
    simp [lamMinor]
  have hlam_ne : lam 0 ≠ lam 1 := by
    simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq]
    intro h
    have him := congrArg Complex.im h
    simp at him
    norm_num at him
  have hc_norm_sq : ‖c‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]
    have hc_real : star c = c := by
      change (starRingEnd ℂ) ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      rw [← Complex.ofReal_inv, Complex.conj_ofReal]
    have hc_sq : c * c = ((1 / 2 : ℝ) : ℂ) := by
      have hsqrt : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        norm_num
      calc
        c * c = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))⁻¹ := by
          simp only [c]
          ring
        _ = ((1 / 2 : ℝ) : ℂ) := by rw [hsqrt]; norm_num
    have hmul : c * star c = ((1 / 2 : ℝ) : ℂ) := by rw [hc_real, hc_sq]
    rw [Complex.star_def, Complex.mul_conj] at hmul
    exact Complex.ofReal_injective hmul
  have hv0_coe : ⇑v 0 = c := rfl
  have hv1_coe : ⇑v 1 = Complex.I * c := rfl
  have hv0_sq : ‖⇑v 0‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [hv0_coe]
    exact hc_norm_sq
  have hv1_sq : ‖⇑v 1‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [hv1_coe, norm_mul, Complex.norm_I, one_mul]
    exact hc_norm_sq
  have hv_unit : ‖v‖ = 1 := by
    have hv_sq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hv0_sq, hv1_sq]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg v), hv_sq, Real.sqrt_one]
  have hv_eig : M *ᵥ ⇑v = lam 0 • ⇑v := by
    ext r
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    fin_cases r
    · simp [M, lam, hv0_coe, hv1_coe]
    · simp only [M, lam, hv0_coe, hv1_coe, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, Fin.mk_one, neg_mul, one_mul, zero_mul, add_zero]
      calc
        -c = -(1 : ℂ) * c := by ring
        _ = (Complex.I * Complex.I) * c := by rw [Complex.I_mul_I]
        _ = Complex.I * (Complex.I * c) := by ring
  have hv0_ne : ‖⇑v 0‖ ^ 2 ≠ 0 := by
    rw [hv0_sq]
    norm_num
  have hid := eigenvector_eigenvalue_identity_of_isStarNormal M hnormal lam hcharM 0 lamMinor
    hcharMinor 0 v hv_unit hv_eig
  exact ⟨v, hnormal, hne_herm, hcharM, hcharMinor, hlam_ne, hv_unit, hv_eig, hv0_sq, hv0_ne, hid⟩

end PrincipalMinors

end Papers.arxiv_2206_05021
