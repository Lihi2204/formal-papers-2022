module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16291.NearPoleZeroCancellation
public import Papers.arxiv_2211_16291.TransferNorms
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic

/-!
# Complex Rational Transfer Matrices and Block-Diagonal Jordan Algebra

This module develops complex rational transfer matrix algebra over `RatFunc ℂ` for
`arxiv.tex` Section 5:

1. **Complex transfer matrices and lifting** (`complexTransferMatrix`, `ratFuncRealToComplexMat`,
   `ratFuncRealToComplex_transferMatrix_matrix`).
2. **Similarity, reindexing, and block-diagonal algebra** (`complexTransferMatrix_conj`,
   `complexTransferMatrix_reindex_eq`, `complexTransferMatrix_sigmaBlockDiag`).
3. **Complex frequency evaluation and `H_∞` norm** (`evalComplexEntry`,
   `evalComplexTransfer`, `complexHInfNorm`).
-/

@[expose] public section

noncomputable section

open Complex Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2211_16291

section ComplexTransferAlgebra

/-- Complex state-space transfer matrix `C (s I - A)⁻¹ B` in `Matrix p m (RatFunc ℂ)`. -/
def complexTransferMatrix {s m p : Type*} [Fintype s] [DecidableEq s]
    (A : Matrix s s ℂ) (B : Matrix s m ℂ) (C : Matrix p s ℂ) : Matrix p m (RatFunc ℂ) :=
  Matrix.pencilTransfer (1 : Matrix s s (RatFunc ℂ)) (A.map (algebraMap ℂ (RatFunc ℂ)))
    (B.map (algebraMap ℂ (RatFunc ℂ))) (C.map (algebraMap ℂ (RatFunc ℂ)))
    (RatFunc.X : RatFunc ℂ)

theorem complexTransferMatrix_def {s m p : Type*} [Fintype s] [DecidableEq s]
    (A : Matrix s s ℂ) (B : Matrix s m ℂ) (C : Matrix p s ℂ) :
    complexTransferMatrix A B C =
      C.map (algebraMap ℂ (RatFunc ℂ)) *
        ((RatFunc.X : RatFunc ℂ) • (1 : Matrix s s (RatFunc ℂ)) -
          A.map (algebraMap ℂ (RatFunc ℂ)))⁻¹ *
        B.map (algebraMap ℂ (RatFunc ℂ)) :=
  rfl

/-- Entrywise lifting of a real rational matrix `Matrix p m (RatFunc ℝ)` into
`Matrix p m (RatFunc ℂ)`. -/
def ratFuncRealToComplexMat {p m : Type*} (F : Matrix p m (RatFunc ℝ)) :
    Matrix p m (RatFunc ℂ) :=
  F.map ratFuncRealToComplex

theorem ratFuncRealToComplexMat_apply {p m : Type*} (F : Matrix p m (RatFunc ℝ)) (i : p) (j : m) :
    ratFuncRealToComplexMat F i j = ratFuncRealToComplex (F i j) :=
  rfl

private lemma ratFuncRealToComplex_smul_one_sub_det {s : Type*} [Fintype s] [DecidableEq s]
    (A : Matrix s s ℂ) :
    IsUnit ((RatFunc.X : RatFunc ℂ) • (1 : Matrix s s (RatFunc ℂ)) -
      A.map (algebraMap ℂ (RatFunc ℂ))).det := by
  set φ : ℂ[X] →+* RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ)
  have hmap : (RatFunc.X : RatFunc ℂ) • (1 : Matrix s s (RatFunc ℂ)) -
      A.map (algebraMap ℂ (RatFunc ℂ)) = (Matrix.charmatrix A).map φ := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [φ, Matrix.charmatrix, Matrix.scalar_apply, RatFunc.algebraMap_X,
        RatFunc.algebraMap_eq_C]
    · simp [φ, Matrix.charmatrix, hij, RatFunc.algebraMap_eq_C]
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero A.charpoly_monic.ne_zero)

private lemma map_mul_hom {a b c : Type*} [Fintype b] {R S : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S)
    (M : Matrix a b R) (N : Matrix b c R) :
    (M * N).map f = M.map f * N.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma map_one_hom {a : Type*} [DecidableEq a] {R S : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S) :
    (1 : Matrix a a R).map f = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Lifting a real state-space `transferMatrix A B C` via `ratFuncRealToComplexMat` yields the
complex `complexTransferMatrix` of the complexified matrices `(A_ℂ, B_ℂ, C_ℂ)`. -/
theorem ratFuncRealToComplex_transferMatrix_matrix {s m p : Type*} [Fintype s] [DecidableEq s]
    (A : Matrix s s ℝ) (B : Matrix s m ℝ) (C : Matrix p s ℝ) :
    ratFuncRealToComplexMat (transferMatrix A B C) =
      complexTransferMatrix (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
        (C.map Complex.ofRealHom) := by
  classical
  set φ_r : ℝ →+* RatFunc ℝ := algebraMap ℝ (RatFunc ℝ)
  set φ_c : ℂ →+* RatFunc ℂ := algebraMap ℂ (RatFunc ℂ)
  set ψ : RatFunc ℝ →+* RatFunc ℂ := ratFuncRealToComplex
  set M_r : Matrix s s (RatFunc ℝ) :=
    (RatFunc.X : RatFunc ℝ) • (1 : Matrix s s (RatFunc ℝ)) - A.map φ_r
  set M_c : Matrix s s (RatFunc ℂ) :=
    (RatFunc.X : RatFunc ℂ) • (1 : Matrix s s (RatFunc ℂ)) -
      (A.map Complex.ofRealHom).map φ_c
  have hcomp : ∀ r : ℝ, ψ (φ_r r) = φ_c (Complex.ofRealHom r) := fun r ↦ by
    dsimp only [φ_r, φ_c, ψ]
    rw [RatFunc.algebraMap_eq_C, ratFuncRealToComplex_C, RatFunc.algebraMap_eq_C]
    rfl
  have hM_map : M_r.map ψ = M_c := by
    ext i j
    by_cases hij : i = j
    · subst hij
      dsimp only [M_r, M_c]
      rw [Matrix.map_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul,
        mul_one, mul_one, map_sub, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, hcomp,
        ratFuncRealToComplex_X]
    · simp [M_r, M_c, hij, hcomp]
  have hMr_u : IsUnit M_r := (Matrix.isUnit_iff_isUnit_det M_r).mpr (isUnit_X_smul_one_sub_det A)
  have hMr_inv : M_r * M_r⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M_r ((Matrix.isUnit_iff_isUnit_det M_r).mp hMr_u)
  have hMc_inv : M_c⁻¹ = M_r⁻¹.map ψ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← hM_map, ← map_mul_hom ψ, hMr_inv, map_one_hom ψ]
  have hB_map : (B.map φ_r).map ψ = (B.map Complex.ofRealHom).map φ_c := by
    ext i j; simp [hcomp]
  have hC_map : (C.map φ_r).map ψ = (C.map Complex.ofRealHom).map φ_c := by
    ext i j; simp [hcomp]
  rw [ratFuncRealToComplexMat, transferMatrix_def, complexTransferMatrix_def]
  change ((C.map φ_r * M_r⁻¹ * B.map φ_r).map ψ) = _
  rw [map_mul_hom ψ, map_mul_hom ψ, hC_map, hMc_inv, hB_map]

/-- State-space similarity over `ℂ` preserves `complexTransferMatrix`. -/
theorem complexTransferMatrix_conj {s m p : Type*} [Fintype s] [DecidableEq s]
    (A : Matrix s s ℂ) (B : Matrix s m ℂ) (C : Matrix p s ℂ)
    {T : Matrix s s ℂ} (hT : IsUnit T) :
    complexTransferMatrix (T * A * T⁻¹) (T * B) (C * T⁻¹) = complexTransferMatrix A B C := by
  classical
  set φ : ℂ →+* RatFunc ℂ := algebraMap ℂ (RatFunc ℂ)
  set Tr : Matrix s s (RatFunc ℂ) := T.map φ
  set Tinv : Matrix s s (RatFunc ℂ) := T⁻¹.map φ
  have hTTinv : Tr * Tinv = 1 := by
    rw [← map_mul_hom φ, Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT),
      map_one_hom φ]
  have hTinvT : Tinv * Tr = 1 := by
    rw [← map_mul_hom φ, Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hT),
      map_one_hom φ]
  set M_A : Matrix s s (RatFunc ℂ) :=
    (RatFunc.X : RatFunc ℂ) • (1 : Matrix s s (RatFunc ℂ)) - A.map φ
  set M_B : Matrix s s (RatFunc ℂ) :=
    (RatFunc.X : RatFunc ℂ) • (1 : Matrix s s (RatFunc ℂ)) - (T * A * T⁻¹).map φ
  have hMA_u : IsUnit M_A :=
    (Matrix.isUnit_iff_isUnit_det M_A).mpr (ratFuncRealToComplex_smul_one_sub_det A)
  have hMB_u : IsUnit M_B :=
    (Matrix.isUnit_iff_isUnit_det M_B).mpr (ratFuncRealToComplex_smul_one_sub_det (T * A * T⁻¹))
  have hTconj : (T * A * T⁻¹).map φ = Tr * A.map φ * Tinv := by
    rw [map_mul_hom φ, map_mul_hom φ]
  have hMB_eq : M_B = Tr * M_A * Tinv := by
    calc M_B
        = (RatFunc.X : RatFunc ℂ) • (Tr * Tinv) - Tr * A.map φ * Tinv := by
          dsimp only [M_B]; rw [hTTinv, hTconj]
      _ = Tr * ((RatFunc.X : RatFunc ℂ) • (1 : Matrix s s (RatFunc ℂ))) * Tinv -
            Tr * A.map φ * Tinv := by
          rw [Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc]
      _ = Tr * M_A * Tinv := by simp only [M_A, Matrix.mul_sub, Matrix.sub_mul]
  have hMB_inv : M_B⁻¹ = Tr * M_A⁻¹ * Tinv := by
    have hprod : M_B * (Tr * M_A⁻¹ * Tinv) = 1 := by
      calc M_B * (Tr * M_A⁻¹ * Tinv)
          = Tr * M_A * (Tinv * Tr) * M_A⁻¹ * Tinv := by
            rw [hMB_eq]; simp only [Matrix.mul_assoc]
        _ = Tr * (M_A * M_A⁻¹) * Tinv := by
            rw [hTinvT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Tr * 1 * Tinv := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMA_u)]
        _ = 1 := by rw [Matrix.mul_one, hTTinv]
    calc M_B⁻¹ = M_B⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = M_B⁻¹ * (M_B * (Tr * M_A⁻¹ * Tinv)) := by rw [hprod]
      _ = (M_B⁻¹ * M_B) * (Tr * M_A⁻¹ * Tinv) := (Matrix.mul_assoc _ _ _).symm
      _ = Tr * M_A⁻¹ * Tinv := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMB_u),
            Matrix.one_mul]
  rw [complexTransferMatrix_def, complexTransferMatrix_def, map_mul_hom φ C T⁻¹,
    map_mul_hom φ T B]
  change C.map φ * Tinv * M_B⁻¹ * (Tr * B.map φ) = C.map φ * M_A⁻¹ * B.map φ
  rw [hMB_inv]
  calc C.map φ * Tinv * (Tr * M_A⁻¹ * Tinv) * (Tr * B.map φ)
      = C.map φ * (Tinv * Tr) * M_A⁻¹ * (Tinv * Tr) * B.map φ := by
        simp only [Matrix.mul_assoc]
    _ = C.map φ * M_A⁻¹ * B.map φ := by rw [hTinvT, Matrix.mul_one, Matrix.mul_one]

/-- State reindexing preserves `complexTransferMatrix`. -/
theorem complexTransferMatrix_reindex_eq {s s' m p : Type*}
    [Fintype s] [DecidableEq s] [Fintype s'] [DecidableEq s']
    (e : s' ≃ s) (A : Matrix s s ℂ) (B : Matrix s m ℂ) (C : Matrix p s ℂ) :
    complexTransferMatrix (A.reindex e.symm e.symm) (B.reindex e.symm (Equiv.refl m))
        (C.reindex (Equiv.refl p) e.symm) =
      complexTransferMatrix A B C := by
  classical
  set φ : ℂ →+* RatFunc ℂ := algebraMap ℂ (RatFunc ℂ)
  set M_A : Matrix s s (RatFunc ℂ) :=
    (RatFunc.X : RatFunc ℂ) • (1 : Matrix s s (RatFunc ℂ)) - A.map φ
  set M_re : Matrix s' s' (RatFunc ℂ) :=
    (RatFunc.X : RatFunc ℂ) • (1 : Matrix s' s' (RatFunc ℂ)) -
      (A.reindex e.symm e.symm).map φ
  have hM_re : M_re = M_A.reindex e.symm e.symm := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [M_re, M_A]
    · have hne : e i ≠ e j := fun h ↦ hij (e.injective h)
      simp [M_re, M_A, hij, hne]
  have hMA_u : IsUnit M_A :=
    (Matrix.isUnit_iff_isUnit_det M_A).mpr (ratFuncRealToComplex_smul_one_sub_det A)
  have hMA_inv : M_A * M_A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMA_u)
  have hMre_inv : M_re⁻¹ = M_A⁻¹.reindex e.symm e.symm := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hM_re]
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
      Equiv.symm_symm]
    rw [Equiv.sum_comp e (fun k ↦ M_A (e i) k * M_A⁻¹ k (e j))]
    have hmul := congrFun (congrFun hMA_inv (e i)) (e j)
    simpa [Matrix.mul_apply, Matrix.one_apply, e.apply_eq_iff_eq] using hmul
  rw [complexTransferMatrix_def, complexTransferMatrix_def]
  change (C.reindex (Equiv.refl p) e.symm).map φ * M_re⁻¹ *
      (B.reindex e.symm (Equiv.refl m)).map φ =
    C.map φ * M_A⁻¹ * B.map φ
  rw [hMre_inv]
  ext l j
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Equiv.refl_symm, Equiv.refl_apply]
  have hsum1 (a' : s') :
      (∑ b' : s', φ (C l (e b')) * M_A⁻¹ (e b') (e a')) =
        ∑ b : s, φ (C l b) * M_A⁻¹ b (e a') :=
    Equiv.sum_comp e (fun b ↦ φ (C l b) * M_A⁻¹ b (e a'))
  simp_rw [hsum1]
  exact Equiv.sum_comp e (fun a ↦ (∑ b : s, φ (C l b) * M_A⁻¹ b a) * φ (B a j))

/-- Evaluation of a sigma-indexed family along `finSigmaFinEquiv.trans (finCongr hsum)`. -/
lemma sigma_of_apply {k n : ℕ} {r : Fin k → ℕ} (hsum : ∑ i, r i = n)
    {X : Type*} (f : ∀ i : Fin k, Fin (r i) → X) (i : Fin k) (a : Fin (r i)) :
    let e := finSigmaFinEquiv.trans (finCongr hsum)
    f (e.symm (e ⟨i, a⟩)).1 (e.symm (e ⟨i, a⟩)).2 = f i a := by
  intro e
  let g : (Σ j : Fin k, Fin (r j)) → X := fun p ↦ f p.1 p.2
  change g (e.symm (e ⟨i, a⟩)) = g ⟨i, a⟩
  rw [e.symm_apply_apply]

/-- Block-diagonal state-space realizations assembled via `Matrix.sigmaBlockDiag` realize the
additive sum of their block `complexTransferMatrix` terms. -/
theorem complexTransferMatrix_sigmaBlockDiag {k n : ℕ} {m p : Type*}
    (r : Fin k → ℕ) (hsum : ∑ i, r i = n)
    (A : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ)
    (B : ∀ i, Matrix (Fin (r i)) p ℂ)
    (C : ∀ i, Matrix m (Fin (r i)) ℂ) :
    let e := finSigmaFinEquiv.trans (finCongr hsum)
    let B_tot : Matrix (Fin n) p ℂ := Matrix.of fun a j ↦ B (e.symm a).1 (e.symm a).2 j
    let C_tot : Matrix m (Fin n) ℂ := Matrix.of fun l b ↦ C (e.symm b).1 l (e.symm b).2
    complexTransferMatrix (Matrix.sigmaBlockDiag r hsum A) B_tot C_tot =
      ∑ i : Fin k, complexTransferMatrix (A i) (B i) (C i) := by
  classical
  intro e B_tot C_tot
  set φ : ℂ →+* RatFunc ℂ := algebraMap ℂ (RatFunc ℂ)
  set s : RatFunc ℂ := RatFunc.X
  set M_i : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) (RatFunc ℂ) :=
    fun i ↦ s • (1 : Matrix (Fin (r i)) (Fin (r i)) (RatFunc ℂ)) - (A i).map φ
  set M : Matrix (Fin n) (Fin n) (RatFunc ℂ) :=
    s • (1 : Matrix (Fin n) (Fin n) (RatFunc ℂ)) - (Matrix.sigmaBlockDiag r hsum A).map φ
  have hM_blk : M = Matrix.sigmaBlockDiag r hsum M_i := by
    have hA_map : (Matrix.sigmaBlockDiag r hsum A).map φ =
        Matrix.sigmaBlockDiag r hsum (fun i ↦ (A i).map φ) := by
      ext a b
      rw [Matrix.map_apply, Matrix.sigmaBlockDiag_apply, Matrix.sigmaBlockDiag_apply]
      dsimp only
      split_ifs <;> simp
    dsimp only [M]
    rw [hA_map, ← Matrix.sigmaBlockDiag_one r hsum, ← Matrix.sigmaBlockDiag_smul,
      ← Matrix.sigmaBlockDiag_sub]
    rfl
  have hMi_u : ∀ i, IsUnit (M_i i) := fun i ↦
    (Matrix.isUnit_iff_isUnit_det _).mpr (ratFuncRealToComplex_smul_one_sub_det (A i))
  have hMi_inv : ∀ i, M_i i * (M_i i)⁻¹ = 1 := fun i ↦
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hMi_u i))
  have hM_inv : M⁻¹ = Matrix.sigmaBlockDiag r hsum (fun i ↦ (M_i i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hM_blk, ← Matrix.sigmaBlockDiag_mul]
    have h1 : (fun i ↦ M_i i * (M_i i)⁻¹) = 1 := funext hMi_inv
    rw [h1, Matrix.sigmaBlockDiag_one]
  rw [complexTransferMatrix_def]
  change (C_tot.map φ * M⁻¹ * B_tot.map φ) = _
  rw [hM_inv]
  ext l j
  simp only [Matrix.sum_apply, complexTransferMatrix_def, Matrix.mul_apply, Matrix.map_apply]
  have hinner_sigma (ib : Fin k) (b₂ : Fin (r ib)) :
      (∑ a : Fin n, φ (C_tot l a) *
          Matrix.sigmaBlockDiag r hsum (fun i ↦ (M_i i)⁻¹) a (e ⟨ib, b₂⟩)) =
        ∑ a₁ : Fin (r ib), φ (C ib l a₁) * (M_i ib)⁻¹ a₁ b₂ := by
    rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single ib]
    · refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      have hCa : C_tot l (e ⟨ib, a₁⟩) = C ib l a₁ :=
        sigma_of_apply hsum (fun i a ↦ C i l a) ib a₁
      have hMab : Matrix.sigmaBlockDiag r hsum (fun i ↦ (M_i i)⁻¹) (e ⟨ib, a₁⟩)
          (e ⟨ib, b₂⟩) = (M_i ib)⁻¹ a₁ b₂ := by
        change Matrix.sigmaBlockDiag r hsum (fun i ↦ (M_i i)⁻¹)
            (Fin.cast hsum (finSigmaFinEquiv ⟨ib, a₁⟩))
            (Fin.cast hsum (finSigmaFinEquiv ⟨ib, b₂⟩)) = _
        exact Matrix.sigmaBlockDiag_apply_same r hsum (fun i ↦ (M_i i)⁻¹) ib a₁ b₂
      rw [hCa, hMab]
    · intro i₁ _ hi₁
      refine Finset.sum_eq_zero fun a₁ _ ↦ ?_
      have hMab : Matrix.sigmaBlockDiag r hsum (fun i ↦ (M_i i)⁻¹) (e ⟨i₁, a₁⟩)
          (e ⟨ib, b₂⟩) = 0 := by
        change Matrix.sigmaBlockDiag r hsum (fun i ↦ (M_i i)⁻¹)
            (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, a₁⟩))
            (Fin.cast hsum (finSigmaFinEquiv ⟨ib, b₂⟩)) = 0
        exact Matrix.sigmaBlockDiag_apply_ne r hsum (fun i ↦ (M_i i)⁻¹) hi₁ a₁ b₂
      rw [hMab, mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [← e.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  rw [hinner_sigma i b₂]
  have hB : B_tot (e ⟨i, b₂⟩) j = B i b₂ j :=
    sigma_of_apply hsum (fun i a ↦ B i a j) i b₂
  rw [hB]

/-- Complex evaluation of `f : RatFunc ℂ` at `s : ℂ` via reduced numerator/denominator. -/
def evalComplexEntry (f : RatFunc ℂ) (s : ℂ) : ℂ :=
  RatFunc.eval (RingHom.id ℂ) s f

theorem evalComplexEntry_def (f : RatFunc ℂ) (s : ℂ) :
    evalComplexEntry f s = RatFunc.eval (RingHom.id ℂ) s f :=
  rfl

/-- Matrix-entrywise complex evaluation of `F : Matrix p m (RatFunc ℂ)` at `s : ℂ`. -/
def evalComplexTransfer {p m : Type*} (F : Matrix p m (RatFunc ℂ)) (s : ℂ) : Matrix p m ℂ :=
  F.map fun f ↦ evalComplexEntry f s

theorem evalComplexTransfer_def {p m : Type*} (F : Matrix p m (RatFunc ℂ)) (s : ℂ) :
    evalComplexTransfer F s = F.map fun f ↦ evalComplexEntry f s :=
  rfl

@[simp]
theorem evalComplexTransfer_apply {p m : Type*} (F : Matrix p m (RatFunc ℂ)) (s : ℂ)
    (i : p) (j : m) :
    evalComplexTransfer F s i j = evalComplexEntry (F i j) s :=
  rfl

/-- Complex `H_∞` norm `⨆ ω : ℝ, σ_max(F(jω))` for `F : Matrix p m (RatFunc ℂ)`. -/
def complexHInfNorm {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (F : Matrix p m (RatFunc ℂ)) : ℝ :=
  ⨆ ω : ℝ, matrixOpNorm (evalComplexTransfer F (Complex.I * ω))

theorem complexHInfNorm_def {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (F : Matrix p m (RatFunc ℂ)) :
    complexHInfNorm F = ⨆ ω : ℝ, matrixOpNorm (evalComplexTransfer F (Complex.I * ω)) :=
  rfl

end ComplexTransferAlgebra

end Papers.arxiv_2211_16291
