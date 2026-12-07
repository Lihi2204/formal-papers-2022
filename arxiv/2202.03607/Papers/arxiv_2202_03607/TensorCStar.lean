module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Fullwood, Arthur J. Parzygnat, "On
   quantum states over time", arXiv:2202.03607 (v3), https://arxiv.org/abs/2202.03607, DOI:
   https://doi.org/10.1098/rspa.2022.0104. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Papers.arxiv_2202_03607.FiniteDimCStar

/-!
# Tensor Products of Finite-Dimensional Unital $C^*$-Algebras

This module constructs the canonical `FiniteDimCStarAlg` instance on the tensor product
$\mathcal{A} \otimes_{\mathbb{C}} \mathcal{B}$ of two finite-dimensional unital $C^*$-algebras
via the Kronecker product isomorphism on multi-matrix algebras, and proves the multiplicativity of
the canonical trace on pure tensors.

## Main declarations

* `Papers.arxiv_2202_03607.multiMatrixTensorBlockDim`: block dimensions of the Kronecker tensor
  product of two `MultiMatrixFin` algebras.
* `Papers.arxiv_2202_03607.multiMatrixTensorStarAlgEquiv`: $^*$-algebra isomorphism
  `MultiMatrixFin d₁ ⊗[ℂ] MultiMatrixFin d₂ ≃⋆ₐ[ℂ] MultiMatrixFin (multiMatrixTensorBlockDim ...)`.
* `Papers.arxiv_2202_03607.tensorStarAlgEquivCongr`: congruence of $^*$-algebra isomorphisms
  under tensor products.
* `Papers.arxiv_2202_03607.instFiniteDimCStarAlgTensor`: canonical `FiniteDimCStarAlg` instance
  on `A ⊗[ℂ] B`.
* `Papers.arxiv_2202_03607.algTrace_tmul`:
  $\mathrm{tr}(a \otimes b) = \mathrm{tr}(a)\,\mathrm{tr}(b)$.

## Source correspondence

* Notation 2.1 (`mainv3.tex`, lines 590–599) and Remark 2.4 (,
  lines 685–698).
-/

public section

noncomputable section

open scoped Matrix TensorProduct Kronecker

namespace Papers.arxiv_2202_03607

section TensorInstance

/-- Block dimensions of the Kronecker tensor product of two `MultiMatrixFin` algebras. -/
abbrev multiMatrixTensorBlockDim {k₁ k₂ : ℕ} (d₁ : Fin k₁ → ℕ) (d₂ : Fin k₂ → ℕ) :
    Fin (k₁ * k₂) → ℕ :=
  fun z ↦ d₁ (finProdFinEquiv.symm z).1 * d₂ (finProdFinEquiv.symm z).2

/-- Left factor embedding of `MultiMatrixFin d₁` into the Kronecker multi-matrix algebra. -/
def multiMatrixLeftHom {k₁ k₂ : ℕ} (d₁ : Fin k₁ → ℕ) (d₂ : Fin k₂ → ℕ) :
    MultiMatrixFin d₁ →⋆ₐ[ℂ] MultiMatrixFin (multiMatrixTensorBlockDim d₁ d₂) where
  toFun A z :=
    matrixReindexStarAlgEquiv finProdFinEquiv
      (A (finProdFinEquiv.symm z).1 ⊗ₖ
        (1 : Matrix (Fin (d₂ (finProdFinEquiv.symm z).2))
          (Fin (d₂ (finProdFinEquiv.symm z).2)) ℂ))
  map_one' := by
    funext z
    change matrixReindexStarAlgEquiv finProdFinEquiv (1 ⊗ₖ 1) = 1
    rw [Matrix.one_kronecker_one, map_one]
  map_mul' A₁ A₂ := by
    funext z
    change matrixReindexStarAlgEquiv finProdFinEquiv ((A₁ _ * A₂ _) ⊗ₖ 1) =
      matrixReindexStarAlgEquiv finProdFinEquiv (A₁ _ ⊗ₖ 1) *
        matrixReindexStarAlgEquiv finProdFinEquiv (A₂ _ ⊗ₖ 1)
    rw [← map_mul, ← Matrix.mul_kronecker_mul, mul_one]
  map_zero' := by
    funext z
    change matrixReindexStarAlgEquiv finProdFinEquiv (0 ⊗ₖ 1) = 0
    rw [Matrix.zero_kronecker, map_zero]
  map_add' A₁ A₂ := by
    funext z
    change matrixReindexStarAlgEquiv finProdFinEquiv ((A₁ _ + A₂ _) ⊗ₖ 1) =
      matrixReindexStarAlgEquiv finProdFinEquiv (A₁ _ ⊗ₖ 1) +
        matrixReindexStarAlgEquiv finProdFinEquiv (A₂ _ ⊗ₖ 1)
    rw [Matrix.add_kronecker, map_add]
  commutes' c := by
    funext z
    simp only [Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply]
    rw [Matrix.smul_kronecker, Matrix.one_kronecker_one, map_smul, map_one]
  map_star' A := by
    funext z
    change matrixReindexStarAlgEquiv finProdFinEquiv ((A _)ᴴ ⊗ₖ 1) =
      star (matrixReindexStarAlgEquiv finProdFinEquiv (A _ ⊗ₖ 1))
    rw [← map_star]
    congr 1
    change (A _)ᴴ ⊗ₖ 1 = (A _ ⊗ₖ 1)ᴴ
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- Right factor embedding of `MultiMatrixFin d₂` into the Kronecker multi-matrix algebra. -/
def multiMatrixRightHom {k₁ k₂ : ℕ} (d₁ : Fin k₁ → ℕ) (d₂ : Fin k₂ → ℕ) :
    MultiMatrixFin d₂ →⋆ₐ[ℂ] MultiMatrixFin (multiMatrixTensorBlockDim d₁ d₂) where
  toFun B z :=
    matrixReindexStarAlgEquiv finProdFinEquiv
      ((1 : Matrix (Fin (d₁ (finProdFinEquiv.symm z).1))
          (Fin (d₁ (finProdFinEquiv.symm z).1)) ℂ) ⊗ₖ
        B (finProdFinEquiv.symm z).2)
  map_one' := by
    funext z
    change matrixReindexStarAlgEquiv finProdFinEquiv (1 ⊗ₖ 1) = 1
    rw [Matrix.one_kronecker_one, map_one]
  map_mul' B₁ B₂ := by
    funext z
    change matrixReindexStarAlgEquiv finProdFinEquiv (1 ⊗ₖ (B₁ _ * B₂ _)) =
      matrixReindexStarAlgEquiv finProdFinEquiv (1 ⊗ₖ B₁ _) *
        matrixReindexStarAlgEquiv finProdFinEquiv (1 ⊗ₖ B₂ _)
    rw [← map_mul, ← Matrix.mul_kronecker_mul, mul_one]
  map_zero' := by
    funext z
    change matrixReindexStarAlgEquiv finProdFinEquiv (1 ⊗ₖ 0) = 0
    rw [Matrix.kronecker_zero, map_zero]
  map_add' B₁ B₂ := by
    funext z
    change matrixReindexStarAlgEquiv finProdFinEquiv (1 ⊗ₖ (B₁ _ + B₂ _)) =
      matrixReindexStarAlgEquiv finProdFinEquiv (1 ⊗ₖ B₁ _) +
        matrixReindexStarAlgEquiv finProdFinEquiv (1 ⊗ₖ B₂ _)
    rw [Matrix.kronecker_add, map_add]
  commutes' c := by
    funext z
    simp only [Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply]
    rw [Matrix.kronecker_smul, Matrix.one_kronecker_one, map_smul, map_one]
  map_star' B := by
    funext z
    change matrixReindexStarAlgEquiv finProdFinEquiv (1 ⊗ₖ (B _)ᴴ) =
      star (matrixReindexStarAlgEquiv finProdFinEquiv (1 ⊗ₖ B _))
    rw [← map_star]
    congr 1
    change 1 ⊗ₖ (B _)ᴴ = (1 ⊗ₖ B _)ᴴ
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- Component evaluation of the product of left and right Kronecker embeddings. -/
theorem multiMatrixLeftHom_mul_rightHom {k₁ k₂ : ℕ} (d₁ : Fin k₁ → ℕ) (d₂ : Fin k₂ → ℕ)
    (A : MultiMatrixFin d₁) (B : MultiMatrixFin d₂) (z : Fin (k₁ * k₂)) :
    (multiMatrixLeftHom d₁ d₂ A * multiMatrixRightHom d₁ d₂ B) z =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (A (finProdFinEquiv.symm z).1 ⊗ₖ B (finProdFinEquiv.symm z).2) := by
  change matrixReindexStarAlgEquiv finProdFinEquiv (A _ ⊗ₖ 1) *
      matrixReindexStarAlgEquiv finProdFinEquiv (1 ⊗ₖ B _) = _
  rw [← map_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  rfl

/-- The left and right Kronecker embeddings commute pointwise. -/
theorem multiMatrixLeftHom_commute_rightHom {k₁ k₂ : ℕ} (d₁ : Fin k₁ → ℕ)
    (d₂ : Fin k₂ → ℕ) (A : MultiMatrixFin d₁) (B : MultiMatrixFin d₂) :
    Commute (multiMatrixLeftHom d₁ d₂ A) (multiMatrixRightHom d₁ d₂ B) := by
  funext z
  rw [multiMatrixLeftHom_mul_rightHom]
  change _ = matrixReindexStarAlgEquiv finProdFinEquiv (1 ⊗ₖ B _) *
      matrixReindexStarAlgEquiv finProdFinEquiv (A _ ⊗ₖ 1)
  rw [← map_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  rfl

/-- Action of the Kronecker product embedding on standard matrix-unit components. -/
theorem multiMatrixTensor_single {k₁ k₂ : ℕ} (d₁ : Fin k₁ → ℕ) (d₂ : Fin k₂ → ℕ)
    (z : Fin (k₁ * k₂))
    (i₁ j₁ : Fin (d₁ (finProdFinEquiv.symm z).1))
    (i₂ j₂ : Fin (d₂ (finProdFinEquiv.symm z).2)) :
    multiMatrixLeftHom d₁ d₂
        (includeComponent (I := fun x ↦ Fin (d₁ x)) (finProdFinEquiv.symm z).1
          (Matrix.single i₁ j₁ (1 : ℂ))) *
      multiMatrixRightHom d₁ d₂
        (includeComponent (I := fun y ↦ Fin (d₂ y)) (finProdFinEquiv.symm z).2
          (Matrix.single i₂ j₂ (1 : ℂ))) =
      includeComponent (I := fun w ↦ Fin (multiMatrixTensorBlockDim d₁ d₂ w)) z
        (Matrix.single (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) (1 : ℂ)) := by
  funext w
  rw [multiMatrixLeftHom_mul_rightHom]
  by_cases hwz : w = z
  · subst hwz
    rw [includeComponent_apply_same, includeComponent_apply_same, includeComponent_apply_same]
    ext r s
    change (Matrix.single i₁ j₁ (1 : ℂ) ⊗ₖ Matrix.single i₂ j₂ (1 : ℂ))
        (finProdFinEquiv.symm r) (finProdFinEquiv.symm s) =
      Matrix.single (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) (1 : ℂ) r s
    rw [Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.single_apply, Matrix.single_apply]
    have hr : (i₁ = (finProdFinEquiv.symm r).1 ∧ i₂ = (finProdFinEquiv.symm r).2) ↔
        finProdFinEquiv (i₁, i₂) = r := by
      constructor
      · rintro ⟨h1, h2⟩
        have hp : (i₁, i₂) = finProdFinEquiv.symm r := Prod.ext h1 h2
        rw [hp, Equiv.apply_symm_apply]
      · intro h
        rw [← h, Equiv.symm_apply_apply]
        exact ⟨rfl, rfl⟩
    have hs : (j₁ = (finProdFinEquiv.symm s).1 ∧ j₂ = (finProdFinEquiv.symm s).2) ↔
        finProdFinEquiv (j₁, j₂) = s := by
      constructor
      · rintro ⟨h1, h2⟩
        have hp : (j₁, j₂) = finProdFinEquiv.symm s := Prod.ext h1 h2
        rw [hp, Equiv.apply_symm_apply]
      · intro h
        rw [← h, Equiv.symm_apply_apply]
        exact ⟨rfl, rfl⟩
    split_ifs with hA hB hC hD hE hF <;> simp_all
  · rw [includeComponent_apply_of_ne hwz]
    have hne : finProdFinEquiv.symm w ≠ finProdFinEquiv.symm z := fun h ↦
      hwz (finProdFinEquiv.symm.injective h)
    by_cases h1 : (finProdFinEquiv.symm w).1 = (finProdFinEquiv.symm z).1
    · have h2 : (finProdFinEquiv.symm w).2 ≠ (finProdFinEquiv.symm z).2 := fun h2 ↦
        hne (Prod.ext h1 h2)
      rw [includeComponent_apply_of_ne h2]
      ext r s
      simp [Matrix.reindex_apply]
    · rw [includeComponent_apply_of_ne h1]
      ext r s
      simp [Matrix.reindex_apply]

/-- Canonical $^*$-algebra isomorphism identifying the tensor product of two `MultiMatrixFin`
algebras with their Kronecker multi-matrix algebra. -/
@[expose]
def multiMatrixTensorStarAlgEquiv {k₁ k₂ : ℕ} (d₁ : Fin k₁ → ℕ) (d₂ : Fin k₂ → ℕ) :
    MultiMatrixFin d₁ ⊗[ℂ] MultiMatrixFin d₂ ≃⋆ₐ[ℂ]
      MultiMatrixFin (multiMatrixTensorBlockDim d₁ d₂) := by
  let toAlg : MultiMatrixFin d₁ ⊗[ℂ] MultiMatrixFin d₂ →ₐ[ℂ]
      MultiMatrixFin (multiMatrixTensorBlockDim d₁ d₂) :=
    Algebra.TensorProduct.lift (multiMatrixLeftHom d₁ d₂).toAlgHom
      (multiMatrixRightHom d₁ d₂).toAlgHom (multiMatrixLeftHom_commute_rightHom d₁ d₂)
  let invFun : MultiMatrixFin (multiMatrixTensorBlockDim d₁ d₂) →
      MultiMatrixFin d₁ ⊗[ℂ] MultiMatrixFin d₂ :=
    fun M ↦
      ∑ z : Fin (k₁ * k₂),
        ∑ i₁ : Fin (d₁ (finProdFinEquiv.symm z).1), ∑ j₁ : Fin (d₁ (finProdFinEquiv.symm z).1),
          ∑ i₂ : Fin (d₂ (finProdFinEquiv.symm z).2), ∑ j₂ : Fin (d₂ (finProdFinEquiv.symm z).2),
            M z (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) •
              (includeComponent (I := fun x ↦ Fin (d₁ x)) (finProdFinEquiv.symm z).1
                  (Matrix.single i₁ j₁ (1 : ℂ)) ⊗ₜ[ℂ]
                includeComponent (I := fun y ↦ Fin (d₂ y)) (finProdFinEquiv.symm z).2
                  (Matrix.single i₂ j₂ (1 : ℂ)))
  have hto_tmul : ∀ (A : MultiMatrixFin d₁) (B : MultiMatrixFin d₂) (z : Fin (k₁ * k₂)),
      toAlg (A ⊗ₜ[ℂ] B) z = Matrix.reindex finProdFinEquiv finProdFinEquiv
        (A (finProdFinEquiv.symm z).1 ⊗ₖ B (finProdFinEquiv.symm z).2) := fun A B z ↦
    multiMatrixLeftHom_mul_rightHom d₁ d₂ A B z
  have hleft : Function.LeftInverse invFun toAlg := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul A B =>
      dsimp only [invFun]
      have hterm : ∀ z : Fin (k₁ * k₂),
          (∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂,
              toAlg (A ⊗ₜ[ℂ] B) z (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) •
                (includeComponent (I := fun x ↦ Fin (d₁ x)) (finProdFinEquiv.symm z).1
                    (Matrix.single i₁ j₁ (1 : ℂ)) ⊗ₜ[ℂ]
                  includeComponent (I := fun y ↦ Fin (d₂ y)) (finProdFinEquiv.symm z).2
                    (Matrix.single i₂ j₂ (1 : ℂ)))) =
          includeComponent (I := fun x ↦ Fin (d₁ x)) (finProdFinEquiv.symm z).1
              (A (finProdFinEquiv.symm z).1) ⊗ₜ[ℂ]
            includeComponent (I := fun y ↦ Fin (d₂ y)) (finProdFinEquiv.symm z).2
              (B (finProdFinEquiv.symm z).2) := by
        intro z
        let p := finProdFinEquiv.symm z
        have hA : A p.1 = ∑ i₁, ∑ j₁, A p.1 i₁ j₁ • Matrix.single i₁ j₁ (1 : ℂ) := by
          conv_lhs => rw [Matrix.matrix_eq_sum_single (A p.1)]
          refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Matrix.smul_single, smul_eq_mul, mul_one]
        have hB : B p.2 = ∑ i₂, ∑ j₂, B p.2 i₂ j₂ • Matrix.single i₂ j₂ (1 : ℂ) := by
          conv_lhs => rw [Matrix.matrix_eq_sum_single (B p.2)]
          refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [Matrix.smul_single, smul_eq_mul, mul_one]
        conv_rhs => rw [hA, hB, map_sum, map_sum, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [map_sum, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rw [map_sum, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        rw [hto_tmul, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
          LinearMap.map_smul, LinearMap.map_smul, TensorProduct.smul_tmul_smul]
      simp_rw [hterm]
      have hsum :
          (∑ z : Fin (k₁ * k₂),
              includeComponent (I := fun x ↦ Fin (d₁ x)) (finProdFinEquiv.symm z).1
                  (A (finProdFinEquiv.symm z).1) ⊗ₜ[ℂ]
                includeComponent (I := fun y ↦ Fin (d₂ y)) (finProdFinEquiv.symm z).2
                  (B (finProdFinEquiv.symm z).2)) =
            ∑ p : Fin k₁ × Fin k₂,
              includeComponent (I := fun x ↦ Fin (d₁ x)) p.1 (A p.1) ⊗ₜ[ℂ]
                includeComponent (I := fun y ↦ Fin (d₂ y)) p.2 (B p.2) :=
        Fintype.sum_equiv (finProdFinEquiv (m := k₁) (n := k₂)).symm _ _ fun _ ↦ rfl
      rw [hsum, Fintype.sum_prod_type]
      trans (∑ x : Fin k₁, includeComponent (I := fun x ↦ Fin (d₁ x)) x (A x) ⊗ₜ[ℂ]
        ∑ y : Fin k₂, includeComponent (I := fun y ↦ Fin (d₂ y)) y (B y))
      · exact Finset.sum_congr rfl fun x _ ↦ by
          dsimp only
          exact (TensorProduct.tmul_sum _ _ _).symm
      · rw [← TensorProduct.sum_tmul, sum_includeComponent, sum_includeComponent]
    | add t₁ t₂ ht₁ ht₂ =>
      have hadd : ∀ M₁ M₂, invFun (M₁ + M₂) = invFun M₁ + invFun M₂ := fun M₁ M₂ ↦ by
        dsimp only [invFun]
        simp_rw [Pi.add_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      rw [map_add, hadd, ht₁, ht₂]
  have hright : Function.RightInverse invFun toAlg := by
    intro M
    dsimp only [invFun]
    conv_rhs => rw [← sum_includeComponent M]
    rw [map_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hMz : M z =
        ∑ r : Fin (d₁ (finProdFinEquiv.symm z).1 * d₂ (finProdFinEquiv.symm z).2),
          ∑ s : Fin (d₁ (finProdFinEquiv.symm z).1 * d₂ (finProdFinEquiv.symm z).2),
            M z r s • Matrix.single r s (1 : ℂ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single (M z)]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    conv_rhs => rw [hMz]
    have hsumR :
        (∑ r : Fin (d₁ (finProdFinEquiv.symm z).1 * d₂ (finProdFinEquiv.symm z).2),
          ∑ s : Fin (d₁ (finProdFinEquiv.symm z).1 * d₂ (finProdFinEquiv.symm z).2),
            M z r s • Matrix.single r s (1 : ℂ)) =
        ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂,
          M z (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) •
            Matrix.single (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) (1 : ℂ) := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      have hinner : ∀ i₂ : Fin (d₂ (finProdFinEquiv.symm z).2),
          (∑ s : Fin (d₁ (finProdFinEquiv.symm z).1 * d₂ (finProdFinEquiv.symm z).2),
              M z (finProdFinEquiv (i₁, i₂)) s •
                Matrix.single (finProdFinEquiv (i₁, i₂)) s (1 : ℂ)) =
            ∑ j₁, ∑ j₂, M z (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) •
              Matrix.single (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) (1 : ℂ) :=
        fun i₂ ↦ by rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp_rw [hinner]
      rw [Finset.sum_comm]
    rw [hsumR, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [map_smul, LinearMap.map_smul]
    congr 1
    exact multiMatrixTensor_single d₁ d₂ z i₁ j₁ i₂ j₂
  have hstar : ∀ t, toAlg (star t) = star (toAlg t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul A B =>
      funext z
      rw [TensorProduct.star_tmul, Pi.star_apply, hto_tmul (star A) (star B) z, hto_tmul A B z]
      change Matrix.reindex finProdFinEquiv finProdFinEquiv ((A _)ᴴ ⊗ₖ (B _)ᴴ) =
        (Matrix.reindex finProdFinEquiv finProdFinEquiv (A _ ⊗ₖ B _))ᴴ
      rw [Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker]
    | add t₁ t₂ ht₁ ht₂ =>
      rw [star_add, map_add, map_add, star_add, ht₁, ht₂]
  let invAlg : MultiMatrixFin (multiMatrixTensorBlockDim d₁ d₂) →ₐ[ℂ]
      MultiMatrixFin d₁ ⊗[ℂ] MultiMatrixFin d₂ :=
    { toFun := invFun
      map_one' := by rw [← map_one toAlg, hleft]
      map_mul' := fun x y ↦ by rw [← hright x, ← hright y, ← map_mul, hleft, hleft, hleft]
      map_zero' := by rw [← map_zero toAlg, hleft]
      map_add' := fun x y ↦ by rw [← hright x, ← hright y, ← map_add, hleft, hleft, hleft]
      commutes' := fun c ↦ by rw [← toAlg.commutes c, hleft] }
  exact StarAlgEquiv.ofAlgEquiv
    (AlgEquiv.ofAlgHom toAlg invAlg
      (AlgHom.ext fun M ↦ hright M)
      (AlgHom.ext fun t ↦ hleft t))
    hstar

/-- Congruence of $^*$-algebra isomorphisms on tensor products. -/
@[expose]
def tensorStarAlgEquivCongr {A A' B B' : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring A'] [StarRing A'] [Algebra ℂ A'] [StarModule ℂ A']
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    [Ring B'] [StarRing B'] [Algebra ℂ B'] [StarModule ℂ B']
    (eA : A ≃⋆ₐ[ℂ] A') (eB : B ≃⋆ₐ[ℂ] B') : A ⊗[ℂ] B ≃⋆ₐ[ℂ] A' ⊗[ℂ] B' :=
  StarAlgEquiv.ofAlgEquiv (Algebra.TensorProduct.congr eA.toAlgEquiv eB.toAlgEquiv) (fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      change eA (star a) ⊗ₜ[ℂ] eB (star b) = star (eA a ⊗ₜ[ℂ] eB b)
      rw [map_star, map_star, TensorProduct.star_tmul]
    | add t₁ t₂ ht₁ ht₂ =>
      rw [star_add, map_add, map_add, star_add, ht₁, ht₂])

variable {A B : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]

/-- Canonical `FiniteDimCStarAlg` instance on the tensor product $A \otimes_{\mathbb{C}} B$ of two
finite-dimensional $C^*$-algebras. -/
instance instFiniteDimCStarAlgTensor : FiniteDimCStarAlg (A ⊗[ℂ] B) where
  numBlocks := FiniteDimCStarAlg.numBlocks (A := A) * FiniteDimCStarAlg.numBlocks (A := B)
  blockDim := multiMatrixTensorBlockDim
    (FiniteDimCStarAlg.blockDim (A := A)) (FiniteDimCStarAlg.blockDim (A := B))
  equivMultiMatrix :=
    (tensorStarAlgEquivCongr FiniteDimCStarAlg.equivMultiMatrix
      FiniteDimCStarAlg.equivMultiMatrix).trans
      (multiMatrixTensorStarAlgEquiv _ _)

/-- The canonical trace on $A \otimes_{\mathbb{C}} B$ evaluates on pure tensors as
$\mathrm{tr}(a \otimes b) = \mathrm{tr}(a)\,\mathrm{tr}(b)$. -/
@[simp, grind =]
theorem algTrace_tmul (a : A) (b : B) : algTrace (a ⊗ₜ[ℂ] b) = algTrace a * algTrace b := by
  rw [algTrace_def, algTrace_def, algTrace_def, multiMatrixTrace_apply, multiMatrixTrace_apply,
    multiMatrixTrace_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finProdFinEquiv (m := FiniteDimCStarAlg.numBlocks (A := A))
    (n := FiniteDimCStarAlg.numBlocks (A := B))).symm _ _ fun z ↦ ?_
  have h1 : FiniteDimCStarAlg.equivMultiMatrix (a ⊗ₜ[ℂ] b) z =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (FiniteDimCStarAlg.equivMultiMatrix a (finProdFinEquiv.symm z).1 ⊗ₖ
          FiniteDimCStarAlg.equivMultiMatrix b (finProdFinEquiv.symm z).2) :=
    multiMatrixLeftHom_mul_rightHom _ _ _ _ z
  rw [h1, trace_matrix_reindex, Matrix.trace_kronecker]

end TensorInstance

end Papers.arxiv_2202_03607
