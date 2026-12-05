module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ying Zhao, "Skew constacyclic codes over a class of finite commutative semisimple rings",
arXiv:2205.08964 (v1, 2022), https://arxiv.org/abs/2205.08964.
Original paper copyright (c) 2022 Ying Zhao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2205_08964.RingAutomorphisms
public import Papers.arxiv_2205_08964.RingCodeDecomposition
public import Papers.arxiv_2205_08964.SkewConstacyclicOverField

import Mathlib.Tactic.FinCases

/-!
# Homomorphism Images of Linear Codes over Product Rings

Formalization of Section 5 (`Image.tex`, lines 1–251) of Ying Zhao's *"Skew constacyclic codes
over a class of finite commutative semisimple rings"* (`arXiv:2205.08964v1`), establishing:

1. **Dimension and cardinality of the Gray image** (`Image.tex`, Proposition 5.1, lines 8–10):
   `Papers.arxiv_2205_08964.codeDecompPiLinearEquiv`,
   `Papers.arxiv_2205_08964.finrank_phiCode`,
   `Papers.arxiv_2205_08964.card_phiCode`,
   `Papers.arxiv_2205_08964.hammingMinDist_phiCode_of_ne_bot`,
   `Papers.arxiv_2205_08964.mem_phiCode_iff_forall_componentCode`.
2. **Linear isomorphism `η_M` via Kronecker product** (`Image.tex`, lines 18–46):
   `Papers.arxiv_2205_08964.etaMap`, `Papers.arxiv_2205_08964.etaMap_apply`,
   `Papers.arxiv_2205_08964.etaMap_block_apply`,
   `Papers.arxiv_2205_08964.etaMap_one_eq_phiEquiv`, `Papers.arxiv_2205_08964.etaMap_mul`,
   `Papers.arxiv_2205_08964.etaMap_eq_vecMul_kronecker`,
   `Papers.arxiv_2205_08964.etaEquiv`, `Papers.arxiv_2205_08964.etaCode`,
   `Papers.arxiv_2205_08964.etaCode_one_eq_phiCode`.
3. **Euclidean duality under `φ` and `η_M`** (`Image.tex`, Lemma 5.2 `\label{lem:dualofimage}` and
   Theorem 5.3, lines 48–79):
   `Papers.arxiv_2205_08964.phiEquiv_dotProduct`,
   `Papers.arxiv_2205_08964.phiCode_euclideanDual`,
   `Papers.arxiv_2205_08964.isSelfDual_iff_isSelfDual_phiCode`,
   `Papers.arxiv_2205_08964.etaCode_euclideanDual_of_mul_transpose_eq`,
   `Papers.arxiv_2205_08964.isSelfDual_iff_isSelfDual_etaCode_of_mul_transpose_eq`.
4. **Matrix product codes and Plotkin `(u | u + v)` construction** (`Image.tex`, Definition 5.4,
   Proposition 5.5, Remark 5.2, and Example 5.3 `\label{ex:PlotkinSum}`, lines 82–106):
   `Papers.arxiv_2205_08964.matrixProductMap`,
   `Papers.arxiv_2205_08964.matrixProductCode`,
   `Papers.arxiv_2205_08964.mem_matrixProductCode_iff`,
   `Papers.arxiv_2205_08964.etaCode_eq_matrixProductCode`,
   `Papers.arxiv_2205_08964.finrank_etaCode_of_isUnit`,
   `Papers.arxiv_2205_08964.plotkinSumMap`, `Papers.arxiv_2205_08964.plotkinSumCode`,
   `Papers.arxiv_2205_08964.mem_plotkinSumCode_iff`,
   `Papers.arxiv_2205_08964.isUnit_plotkinMatrix`,
   `Papers.arxiv_2205_08964.etaCode_plotkinMatrix_eq_plotkinSumCode`.
5. **Vandermonde constacyclic-to-cyclic equivalence and Zhu et al. specialization** (`Image.tex`,
   `\eqref{eq:specialmat}`, Theorem 5.6 `\label{thm:skewtocyclic}`, Example 5.6, and Remark 5.7,
   lines 185–222):
   `Papers.arxiv_2205_08964.diagVandermondeMatrix`,
   `Papers.arxiv_2205_08964.diagVandermondeMatrix_apply`,
   `Papers.arxiv_2205_08964.isUnit_diagVandermondeMatrix`,
   `Papers.arxiv_2205_08964.isConstacyclicCode_inv_iff_isCyclicCode_etaCode`,
   `Papers.arxiv_2205_08964.isCyclicCode_etaCode_of_isConstacyclicCode_inv`,
   `Papers.arxiv_2205_08964.isSkewConstacyclicCode_inv_iff_isCyclicCode_etaCode`,
   `Papers.arxiv_2205_08964.zhuConstacyclicToCyclic`.
6. **Surjective homomorphism `Ψ` and cyclic–negacyclic sum** (`Image.tex`, Propositions 5.7 and
   5.8, lines 224–251):
   `Papers.arxiv_2205_08964.psiMap`, `Papers.arxiv_2205_08964.psiMap_apply`,
   `Papers.arxiv_2205_08964.psiMap_surjective`, `Papers.arxiv_2205_08964.psiCode`,
   `Papers.arxiv_2205_08964.psiCode_eq_iSup`,
   `Papers.arxiv_2205_08964.psiCode_assembleCode_two`,
   `Papers.arxiv_2205_08964.hammingMinDist_psiCode_le`,
   `Papers.arxiv_2205_08964.psiCode_eq_reindex_matrixProductCode`,
   `Papers.arxiv_2205_08964.disjoint_cyclic_negacyclic_of_finrank_add_le`,
   `Papers.arxiv_2205_08964.finrank_psiCode_cyclic_negacyclic`,
   `Papers.arxiv_2205_08964.disjoint_and_finrank_psiCode_of_isCyclic_isNegacyclic`,
   `Papers.arxiv_2205_08964.isConstacyclicCode_assembleCode_cyclic_negacyclic`.

## Source correspondence

- `Image.tex` (`arXiv:2205.08964v1`, Section 5.1 & Section 5.2,
  lines 1–251).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_08964

open Finset Matrix TauCeti

/-! ### 1. Dimension and minimum distance of the Gray image -/

section GrayDimension

/-- The `F`-linear isomorphism identifying the product `∀ j : Fin t, Ccomp j` of component codes
with `(assembleCode Ccomp).restrictScalars F`. -/
def codeDecompPiLinearEquiv (F : Type*) [CommRing F] (t n : ℕ)
    (Ccomp : Fin t → LinearCode F (Fin n)) :
    (∀ j : Fin t, Ccomp j) ≃ₗ[F] (assembleCode Ccomp).restrictScalars F where
  toFun v := ⟨fun i j ↦ (v j : Fin n → F) i, (mem_assembleCode_iff Ccomp _).mpr fun j ↦ (v j).2⟩
  invFun x := fun j ↦ ⟨fun i ↦ x.1 i j, (mem_assembleCode_iff Ccomp x.1).mp x.2 j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `codeDecompPiLinearEquiv`. -/
@[simp]
theorem codeDecompPiLinearEquiv_apply (F : Type*) [CommRing F] (t n : ℕ)
    (Ccomp : Fin t → LinearCode F (Fin n)) (v : ∀ j : Fin t, Ccomp j) (i : Fin n) (j : Fin t) :
    (codeDecompPiLinearEquiv F t n Ccomp v : Fin n → (Fin t → F)) i j =
      (v j : Fin n → F) i :=
  rfl

/-- Inverse evaluation of `codeDecompPiLinearEquiv`. -/
@[simp]
theorem codeDecompPiLinearEquiv_symm_apply (F : Type*) [CommRing F] (t n : ℕ)
    (Ccomp : Fin t → LinearCode F (Fin n)) (x : (assembleCode Ccomp).restrictScalars F)
    (j : Fin t) (i : Fin n) :
    ((codeDecompPiLinearEquiv F t n Ccomp).symm x j : Fin n → F) i = (x : Fin n → Fin t → F) i j :=
  rfl

/-- The `F`-dimension of `(assembleCode Ccomp).restrictScalars F` equals the sum of the
`F`-dimensions of the component codes `Ccomp j`. -/
theorem finrank_restrictScalars_assembleCode {F : Type*} [Field F] {t n : ℕ}
    (Ccomp : Fin t → LinearCode F (Fin n)) :
    Module.finrank F ((assembleCode Ccomp).restrictScalars F) =
      ∑ j : Fin t, Module.finrank F (Ccomp j) := by
  rw [← (codeDecompPiLinearEquiv F t n Ccomp).finrank_eq, Module.finrank_pi_fintype]

/-- The `F`-dimension of `C.restrictScalars F` equals the sum of the `F`-dimensions of its
component codes `componentCode C j`. -/
theorem finrank_restrictScalars_eq_sum {F : Type*} [Field F] {t n : ℕ}
    (C : LinearCode (Fin t → F) (Fin n)) :
    Module.finrank F (C.restrictScalars F) =
      ∑ j : Fin t, Module.finrank F (componentCode C j) := by
  conv_lhs => rw [← assembleCode_componentCode C]
  exact finrank_restrictScalars_assembleCode (componentCode C)

/-- The `F`-dimension of the Gray image `phiCode F C` equals the sum of the `F`-dimensions of
the component codes `componentCode C j`. -/
theorem finrank_phiCode {F : Type*} [Field F] {t n : ℕ}
    (C : LinearCode (Fin t → F) (Fin n)) :
    Module.finrank F (phiCode F C) = ∑ j : Fin t, Module.finrank F (componentCode C j) := by
  have heq : Module.finrank F (phiCode F C) = Module.finrank F (C.restrictScalars F) :=
    ((phiEquiv F t n).submoduleMap (C.restrictScalars F)).symm.finrank_eq
  exact heq.trans (finrank_restrictScalars_eq_sum C)

/-- The cardinality of the Gray image `phiCode F C` equals
`Nat.card F ^ (∑ j : Fin t, Module.finrank F (componentCode C j))`. -/
theorem card_phiCode {F : Type*} [Field F] {t n : ℕ}
    (C : LinearCode (Fin t → F) (Fin n)) :
    Nat.card (phiCode F C) =
      Nat.card F ^ (∑ j : Fin t, Module.finrank F (componentCode C j)) := by
  rw [Module.natCard_eq_pow_finrank (K := F), finrank_phiCode]

/-- When `t` is positive and every component code `componentCode C j` is nonzero, the minimum
Hamming distance of `phiCode F C` equals the minimum of `Set.hammingMinDist (componentCode C j)`
over `j : Fin t`. -/
theorem hammingMinDist_phiCode_of_ne_bot {F : Type*} [CommRing F] [DecidableEq F] {t n : ℕ}
    [NeZero t] (C : LinearCode (Fin t → F) (Fin n))
    (hne : ∀ j : Fin t, componentCode C j ≠ ⊥) :
    Set.hammingMinDist (phiCode F C : Set (Fin (t * n) → F)) =
      Finset.univ.inf' Finset.univ_nonempty
        fun j ↦ Set.hammingMinDist (componentCode C j : Set (Fin n → F)) := by
  rw [hammingMinDist_phiCode]
  conv_lhs => rw [← assembleCode_componentCode C]
  exact grayMinDist_assembleCode_of_ne_bot F (componentCode C) hne

/-- Membership in the Gray image `phiCode F C` holds if and only if each coordinate block
`fun i ↦ y (finProdFinEquiv (j, i))` belongs to `componentCode C j`. -/
theorem mem_phiCode_iff_forall_componentCode {F : Type*} [CommRing F] {t n : ℕ}
    (C : LinearCode (Fin t → F) (Fin n)) (y : Fin (t * n) → F) :
    y ∈ phiCode F C ↔
      ∀ j : Fin t, (fun i ↦ y (finProdFinEquiv (j, i))) ∈ componentCode C j := by
  rw [mem_phiCode_iff]
  conv_lhs => rw [← assembleCode_componentCode C, mem_assembleCode_iff]
  rfl

end GrayDimension

/-! ### 2. Homomorphism and isomorphism `η_M` -/

section EtaHomomorphism

/-- The `F`-linear map `η_M : (Fin n → (Fin t → F)) →ₗ[F] (Fin (t * n) → F)` associated to a
`t × t` matrix `M` over `F`, sending `x` to the concatenation of blocks
`∑ k : Fin t, M k j • (fun i ↦ x i k)` for `j : Fin t`. -/
def etaMap (F : Type*) [CommRing F] {t n : ℕ} (M : Matrix (Fin t) (Fin t) F) :
    (Fin n → (Fin t → F)) →ₗ[F] (Fin (t * n) → F) where
  toFun x idx :=
    let p := finProdFinEquiv.symm idx
    ∑ k : Fin t, x p.2 k * M k p.1
  map_add' x y := funext fun idx ↦ by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := funext fun idx ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

/-- Definitional unfolding of `etaMap`. -/
theorem etaMap_def (F : Type*) [CommRing F] {t n : ℕ} (M : Matrix (Fin t) (Fin t) F)
    (x : Fin n → (Fin t → F)) :
    etaMap F M x = fun idx ↦
      let p := finProdFinEquiv.symm idx
      ∑ k : Fin t, x p.2 k * M k p.1 :=
  rfl

/-- Coordinate evaluation of `etaMap F M`. -/
@[simp, grind =]
theorem etaMap_apply (F : Type*) [CommRing F] {t n : ℕ} (M : Matrix (Fin t) (Fin t) F)
    (x : Fin n → (Fin t → F)) (idx : Fin (t * n)) :
    etaMap F M x idx =
      let p := finProdFinEquiv.symm idx
      ∑ k : Fin t, x p.2 k * M k p.1 :=
  rfl

/-- Block-coordinate evaluation of `etaMap F M` at `(j, i) : Fin t × Fin n`. -/
theorem etaMap_block_apply (F : Type*) [CommRing F] {t n : ℕ} (M : Matrix (Fin t) (Fin t) F)
    (x : Fin n → (Fin t → F)) (j : Fin t) (i : Fin n) :
    etaMap F M x (finProdFinEquiv (j, i)) = ∑ k : Fin t, M k j * x i k := by
  simp [etaMap_apply, mul_comm]

/-- For the identity matrix `1`, `etaMap F 1` coincides with `(phiEquiv F t n).toLinearMap`. -/
@[simp]
theorem etaMap_one_eq_phiEquiv (F : Type*) [CommRing F] (t n : ℕ) :
    etaMap F (1 : Matrix (Fin t) (Fin t) F) = (phiEquiv F t n).toLinearMap := by
  ext x idx
  simp [etaMap_apply, phiEquiv_apply, Matrix.one_apply]

/-- Composition formula for `etaMap` with respect to matrix multiplication `M * N`. -/
theorem etaMap_mul (F : Type*) [CommRing F] {t n : ℕ} (M N : Matrix (Fin t) (Fin t) F)
    (x : Fin n → (Fin t → F)) :
    etaMap F (M * N) x = etaMap F N ((phiEquiv F t n).symm (etaMap F M x)) := by
  ext idx
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp only [etaMap_apply, Equiv.symm_apply_apply, Matrix.mul_apply, phiEquiv_symm_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Kronecker-product representation `η_M(x) = φ(x) (M ⊗ I_n)`. -/
theorem etaMap_eq_vecMul_kronecker (F : Type*) [CommRing F] {t n : ℕ}
    (M : Matrix (Fin t) (Fin t) F) (x : Fin n → (Fin t → F)) :
    etaMap F M x =
      Matrix.vecMul (phiEquiv F t n x)
        (Matrix.reindex finProdFinEquiv finProdFinEquiv
          (Matrix.kronecker M (1 : Matrix (Fin n) (Fin n) F))) := by
  ext idx
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [etaMap_apply, Matrix.vecMul, dotProduct]
  dsimp only
  rw [Equiv.symm_apply_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [phiEquiv_apply, Equiv.symm_apply_apply, Matrix.reindex_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [hi']
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- When `M` is an invertible `t × t` matrix (`IsUnit M`), `etaMap F M` upgrades to an `F`-linear
equivalence `(Fin n → (Fin t → F)) ≃ₗ[F] (Fin (t * n) → F)`. -/
noncomputable def etaEquiv (F : Type*) [CommRing F] {t n : ℕ} (M : Matrix (Fin t) (Fin t) F)
    (hM : IsUnit M) : (Fin n → (Fin t → F)) ≃ₗ[F] (Fin (t * n) → F) where
  toLinearMap := etaMap F M
  invFun y := (phiEquiv F t n).symm (etaMap F M⁻¹ ((phiEquiv F t n).symm y))
  left_inv x := by
    change (phiEquiv F t n).symm (etaMap F M⁻¹ ((phiEquiv F t n).symm (etaMap F M x))) = x
    rw [← etaMap_mul, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
      etaMap_one_eq_phiEquiv]
    exact (phiEquiv F t n).symm_apply_apply x
  right_inv y := by
    change etaMap F M ((phiEquiv F t n).symm (etaMap F M⁻¹ ((phiEquiv F t n).symm y))) = y
    rw [← etaMap_mul, Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
      etaMap_one_eq_phiEquiv]
    exact (phiEquiv F t n).apply_symm_apply y

/-- Definitional unfolding of `etaEquiv`. -/
theorem etaEquiv_def (F : Type*) [CommRing F] {t n : ℕ} (M : Matrix (Fin t) (Fin t) F)
    (hM : IsUnit M) :
    etaEquiv F M hM =
      { toLinearMap := etaMap F M
        invFun := fun y ↦ (phiEquiv F t n).symm (etaMap F M⁻¹ ((phiEquiv F t n).symm y))
        left_inv := (etaEquiv F M hM).left_inv
        right_inv := (etaEquiv F M hM).right_inv } :=
  rfl

/-- Forward evaluation of `etaEquiv F M hM`. -/
@[simp, grind =]
theorem etaEquiv_apply (F : Type*) [CommRing F] {t n : ℕ} (M : Matrix (Fin t) (Fin t) F)
    (hM : IsUnit M) (x : Fin n → (Fin t → F)) :
    etaEquiv F M hM x = etaMap F M x :=
  rfl

/-- Inverse evaluation of `etaEquiv F M hM`. -/
@[simp, grind =]
theorem etaEquiv_symm_apply (F : Type*) [CommRing F] {t n : ℕ} (M : Matrix (Fin t) (Fin t) F)
    (hM : IsUnit M) (y : Fin (t * n) → F) :
    (etaEquiv F M hM).symm y =
      (phiEquiv F t n).symm (etaMap F M⁻¹ ((phiEquiv F t n).symm y)) :=
  rfl

/-- The `F`-linear code of length `t * n` obtained as the image of a linear code `C` of length `n`
over `Fin t → F` under `etaMap F M`. -/
def etaCode (F : Type*) [CommRing F] {t n : ℕ} (M : Matrix (Fin t) (Fin t) F)
    (C : LinearCode (Fin t → F) (Fin n)) : LinearCode F (Fin (t * n)) :=
  (C.restrictScalars F).map (etaMap F M)

/-- Definitional unfolding of `etaCode`. -/
theorem etaCode_def (F : Type*) [CommRing F] {t n : ℕ} (M : Matrix (Fin t) (Fin t) F)
    (C : LinearCode (Fin t → F) (Fin n)) :
    etaCode F M C = (C.restrictScalars F).map (etaMap F M) :=
  rfl

/-- Existential characterization of membership in `etaCode F M C`. -/
theorem mem_etaCode_iff_exists (F : Type*) [CommRing F] {t n : ℕ}
    (M : Matrix (Fin t) (Fin t) F) (C : LinearCode (Fin t → F) (Fin n))
    (y : Fin (t * n) → F) :
    y ∈ etaCode F M C ↔ ∃ x ∈ C, etaMap F M x = y :=
  Submodule.mem_map

/-- When `M` is invertible (`hM : IsUnit M`), membership in `etaCode F M C` is equivalent to
membership of `(etaEquiv F M hM).symm y` in `C`. -/
theorem mem_etaCode_iff (F : Type*) [CommRing F] {t n : ℕ} (M : Matrix (Fin t) (Fin t) F)
    (hM : IsUnit M) (C : LinearCode (Fin t → F) (Fin n)) (y : Fin (t * n) → F) :
    y ∈ etaCode F M C ↔ (etaEquiv F M hM).symm y ∈ C := by
  rw [etaCode_def, show etaMap F M = (etaEquiv F M hM).toLinearMap from rfl,
    Submodule.mem_map_equiv]
  rfl

/-- For the identity matrix `1`, `etaCode F 1 C` equals the Gray image `phiCode F C`. -/
@[simp]
theorem etaCode_one_eq_phiCode (F : Type*) [CommRing F] {t n : ℕ}
    (C : LinearCode (Fin t → F) (Fin n)) :
    etaCode F (1 : Matrix (Fin t) (Fin t) F) C = phiCode F C := by
  rw [etaCode_def, etaMap_one_eq_phiEquiv, phiCode_def]

end EtaHomomorphism

/-! ### 3. Euclidean duals under `φ` and `η_M` -/

section DualUnderHomomorphisms

/-- The Gray isomorphism `phiEquiv` preserves Euclidean dot products as the sum of the
componentwise dot products. -/
theorem phiEquiv_dotProduct (F : Type*) [CommSemiring F] (t n : ℕ)
    (x y : Fin n → (Fin t → F)) :
    phiEquiv F t n x ⬝ᵥ phiEquiv F t n y =
      ∑ j : Fin t, (fun i ↦ x i j) ⬝ᵥ (fun i ↦ y i j) := by
  simp only [dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [phiEquiv_apply]

private lemma phiEquiv_dotProduct_eq_sum_apply {F : Type*} [CommSemiring F] (t n : ℕ)
    (x y : Fin n → (Fin t → F)) :
    phiEquiv F t n x ⬝ᵥ phiEquiv F t n y = ∑ j : Fin t, (x ⬝ᵥ y) j := by
  rw [phiEquiv_dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [dotProduct, Finset.sum_apply]

/-- The Gray image commutes with Euclidean duality: `φ(C^\perp) = φ(C)^\perp`. -/
theorem phiCode_euclideanDual {F : Type*} [CommRing F] {t n : ℕ}
    (C : LinearCode (Fin t → F) (Fin n)) :
    phiCode F (Submodule.euclideanDual C) = Submodule.euclideanDual (phiCode F C) := by
  ext z
  obtain ⟨y, rfl⟩ := (phiEquiv F t n).surjective z
  rw [mem_phiCode_iff, LinearEquiv.symm_apply_apply, Submodule.mem_euclideanDual,
    Submodule.mem_euclideanDual]
  constructor
  · intro hy w hw
    obtain ⟨x, rfl⟩ := (phiEquiv F t n).surjective w
    rw [mem_phiCode_iff, LinearEquiv.symm_apply_apply] at hw
    rw [phiEquiv_dotProduct_eq_sum_apply, hy x hw]
    simp
  · intro hy x hx
    ext j
    rw [Pi.zero_apply]
    let xj : Fin n → (Fin t → F) := (Pi.single j (1 : F) : Fin t → F) • x
    have hxj_mem : xj ∈ C := C.smul_mem (Pi.single j (1 : F)) hx
    have hphi_mem : phiEquiv F t n xj ∈ phiCode F C := by
      rw [mem_phiCode_iff, LinearEquiv.symm_apply_apply]
      exact hxj_mem
    have hdot := hy (phiEquiv F t n xj) hphi_mem
    rw [phiEquiv_dotProduct_eq_sum_apply] at hdot
    have hterm : ∀ j' : Fin t, (xj ⬝ᵥ y) j' = if j' = j then (x ⬝ᵥ y) j else 0 := by
      intro j'
      by_cases hj' : j' = j
      · subst hj'
        simp [xj, dotProduct, Finset.sum_apply]
      · simp [xj, dotProduct, Finset.sum_apply, hj']
    simpa [hterm] using hdot

/-- A linear code `C` over `Fin t → F` is self-dual if and only if its Gray image `phiCode F C`
is self-dual. -/
theorem isSelfDual_iff_isSelfDual_phiCode {F : Type*} [CommRing F] {t n : ℕ}
    (C : LinearCode (Fin t → F) (Fin n)) :
    C.IsSelfDual ↔ (phiCode F C).IsSelfDual := by
  rw [Submodule.isSelfDual_iff, Submodule.isSelfDual_iff]
  constructor
  · intro h
    rw [← phiCode_euclideanDual, ← h]
  · intro h
    rw [← phiCode_euclideanDual] at h
    have hres := Submodule.map_injective_of_injective (phiEquiv F t n).injective h
    ext x
    exact Submodule.ext_iff.mp hres x

/-- If `M * Mᵀ = c • 1`, then `etaMap F M` scales the Euclidean dot product by `c`. -/
theorem etaMap_dotProduct_of_mul_transpose_eq {F : Type*} [CommRing F] {t n : ℕ}
    (M : Matrix (Fin t) (Fin t) F) (c : F)
    (hMM : M * Mᵀ = c • (1 : Matrix (Fin t) (Fin t) F))
    (x y : Fin n → (Fin t → F)) :
    etaMap F M x ⬝ᵥ etaMap F M y = c * (phiEquiv F t n x ⬝ᵥ phiEquiv F t n y) := by
  simp only [dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have h1 : (∑ j : Fin t, ∑ i : Fin n,
      etaMap F M x (finProdFinEquiv (j, i)) * etaMap F M y (finProdFinEquiv (j, i))) =
      ∑ i : Fin n, ∑ k₁ : Fin t, ∑ k₂ : Fin t,
        x i k₁ * y i k₂ * (M * Mᵀ) k₁ k₂ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [etaMap_block_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.transpose_apply]
    ring
  rw [h1, hMM]
  have h2 : (∑ i : Fin n, ∑ k₁ : Fin t, ∑ k₂ : Fin t,
      x i k₁ * y i k₂ * (c • (1 : Matrix (Fin t) (Fin t) F)) k₁ k₂) =
      c * (∑ j : Fin t, ∑ i : Fin n, x i j * y i j) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single k₁]
    · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
      ring
    · intro k₂ _ hk₂
      simp [hk₂.symm]
    · intro hk₁
      exact absurd (Finset.mem_univ k₁) hk₁
  rw [h2]
  congr 1
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [phiEquiv_apply]

/-- A matrix `M` satisfying `M * Mᵀ = (k : F) • 1` for a unit `k : Fˣ` is invertible. -/
theorem isUnit_of_mul_transpose_eq_unit_smul {F : Type*} [CommRing F] {t : ℕ}
    (M : Matrix (Fin t) (Fin t) F) (k : Fˣ)
    (hMM : M * Mᵀ = (k : F) • (1 : Matrix (Fin t) (Fin t) F)) :
    IsUnit M := by
  have hmul : M * (((k⁻¹ : Fˣ) : F) • Mᵀ) = 1 := by
    rw [Matrix.mul_smul, hMM, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have hdet : M.det * (((k⁻¹ : Fˣ) : F) • Mᵀ).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_exists_inv.mpr ⟨_, hdet⟩)

/-- If `M * Mᵀ = (k : F) • 1` for a unit `k : Fˣ`, then `etaCode F M` commutes with Euclidean
duality: `η_M(C^\perp) = η_M(C)^\perp`. -/
theorem etaCode_euclideanDual_of_mul_transpose_eq {F : Type*} [CommRing F] {t n : ℕ}
    (C : LinearCode (Fin t → F) (Fin n)) (M : Matrix (Fin t) (Fin t) F) (k : Fˣ)
    (hMM : M * Mᵀ = (k : F) • (1 : Matrix (Fin t) (Fin t) F)) :
    etaCode F M (Submodule.euclideanDual C) = Submodule.euclideanDual (etaCode F M C) := by
  have hM : IsUnit M := isUnit_of_mul_transpose_eq_unit_smul M k hMM
  ext z
  obtain ⟨y, rfl⟩ := (etaEquiv F M hM).surjective z
  have hmem : y ∈ Submodule.euclideanDual C ↔
      phiEquiv F t n y ∈ Submodule.euclideanDual (phiCode F C) := by
    rw [← phiCode_euclideanDual, mem_phiCode_iff, LinearEquiv.symm_apply_apply]
  rw [mem_etaCode_iff F M hM, LinearEquiv.symm_apply_apply, hmem,
    Submodule.mem_euclideanDual, Submodule.mem_euclideanDual]
  constructor
  · intro hy w hw
    obtain ⟨x, rfl⟩ := (etaEquiv F M hM).surjective w
    rw [mem_etaCode_iff F M hM, LinearEquiv.symm_apply_apply] at hw
    rw [etaEquiv_apply, etaEquiv_apply, etaMap_dotProduct_of_mul_transpose_eq M (k : F) hMM]
    have hphi : phiEquiv F t n x ∈ phiCode F C := by
      rw [mem_phiCode_iff, LinearEquiv.symm_apply_apply]
      exact hw
    rw [hy (phiEquiv F t n x) hphi, mul_zero]
  · intro hy w hw
    obtain ⟨x, rfl⟩ := (phiEquiv F t n).surjective w
    rw [mem_phiCode_iff, LinearEquiv.symm_apply_apply] at hw
    have heta : etaMap F M x ∈ etaCode F M C := by
      rw [← etaEquiv_apply F M hM, mem_etaCode_iff F M hM, LinearEquiv.symm_apply_apply]
      exact hw
    have hdot := hy (etaMap F M x) heta
    rw [etaEquiv_apply, etaMap_dotProduct_of_mul_transpose_eq M (k : F) hMM] at hdot
    exact k.isUnit.mul_right_eq_zero.mp hdot

/-- If `M * Mᵀ = (k : F) • 1` for a unit `k : Fˣ`, then a linear code `C` over `Fin t → F` is
self-dual if and only if `etaCode F M C` is self-dual. -/
theorem isSelfDual_iff_isSelfDual_etaCode_of_mul_transpose_eq {F : Type*} [CommRing F] {t n : ℕ}
    (C : LinearCode (Fin t → F) (Fin n)) (M : Matrix (Fin t) (Fin t) F) (k : Fˣ)
    (hMM : M * Mᵀ = (k : F) • (1 : Matrix (Fin t) (Fin t) F)) :
    C.IsSelfDual ↔ (etaCode F M C).IsSelfDual := by
  have hM : IsUnit M := isUnit_of_mul_transpose_eq_unit_smul M k hMM
  rw [Submodule.isSelfDual_iff, Submodule.isSelfDual_iff]
  constructor
  · intro h
    rw [← etaCode_euclideanDual_of_mul_transpose_eq C M k hMM, ← h]
  · intro h
    rw [← etaCode_euclideanDual_of_mul_transpose_eq C M k hMM] at h
    have hres := Submodule.map_injective_of_injective (etaEquiv F M hM).injective h
    ext x
    exact Submodule.ext_iff.mp hres x

end DualUnderHomomorphisms

/-! ### 4. Matrix product codes and Plotkin `(u | u + v)` construction -/

section MatrixProductAndPlotkin

/-- The `F`-linear map `(Fin u → (Fin n → F)) →ₗ[F] (Fin (v * n) → F)` sending a tuple
`(c_0, …, c_{u-1})` of length-`n` words to the concatenation of blocks
`∑ k : Fin u, A k j • c_k` for `j : Fin v`. -/
def matrixProductMap (F : Type*) [CommRing F] {u v n : ℕ} (A : Matrix (Fin u) (Fin v) F) :
    (Fin u → (Fin n → F)) →ₗ[F] (Fin (v * n) → F) where
  toFun c idx :=
    let p := finProdFinEquiv.symm idx
    ∑ k : Fin u, A k p.1 * c k p.2
  map_add' c₁ c₂ := funext fun idx ↦ by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a c := funext fun idx ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum, RingHom.id_apply]

/-- Coordinate evaluation of `matrixProductMap`. -/
@[simp, grind =]
theorem matrixProductMap_apply (F : Type*) [CommRing F] {u v n : ℕ}
    (A : Matrix (Fin u) (Fin v) F) (c : Fin u → (Fin n → F)) (idx : Fin (v * n)) :
    matrixProductMap F A c idx =
      let p := finProdFinEquiv.symm idx
      ∑ k : Fin u, A k p.1 * c k p.2 :=
  rfl

/-- The matrix product code `[C_0, …, C_{u-1}] · A` over `F` of length `v * n`. -/
def matrixProductCode {F : Type*} [CommRing F] {u v n : ℕ}
    (Ccomp : Fin u → LinearCode F (Fin n)) (A : Matrix (Fin u) (Fin v) F) :
    LinearCode F (Fin (v * n)) :=
  (Submodule.pi Set.univ fun k : Fin u ↦ Ccomp k).map (matrixProductMap F A)

/-- Definitional unfolding of `matrixProductCode`. -/
theorem matrixProductCode_def {F : Type*} [CommRing F] {u v n : ℕ}
    (Ccomp : Fin u → LinearCode F (Fin n)) (A : Matrix (Fin u) (Fin v) F) :
    matrixProductCode Ccomp A =
      (Submodule.pi Set.univ fun k : Fin u ↦ Ccomp k).map (matrixProductMap F A) :=
  rfl

/-- Characterization of membership in `matrixProductCode Ccomp A`. -/
theorem mem_matrixProductCode_iff {F : Type*} [CommRing F] {u v n : ℕ}
    (Ccomp : Fin u → LinearCode F (Fin n)) (A : Matrix (Fin u) (Fin v) F)
    (y : Fin (v * n) → F) :
    y ∈ matrixProductCode Ccomp A ↔
      ∃ c : Fin u → (Fin n → F), (∀ k : Fin u, c k ∈ Ccomp k) ∧
        ∀ j : Fin v, ∀ i : Fin n, y (finProdFinEquiv (j, i)) = ∑ k : Fin u, A k j * c k i := by
  rw [matrixProductCode_def, Submodule.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c, fun k ↦ hc k (Set.mem_univ k), fun j i ↦ ?_⟩
    simp
  · rintro ⟨c, hc, hy⟩
    refine ⟨c, fun k _ ↦ hc k, ?_⟩
    ext idx
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
    simpa using (hy j i).symm

/-- For any `t × t` matrix `M`, `etaCode F M C` coincides with the matrix product code
`[componentCode C 0, …, componentCode C (t - 1)] · M`. -/
theorem etaCode_eq_matrixProductCode {F : Type*} [CommRing F] {t n : ℕ}
    (C : LinearCode (Fin t → F) (Fin n)) (M : Matrix (Fin t) (Fin t) F) :
    etaCode F M C = matrixProductCode (componentCode C) M := by
  ext y
  rw [mem_etaCode_iff_exists, mem_matrixProductCode_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun k i ↦ x i k, fun k ↦ (mem_componentCode_iff_exists C k _).mpr ⟨x, hx, fun _ ↦ rfl⟩,
      fun j i ↦ etaMap_block_apply F M x j i⟩
  · rintro ⟨c, hc, hy⟩
    let x : Fin n → (Fin t → F) := fun i k ↦ c k i
    have hx : x ∈ C := by
      rw [← assembleCode_componentCode C, mem_assembleCode_iff]
      exact hc
    refine ⟨x, hx, ?_⟩
    ext idx
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
    rw [etaMap_block_apply, hy j i]

/-- When `M` is invertible (`hM : IsUnit M`), the `F`-dimension of `etaCode F M C` equals the sum
of the `F`-dimensions of the component codes `componentCode C j`. -/
theorem finrank_etaCode_of_isUnit {F : Type*} [Field F] {t n : ℕ}
    (C : LinearCode (Fin t → F) (Fin n)) {M : Matrix (Fin t) (Fin t) F} (hM : IsUnit M) :
    Module.finrank F (etaCode F M C) = ∑ j : Fin t, Module.finrank F (componentCode C j) := by
  have heq : Module.finrank F (etaCode F M C) = Module.finrank F (C.restrictScalars F) := by
    rw [etaCode_def, show etaMap F M = (etaEquiv F M hM).toLinearMap from rfl]
    exact ((etaEquiv F M hM).submoduleMap (C.restrictScalars F)).symm.finrank_eq
  exact heq.trans (finrank_restrictScalars_eq_sum C)

/-- The `F`-linear Plotkin `(u | u + v)` map `(Fin n → F) × (Fin n → F) →ₗ[F] (Fin (2 * n) → F)`.
-/
def plotkinSumMap (F : Type*) [CommRing F] (n : ℕ) :
    (Fin n → F) × (Fin n → F) →ₗ[F] (Fin (2 * n) → F) where
  toFun uv idx :=
    let p := finProdFinEquiv.symm idx
    if p.1 = 0 then uv.1 p.2 else uv.1 p.2 + uv.2 p.2
  map_add' uv₁ uv₂ := funext fun idx ↦ by
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    split_ifs <;> ring
  map_smul' c uv := funext fun idx ↦ by
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Coordinate evaluation of `plotkinSumMap`. -/
@[simp, grind =]
theorem plotkinSumMap_apply (F : Type*) [CommRing F] (n : ℕ)
    (uv : (Fin n → F) × (Fin n → F)) (idx : Fin (2 * n)) :
    plotkinSumMap F n uv idx =
      let p := finProdFinEquiv.symm idx
      if p.1 = 0 then uv.1 p.2 else uv.1 p.2 + uv.2 p.2 :=
  rfl

/-- The Plotkin `(u | u + v)` sum code of two linear codes `C₁, C₂ : LinearCode F (Fin n)`. -/
def plotkinSumCode {F : Type*} [CommRing F] {n : ℕ} (C₁ C₂ : LinearCode F (Fin n)) :
    LinearCode F (Fin (2 * n)) :=
  (C₁.prod C₂).map (plotkinSumMap F n)

/-- Definitional unfolding of `plotkinSumCode`. -/
theorem plotkinSumCode_def {F : Type*} [CommRing F] {n : ℕ} (C₁ C₂ : LinearCode F (Fin n)) :
    plotkinSumCode C₁ C₂ = (C₁.prod C₂).map (plotkinSumMap F n) :=
  rfl

/-- Membership characterization of the Plotkin `(u | u + v)` sum code `plotkinSumCode C₁ C₂`. -/
theorem mem_plotkinSumCode_iff {F : Type*} [CommRing F] {n : ℕ}
    (C₁ C₂ : LinearCode F (Fin n)) (y : Fin (2 * n) → F) :
    y ∈ plotkinSumCode C₁ C₂ ↔
      ∃ u ∈ C₁, ∃ v ∈ C₂,
        (∀ i : Fin n, y (finProdFinEquiv (0, i)) = u i) ∧
        (∀ i : Fin n, y (finProdFinEquiv (1, i)) = u i + v i) := by
  rw [plotkinSumCode_def, Submodule.mem_map]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    refine ⟨u, hu, v, hv, fun i ↦ ?_, fun i ↦ ?_⟩
    · simp
    · simp
  · rintro ⟨u, hu, v, hv, hy0, hy1⟩
    refine ⟨(u, v), ⟨hu, hv⟩, ?_⟩
    ext idx
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
    fin_cases j
    · simpa using (hy0 i).symm
    · simpa using (hy1 i).symm

/-- The Plotkin matrix `Matrix.of ![![1, 1], ![0, 1]]` is invertible over any commutative ring `F`.
-/
theorem isUnit_plotkinMatrix (F : Type*) [CommRing F] :
    IsUnit (Matrix.of ![![(1 : F), 1], ![0, 1]]) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
  simp

/-- The image of `assembleCode ![C₁, C₂]` under `etaCode` with `Matrix.of ![![1, 1], ![0, 1]]`
coincides with the Plotkin `(u | u + v)` sum code `plotkinSumCode C₁ C₂`. -/
theorem etaCode_plotkinMatrix_eq_plotkinSumCode {F : Type*} [CommRing F] {n : ℕ}
    (C₁ C₂ : LinearCode F (Fin n)) :
    etaCode F (Matrix.of ![![(1 : F), 1], ![0, 1]]) (assembleCode ![C₁, C₂]) =
      plotkinSumCode C₁ C₂ := by
  rw [etaCode_eq_matrixProductCode, componentCode_assembleCode]
  ext y
  rw [mem_matrixProductCode_iff, mem_plotkinSumCode_iff]
  constructor
  · rintro ⟨c, hc, hy⟩
    refine ⟨c 0, hc 0, c 1, hc 1, fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa [Fin.sum_univ_two] using hy 0 i
    · simpa [Fin.sum_univ_two] using hy 1 i
  · rintro ⟨u, hu, v, hv, hy0, hy1⟩
    refine ⟨![u, v], fun k ↦ ?_, fun j i ↦ ?_⟩
    · fin_cases k <;> simpa using ‹_›
    · fin_cases j
      · simpa [Fin.sum_univ_two] using hy0 i
      · simpa [Fin.sum_univ_two] using hy1 i

end MatrixProductAndPlotkin

/-! ### 5. Vandermonde constacyclic-to-cyclic theorem and Zhu et al. specialization -/

section VandermondeSkewToCyclic

/-- The `t × t` weighted Vandermonde matrix `Matrix.diagonal m * Matrix.vandermonde lam` with
`(j, k)`-entry `m j * lam j ^ (k : ℕ)`. -/
def diagVandermondeMatrix (F : Type*) [CommRing F] {t : ℕ} (m lam : Fin t → F) :
    Matrix (Fin t) (Fin t) F :=
  Matrix.diagonal m * Matrix.vandermonde lam

/-- Definitional unfolding of `diagVandermondeMatrix`. -/
theorem diagVandermondeMatrix_def (F : Type*) [CommRing F] {t : ℕ} (m lam : Fin t → F) :
    diagVandermondeMatrix F m lam = Matrix.diagonal m * Matrix.vandermonde lam :=
  rfl

/-- Entry evaluation of `diagVandermondeMatrix`. -/
@[simp, grind =]
theorem diagVandermondeMatrix_apply (F : Type*) [CommRing F] {t : ℕ} (m lam : Fin t → F)
    (j k : Fin t) :
    diagVandermondeMatrix F m lam j k = m j * lam j ^ (k : ℕ) := by
  simp [diagVandermondeMatrix]

/-- Over a field `F`, `diagVandermondeMatrix F m lam` is invertible whenever all weights `m j` are
nonzero and `lam` is injective. -/
theorem isUnit_diagVandermondeMatrix {F : Type*} [Field F] {t : ℕ} {m lam : Fin t → F}
    (hm : ∀ j : Fin t, m j ≠ 0) (hlam : Function.Injective lam) :
    IsUnit (diagVandermondeMatrix F m lam) := by
  rw [diagVandermondeMatrix_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul,
    Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hm j)
    (Matrix.det_vandermonde_ne_zero_iff.mpr hlam)

private lemma val_finProdFinEquiv {t n : ℕ} (k : Fin t) (i : Fin n) :
    (finProdFinEquiv (k, i) : ℕ) = (k : ℕ) * n + (i : ℕ) := by
  simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

private lemma finProdFinEquiv_symm_cyclicShiftPerm {t n : ℕ} [NeZero t] [NeZero n]
    (k : Fin t) (i : Fin n) :
    (cyclicShiftPerm (t * n)).symm (finProdFinEquiv (k, i)) =
      if (i : ℕ) = 0 then finProdFinEquiv ((cyclicShiftPerm t).symm k, (cyclicShiftPerm n).symm i)
      else finProdFinEquiv (k, (cyclicShiftPerm n).symm i) := by
  have ht : 0 < t := NeZero.pos t
  have hn : 0 < n := NeZero.pos n
  have htn : 0 < t * n := Nat.mul_pos ht hn
  have : NeZero (t * n) := ⟨htn.ne'⟩
  split_ifs with hi
  · refine Fin.ext ?_
    rw [cyclicShiftPerm_symm_apply_val, val_finProdFinEquiv, val_finProdFinEquiv,
      cyclicShiftPerm_symm_apply_val, cyclicShiftPerm_symm_apply_val, hi, add_zero, zero_add,
      Nat.mod_eq_of_lt (Nat.sub_lt hn Nat.one_pos)]
    by_cases hk : (k : ℕ) = 0
    · rw [hk, zero_mul, zero_add, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt ht Nat.one_pos)]
      have hval : (t - 1) * n + (n - 1) = t * n - 1 := by
        calc
          (t - 1) * n + (n - 1) = (t - 1) * n + n - 1 := by omega
          _ = t * n - 1 := by rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n ht)]
      rw [hval, Nat.mod_eq_of_lt (Nat.sub_lt htn Nat.one_pos)]
    · have hkpos : 0 < (k : ℕ) := Nat.pos_of_ne_zero hk
      have hkmod : ((k : ℕ) + (t - 1)) % t = (k : ℕ) - 1 := by
        rw [show (k : ℕ) + (t - 1) = ((k : ℕ) - 1) + t by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hkmod]
      have hkn_lt : ((k : ℕ) - 1) * n + (n - 1) < t * n := by
        have hk_le : (k : ℕ) - 1 + 1 ≤ t := by omega
        calc
          ((k : ℕ) - 1) * n + (n - 1) < ((k : ℕ) - 1) * n + n := by omega
          _ = ((k : ℕ) - 1 + 1) * n := by ring
          _ ≤ t * n := Nat.mul_le_mul_right n hk_le
      have hval : (k : ℕ) * n + (t * n - 1) = (((k : ℕ) - 1) * n + (n - 1)) + t * n := by
        have hkn_eq : (k : ℕ) * n = ((k : ℕ) - 1) * n + n := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hkpos]
        omega
      rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt hkn_lt]
  · refine Fin.ext ?_
    have hipos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi
    rw [cyclicShiftPerm_symm_apply_val, val_finProdFinEquiv, val_finProdFinEquiv,
      cyclicShiftPerm_symm_apply_val]
    have himod : ((i : ℕ) + (n - 1)) % n = (i : ℕ) - 1 := by
      rw [show (i : ℕ) + (n - 1) = ((i : ℕ) - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [himod]
    have hlt : (k : ℕ) * n + ((i : ℕ) - 1) < t * n := by
      have hk_le : (k : ℕ) + 1 ≤ t := k.2
      calc
        (k : ℕ) * n + ((i : ℕ) - 1) < (k : ℕ) * n + (i : ℕ) := by omega
        _ < (k : ℕ) * n + n := by omega
        _ = ((k : ℕ) + 1) * n := by ring
        _ ≤ t * n := Nat.mul_le_mul_right n hk_le
    have hval : (k : ℕ) * n + (i : ℕ) + (t * n - 1) =
        ((k : ℕ) * n + ((i : ℕ) - 1)) + t * n := by omega
    rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

private lemma cyclicShift_etaMap_diagVandermonde {F : Type*} [Field F] {t n : ℕ}
    [NeZero t] [NeZero n] (m lam : Fin t → Fˣ) (hlam_pow : ∀ j : Fin t, lam j ^ t = 1)
    (x : Fin n → (Fin t → F)) :
    cyclicShift F (t * n)
        (etaMap F (diagVandermondeMatrix F (fun j ↦ (m j : F)) (fun j ↦ (lam j : F))) x) =
      etaMap F (diagVandermondeMatrix F (fun j ↦ (m j : F)) (fun j ↦ (lam j : F)))
        (constacyclicShift (Fin t → F) n (MulEquiv.piUnits.symm lam)⁻¹ x) := by
  set M := diagVandermondeMatrix F (fun j ↦ (m j : F)) (fun j ↦ (lam j : F))
  set lamR : (Fin t → F)ˣ := MulEquiv.piUnits.symm lam
  ext idx
  obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [cyclicShift_apply, finProdFinEquiv_symm_cyclicShiftPerm]
  split_ifs with hi
  · rw [etaMap_block_apply, etaMap_block_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [M, diagVandermondeMatrix_apply]
    have hconst : (constacyclicShift (Fin t → F) n lamR⁻¹ x) i l =
        x ((cyclicShiftPerm n).symm i) l * (lam l : F)⁻¹ := by
      rw [constacyclicShift_apply]
      split_ifs
      rw [Pi.mul_apply]
      congr 1
      have hinv : ((lamR⁻¹ : (Fin t → F)ˣ) : Fin t → F) =
          fun l' ↦ ((lam l' : F)⁻¹) := by
        have hsymm : ∀ u : Fin t → Fˣ,
            (MulEquiv.piUnits.symm u : Fin t → F) = fun l' ↦ (u l' : F) :=
          fun _ ↦ rfl
        change (MulEquiv.piUnits.symm lam⁻¹ : Fin t → F) = _
        rw [hsymm]
        simp only [Pi.inv_apply, Units.val_inv_eq_inv_val]
      rw [hinv]
    rw [hconst]
    have hpow : (lam l : F) ^ (((cyclicShiftPerm t).symm k : ℕ)) =
        (lam l : F) ^ (k : ℕ) * (lam l : F)⁻¹ := by
      rw [cyclicShiftPerm_symm_apply_val]
      by_cases hk : (k : ℕ) = 0
      · rw [hk, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos t) Nat.one_pos),
          pow_zero, one_mul]
        have hlt : (lam l : F) ^ t = 1 := by
          have := congrArg (fun u : Fˣ ↦ (u : F)) (hlam_pow l)
          simpa using this
        have hmul : (lam l : F) ^ (t - 1) * (lam l : F) = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos t), hlt]
        exact eq_inv_of_mul_eq_one_left hmul
      · have hkpos : 0 < (k : ℕ) := Nat.pos_of_ne_zero hk
        have hkmod : ((k : ℕ) + (t - 1)) % t = (k : ℕ) - 1 := by
          rw [show (k : ℕ) + (t - 1) = ((k : ℕ) - 1) + t by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hkmod]
        have hsucc : (lam l : F) ^ (k : ℕ) = (lam l : F) ^ ((k : ℕ) - 1) * (lam l : F) := by
          rw [← pow_succ, Nat.sub_add_cancel hkpos]
        rw [hsucc, mul_assoc, mul_inv_cancel₀ (lam l).ne_zero, mul_one]
    rw [hpow]
    ring
  · rw [etaMap_block_apply, etaMap_block_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hconst : (constacyclicShift (Fin t → F) n lamR⁻¹ x) i l =
        x ((cyclicShiftPerm n).symm i) l := by
      rw [constacyclicShift_apply]
      split_ifs
      rfl
    rw [hconst]

/-- For `M = diag(m_0, …, m_{t-1}) * V(λ_0, …, λ_{t-1})` with `λ_0, …, λ_{t-1}` pairwise
distinct `t`-th roots of unity in `Fˣ`, a linear code `C` of length `n` over `Fin t → F` is
`λ⁻¹`-constacyclic if and only if `etaCode F M C` is a cyclic code of length `t * n` over `F`. -/
theorem isConstacyclicCode_inv_iff_isCyclicCode_etaCode {F : Type*} [Field F] {t n : ℕ}
    [NeZero t] [NeZero n] (m lam : Fin t → Fˣ) (hlam_inj : Function.Injective lam)
    (hlam_pow : ∀ j : Fin t, lam j ^ t = 1) (C : LinearCode (Fin t → F) (Fin n)) :
    IsConstacyclicCode (MulEquiv.piUnits.symm lam)⁻¹ C ↔
      IsCyclicCode (etaCode F
        (diagVandermondeMatrix F (fun j ↦ (m j : F)) (fun j ↦ (lam j : F))) C) := by
  set M := diagVandermondeMatrix F (fun j ↦ (m j : F)) (fun j ↦ (lam j : F))
  have hM : IsUnit M :=
    isUnit_diagVandermondeMatrix (fun j ↦ (m j).ne_zero) (Units.val_injective.comp hlam_inj)
  constructor
  · intro hC y hy
    rw [mem_etaCode_iff F M hM] at hy
    obtain ⟨x, rfl⟩ := (etaEquiv F M hM).surjective y
    rw [LinearEquiv.symm_apply_apply] at hy
    rw [etaEquiv_apply, cyclicShift_etaMap_diagVandermonde m lam hlam_pow,
      ← etaEquiv_apply F M hM, mem_etaCode_iff F M hM, LinearEquiv.symm_apply_apply]
    exact hC x hy
  · intro hEta x hx
    have hx_eta : etaMap F M x ∈ etaCode F M C := by
      rw [← etaEquiv_apply F M hM, mem_etaCode_iff F M hM, LinearEquiv.symm_apply_apply]
      exact hx
    have hshift := hEta (etaMap F M x) hx_eta
    rw [cyclicShift_etaMap_diagVandermonde m lam hlam_pow, ← etaEquiv_apply F M hM,
      mem_etaCode_iff F M hM, LinearEquiv.symm_apply_apply] at hshift
    exact hshift

/-- Without requiring `lam` to be injective or `η_M` to be bijective, for any `m, lam : Fin t → Fˣ`
with `lam j ^ t = 1`, if `C` is `λ⁻¹`-constacyclic over `Fin t → F`, then `etaCode F M C` is
cyclic over `F`. -/
theorem isCyclicCode_etaCode_of_isConstacyclicCode_inv {F : Type*} [Field F] {t n : ℕ}
    [NeZero t] [NeZero n] (m lam : Fin t → Fˣ) (hlam_pow : ∀ j : Fin t, lam j ^ t = 1)
    {C : LinearCode (Fin t → F) (Fin n)}
    (hC : IsConstacyclicCode (MulEquiv.piUnits.symm lam)⁻¹ C) :
    IsCyclicCode (etaCode F
      (diagVandermondeMatrix F (fun j ↦ (m j : F)) (fun j ↦ (lam j : F))) C) := by
  intro y hy
  rw [mem_etaCode_iff_exists] at hy ⊢
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨constacyclicShift (Fin t → F) n (MulEquiv.piUnits.symm lam)⁻¹ x, hC x hx,
    (cyclicShift_etaMap_diagVandermonde m lam hlam_pow x).symm⟩

/-- Skew-constacyclic formulation (with trivial ring automorphism `RingEquiv.refl`) of the
Vandermonde constacyclic-to-cyclic equivalence. -/
theorem isSkewConstacyclicCode_inv_iff_isCyclicCode_etaCode {F : Type*} [Field F] {t n : ℕ}
    [NeZero t] [NeZero n] (m lam : Fin t → Fˣ) (hlam_inj : Function.Injective lam)
    (hlam_pow : ∀ j : Fin t, lam j ^ t = 1) (C : LinearCode (Fin t → F) (Fin n)) :
    IsSkewConstacyclicCode (RingEquiv.refl (Fin t → F))
        (MulEquiv.piUnits.symm lam)⁻¹ C ↔
      IsCyclicCode (etaCode F
        (diagVandermondeMatrix F (fun j ↦ (m j : F)) (fun j ↦ (lam j : F))) C) := by
  rw [isSkewConstacyclicCode_id_iff]
  exact isConstacyclicCode_inv_iff_isCyclicCode_etaCode m lam hlam_inj hlam_pow C

/-- For an odd prime `p`, `t = 2`, and `M = ![![1, 1], ![-1, 1]]`, a linear code `C` of length
`n` over `Fin 2 → ZMod p` is `(1, -1)`-constacyclic if and only if `etaCode (ZMod p) M C` is a
cyclic code of length `2 * n` over `ZMod p`. -/
theorem zhuConstacyclicToCyclic {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2) {n : ℕ} [NeZero n]
    (C : LinearCode (Fin 2 → ZMod p) (Fin n)) :
    IsConstacyclicCode (MulEquiv.piUnits.symm ![(1 : (ZMod p)ˣ), -1]) C ↔
      IsCyclicCode (etaCode (ZMod p) (Matrix.of ![![1, 1], ![-1, 1]]) C) := by
  let m : Fin 2 → (ZMod p)ˣ := ![1, -1]
  have hm_inj : Function.Injective m := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h1 : (1 : ZMod p) = -1 := congrArg Units.val hij
      have h2 : ((2 : ℕ) : ZMod p) = 0 := by
        calc
          ((2 : ℕ) : ZMod p) = 1 + 1 := by norm_num
          _ = 1 + -1 := by nth_rw 2 [h1]
          _ = 0 := add_neg_cancel 1
      rw [ZMod.natCast_eq_zero_iff] at h2
      rcases (Nat.dvd_prime Nat.prime_two).mp h2 with hp1 | hp2
      · exact Nat.Prime.ne_one Fact.out hp1
      · exact hp hp2
    · exfalso
      have h1 : (-1 : ZMod p) = 1 := congrArg Units.val hij
      have h2 : ((2 : ℕ) : ZMod p) = 0 := by
        calc
          ((2 : ℕ) : ZMod p) = 1 + 1 := by norm_num
          _ = -1 + 1 := by nth_rw 1 [← h1]
          _ = 0 := neg_add_cancel 1
      rw [ZMod.natCast_eq_zero_iff] at h2
      rcases (Nat.dvd_prime Nat.prime_two).mp h2 with hp1 | hp2
      · exact Nat.Prime.ne_one Fact.out hp1
      · exact hp hp2
    · rfl
  have hm_pow : ∀ j : Fin 2, m j ^ 2 = 1 := fun j ↦ by
    fin_cases j <;> simp [m]
  have hM : diagVandermondeMatrix (ZMod p) (fun j ↦ (m j : ZMod p)) (fun j ↦ (m j : ZMod p)) =
      Matrix.of ![![1, 1], ![-1, 1]] := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [m]
  have hinv : (MulEquiv.piUnits.symm m)⁻¹ = MulEquiv.piUnits.symm m := by
    rw [← map_inv]
    congr 1
    ext j
    fin_cases j <;> simp [m]
  have hthm := isConstacyclicCode_inv_iff_isCyclicCode_etaCode m m hm_inj hm_pow C
  rwa [hM, hinv] at hthm

end VandermondeSkewToCyclic

/-! ### 6. Surjective homomorphism `Ψ` and cyclic–negacyclic sum -/

section SurjectiveHomomorphism

/-- The `F`-linear map `Ψ : (Fin n → (Fin t → F)) →ₗ[F] (Fin n → F)` summing the `t` ring
coordinates at each position `i : Fin n`. -/
def psiMap (F : Type*) [CommRing F] (t n : ℕ) :
    (Fin n → (Fin t → F)) →ₗ[F] (Fin n → F) where
  toFun x i := ∑ j : Fin t, x i j
  map_add' _ _ := funext fun _ ↦ Finset.sum_add_distrib
  map_smul' c x := funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]

/-- Definitional unfolding of `psiMap`. -/
theorem psiMap_def (F : Type*) [CommRing F] (t n : ℕ) (x : Fin n → (Fin t → F)) :
    psiMap F t n x = fun i ↦ ∑ j : Fin t, x i j :=
  rfl

/-- Coordinate evaluation of `psiMap`. -/
@[simp, grind =]
theorem psiMap_apply (F : Type*) [CommRing F] (t n : ℕ) (x : Fin n → (Fin t → F)) (i : Fin n) :
    psiMap F t n x i = ∑ j : Fin t, x i j :=
  rfl

/-- Whenever `t ≠ 0`, `psiMap F t n` is surjective. -/
theorem psiMap_surjective (F : Type*) [CommRing F] (t n : ℕ) [NeZero t] :
    Function.Surjective (psiMap F t n) := by
  intro v
  refine ⟨fun i ↦ v i • Pi.single (0 : Fin t) (1 : F), funext fun i ↦ ?_⟩
  simp [Pi.single_apply]

/-- The `F`-linear code of length `n` obtained as the image of `C` under `psiMap F t n`. -/
def psiCode (F : Type*) [CommRing F] {t n : ℕ} (C : LinearCode (Fin t → F) (Fin n)) :
    LinearCode F (Fin n) :=
  (C.restrictScalars F).map (psiMap F t n)

/-- Definitional unfolding of `psiCode`. -/
theorem psiCode_def (F : Type*) [CommRing F] {t n : ℕ} (C : LinearCode (Fin t → F) (Fin n)) :
    psiCode F C = (C.restrictScalars F).map (psiMap F t n) :=
  rfl

/-- Existential characterization of membership in `psiCode F C`. -/
theorem mem_psiCode_iff (F : Type*) [CommRing F] {t n : ℕ}
    (C : LinearCode (Fin t → F) (Fin n)) (v : Fin n → F) :
    v ∈ psiCode F C ↔ ∃ x ∈ C, psiMap F t n x = v :=
  Submodule.mem_map

/-- The image `psiCode F C` equals the internal sum `⨆ j : Fin t, componentCode C j`. -/
theorem psiCode_eq_iSup {F : Type*} [CommRing F] {t n : ℕ}
    (C : LinearCode (Fin t → F) (Fin n)) :
    psiCode F C = ⨆ j : Fin t, componentCode C j := by
  refine le_antisymm ?_ (iSup_le fun j v hv ↦ ?_)
  · rintro v hv
    rw [mem_psiCode_iff] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    have hsum : psiMap F t n x = ∑ j : Fin t, (fun i ↦ x i j) := by
      ext i
      simp
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    exact le_iSup (componentCode C) j
      ((mem_componentCode_iff_exists C j _).mpr ⟨x, hx, fun _ ↦ rfl⟩)
  · rw [mem_psiCode_iff]
    refine ⟨fun i ↦ v i • Pi.single j (1 : F), (mem_componentCode_iff C j v).mp hv, ?_⟩
    ext i
    simp [Pi.single_apply]

/-- For `t = 2`, `psiCode F (assembleCode ![C₁, C₂])` equals `C₁ ⊔ C₂`. -/
theorem psiCode_assembleCode_two {F : Type*} [CommRing F] {n : ℕ}
    (C₁ C₂ : LinearCode F (Fin n)) :
    psiCode F (assembleCode ![C₁, C₂]) = C₁ ⊔ C₂ := by
  rw [psiCode_eq_iSup, componentCode_assembleCode]
  refine le_antisymm (iSup_le fun j ↦ ?_) (sup_le ?_ ?_)
  · fin_cases j
    · exact le_sup_left
    · exact le_sup_right
  · exact le_iSup (fun j : Fin 2 ↦ (![C₁, C₂] j)) 0
  · exact le_iSup (fun j : Fin 2 ↦ (![C₁, C₂] j)) 1

/-- If `componentCode C j ≠ ⊥`, then the minimum Hamming distance of `psiCode F C` is at most
the minimum Hamming distance of `componentCode C j`. -/
theorem hammingMinDist_psiCode_le {F : Type*} [Field F] [DecidableEq F] {t n : ℕ}
    (C : LinearCode (Fin t → F) (Fin n)) (j : Fin t) (hj : componentCode C j ≠ ⊥) :
    Set.hammingMinDist (psiCode F C : Set (Fin n → F)) ≤
      Set.hammingMinDist (componentCode C j : Set (Fin n → F)) := by
  have hex : ∃ v ∈ componentCode C j, v ≠ 0 := by
    by_contra h
    push Not at h
    apply hj
    ext v
    simp only [Submodule.mem_bot]
    exact ⟨fun hv ↦ h v hv, fun hv ↦ hv ▸ (componentCode C j).zero_mem⟩
  obtain ⟨v, hv, hv0⟩ := hex
  have hnt : (componentCode C j : Set (Fin n → F)).Nontrivial :=
    ⟨0, (componentCode C j).zero_mem, v, hv, hv0.symm⟩
  have hsub : (componentCode C j : Set (Fin n → F)) ⊆ (psiCode F C : Set (Fin n → F)) := by
    rw [psiCode_eq_iSup]
    exact le_iSup (componentCode C) j
  exact Set.hammingMinDist_le_of_subset hnt hsub

private lemma two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := by
  intro h2
  have hdvd : ringChar F ∣ 2 := ringChar.dvd (by simpa using h2 : ((2 : ℕ) : F) = 0)
  obtain hp | h0 := CharP.char_is_prime_or_zero F (ringChar F)
  · rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exact hp.ne_one h1
    · exact hchar h2'
  · rw [h0, zero_dvd_iff] at hdvd
    exact absurd hdvd (by decide)

/-- Over a field `F` of characteristic not `2`, if `C₁ = cyclicCodeOfGenPoly n g₁` is a cyclic
code (`g₁ ∣ X ^ n - 1`) and `C₂ = cyclicCodeOfGenPoly n g₂` is a negacyclic code
(`g₂ ∣ X ^ n + 1`) with `Module.finrank F C₁ + Module.finrank F C₂ ≤ n`, then `C₁` and `C₂`
are disjoint (`C₁ ⊓ C₂ = ⊥`). -/
theorem disjoint_cyclic_negacyclic_of_finrank_add_le {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) {n : ℕ} [NeZero n] {g₁ g₂ : Polynomial F}
    (hg₁ : g₁ ∣ Polynomial.X ^ n - 1) (hg₂ : g₂ ∣ Polynomial.X ^ n + 1)
    (hdim : Module.finrank F (cyclicCodeOfGenPoly n g₁) +
      Module.finrank F (cyclicCodeOfGenPoly n g₂) ≤ n) :
    Disjoint (cyclicCodeOfGenPoly n g₁) (cyclicCodeOfGenPoly n g₂) := by
  have hg₁_ne : g₁ ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg₁
  have hg₁_deg : g₁.natDegree ≤ n := natDegree_le_of_dvd_X_pow_sub_one hg₁
  have hg₂' : g₂ ∣ Polynomial.X ^ n - Polynomial.C (-1 : F) := by
    simpa [sub_eq_add_neg] using hg₂
  have hg₂_ne : g₂ ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hg₂'
  have hg₂_deg : g₂.natDegree ≤ n := natDegree_le_of_dvd_X_pow_sub_C hg₂'
  have hfin₁ : Module.finrank F (cyclicCodeOfGenPoly n g₁) = n - g₁.natDegree :=
    finrank_cyclicCodeOfGenPoly hg₁
  have hfin₂ : Module.finrank F (cyclicCodeOfGenPoly n g₂) = n - g₂.natDegree :=
    finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hg₂'
  have hdeg_sum : n ≤ g₁.natDegree + g₂.natDegree := by omega
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have hcop_X : Polynomial.C (-(2 : F)⁻¹) * (Polynomial.X ^ n - 1) +
      Polynomial.C (2 : F)⁻¹ * (Polynomial.X ^ n + 1) = 1 := by
    have hhalf : Polynomial.C (2 : F)⁻¹ * (2 : Polynomial F) = 1 := by
      rw [← map_ofNat Polynomial.C 2, ← map_mul, inv_mul_cancel₀ h2, map_one]
    calc
      Polynomial.C (-(2 : F)⁻¹) * (Polynomial.X ^ n - 1) +
          Polynomial.C (2 : F)⁻¹ * (Polynomial.X ^ n + 1)
          = Polynomial.C (2 : F)⁻¹ * ((Polynomial.X ^ n + 1) - (Polynomial.X ^ n - 1)) := by
            rw [map_neg]; ring
      _ = Polynomial.C (2 : F)⁻¹ * (2 : Polynomial F) := by ring_nf
      _ = 1 := hhalf
  obtain ⟨q₁, hq₁⟩ := hg₁
  obtain ⟨q₂, hq₂⟩ := hg₂
  have hcop : IsCoprime g₁ g₂ := by
    refine ⟨Polynomial.C (-(2 : F)⁻¹) * q₁, Polynomial.C (2 : F)⁻¹ * q₂, ?_⟩
    calc
      (Polynomial.C (-(2 : F)⁻¹) * q₁) * g₁ + (Polynomial.C (2 : F)⁻¹ * q₂) * g₂
          = Polynomial.C (-(2 : F)⁻¹) * (g₁ * q₁) + Polynomial.C (2 : F)⁻¹ * (g₂ * q₂) := by ring
      _ = Polynomial.C (-(2 : F)⁻¹) * (Polynomial.X ^ n - 1) +
            Polynomial.C (2 : F)⁻¹ * (Polynomial.X ^ n + 1) := by rw [← hq₁, ← hq₂]
      _ = 1 := hcop_X
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro v hv
  rcases hv with ⟨hv₁, hv₂⟩
  change v ∈ cyclicCodeOfGenPoly n g₁ at hv₁
  change v ∈ cyclicCodeOfGenPoly n g₂ at hv₂
  rw [mem_cyclicCodeOfGenPoly] at hv₁ hv₂
  have hmul_dvd : g₁ * g₂ ∣ codewordToPoly v := hcop.mul_dvd hv₁ hv₂
  by_contra hv0
  have hpv0 : codewordToPoly v ≠ 0 := fun h ↦
    hv0 (codewordToPoly_injective (h.trans (map_zero _).symm))
  have hle : (g₁ * g₂).natDegree ≤ (codewordToPoly v).natDegree :=
    Polynomial.natDegree_le_of_dvd hmul_dvd hpv0
  rw [Polynomial.natDegree_mul hg₁_ne hg₂_ne] at hle
  have hlt : (codewordToPoly v).natDegree < n := natDegree_codewordToPoly_lt v
  omega

/-- Over a field `F` of characteristic not `2`, if `C₁ = cyclicCodeOfGenPoly n g₁` is cyclic
(`g₁ ∣ X ^ n - 1`), `C₂ = cyclicCodeOfGenPoly n g₂` is negacyclic (`g₂ ∣ X ^ n + 1`), and
`Module.finrank F C₁ + Module.finrank F C₂ ≤ n`, then `psiCode F (assembleCode ![C₁, C₂])` has
dimension `Module.finrank F C₁ + Module.finrank F C₂`. -/
theorem finrank_psiCode_cyclic_negacyclic {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) {n : ℕ} [NeZero n] {g₁ g₂ : Polynomial F}
    (hg₁ : g₁ ∣ Polynomial.X ^ n - 1) (hg₂ : g₂ ∣ Polynomial.X ^ n + 1)
    (hdim : Module.finrank F (cyclicCodeOfGenPoly n g₁) +
      Module.finrank F (cyclicCodeOfGenPoly n g₂) ≤ n) :
    Module.finrank F (psiCode F (assembleCode ![cyclicCodeOfGenPoly n g₁,
      cyclicCodeOfGenPoly n g₂])) =
      Module.finrank F (cyclicCodeOfGenPoly n g₁) +
      Module.finrank F (cyclicCodeOfGenPoly n g₂) := by
  rw [psiCode_assembleCode_two]
  have hdisj := disjoint_cyclic_negacyclic_of_finrank_add_le hchar hg₁ hg₂ hdim
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (cyclicCodeOfGenPoly n g₁) (cyclicCodeOfGenPoly n g₂)
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hsum
  exact hsum

/-- Under the canonical index identification `Fin (1 * n) ≃ Fin n`, `psiCode F C` coincides
with the matrix product code `[componentCode C 0, …, componentCode C (t - 1)] · (1, …, 1)ᵀ`. -/
theorem psiCode_eq_reindex_matrixProductCode {F : Type*} [CommRing F] {t n : ℕ}
    (C : LinearCode (Fin t → F) (Fin n)) :
    psiCode F C =
      (matrixProductCode (componentCode C)
        (Matrix.of fun (_ : Fin t) (_ : Fin 1) ↦ (1 : F))).map
        (LinearEquiv.funCongrLeft F F (finCongr (one_mul n)).symm).toLinearMap := by
  ext w
  rw [mem_psiCode_iff, Submodule.mem_map_equiv, mem_matrixProductCode_iff]
  have hidx : ∀ (j : Fin 1) (i : Fin n),
      (LinearEquiv.funCongrLeft F F (finCongr (one_mul n)).symm).symm w
        (finProdFinEquiv (j, i)) = w i := fun j i ↦ by
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    change w (finCongr (one_mul n) (finProdFinEquiv (0, i))) = w i
    rfl
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun k i ↦ x i k,
      fun k ↦ (mem_componentCode_iff_exists C k _).mpr ⟨x, hx, fun _ ↦ rfl⟩, fun j i ↦ ?_⟩
    rw [hidx j i, psiMap_apply]
    simp
  · rintro ⟨c, hc, hw⟩
    let x : Fin n → (Fin t → F) := fun i k ↦ c k i
    have hx : x ∈ C := by
      rw [← assembleCode_componentCode C, mem_assembleCode_iff]
      exact hc
    refine ⟨x, hx, ?_⟩
    ext i
    have hi := hw 0 i
    rw [hidx 0 i] at hi
    simpa [x] using hi.symm

/-- Every `a`-constacyclic linear code `C` of positive length `n` over a field `F` equals
`cyclicCodeOfGenPoly n g` for some divisor `g ∣ X ^ n - C (a : F)`. -/
theorem exists_eq_cyclicCodeOfGenPoly_of_isConstacyclicCode {F : Type*} [Field F] {n : ℕ}
    [NeZero n] {a : Fˣ} {C : LinearCode F (Fin n)} (hC : IsConstacyclicCode a C) :
    ∃ g : Polynomial F,
      g ∣ Polynomial.X ^ n - Polynomial.C (a : F) ∧ C = cyclicCodeOfGenPoly n g := by
  let P : Polynomial F := Polynomial.X ^ n - Polynomial.C (a : F)
  have hP : P.Monic := Polynomial.monic_X_pow_sub_C (a : F) (NeZero.ne n)
  have hdegP : P.degree = (n : WithBot ℕ) := Polynomial.degree_X_pow_sub_C (NeZero.pos n) (a : F)
  let V : Submodule F (Polynomial F) :=
    C.comap ((polyToCodeword n).comp (Polynomial.modByMonicHom P))
  have hX : ∀ f ∈ V, Polynomial.X * f ∈ V := by
    intro f hf
    change polyToCodeword n (f %ₘ P) ∈ C at hf
    set r := f %ₘ P
    set v := polyToCodeword n r
    have hr_deg : r.degree < (n : WithBot ℕ) :=
      hdegP ▸ Polynomial.degree_modByMonic_lt f hP
    have hcv : codewordToPoly v = r := codewordToPoly_polyToCodeword_of_degree_lt hr_deg
    have hshift := codewordToPoly_constacyclicShift a v
    have hdvd : P ∣ Polynomial.X * f - codewordToPoly (constacyclicShift F n a v) := by
      have hf_eq : f = r + P * (f /ₘ P) := (Polynomial.modByMonic_add_div f P).symm
      refine ⟨Polynomial.X * (f /ₘ P) +
        Polynomial.C (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩), ?_⟩
      calc
        Polynomial.X * f - codewordToPoly (constacyclicShift F n a v)
            = Polynomial.X * (r + P * (f /ₘ P)) -
                (Polynomial.X * r -
                  Polynomial.C (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) * P) := by
              rw [← hf_eq, hshift, ← hcv]
        _ = P * (Polynomial.X * (f /ₘ P) +
              Polynomial.C (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)) := by ring
    have hmod_eq : (Polynomial.X * f) %ₘ P =
        codewordToPoly (constacyclicShift F n a v) := by
      rw [Polynomial.modByMonic_eq_of_dvd_sub hP hdvd,
        (Polynomial.modByMonic_eq_self_iff hP).mpr
          (hdegP ▸ degree_codewordToPoly_lt (constacyclicShift F n a v))]
    change polyToCodeword n ((Polynomial.X * f) %ₘ P) ∈ C
    rw [hmod_eq, polyToCodeword_codewordToPoly]
    exact hC v hf
  have hXpow : ∀ (k : ℕ) {f : Polynomial F}, f ∈ V → Polynomial.X ^ k * f ∈ V := by
    intro k
    induction k with
    | zero => intro f hf; simpa using hf
    | succ k ih =>
      intro f hf
      rw [pow_succ', mul_assoc]
      exact hX _ (ih hf)
  let I : Ideal (Polynomial F) :=
    { carrier := V
      add_mem' := V.add_mem
      zero_mem' := V.zero_mem
      smul_mem' p {f} hf := by
        change p * f ∈ V
        refine Polynomial.induction_on' p (fun p₁ p₂ h₁ h₂ ↦ ?_) (fun k c ↦ ?_)
        · rw [add_mul]
          exact V.add_mem h₁ h₂
        · rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.C_mul']
          exact V.smul_mem c (hXpow k hf) }
  obtain ⟨g, hgI⟩ := (IsPrincipalIdealRing.principal I).principal
  change I = Ideal.span {g} at hgI
  have hP_mem : P ∈ I := by
    change polyToCodeword n (P %ₘ P) ∈ C
    rw [Polynomial.modByMonic_self hP, map_zero]
    exact C.zero_mem
  have hg_dvd : g ∣ P := Ideal.mem_span_singleton.mp (hgI ▸ hP_mem)
  refine ⟨g, hg_dvd, ?_⟩
  ext v
  rw [mem_cyclicCodeOfGenPoly, ← Ideal.mem_span_singleton, ← hgI]
  change v ∈ C ↔ polyToCodeword n ((codewordToPoly v) %ₘ P) ∈ C
  rw [(Polynomial.modByMonic_eq_self_iff hP).mpr (hdegP ▸ degree_codewordToPoly_lt v),
    polyToCodeword_codewordToPoly]

/-- Over a field `F` of characteristic not `2`, for any cyclic code `C₁` and negacyclic code `C₂`
of positive length `n` with `Module.finrank F C₁ + Module.finrank F C₂ ≤ n`, `C₁` and `C₂` are
disjoint and `psiCode F (assembleCode ![C₁, C₂]) = C₁ ⊔ C₂` has dimension
`Module.finrank F C₁ + Module.finrank F C₂`. -/
theorem disjoint_and_finrank_psiCode_of_isCyclic_isNegacyclic {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) {n : ℕ} [NeZero n] {C₁ C₂ : LinearCode F (Fin n)}
    (hC₁ : IsCyclicCode C₁) (hC₂ : IsConstacyclicCode (-1 : Fˣ) C₂)
    (hdim : Module.finrank F C₁ + Module.finrank F C₂ ≤ n) :
    Disjoint C₁ C₂ ∧
      Module.finrank F (psiCode F (assembleCode ![C₁, C₂])) =
        Module.finrank F C₁ + Module.finrank F C₂ := by
  obtain ⟨g₁, hg₁, rfl⟩ :=
    exists_eq_cyclicCodeOfGenPoly_of_isConstacyclicCode
      ((isConstacyclicCode_one_iff_isCyclicCode (R := F)).mpr hC₁)
  obtain ⟨g₂, hg₂, rfl⟩ := exists_eq_cyclicCodeOfGenPoly_of_isConstacyclicCode hC₂
  have hg₁' : g₁ ∣ Polynomial.X ^ n - 1 := by simpa using hg₁
  have hg₂' : g₂ ∣ Polynomial.X ^ n + 1 := by simpa [sub_eq_add_neg] using hg₂
  exact ⟨disjoint_cyclic_negacyclic_of_finrank_add_le hchar hg₁' hg₂' hdim,
    finrank_psiCode_cyclic_negacyclic hchar hg₁' hg₂' hdim⟩

/-- For a cyclic code `C₁` and a negacyclic code `C₂` of length `n` over `F`,
`assembleCode ![C₁, C₂]` is a `(1, -1)`-constacyclic code (`(e_1 - e_2)`-cyclic code) over
`Fin 2 → F`. -/
theorem isConstacyclicCode_assembleCode_cyclic_negacyclic {F : Type*} [CommRing F] {n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} (hC₁ : IsCyclicCode C₁)
    (hC₂ : IsConstacyclicCode (-1 : Fˣ) C₂) :
    IsConstacyclicCode (MulEquiv.piUnits.symm ![(1 : Fˣ), -1])
      (assembleCode ![C₁, C₂]) := by
  have hsymm : ((MulEquiv.piUnits.symm ![(1 : Fˣ), -1] : (Fin 2 → F)ˣ) : Fin 2 → F) =
      fun l ↦ (![(1 : Fˣ), -1] l : F) := rfl
  rw [isConstacyclicCode_iff]
  intro v hv
  rw [mem_assembleCode_iff] at hv ⊢
  intro j
  fin_cases j
  · dsimp
    have h0 : (fun i ↦ constacyclicShift (Fin 2 → F) n
        (MulEquiv.piUnits.symm ![(1 : Fˣ), -1]) v i 0) =
        cyclicShift F n (fun i ↦ v i 0) := by
      ext i
      rw [constacyclicShift_apply, cyclicShift_apply]
      split_ifs <;> simp [hsymm]
    rw [h0]
    exact hC₁ _ (hv 0)
  · dsimp
    have h1 : (fun i ↦ constacyclicShift (Fin 2 → F) n
        (MulEquiv.piUnits.symm ![(1 : Fˣ), -1]) v i 1) =
        constacyclicShift F n (-1 : Fˣ) (fun i ↦ v i 1) := by
      ext i
      rw [constacyclicShift_apply, constacyclicShift_apply]
      split_ifs <;> simp [hsymm]
    rw [h1]
    exact hC₂ _ (hv 1)

end SurjectiveHomomorphism

end Papers.arxiv_2205_08964
