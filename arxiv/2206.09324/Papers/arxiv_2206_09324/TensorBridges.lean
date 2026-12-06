module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyeok Kye, "Choi matrices revisited",
   arXiv:2206.09324 (v1), https://arxiv.org/abs/2206.09324, DOI:
   https://doi.org/10.1063/5.0107646. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09324.Defs

import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Tensor Bridges, Bipartite State Vectors, and Classical Choi–Jamiołkowski Correspondences

Foundational algebraic and order-theoretic bridges for `arXiv:2206.09324v1`:
1. Block-matrix tensor product algebra (`tensorProd`), canonical `⋆`-algebra equivalence
   `tensorToBlock : M_n(ℂ) ⊗ M_m(ℂ) ≃⋆ₐ M_n(M_m(ℂ))`, and Choi matrix tensor expansions.
2. Rank-one ket-bra algebra (`ketBra`), unit characterization `isUnit_iff_det_ne_zero`, bipartite
   coordinates `bipartiteCoordEquiv`, `bipartiteKetBra`, `bipartiteEnd`, `omegaVec`, and `tildeVec`.
3. de Pillis's Hermitian-preservation theorem (`forall_isSelfAdjoint_iff_isSelfAdjoint_choiMatrix`)
   and Jamiołkowski's block-positivity theorem (`forall_nonneg_iff_isBlockPositive_choiMatrix`).
4. Complete positivity cone closure lemmas, `adMap` and `choiMatrix_adMap`, generalized / vector /
   basis Choi identities (`genChoi`, `vecChoi`, `basisChoi`), and `IsCompleteOrderIso` API.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix MatrixOrder TensorProduct Kronecker
open CStarMatrix

namespace Papers.arxiv_2206_09324

private lemma sum_comm4 {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    (∑ i : α, ∑ j : β, ∑ a : γ, ∑ b : δ, f i j a b) =
      ∑ a : γ, ∑ b : δ, ∑ i : α, ∑ j : β, f i j a b := by
  refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm

/-! ### 1. Matrix tensor product and canonical tensor-to-block equivalence -/

section TensorProd
variable {n m k : Type*}

@[grind =] theorem blockNonUnitalStarAlgEquiv_tensorProd_apply [Fintype n] [Fintype m]
    (X : CStarMatrix n n ℂ) (Y : CStarMatrix m m ℂ) (p q : n × m) :
    blockNonUnitalStarAlgEquiv (tensorProd X Y) p q = X p.1 q.1 * Y p.2 q.2 := by
  rw [blockNonUnitalStarAlgEquiv_apply, tensorProd_apply, CStarMatrix.smul_apply, smul_eq_mul]

@[simp, grind =] theorem star_tensorProd (X : CStarMatrix n n ℂ) (Y : CStarMatrix m m ℂ) :
    star (tensorProd X Y) = tensorProd (star X) (star Y) := by
  ext i j a b; simp [star_apply, tensorProd_apply]

@[simp, grind =] theorem tensorProd_mul_tensorProd [Fintype n] [Fintype m]
    (X₁ X₂ : CStarMatrix n n ℂ) (Y₁ Y₂ : CStarMatrix m m ℂ) :
    tensorProd X₁ Y₁ * tensorProd X₂ Y₂ = tensorProd (X₁ * X₂) (Y₁ * Y₂) := by
  ext i j a b
  simp only [CStarMatrix.mul_apply, tensorProd_apply, CStarMatrix.sum_apply,
    CStarMatrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

@[simp, grind =] theorem tensorProd_add_left (X₁ X₂ : CStarMatrix n n ℂ) (Y : CStarMatrix m m ℂ) :
    tensorProd (X₁ + X₂) Y = tensorProd X₁ Y + tensorProd X₂ Y := by
  ext i j a b; simp [tensorProd_apply, add_mul]

@[simp, grind =] theorem tensorProd_add_right (X : CStarMatrix n n ℂ) (Y₁ Y₂ : CStarMatrix m m ℂ) :
    tensorProd X (Y₁ + Y₂) = tensorProd X Y₁ + tensorProd X Y₂ := by
  ext i j a b; simp [tensorProd_apply, mul_add]

@[simp, grind =] theorem tensorProd_smul_left (c : ℂ) (X : CStarMatrix n n ℂ)
    (Y : CStarMatrix m m ℂ) : tensorProd (c • X) Y = c • tensorProd X Y := by
  ext i j a b; simp [tensorProd_apply, mul_assoc]

@[simp, grind =] theorem tensorProd_smul_right (c : ℂ) (X : CStarMatrix n n ℂ)
    (Y : CStarMatrix m m ℂ) : tensorProd X (c • Y) = c • tensorProd X Y := by
  ext i j a b; simp [tensorProd_apply, mul_left_comm]

@[simp, grind =] theorem tensorProd_zero_left (Y : CStarMatrix m m ℂ) :
    tensorProd (0 : CStarMatrix n n ℂ) Y = 0 := by ext i j a b; simp [tensorProd_apply]

@[simp, grind =] theorem tensorProd_zero_right (X : CStarMatrix n n ℂ) :
    tensorProd X (0 : CStarMatrix m m ℂ) = 0 := by ext i j a b; simp [tensorProd_apply]

@[simp, grind =] theorem map_tensorProd (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix k k ℂ)
    (X : CStarMatrix n n ℂ) (Y : CStarMatrix m m ℂ) :
    (tensorProd X Y).map φ = tensorProd X (φ Y) := by ext i j a b; simp [map_apply, map_smul]
end TensorProd

section TensorToBlock
/-- Canonical $\star$-algebra equivalence identifying the algebraic tensor product
$M_n(\mathbb{C}) \otimes_{\mathbb{C}} M_m(\mathbb{C})$ with $M_n(M_m(\mathbb{C}))$. -/
@[nolint defsWithUnderscore]
def tensorToBlock (n m : Type*) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] :
    (CStarMatrix n n ℂ ⊗[ℂ] CStarMatrix m m ℂ) ≃⋆ₐ[ℂ] CStarMatrix n n (CStarMatrix m m ℂ) :=
  (StarAlgEquiv.ofAlgEquiv
    (Algebra.TensorProduct.congr
      (ofMatrixStarAlgEquiv (n := n) (A := ℂ)).symm.toAlgEquiv
      (ofMatrixStarAlgEquiv (n := m) (A := ℂ)).symm.toAlgEquiv)
    (fun T ↦ T.inductionOn
      (fun X Y ↦ by simp [map_star])
      (fun _ _ h₁ h₂ ↦ by rw [star_add, map_add, map_add, star_add, h₁, h₂]))).trans
    ((Matrix.kroneckerStarAlgEquiv n m ℂ).trans
      ((ofMatrixStarAlgEquiv (n := n × m) (A := ℂ)).trans blockNonUnitalStarAlgEquiv.symm))

/-- Explicit composition formula for `tensorToBlock`. -/
theorem tensorToBlock_def (n m : Type*) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (T : CStarMatrix n n ℂ ⊗[ℂ] CStarMatrix m m ℂ) :
    tensorToBlock n m T =
      blockNonUnitalStarAlgEquiv.symm
        (ofMatrixStarAlgEquiv (Matrix.kroneckerStarAlgEquiv n m ℂ
          (Algebra.TensorProduct.congr
            (ofMatrixStarAlgEquiv (n := n) (A := ℂ)).symm.toAlgEquiv
            (ofMatrixStarAlgEquiv (n := m) (A := ℂ)).symm.toAlgEquiv T))) := by rfl

@[simp, grind =] theorem tensorToBlock_tmul {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (X : CStarMatrix n n ℂ) (Y : CStarMatrix m m ℂ) :
    tensorToBlock n m (X ⊗ₜ[ℂ] Y) = tensorProd X Y := by
  ext i j a b
  rw [tensorToBlock_def, blockNonUnitalStarAlgEquiv_symm_apply, tensorProd_apply,
    CStarMatrix.smul_apply, smul_eq_mul]
  change (ofMatrixStarAlgEquiv.symm X ⊗ₖ ofMatrixStarAlgEquiv.symm Y) (i, a) (j, b) = X i j * Y a b
  rfl

@[simp, grind =] theorem tensorToBlock_symm_tensorProd {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (X : CStarMatrix n n ℂ) (Y : CStarMatrix m m ℂ) :
    (tensorToBlock n m).symm (tensorProd X Y) = X ⊗ₜ[ℂ] Y := by
  rw [← tensorToBlock_tmul, StarAlgEquiv.symm_apply_apply]

/-- `tensorToBlock` intertwines `TensorProduct.map LinearMap.id φ` with entrywise `.map φ`. -/
theorem tensorToBlock_map {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix k k ℂ)
    (T : CStarMatrix n n ℂ ⊗[ℂ] CStarMatrix m m ℂ) :
    tensorToBlock n k (TensorProduct.map LinearMap.id φ T) = (tensorToBlock n m T).map φ := by
  induction T using TensorProduct.inductionOn with
  | tmul X Y => simp
  | add T₁ T₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, map_add]; ext i j a b; simp [map_apply]

/-- Expansion $C_\varphi = \sum_{i, j} E_{ij} \otimes \varphi(E_{ij})$ of the Choi matrix in block
tensor products. -/
theorem choiMatrix_eq_sum_tensorProd {n m : Type*} [Fintype n] [DecidableEq n]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    choiMatrix φ = ∑ i : n, ∑ j : n, tensorProd (stdBasis i j) (φ (stdBasis i j)) := by
  ext k l a b
  simp only [choiMatrix_apply, CStarMatrix.sum_apply, tensorProd_apply, CStarMatrix.smul_apply,
    stdBasis_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single k fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi]]
  rw [Fintype.sum_eq_single l fun j hj ↦ by simp [hj]]; simp

/-- Expansion $\Omega_n = \sum_{i, j} E_{ij} \otimes E_{ij}$ of the universal Choi matrix. -/
theorem universalChoi_eq_sum_tensorProd (n : Type*) [Fintype n] [DecidableEq n] :
    universalChoi n = ∑ i : n, ∑ j : n, tensorProd (stdBasis i j) (stdBasis i j) := by
  simpa using choiMatrix_eq_sum_tensorProd (LinearMap.id : CStarMatrix n n ℂ →ₗ[ℂ] _)

/-- Algebraic tensor-product preimage of $C_\varphi$:
$(M_n \otimes M_m)$-form $\sum_{i,j} E_{ij} \otimes \varphi(E_{ij})$. -/
theorem tensorToBlock_symm_choiMatrix {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    (tensorToBlock n m).symm (choiMatrix φ) =
      ∑ i : n, ∑ j : n, stdBasis i j ⊗ₜ[ℂ] φ (stdBasis i j) := by
  rw [choiMatrix_eq_sum_tensorProd]; simp [map_sum]
end TensorToBlock

/-! ### 2. Ket-bra operators and bipartite state vectors -/

section KetBra
variable {n : Type*}

@[simp, grind =] theorem star_ketBra (ξ η : n → ℂ) :
    star (ketBra ξ η) = ketBra η ξ := by ext i j; simp [star_apply, ketBra_apply, mul_comm]

@[simp, grind =] theorem ketBra_add_left (ξ₁ ξ₂ η : n → ℂ) :
    ketBra (ξ₁ + ξ₂) η = ketBra ξ₁ η + ketBra ξ₂ η := by ext i j; simp [ketBra_apply, add_mul]

@[simp, grind =] theorem ketBra_add_right (ξ η₁ η₂ : n → ℂ) :
    ketBra ξ (η₁ + η₂) = ketBra ξ η₁ + ketBra ξ η₂ := by ext i j; simp [ketBra_apply, mul_add]

@[simp, grind =] theorem ketBra_smul_left (c : ℂ) (ξ η : n → ℂ) :
    ketBra (c • ξ) η = c • ketBra ξ η := by ext i j; simp [ketBra_apply, mul_assoc]

@[simp, grind =] theorem ketBra_smul_right (c : ℂ) (ξ η : n → ℂ) :
    ketBra ξ (c • η) = star c • ketBra ξ η := by ext i j; simp [ketBra_apply, mul_left_comm]

@[simp, grind =] theorem ketBra_zero_left (η : n → ℂ) : ketBra (0 : n → ℂ) η = 0 := by
  ext i j; simp [ketBra_apply]

@[simp, grind =] theorem ketBra_zero_right (ξ : n → ℂ) : ketBra ξ (0 : n → ℂ) = 0 := by
  ext i j; simp [ketBra_apply]

/-- Every symmetric rank-one operator $|\xi\rangle\langle\xi|$ is positive in $M_n(\mathbb{C})$. -/
theorem ketBra_self_nonneg [Fintype n] (ξ : n → ℂ) : 0 ≤ ketBra ξ ξ := by
  rw [nonneg_iff_forall_sum_nonneg]; intro x
  have hsq : (∑ i : n, ∑ j : n, star (x i) * ketBra ξ ξ i j * x j) =
      star (∑ j : n, star (ξ j) * x j) * (∑ i : n, star (ξ i) * x i) := by
    simp only [ketBra_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact hsq ▸ star_mul_self_nonneg _

@[simp, grind =] theorem ketBra_single_single [DecidableEq n] (i j : n) :
    ketBra (Pi.single i 1) (Pi.single j 1) = stdBasis i j := by
  ext k l; by_cases hik : i = k <;> by_cases hjl : j = l <;>
    simp [ketBra_apply, stdBasis_apply, hik, hjl, eq_comm]

@[simp, grind =] theorem ketBra_mul_ketBra [Fintype n] (ξ₁ η₁ ξ₂ η₂ : n → ℂ) :
    ketBra ξ₁ η₁ * ketBra ξ₂ η₂ = (∑ k : n, star (η₁ k) * ξ₂ k) • ketBra ξ₁ η₂ := by
  ext i j
  simp only [CStarMatrix.mul_apply, ketBra_apply, CStarMatrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Right-congruence identity $s^* |\xi\rangle\langle\eta| s = |s^* \xi\rangle\langle s^* \eta|$. -/
theorem conjTranspose_mul_ketBra_mul [Fintype n] (s : CStarMatrix n n ℂ) (ξ η : n → ℂ) :
    s.conjTranspose * ketBra ξ η * s =
      ketBra ((ofMatrix.symm s).conjTranspose *ᵥ ξ) ((ofMatrix.symm s).conjTranspose *ᵥ η) := by
  ext i j
  simp only [CStarMatrix.mul_apply, ketBra_apply, CStarMatrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, ofMatrix_symm_apply,
    star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
end KetBra

/-- A square complex C⋆-matrix is invertible as a ring unit iff its determinant is nonzero. -/
theorem isUnit_iff_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (s : CStarMatrix n n ℂ) : IsUnit s ↔ (ofMatrix.symm s).det ≠ 0 := by
  have heq : IsUnit s ↔ IsUnit (ofMatrixRingEquiv.symm s) :=
    ⟨fun h ↦ h.map ofMatrixRingEquiv.symm, fun h ↦ by simpa using h.map ofMatrixRingEquiv⟩
  exact heq.trans ((Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero)

section Bipartite
/-- Canonical $\mathbb{C}$-linear coordinate equivalence
$(\mathbb{C}^n \otimes_{\mathbb{C}} \mathbb{C}^n) \simeq_{\mathbb{C}} (n \times n \to \mathbb{C})$
sending $\xi \otimes \eta$ to $(i, j) \mapsto \xi_i \eta_j$. -/
@[nolint defsWithUnderscore]
def bipartiteCoordEquiv (n : Type*) [Fintype n] [DecidableEq n] :
    ((n → ℂ) ⊗[ℂ] (n → ℂ)) ≃ₗ[ℂ] (n × n → ℂ) :=
  LinearEquiv.ofLinearMap
    (LinearMap.pi fun p : n × n ↦
      (TensorProduct.lid ℂ ℂ).toLinearMap.comp
        (TensorProduct.map (LinearMap.proj p.1) (LinearMap.proj p.2)))
    { toFun := fun w ↦ ∑ p : n × n, w p • (Pi.single p.1 (1 : ℂ) ⊗ₜ[ℂ] Pi.single p.2 (1 : ℂ))
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [smul_smul, Finset.smul_sum] }
    (by
      ext p q
      simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.id_apply, map_sum, map_smul, TensorProduct.map_tmul, LinearMap.proj_apply,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, smul_eq_mul]
      rw [Fintype.sum_eq_single p fun r hr ↦ by simp [Pi.single_eq_of_ne hr]]
      by_cases hq : q = p
      · subst hq; simp
      · have hne : q.1 ≠ p.1 ∨ q.2 ≠ p.2 := by
          by_contra h; push Not at h; exact hq (Prod.ext h.1 h.2)
        rcases hne with h1 | h2
        · simp [Pi.single_eq_of_ne, h1, hq]
        · simp [Pi.single_eq_of_ne, h2, hq])
    (TensorProduct.ext' fun ξ η ↦ by
      simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.map_tmul, LinearMap.proj_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
        smul_eq_mul, LinearMap.id_apply, Fintype.sum_prod_type]
      have hξ : (∑ i : n, ξ i • Pi.single i (1 : ℂ)) = ξ := by ext k; simp [Pi.single_apply]
      have hη : (∑ j : n, η j • Pi.single j (1 : ℂ)) = η := by ext k; simp [Pi.single_apply]
      conv_rhs => rw [← hξ, ← hη, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (TensorProduct.smul_tmul_smul ..).symm)

/-- Explicit coordinate formula for `bipartiteCoordEquiv`. -/
theorem bipartiteCoordEquiv_def (n : Type*) [Fintype n] [DecidableEq n]
    (Ψ : (n → ℂ) ⊗[ℂ] (n → ℂ)) (p : n × n) :
    bipartiteCoordEquiv n Ψ p =
      TensorProduct.lid ℂ ℂ (TensorProduct.map (LinearMap.proj p.1) (LinearMap.proj p.2) Ψ) := by
  rfl

section BipartiteOps
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Explicit basis expansion for `(bipartiteCoordEquiv n).symm`. -/
theorem bipartiteCoordEquiv_symm_apply (w : n × n → ℂ) :
    (bipartiteCoordEquiv n).symm w =
      ∑ p : n × n, w p • (Pi.single p.1 (1 : ℂ) ⊗ₜ[ℂ] Pi.single p.2 (1 : ℂ)) := by rfl

@[simp, grind =] theorem bipartiteCoordEquiv_tmul (ξ η : n → ℂ) :
    bipartiteCoordEquiv n (ξ ⊗ₜ[ℂ] η) = fun p ↦ ξ p.1 * η p.2 := by
  ext p; simp [bipartiteCoordEquiv_def]

@[simp, grind =] theorem bipartiteCoordEquiv_symm_single (p : n × n) :
    (bipartiteCoordEquiv n).symm (Pi.single p 1) =
      Pi.single p.1 (1 : ℂ) ⊗ₜ[ℂ] Pi.single p.2 (1 : ℂ) := by
  rw [bipartiteCoordEquiv_symm_apply,
    Fintype.sum_eq_single p fun q hq ↦ by simp [Pi.single_eq_of_ne hq]]; simp

/-- Bridge between `bipartiteCoordEquiv` and `TensorProduct.dualEvalLeft` at coordinate
projections. -/
theorem bipartiteCoordEquiv_apply_eq_dualEvalLeft (Ψ : (n → ℂ) ⊗[ℂ] (n → ℂ)) (i j : n) :
    bipartiteCoordEquiv n Ψ (i, j) =
      TensorProduct.dualEvalLeft ℂ (n → ℂ) (n → ℂ) Ψ (LinearMap.proj i) j := by
  induction Ψ using TensorProduct.inductionOn with
  | tmul ξ η => simp [bipartiteCoordEquiv_tmul]
  | add x y hx hy => rw [map_add, Pi.add_apply, hx, hy, TensorProduct.dualEvalLeft_add]; rfl

/-- Bipartite rank-one operator $|\Psi\rangle\langle\Phi| \in M_n(M_n(\mathbb{C}))$ associated to
$\Psi, \Phi \in \mathbb{C}^n \otimes_{\mathbb{C}} \mathbb{C}^n$. -/
@[nolint defsWithUnderscore]
def bipartiteKetBra (Ψ Φ : (n → ℂ) ⊗[ℂ] (n → ℂ)) : CStarMatrix n n (CStarMatrix n n ℂ) :=
  blockNonUnitalStarAlgEquiv.symm (ketBra (bipartiteCoordEquiv n Ψ) (bipartiteCoordEquiv n Φ))

/-- Explicit block-unflattening formula for `bipartiteKetBra`. -/
theorem bipartiteKetBra_def (Ψ Φ : (n → ℂ) ⊗[ℂ] (n → ℂ)) :
    bipartiteKetBra Ψ Φ =
      blockNonUnitalStarAlgEquiv.symm
        (ketBra (bipartiteCoordEquiv n Ψ) (bipartiteCoordEquiv n Φ)) := by rfl

@[simp, grind =] theorem blockNonUnitalStarAlgEquiv_bipartiteKetBra
    (Ψ Φ : (n → ℂ) ⊗[ℂ] (n → ℂ)) :
    blockNonUnitalStarAlgEquiv (bipartiteKetBra Ψ Φ) =
      ketBra (bipartiteCoordEquiv n Ψ) (bipartiteCoordEquiv n Φ) := by
  rw [bipartiteKetBra_def, StarAlgEquiv.apply_symm_apply]

@[simp, grind =] theorem bipartiteKetBra_apply (Ψ Φ : (n → ℂ) ⊗[ℂ] (n → ℂ)) (i j k l : n) :
    bipartiteKetBra Ψ Φ i j k l =
      bipartiteCoordEquiv n Ψ (i, k) * star (bipartiteCoordEquiv n Φ (j, l)) := by
  rw [bipartiteKetBra_def, blockNonUnitalStarAlgEquiv_symm_apply, ketBra_apply]

@[simp, grind =] theorem star_bipartiteKetBra (Ψ Φ : (n → ℂ) ⊗[ℂ] (n → ℂ)) :
    star (bipartiteKetBra Ψ Φ) = bipartiteKetBra Φ Ψ := by
  ext i j k l; simp [star_apply, bipartiteKetBra_apply, mul_comm]

@[simp, grind =] theorem bipartiteKetBra_tmul_tmul (ξ₁ η₁ ξ₂ η₂ : n → ℂ) :
    bipartiteKetBra (ξ₁ ⊗ₜ[ℂ] η₁) (ξ₂ ⊗ₜ[ℂ] η₂) =
      tensorProd (ketBra ξ₁ ξ₂) (ketBra η₁ η₂) := by
  ext i j k l
  simp only [bipartiteKetBra_apply, bipartiteCoordEquiv_tmul, tensorProd_apply,
    CStarMatrix.smul_apply, ketBra_apply, smul_eq_mul, star_mul]
  ring

/-- Every symmetric bipartite rank-one operator $|\Psi\rangle\langle\Psi|$ is positive. -/
theorem bipartiteKetBra_self_nonneg (Ψ : (n → ℂ) ⊗[ℂ] (n → ℂ)) : 0 ≤ bipartiteKetBra Ψ Ψ := by
  rw [bipartiteKetBra_def, blockNonUnitalStarAlgEquiv_symm_nonneg_iff]; exact ketBra_self_nonneg _

/-- Linear endomorphism of $\mathbb{C}^n \otimes_{\mathbb{C}} \mathbb{C}^n$ induced by a bipartite
block matrix $S \in M_n(M_n(\mathbb{C}))$ via `bipartiteCoordEquiv`. -/
@[nolint defsWithUnderscore]
def bipartiteEnd (S : CStarMatrix n n (CStarMatrix n n ℂ)) :
    ((n → ℂ) ⊗[ℂ] (n → ℂ)) →ₗ[ℂ] ((n → ℂ) ⊗[ℂ] (n → ℂ)) :=
  (bipartiteCoordEquiv n).symm.toLinearMap.comp
    ((Matrix.mulVecLin (ofMatrix.symm (blockNonUnitalStarAlgEquiv S))).comp
      (bipartiteCoordEquiv n).toLinearMap)

/-- Explicit conjugation formula for `bipartiteEnd`. -/
theorem bipartiteEnd_def (S : CStarMatrix n n (CStarMatrix n n ℂ)) :
    bipartiteEnd S =
      (bipartiteCoordEquiv n).symm.toLinearMap.comp
        ((Matrix.mulVecLin (ofMatrix.symm (blockNonUnitalStarAlgEquiv S))).comp
          (bipartiteCoordEquiv n).toLinearMap) := by rfl

@[simp, grind =] theorem bipartiteCoordEquiv_bipartiteEnd
    (S : CStarMatrix n n (CStarMatrix n n ℂ)) (Ψ : (n → ℂ) ⊗[ℂ] (n → ℂ)) :
    bipartiteCoordEquiv n (bipartiteEnd S Ψ) =
      (ofMatrix.symm (blockNonUnitalStarAlgEquiv S)).mulVecLin (bipartiteCoordEquiv n Ψ) := by
  simp [bipartiteEnd_def]

@[simp, grind =] theorem bipartiteEnd_tensorProd_tmul (X Y : CStarMatrix n n ℂ) (ξ η : n → ℂ) :
    bipartiteEnd (tensorProd X Y) (ξ ⊗ₜ[ℂ] η) =
      (ofMatrix.symm X).mulVecLin ξ ⊗ₜ[ℂ] (ofMatrix.symm Y).mulVecLin η := by
  apply (bipartiteCoordEquiv n).injective; ext ⟨i, k⟩
  simp only [bipartiteCoordEquiv_bipartiteEnd, bipartiteCoordEquiv_tmul, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, ofMatrix_symm_apply, blockNonUnitalStarAlgEquiv_tensorProd_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

@[simp, grind =] theorem bipartiteEnd_bipartiteKetBra (Ψ Φ Ω : (n → ℂ) ⊗[ℂ] (n → ℂ)) :
    bipartiteEnd (bipartiteKetBra Ψ Φ) Ω =
      (∑ p : n × n, star (bipartiteCoordEquiv n Φ p) * bipartiteCoordEquiv n Ω p) • Ψ := by
  apply (bipartiteCoordEquiv n).injective; ext p
  simp only [bipartiteCoordEquiv_bipartiteEnd, blockNonUnitalStarAlgEquiv_bipartiteKetBra,
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ofMatrix_symm_apply, ketBra_apply, map_smul,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ by ring
end BipartiteOps

/-- Maximally entangled unnormalized vector $|\omega\rangle = \sum_{i} |i\rangle \otimes |i\rangle$
in $\mathbb{C}^n \otimes_{\mathbb{C}} \mathbb{C}^n$. -/
@[nolint defsWithUnderscore]
def omegaVec (n : Type*) [Fintype n] [DecidableEq n] : (n → ℂ) ⊗[ℂ] (n → ℂ) :=
  ∑ i : n, Pi.single i 1 ⊗ₜ[ℂ] Pi.single i 1

/-- Explicit sum formula for `omegaVec`. -/
theorem omegaVec_def (n : Type*) [Fintype n] [DecidableEq n] :
    omegaVec n = ∑ i : n, Pi.single i 1 ⊗ₜ[ℂ] Pi.single i 1 := by rfl

section OmegaAndTilde
variable {n : Type*} [Fintype n] [DecidableEq n]

@[simp, grind =] theorem bipartiteCoordEquiv_omegaVec (p : n × n) :
    bipartiteCoordEquiv n (omegaVec n) p = if p.1 = p.2 then 1 else 0 := by
  rw [omegaVec_def, map_sum, Finset.sum_apply]
  simp only [bipartiteCoordEquiv_tmul, Pi.single_apply]
  rw [Fintype.sum_eq_single p.1 fun i hi ↦ by simp [hi.symm]]
  by_cases hp : p.1 = p.2 <;> simp [hp, eq_comm]

/-- The rank-one operator $|\omega\rangle\langle\omega|$ equals $\Omega_n$. -/
@[simp] theorem bipartiteKetBra_omegaVec :
    bipartiteKetBra (omegaVec n) (omegaVec n) = universalChoi n := by
  ext i j k l; by_cases hik : i = k <;> by_cases hjl : j = l <;>
    simp [bipartiteKetBra_apply, bipartiteCoordEquiv_omegaVec, stdBasis_apply, hik, hjl]

/-- Representation $C_\varphi = (\mathrm{id}_n \otimes \varphi)(|\omega\rangle\langle\omega|)$ of
the Choi matrix. -/
theorem choiMatrix_eq_map_bipartiteKetBra_omegaVec {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] A) :
    choiMatrix φ = (bipartiteKetBra (omegaVec n) (omegaVec n)).map φ := by
  rw [bipartiteKetBra_omegaVec, choiMatrix_def]

/-- Vector $|\tilde{s}\rangle = \sum_{i,j} \overline{s_{ij}} |i\rangle \otimes |j\rangle$ in
$\mathbb{C}^n \otimes_{\mathbb{C}} \mathbb{C}^n$ whose dual bra is
$\langle\tilde{s}| = \sum_{i,j} s_{ij} \langle i| \langle j|$. -/
@[nolint defsWithUnderscore]
def tildeVec (s : CStarMatrix n n ℂ) : (n → ℂ) ⊗[ℂ] (n → ℂ) :=
  ∑ i : n, ∑ j : n, star (s i j) • (Pi.single i 1 ⊗ₜ[ℂ] Pi.single j 1)

/-- Explicit double-sum formula for `tildeVec`. -/
theorem tildeVec_def (s : CStarMatrix n n ℂ) :
    tildeVec s = ∑ i : n, ∑ j : n, star (s i j) • (Pi.single i 1 ⊗ₜ[ℂ] Pi.single j 1) := by rfl

@[simp, grind =] theorem bipartiteCoordEquiv_tildeVec (s : CStarMatrix n n ℂ) (p : n × n) :
    bipartiteCoordEquiv n (tildeVec s) p = star (s p.1 p.2) := by
  rw [tildeVec_def, map_sum, Finset.sum_apply]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, bipartiteCoordEquiv_tmul,
    smul_eq_mul, Pi.single_apply]
  rw [Fintype.sum_eq_single p.1 fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]]
  rw [Fintype.sum_eq_single p.2 fun j hj ↦ by simp [hj.symm]]; simp

/-- Single-sum decomposition $|\tilde{s}\rangle = \sum_i |i\rangle \otimes (s^* |i\rangle)$. -/
theorem tildeVec_eq_sum_single_tmul_conjTranspose (s : CStarMatrix n n ℂ) :
    tildeVec s =
      ∑ i : n, Pi.single i 1 ⊗ₜ[ℂ] ((ofMatrix.symm s).conjTranspose *ᵥ Pi.single i 1) := by
  rw [tildeVec_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : (ofMatrix.symm s).conjTranspose *ᵥ Pi.single i (1 : ℂ) =
      ∑ j : n, star (s i j) • Pi.single j (1 : ℂ) := by
    ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm]
  rw [hcol, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (TensorProduct.tmul_smul _ _ _).symm

/-- Bra pairing $\langle\tilde{s} | x \otimes y\rangle = \sum_{i,j} s_{ij} x_i y_j$. -/
theorem bra_tildeVec_tmul (s : CStarMatrix n n ℂ) (x y : n → ℂ) :
    ∑ p : n × n, star (bipartiteCoordEquiv n (tildeVec s) p) * (x p.1 * y p.2) =
      ∑ i : n, ∑ j : n, s i j * x i * y j := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp [bipartiteCoordEquiv_tildeVec, mul_assoc]

/-- Every bipartite vector in $\mathbb{C}^n \otimes_{\mathbb{C}} \mathbb{C}^n$ arises as
`tildeVec s` for some $s \in M_n(\mathbb{C})$. -/
theorem exists_tildeVec_eq (Ψ : (n → ℂ) ⊗[ℂ] (n → ℂ)) :
    ∃ s : CStarMatrix n n ℂ, tildeVec s = Ψ := by
  refine ⟨ofMatrix fun i j ↦ star (bipartiteCoordEquiv n Ψ (i, j)),
    (bipartiteCoordEquiv n).injective ?_⟩
  ext ⟨i, j⟩; rw [bipartiteCoordEquiv_tildeVec]; exact star_star _
end OmegaAndTilde
end Bipartite

/-! ### 3. Introductory correspondences (de Pillis and Jamiołkowski) -/

section IntroCorrespondences
/-- **de Pillis's Theorem**: a $\mathbb{C}$-linear map $\varphi : M_n(\mathbb{C}) \to A$ into a
non-unital C⋆-algebra preserves self-adjointness if and only if its Choi matrix $C_\varphi$ is
self-adjoint. -/
theorem forall_isSelfAdjoint_iff_isSelfAdjoint_choiMatrix {n A : Type*}
    [Finite n] [DecidableEq n] [NonUnitalCStarAlgebra A]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] A) :
    (∀ x : CStarMatrix n n ℂ, IsSelfAdjoint x → IsSelfAdjoint (φ x)) ↔
      IsSelfAdjoint (choiMatrix φ) := by
  let _ := Fintype.ofFinite n
  constructor
  · intro h
    rw [IsSelfAdjoint]; ext i j; rw [star_apply, choiMatrix_apply, choiMatrix_apply]
    have hsa₁ : IsSelfAdjoint (stdBasis i j + stdBasis j i) := by
      rw [IsSelfAdjoint, star_add, star_stdBasis, star_stdBasis, add_comm]
    have hsa₂ : IsSelfAdjoint (Complex.I • (stdBasis i j - stdBasis j i)) := by
      rw [IsSelfAdjoint, star_smul, star_sub, star_stdBasis, star_stdBasis,
        Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
    have h₁ : star (φ (stdBasis i j)) + star (φ (stdBasis j i)) =
        φ (stdBasis i j) + φ (stdBasis j i) := by
      simpa [map_add, star_add] using (h _ hsa₁).star_eq
    have h₂ : star (φ (stdBasis i j)) - star (φ (stdBasis j i)) =
        φ (stdBasis j i) - φ (stdBasis i j) := by
      have hI := congrArg (fun a : A ↦ Complex.I • a) (h _ hsa₂).star_eq
      simp only [map_smul, map_sub, star_smul, star_sub, Complex.star_def, Complex.conj_I,
        smul_smul] at hI
      have hI₁ : Complex.I * -Complex.I = (1 : ℂ) := by simp
      rw [hI₁, Complex.I_mul_I, one_smul, neg_one_smul, neg_sub] at hI; exact hI
    have hsub : (2 : ℂ) • star (φ (stdBasis j i)) = (2 : ℂ) • φ (stdBasis i j) := by
      have hdiff := congrArg₂ (· - ·) h₁ h₂
      have hlhs : star (φ (stdBasis i j)) + star (φ (stdBasis j i)) -
          (star (φ (stdBasis i j)) - star (φ (stdBasis j i))) =
          (2 : ℂ) • star (φ (stdBasis j i)) := by rw [two_smul]; abel
      have hrhs : φ (stdBasis i j) + φ (stdBasis j i) -
          (φ (stdBasis j i) - φ (stdBasis i j)) =
          (2 : ℂ) • φ (stdBasis i j) := by rw [two_smul]; abel
      exact hlhs.symm.trans (hdiff.trans hrhs)
    simpa [smul_smul] using congrArg (fun a : A ↦ (2⁻¹ : ℂ) • a) hsub
  · intro hC x hx
    rw [IsSelfAdjoint, apply_eq_sum_choiMatrix φ x, star_sum]
    have hstar (i j : n) : star (choiMatrix φ i j) = choiMatrix φ j i := by
      simpa [star_apply] using congrArg (fun M ↦ M j i) hC.star_eq
    have hx_entry (i j : n) : star (x i j) = x j i := by
      simpa [star_apply] using congrArg (fun M ↦ M j i) hx.star_eq
    simp only [star_sum, star_smul, hx_entry, hstar]; rw [Finset.sum_comm]

/-- **Jamiołkowski's Theorem**: $\varphi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$ preserves positive
semidefiniteness if and only if its Choi matrix $C_\varphi$ is block positive. -/
theorem forall_nonneg_iff_isBlockPositive_choiMatrix {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    (∀ x : CStarMatrix n n ℂ, 0 ≤ x → 0 ≤ φ x) ↔ IsBlockPositive (choiMatrix φ) := by
  have hform (ξ : n → ℂ) (η : m → ℂ) :
      (∑ i : n, ∑ j : n, ∑ k : m, ∑ l : m,
          star (ξ i * η k) * choiMatrix φ i j k l * (ξ j * η l)) =
        ∑ k : m, ∑ l : m, star (η k) * φ (ketBra (star ξ) (star ξ)) k l * η l := by
    rw [apply_eq_sum_choiMatrix φ (ketBra (star ξ) (star ξ))]
    simp only [choiMatrix_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply, ketBra_apply,
      Pi.star_apply, star_star, smul_eq_mul, star_mul, Finset.mul_sum, Finset.sum_mul]
    rw [sum_comm4]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [isBlockPositive_iff]
  constructor
  · intro hpos ξ η; rw [hform]
    exact nonneg_iff_forall_sum_nonneg.mp (hpos _ (ketBra_self_nonneg (star ξ))) η
  · intro hbp x hx
    obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    have hdecomp : star R * R = ∑ r : n, ketBra (fun i ↦ star (R r i)) (fun i ↦ star (R r i)) := by
      ext i j; simp [CStarMatrix.mul_apply, CStarMatrix.sum_apply, star_apply, ketBra_apply]
    rw [hdecomp, map_sum]
    refine Finset.sum_nonneg fun r _ ↦ nonneg_iff_forall_sum_nonneg.mpr fun η ↦ ?_
    have hr := hbp (fun i ↦ R r i) η; rw [hform] at hr; simpa [Pi.star_def] using hr
end IntroCorrespondences

/-! ### 4. Completely positive cone, `adMap`, generalized Choi maps, and COIs -/

section CompletelyPositiveCone
variable {n m k : Type*} [Fintype n] [Fintype m] [Fintype k]

/-- Choi's theorem for `IsCompletelyPositive`: $\varphi \in \mathbb{CP} \iff 0 \le C_\varphi$. -/
theorem isCompletelyPositive_iff_choiMatrix_nonneg [DecidableEq n]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsCompletelyPositive φ ↔ 0 ≤ choiMatrix φ :=
  (isCompletelyPositive_iff φ).trans
    (CompletelyPositiveMap.exists_completelyPositiveMap_iff_choiMatrix_nonneg φ)

/-- Matrix-amplification characterization of `IsCompletelyPositive`. -/
theorem isCompletelyPositive_iff_forall_map_nonneg
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsCompletelyPositive φ ↔
      ∀ (r : ℕ) (M : CStarMatrix (Fin r) (Fin r) (CStarMatrix n n ℂ)), 0 ≤ M → 0 ≤ M.map φ := by
  rw [isCompletelyPositive_iff]
  exact ⟨fun ⟨ψ, hψ⟩ _ M hM ↦ hψ ▸ ψ.map_cstarMatrix_nonneg M hM,
    fun h ↦ ⟨{ toLinearMap := φ, map_cstarMatrix_nonneg' := h }, rfl⟩⟩

/-- Kraus-representation characterization of `IsCompletelyPositive`. -/
theorem isCompletelyPositive_iff_exists_kraus
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsCompletelyPositive φ ↔
      ∃ K : (n × m) → CStarMatrix n m ℂ, ∀ X, φ X = ∑ s : n × m, (K s).conjTranspose * X * K s :=
  (isCompletelyPositive_iff φ).trans (exists_completelyPositiveMap_iff_exists_kraus φ)

/-- The identity linear map on $M_n(\mathbb{C})$ is completely positive. -/
theorem isCompletelyPositive_id :
    IsCompletelyPositive (LinearMap.id : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) := by
  classical
  rw [isCompletelyPositive_iff_choiMatrix_nonneg, choiMatrix_id]
  exact universalChoi_nonneg

/-- Composition of completely positive maps is completely positive. -/
theorem IsCompletelyPositive.comp {ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix k k ℂ}
    {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ}
    (hψ : IsCompletelyPositive ψ) (hφ : IsCompletelyPositive φ) :
    IsCompletelyPositive (ψ.comp φ) := by
  rw [isCompletelyPositive_iff_forall_map_nonneg] at hψ hφ ⊢; intro r M hM
  have hcomp : M.map (ψ.comp φ) = (M.map φ).map ψ := by ext p q a b; rfl
  exact hcomp ▸ hψ r (M.map φ) (hφ r M hM)

/-- The zero linear map is completely positive. -/
theorem isCompletelyPositive_zero :
    IsCompletelyPositive (0 : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) := by
  rw [isCompletelyPositive_iff_forall_map_nonneg]; intro r M _
  have h0 : M.map (0 : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) = 0 := by ext p q a b; rfl
  rw [h0]

/-- Every completely positive map is positive ($1$-positive). -/
theorem IsCompletelyPositive.map_nonneg {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ}
    (hφ : IsCompletelyPositive φ) {x : CStarMatrix n n ℂ} (hx : 0 ≤ x) : 0 ≤ φ x := by
  rcases (isCompletelyPositive_iff φ).mp hφ with ⟨ψ, rfl⟩
  exact _root_.map_nonneg ψ hx

/-- Sum of two completely positive maps is completely positive. -/
theorem IsCompletelyPositive.add {φ ψ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ}
    (hφ : IsCompletelyPositive φ) (hψ : IsCompletelyPositive ψ) :
    IsCompletelyPositive (φ + ψ) := by
  classical
  rw [isCompletelyPositive_iff_choiMatrix_nonneg] at hφ hψ ⊢
  have hadd : choiMatrix (φ + ψ) = choiMatrix φ + choiMatrix ψ := map_add choiEquiv φ ψ
  rw [hadd]
  exact add_nonneg hφ hψ

/-- Nonnegative scalar multiple of a completely positive map is completely positive. -/
theorem IsCompletelyPositive.smul {c : ℂ} (hc : 0 ≤ c)
    {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ} (hφ : IsCompletelyPositive φ) :
    IsCompletelyPositive (c • φ) := by
  classical
  rw [isCompletelyPositive_iff_choiMatrix_nonneg] at hφ ⊢
  have hsmul : choiMatrix (c • φ) = c • choiMatrix φ := map_smul choiEquiv c φ
  rw [hsmul]
  exact smul_nonneg hc hφ
end CompletelyPositiveCone

section AdMapAndGenChoi
/-- Every conjugation map $\mathrm{Ad}_s$ is completely positive. -/
theorem isCompletelyPositive_adMap {n : Type*} [Fintype n] (s : CStarMatrix n n ℂ) :
    IsCompletelyPositive (adMap s) :=
  (isCompletelyPositive_iff (adMap s)).mpr ⟨krausMap (fun _ : Unit ↦ s), by rw [adMap_def]; rfl⟩

@[simp] theorem adMap_one {n : Type*} [Fintype n] [DecidableEq n] :
    adMap (1 : CStarMatrix n n ℂ) = LinearMap.id := by ext x i j; simp [adMap_apply]

@[simp] theorem adMap_zero {n : Type*} [Fintype n] :
    adMap (0 : CStarMatrix n n ℂ) = 0 := by ext x i j; simp [adMap_apply]

@[simp] theorem adMap_comp_adMap {n : Type*} [Fintype n] (s t : CStarMatrix n n ℂ) :
    (adMap t).comp (adMap s) = adMap (s * t) := by
  ext x i j; simp [adMap_apply, star_mul, mul_assoc]

/-- Action of $\mathrm{Ad}_s$ on ket-bras:
$\mathrm{Ad}_s(|\xi\rangle\langle\eta|) = |s^* \xi\rangle\langle s^* \eta|$. -/
theorem adMap_ketBra {n : Type*} [Fintype n] (s : CStarMatrix n n ℂ) (ξ η : n → ℂ) :
    adMap s (ketBra ξ η) =
      ketBra ((ofMatrix.symm s).conjTranspose *ᵥ ξ) ((ofMatrix.symm s).conjTranspose *ᵥ η) :=
  (adMap_apply s (ketBra ξ η)).trans (conjTranspose_mul_ketBra_mul s ξ η)

/-- Explicit Choi matrix of $\mathrm{Ad}_s$:
$C_{\mathrm{Ad}_s} = |\tilde{s}\rangle\langle\tilde{s}|$. -/
theorem choiMatrix_adMap {n : Type*} [Fintype n] [DecidableEq n] (s : CStarMatrix n n ℂ) :
    choiMatrix (adMap s) = bipartiteKetBra (tildeVec s) (tildeVec s) := by
  ext i j k l
  rw [choiMatrix_apply, adMap_apply, bipartiteKetBra_apply,
    bipartiteCoordEquiv_tildeVec, bipartiteCoordEquiv_tildeVec, star_star]
  change (∑ b : n, (∑ a : n, (star s) k a * stdBasis i j a b) * s b l) = star (s i k) * s j l
  rw [Fintype.sum_eq_single j fun b hb ↦ by
    rw [Finset.sum_eq_zero fun a _ ↦ by simp [stdBasis_apply, Ne.symm hb], zero_mul]]
  rw [Fintype.sum_eq_single i fun a ha ↦ by simp [stdBasis_apply, Ne.symm ha]]
  simp [star_apply]

@[simp] theorem genChoi_universalChoi {n m : Type*} [DecidableEq n]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    genChoi (universalChoi n) φ = choiMatrix φ := by
  rw [genChoi_def, choiMatrix_def]

/-- Composition identity $C^{C_\sigma}_\varphi = (\mathrm{id}_n \otimes \varphi)(C_\sigma) =
C_{\varphi \circ \sigma}$. -/
@[simp] theorem genChoi_choiMatrix {n m : Type*} [DecidableEq n]
    (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ)
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    genChoi (choiMatrix σ) φ = choiMatrix (φ.comp σ) := by
  ext i j a b; simp [genChoi_apply, choiMatrix_apply]

/-- Vector-induced generalized Choi matrix $C^s_\varphi = (\mathrm{id}_n \otimes \varphi)
(|\tilde{s}\rangle\langle\tilde{s}|)$ associated to $s \in M_n(\mathbb{C})$. -/
@[nolint defsWithUnderscore]
def vecChoi {n m : Type*} [Fintype n] [DecidableEq n] (s : CStarMatrix n n ℂ)
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) : CStarMatrix n n (CStarMatrix m m ℂ) :=
  genChoi (bipartiteKetBra (tildeVec s) (tildeVec s)) φ

/-- Explicit definition of `vecChoi` in terms of `genChoi` and `tildeVec`. -/
theorem vecChoi_def {n m : Type*} [Fintype n] [DecidableEq n] (s : CStarMatrix n n ℂ)
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    vecChoi s φ = genChoi (bipartiteKetBra (tildeVec s) (tildeVec s)) φ := by rfl

@[simp, grind =] theorem vecChoi_apply {n m : Type*} [Fintype n] [DecidableEq n]
    (s : CStarMatrix n n ℂ) (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) (i j : n) :
    vecChoi s φ i j = φ (bipartiteKetBra (tildeVec s) (tildeVec s) i j) := by
  rw [vecChoi_def, genChoi_apply]

/-- Identity $C^s_\varphi = C_{\varphi \circ \mathrm{Ad}_s}$ relating `vecChoi` to precomposition
with $\mathrm{Ad}_s$. -/
theorem vecChoi_eq_choiMatrix_comp_adMap {n m : Type*} [Fintype n] [DecidableEq n]
    (s : CStarMatrix n n ℂ) (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    vecChoi s φ = choiMatrix (φ.comp (adMap s)) := by
  rw [vecChoi_def, ← choiMatrix_adMap, genChoi_choiMatrix]

@[simp, grind =] theorem basisSigma_apply {n : Type*} [Fintype n]
    (B : (n × n) → CStarMatrix n n ℂ) (i j : n) :
    basisSigma B i j = ∑ p : n × n, B p i j • B p := by simp [basisSigma_def, CStarMatrix.sum_apply]

@[simp, grind =] theorem basisChoi_apply {n m : Type*} [Fintype n]
    (B : (n × n) → CStarMatrix n n ℂ) (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) (i j : n) :
    basisChoi B φ i j = ∑ p : n × n, B p i j • φ (B p) := by
  simp [basisChoi_def, CStarMatrix.sum_apply]

/-- Identity $C^{\mathcal{B}}_\varphi = C^{\Sigma_{\mathcal{B}}}_\varphi =
(\mathrm{id}_n \otimes \varphi)(\Sigma_{\mathcal{B}})$. -/
theorem basisChoi_eq_genChoi {n m : Type*} [Fintype n] (B : (n × n) → CStarMatrix n n ℂ)
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    basisChoi B φ = genChoi (basisSigma B) φ := by
  ext i j a b; simp [basisChoi_apply, genChoi_apply, basisSigma_apply, map_sum, map_smul]

/-- Characterization of `IsCompleteOrderIso` via `Function.Bijective` and `LinearEquiv.ofBijective`.
-/
theorem isCompleteOrderIso_iff_bijective {n : Type*} [Fintype n]
    (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompleteOrderIso σ ↔
      ∃ h : Function.Bijective σ,
        IsCompletelyPositive σ ∧
          IsCompletelyPositive (LinearEquiv.ofBijective σ h).symm.toLinearMap := by
  rw [isCompleteOrderIso_iff]
  refine ⟨?_, fun ⟨h, h1, h2⟩ ↦ ⟨LinearEquiv.ofBijective σ h, rfl, h1, h2⟩⟩
  rintro ⟨e, rfl, h1, h2⟩; refine ⟨e.bijective, h1, ?_⟩
  have heq : LinearEquiv.ofBijective e.toLinearMap e.bijective = e := by ext x; rfl
  rwa [heq]

/-- Characterization of `IsCompleteOrderIso` via a two-sided completely positive inverse. -/
theorem isCompleteOrderIso_iff_exists_inv {n : Type*} [Fintype n]
    (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompleteOrderIso σ ↔
      IsCompletelyPositive σ ∧
        ∃ τ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ,
          IsCompletelyPositive τ ∧ σ.comp τ = LinearMap.id ∧ τ.comp σ = LinearMap.id := by
  rw [isCompleteOrderIso_iff]
  refine ⟨?_, fun ⟨hσ, τ, hτ, hστ, hτσ⟩ ↦ ⟨LinearEquiv.ofLinearMap σ τ hστ hτσ, rfl, hσ, hτ⟩⟩
  rintro ⟨e, rfl, h1, h2⟩; refine ⟨h1, e.symm.toLinearMap, h2, ?_, ?_⟩ <;> ext x <;> simp

/-- Linear equivalence $M_n(\mathbb{C}) \simeq_{\mathbb{C}} M_n(\mathbb{C})$ induced by
$\mathrm{Ad}_u$ for $u \in M_n(\mathbb{C})^\times$, with inverse $\mathrm{Ad}_{u^{-1}}$. -/
@[nolint defsWithUnderscore]
def adMapUnitEquiv {n : Type*} [Fintype n] [DecidableEq n] (u : (CStarMatrix n n ℂ)ˣ) :
    CStarMatrix n n ℂ ≃ₗ[ℂ] CStarMatrix n n ℂ :=
  LinearEquiv.ofLinearMap (adMap (u : CStarMatrix n n ℂ)) (adMap (↑u⁻¹ : CStarMatrix n n ℂ))
    (by rw [adMap_comp_adMap, Units.inv_mul, adMap_one])
    (by rw [adMap_comp_adMap, Units.mul_inv, adMap_one])

/-- Explicit formula for `adMapUnitEquiv`. -/
theorem adMapUnitEquiv_def {n : Type*} [Fintype n] [DecidableEq n] (u : (CStarMatrix n n ℂ)ˣ) :
    (adMapUnitEquiv u).toLinearMap = adMap (u : CStarMatrix n n ℂ) := by rfl

@[simp, grind =] theorem adMapUnitEquiv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (u : (CStarMatrix n n ℂ)ˣ) (x : CStarMatrix n n ℂ) :
    adMapUnitEquiv u x = adMap (u : CStarMatrix n n ℂ) x := by rfl

@[simp, grind =] theorem adMapUnitEquiv_symm_toLinearMap {n : Type*} [Fintype n] [DecidableEq n]
    (u : (CStarMatrix n n ℂ)ˣ) :
    (adMapUnitEquiv u).symm.toLinearMap = adMap (↑u⁻¹ : CStarMatrix n n ℂ) := by rfl

@[simp, grind =] theorem adMapUnitEquiv_symm_apply {n : Type*} [Fintype n] [DecidableEq n]
    (u : (CStarMatrix n n ℂ)ˣ) (x : CStarMatrix n n ℂ) :
    (adMapUnitEquiv u).symm x = adMap (↑u⁻¹ : CStarMatrix n n ℂ) x := by rfl

/-- For every nonsingular $s \in M_n(\mathbb{C})$, $\mathrm{Ad}_s$ is a complete order isomorphism.
-/
theorem isCompleteOrderIso_adMap_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {s : CStarMatrix n n ℂ} (hs : IsUnit s) : IsCompleteOrderIso (adMap s) := by
  obtain ⟨u, rfl⟩ := hs
  exact (isCompleteOrderIso_iff _).mpr
    ⟨adMapUnitEquiv u, adMapUnitEquiv_def u, isCompletelyPositive_adMap _,
      isCompletelyPositive_adMap _⟩
end AdMapAndGenChoi

end Papers.arxiv_2206_09324
