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

public import Papers.arxiv_2206_09324.TensorBridges

import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Bilinear Cone Duality and Paulsen–Shultz Basis Operators

Bilinear trace-transpose duality ($\mathbb{CP}^\circ = \mathbb{CP}$) and Paulsen–Shultz operator
theory for `arXiv:2206.09324v1`:
1. Symmetry, nondegeneracy, and positive-cone self-duality of `matrixPairing`.
2. Adjoint characterization, involution, contravariant functoriality, and CP-preservation of
   `transposeDual`, precomposition adjointness `mapPairing_comp_eq`, and
   `dualCone_completelyPositive`.
3. Matrix representation, Choi-matrix identity `choiMatrix_paulsenShultzM`, factorization
   `basisChoi_eq_choiMatrix_comp_paulsenShultzM`, and bijectivity of `paulsenShultzC`,
   `paulsenShultzCT`, and `paulsenShultzM` for bases of $M_n(\mathbb{C})$.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix
open CStarMatrix

namespace Papers.arxiv_2206_09324

private lemma sum_comm4_duality {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [AddCommMonoid M] (f : α → β → γ → δ → M) :
    (∑ i : α, ∑ j : β, ∑ a : γ, ∑ b : δ, f i j a b) =
      ∑ a : γ, ∑ b : δ, ∑ i : α, ∑ j : β, f i j a b := by
  refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm

/-! ### 1. Matrix pairing and positive-cone self-duality -/

section MatrixPairing
variable {k : Type*} [Fintype k]

/-- Symmetry $\langle X, Y \rangle = \langle Y, X \rangle$ of `matrixPairing`. -/
theorem matrixPairing_comm (X Y : CStarMatrix k k ℂ) :
    matrixPairing X Y = matrixPairing Y X := by simp only [matrixPairing_eq_sum, mul_comm]

@[simp, grind =] theorem matrixPairing_add_left (X₁ X₂ Y : CStarMatrix k k ℂ) :
    matrixPairing (X₁ + X₂) Y = matrixPairing X₁ Y + matrixPairing X₂ Y := by
  simp [matrixPairing_eq_sum, add_mul, Finset.sum_add_distrib]

@[simp, grind =] theorem matrixPairing_add_right (X Y₁ Y₂ : CStarMatrix k k ℂ) :
    matrixPairing X (Y₁ + Y₂) = matrixPairing X Y₁ + matrixPairing X Y₂ := by
  simp [matrixPairing_eq_sum, mul_add, Finset.sum_add_distrib]

@[simp, grind =] theorem matrixPairing_smul_left (c : ℂ) (X Y : CStarMatrix k k ℂ) :
    matrixPairing (c • X) Y = c * matrixPairing X Y := by
  simp [matrixPairing_eq_sum, mul_assoc, Finset.mul_sum]

@[simp, grind =] theorem matrixPairing_smul_right (c : ℂ) (X Y : CStarMatrix k k ℂ) :
    matrixPairing X (c • Y) = c * matrixPairing X Y := by
  simp [matrixPairing_eq_sum, mul_left_comm, Finset.mul_sum]

@[simp, grind =] theorem matrixPairing_zero_left (Y : CStarMatrix k k ℂ) :
    matrixPairing (0 : CStarMatrix k k ℂ) Y = 0 := by simp [matrixPairing_eq_sum]

@[simp, grind =] theorem matrixPairing_zero_right (X : CStarMatrix k k ℂ) :
    matrixPairing X (0 : CStarMatrix k k ℂ) = 0 := by simp [matrixPairing_eq_sum]

@[simp, grind =] theorem matrixPairing_stdBasis_left [DecidableEq k]
    (i j : k) (Y : CStarMatrix k k ℂ) : matrixPairing (stdBasis i j) Y = Y i j := by
  rw [matrixPairing_eq_sum]
  rw [Fintype.sum_eq_single i fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
    simp [stdBasis_apply, Ne.symm ha]]
  rw [Fintype.sum_eq_single j fun b hb ↦ by simp [stdBasis_apply, Ne.symm hb]]; simp

@[simp, grind =] theorem matrixPairing_stdBasis_right [DecidableEq k]
    (X : CStarMatrix k k ℂ) (i j : k) : matrixPairing X (stdBasis i j) = X i j := by
  rw [matrixPairing_comm, matrixPairing_stdBasis_left]

/-- Left nondegeneracy of `matrixPairing`. -/
theorem matrixPairing_ext_left {X₁ X₂ : CStarMatrix k k ℂ}
    (h : ∀ Y, matrixPairing X₁ Y = matrixPairing X₂ Y) : X₁ = X₂ := by
  classical ext i j; simpa using h (stdBasis i j)

/-- Self-duality of the positive semidefinite cone in $M_k(\mathbb{C})$ under `matrixPairing`. -/
theorem nonneg_iff_forall_matrixPairing_nonneg (A : CStarMatrix k k ℂ) :
    0 ≤ A ↔ ∀ B : CStarMatrix k k ℂ, 0 ≤ B → 0 ≤ matrixPairing A B := by
  constructor
  · intro hA B hB
    obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
    have hsum : matrixPairing A (star R * R) =
        ∑ r : k, ∑ i : k, ∑ j : k, star (R r i) * A i j * R r j := by
      simp only [matrixPairing_eq_sum, CStarMatrix.mul_apply, star_apply, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    exact hsum ▸ Finset.sum_nonneg fun r _ ↦ nonneg_iff_forall_sum_nonneg.mp hA (R r)
  · intro h; rw [nonneg_iff_forall_sum_nonneg]; intro x
    have hB := h (ketBra (star x) (star x)) (ketBra_self_nonneg (star x))
    have heq : matrixPairing A (ketBra (star x) (star x)) =
        ∑ i : k, ∑ j : k, star (x i) * A i j * x j := by
      simp only [matrixPairing_eq_sum, ketBra_apply, Pi.star_apply, star_star]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [heq] at hB
end MatrixPairing

/-! ### 2. Map duality and $\mathbb{CP}^\circ = \mathbb{CP}$ -/

section MapDuality
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Expansion $\langle \varphi, \psi \rangle = \sum_{i, j} \langle \varphi(E_{ij}),
\psi(E_{ij}) \rangle$. -/
theorem mapPairing_eq_sum (φ ψ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    mapPairing φ ψ = ∑ i : n, ∑ j : n, matrixPairing (φ (stdBasis i j)) (ψ (stdBasis i j)) := by
  simp only [mapPairing_def, matrixPairing_eq_sum, blockNonUnitalStarAlgEquiv_apply,
    choiMatrix_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- Symmetry $\langle \varphi, \psi \rangle = \langle \psi, \varphi \rangle$ of `mapPairing`. -/
theorem mapPairing_comm (φ ψ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    mapPairing φ ψ = mapPairing ψ φ := by
  rw [mapPairing_def, mapPairing_def]; exact matrixPairing_comm _ _

/-- Defining adjoint relation $\langle \varphi^*(x), y \rangle = \langle x, \varphi(y) \rangle$. -/
theorem matrixPairing_transposeDual_left (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (x : CStarMatrix m m ℂ) (y : CStarMatrix n n ℂ) :
    matrixPairing (transposeDual φ x) y = matrixPairing x (φ y) := by
  conv_rhs => rw [apply_eq_sum_choiMatrix φ y]
  simp only [choiMatrix_apply, matrixPairing_eq_sum, transposeDual_apply_entry,
    CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm4_duality]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Uniqueness of the transpose-dual map $\varphi^*$ by nondegeneracy of `matrixPairing`. -/
theorem eq_transposeDual_of_forall_matrixPairing
    {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ}
    {ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ}
    (h : ∀ (x : CStarMatrix m m ℂ) (y : CStarMatrix n n ℂ),
      matrixPairing (ψ x) y = matrixPairing x (φ y)) :
    ψ = transposeDual φ := by
  ext x : 1
  exact matrixPairing_ext_left fun y ↦ (h x y).trans (matrixPairing_transposeDual_left φ x y).symm

@[simp] theorem transposeDual_transposeDual [DecidableEq m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    transposeDual (transposeDual φ) = φ := by
  symm; refine eq_transposeDual_of_forall_matrixPairing fun y x ↦ ?_
  rw [matrixPairing_comm y _, matrixPairing_transposeDual_left, matrixPairing_comm]

@[simp] theorem transposeDual_id :
    transposeDual (LinearMap.id : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) = LinearMap.id := by
  symm; exact eq_transposeDual_of_forall_matrixPairing fun _ _ ↦ rfl

/-- Contravariant functoriality $(\psi \circ \varphi)^* = \varphi^* \circ \psi^*$. -/
theorem transposeDual_comp {k : Type*} [DecidableEq m] [Fintype k]
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix k k ℂ)
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    transposeDual (ψ.comp φ) = (transposeDual φ).comp (transposeDual ψ) := by
  symm; exact eq_transposeDual_of_forall_matrixPairing fun z x ↦ by
    simp [matrixPairing_transposeDual_left]

/-- `transposeDual` preserves and reflects complete positivity: $\varphi^* \in \mathbb{CP} \iff
\varphi \in \mathbb{CP}$. -/
@[simp] theorem isCompletelyPositive_transposeDual_iff
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsCompletelyPositive (transposeDual φ) ↔ IsCompletelyPositive φ := by
  classical
  rw [isCompletelyPositive_iff_choiMatrix_nonneg, isCompletelyPositive_iff_choiMatrix_nonneg,
    ← blockNonUnitalStarAlgEquiv_nonneg_iff, ← blockNonUnitalStarAlgEquiv_nonneg_iff]
  have hswap : blockNonUnitalStarAlgEquiv (choiMatrix (transposeDual φ)) =
      reindexₐ ℂ ℂ (Equiv.prodComm n m) (blockNonUnitalStarAlgEquiv (choiMatrix φ)) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [blockNonUnitalStarAlgEquiv_apply, choiMatrix_apply, transposeDual_apply_entry,
      matrixPairing_stdBasis_left]; rfl
  rw [hswap]
  simpa using NonUnitalStarAlgHom.map_le_map_iff (reindexₐ ℂ ℂ (Equiv.prodComm n m))
    (reindexₐ ℂ ℂ (Equiv.prodComm n m)).injective (x := 0)
    (y := blockNonUnitalStarAlgEquiv (choiMatrix φ))

/-- Precomposition adjointness $\langle \varphi \circ \sigma, \tau \rangle =
\langle \varphi, \tau \circ \sigma^* \rangle$ for `mapPairing`. -/
theorem mapPairing_comp_eq (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ)
    (φ τ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    mapPairing (φ.comp σ) τ = mapPairing φ (τ.comp (transposeDual σ)) := by
  rw [mapPairing_eq_sum, mapPairing_eq_sum]
  have hlhs (i j : n) : matrixPairing (φ (σ (stdBasis i j))) (τ (stdBasis i j)) =
      ∑ a : n, ∑ b : n, σ (stdBasis i j) a b *
        matrixPairing (φ (stdBasis a b)) (τ (stdBasis i j)) := by
    conv_lhs => rw [apply_eq_sum_choiMatrix φ (σ (stdBasis i j))]
    simp only [choiMatrix_apply, matrixPairing_eq_sum, CStarMatrix.sum_apply,
      CStarMatrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm4_duality]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ mul_assoc _ _ _
  have hrhs (a b : n) : matrixPairing (φ (stdBasis a b)) (τ (transposeDual σ (stdBasis a b))) =
      ∑ i : n, ∑ j : n, σ (stdBasis i j) a b *
        matrixPairing (φ (stdBasis a b)) (τ (stdBasis i j)) := by
    conv_lhs => rw [apply_eq_sum_choiMatrix τ (transposeDual σ (stdBasis a b))]
    simp_rw [choiMatrix_apply, transposeDual_apply_entry, matrixPairing_stdBasis_left]
    simp only [matrixPairing_eq_sum, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [sum_comm4_duality]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [LinearMap.comp_apply, hlhs, hrhs]; exact sum_comm4_duality _

/-- Self-duality $\mathbb{CP}^\circ = \mathbb{CP}$ of the cone of completely positive linear maps
under `mapPairing`. -/
theorem dualCone_completelyPositive :
    dualCone {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ | IsCompletelyPositive φ} =
      {φ | IsCompletelyPositive φ} := by
  ext φ
  rw [mem_dualCone_iff, Set.mem_ofPred_eq, isCompletelyPositive_iff_choiMatrix_nonneg,
    ← blockNonUnitalStarAlgEquiv_nonneg_iff, nonneg_iff_forall_matrixPairing_nonneg]
  constructor
  · intro h B hB
    let ψ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ :=
      choiEquiv.symm (blockNonUnitalStarAlgEquiv.symm B)
    have hchoi : choiMatrix ψ = blockNonUnitalStarAlgEquiv.symm B :=
      choiEquiv.apply_symm_apply _
    have hψ : IsCompletelyPositive ψ := by
      rw [isCompletelyPositive_iff_choiMatrix_nonneg, hchoi,
        blockNonUnitalStarAlgEquiv_symm_nonneg_iff]; exact hB
    have hpair := h ψ hψ
    rwa [mapPairing_def, hchoi, StarAlgEquiv.apply_symm_apply] at hpair
  · intro h ψ hψ
    rw [mapPairing_def]
    exact h _ ((blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr
      ((isCompletelyPositive_iff_choiMatrix_nonneg ψ).mp hψ))
end MapDuality

/-! ### 3. Paulsen–Shultz operator identities and bijectivity -/

section PaulsenShultz
variable {n : Type*} [Fintype n]

/-- When $\mathcal{B}$ is a $\mathbb{C}$-basis of $M_n(\mathbb{C})$, $C_{\mathcal{B}}$ is bijective.
-/
theorem bijective_paulsenShultzC (B : Module.Basis (n × n) ℂ (CStarMatrix n n ℂ)) :
    Function.Bijective (paulsenShultzC B) := by
  have heq : paulsenShultzC B = ((stdUnitsBasis n).equiv B (Equiv.refl (n × n))).toLinearMap :=
    (stdUnitsBasis n).ext fun p ↦ by
      rw [paulsenShultzC_def, Module.Basis.constr_basis, LinearEquiv.coe_coe,
        Module.Basis.equiv_apply, Equiv.refl_apply]
  exact heq ▸ ((stdUnitsBasis n).equiv B (Equiv.refl (n × n))).bijective

variable [DecidableEq n]

/-- The matrix of $M_{\mathcal{B}}$ in `stdUnitsBasis n` equals
$[C_{\mathcal{B}}] [C_{\mathcal{B}}]^{\mathsf{T}}$. -/
theorem toMatrix_paulsenShultzM (B : (n × n) → CStarMatrix n n ℂ) :
    LinearMap.toMatrix (stdUnitsBasis n) (stdUnitsBasis n) (paulsenShultzM B) =
      paulsenShultzMatrix B * (paulsenShultzMatrix B).transpose := by
  rw [paulsenShultzM_def, LinearMap.toMatrix_comp (stdUnitsBasis n) (stdUnitsBasis n)
    (stdUnitsBasis n), toMatrix_paulsenShultzCT, ← paulsenShultzMatrix_def]

@[simp, grind =] theorem paulsenShultzM_stdBasis (B : (n × n) → CStarMatrix n n ℂ) (i j : n) :
    paulsenShultzM B (stdBasis i j) = ∑ q : n × n, B q i j • B q := by
  rw [paulsenShultzM_def, LinearMap.comp_apply, paulsenShultzCT_stdBasis, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, paulsenShultzC_stdBasis]

/-- Fundamental Paulsen–Shultz Choi identity $C_{M_{\mathcal{B}}} = \Sigma_{\mathcal{B}} =
\sum_q B_q \otimes B_q$. -/
@[simp] theorem choiMatrix_paulsenShultzM (B : (n × n) → CStarMatrix n n ℂ) :
    choiMatrix (paulsenShultzM B) = basisSigma B := by
  ext i j a b; rw [choiMatrix_apply, paulsenShultzM_stdBasis, basisSigma_apply]

/-- Fundamental factorization $C^{\mathcal{B}}_\varphi = C_{\varphi \circ M_{\mathcal{B}}}$ reducing
basis-induced Choi matrices to standard Choi matrices precomposed with $M_{\mathcal{B}}$. -/
theorem basisChoi_eq_choiMatrix_comp_paulsenShultzM {m : Type*}
    (B : (n × n) → CStarMatrix n n ℂ) (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    basisChoi B φ = choiMatrix (φ.comp (paulsenShultzM B)) := by
  rw [basisChoi_eq_genChoi, ← choiMatrix_paulsenShultzM, genChoi_choiMatrix]

/-- When $\mathcal{B}$ is a $\mathbb{C}$-basis of $M_n(\mathbb{C})$, $[C_{\mathcal{B}}]$ is
invertible. -/
theorem isUnit_paulsenShultzMatrix (B : Module.Basis (n × n) ℂ (CStarMatrix n n ℂ)) :
    IsUnit (paulsenShultzMatrix B) := by
  let e : CStarMatrix n n ℂ ≃ₗ[ℂ] CStarMatrix n n ℂ :=
    LinearEquiv.ofBijective (paulsenShultzC B) (bijective_paulsenShultzC B)
  have he : e.toLinearMap = paulsenShultzC B := rfl
  refine ⟨⟨paulsenShultzMatrix B,
    LinearMap.toMatrix (stdUnitsBasis n) (stdUnitsBasis n) e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
  · rw [paulsenShultzMatrix_def, ← he,
      ← LinearMap.toMatrix_comp (stdUnitsBasis n) (stdUnitsBasis n) (stdUnitsBasis n),
      LinearEquiv.comp_symm, LinearMap.toMatrix_id]
  · rw [paulsenShultzMatrix_def, ← he,
      ← LinearMap.toMatrix_comp (stdUnitsBasis n) (stdUnitsBasis n) (stdUnitsBasis n),
      LinearEquiv.symm_comp, LinearMap.toMatrix_id]

/-- When $\mathcal{B}$ is a $\mathbb{C}$-basis of $M_n(\mathbb{C})$, $C_{\mathcal{B}}^T$ is
bijective. -/
theorem bijective_paulsenShultzCT (B : Module.Basis (n × n) ℂ (CStarMatrix n n ℂ)) :
    Function.Bijective (paulsenShultzCT B) := by
  obtain ⟨u, hu⟩ := isUnit_paulsenShultzMatrix B
  have h1 : (paulsenShultzMatrix B).transpose * (↑u⁻¹ : Matrix (n × n) (n × n) ℂ).transpose = 1 :=
    by rw [← hu, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  have h2 : (↑u⁻¹ : Matrix (n × n) (n × n) ℂ).transpose * (paulsenShultzMatrix B).transpose = 1 :=
    by rw [← hu, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  rw [paulsenShultzCT_def]
  exact (Matrix.toLinOfInv (stdUnitsBasis n) (stdUnitsBasis n) h1 h2).bijective

/-- When $\mathcal{B}$ is a $\mathbb{C}$-basis of $M_n(\mathbb{C})$, $M_{\mathcal{B}} =
C_{\mathcal{B}} \circ C_{\mathcal{B}}^T$ is bijective. -/
theorem bijective_paulsenShultzM (B : Module.Basis (n × n) ℂ (CStarMatrix n n ℂ)) :
    Function.Bijective (paulsenShultzM B) := by
  rw [paulsenShultzM_def]
  exact (bijective_paulsenShultzC B).comp (bijective_paulsenShultzCT B)
end PaulsenShultz

end Papers.arxiv_2206_09324
