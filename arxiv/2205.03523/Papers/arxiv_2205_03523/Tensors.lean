module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih Yu Chang, "Random Parametrization Double Tensors Integrals and Their Applications",
arXiv:2205.03523 (v1), https://arxiv.org/abs/2205.03523. Original paper copyright (c) 2022 Shih Yu
Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Multi-Index Einstein Tensors, Spectral Decomposition, and Functional Calculus

This module develops the multi-index complex tensor algebra under the Einstein product and its
Hermitian spectral calculus for `arXiv:2205.03523v1`:

1. Multi-index sets `TensorIdx N I = (k : Fin N) → Fin (I k)` of cardinality
   `dimProd N I = ∏ k, I k`, partitioned complex tensors `Tensor M N I J`, square tensors
   `SquareTensor N I`, column tensors `ColTensor N I`, and the canonical star-algebra isomorphism
   `unpartitionAlgEquiv` with `dimProd N I × dimProd N I` complex matrices.
2. The Einstein product `einsteinProd`, trace `tensorTrace`, Frobenius inner product `tensorInner`,
   commutator `tensorCommutator`, and Hermitian modulus `tensorAbs`, together with submultiplicative
   spectral norm bounds and nondegeneracy of the trace pairing.
3. Hermitian eigen-decomposition (`eigenVal`, `eigenVecCol`, `eigenProj`), spectral functional
   calculus sums `spectralFunSum`, unitary norm bounds, and bridges to `cfc` and `CFC.rpow`.
4. Finite-dimensional Lipschitz spectral perturbation (`norm_spectralFunSum_sub_le`) and Ando's
   fractional-power operator norm inequality (`norm_rpow_sub_rpow_le`).

## Main declarations

- `TensorIdx`, `dimProd`, `Tensor`, `SquareTensor`, `ColTensor`,
  `unpartitionIdxEquiv`, `unpartitionAlgEquiv`.
- `einsteinProd`, `tensorTrace`, `tensorInner`, `tensorCommutator`, `tensorAbs`,
  `exists_posDef_transpose_einsteinProd_not_isHermitian`.
- `eigenVal`, `eigenVecCol`, `eigenProj`, `hermitian_spectral_decomp`, `spectralFunSum`,
  `spectralFunSum_ofReal_eq_cfc`, `spectralFunSum_rpow_eq`, `posDef_rpow`, `posSemidef_rpow`.
- `norm_spectralFunSum_sub_le`, `norm_rpow_sub_rpow_le`.

## Source correspondence

- `\label{sec:Fundamental of Tensors}`: `TensorIdx`, `dimProd`, `Tensor`, `SquareTensor`,
  `ColTensor`, `unpartitionIdxEquiv`, `unpartitionAlgEquiv`.
- `\label{eq: Einstein product definition}`: `einsteinProd`, `einsteinProd_apply`,
  `norm_einsteinProd_le`.
- `\label{eq: tensor trace def}`: `tensorTrace`, `tensorTrace_apply`,
  `tensorTrace_einsteinProd_comm`.
- `\label{eq: tensor inner product def}`: `tensorInner`, `tensorInner_self_eq_zero_iff`,
  `eq_zero_of_forall_tensorTrace_einsteinProd_eq_zero`.
- `\label{eq:Hermitian Eigen Decom}`: `eigenVal`, `eigenVecCol`, `eigenProj`,
  `tensorInner_eigenVecCol_self`, `tensorInner_eigenVecCol_eq_zero_of_ne`, `sum_eigenProj`,
  `hermitian_spectral_decomp`, `norm_eigenProj`, `spectralFunSum`, `einsteinProd_spectralFunSum`,
  `norm_spectralFunSum_le_dimProd_mul`, `norm_spectralFunSum_le`.
- `\label{thm:15lma}` (commutator and tensor modulus notation): `tensorCommutator`, `tensorAbs`,
  `exists_posDef_transpose_einsteinProd_not_isHermitian`.
- `\label{lma:conv of T psi t}` (Lipschitz perturbation of spectral functions):
  `norm_spectralFunSum_sub_le`.
- `\label{thm:16thm}` (fractional-power operator norm bound): `norm_rpow_sub_rpow_le`.

## Formalization Notes

- Section 6 (notation preceding `\label{thm:15lma}`, `arXiv:2205.03523v1`) writes the tensor
  modulus of $\mathcal{A} \in \mathbb{C}^{I_1 \times \cdots \times I_N \times I_1 \times \cdots
  \times I_N}$ with the ordinary transpose $\sqrt{\mathcal{A}^{\mathrm{T}} \star_N \mathcal{A}}$
  rather than the conjugate transpose $\sqrt{\mathcal{A}^{\mathrm{H}} \star_N \mathcal{A}}$. Over
  $\mathbb{C}$, even for a positive-definite Hermitian tensor $\mathcal{A}$, the product
  $\mathcal{A}^{\mathrm{T}} \star_N \mathcal{A}$ need not be Hermitian and need not admit any
  Hermitian square root (`exists_posDef_transpose_einsteinProd_not_isHermitian`).
  `tensorAbs` uses the conjugate transpose `CFC.sqrt (einsteinProd Aᴴ A)`, so that
  `tensorAbs A = A` holds for every positive-semidefinite tensor `A` as used in `\label{thm:15lma}`.
-/

public section

open Matrix Unitary
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators NNReal

namespace Papers.arxiv_2205_03523

/-! ### Multi-Indices and Partitioned Tensor Carriers -/

/-- Multi-index type `(k : Fin N) → Fin (I k)` indexing an `N`-mode tensor block of dimensions
`I₀ × ⋯ × I_{N-1}`. -/
abbrev TensorIdx (N : ℕ) (I : Fin N → ℕ) : Type :=
  (k : Fin N) → Fin (I k)

/-- Product of mode dimensions $\mathbb{I}_1^N = \prod_{k=0}^{N-1} I_k$. -/
def dimProd (N : ℕ) (I : Fin N → ℕ) : ℕ :=
  ∏ k : Fin N, I k

lemma dimProd_def (N : ℕ) (I : Fin N → ℕ) : dimProd N I = ∏ k : Fin N, I k := by
  rfl

/-- The cardinality of the multi-index type `TensorIdx N I` equals `dimProd N I`. -/
lemma card_tensorIdx (N : ℕ) (I : Fin N → ℕ) :
    Fintype.card (TensorIdx N I) = dimProd N I := by
  simp [TensorIdx, dimProd_def]

/-- `dimProd N I` is positive if and only if `TensorIdx N I` is nonempty. -/
lemma dimProd_pos_iff (N : ℕ) (I : Fin N → ℕ) :
    0 < dimProd N I ↔ Nonempty (TensorIdx N I) := by
  rw [← card_tensorIdx, Fintype.card_pos_iff]

/-- `TensorIdx N I` is nonempty if and only if every mode dimension `I k` is positive. -/
lemma nonempty_tensorIdx_iff (N : ℕ) (I : Fin N → ℕ) :
    Nonempty (TensorIdx N I) ↔ ∀ k, 0 < I k := by
  rw [Classical.nonempty_pi]
  exact forall_congr' fun k ↦ Fin.pos_iff_nonempty.symm

/-- A complex order-`(M + N)` tensor partitioned into `M` row modes `I` and `N` column modes `J`. -/
abbrev Tensor (M N : ℕ) (I : Fin M → ℕ) (J : Fin N → ℕ) : Type :=
  Matrix (TensorIdx M I) (TensorIdx N J) ℂ

/-- A square complex order-`2N` tensor with matching row and column mode dimensions `I`. -/
abbrev SquareTensor (N : ℕ) (I : Fin N → ℕ) : Type :=
  Matrix (TensorIdx N I) (TensorIdx N I) ℂ

/-- A column complex tensor of mode dimensions `I₁ × ⋯ × I_N × 1`. -/
abbrev ColTensor (N : ℕ) (I : Fin N → ℕ) : Type :=
  Tensor N 1 I (fun _ ↦ 1)

/-- Canonical bijection flattening `TensorIdx N I` into `Fin (dimProd N I)`. -/
noncomputable def unpartitionIdxEquiv (N : ℕ) (I : Fin N → ℕ) :
    TensorIdx N I ≃ Fin (dimProd N I) :=
  (Fintype.equivFin (TensorIdx N I)).trans (finCongr (card_tensorIdx N I))

lemma unpartitionIdxEquiv_def (N : ℕ) (I : Fin N → ℕ) :
    unpartitionIdxEquiv N I =
      (Fintype.equivFin (TensorIdx N I)).trans (finCongr (card_tensorIdx N I)) := by
  rfl

/-- Canonical `ℂ`-star-algebra equivalence between `SquareTensor N I` and
`dimProd N I × dimProd N I` complex matrices induced by `unpartitionIdxEquiv`. -/
noncomputable def unpartitionAlgEquiv (N : ℕ) (I : Fin N → ℕ) :
    SquareTensor N I ≃⋆ₐ[ℂ] Matrix (Fin (dimProd N I)) (Fin (dimProd N I)) ℂ :=
  StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ ℂ (unpartitionIdxEquiv N I)) fun X ↦ by
    ext i j
    simp [star_eq_conjTranspose]

lemma unpartitionAlgEquiv_def (N : ℕ) (I : Fin N → ℕ) :
    unpartitionAlgEquiv N I =
      StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ ℂ (unpartitionIdxEquiv N I)) (fun X ↦ by
        ext i j; simp [star_eq_conjTranspose]) := by
  rfl

@[simp, grind =]
lemma unpartitionAlgEquiv_apply (N : ℕ) (I : Fin N → ℕ) (X : SquareTensor N I)
    (i j : Fin (dimProd N I)) :
    unpartitionAlgEquiv N I X i j =
      X ((unpartitionIdxEquiv N I).symm i) ((unpartitionIdxEquiv N I).symm j) := by
  rfl

@[simp, grind =]
lemma unpartitionAlgEquiv_symm_apply (N : ℕ) (I : Fin N → ℕ)
    (Y : Matrix (Fin (dimProd N I)) (Fin (dimProd N I)) ℂ) (i j : TensorIdx N I) :
    (unpartitionAlgEquiv N I).symm Y i j =
      Y (unpartitionIdxEquiv N I i) (unpartitionIdxEquiv N I j) := by
  rfl

/-! ### Einstein Product, Trace, Inner Product, Commutator, and Modulus -/

section EinsteinAlgebra

variable {M N L K_len : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ} {K : Fin L → ℕ} {P : Fin K_len → ℕ}

/-- The `N`-mode Einstein product $\mathcal{X} \star_N \mathcal{Y}$ contracting the shared `N`-mode
multi-index `TensorIdx N J`. -/
def einsteinProd (X : Tensor M N I J) (Y : Tensor N L J K) : Tensor M L I K :=
  X * Y

lemma einsteinProd_def (X : Tensor M N I J) (Y : Tensor N L J K) :
    einsteinProd X Y = X * Y := by
  rfl

/-- Entrywise expansion of the Einstein product over all shared multi-indices `TensorIdx N J`. -/
@[simp, grind =]
lemma einsteinProd_apply (X : Tensor M N I J) (Y : Tensor N L J K)
    (i : TensorIdx M I) (k : TensorIdx L K) :
    einsteinProd X Y i k = ∑ j : TensorIdx N J, X i j * Y j k := by
  exact Matrix.mul_apply

lemma einsteinProd_assoc (X : Tensor M N I J) (Y : Tensor N L J K) (Z : Tensor L K_len K P) :
    einsteinProd (einsteinProd X Y) Z = einsteinProd X (einsteinProd Y Z) := by
  exact Matrix.mul_assoc X Y Z

lemma einsteinProd_add (X : Tensor M N I J) (Y₁ Y₂ : Tensor N L J K) :
    einsteinProd X (Y₁ + Y₂) = einsteinProd X Y₁ + einsteinProd X Y₂ := by
  exact Matrix.mul_add X Y₁ Y₂

lemma add_einsteinProd (X₁ X₂ : Tensor M N I J) (Y : Tensor N L J K) :
    einsteinProd (X₁ + X₂) Y = einsteinProd X₁ Y + einsteinProd X₂ Y := by
  exact Matrix.add_mul X₁ X₂ Y

lemma einsteinProd_sub (X : Tensor M N I J) (Y₁ Y₂ : Tensor N L J K) :
    einsteinProd X (Y₁ - Y₂) = einsteinProd X Y₁ - einsteinProd X Y₂ := by
  exact Matrix.mul_sub X Y₁ Y₂

lemma sub_einsteinProd (X₁ X₂ : Tensor M N I J) (Y : Tensor N L J K) :
    einsteinProd (X₁ - X₂) Y = einsteinProd X₁ Y - einsteinProd X₂ Y := by
  exact Matrix.sub_mul X₁ X₂ Y

lemma smul_einsteinProd {α : Type*} [Monoid α] [DistribMulAction α ℂ] [IsScalarTower α ℂ ℂ]
    (c : α) (X : Tensor M N I J) (Y : Tensor N L J K) :
    einsteinProd (c • X) Y = c • einsteinProd X Y := by
  exact Matrix.smul_mul c X Y

lemma einsteinProd_smul {α : Type*} [Monoid α] [DistribMulAction α ℂ] [SMulCommClass α ℂ ℂ]
    (X : Tensor M N I J) (c : α) (Y : Tensor N L J K) :
    einsteinProd X (c • Y) = c • einsteinProd X Y := by
  exact Matrix.mul_smul X c Y

@[simp, grind =]
lemma einsteinProd_zero (X : Tensor M N I J) :
    einsteinProd X (0 : Tensor N L J K) = 0 := by
  exact Matrix.mul_zero X

@[simp, grind =]
lemma zero_einsteinProd (Y : Tensor N L J K) :
    einsteinProd (0 : Tensor M N I J) Y = 0 := by
  exact Matrix.zero_mul Y

@[simp, grind =]
lemma einsteinProd_one (X : Tensor M N I J) :
    einsteinProd X (1 : SquareTensor N J) = X := by
  exact Matrix.mul_one X

@[simp, grind =]
lemma one_einsteinProd (X : Tensor M N I J) :
    einsteinProd (1 : SquareTensor M I) X = X := by
  exact Matrix.one_mul X

@[simp, grind =]
lemma conjTranspose_einsteinProd (X : Tensor M N I J) (Y : Tensor N L J K) :
    (einsteinProd X Y)ᴴ = einsteinProd Yᴴ Xᴴ := by
  exact Matrix.conjTranspose_mul X Y

/-- Submultiplicativity of the spectral (`ℓ²` operator) norm under the Einstein product. -/
theorem norm_einsteinProd_le (X : Tensor M N I J) (Y : Tensor N L J K) :
    ‖einsteinProd X Y‖ ≤ ‖X‖ * ‖Y‖ := by
  exact Matrix.l2_opNorm_mul X Y

end EinsteinAlgebra

section TraceAndInner

variable {M N : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ}

/-- Trace $\mathrm{Tr}(\mathcal{X}) = \sum_{i} \mathcal{X}_{i,i}$ of a square tensor. -/
def tensorTrace (X : SquareTensor M I) : ℂ :=
  Matrix.trace X

lemma tensorTrace_def (X : SquareTensor M I) : tensorTrace X = Matrix.trace X := by
  rfl

/-- Diagonal-sum formula for `tensorTrace`. -/
lemma tensorTrace_apply (X : SquareTensor M I) :
    tensorTrace X = ∑ i : TensorIdx M I, X i i := by
  rfl

@[simp, grind =]
lemma tensorTrace_zero : tensorTrace (0 : SquareTensor M I) = 0 := by
  exact Matrix.trace_zero (TensorIdx M I) ℂ

lemma tensorTrace_add (X Y : SquareTensor M I) :
    tensorTrace (X + Y) = tensorTrace X + tensorTrace Y := by
  exact Matrix.trace_add X Y

lemma tensorTrace_sub (X Y : SquareTensor M I) :
    tensorTrace (X - Y) = tensorTrace X - tensorTrace Y := by
  exact Matrix.trace_sub X Y

lemma tensorTrace_smul {α : Type*} [DistribSMul α ℂ] (c : α) (X : SquareTensor M I) :
    tensorTrace (c • X) = c • tensorTrace X := by
  exact Matrix.trace_smul c X

/-- Cyclicity of `tensorTrace` under the Einstein product of compatibly shaped tensors. -/
theorem tensorTrace_einsteinProd_comm (X : Tensor M N I J) (Y : Tensor N M J I) :
    tensorTrace (einsteinProd X Y) = tensorTrace (einsteinProd Y X) := by
  exact Matrix.trace_mul_comm X Y

/-- Tensor inner product $\langle \mathcal{X}, \mathcal{Y} \rangle =
\mathrm{Tr}(\mathcal{X}^{\mathrm{H}} \star_M \mathcal{Y})$, conjugate-linear in its first argument
and linear in its second argument. -/
def tensorInner (X Y : Tensor M N I J) : ℂ :=
  tensorTrace (einsteinProd Xᴴ Y)

lemma tensorInner_def (X Y : Tensor M N I J) :
    tensorInner X Y = tensorTrace (einsteinProd Xᴴ Y) := by
  rfl

@[simp, grind =]
lemma tensorInner_zero_left (Y : Tensor M N I J) :
    tensorInner (0 : Tensor M N I J) Y = 0 := by
  simp [tensorInner_def]

@[simp, grind =]
lemma tensorInner_zero_right (X : Tensor M N I J) :
    tensorInner X (0 : Tensor M N I J) = 0 := by
  simp [tensorInner_def]

lemma tensorInner_add_left (X₁ X₂ Y : Tensor M N I J) :
    tensorInner (X₁ + X₂) Y = tensorInner X₁ Y + tensorInner X₂ Y := by
  rw [tensorInner_def, conjTranspose_add, add_einsteinProd, tensorTrace_add, ← tensorInner_def,
    ← tensorInner_def]

lemma tensorInner_add_right (X Y₁ Y₂ : Tensor M N I J) :
    tensorInner X (Y₁ + Y₂) = tensorInner X Y₁ + tensorInner X Y₂ := by
  rw [tensorInner_def, einsteinProd_add, tensorTrace_add, ← tensorInner_def, ← tensorInner_def]

lemma tensorInner_smul_left (c : ℂ) (X Y : Tensor M N I J) :
    tensorInner (c • X) Y = star c * tensorInner X Y := by
  rw [tensorInner_def, conjTranspose_smul, smul_einsteinProd, tensorTrace_smul, smul_eq_mul,
    ← tensorInner_def]

lemma tensorInner_smul_right (c : ℂ) (X Y : Tensor M N I J) :
    tensorInner X (c • Y) = c * tensorInner X Y := by
  rw [tensorInner_def, einsteinProd_smul, tensorTrace_smul, smul_eq_mul, ← tensorInner_def]

/-- Definite vanishing of the tensor inner product: $\langle \mathcal{X}, \mathcal{X} \rangle = 0$
if and only if $\mathcal{X} = 0$. -/
@[simp, grind =]
theorem tensorInner_self_eq_zero_iff (X : Tensor M N I J) :
    tensorInner X X = 0 ↔ X = 0 := by
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff

/-- Nondegeneracy of the Einstein trace pairing: if
$\mathrm{Tr}(\mathcal{X} \star_N \mathcal{Y}) = 0$ for every square tensor $\mathcal{Y}$, then
$\mathcal{X} = 0$. -/
theorem eq_zero_of_forall_tensorTrace_einsteinProd_eq_zero {X : SquareTensor N J}
    (h : ∀ Y : SquareTensor N J, tensorTrace (einsteinProd X Y) = 0) : X = 0 := by
  have h0 : tensorInner Xᴴ Xᴴ = 0 := by
    simpa [tensorInner_def] using h Xᴴ
  exact conjTranspose_inj.mp (by simpa using (tensorInner_self_eq_zero_iff Xᴴ).mp h0)

end TraceAndInner

section CommutatorAndAbs

variable {N : ℕ} {I : Fin N → ℕ}

/-- Einstein commutator $[\mathcal{A}, \mathcal{B}] = \mathcal{A} \star_N \mathcal{B} -
\mathcal{B} \star_N \mathcal{A}$ of two square tensors. -/
def tensorCommutator (A B : SquareTensor N I) : SquareTensor N I :=
  einsteinProd A B - einsteinProd B A

lemma tensorCommutator_def (A B : SquareTensor N I) :
    tensorCommutator A B = einsteinProd A B - einsteinProd B A := by
  rfl

@[simp, grind =]
lemma tensorCommutator_self (A : SquareTensor N I) :
    tensorCommutator A A = 0 := by
  exact sub_self _

@[simp, grind =]
lemma tensorCommutator_zero_left (B : SquareTensor N I) :
    tensorCommutator 0 B = 0 := by
  simp [tensorCommutator_def]

@[simp, grind =]
lemma tensorCommutator_zero_right (A : SquareTensor N I) :
    tensorCommutator A 0 = 0 := by
  simp [tensorCommutator_def]

lemma tensorCommutator_neg_symm (A B : SquareTensor N I) :
    tensorCommutator A B = -tensorCommutator B A := by
  rw [tensorCommutator_def, tensorCommutator_def, neg_sub]

/-- Tensor modulus $|\mathcal{A}| = \sqrt{\mathcal{A}^{\mathrm{H}} \star_N \mathcal{A}}$ defined via
the positive-semidefinite continuous functional calculus square root. -/
noncomputable def tensorAbs (A : SquareTensor N I) : SquareTensor N I :=
  CFC.sqrt (einsteinProd Aᴴ A)

lemma tensorAbs_def (A : SquareTensor N I) :
    tensorAbs A = CFC.sqrt (einsteinProd Aᴴ A) := by
  rfl

/-- `tensorAbs A` is positive semidefinite for every square tensor `A`. -/
theorem posSemidef_tensorAbs (A : SquareTensor N I) : (tensorAbs A).PosSemidef :=
  (CFC.sqrt_nonneg (einsteinProd Aᴴ A)).posSemidef

/-- `tensorAbs A` is Hermitian for every square tensor `A`. -/
theorem isHermitian_tensorAbs (A : SquareTensor N I) : (tensorAbs A).IsHermitian :=
  (posSemidef_tensorAbs A).isHermitian

/-- On any positive-semidefinite tensor `A`, `tensorAbs A` coincides with `A`. -/
theorem tensorAbs_eq_self_of_posSemidef {A : SquareTensor N I} (hA : A.PosSemidef) :
    tensorAbs A = A := by
  rw [tensorAbs_def, einsteinProd_def, hA.isHermitian.eq, CFC.sqrt_mul_self A hA.nonneg]

/-- If `A` is positive definite, then `tensorAbs A` is positive definite. -/
theorem posDef_tensorAbs_of_posDef {A : SquareTensor N I} (hA : A.PosDef) :
    (tensorAbs A).PosDef := by
  rwa [tensorAbs_eq_self_of_posSemidef hA.posSemidef]

/-- Explicit `2 × 2` positive-definite complex tensor `A` corresponding to
`[[2, i], [-i, 3]]` for which `einsteinProd Aᵀ A` is not Hermitian and admits no Hermitian square
root `S` satisfying `einsteinProd S S = einsteinProd Aᵀ A`. -/
theorem exists_posDef_transpose_einsteinProd_not_isHermitian :
    ∃ A : SquareTensor 1 ![2],
      A.PosDef ∧
      ¬ (einsteinProd Aᵀ A).IsHermitian ∧
      ¬ ∃ S : SquareTensor 1 ![2], S.IsHermitian ∧ einsteinProd S S = einsteinProd Aᵀ A := by
  let i₀ : TensorIdx 1 ![2] := fun k ↦ ⟨0, by fin_cases k; decide⟩
  let i₁ : TensorIdx 1 ![2] := fun k ↦ ⟨1, by fin_cases k; decide⟩
  let A : SquareTensor 1 ![2] := Matrix.of fun r c ↦
    if (r 0).val = 0 then (if (c 0).val = 0 then (2 : ℂ) else Complex.I)
    else (if (c 0).val = 0 then -Complex.I else 3)
  let D : SquareTensor 1 ![2] :=
    Matrix.diagonal fun r ↦ if (r 0).val = 0 then (1 : ℂ) else 2
  let w : Matrix (Fin 1) (TensorIdx 1 ![2]) ℂ :=
    Matrix.of fun _ c ↦ if (c 0).val = 0 then (1 : ℂ) else Complex.I
  have hidx : ∀ r : TensorIdx 1 ![2], r = i₀ ∨ r = i₁ := fun r ↦ by
    have hlt : (r 0).val < 2 := by simpa using (r 0).isLt
    by_cases h0 : (r 0).val = 0
    · left; ext k; fin_cases k; simpa [i₀] using h0
    · right; ext k; fin_cases k; simp [i₁]; omega
  have huniv : (Finset.univ : Finset (TensorIdx 1 ![2])) = {i₀, i₁} := by
    ext r; simp [hidx r]
  have hne : i₀ ≠ i₁ := fun h ↦ by
    have := congr_arg (fun f ↦ (f 0).val) h
    simp [i₀, i₁] at this
  have hA_eq : A = D + wᴴ * w := by
    ext r c
    rcases hidx r with rfl | rfl <;> rcases hidx c with rfl | rfl
    · simp [A, D, w, i₀, Matrix.mul_apply]; norm_num
    · simp [A, D, w, i₀, i₁, hne, Matrix.mul_apply]
    · simp [A, D, w, i₀, i₁, hne.symm, Matrix.mul_apply]
    · simp [A, D, w, i₁, Matrix.mul_apply]; norm_num
  have hnotH : ¬ (einsteinProd Aᵀ A).IsHermitian := by
    intro hH
    have heq : (einsteinProd Aᵀ A)ᴴ i₀ i₁ = einsteinProd Aᵀ A i₀ i₁ := by
      rw [hH.eq]
    have h01 : einsteinProd Aᵀ A i₀ i₁ = -Complex.I := by
      rw [einsteinProd_apply, huniv, Finset.sum_pair hne]
      simp [A, i₀, i₁]; ring
    have h10 : einsteinProd Aᵀ A i₁ i₀ = -Complex.I := by
      rw [einsteinProd_apply, huniv, Finset.sum_pair hne]
      simp [A, i₀, i₁]; ring
    rw [Matrix.conjTranspose_apply, h10, h01] at heq
    simp [Complex.ext_iff] at heq
    norm_num at heq
  refine ⟨A, ?_, hnotH, ?_⟩
  · rw [hA_eq]
    have hD : D.PosDef := by
      rw [Matrix.posDef_diagonal_iff]
      intro r
      by_cases hr : (r 0).val = 0 <;> simp [hr]
    exact hD.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self w)
  · rintro ⟨S, hS, hSS⟩
    have hSH : (einsteinProd S S).IsHermitian := by
      rw [IsHermitian, conjTranspose_einsteinProd, hS.eq]
    exact hnotH (hSS ▸ hSH)

end CommutatorAndAbs

/-! ### Hermitian Spectral Decomposition and Functional Calculus -/

section SpectralDecomp

variable {N : ℕ} {I : Fin N → ℕ} {A : SquareTensor N I}

/-- Real eigenvalue $\lambda_i$ of a Hermitian tensor `A` indexed by `i : TensorIdx N I`. -/
noncomputable def eigenVal (hA : A.IsHermitian) (i : TensorIdx N I) : ℝ :=
  hA.eigenvalues i

lemma eigenVal_def (hA : A.IsHermitian) (i : TensorIdx N I) :
    eigenVal hA i = hA.eigenvalues i := by
  rfl

/-- Orthonormal column-tensor eigenvector $\mathcal{U}_i \in \mathbb{C}^{I_1 \times \cdots \times
I_N \times 1}$ extracted from the unitary eigenvector basis of a Hermitian tensor `A`. -/
noncomputable def eigenVecCol (hA : A.IsHermitian) (i : TensorIdx N I) : ColTensor N I :=
  Matrix.of fun r _ ↦ (hA.eigenvectorUnitary : SquareTensor N I) r i

lemma eigenVecCol_def (hA : A.IsHermitian) (i : TensorIdx N I) :
    eigenVecCol hA i = Matrix.of fun r _ ↦ (hA.eigenvectorUnitary : SquareTensor N I) r i := by
  rfl

@[simp, grind =]
lemma eigenVecCol_apply (hA : A.IsHermitian) (i r : TensorIdx N I)
    (c : TensorIdx 1 (fun _ ↦ 1)) :
    eigenVecCol hA i r c = (hA.eigenvectorUnitary : SquareTensor N I) r i := by
  rfl

/-- Rank-one orthogonal eigenprojector $\mathcal{P}_{\mathcal{U}_i} =
\mathcal{U}_i \star_1 \mathcal{U}_i^{\mathrm{H}}$ of a Hermitian tensor `A`. -/
noncomputable def eigenProj (hA : A.IsHermitian) (i : TensorIdx N I) : SquareTensor N I :=
  einsteinProd (eigenVecCol hA i) (eigenVecCol hA i)ᴴ

lemma eigenProj_def (hA : A.IsHermitian) (i : TensorIdx N I) :
    eigenProj hA i = einsteinProd (eigenVecCol hA i) (eigenVecCol hA i)ᴴ := by
  rfl

private lemma tensorInner_eigenVecCol_eq (hA : A.IsHermitian) (i j : TensorIdx N I) :
    tensorInner (eigenVecCol hA i) (eigenVecCol hA j) = (1 : SquareTensor N I) i j := by
  rw [tensorInner_def, tensorTrace_apply, Fintype.sum_unique]
  simp only [einsteinProd_apply, Matrix.conjTranspose_apply, eigenVecCol_apply]
  have hunit : (star hA.eigenvectorUnitary : SquareTensor N I) *
      (hA.eigenvectorUnitary : SquareTensor N I) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  simpa [Matrix.mul_apply, star_eq_conjTranspose] using congr_fun (congr_fun hunit i) j

/-- Unit normalization $\langle \mathcal{U}_i, \mathcal{U}_i \rangle = 1$ of each column-tensor
eigenvector. -/
@[simp, grind =]
theorem tensorInner_eigenVecCol_self (hA : A.IsHermitian) (i : TensorIdx N I) :
    tensorInner (eigenVecCol hA i) (eigenVecCol hA i) = 1 := by
  rw [tensorInner_eigenVecCol_eq, Matrix.one_apply_eq]

/-- Pairwise orthogonality $\langle \mathcal{U}_i, \mathcal{U}_j \rangle = 0$ for distinct
multi-indices `i ≠ j`. -/
theorem tensorInner_eigenVecCol_eq_zero_of_ne (hA : A.IsHermitian) {i j : TensorIdx N I}
    (hij : i ≠ j) :
    tensorInner (eigenVecCol hA i) (eigenVecCol hA j) = 0 := by
  rw [tensorInner_eigenVecCol_eq, Matrix.one_apply_ne hij]

private lemma eigenProj_eq_conj_diagonal (hA : A.IsHermitian) (i : TensorIdx N I) :
    eigenProj hA i =
      conjStarAlgAut ℂ (SquareTensor N I) hA.eigenvectorUnitary
        (Matrix.diagonal (Pi.single i (1 : ℂ))) := by
  ext r s
  rw [eigenProj_def, einsteinProd_apply, Fintype.sum_unique, Unitary.conjStarAlgAut_apply,
    star_eq_conjTranspose, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, eigenVecCol_apply, Matrix.mul_diagonal,
    Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hbi; simp [hbi]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Each spectral projector `eigenProj hA i` is positive semidefinite. -/
theorem posSemidef_eigenProj (hA : A.IsHermitian) (i : TensorIdx N I) :
    (eigenProj hA i).PosSemidef := by
  rw [eigenProj_def, einsteinProd_def]
  exact Matrix.posSemidef_self_mul_conjTranspose (eigenVecCol hA i)

/-- Each spectral projector `eigenProj hA i` is Hermitian. -/
theorem isHermitian_eigenProj (hA : A.IsHermitian) (i : TensorIdx N I) :
    (eigenProj hA i).IsHermitian :=
  (posSemidef_eigenProj hA i).isHermitian

/-- Idempotence $\mathcal{P}_{\mathcal{U}_i} \star_N \mathcal{P}_{\mathcal{U}_i} =
\mathcal{P}_{\mathcal{U}_i}$ of each spectral projector. -/
@[simp, grind =]
theorem einsteinProd_eigenProj_self (hA : A.IsHermitian) (i : TensorIdx N I) :
    einsteinProd (eigenProj hA i) (eigenProj hA i) = eigenProj hA i := by
  rw [einsteinProd_def, eigenProj_eq_conj_diagonal, ← map_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  ext k
  by_cases hk : k = i <;> simp [hk]

/-- Mutual orthogonality $\mathcal{P}_{\mathcal{U}_i} \star_N \mathcal{P}_{\mathcal{U}_j} = 0$
of distinct spectral projectors. -/
theorem einsteinProd_eigenProj_of_ne (hA : A.IsHermitian) {i j : TensorIdx N I} (hij : i ≠ j) :
    einsteinProd (eigenProj hA i) (eigenProj hA j) = 0 := by
  rw [einsteinProd_def, eigenProj_eq_conj_diagonal hA i, eigenProj_eq_conj_diagonal hA j, ← map_mul,
    Matrix.diagonal_mul_diagonal]
  have hzero :
      (fun k : TensorIdx N I ↦
        (Pi.single i (1 : ℂ) : TensorIdx N I → ℂ) k *
        (Pi.single j (1 : ℂ) : TensorIdx N I → ℂ) k) = 0 := by
    ext k
    by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hki]
  rw [hzero]
  simp

/-- Resolution of the identity $\sum_i \mathcal{P}_{\mathcal{U}_i} = I$ by the spectral projectors
of a Hermitian tensor. -/
@[simp, grind =]
theorem sum_eigenProj (hA : A.IsHermitian) :
    ∑ i : TensorIdx N I, eigenProj hA i = 1 := by
  simp_rw [eigenProj_eq_conj_diagonal, ← map_sum]
  have hdiag : (∑ i : TensorIdx N I, Matrix.diagonal (Pi.single i (1 : ℂ))) = 1 := by
    ext r s
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hrs : r = s
    · subst hrs; simp [Pi.single_apply]
    · simp [hrs]
  rw [hdiag, map_one]

/-- Hermitian spectral decomposition
$\mathcal{A} = \sum_i \lambda_i \mathcal{P}_{\mathcal{U}_i}$. -/
theorem hermitian_spectral_decomp (hA : A.IsHermitian) :
    A = ∑ i : TensorIdx N I, (eigenVal hA i : ℂ) • eigenProj hA i := by
  conv_lhs => rw [hA.spectral_theorem]
  simp_rw [eigenProj_eq_conj_diagonal, ← map_smul, ← map_sum]
  congr 1
  ext r s
  simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, smul_eq_mul, eigenVal_def]
  by_cases hrs : r = s
  · subst hrs; simp [Pi.single_apply]
  · simp [hrs]

/-- Every spectral projector `eigenProj hA i` has unit spectral (`ℓ²` operator) norm. -/
@[simp, grind =]
theorem norm_eigenProj (hA : A.IsHermitian) (i : TensorIdx N I) :
    ‖eigenProj hA i‖ = 1 := by
  rw [eigenProj_eq_conj_diagonal, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal,
    Pi.norm_single, norm_one]

/-- Every eigenvalue `eigenVal hA i` belongs to the real spectrum `spectrum ℝ A`. -/
theorem eigenVal_mem_spectrum (hA : A.IsHermitian) (i : TensorIdx N I) :
    eigenVal hA i ∈ spectrum ℝ A :=
  hA.eigenvalues_mem_spectrum_real i

/-- The real spectrum `spectrum ℝ A` of a Hermitian tensor equals the range of `eigenVal hA`. -/
theorem spectrum_eq_range_eigenVal (hA : A.IsHermitian) :
    spectrum ℝ A = Set.range (eigenVal hA) :=
  hA.spectrum_real_eq_range_eigenvalues

/-- Spectral functional calculus sum $\sum_i f(\lambda_i) \mathcal{P}_{\mathcal{U}_i}$ of a
Hermitian tensor `A` for an arbitrary complex-valued function `f : ℝ → ℂ`. -/
noncomputable def spectralFunSum (hA : A.IsHermitian) (f : ℝ → ℂ) : SquareTensor N I :=
  ∑ i : TensorIdx N I, f (eigenVal hA i) • eigenProj hA i

lemma spectralFunSum_def (hA : A.IsHermitian) (f : ℝ → ℂ) :
    spectralFunSum hA f = ∑ i : TensorIdx N I, f (eigenVal hA i) • eigenProj hA i := by
  rfl

private lemma spectralFunSum_eq_conj_diagonal (hA : A.IsHermitian) (f : ℝ → ℂ) :
    spectralFunSum hA f =
      conjStarAlgAut ℂ (SquareTensor N I) hA.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ f (eigenVal hA i)) := by
  rw [spectralFunSum_def]
  simp_rw [eigenProj_eq_conj_diagonal, ← map_smul, ← map_sum]
  congr 1
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hrs : r = s
  · subst hrs; simp [Pi.single_apply]
  · simp [hrs]

/-- `spectralFunSum hA f` depends only on the values of `f` on `spectrum ℝ A`. -/
theorem spectralFunSum_congr (hA : A.IsHermitian) {f g : ℝ → ℂ}
    (hfg : ∀ x ∈ spectrum ℝ A, f x = g x) :
    spectralFunSum hA f = spectralFunSum hA g := by
  rw [spectralFunSum_def, spectralFunSum_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hfg _ (eigenVal_mem_spectrum hA i)]

@[simp, grind =]
lemma spectralFunSum_zero (hA : A.IsHermitian) :
    spectralFunSum hA 0 = 0 := by
  simp [spectralFunSum_def]

lemma spectralFunSum_const (hA : A.IsHermitian) (c : ℂ) :
    spectralFunSum hA (fun _ ↦ c) = c • 1 := by
  rw [spectralFunSum_def, ← Finset.smul_sum, sum_eigenProj]

@[simp, grind =]
lemma spectralFunSum_one (hA : A.IsHermitian) :
    spectralFunSum hA 1 = 1 := by
  rw [Pi.one_def, spectralFunSum_const, one_smul]

lemma spectralFunSum_add (hA : A.IsHermitian) (f g : ℝ → ℂ) :
    spectralFunSum hA (fun x ↦ f x + g x) = spectralFunSum hA f + spectralFunSum hA g := by
  simp [spectralFunSum_def, add_smul, Finset.sum_add_distrib]

lemma spectralFunSum_sub (hA : A.IsHermitian) (f g : ℝ → ℂ) :
    spectralFunSum hA (fun x ↦ f x - g x) = spectralFunSum hA f - spectralFunSum hA g := by
  simp [spectralFunSum_def, sub_smul, Finset.sum_sub_distrib]

lemma spectralFunSum_smul {α : Type*} [Semiring α] [Module α ℂ] [IsScalarTower α ℂ ℂ]
    (hA : A.IsHermitian) (c : α) (f : ℝ → ℂ) :
    spectralFunSum hA (fun x ↦ c • f x) = c • spectralFunSum hA f := by
  rw [spectralFunSum_def, spectralFunSum_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ smul_assoc c (f (eigenVal hA i)) (eigenProj hA i)

@[simp, grind =]
theorem spectralFunSum_id (hA : A.IsHermitian) :
    spectralFunSum hA (fun x : ℝ ↦ (x : ℂ)) = A :=
  (hermitian_spectral_decomp hA).symm

/-- Spectral power formula $\sum_i \lambda_i^m \mathcal{P}_{\mathcal{U}_i} = \mathcal{A}^m$ for
every natural exponent `m : ℕ`. -/
theorem spectralFunSum_natPow (hA : A.IsHermitian) (m : ℕ) :
    spectralFunSum hA (fun x : ℝ ↦ (x : ℂ) ^ m) = A ^ m := by
  rw [spectralFunSum_eq_conj_diagonal]
  conv_rhs => rw [← spectralFunSum_id hA, spectralFunSum_eq_conj_diagonal]
  rw [← map_pow, Matrix.diagonal_pow]
  rfl

/-- Multiplicativity of `spectralFunSum` under the Einstein product:
$(\sum_i f(\lambda_i) \mathcal{P}_i) \star_N (\sum_i g(\lambda_i) \mathcal{P}_i) =
\sum_i (f(\lambda_i) g(\lambda_i)) \mathcal{P}_i$. -/
theorem einsteinProd_spectralFunSum (hA : A.IsHermitian) (f g : ℝ → ℂ) :
    einsteinProd (spectralFunSum hA f) (spectralFunSum hA g) =
      spectralFunSum hA (fun x ↦ f x * g x) := by
  rw [einsteinProd_def, spectralFunSum_eq_conj_diagonal, spectralFunSum_eq_conj_diagonal,
    spectralFunSum_eq_conj_diagonal, ← map_mul, Matrix.diagonal_mul_diagonal]

/-- Conjugate transpose of `spectralFunSum` conjugates the scalar symbol `f`. -/
theorem conjTranspose_spectralFunSum (hA : A.IsHermitian) (f : ℝ → ℂ) :
    (spectralFunSum hA f)ᴴ = spectralFunSum hA (fun x ↦ star (f x)) := by
  rw [ ← star_eq_conjTranspose, spectralFunSum_eq_conj_diagonal, spectralFunSum_eq_conj_diagonal,
    ← map_star, star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  rfl

/-- For any real-valued function `f : ℝ → ℝ`, `spectralFunSum hA (fun x ↦ (f x : ℂ))` is
Hermitian. -/
theorem isHermitian_spectralFunSum_ofReal (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (spectralFunSum hA (fun x ↦ (f x : ℂ))).IsHermitian := by
  rw [IsHermitian, conjTranspose_spectralFunSum]
  congr 1; ext x; simp

/-- Triangle-inequality bound $\|\sum_i f(\lambda_i) \mathcal{P}_i\| \leq \mathbb{I}_1^N B$ from
a uniform bound $\|f(\lambda_i)\| \leq B$ on the eigenvalues. -/
theorem norm_spectralFunSum_le_dimProd_mul (hA : A.IsHermitian) {f : ℝ → ℂ} {B : ℝ}
    (hf : ∀ i, ‖f (eigenVal hA i)‖ ≤ B) :
    ‖spectralFunSum hA f‖ ≤ (dimProd N I : ℝ) * B := by
  rw [spectralFunSum_def]
  calc ‖∑ i : TensorIdx N I, f (eigenVal hA i) • eigenProj hA i‖
      ≤ ∑ i : TensorIdx N I, ‖f (eigenVal hA i) • eigenProj hA i‖ := norm_sum_le _ _
    _ = ∑ i : TensorIdx N I, ‖f (eigenVal hA i)‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, norm_eigenProj, mul_one]
    _ ≤ ∑ _i : TensorIdx N I, B := Finset.sum_le_sum fun i _ ↦ hf i
    _ = (dimProd N I : ℝ) * B := by
        rw [Finset.sum_const, Finset.card_univ, card_tensorIdx, nsmul_eq_mul]

/-- Sharp unitary operator-norm bound $\|\sum_i f(\lambda_i) \mathcal{P}_i\| \leq B$ from a
nonnegative uniform bound $\|f(\lambda_i)\| \leq B$ on the eigenvalues. -/
theorem norm_spectralFunSum_le (hA : A.IsHermitian) {f : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i, ‖f (eigenVal hA i)‖ ≤ B) :
    ‖spectralFunSum hA f‖ ≤ B := by
  rw [spectralFunSum_eq_conj_diagonal, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hB).mpr hf

/-- Agreement of `spectralFunSum` for real-valued functions with Mathlib's continuous functional
calculus `cfc f A`. -/
theorem spectralFunSum_ofReal_eq_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    spectralFunSum hA (fun x ↦ (f x : ℂ)) = cfc f A := by
  rw [hA.cfc_eq f, IsHermitian.cfc, spectralFunSum_eq_conj_diagonal]
  rfl

/-- Composition of `cfc` with an integer power:
$\sum_i f(\lambda_i^m) \mathcal{P}_i = \mathrm{cfc}(f, \mathcal{A}^m)$. -/
theorem spectralFunSum_comp_natPow_eq_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) (m : ℕ) :
    spectralFunSum hA (fun x ↦ (f (x ^ m) : ℂ)) = cfc f (A ^ m) := by
  let _ : NormedAlgebra ℝ (SquareTensor N I) := Matrix.l2OpNormedAlgebraReal
  have hfin : (spectrum ℝ A).Finite := A.finite_real_spectrum
  have hpow : A ^ m = cfc (fun x : ℝ ↦ x ^ m) A :=
    (cfc_pow_id (R := ℝ) A m hA.isSelfAdjoint).symm
  rw [hpow, ← cfc_comp f (fun x : ℝ ↦ x ^ m) A hA.isSelfAdjoint
    ((hfin.image _).continuousOn f) (hfin.continuousOn _)]
  exact spectralFunSum_ofReal_eq_cfc hA (f ∘ fun x : ℝ ↦ x ^ m)

/-- Every eigenvalue of a positive-definite tensor is strictly positive. -/
theorem eigenVal_pos_of_posDef (hA : A.PosDef) (i : TensorIdx N I) :
    0 < eigenVal hA.isHermitian i := by
  exact hA.eigenvalues_pos i

/-- Agreement of `spectralFunSum` for real powers `x ↦ x ^ p` with `A ^ p` (`CFC.rpow`) on
positive-definite tensors for every real exponent `p : ℝ`. -/
theorem spectralFunSum_rpow_eq (hA : A.PosDef) (p : ℝ) :
    spectralFunSum hA.isHermitian (fun x ↦ ((x ^ p : ℝ) : ℂ)) = A ^ p := by
  rw [CFC.rpow_eq_cfc_real hA.posSemidef.nonneg, spectralFunSum_ofReal_eq_cfc]

/-- Every real power `A ^ p` of a positive-definite tensor `A` is positive definite. -/
theorem posDef_rpow (hA : A.PosDef) (p : ℝ) : (A ^ p).PosDef :=
  Matrix.isStrictlyPositive_iff_posDef.mp
    ((hA.isUnit.cfcRpow p hA.posSemidef.nonneg).isStrictlyPositive CFC.rpow_nonneg)

/-- Every real power `A ^ p` of a positive-semidefinite tensor `A` is positive semidefinite. -/
theorem posSemidef_rpow (hA : A.PosSemidef) (p : ℝ) : (A ^ p).PosSemidef := by
  let _ : NormedAlgebra ℝ (SquareTensor N I) := Matrix.l2OpNormedAlgebraReal
  rw [CFC.rpow_eq_cfc_real hA.nonneg]
  exact (cfc_nonneg fun x hx ↦
    Real.rpow_nonneg (spectrum_nonneg_of_nonneg hA.nonneg hx) p).posSemidef

end SpectralDecomp

/-! ### Lipschitz Spectral Perturbation and Ando's Fractional-Power Norm Inequality -/

section PerturbationInequalities

variable {N : ℕ} {I : Fin N → ℕ}

/-- Finite-dimensional Lipschitz perturbation bound for spectral functional calculus sums:
if `f : ℝ → ℂ` is `K`-Lipschitz, then
`‖spectralFunSum hA f - spectralFunSum hB f‖ ≤ dimProd N I * K * ‖A - B‖`. -/
theorem norm_spectralFunSum_sub_le {A B : SquareTensor N I}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {f : ℝ → ℂ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ‖spectralFunSum hA f - spectralFunSum hB f‖ ≤ (dimProd N I : ℝ) * (K : ℝ) * ‖A - B‖ := by
  let UA := hA.eigenvectorUnitary
  let UB := hB.eigenvectorUnitary
  let W : SquareTensor N I := (star UA : SquareTensor N I) * (UB : SquareTensor N I)
  let D : SquareTensor N I := spectralFunSum hA f - spectralFunSum hB f
  let M : SquareTensor N I := (star UA : SquareTensor N I) * D * (UB : SquareTensor N I)
  let E : SquareTensor N I := (star UA : SquareTensor N I) * (A - B) * (UB : SquareTensor N I)
  have hnormD : ‖D‖ = ‖M‖ := by
    simp only [M, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul]
  have hnormE : ‖E‖ = ‖A - B‖ := by
    simp only [E, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul]
  have hconj_sub : ∀ g : ℝ → ℂ,
      (star UA : SquareTensor N I) * (spectralFunSum hA g - spectralFunSum hB g) *
          (UB : SquareTensor N I) =
        Matrix.diagonal (fun i ↦ g (eigenVal hA i)) * W -
          W * Matrix.diagonal (fun j ↦ g (eigenVal hB j)) := fun g ↦ by
    rw [spectralFunSum_eq_conj_diagonal hA g, spectralFunSum_eq_conj_diagonal hB g,
      Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply, Matrix.mul_sub, Matrix.sub_mul]
    have h1 : (star UA : SquareTensor N I) *
        ((UA : SquareTensor N I) * Matrix.diagonal (fun i ↦ g (eigenVal hA i)) *
          (star UA : SquareTensor N I)) * (UB : SquareTensor N I) =
        Matrix.diagonal (fun i ↦ g (eigenVal hA i)) * W := by
      calc (star UA : SquareTensor N I) *
            ((UA : SquareTensor N I) * Matrix.diagonal (fun i ↦ g (eigenVal hA i)) *
              (star UA : SquareTensor N I)) * (UB : SquareTensor N I)
          = ((star UA : SquareTensor N I) * (UA : SquareTensor N I)) *
              Matrix.diagonal (fun i ↦ g (eigenVal hA i)) * W := by
              simp only [W, Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i ↦ g (eigenVal hA i)) * W := by
              rw [Unitary.coe_star_mul_self, Matrix.one_mul]
    have h2 : (star UA : SquareTensor N I) *
        ((UB : SquareTensor N I) * Matrix.diagonal (fun j ↦ g (eigenVal hB j)) *
          (star UB : SquareTensor N I)) * (UB : SquareTensor N I) =
        W * Matrix.diagonal (fun j ↦ g (eigenVal hB j)) := by
      calc (star UA : SquareTensor N I) *
            ((UB : SquareTensor N I) * Matrix.diagonal (fun j ↦ g (eigenVal hB j)) *
              (star UB : SquareTensor N I)) * (UB : SquareTensor N I)
          = W * Matrix.diagonal (fun j ↦ g (eigenVal hB j)) *
              ((star UB : SquareTensor N I) * (UB : SquareTensor N I)) := by
              simp only [W, Matrix.mul_assoc]
        _ = W * Matrix.diagonal (fun j ↦ g (eigenVal hB j)) := by
              rw [Unitary.coe_star_mul_self, Matrix.mul_one]
    rw [h1, h2]
  have hM_entry : ∀ i j, ‖M i j‖ ≤ (K : ℝ) * ‖E i j‖ := fun i j ↦ by
    have hMij : M i j = (f (eigenVal hA i) - f (eigenVal hB j)) * W i j := by
      change ((star UA : SquareTensor N I) * (spectralFunSum hA f - spectralFunSum hB f) *
        (UB : SquareTensor N I)) i j = _
      rw [hconj_sub f, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
    have hEij : E i j = ((eigenVal hA i : ℂ) - (eigenVal hB j : ℂ)) * W i j := by
      have hAB : A - B = spectralFunSum hA (fun x : ℝ ↦ (x : ℂ)) -
          spectralFunSum hB (fun x : ℝ ↦ (x : ℂ)) := by simp
      change ((star UA : SquareTensor N I) * (A - B) * (UB : SquareTensor N I)) i j = _
      rw [hAB, hconj_sub (fun x : ℝ ↦ (x : ℂ)), Matrix.sub_apply, Matrix.diagonal_mul,
        Matrix.mul_diagonal]
      ring
    rw [hMij, hEij, norm_mul, norm_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖f (eigenVal hA i) - f (eigenVal hB j)‖
        ≤ (K : ℝ) * ‖eigenVal hA i - eigenVal hB j‖ :=
          hf.norm_sub_le (eigenVal hA i) (eigenVal hB j)
      _ = (K : ℝ) * ‖(eigenVal hA i : ℂ) - (eigenVal hB j : ℂ)‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real]
  have hcol : ∀ j : TensorIdx N I,
      ‖(EuclideanSpace.equiv (TensorIdx N I) ℂ).symm (fun i ↦ M i j)‖ ≤ (K : ℝ) * ‖E‖ :=
    fun j ↦ by
      let ej : EuclideanSpace ℂ (TensorIdx N I) := PiLp.single 2 j 1
      let vM : EuclideanSpace ℂ (TensorIdx N I) :=
        (EuclideanSpace.equiv (TensorIdx N I) ℂ).symm (fun i ↦ M i j)
      let vE : EuclideanSpace ℂ (TensorIdx N I) :=
        (EuclideanSpace.equiv (TensorIdx N I) ℂ).symm (E *ᵥ ej.ofLp)
      have hvE_norm : ‖vE‖ ≤ ‖E‖ := by
        have hej : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
        simpa [vE, hej] using E.l2_opNorm_mulVec ej
      have hsq : ‖vM‖ ^ 2 ≤ ((K : ℝ) * ‖E‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc ∑ i : TensorIdx N I, ‖vM.ofLp i‖ ^ 2
            = ∑ i : TensorIdx N I, ‖M i j‖ ^ 2 := rfl
          _ ≤ ∑ i : TensorIdx N I, ((K : ℝ) * ‖E i j‖) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦
                pow_le_pow_left₀ (norm_nonneg _) (hM_entry i j) 2
          _ = (K : ℝ) ^ 2 * ∑ i : TensorIdx N I, ‖vE.ofLp i‖ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hvEi : vE.ofLp i = E i j := by simp [vE, ej, Matrix.mulVec_single]
              rw [hvEi, mul_pow]
          _ = ((K : ℝ) * ‖vE‖) ^ 2 := by
              rw [← PiLp.norm_sq_eq_of_L2, mul_pow]
          _ ≤ ((K : ℝ) * ‖E‖) ^ 2 :=
              pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_left hvE_norm (NNReal.coe_nonneg K)) 2
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  rw [hnormD, ← hnormE, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hdecomp : Matrix.toEuclideanCLM (n := TensorIdx N I) (𝕜 := ℂ) M x =
      ∑ j : TensorIdx N I, x.ofLp j •
        (EuclideanSpace.equiv (TensorIdx N I) ℂ).symm (fun i ↦ M i j) := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hdecomp]
  calc ‖∑ j : TensorIdx N I, x.ofLp j •
          (EuclideanSpace.equiv (TensorIdx N I) ℂ).symm (fun i ↦ M i j)‖
      ≤ ∑ j : TensorIdx N I,
          ‖x.ofLp j • (EuclideanSpace.equiv (TensorIdx N I) ℂ).symm (fun i ↦ M i j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j : TensorIdx N I, ‖x‖ * ((K : ℝ) * ‖E‖) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le x j) (hcol j) (norm_nonneg _) (norm_nonneg _)
    _ = ((dimProd N I : ℝ) * (K : ℝ) * ‖E‖) * ‖x‖ := by
        rw [Finset.sum_const, Finset.card_univ, card_tensorIdx, nsmul_eq_mul]
        ring

/-- Ando's fractional-power operator norm inequality: for positive-semidefinite tensors `X, Y`
and `ω ∈ [0, 1]`, `‖X ^ ω - Y ^ ω‖ ≤ ‖X - Y‖ ^ ω`. -/
theorem norm_rpow_sub_rpow_le {X Y : SquareTensor N I}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1) :
    ‖X ^ ω - Y ^ ω‖ ≤ ‖X - Y‖ ^ ω := by
  let _ : NormedAlgebra ℝ (SquareTensor N I) := Matrix.l2OpNormedAlgebraReal
  have hone_side : ∀ {P Q : SquareTensor N I}, P.PosSemidef → Q.PosSemidef →
      P ^ ω - Q ^ ω ≤ algebraMap ℝ (SquareTensor N I) (‖P - Q‖ ^ ω) := by
    intro P Q hP hQ
    set c : ℝ := ‖P - Q‖
    have hc : 0 ≤ c := norm_nonneg _
    have hPQ_sa : IsSelfAdjoint (P - Q) := (hP.isHermitian.sub hQ.isHermitian).isSelfAdjoint
    have hP_le : P ≤ Q + algebraMap ℝ (SquareTensor N I) c := by
      calc P = Q + (P - Q) := (add_sub_cancel Q P).symm
        _ ≤ Q + algebraMap ℝ (SquareTensor N I) c :=
            add_le_add_right (IsSelfAdjoint.le_algebraMap_norm_self (P - Q) hPQ_sa) Q
    have hrpow_mono : P ^ ω ≤ (Q + algebraMap ℝ (SquareTensor N I) c) ^ ω :=
      CFC.rpow_le_rpow hω hP_le
    have hQ_fin : (spectrum ℝ Q).Finite := Q.finite_real_spectrum
    have hQc_nonneg : 0 ≤ Q + algebraMap ℝ (SquareTensor N I) c := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact add_nonneg hQ.nonneg (Matrix.PosSemidef.one.smul hc).nonneg
    have hQc_cfc : Q + algebraMap ℝ (SquareTensor N I) c = cfc (fun y : ℝ ↦ y + c) Q := by
      rw [cfc_add_const (R := ℝ) c (fun y : ℝ ↦ y) Q (hQ_fin.continuousOn _),
        cfc_id' ℝ Q hQ.isHermitian.isSelfAdjoint]
    have hQc_rpow : (Q + algebraMap ℝ (SquareTensor N I) c) ^ ω =
        cfc (fun y : ℝ ↦ (y + c) ^ ω) Q := by
      rw [CFC.rpow_eq_cfc_real hQc_nonneg, hQc_cfc,
        ← cfc_comp (fun r : ℝ ↦ r ^ ω) (fun y : ℝ ↦ y + c) Q hQ.isHermitian.isSelfAdjoint
          ((hQ_fin.image _).continuousOn _) (hQ_fin.continuousOn _)]
      rfl
    have hrhs_cfc : Q ^ ω + algebraMap ℝ (SquareTensor N I) (c ^ ω) =
        cfc (fun y : ℝ ↦ y ^ ω + c ^ ω) Q := by
      rw [CFC.rpow_eq_cfc_real hQ.nonneg,
        cfc_add_const (R := ℝ) (c ^ ω) (fun y : ℝ ↦ y ^ ω) Q (hQ_fin.continuousOn _)]
    have hsubadd : (Q + algebraMap ℝ (SquareTensor N I) c) ^ ω ≤
        Q ^ ω + algebraMap ℝ (SquareTensor N I) (c ^ ω) := by
      rw [hQc_rpow, hrhs_cfc]
      exact cfc_mono (f := fun y : ℝ ↦ (y + c) ^ ω) (g := fun y : ℝ ↦ y ^ ω + c ^ ω)
        (fun y hy ↦ Real.rpow_add_le_add_rpow
          (spectrum_nonneg_of_nonneg hQ.nonneg hy) hc hω.1 hω.2)
        (hQ_fin.continuousOn _) (hQ_fin.continuousOn _)
    exact sub_le_iff_le_add'.mpr (hrpow_mono.trans hsubadd)
  have h1 : X ^ ω - Y ^ ω ≤ algebraMap ℝ (SquareTensor N I) (‖X - Y‖ ^ ω) :=
    hone_side hX hY
  have h2 : -(X ^ ω - Y ^ ω) ≤ algebraMap ℝ (SquareTensor N I) (‖X - Y‖ ^ ω) := by
    rw [neg_sub, norm_sub_rev X Y]
    exact hone_side hY hX
  have hD_sa : IsSelfAdjoint (X ^ ω - Y ^ ω) :=
    ((posSemidef_rpow hX ω).isHermitian.sub (posSemidef_rpow hY ω).isHermitian).isSelfAdjoint
  obtain (hsub | hnontriv) := subsingleton_or_nontrivial (SquareTensor N I)
  · rw [Subsingleton.elim (X ^ ω - Y ^ ω) 0, norm_zero]
    exact Real.rpow_nonneg (norm_nonneg _) ω
  · rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (X ^ ω - Y ^ ω) hD_sa with hmem | hmem
    · exact (le_algebraMap_iff_spectrum_le hD_sa).mp h1 _ hmem
    · have hmem' : ‖X ^ ω - Y ^ ω‖ ∈ spectrum ℝ (-(X ^ ω - Y ^ ω)) := by
        rw [← spectrum.neg_eq, Set.mem_neg]
        exact hmem
      exact (le_algebraMap_iff_spectrum_le hD_sa.neg).mp h2 _ hmem'

end PerturbationInequalities

end Papers.arxiv_2205_03523
