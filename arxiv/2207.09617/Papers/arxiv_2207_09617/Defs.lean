module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. B. M. Shariff, "On the Smallest
   Number of Functions Representing Isotropic Functions of Scalars, Vectors and Tensors",
   arXiv:2207.09617 (v1), https://arxiv.org/abs/2207.09617. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Core Definitions for Isotropic Functions of Scalars, Vectors, and Tensors

Canonical 3-dimensional Euclidean carriers, orthogonal group actions, dyadic tensor products,
symmetric and skew-symmetric second-order tensors, orthonormal eigenframes, spectral component
invariants, and isotropy predicates following Section 2 of Shariff (`arXiv:2207.09617v1`).

## Main declarations

- `Vec3`, `Tensor3`, `Orth3`: canonical carriers for $\mathbb{E}^3$, $\mathrm{Lin}$, and
  $\mathrm{Orth} = O(3)$.
- `IsSymTensor`, `IsSkewTensor`, `tensorInner`, `dyad`: symmetric/skew-symmetric predicates,
  tensor inner product $\mathbf{A} : \mathbf{B} = \mathrm{tr}(\mathbf{A}\mathbf{B}^T)$, and
  dyadic product $\mathbf{u} \otimes \mathbf{v}$.
- `orthActVec`, `orthActTensor`, `orthActLIE`, `orthActBasis`: action of $O(3)$ on vectors,
  second-order tensors, and orthonormal frames.
- `IsEigenframe`, `exists_eigenframe`, `spectral_decomp`: spectral decomposition of symmetric
  tensors in $\mathbb{E}^3$.
- `IsIsotropicScalar`, `IsIsotropicVector`, `IsIsotropicTensor`: $O(3)$-invariance and
  equivariance predicates for scalar-, vector-, and tensor-valued functions.
- `tensorComp`, `vecComp`: spectral component invariants $v_i \cdot \mathbf{B} v_j$ and
  $\mathbf{a} \cdot v_i$.
- `householderReflect`: $180^\circ$ rotations $2\mathbf{u}\otimes\mathbf{u} - \mathbf{I} \in O(3)$
  used in coaxiality proofs.

## Source correspondence

- `main.tex`, Section 2 (`main.tex:174–184`),
  Section 3.1 (`main.tex:189–225`), Section 3.2 (`main.tex:270–272`),
  Section 3.3 (`main.tex:312–314`), Section 4.1 (`main.tex:441–451`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in later sections.
-/

public section

namespace Papers.arxiv_2207_09617

open scoped Matrix RealInnerProductSpace

/-- Three-dimensional Euclidean vector space $\mathbb{E}^3$. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Space $\mathrm{Lin}$ of second-order tensors on $\mathbb{E}^3$. -/
abbrev Tensor3 : Type := Matrix (Fin 3) (Fin 3) ℝ

/-- Orthogonal group $\mathrm{Orth} = \{Q \in \mathrm{Lin} \mid Q Q^T = I\} = O(3)$. -/
abbrev Orth3 : Type := Matrix.orthogonalGroup (Fin 3) ℝ

/-- Predicate asserting that a second-order tensor belongs to $\mathrm{Sym}$. -/
@[expose] def IsSymTensor (A : Tensor3) : Prop := A.IsHermitian

/-- Predicate asserting that a second-order tensor is skew-symmetric ($W^T = -W$). -/
@[expose] def IsSkewTensor (W : Tensor3) : Prop := Wᵀ = -W

/-- Inner product $\mathbf{A} : \mathbf{B} = \mathrm{tr}(\mathbf{A}\mathbf{B}^T)$ on
second-order tensors. -/
@[expose] def tensorInner (A B : Tensor3) : ℝ := (A * Bᵀ).trace

/-- Dyadic (outer) product $\mathbf{u} \otimes \mathbf{v}$ of two vectors in $\mathbb{E}^3$. -/
@[expose] def dyad (u v : Vec3) : Tensor3 := Matrix.vecMulVec u.ofLp v.ofLp

/-- Action of an orthogonal tensor $Q \in O(3)$ on a vector $v \in \mathbb{E}^3$. -/
@[expose] def orthActVec (Q : Orth3) (v : Vec3) : Vec3 := WithLp.toLp 2 (Q.1 *ᵥ v.ofLp)

/-- Conjugation action $Q \mathbf{A} Q^T$ of $Q \in O(3)$ on a second-order tensor. -/
@[expose] def orthActTensor (Q : Orth3) (A : Tensor3) : Tensor3 := Q.1 * A * Q.1ᵀ

/-- Linear isometry equivalence $v \mapsto Q v$ on $\mathbb{E}^3$ induced by $Q \in O(3)$. -/
def orthActLIE (Q : Orth3) : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toFun := orthActVec Q
  map_add' u v := by
    ext i
    simp [orthActVec, Matrix.mulVec_add]
  map_smul' c v := by
    ext i
    simp [orthActVec, Matrix.mulVec_smul]
  invFun := orthActVec Q⁻¹
  left_inv v := by
    ext i
    have hQ : Q.1ᵀ * Q.1 = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).1 Q.2
    have hinv : (Q⁻¹ : Orth3).1 = Q.1ᵀ := by
      rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [orthActVec, hinv, Matrix.mulVec_mulVec, hQ]
  right_inv v := by
    ext i
    have hQ : Q.1 * Q.1ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (n := Fin 3) (R := ℝ)).1 Q.2
    have hinv : (Q⁻¹ : Orth3).1 = Q.1ᵀ := by
      rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [orthActVec, hinv, Matrix.mulVec_mulVec, hQ]
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    have hQ : Q.1ᵀ * Q.1 = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).1 Q.2
    calc
      ⟪orthActVec Q v, orthActVec Q v⟫
        = dotProduct (Q.1 *ᵥ v.ofLp) (Q.1 *ᵥ v.ofLp) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, orthActVec, star_trivial]
      _ = dotProduct (v.ofLp ᵥ* Q.1ᵀ) (Q.1 *ᵥ v.ofLp) := by
          rw [← Matrix.vecMul_transpose]
      _ = dotProduct v.ofLp (Q.1ᵀ *ᵥ (Q.1 *ᵥ v.ofLp)) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = dotProduct v.ofLp v.ofLp := by
          rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
      _ = ⟪v, v⟫ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- Action of $Q \in O(3)$ on an orthonormal basis $\{v_1, v_2, v_3\}$ of $\mathbb{E}^3$. -/
noncomputable def orthActBasis (Q : Orth3) (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    OrthonormalBasis (Fin 3) ℝ Vec3 :=
  v.map (orthActLIE Q)

/-- Predicate stating that `v` is an orthonormal eigenbasis of `A` with eigenvalues `lam`. -/
@[expose] def IsEigenframe (A : Tensor3) (v : OrthonormalBasis (Fin 3) ℝ Vec3)
    (lam : Fin 3 → ℝ) : Prop :=
  ∀ i : Fin 3, A *ᵥ (v i).ofLp = lam i • (v i).ofLp

/-- Scalar-valued isotropy: $W(Q H_t Q^T, Q A_r Q^T, Q a_s) = W(H_t, A_r, a_s)$ for all
$Q \in O(3)$. -/
@[expose] def IsIsotropicScalar {M N P : ℕ}
    (W : (Fin M → Tensor3) → (Fin N → Tensor3) → (Fin P → Vec3) → ℝ) : Prop :=
  ∀ (Q : Orth3) (H : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin P → Vec3),
    W (fun t ↦ orthActTensor Q (H t)) (fun r ↦ orthActTensor Q (A r))
      (fun s ↦ orthActVec Q (a s)) = W H A a

/-- Vector-valued isotropy: $g(Q H_t Q^T, Q A_r Q^T, Q a_s) = Q g(H_t, A_r, a_s)$ for all
$Q \in O(3)$. -/
@[expose] def IsIsotropicVector {M N P : ℕ}
    (g : (Fin M → Tensor3) → (Fin N → Tensor3) → (Fin P → Vec3) → Vec3) : Prop :=
  ∀ (Q : Orth3) (H : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin P → Vec3),
    g (fun t ↦ orthActTensor Q (H t)) (fun r ↦ orthActTensor Q (A r))
      (fun s ↦ orthActVec Q (a s)) = orthActVec Q (g H A a)

/-- Tensor-valued isotropy: $G(Q H_t Q^T, Q A_r Q^T, Q a_s) = Q G(H_t, A_r, a_s) Q^T$ for all
$Q \in O(3)$. -/
@[expose] def IsIsotropicTensor {M N P : ℕ}
    (G : (Fin M → Tensor3) → (Fin N → Tensor3) → (Fin P → Vec3) → Tensor3) : Prop :=
  ∀ (Q : Orth3) (H : Fin M → Tensor3) (A : Fin N → Tensor3) (a : Fin P → Vec3),
    G (fun t ↦ orthActTensor Q (H t)) (fun r ↦ orthActTensor Q (A r))
      (fun s ↦ orthActVec Q (a s)) = orthActTensor Q (G H A a)

/-- Spectral tensor component $B_{ij} = v_i \cdot \mathbf{B} v_j$. -/
@[expose] noncomputable def tensorComp (v : OrthonormalBasis (Fin 3) ℝ Vec3) (B : Tensor3)
    (i j : Fin 3) : ℝ :=
  ⟪v i, WithLp.toLp 2 (B *ᵥ (v j).ofLp)⟫

/-- Spectral vector component $a_i = \mathbf{a} \cdot v_i$. -/
@[expose] noncomputable def vecComp (v : OrthonormalBasis (Fin 3) ℝ Vec3) (a : Vec3)
    (i : Fin 3) : ℝ :=
  ⟪a, v i⟫

/-! ### Symmetry and Skew-Symmetry API -/

theorem isSymTensor_def (A : Tensor3) : IsSymTensor A ↔ A.IsHermitian := Iff.rfl

@[simp]
theorem isSymTensor_iff_transpose (A : Tensor3) : IsSymTensor A ↔ Aᵀ = A := by
  simp [IsSymTensor, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

theorem isSymTensor_one : IsSymTensor (1 : Tensor3) := by
  simp

theorem IsSymTensor.transpose_eq {A : Tensor3} (h : IsSymTensor A) : Aᵀ = A :=
  (isSymTensor_iff_transpose A).1 h

theorem IsSymTensor.add {A B : Tensor3} (hA : IsSymTensor A) (hB : IsSymTensor B) :
    IsSymTensor (A + B) := by
  rw [isSymTensor_iff_transpose, Matrix.transpose_add, hA.transpose_eq, hB.transpose_eq]

theorem IsSymTensor.smul (c : ℝ) {A : Tensor3} (hA : IsSymTensor A) : IsSymTensor (c • A) := by
  rw [isSymTensor_iff_transpose, Matrix.transpose_smul, hA.transpose_eq]

theorem IsSymTensor.conj_orth (Q : Orth3) {A : Tensor3} (hA : IsSymTensor A) :
    IsSymTensor (orthActTensor Q A) := by
  rw [isSymTensor_iff_transpose, orthActTensor, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hA.transpose_eq, Matrix.mul_assoc]

theorem isSkewTensor_def (W : Tensor3) : IsSkewTensor W ↔ Wᵀ = -W := Iff.rfl

theorem IsSkewTensor.transpose_eq {W : Tensor3} (h : IsSkewTensor W) : Wᵀ = -W := h

theorem IsSkewTensor.conj_orth (Q : Orth3) {W : Tensor3} (hW : IsSkewTensor W) :
    IsSkewTensor (orthActTensor Q W) := by
  rw [isSkewTensor_def, orthActTensor, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hW.transpose_eq, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]

/-! ### Tensor Inner Product and Dyadic Product API -/

theorem tensorInner_def (A B : Tensor3) : tensorInner A B = (A * Bᵀ).trace := rfl

@[simp]
theorem tensorInner_apply (A B : Tensor3) :
    tensorInner A B = ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j := by
  simp [tensorInner, Matrix.trace, Matrix.mul_apply]

theorem tensorInner_comm (A B : Tensor3) : tensorInner A B = tensorInner B A := by
  simp only [tensorInner_apply, mul_comm]

theorem tensorInner_add_left (A B C : Tensor3) :
    tensorInner (A + B) C = tensorInner A C + tensorInner B C := by
  simp [tensorInner, add_mul, Matrix.trace_add]

theorem tensorInner_add_right (A B C : Tensor3) :
    tensorInner A (B + C) = tensorInner A B + tensorInner A C := by
  simp [tensorInner, Matrix.transpose_add, mul_add, Matrix.trace_add]

theorem tensorInner_smul_left (c : ℝ) (A B : Tensor3) :
    tensorInner (c • A) B = c * tensorInner A B := by
  simp [tensorInner]

theorem tensorInner_smul_right (c : ℝ) (A B : Tensor3) :
    tensorInner A (c • B) = c * tensorInner A B := by
  simp [tensorInner, Matrix.transpose_smul]

theorem dyad_def (u v : Vec3) : dyad u v = Matrix.vecMulVec u.ofLp v.ofLp := rfl

@[simp]
theorem dyad_apply (u v : Vec3) (i j : Fin 3) : dyad u v i j = u.ofLp i * v.ofLp j := rfl

@[simp]
theorem dyad_mulVec (u v w : Vec3) : (dyad u v) *ᵥ w.ofLp = ⟪v, w⟫ • u.ofLp := by
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial, dyad_apply]
  rw [mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

@[simp]
theorem dyad_transpose (u v : Vec3) : (dyad u v)ᵀ = dyad v u := by
  ext i j
  rw [Matrix.transpose_apply, dyad_apply, dyad_apply, mul_comm]

theorem isSymTensor_dyad_self (u : Vec3) : IsSymTensor (dyad u u) := by
  simp

theorem isSymTensor_dyad_add (u v : Vec3) : IsSymTensor (dyad u v + dyad v u) := by
  rw [isSymTensor_iff_transpose, Matrix.transpose_add, dyad_transpose, dyad_transpose, add_comm]

theorem isSkewTensor_dyad_sub (u v : Vec3) : IsSkewTensor (dyad u v - dyad v u) := by
  rw [isSkewTensor_def, Matrix.transpose_sub, dyad_transpose, dyad_transpose]
  abel

theorem tensorInner_dyad_right (A : Tensor3) (u v : Vec3) :
    tensorInner A (dyad u v) = ⟪u, WithLp.toLp 2 (A *ᵥ v.ofLp)⟫ := by
  rw [tensorInner_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial, dyad_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrhs : (∑ j : Fin 3, A i j * v.ofLp j) * u.ofLp i =
      ∑ j : Fin 3, A i j * (u.ofLp i * v.ofLp j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  exact hrhs.symm

theorem sum_orthonormalBasis_dyad (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    ∑ i : Fin 3, dyad (v i) (v i) = 1 := by
  ext a b
  rw [Matrix.sum_apply, Matrix.one_apply]
  have h1 : (if a = b then (1 : ℝ) else 0) =
      ⟪v.repr (EuclideanSpace.single b 1), v.repr (EuclideanSpace.single a 1)⟫ := by
    rw [v.repr.inner_map_map, EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single, eq_comm]
  rw [h1, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (dyad (v i) (v i)) a b =
    ⟪v.repr (EuclideanSpace.single b 1) i, v.repr (EuclideanSpace.single a 1) i⟫
  rw [dyad_apply, OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right, RCLike.inner_apply]
  simp only [conj_trivial]
  ring

/-! ### Orthogonal Action API -/

theorem orthActVec_def (Q : Orth3) (v : Vec3) :
    orthActVec Q v = WithLp.toLp 2 (Q.1 *ᵥ v.ofLp) := rfl

@[simp]
theorem orthActVec_ofLp (Q : Orth3) (v : Vec3) : (orthActVec Q v).ofLp = Q.1 *ᵥ v.ofLp := rfl

@[simp]
theorem orthActVec_one (v : Vec3) : orthActVec 1 v = v := by
  ext i
  simp [orthActVec]

@[simp]
theorem orthActVec_mul (Q₁ Q₂ : Orth3) (v : Vec3) :
    orthActVec (Q₁ * Q₂) v = orthActVec Q₁ (orthActVec Q₂ v) := by
  ext i
  simp [orthActVec, Matrix.mulVec_mulVec]

@[simp]
theorem orthActVec_add (Q : Orth3) (u v : Vec3) :
    orthActVec Q (u + v) = orthActVec Q u + orthActVec Q v := by
  ext i
  simp [orthActVec, Matrix.mulVec_add]

@[simp]
theorem orthActVec_smul (Q : Orth3) (c : ℝ) (v : Vec3) :
    orthActVec Q (c • v) = c • orthActVec Q v := by
  ext i
  simp [orthActVec, Matrix.mulVec_smul]

@[simp]
theorem orthActLIE_apply (Q : Orth3) (v : Vec3) : orthActLIE Q v = orthActVec Q v := by rfl

@[simp]
theorem inner_orthActVec (Q : Orth3) (u v : Vec3) :
    ⟪orthActVec Q u, orthActVec Q v⟫ = ⟪u, v⟫ := by
  simpa only [← orthActLIE_apply] using (orthActLIE Q).inner_map_map u v

@[simp]
theorem norm_orthActVec (Q : Orth3) (v : Vec3) : ‖orthActVec Q v‖ = ‖v‖ :=
  (orthActLIE Q).norm_map v

theorem orthActTensor_def (Q : Orth3) (A : Tensor3) : orthActTensor Q A = Q.1 * A * Q.1ᵀ := rfl

@[simp]
theorem orthActTensor_one (A : Tensor3) : orthActTensor 1 A = A := by
  simp [orthActTensor]

@[simp]
theorem orthActTensor_mul (Q₁ Q₂ : Orth3) (A : Tensor3) :
    orthActTensor (Q₁ * Q₂) A = orthActTensor Q₁ (orthActTensor Q₂ A) := by
  simp [orthActTensor, Matrix.mul_assoc]

@[simp]
theorem orthActTensor_add (Q : Orth3) (A B : Tensor3) :
    orthActTensor Q (A + B) = orthActTensor Q A + orthActTensor Q B := by
  simp [orthActTensor, mul_add, add_mul]

@[simp]
theorem orthActTensor_smul (Q : Orth3) (c : ℝ) (A : Tensor3) :
    orthActTensor Q (c • A) = c • orthActTensor Q A := by
  simp [orthActTensor]

@[simp]
theorem orthActTensor_dyad (Q : Orth3) (u v : Vec3) :
    orthActTensor Q (dyad u v) = dyad (orthActVec Q u) (orthActVec Q v) := by
  ext i j
  rw [orthActTensor, dyad_apply, orthActVec_ofLp, orthActVec_ofLp, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dyad_apply, Matrix.mulVec, dotProduct]
  have hlhs : ∀ k : Fin 3,
      (∑ l : Fin 3, Q.1 i l * (u.ofLp l * v.ofLp k)) * Q.1 j k =
        ∑ l : Fin 3, Q.1 i l * (u.ofLp l * v.ofLp k) * Q.1 j k :=
    fun k ↦ Finset.sum_mul _ _ _
  have hrhs : (∑ l : Fin 3, Q.1 i l * u.ofLp l) * ∑ k : Fin 3, Q.1 j k * v.ofLp k =
      ∑ k : Fin 3, ∑ l : Fin 3, Q.1 i l * u.ofLp l * (Q.1 j k * v.ofLp k) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [hlhs]
  rw [hrhs]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

theorem orthActTensor_mulVec (Q : Orth3) (A : Tensor3) (v : Vec3) :
    (orthActTensor Q A) *ᵥ (orthActVec Q v).ofLp =
      (orthActVec Q (WithLp.toLp 2 (A *ᵥ v.ofLp))).ofLp := by
  have hQ : Q.1ᵀ * Q.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).1 Q.2
  rw [orthActTensor, orthActVec_ofLp, orthActVec_ofLp, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, hQ, Matrix.mul_one]

@[simp]
theorem orthActBasis_apply (Q : Orth3) (v : OrthonormalBasis (Fin 3) ℝ Vec3) (i : Fin 3) :
    orthActBasis Q v i = orthActVec Q (v i) := by rfl

@[simp]
theorem orthActBasis_one (v : OrthonormalBasis (Fin 3) ℝ Vec3) : orthActBasis 1 v = v := by
  apply OrthonormalBasis.repr_injective
  ext x i
  simp [OrthonormalBasis.repr_apply_apply]

@[simp]
theorem orthActBasis_mul (Q₁ Q₂ : Orth3) (v : OrthonormalBasis (Fin 3) ℝ Vec3) :
    orthActBasis (Q₁ * Q₂) v = orthActBasis Q₁ (orthActBasis Q₂ v) := by
  apply OrthonormalBasis.repr_injective
  ext x i
  simp [OrthonormalBasis.repr_apply_apply]

/-! ### Eigenframe and Spectral Decomposition API -/

theorem isEigenframe_def (A : Tensor3) (v : OrthonormalBasis (Fin 3) ℝ Vec3) (lam : Fin 3 → ℝ) :
    IsEigenframe A v lam ↔ ∀ i : Fin 3, A *ᵥ (v i).ofLp = lam i • (v i).ofLp := Iff.rfl

theorem exists_eigenframe {A : Tensor3} (hA : IsSymTensor A) :
    ∃ (v : OrthonormalBasis (Fin 3) ℝ Vec3) (lam : Fin 3 → ℝ), IsEigenframe A v lam :=
  ⟨hA.eigenvectorBasis, hA.eigenvalues, fun i ↦ hA.mulVec_eigenvectorBasis i⟩

theorem IsEigenframe.conj_orth {A : Tensor3} {v : OrthonormalBasis (Fin 3) ℝ Vec3}
    {lam : Fin 3 → ℝ} (hv : IsEigenframe A v lam) (Q : Orth3) :
    IsEigenframe (orthActTensor Q A) (orthActBasis Q v) lam := by
  intro i
  rw [orthActBasis_apply, orthActTensor_mulVec, hv i]
  ext k
  simp [orthActVec, Matrix.mulVec_smul]

theorem IsEigenframe.spectral_decomp {A : Tensor3} {v : OrthonormalBasis (Fin 3) ℝ Vec3}
    {lam : Fin 3 → ℝ} (hv : IsEigenframe A v lam) :
    A = ∑ i : Fin 3, lam i • dyad (v i) (v i) := by
  have h1 := sum_orthonormalBasis_dyad v
  calc
    A = A * (1 : Tensor3) := (Matrix.mul_one A).symm
    _ = A * ∑ i : Fin 3, dyad (v i) (v i) := by rw [h1]
    _ = ∑ i : Fin 3, A * dyad (v i) (v i) := Matrix.mul_sum _ _ _
    _ = ∑ i : Fin 3, lam i • dyad (v i) (v i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ext a b
      have hmul : (A * dyad (v i) (v i)) a b = (A *ᵥ (v i).ofLp) a * (v i).ofLp b := by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [dyad_apply, mul_assoc]
      rw [hmul, hv i]
      simp [dyad_apply, mul_assoc]

/-! ### Spectral Component Invariants API -/

theorem tensorComp_def (v : OrthonormalBasis (Fin 3) ℝ Vec3) (B : Tensor3) (i j : Fin 3) :
    tensorComp v B i j = ⟪v i, WithLp.toLp 2 (B *ᵥ (v j).ofLp)⟫ := rfl

theorem vecComp_def (v : OrthonormalBasis (Fin 3) ℝ Vec3) (a : Vec3) (i : Fin 3) :
    vecComp v a i = ⟪a, v i⟫ := rfl

@[simp]
theorem tensorComp_orthAct (Q : Orth3) (v : OrthonormalBasis (Fin 3) ℝ Vec3)
    (B : Tensor3) (i j : Fin 3) :
    tensorComp (orthActBasis Q v) (orthActTensor Q B) i j = tensorComp v B i j := by
  rw [tensorComp, orthActBasis_apply, orthActBasis_apply, orthActTensor_mulVec, inner_orthActVec,
    tensorComp]

@[simp]
theorem vecComp_orthAct (Q : Orth3) (v : OrthonormalBasis (Fin 3) ℝ Vec3)
    (a : Vec3) (i : Fin 3) :
    vecComp (orthActBasis Q v) (orthActVec Q a) i = vecComp v a i := by
  rw [vecComp, orthActBasis_apply, inner_orthActVec, vecComp]

theorem tensorComp_symm {B : Tensor3} (hB : IsSymTensor B)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) (i j : Fin 3) :
    tensorComp v B j i = tensorComp v B i j := by
  rw [tensorComp, tensorComp, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
  simp only [star_trivial, Matrix.mulVec, dotProduct]
  have h1 : ∀ a : Fin 3, (∑ b : Fin 3, B a b * (v i).ofLp b) * (v j).ofLp a =
      ∑ b : Fin 3, B a b * (v i).ofLp b * (v j).ofLp a := fun a ↦ Finset.sum_mul _ _ _
  have h2 : ∀ a : Fin 3, (∑ b : Fin 3, B a b * (v j).ofLp b) * (v i).ofLp a =
      ∑ b : Fin 3, B a b * (v j).ofLp b * (v i).ofLp a := fun a ↦ Finset.sum_mul _ _ _
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hBij : B b a = B a b := by
    have h := congr_fun (congr_fun hB.transpose_eq b) a
    simpa [Matrix.transpose_apply] using h.symm
  rw [hBij]
  ring

theorem tensorComp_skew {W : Tensor3} (hW : IsSkewTensor W)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) (i j : Fin 3) :
    tensorComp v W j i = -tensorComp v W i j := by
  rw [tensorComp, tensorComp, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
  simp only [star_trivial, Matrix.mulVec, dotProduct]
  have h1 : ∀ a : Fin 3, (∑ b : Fin 3, W a b * (v i).ofLp b) * (v j).ofLp a =
      ∑ b : Fin 3, W a b * (v i).ofLp b * (v j).ofLp a := fun a ↦ Finset.sum_mul _ _ _
  have h2 : ∀ a : Fin 3, (∑ b : Fin 3, W a b * (v j).ofLp b) * (v i).ofLp a =
      ∑ b : Fin 3, W a b * (v j).ofLp b * (v i).ofLp a := fun a ↦ Finset.sum_mul _ _ _
  simp_rw [h1, h2]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hWij : W b a = -W a b := by
    have h := congr_fun (congr_fun hW.transpose_eq b) a
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    linarith
  rw [hWij]
  ring

@[simp]
theorem tensorComp_skew_diag {W : Tensor3} (hW : IsSkewTensor W)
    (v : OrthonormalBasis (Fin 3) ℝ Vec3) (i : Fin 3) :
    tensorComp v W i i = 0 := by
  have h := tensorComp_skew hW v i i
  linarith

theorem tensor_eq_sum_tensorComp (v : OrthonormalBasis (Fin 3) ℝ Vec3) (B : Tensor3) :
    B = ∑ i : Fin 3, ∑ j : Fin 3, tensorComp v B i j • dyad (v i) (v j) := by
  have h1 := sum_orthonormalBasis_dyad v
  calc
    B = (1 : Tensor3) * B * (1 : Tensor3) := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (∑ i : Fin 3, dyad (v i) (v i)) * B * (∑ j : Fin 3, dyad (v j) (v j)) := by rw [h1]
    _ = ∑ i : Fin 3, ∑ j : Fin 3, dyad (v i) (v i) * B * dyad (v j) (v j) := by
      rw [Matrix.sum_mul, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Matrix.mul_sum _ _ _
    _ = ∑ i : Fin 3, ∑ j : Fin 3, tensorComp v B i j • dyad (v i) (v j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ext a b
      rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, tensorComp,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [Matrix.mul_apply, dyad_apply, star_trivial, Matrix.mulVec, dotProduct]
      have hlhs : ∀ k : Fin 3,
          (∑ l : Fin 3, (v i).ofLp a * (v i).ofLp l * B l k) * ((v j).ofLp k * (v j).ofLp b) =
            ∑ l : Fin 3,
              (v i).ofLp a * (v i).ofLp l * B l k * ((v j).ofLp k * (v j).ofLp b) :=
        fun k ↦ Finset.sum_mul _ _ _
      have hrhs : (∑ l : Fin 3, (∑ k : Fin 3, B l k * (v j).ofLp k) * (v i).ofLp l) *
          ((v i).ofLp a * (v j).ofLp b) =
          ∑ k : Fin 3, ∑ l : Fin 3,
            (v i).ofLp a * (v i).ofLp l * B l k * ((v j).ofLp k * (v j).ofLp b) := by
        rw [Finset.sum_mul]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      simp_rw [hlhs]
      exact hrhs.symm

theorem vec_eq_sum_vecComp (v : OrthonormalBasis (Fin 3) ℝ Vec3) (a : Vec3) :
    a = ∑ i : Fin 3, vecComp v a i • v i := by
  have h := (v.sum_repr a).symm
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [OrthonormalBasis.repr_apply_apply, vecComp, real_inner_comm]

/-! ### Explicit Orthogonal Transformations for Coaxiality and Coalescence -/

/-- Orthogonal involution $Q = 2 u \otimes u - I \in O(3)$ ($180^\circ$ rotation about a unit
vector $u$, fixing $u$ and negating $u^\perp$, `main.tex:391`). -/
def householderReflect (u : Vec3) (hu : ‖u‖ = 1) : Orth3 :=
  ⟨(2 : ℝ) • dyad u u - 1, by
    rw [Matrix.mem_orthogonalGroup_iff]
    have huu : ⟪u, u⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have hsq : dyad u u * dyad u u = dyad u u := by
      ext a b
      simp only [Matrix.mul_apply, dyad_apply]
      have hdot : ∑ x : Fin 3, u.ofLp a * u.ofLp x * (u.ofLp x * u.ofLp b) =
          (u.ofLp a * u.ofLp b) * ∑ x : Fin 3, u.ofLp x * u.ofLp x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hdot]
      have hnorm : ∑ x : Fin 3, u.ofLp x * u.ofLp x = 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at huu
        simpa only [star_trivial] using huu
      rw [hnorm, mul_one]
    rw [Matrix.transpose_sub, Matrix.transpose_smul, (isSymTensor_dyad_self u).transpose_eq,
      Matrix.transpose_one, sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hsq, Matrix.one_mul, Matrix.mul_one]
    norm_num
    module⟩

@[simp]
theorem householderReflect_val (u : Vec3) (hu : ‖u‖ = 1) :
    (householderReflect u hu).1 = (2 : ℝ) • dyad u u - 1 := by rfl

@[simp]
theorem householderReflect_self (u : Vec3) (hu : ‖u‖ = 1) :
    orthActVec (householderReflect u hu) u = u := by
  have huu : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  ext i
  simp only [orthActVec_ofLp, householderReflect_val, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dyad_mulVec, huu, one_smul, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Papers.arxiv_2207_09617
