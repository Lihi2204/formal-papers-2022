module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florio M. Ciaglia, Fabio Di Cosmo, Alberto
   Ibort, Giuseppe Marmo, "Quantum Tomography and Schwinger's Picture of Quantum Mechanics",
   arXiv:2205.00170 (v1), https://arxiv.org/abs/2205.00170, DOI:
   https://doi.org/10.1088/1751-8121/ac7591. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Matrix.Order

/-!
# Finite-Dimensional Quantum Tomography and Qubit Tomographic Basis

This module formalizes finite-dimensional Hilbert–Schmidt quantum state tomography and the
explicit single-qubit ($n = 2$) Pauli matrices, non-orthogonal rank-one tomographic projectors,
biorthogonal dual basis, and matrix-unit orthonormal basis, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2205.00170».hsInner`, `Papers.«arxiv-2205.00170».hsNormSq`,
  `Papers.«arxiv-2205.00170».hsToEuclidean`: Hilbert–Schmidt inner product
  $\langle A | B \rangle = \mathrm{Tr}(A^\dagger B)$, squared Frobenius norm, and isometric
  identification $M_n(\mathbb{C}) \simeq \ell^2(\mathrm{Fin}\,n \times \mathrm{Fin}\,n,
  \mathbb{C})$.
- `Papers.«arxiv-2205.00170».quorum_parseval_iff_identity_decomposition`,
  `Papers.«arxiv-2205.00170».quorum_reconstruction_of_parseval`,
  `Papers.«arxiv-2205.00170».quorum_reconstruction_of_dual_frame`,
  `Papers.«arxiv-2205.00170».sum_diag_tomogram_pure_state`: equivalence between the
  Parseval identity and decomposition of the identity superoperator on $M_n(\mathbb{C})$, together
  with Parseval-frame and general dual-frame quorum reconstruction for pure and mixed states.
- `Papers.«arxiv-2205.00170».sigma1`, `Papers.«arxiv-2205.00170».sigma2`,
  `Papers.«arxiv-2205.00170».sigma3`, `Papers.«arxiv-2205.00170».qubitProj`,
  `Papers.«arxiv-2205.00170».qubitDual`, `Papers.«arxiv-2205.00170».qubitOrthoBasis`: single-qubit
  Pauli matrices, the non-orthogonal rank-one tomographic basis $\{P_1, P_2, P_3, P_4\}$, its
  biorthogonal dual basis, and the matrix-unit orthonormal basis $\{W_1, W_2, W_3, W_4\}$.
- `Papers.«arxiv-2205.00170».qubitProj_reconstruction`,
  `Papers.«arxiv-2205.00170».span_qubitProj_eq_top`,
  `Papers.«arxiv-2205.00170».linearIndependent_qubitProj`: explicit dual-frame qubit state
  reconstruction, spanning, and linear independence of $\{P_1, P_2, P_3, P_4\}$.

## Source correspondence

- `Tomography_koopman_revision_submitted.tex`, Section 4.1
  ("Finite dimensional quantum tomography: the q-bit").

-/

public section
noncomputable section

open scoped InnerProductSpace ComplexOrder Matrix

namespace Papers.arxiv_2205_00170

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma inv_sqrt_two_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
  rw [sq, inv_sqrt_two_mul_self]

section HilbertSchmidtTomography

variable {n : ℕ}

/-- The Hilbert–Schmidt inner product $\langle A | B \rangle = \mathrm{Tr}(A^{\dagger} B)$ on
$n \times n$ complex matrices. -/
def hsInner (A B : Matrix (Fin n) (Fin n) ℂ) : ℂ := (Aᴴ * B).trace
lemma hsInner_def (A B : Matrix (Fin n) (Fin n) ℂ) : hsInner A B = (Aᴴ * B).trace := by rfl

/-- Evaluation of `hsInner` as a double sum over matrix entries. -/
lemma hsInner_apply (A B : Matrix (Fin n) (Fin n) ℂ) :
    hsInner A B = ∑ i : Fin n, ∑ j : Fin n, star (A i j) * B i j := by
  rw [hsInner_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
  rw [Finset.sum_comm]

/-- For a Hermitian matrix $A$, $\langle A | B \rangle = \mathrm{Tr}(A B)$. -/
lemma hsInner_eq_trace_mul_of_isHermitian {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (B : Matrix (Fin n) (Fin n) ℂ) : hsInner A B = (A * B).trace := by
  rw [hsInner_def, hA.eq]

/-- Conjugate symmetry of the Hilbert–Schmidt inner product. -/
lemma hsInner_conj_symm (A B : Matrix (Fin n) (Fin n) ℂ) :
    star (hsInner A B) = hsInner B A := by
  rw [hsInner_def, hsInner_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- Additivity of `hsInner` in the first argument. -/
lemma hsInner_add_left (A₁ A₂ B : Matrix (Fin n) (Fin n) ℂ) :
    hsInner (A₁ + A₂) B = hsInner A₁ B + hsInner A₂ B := by
  rw [hsInner_def, hsInner_def, hsInner_def, Matrix.conjTranspose_add, add_mul, Matrix.trace_add]
/-- Additivity of `hsInner` in the second argument. -/
lemma hsInner_add_right (A B₁ B₂ : Matrix (Fin n) (Fin n) ℂ) :
    hsInner A (B₁ + B₂) = hsInner A B₁ + hsInner A B₂ := by
  rw [hsInner_def, hsInner_def, hsInner_def, mul_add, Matrix.trace_add]
/-- Conjugate-linearity of `hsInner` in the first argument. -/
lemma hsInner_smul_left (c : ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    hsInner (c • A) B = star c * hsInner A B := by
  rw [hsInner_def, hsInner_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
/-- Linearity of `hsInner` in the second argument. -/
lemma hsInner_smul_right (c : ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    hsInner A (c • B) = c * hsInner A B := by
  rw [hsInner_def, hsInner_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- The squared Hilbert–Schmidt norm $\|A\|_2^2 = \mathrm{Re}\,\mathrm{Tr}(A^{\dagger} A)$. -/
def hsNormSq (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := (Aᴴ * A).trace.re
lemma hsNormSq_def (A : Matrix (Fin n) (Fin n) ℂ) : hsNormSq A = (Aᴴ * A).trace.re := by rfl

/-- Expansion of `hsNormSq` as the sum of squared moduli of matrix entries. -/
lemma hsNormSq_apply (A : Matrix (Fin n) (Fin n) ℂ) :
    hsNormSq A = ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  rw [hsNormSq_def, ← hsInner_def, hsInner_apply]
  simp only [Complex.re_sum, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re]
/-- Nonnegativity of `hsNormSq`. -/
lemma hsNormSq_nonneg (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ hsNormSq A := by
  rw [hsNormSq_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Casting `hsNormSq A` to `ℂ` recovers `hsInner A A = (Aᴴ * A).trace`. -/
lemma coe_hsNormSq (A : Matrix (Fin n) (Fin n) ℂ) :
    (hsNormSq A : ℂ) = (Aᴴ * A).trace := by
  rw [hsNormSq_apply, ← hsInner_def, hsInner_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.star_def, Complex.conj_mul']

/-- Bridge between `hsNormSq` and Mathlib's `Matrix.Norms.Frobenius` norm. -/
lemma frobenius_norm_sq_eq_hsNormSq (A : Matrix (Fin n) (Fin n) ℂ) :
    let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℂ)
    ‖A‖ ^ 2 = hsNormSq A := by
  dsimp only
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt, hsNormSq_apply]
  · simp_rw [Real.rpow_two]
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      rw [Real.rpow_two]; exact sq_nonneg _

/-- Canonical $\mathbb{C}$-linear isomorphism between $M_n(\mathbb{C})$ and
$\ell^2(\mathrm{Fin}\,n \times \mathrm{Fin}\,n, \mathbb{C})$. -/
def hsToEuclidean (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n × Fin n) where
  toFun A := WithLp.toLp 2 (fun p : Fin n × Fin n ↦ A p.1 p.2)
  invFun v := Matrix.of (fun i j ↦ v.ofLp (i, j))
  left_inv A := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  map_add' A B := by ext ⟨i, j⟩; rfl
  map_smul' c A := by ext ⟨i, j⟩; rfl

@[simp]
lemma hsToEuclidean_apply (A : Matrix (Fin n) (Fin n) ℂ) (p : Fin n × Fin n) :
    (hsToEuclidean n A).ofLp p = A p.1 p.2 := by rfl

/-- `hsToEuclidean` intertwines the Euclidean inner product with `hsInner`. -/
@[simp]
lemma inner_hsToEuclidean (A B : Matrix (Fin n) (Fin n) ℂ) :
    @Inner.inner ℂ (EuclideanSpace ℂ (Fin n × Fin n)) _
      (hsToEuclidean n A) (hsToEuclidean n B) = hsInner A B := by
  rw [hsInner_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
    hsToEuclidean_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- `hsToEuclidean` intertwines the squared Euclidean norm with `hsNormSq`. -/
@[simp]
lemma norm_sq_hsToEuclidean (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖hsToEuclidean n A‖ ^ 2 = hsNormSq A := by
  rw [← Complex.ofReal_inj, ← @inner_self_eq_norm_sq ℂ, inner_hsToEuclidean, hsInner_def,
    RCLike.re_to_complex]
  rfl

/-- `hsInner A A = 0` if and only if $A = 0$. -/
lemma hsInner_self_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℂ) : hsInner A A = 0 ↔ A = 0 := by
  rw [← inner_hsToEuclidean, @inner_self_eq_zero ℂ, (hsToEuclidean n).map_eq_zero_iff]

/-- Equivalence between the Parseval identity on $M_n(\mathbb{C})$ and decomposition of the
identity superoperator $\sum_\mu \langle P_\mu | X \rangle P_\mu = X$. -/
theorem quorum_parseval_iff_identity_decomposition {M : Type*} [Fintype M]
    (P : M → Matrix (Fin n) (Fin n) ℂ) :
    (∀ X : Matrix (Fin n) (Fin n) ℂ, ∑ μ : M, hsInner (P μ) X • P μ = X) ↔
      (∀ X : Matrix (Fin n) (Fin n) ℂ,
        ((∑ μ : M, ‖hsInner (P μ) X‖ ^ 2 : ℝ) : ℂ) = (Xᴴ * X).trace) := by
  let Φ : M → EuclideanSpace ℂ (Fin n × Fin n) := fun μ ↦ hsToEuclidean n (P μ)
  have hFrameOp : (∀ X : Matrix (Fin n) (Fin n) ℂ, ∑ μ : M, hsInner (P μ) X • P μ = X) ↔
      FiniteFrame.frameOp ℂ Φ = 1 := by
    rw [ContinuousLinearMap.ext_iff]
    refine ⟨fun h v ↦ ?_, fun h X ↦ ?_⟩
    · obtain ⟨X, rfl⟩ := (hsToEuclidean n).surjective v
      simpa [Φ, FiniteFrame.frameOp_apply, map_sum, map_smul] using
        congrArg (hsToEuclidean n) (h X)
    · apply (hsToEuclidean n).injective
      simpa [Φ, FiniteFrame.frameOp_apply, map_sum, map_smul] using h (hsToEuclidean n X)
  have hParseval : (∀ X : Matrix (Fin n) (Fin n) ℂ,
        ((∑ μ : M, ‖hsInner (P μ) X‖ ^ 2 : ℝ) : ℂ) = (Xᴴ * X).trace) ↔
      FiniteFrame.IsParseval ℂ Φ := by
    rw [FiniteFrame.isParseval_iff]
    refine ⟨fun h v ↦ ?_, fun h X ↦ ?_⟩
    · obtain ⟨X, rfl⟩ := (hsToEuclidean n).surjective v
      have hX := h X; rw [← coe_hsNormSq, Complex.ofReal_inj] at hX
      simpa [Φ] using hX
    · rw [← coe_hsNormSq, Complex.ofReal_inj]
      simpa [Φ] using h (hsToEuclidean n X)
  rw [hFrameOp, hParseval, FiniteFrame.isParseval_iff_frameOp_eq_one]

/-- Quorum reconstruction from a Hilbert–Schmidt Parseval frame of Hermitian operators:
$\rho = \sum_\mu \mathrm{Tr}(P_\mu \rho) P_\mu$. -/
theorem quorum_reconstruction_of_parseval {M : Type*} [Fintype M]
    (P : M → Matrix (Fin n) (Fin n) ℂ) (hHerm : ∀ μ, (P μ).IsHermitian)
    (hParseval : ∀ X : Matrix (Fin n) (Fin n) ℂ, ∑ μ : M, hsInner (P μ) X • P μ = X)
    (ρ : Matrix (Fin n) (Fin n) ℂ) :
    ρ = ∑ μ : M, (P μ * ρ).trace • P μ := by
  symm
  calc
    ∑ μ : M, (P μ * ρ).trace • P μ
        = ∑ μ : M, hsInner (P μ) ρ • P μ :=
          Finset.sum_congr rfl fun μ _ ↦ by rw [hsInner_eq_trace_mul_of_isHermitian (hHerm μ)]
    _ = ρ := hParseval ρ

/-- Quorum reconstruction from the Parseval norm identity
$\sum_\mu |\langle P_\mu | X \rangle|^2 = \mathrm{Tr}(X^\dagger X)$. -/
theorem quorum_reconstruction_of_parseval_norm {M : Type*} [Fintype M]
    (P : M → Matrix (Fin n) (Fin n) ℂ) (hHerm : ∀ μ, (P μ).IsHermitian)
    (hNorm : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      ((∑ μ : M, ‖hsInner (P μ) X‖ ^ 2 : ℝ) : ℂ) = (Xᴴ * X).trace)
    (ρ : Matrix (Fin n) (Fin n) ℂ) :
    ρ = ∑ μ : M, (P μ * ρ).trace • P μ :=
  quorum_reconstruction_of_parseval P hHerm
    ((quorum_parseval_iff_identity_decomposition P).mpr hNorm) ρ

/-- General dual-frame quorum reconstruction: if $\{P_\mu\}$ and $\{Q_\mu\}$ satisfy
$\sum_\mu \langle P_\mu | X \rangle Q_\mu = X$ and each $P_\mu$ is Hermitian, then
$\rho = \sum_\mu \mathrm{Tr}(P_\mu \rho) Q_\mu$. -/
theorem quorum_reconstruction_of_dual_frame {M : Type*} [Fintype M]
    (P Q : M → Matrix (Fin n) (Fin n) ℂ) (hHerm : ∀ μ, (P μ).IsHermitian)
    (hDual : ∀ X : Matrix (Fin n) (Fin n) ℂ, ∑ μ : M, hsInner (P μ) X • Q μ = X)
    (ρ : Matrix (Fin n) (Fin n) ℂ) :
    ρ = ∑ μ : M, (P μ * ρ).trace • Q μ := by
  symm
  calc
    ∑ μ : M, (P μ * ρ).trace • Q μ
        = ∑ μ : M, hsInner (P μ) ρ • Q μ :=
          Finset.sum_congr rfl fun μ _ ↦ by rw [hsInner_eq_trace_mul_of_isHermitian (hHerm μ)]
    _ = ρ := hDual ρ

/-- Rank-one matrix $|u\rangle\langle v|$ associated to vectors $u, v \in \mathbb{C}^n$. -/
def rankOneMatrix (u v : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vecMulVec u.ofLp (star v.ofLp)
lemma rankOneMatrix_def (u v : EuclideanSpace ℂ (Fin n)) :
    rankOneMatrix u v = Matrix.vecMulVec u.ofLp (star v.ofLp) := by rfl
@[simp, grind =]
lemma rankOneMatrix_apply (u v : EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    rankOneMatrix u v i j = u.ofLp i * star (v.ofLp j) := by rfl
@[simp]
lemma rankOneMatrix_conjTranspose (u v : EuclideanSpace ℂ (Fin n)) :
    (rankOneMatrix u v)ᴴ = rankOneMatrix v u := by ext i j; simp [mul_comm]
lemma rankOneMatrix_isHermitian (u : EuclideanSpace ℂ (Fin n)) :
    (rankOneMatrix u u).IsHermitian := rankOneMatrix_conjTranspose u u

/-- A diagonal rank-one operator $|u\rangle\langle u|$ is positive semidefinite. -/
lemma rankOneMatrix_posSemidef (u : EuclideanSpace ℂ (Fin n)) :
    (rankOneMatrix u u).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (rankOneMatrix_isHermitian u) fun x ↦ ?_
  have hEq : star x ⬝ᵥ (rankOneMatrix u u *ᵥ x) =
      star (∑ i, star (u.ofLp i) * x i) * (∑ i, star (u.ofLp i) * x i) := by
    simp only [dotProduct, Matrix.mulVec, rankOneMatrix_apply, Pi.star_apply, Finset.mul_sum,
      Finset.sum_mul, star_sum, star_mul, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hEq]; exact star_mul_self_nonneg _

@[simp]
lemma rankOneMatrix_trace (u v : EuclideanSpace ℂ (Fin n)) :
    (rankOneMatrix u v).trace = ⟪v, u⟫_ℂ := by
  simp [Matrix.trace, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
@[simp]
lemma rankOneMatrix_mul (u v w z : EuclideanSpace ℂ (Fin n)) :
    rankOneMatrix u v * rankOneMatrix w z = ⟪v, w⟫_ℂ • rankOneMatrix u z := by
  ext i j
  simp only [Matrix.mul_apply, rankOneMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- For a normalized state $\psi$, $\rho_\psi = |\psi\rangle\langle\psi|$ is an idempotent
rank-one density matrix. -/
lemma rankOneMatrix_pure_state {ψ : EuclideanSpace ℂ (Fin n)}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    (rankOneMatrix ψ ψ).IsHermitian ∧ (rankOneMatrix ψ ψ).PosSemidef ∧
      rankOneMatrix ψ ψ * rankOneMatrix ψ ψ = rankOneMatrix ψ ψ ∧
      (rankOneMatrix ψ ψ).trace = 1 := by
  have hinner : ⟪ψ, ψ⟫_ℂ = 1 := QuantumInformation.IsNormalizedState.inner_self_eq_one hψ
  refine ⟨rankOneMatrix_isHermitian ψ, rankOneMatrix_posSemidef ψ, ?_, ?_⟩
  · rw [rankOneMatrix_mul, hinner, one_smul]
  · rw [rankOneMatrix_trace, hinner]

/-- Tomogram matrix $\Psi_{jk} = \langle \psi | e_j \rangle \langle e_k | \psi \rangle =
\mathrm{Tr}(E_{jk} \rho_\psi)$ relative to an orthonormal basis $\{e_j\}$. -/
lemma trace_rankOneMatrix_basis_mul_pure_state
    (e : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    (ψ : EuclideanSpace ℂ (Fin n)) (j k : Fin n) :
    (rankOneMatrix (e j) (e k) * rankOneMatrix ψ ψ).trace = ⟪ψ, e j⟫_ℂ * ⟪e k, ψ⟫_ℂ := by
  rw [rankOneMatrix_mul, Matrix.trace_smul, rankOneMatrix_trace, smul_eq_mul, mul_comm]

/-- Diagonal tomogram probabilities $\|\langle e_j, \psi \rangle\|^2$ sum to $1$ for any
normalized pure state $\psi$. -/
lemma sum_diag_tomogram_pure_state
    (e : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    {ψ : EuclideanSpace ℂ (Fin n)} (hψ : QuantumInformation.IsNormalizedState ψ) :
    ∑ j : Fin n, ‖⟪e j, ψ⟫_ℂ‖ ^ 2 = 1 := by
  rw [e.sum_sq_norm_inner_right ψ, hψ.norm_sq_eq_one]

/-- Pure-state quorum reconstruction from a Hilbert–Schmidt Parseval frame. -/
theorem quorum_reconstruction_pure_state {M : Type*} [Fintype M]
    (P : M → Matrix (Fin n) (Fin n) ℂ) (hHerm : ∀ μ, (P μ).IsHermitian)
    (hParseval : ∀ X : Matrix (Fin n) (Fin n) ℂ, ∑ μ : M, hsInner (P μ) X • P μ = X)
    (ψ : EuclideanSpace ℂ (Fin n)) :
    rankOneMatrix ψ ψ = ∑ μ : M, (P μ * rankOneMatrix ψ ψ).trace • P μ :=
  quorum_reconstruction_of_parseval P hHerm hParseval (rankOneMatrix ψ ψ)

end HilbertSchmidtTomography

section QubitPauliAndTomographicBasis

/-- Single-qubit Pauli-$1$ ($\sigma_x$) matrix over $\mathbb{C}$. -/
def sigma1 : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.pauliXMat.map Complex.ofReal

/-- Single-qubit Pauli-$2$ ($\sigma_y$) matrix over $\mathbb{C}$. -/
def sigma2 : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.pauliYMat

/-- Single-qubit Pauli-$3$ ($\sigma_z$) matrix over $\mathbb{C}$. -/
def sigma3 : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.pauliZMat.map Complex.ofReal

/-- Indexed three-vector $\vec{\sigma} = (\sigma_1, \sigma_2, \sigma_3)$ of qubit Pauli matrices.
-/
def pauliVec : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![sigma1, sigma2, sigma3]

@[simp] lemma pauliVec_zero : pauliVec 0 = sigma1 := by rfl
@[simp] lemma pauliVec_one : pauliVec 1 = sigma2 := by rfl
@[simp] lemma pauliVec_two : pauliVec 2 = sigma3 := by rfl
@[simp] lemma sigma1_apply_zero_zero : sigma1 0 0 = 0 := by simp [sigma1]
@[simp] lemma sigma1_apply_zero_one : sigma1 0 1 = 1 := by simp [sigma1]
@[simp] lemma sigma1_apply_one_zero : sigma1 1 0 = 1 := by simp [sigma1]
@[simp] lemma sigma1_apply_one_one : sigma1 1 1 = 0 := by simp [sigma1]
@[simp] lemma sigma2_apply_zero_zero : sigma2 0 0 = 0 := by rfl
@[simp] lemma sigma2_apply_zero_one : sigma2 0 1 = -Complex.I := by rfl
@[simp] lemma sigma2_apply_one_zero : sigma2 1 0 = Complex.I := by rfl
@[simp] lemma sigma2_apply_one_one : sigma2 1 1 = 0 := by rfl
@[simp] lemma sigma3_apply_zero_zero : sigma3 0 0 = 1 := by simp [sigma3]
@[simp] lemma sigma3_apply_zero_one : sigma3 0 1 = 0 := by simp [sigma3]
@[simp] lemma sigma3_apply_one_zero : sigma3 1 0 = 0 := by simp [sigma3]
@[simp] lemma sigma3_apply_one_one : sigma3 1 1 = -1 := by simp [sigma3]
lemma sigma1_isHermitian : sigma1.IsHermitian :=
  QuantumInformation.pauliXMat_isHermitian.map Complex.ofReal
    (fun x ↦ (Complex.conj_ofReal x).symm)
lemma sigma2_isHermitian : sigma2.IsHermitian := QuantumInformation.pauliYMat_isHermitian
lemma sigma3_isHermitian : sigma3.IsHermitian :=
  QuantumInformation.pauliZMat_isHermitian.map Complex.ofReal
    (fun x ↦ (Complex.conj_ofReal x).symm)
lemma pauliVec_isHermitian (k : Fin 3) : (pauliVec k).IsHermitian := by
  fin_cases k <;> simp [sigma1_isHermitian, sigma2_isHermitian, sigma3_isHermitian]
@[simp] lemma sigma1_trace : sigma1.trace = 0 := by simp [Matrix.trace]
@[simp] lemma sigma2_trace : sigma2.trace = 0 := QuantumInformation.pauliYMat_trace
@[simp] lemma sigma3_trace : sigma3.trace = 0 := by simp [Matrix.trace]
@[simp] lemma pauliVec_trace (k : Fin 3) : (pauliVec k).trace = 0 := by fin_cases k <;> simp

@[simp] lemma sigma1_mul_self : sigma1 * sigma1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] lemma sigma2_mul_self : sigma2 * sigma2 = 1 := QuantumInformation.pauliYMat_mul_self
@[simp] lemma sigma3_mul_self : sigma3 * sigma3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] lemma pauliVec_mul_self (k : Fin 3) : pauliVec k * pauliVec k = 1 := by
  fin_cases k <;> simp

@[simp] lemma sigma1_mul_sigma2_add : sigma1 * sigma2 + sigma2 * sigma1 = 0 :=
  QuantumInformation.pauliXMat_map_mul_pauliYMat_add_pauliYMat_mul_pauliXMat_map
@[simp] lemma sigma2_mul_sigma3_add : sigma2 * sigma3 + sigma3 * sigma2 = 0 :=
  QuantumInformation.pauliYMat_mul_pauliZMat_map_add_pauliZMat_map_mul_pauliYMat
@[simp] lemma sigma3_mul_sigma1_add : sigma3 * sigma1 + sigma1 * sigma3 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliVec_anticommute {j k : Fin 3} (hjk : j ≠ k) :
    pauliVec j * pauliVec k + pauliVec k * pauliVec j = 0 := by
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · exact sigma1_mul_sigma2_add
  · rw [add_comm]; exact sigma3_mul_sigma1_add
  · rw [add_comm]; exact sigma1_mul_sigma2_add
  · exact absurd rfl hjk
  · exact sigma2_mul_sigma3_add
  · exact sigma3_mul_sigma1_add
  · rw [add_comm]; exact sigma2_mul_sigma3_add
  · exact absurd rfl hjk

@[simp] lemma hsInner_one_one : hsInner (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 2 := by
  simp [hsInner_def, Matrix.trace]

@[simp] lemma hsInner_one_pauliVec (k : Fin 3) :
    hsInner (1 : Matrix (Fin 2) (Fin 2) ℂ) (pauliVec k) = 0 := by
  rw [hsInner_eq_trace_mul_of_isHermitian Matrix.isHermitian_one, one_mul, pauliVec_trace]

/-- Hilbert–Schmidt orthogonality of the Pauli matrices:
$\langle \sigma_j | \sigma_k \rangle = 2 \delta_{jk}$. -/
lemma hsInner_pauliVec (j k : Fin 3) :
    hsInner (pauliVec j) (pauliVec k) = if j = k then 2 else 0 := by
  rw [hsInner_eq_trace_mul_of_isHermitian (pauliVec_isHermitian j)]
  rcases eq_or_ne j k with rfl | hjk
  · simp [Matrix.trace]
  · have hanti : pauliVec j * pauliVec k = -(pauliVec k * pauliVec j) :=
      eq_neg_of_add_eq_zero_left (pauliVec_anticommute hjk)
    have htr : (pauliVec j * pauliVec k).trace = -(pauliVec j * pauliVec k).trace := by
      calc
        (pauliVec j * pauliVec k).trace = -(pauliVec k * pauliVec j).trace := by
          rw [hanti, Matrix.trace_neg]
        _ = -(pauliVec j * pauliVec k).trace := by rw [Matrix.trace_mul_comm]
    simp [hjk, CharZero.eq_neg_self_iff.mp htr]

/-- The four single-qubit tomographic projectors $P_1, P_2, P_3, P_4 \in M_2(\mathbb{C})$. -/
def qubitProj : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ![![1, 0], ![0, 0]]
  | 1 => ![![0, 0], ![0, 1]]
  | 2 => ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]
  | 3 => ![![1 / 2, -Complex.I / 2], ![Complex.I / 2, 1 / 2]]

@[simp] lemma qubitProj_zero : qubitProj 0 = ![![1, 0], ![0, 0]] := by rfl
@[simp] lemma qubitProj_one : qubitProj 1 = ![![0, 0], ![0, 1]] := by rfl
@[simp] lemma qubitProj_two : qubitProj 2 = ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]] := by rfl
@[simp] lemma qubitProj_three :
    qubitProj 3 = ![![1 / 2, -Complex.I / 2], ![Complex.I / 2, 1 / 2]] := by rfl

lemma qubitProj_two_eq_smul :
    qubitProj 2 = (1 / 2 : ℂ) • ![![1, 1], ![1, 1]] := by
  change qubitProj 2 = (1 / 2 : ℂ) • Matrix.of ![![(1 : ℂ), 1], ![1, 1]]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, smul_eq_mul]

lemma qubitProj_three_eq_smul :
    qubitProj 3 = (1 / 2 : ℂ) • ![![1, -Complex.I], ![Complex.I, 1]] := by
  change qubitProj 3 = (1 / 2 : ℂ) • Matrix.of ![![1, -Complex.I], ![Complex.I, 1]]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Explicit normalized state vectors $|\psi_\mu\rangle \in \mathbb{C}^2$ such that
$P_\mu = |\psi_\mu\rangle\langle\psi_\mu|$. -/
def qubitProjVec : Fin 4 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹]
  | 3 => WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, Complex.I * (Real.sqrt 2 : ℂ)⁻¹]

/-- Each vector `qubitProjVec μ` is a normalized quantum state ($\|\psi_\mu\| = 1$). -/
lemma isNormalizedState_qubitProjVec (μ : Fin 4) :
    QuantumInformation.IsNormalizedState (qubitProjVec μ) := by
  rw [QuantumInformation.isNormalizedState_iff]
  have hsq : ‖qubitProjVec μ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases μ <;> simp [qubitProjVec, Fin.sum_univ_two] <;> norm_num
  nlinarith [norm_nonneg (qubitProjVec μ)]

/-- Each tomographic projector equals the rank-one operator $|\psi_\mu\rangle\langle\psi_\mu|$. -/
lemma qubitProj_eq_rankOneMatrix (μ : Fin 4) :
    qubitProj μ = rankOneMatrix (qubitProjVec μ) (qubitProjVec μ) := by
  have h0 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2⁻¹ : ℂ) := by
    rw [inv_sqrt_two_mul_self]; norm_num
  have h1 : -((Real.sqrt 2 : ℂ)⁻¹ * (Complex.I * (Real.sqrt 2 : ℂ)⁻¹)) =
      -Complex.I / 2 := by
    rw [← mul_assoc, mul_comm _ Complex.I, mul_assoc, inv_sqrt_two_mul_self]; ring
  have h2 : (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = Complex.I / 2 := by
    rw [mul_assoc, inv_sqrt_two_mul_self]; ring
  have h3 : -((Complex.I * (Real.sqrt 2 : ℂ)⁻¹) * (Complex.I * (Real.sqrt 2 : ℂ)⁻¹)) =
      (2⁻¹ : ℂ) := by
    ring_nf; rw [Complex.I_sq, inv_sqrt_two_sq]; norm_num
  fin_cases μ <;> dsimp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [qubitProjVec, rankOneMatrix_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [qubitProjVec, rankOneMatrix_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [qubitProjVec, rankOneMatrix_apply, h0]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [qubitProjVec, rankOneMatrix_apply, h0, h1, h2, h3]

lemma qubitProj_isHermitian (μ : Fin 4) : (qubitProj μ).IsHermitian := by
  rw [qubitProj_eq_rankOneMatrix]; exact rankOneMatrix_isHermitian (qubitProjVec μ)
lemma qubitProj_posSemidef (μ : Fin 4) : (qubitProj μ).PosSemidef := by
  rw [qubitProj_eq_rankOneMatrix]; exact rankOneMatrix_posSemidef (qubitProjVec μ)
@[simp] lemma qubitProj_mul_self (μ : Fin 4) : qubitProj μ * qubitProj μ = qubitProj μ := by
  rw [qubitProj_eq_rankOneMatrix]
  exact (rankOneMatrix_pure_state (isNormalizedState_qubitProjVec μ)).2.2.1
@[simp] lemma qubitProj_trace (μ : Fin 4) : (qubitProj μ).trace = 1 := by
  rw [qubitProj_eq_rankOneMatrix]
  exact (rankOneMatrix_pure_state (isNormalizedState_qubitProjVec μ)).2.2.2

/-- The tomographic set $\{P_1, P_2, P_3, P_4\}$ is not orthogonal:
$\langle P_1 | P_3 \rangle = 1 / 2 \ne 0$. -/
lemma hsInner_qubitProj_zero_two : hsInner (qubitProj 0) (qubitProj 2) = 1 / 2 := by
  rw [hsInner_apply]; simp [Fin.sum_univ_two]
lemma hsInner_qubitProj_zero_two_ne_zero : hsInner (qubitProj 0) (qubitProj 2) ≠ 0 := by
  rw [hsInner_qubitProj_zero_two]; norm_num

/-- Explicit biorthogonal dual basis $\{Q_1, Q_2, Q_3, Q_4\}$ to $\{P_1, P_2, P_3, P_4\}$. -/
def qubitDual : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ![![1, (-1 + Complex.I) / 2], ![(-1 - Complex.I) / 2, 0]]
  | 1 => ![![0, (-1 + Complex.I) / 2], ![(-1 - Complex.I) / 2, 1]]
  | 2 => ![![0, 1], ![1, 0]]
  | 3 => ![![0, -Complex.I], ![Complex.I, 0]]

lemma qubitDual_isHermitian (ν : Fin 4) : (qubitDual ν).IsHermitian := by
  fin_cases ν <;> ext i j <;> rw [Matrix.conjTranspose_apply] <;>
    fin_cases i <;> fin_cases j <;> simp [qubitDual, sub_eq_add_neg]

/-- Biorthogonality relation $\langle P_\mu | Q_\nu \rangle = \delta_{\mu\nu}$. -/
lemma hsInner_qubitProj_qubitDual (μ ν : Fin 4) :
    hsInner (qubitProj μ) (qubitDual ν) = if μ = ν then 1 else 0 := by
  have hA : (2⁻¹ : ℂ) + 2⁻¹ * ((-1 + Complex.I) / 2) +
      2⁻¹ * ((-1 - Complex.I) / 2) = 0 := by ring
  have hB : (2⁻¹ : ℂ) * ((-1 + Complex.I) / 2) +
      (2⁻¹ * ((-1 - Complex.I) / 2) + 2⁻¹) = 0 := by ring
  have hC : (2⁻¹ : ℂ) + Complex.I / 2 * ((-1 + Complex.I) / 2) +
      -Complex.I / 2 * ((-1 - Complex.I) / 2) = 0 := by ring_nf; simp [Complex.I_sq]
  have hD : Complex.I / 2 * ((-1 + Complex.I) / 2) +
      (-Complex.I / 2 * ((-1 - Complex.I) / 2) + 2⁻¹) = 0 := by ring_nf; simp [Complex.I_sq]
  have hE : -(Complex.I / 2 * Complex.I) + -Complex.I / 2 * Complex.I = 1 := by
    ring_nf; simp [Complex.I_sq]
  have hF : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  have hG : Complex.I / 2 + -Complex.I / 2 = 0 := by ring
  rw [hsInner_apply]
  fin_cases μ <;> fin_cases ν <;>
    simp [qubitDual, Fin.sum_univ_two, RCLike.star_def, map_ofNat,
      hA, hB, hC, hD, hE, hF, hG]

/-- Dual-frame identity $\sum_{\mu=1}^4 \langle P_\mu | X \rangle Q_\mu = X$ on
$M_2(\mathbb{C})$. -/
lemma qubitProj_dual_frame (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ μ : Fin 4, hsInner (qubitProj μ) X • qubitDual μ = X := by
  have h0 : hsInner (qubitProj 0) X = X 0 0 := by
    rw [hsInner_apply]; simp [Fin.sum_univ_two]
  have h1 : hsInner (qubitProj 1) X = X 1 1 := by
    rw [hsInner_apply]; simp [Fin.sum_univ_two]
  have h2 : hsInner (qubitProj 2) X = (X 0 0 + X 0 1 + X 1 0 + X 1 1) / 2 := by
    rw [hsInner_apply]; simp [Fin.sum_univ_two, RCLike.star_def, map_ofNat]; ring
  have h3 : hsInner (qubitProj 3) X =
      (X 0 0 + Complex.I * X 0 1 - Complex.I * X 1 0 + X 1 1) / 2 := by
    rw [hsInner_apply]; simp [Fin.sum_univ_two, RCLike.star_def, map_ofNat]; ring
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [qubitDual, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  · ring
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf; rw [Complex.I_sq]; ring
  · ring

/-- Explicit qubit state reconstruction from the non-orthogonal tomographic projectors
$\{P_1, P_2, P_3, P_4\}$: $\rho = \sum_{\mu=1}^4 \mathrm{Tr}(P_\mu \rho) Q_\mu$. -/
theorem qubitProj_reconstruction (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    ρ = ∑ μ : Fin 4, (qubitProj μ * ρ).trace • qubitDual μ :=
  quorum_reconstruction_of_dual_frame qubitProj qubitDual qubitProj_isHermitian
    qubitProj_dual_frame ρ

/-- The standard matrix-unit orthonormal basis $\{W_1, W_2, W_3, W_4\}$ of $M_2(\mathbb{C})$. -/
def qubitOrthoBasis : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ![![1, 0], ![0, 0]]
  | 1 => ![![0, 0], ![0, 1]]
  | 2 => ![![0, 1], ![0, 0]]
  | 3 => ![![0, 0], ![1, 0]]

/-- Orthonormality of $\{W_1, W_2, W_3, W_4\}$ with respect to the Hilbert–Schmidt inner product:
$\langle W_\mu | W_\nu \rangle = \delta_{\mu\nu}$. -/
lemma hsInner_qubitOrthoBasis (μ ν : Fin 4) :
    hsInner (qubitOrthoBasis μ) (qubitOrthoBasis ν) = if μ = ν then 1 else 0 := by
  rw [hsInner_apply]
  fin_cases μ <;> fin_cases ν <;> simp [qubitOrthoBasis, Fin.sum_univ_two]

/-- Orthonormal basis expansion $A = \sum_{\mu=1}^4 \langle W_\mu | A \rangle W_\mu$ on
$M_2(\mathbb{C})$. -/
lemma qubitOrthoBasis_reconstruction (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A = ∑ μ : Fin 4, hsInner (qubitOrthoBasis μ) A • qubitOrthoBasis μ := by
  rw [Fin.sum_univ_four]
  simp_rw [hsInner_apply]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [qubitOrthoBasis]

lemma qubitOrthoBasis_zero_eq : qubitOrthoBasis 0 = qubitProj 0 := by rfl
lemma qubitOrthoBasis_one_eq : qubitOrthoBasis 1 = qubitProj 1 := by rfl

lemma qubitOrthoBasis_two_eq :
    qubitOrthoBasis 2 =
      -((1 + Complex.I) / 2) • qubitProj 0 - ((1 + Complex.I) / 2) • qubitProj 1 +
        qubitProj 2 + Complex.I • qubitProj 3 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [qubitOrthoBasis, qubitProj, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · ring
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf; rw [Complex.I_sq]; ring
  · ring

lemma qubitOrthoBasis_three_eq :
    qubitOrthoBasis 3 =
      -((1 - Complex.I) / 2) • qubitProj 0 - ((1 - Complex.I) / 2) • qubitProj 1 +
        qubitProj 2 - Complex.I • qubitProj 3 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [qubitOrthoBasis, qubitProj, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · ring
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf; rw [Complex.I_sq]; ring
  · ring

lemma qubitOrthoBasis_mem_span_qubitProj (μ : Fin 4) :
    qubitOrthoBasis μ ∈ Submodule.span ℂ (Set.range qubitProj) := by
  have hmem : ∀ ν : Fin 4, qubitProj ν ∈ Submodule.span ℂ (Set.range qubitProj) :=
    fun ν ↦ Submodule.subset_span ⟨ν, rfl⟩
  fin_cases μ <;> dsimp
  · rw [qubitOrthoBasis_zero_eq]; exact hmem 0
  · rw [qubitOrthoBasis_one_eq]; exact hmem 1
  · rw [qubitOrthoBasis_two_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (hmem 0))
      (Submodule.smul_mem _ _ (hmem 1))) (hmem 2)) (Submodule.smul_mem _ _ (hmem 3))
  · rw [qubitOrthoBasis_three_eq]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (hmem 0))
      (Submodule.smul_mem _ _ (hmem 1))) (hmem 2)) (Submodule.smul_mem _ _ (hmem 3))

/-- The four tomographic projectors $\{P_1, P_2, P_3, P_4\}$ span $M_2(\mathbb{C})$. -/
theorem span_qubitProj_eq_top : Submodule.span ℂ (Set.range qubitProj) = ⊤ := by
  rw [eq_top_iff]; intro A _; rw [qubitOrthoBasis_reconstruction A]
  exact Submodule.sum_mem _ fun μ _ ↦ Submodule.smul_mem _ _ (qubitOrthoBasis_mem_span_qubitProj μ)

/-- The four tomographic projectors $\{P_1, P_2, P_3, P_4\}$ are $\mathbb{C}$-linearly independent.
-/
theorem linearIndependent_qubitProj : LinearIndependent ℂ qubitProj := by
  rw [Fintype.linearIndependent_iff]
  intro c hc μ
  have entry : ∀ i j : Fin 2, (c 0 • qubitProj 0 + c 1 • qubitProj 1 +
      c 2 • qubitProj 2 + c 3 • qubitProj 3) i j = 0 := fun i j ↦ by
    rw [← Fin.sum_univ_four (fun μ ↦ c μ • qubitProj μ)]
    exact congrFun (congrFun hc i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at entry
  have h01 : (1 / 2 : ℂ) * c 2 - (Complex.I / 2) * c 3 = 0 := by
    have h := entry 0 1; simp at h; linear_combination h
  have h10 : (1 / 2 : ℂ) * c 2 + (Complex.I / 2) * c 3 = 0 := by
    have h := entry 1 0; simp at h; linear_combination h
  have hc2 : c 2 = 0 := by linear_combination h01 + h10
  have hc3 : c 3 = 0 :=
    mul_eq_zero.mp (by linear_combination h10 - h01 : Complex.I * c 3 = 0) |>.resolve_left
      Complex.I_ne_zero
  have hc0 : c 0 = 0 := by
    have h := entry 0 0; simp at h
    linear_combination h - (1 / 2 : ℂ) * hc2 - (1 / 2 : ℂ) * hc3
  have hc1 : c 1 = 0 := by
    have h := entry 1 1; simp at h
    linear_combination h - (1 / 2 : ℂ) * hc2 - (1 / 2 : ℂ) * hc3
  fin_cases μ <;> assumption

end QubitPauliAndTomographicBasis

attribute [nolint defsWithUnderscore] hsInner hsNormSq hsToEuclidean pauliVec qubitDual
  qubitOrthoBasis qubitProj qubitProjVec rankOneMatrix sigma1 sigma2 sigma3

end Papers.arxiv_2205_00170
