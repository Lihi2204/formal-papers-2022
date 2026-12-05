module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Lal Bera, Manabendra Nath Bera,
   "Quantum Bayes' Rule Affirms Consistency in Measurement Inferences in Quantum Mechanics",
   arXiv:2207.08623 (v1), https://arxiv.org/abs/2207.08623. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Classical Causal Relations, Pure States, Tensor Vectors, and Qubit Bases (`arXiv:2207.08623v1`)

This module formalizes Section 1 and the state-vector and density-operator foundations of Mohit Lal
Bera and Manabendra Nath Bera, *Quantum Bayes' Rule Affirms Consistency in Measurement Inferences
in Quantum Mechanics* (`arXiv:2207.08623v1`), proved under standard Lean axioms:

1. Classical Bayes' retrodiction rule $P(a|b) = P(b|a)\,P(a) / P(b)$ and the classical causal
   relation (CCR) predicates for deterministic prediction and inference.
2. Rank-1 ket-bra outer products, pure-state density operators (`pureProj` bridged to canonical
   `Matrix.IsDensityMatrix`), bipartite vector tensor products (`vecTensor`), quantum transition
   amplitudes (`innerAmp`), Born probabilities (`bornProb`), standard single-qubit computational
   and Hadamard basis kets (`ket0`, `ket1`, `ketPlus`, `ketMinus`), Pauli-$X$ via `TauCeti.pauli`,
   and general orthonormal basis completeness (`IsOrthonormalBasis`).

## Main declarations

* `Papers.arxiv_2207_08623.classicalBayesRetrodiction`,
  `Papers.arxiv_2207_08623.IsClassicalDeterministicPrediction`,
  `Papers.arxiv_2207_08623.IsClassicalDeterministicInference`: classical Bayes' rule and CCR.
* `Papers.arxiv_2207_08623.ketBra`, `Papers.arxiv_2207_08623.pureProj`,
  `Papers.arxiv_2207_08623.isDensityMatrix_pureProj`, `Papers.arxiv_2207_08623.vecTensor`,
  `Papers.arxiv_2207_08623.innerAmp`, `Papers.arxiv_2207_08623.bornProb`,
  `Papers.arxiv_2207_08623.IsOrthonormalBasis`: rank-1 operators, pure density matrices, tensor
  states, Born probabilities, and orthonormal basis resolutions of the identity.
* `Papers.arxiv_2207_08623.ket0`, `Papers.arxiv_2207_08623.ket1`,
  `Papers.arxiv_2207_08623.ketPlus`, `Papers.arxiv_2207_08623.ketMinus`,
  `Papers.arxiv_2207_08623.pauliX`: single-qubit kets and bit-flip Pauli matrix.

## Source correspondence

* `QuantumBayesTheorem_arXiv_V24.tex`, Section 1, unnumbered display (line 129):
  `classicalBayesRetrodiction`, `IsClassicalDeterministicPrediction`,
  `IsClassicalDeterministicInference`.
* `QuantumBayesTheorem_arXiv_V24.tex`, Sections 2–5, pure-state projectors, tensor states, Born
  probabilities, and qubit bases: `ketBra`, `pureProj`, `vecTensor`, `innerAmp`, `bornProb`,
  `IsOrthonormalBasis`, `ket0`, `ket1`, `ketPlus`, `ketMinus`, `pauliX`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker

namespace Papers.arxiv_2207_08623

/-! ### Section 1: Classical Bayes' Rule and Classical Causal Relation (CCR) -/

/-- Classical Bayesian retrodiction probability $P(a|b) = P(b|a)\,P(a) / P(b)$ giving the
retrodicted conditional probability of cause $a$ given observed effect $b$. -/
noncomputable def classicalBayesRetrodiction (pBA pA pB : ℝ) : ℝ :=
  pBA * pA / pB

lemma classicalBayesRetrodiction_def :
    classicalBayesRetrodiction = fun pBA pA pB ↦ pBA * pA / pB := by rfl

@[simp, grind =]
lemma classicalBayesRetrodiction_apply (pBA pA pB : ℝ) :
    classicalBayesRetrodiction pBA pA pB = pBA * pA / pB := by rfl

/-- Multiplying the classical Bayes retrodiction $P(a|b)$ by a nonzero effect probability $P(b)$
recovers the joint probability $P(b|a)\,P(a)$. -/
lemma classicalBayesRetrodiction_mul_denom {pBA pA pB : ℝ} (hpB : pB ≠ 0) :
    classicalBayesRetrodiction pBA pA pB * pB = pBA * pA :=
  div_mul_cancel₀ (pBA * pA) hpB

/-- Under the classical causal relation (CCR), a cause $a$ deterministically predicts an effect $b$
when the forward conditional probability satisfies $P(b|a) = 1$. -/
def IsClassicalDeterministicPrediction (pBA : ℝ) : Prop :=
  pBA = 1

lemma isClassicalDeterministicPrediction_def (pBA : ℝ) :
    IsClassicalDeterministicPrediction pBA ↔ pBA = 1 := by rfl

@[simp, grind =]
lemma isClassicalDeterministicPrediction_iff (pBA : ℝ) :
    IsClassicalDeterministicPrediction pBA ↔ pBA = 1 := by rfl

/-- Under the classical causal relation (CCR), an observed effect $b$ with $P(b) > 0$
deterministically infers a cause $a$ when the Bayesian retrodicted probability satisfies
$P(a|b) = 1$. -/
def IsClassicalDeterministicInference (pBA pA pB : ℝ) : Prop :=
  0 < pB ∧ classicalBayesRetrodiction pBA pA pB = 1

lemma isClassicalDeterministicInference_def (pBA pA pB : ℝ) :
    IsClassicalDeterministicInference pBA pA pB ↔
      0 < pB ∧ classicalBayesRetrodiction pBA pA pB = 1 := by rfl

@[simp, grind =]
lemma isClassicalDeterministicInference_iff (pBA pA pB : ℝ) :
    IsClassicalDeterministicInference pBA pA pB ↔
      0 < pB ∧ classicalBayesRetrodiction pBA pA pB = 1 := by rfl

/-- For an observed effect with $P(b) > 0$, classical deterministic inference $P(a|b) = 1$ holds if
and only if $P(b|a)\,P(a) = P(b)$. -/
lemma isClassicalDeterministicInference_iff_mul_eq {pBA pA pB : ℝ} (hpB : 0 < pB) :
    IsClassicalDeterministicInference pBA pA pB ↔ pBA * pA = pB := by
  rw [isClassicalDeterministicInference_iff, classicalBayesRetrodiction_apply,
    and_iff_right hpB, div_eq_iff hpB.ne', one_mul]

/-! ### Rank-1 Ket-Bra Operators, Pure Density Matrices, Tensor Vectors, and Born Rule -/

/-- The rank-1 ket-bra outer product $|u\rangle\langle v|$ of two complex state vectors
$u : m \to \mathbb{C}$ and $v : n \to \mathbb{C}$, with $(i, j)$-entry $u_i \overline{v_j}$. -/
def ketBra {m n : Type*} (u : m → ℂ) (v : n → ℂ) : Matrix m n ℂ :=
  Matrix.vecMulVec u (star v)

lemma ketBra_def {m n : Type*} (u : m → ℂ) (v : n → ℂ) :
    ketBra u v = Matrix.vecMulVec u (star v) := by rfl

@[simp, grind =]
lemma ketBra_apply {m n : Type*} (u : m → ℂ) (v : n → ℂ) (i : m) (j : n) :
    ketBra u v i j = u i * star (v j) := by rfl

@[simp, grind =]
lemma ketBra_conjTranspose {m n : Type*} (u : m → ℂ) (v : n → ℂ) :
    (ketBra u v)ᴴ = ketBra v u := by
  ext i j; simp [mul_comm]

/-- The ket-bra outer product of two computational basis vectors $|i\rangle$ and $|j\rangle$ is the
matrix unit `Matrix.single i j 1`. -/
lemma ketBra_single_single {m n : Type*} [DecidableEq m] [DecidableEq n] (i : m) (j : n) :
    ketBra (Pi.single i 1) (Pi.single j 1) = Matrix.single i j 1 := by
  ext a b
  simp only [ketBra_apply, Matrix.single_apply, Pi.single_apply]
  rcases eq_or_ne a i with rfl | ha <;> rcases eq_or_ne b j with rfl | hb
  · simp
  · simp [hb, Ne.symm hb]
  · simp [ha, Ne.symm ha]
  · simp [ha, Ne.symm ha]

@[simp, grind =]
lemma trace_ketBra {n : Type*} [Fintype n] (u v : n → ℂ) :
    (ketBra u v).trace = star v ⬝ᵥ u := by
  simp [Matrix.trace, dotProduct, mul_comm]

/-- Left multiplication of a ket-bra operator by a matrix:
$A |u\rangle\langle v| = |Au\rangle\langle v|$. -/
lemma mul_ketBra {l m n : Type*} [Fintype m] (A : Matrix l m ℂ) (u : m → ℂ) (v : n → ℂ) :
    A * ketBra u v = ketBra (A *ᵥ u) v := by
  ext i j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- Right multiplication of a ket-bra operator by a matrix:
$|u\rangle\langle v| B = |u\rangle\langle B^\dagger v|$. -/
lemma ketBra_mul {l m n : Type*} [Fintype m] (u : l → ℂ) (v : m → ℂ) (B : Matrix m n ℂ) :
    ketBra u v * B = ketBra u (Bᴴ *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, Matrix.mulVec, dotProduct, conjTranspose_apply,
    star_sum, star_mul', star_star, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Composition of two rank-1 ket-bra operators:
$|u\rangle\langle v| \cdot |w\rangle\langle x| = \langle v | w \rangle\,|u\rangle\langle x|$. -/
lemma ketBra_mul_ketBra {m n k : Type*} [Fintype n]
    (u : m → ℂ) (v w : n → ℂ) (x : k → ℂ) :
    ketBra u v * ketBra w x = (star v ⬝ᵥ w) • ketBra u x := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, Matrix.smul_apply, dotProduct, Pi.star_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Action of a ket-bra operator $|u\rangle\langle v|$ on a vector $w$:
$(|u\rangle\langle v|) w = \langle v | w \rangle\,|u\rangle$. -/
lemma ketBra_mulVec {m n : Type*} [Fintype n] (u : m → ℂ) (v w : n → ℂ) :
    ketBra u v *ᵥ w = (star v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, ketBra_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The rank-1 pure-state density operator (projector) $|\psi\rangle\langle\psi|$ associated with a
state vector $\psi : n \to \mathbb{C}$. -/
def pureProj {n : Type*} (ψ : n → ℂ) : Matrix n n ℂ :=
  ketBra ψ ψ

lemma pureProj_def {n : Type*} (ψ : n → ℂ) :
    pureProj ψ = ketBra ψ ψ := by rfl

@[simp, grind =]
lemma pureProj_apply {n : Type*} (ψ : n → ℂ) (i j : n) :
    pureProj ψ i j = ψ i * star (ψ j) := by rfl

@[simp, grind =]
lemma pureProj_conjTranspose {n : Type*} (ψ : n → ℂ) :
    (pureProj ψ)ᴴ = pureProj ψ :=
  ketBra_conjTranspose ψ ψ

/-- A pure-state projector $|\psi\rangle\langle\psi|$ is Hermitian. -/
lemma isHermitian_pureProj {n : Type*} (ψ : n → ℂ) :
    (pureProj ψ).IsHermitian :=
  pureProj_conjTranspose ψ

/-- A pure-state projector $|\psi\rangle\langle\psi|$ is positive semidefinite. -/
lemma posSemidef_pureProj {n : Type*} [Finite n] (ψ : n → ℂ) :
    (pureProj ψ).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star ψ

@[simp, grind =]
lemma trace_pureProj {n : Type*} [Fintype n] (ψ : n → ℂ) :
    (pureProj ψ).trace = star ψ ⬝ᵥ ψ :=
  trace_ketBra ψ ψ

/-- A pure-state operator $|\psi\rangle\langle\psi|$ is a canonical `Matrix.IsDensityMatrix` if and
only if $|\psi\rangle$ is normalized ($\langle\psi|\psi\rangle = 1$). -/
@[simp, grind =]
lemma isDensityMatrix_pureProj_iff {n : Type*} [Fintype n] {ψ : n → ℂ} :
    (pureProj ψ).IsDensityMatrix ↔ star ψ ⬝ᵥ ψ = 1 := by
  rw [Matrix.isDensityMatrix_iff, trace_pureProj, and_iff_right (posSemidef_pureProj ψ)]

/-- For a unit state vector $\langle\psi|\psi\rangle = 1$, $|\psi\rangle\langle\psi|$ is a
canonical `Matrix.IsDensityMatrix`. -/
lemma isDensityMatrix_pureProj {n : Type*} [Fintype n] {ψ : n → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    (pureProj ψ).IsDensityMatrix :=
  isDensityMatrix_pureProj_iff.mpr hψ

/-- The pure-state projector onto a computational basis vector $|i\rangle$ is the diagonal matrix
unit `Matrix.single i i 1`. -/
lemma pureProj_single {n : Type*} [DecidableEq n] (i : n) :
    pureProj (Pi.single i 1) = Matrix.single i i 1 :=
  ketBra_single_single i i

/-- For a unit vector $\langle\psi|\psi\rangle = 1$, the pure-state operator
$|\psi\rangle\langle\psi|$ is idempotent. -/
lemma pureProj_idempotent {n : Type*} [Fintype n] {ψ : n → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    pureProj ψ * pureProj ψ = pureProj ψ := by
  rw [pureProj_def, ketBra_mul_ketBra, hψ, one_smul]

/-- Two pure-state projectors differ whenever one state vector has a nonzero coordinate where the
other state vector vanishes. -/
lemma pureProj_ne_of_apply_eq_zero {n : Type*} {u v : n → ℂ} {i : n}
    (hu : u i ≠ 0) (hv : v i = 0) :
    pureProj u ≠ pureProj v := by
  intro h
  have hii := congrFun (congrFun h i) i
  rw [pureProj_apply, pureProj_apply, hv, zero_mul, mul_eq_zero, star_eq_zero] at hii
  exact hii.elim hu hu

/-- Two pure-state projectors $|u\rangle\langle u|$ and $|v\rangle\langle v|$ with unit vector
$|u\rangle$ coincide if and only if $|u\rangle = c|v\rangle$ for a unit-modulus phase
$c \in \mathbb{C}$ with $|c|^2 = 1$. -/
theorem pureProj_eq_pureProj_iff {n : Type*} [Fintype n] {u : n → ℂ} (v : n → ℂ)
    (hu : star u ⬝ᵥ u = 1) :
    pureProj u = pureProj v ↔ ∃ c : ℂ, star c * c = 1 ∧ u = c • v := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, huv⟩ ↦ ?_⟩
  · refine ⟨star v ⬝ᵥ u, ?_, ?_⟩
    · have htr : (pureProj u * pureProj v).trace = 1 := by
        rw [← h, pureProj_idempotent hu, trace_pureProj, hu]
      rw [pureProj_def, pureProj_def, ketBra_mul_ketBra, trace_smul, trace_ketBra,
        smul_eq_mul] at htr
      have hstar : star (star v ⬝ᵥ u) = star u ⬝ᵥ v := by
        simp [dotProduct, mul_comm]
      rw [hstar]
      exact htr
    · have hvec := congrArg (fun M ↦ M *ᵥ u) h
      rw [pureProj_def, pureProj_def, ketBra_mulVec, ketBra_mulVec, hu, one_smul] at hvec
      exact hvec
  · ext i j
    rw [huv]
    simp only [pureProj_apply, Pi.smul_apply, smul_eq_mul, star_mul']
    calc
      c * v i * (star c * star (v j)) = (star c * c) * (v i * star (v j)) := by ring
      _ = v i * star (v j) := by rw [hc, one_mul]

/-- Conjugate transposition distributes over the Kronecker product:
$(A \otimes_k B)^\dagger = A^\dagger \otimes_k B^\dagger$. -/
lemma kronecker_conjTranspose {m n p q : Type*} (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [kroneckerMap_apply, star_mul']

/-- The tensor product $|u\rangle|v\rangle = |u\rangle \otimes |v\rangle$ of two state vectors
$u : m \to \mathbb{C}$ and $v : n \to \mathbb{C}$, indexed by the product type $m \times n$. -/
def vecTensor {m n : Type*} (u : m → ℂ) (v : n → ℂ) : m × n → ℂ :=
  fun p ↦ u p.1 * v p.2

lemma vecTensor_def {m n : Type*} (u : m → ℂ) (v : n → ℂ) :
    vecTensor u v = fun p ↦ u p.1 * v p.2 := by rfl

@[simp, grind =]
lemma vecTensor_apply {m n : Type*} (u : m → ℂ) (v : n → ℂ) (p : m × n) :
    vecTensor u v p = u p.1 * v p.2 := by rfl

lemma vecTensor_add_left {m n : Type*} (u₁ u₂ : m → ℂ) (v : n → ℂ) :
    vecTensor (u₁ + u₂) v = vecTensor u₁ v + vecTensor u₂ v := by
  ext p; simp [add_mul]

lemma vecTensor_add_right {m n : Type*} (u : m → ℂ) (v₁ v₂ : n → ℂ) :
    vecTensor u (v₁ + v₂) = vecTensor u v₁ + vecTensor u v₂ := by
  ext p; simp [mul_add]

lemma vecTensor_sub_left {m n : Type*} (u₁ u₂ : m → ℂ) (v : n → ℂ) :
    vecTensor (u₁ - u₂) v = vecTensor u₁ v - vecTensor u₂ v := by
  ext p; simp [sub_mul]

lemma vecTensor_sub_right {m n : Type*} (u : m → ℂ) (v₁ v₂ : n → ℂ) :
    vecTensor u (v₁ - v₂) = vecTensor u v₁ - vecTensor u v₂ := by
  ext p; simp [mul_sub]

lemma vecTensor_smul_left {m n : Type*} (c : ℂ) (u : m → ℂ) (v : n → ℂ) :
    vecTensor (c • u) v = c • vecTensor u v := by
  ext p; simp [mul_assoc]

lemma vecTensor_smul_right {m n : Type*} (c : ℂ) (u : m → ℂ) (v : n → ℂ) :
    vecTensor u (c • v) = c • vecTensor u v := by
  ext p; simp [mul_left_comm]

/-- The tensor product of two computational basis vectors $|i\rangle$ and $|j\rangle$ is the
product computational basis vector $|(i, j)\rangle$. -/
lemma vecTensor_single_single {m n : Type*} [DecidableEq m] [DecidableEq n] (i : m) (j : n) :
    vecTensor (Pi.single i 1) (Pi.single j 1) = Pi.single (i, j) 1 := by
  ext ⟨a, b⟩
  by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ha, hb, Prod.ext_iff]

/-- Action of a Kronecker product matrix $A \otimes_k B$ on a tensor-product vector
$|u\rangle|v\rangle$: $(A \otimes_k B)(|u\rangle|v\rangle) = |Au\rangle|Bv\rangle$. -/
lemma kroneckerMap_mulVec_vecTensor {m m' n n' : Type*} [Fintype m] [Fintype n]
    (A : Matrix m' m ℂ) (B : Matrix n' n ℂ) (u : m → ℂ) (v : n → ℂ) :
    (A ⊗ₖ B) *ᵥ vecTensor u v = vecTensor (A *ᵥ u) (B *ᵥ v) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, vecTensor_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- The pure-state projector of a tensor-product vector factors as the Kronecker product of the
subsystem pure-state projectors:
$|u\rangle|v\rangle\langle u|\langle v| = |u\rangle\langle u| \otimes_k |v\rangle\langle v|$. -/
lemma pureProj_vecTensor {m n : Type*} (u : m → ℂ) (v : n → ℂ) :
    pureProj (vecTensor u v) = pureProj u ⊗ₖ pureProj v := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [pureProj_apply, vecTensor_apply, kroneckerMap_apply, star_mul']
  ring

/-- Tracing out the second subsystem of a product pure state $|u\rangle|v\rangle$ with normalized
$|v\rangle$ yields $|u\rangle\langle u|$. -/
lemma partialTraceRight_pureProj_vecTensor {m n : Type*} [Fintype n]
    {u : m → ℂ} {v : n → ℂ} (hv : star v ⬝ᵥ v = 1) :
    Matrix.partialTraceRight (pureProj (vecTensor u v)) = pureProj u := by
  rw [pureProj_vecTensor, partialTraceRight_kronecker, trace_pureProj, hv, one_smul]

/-- Tracing out the first subsystem of a product pure state $|u\rangle|v\rangle$ with normalized
$|u\rangle$ yields $|v\rangle\langle v|$. -/
lemma partialTraceLeft_pureProj_vecTensor {m n : Type*} [Fintype m]
    {u : m → ℂ} {v : n → ℂ} (hu : star u ⬝ᵥ u = 1) :
    Matrix.partialTraceLeft (pureProj (vecTensor u v)) = pureProj v := by
  rw [pureProj_vecTensor, partialTraceLeft_kronecker, trace_pureProj, hu, one_smul]

/-- The quantum inner-product transition amplitude $\langle\phi|\psi\rangle =
\sum_i \overline{\phi_i}\,\psi_i$ between state vectors $\phi, \psi : n \to \mathbb{C}$. -/
def innerAmp {n : Type*} [Fintype n] (φ ψ : n → ℂ) : ℂ :=
  star φ ⬝ᵥ ψ

lemma innerAmp_def {n : Type*} [Fintype n] (φ ψ : n → ℂ) :
    innerAmp φ ψ = star φ ⬝ᵥ ψ := by rfl

@[grind =]
lemma innerAmp_apply {n : Type*} [Fintype n] (φ ψ : n → ℂ) :
    innerAmp φ ψ = star φ ⬝ᵥ ψ := by rfl

/-- The inner-product amplitude of two tensor-product vectors factors as the product of the
subsystem inner-product amplitudes. -/
lemma innerAmp_vecTensor {m n : Type*} [Fintype m] [Fintype n]
    (u₁ u₂ : m → ℂ) (v₁ v₂ : n → ℂ) :
    innerAmp (vecTensor u₁ v₁) (vecTensor u₂ v₂) = innerAmp u₁ u₂ * innerAmp v₁ v₂ := by
  simp only [innerAmp_apply, dotProduct, Fintype.sum_prod_type, Pi.star_apply, vecTensor_apply,
    star_mul', Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The Born transition probability $|\langle\phi|\psi\rangle|^2$ of observing pure state
$|\phi\rangle$ in state $|\psi\rangle$. -/
def bornProb {n : Type*} [Fintype n] (φ ψ : n → ℂ) : ℝ :=
  Complex.normSq (innerAmp φ ψ)

lemma bornProb_def {n : Type*} [Fintype n] (φ ψ : n → ℂ) :
    bornProb φ ψ = Complex.normSq (innerAmp φ ψ) := by rfl

@[grind =]
lemma bornProb_apply {n : Type*} [Fintype n] (φ ψ : n → ℂ) :
    bornProb φ ψ = Complex.normSq (innerAmp φ ψ) := by rfl

/-- Born probabilities are always nonnegative. -/
lemma bornProb_nonneg {n : Type*} [Fintype n] (φ ψ : n → ℂ) :
    0 ≤ bornProb φ ψ :=
  Complex.normSq_nonneg (innerAmp φ ψ)

@[simp, grind =]
lemma bornProb_eq_zero_iff {n : Type*} [Fintype n] (φ ψ : n → ℂ) :
    bornProb φ ψ = 0 ↔ innerAmp φ ψ = 0 :=
  Complex.normSq_eq_zero

/-- The Born probability $|\langle\phi|\psi\rangle|^2$ equals the real part of
$\mathrm{Tr}[|\phi\rangle\langle\phi|\,|\psi\rangle\langle\psi|]$. -/
lemma bornProb_eq_re_trace_pureProj_mul {n : Type*} [Fintype n] (φ ψ : n → ℂ) :
    bornProb φ ψ = (pureProj φ * pureProj ψ).trace.re := by
  rw [pureProj_def, pureProj_def, ketBra_mul_ketBra, trace_smul, trace_ketBra, smul_eq_mul]
  have hstar : star ψ ⬝ᵥ φ = (starRingEnd ℂ) (innerAmp φ ψ) := by
    simp [innerAmp_apply, dotProduct, mul_comm]
  rw [hstar, ← innerAmp_def, Complex.mul_conj, Complex.ofReal_re]
  rfl

/-- The Born probability between tensor-product states factors as the product of the subsystem Born
probabilities. -/
lemma bornProb_vecTensor {m n : Type*} [Fintype m] [Fintype n]
    (u₁ u₂ : m → ℂ) (v₁ v₂ : n → ℂ) :
    bornProb (vecTensor u₁ v₁) (vecTensor u₂ v₂) = bornProb u₁ u₂ * bornProb v₁ v₂ := by
  rw [bornProb_apply, innerAmp_vecTensor, Complex.normSq_mul, ← bornProb_apply, ← bornProb_apply]

/-- A family of state vectors $\{|b_m\rangle\}_{m \in \iota}$ in $S \to \mathbb{C}$ is a complete
orthonormal basis when $\langle b_m | b_n \rangle = \delta_{m,n}$ and
$\sum_m |b_m\rangle\langle b_m| = I_S$. -/
def IsOrthonormalBasis {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    (b : ι → S → ℂ) : Prop :=
  (∀ m n, star (b m) ⬝ᵥ b n = if m = n then 1 else 0) ∧
    ∑ m : ι, ketBra (b m) (b m) = 1

lemma isOrthonormalBasis_def {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] [DecidableEq S] (b : ι → S → ℂ) :
    IsOrthonormalBasis b ↔
      (∀ m n, star (b m) ⬝ᵥ b n = if m = n then 1 else 0) ∧
        ∑ m : ι, ketBra (b m) (b m) = 1 := by rfl

@[simp, grind =]
lemma isOrthonormalBasis_iff {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] [DecidableEq S] (b : ι → S → ℂ) :
    IsOrthonormalBasis b ↔
      (∀ m n, star (b m) ⬝ᵥ b n = if m = n then 1 else 0) ∧
        ∑ m : ι, ketBra (b m) (b m) = 1 := by rfl

/-- The standard computational basis $\{|m\rangle\}_{m \in S}$ is a complete orthonormal basis of
$S \to \mathbb{C}$. -/
lemma isOrthonormalBasis_single (S : Type*) [Fintype S] [DecidableEq S] :
    IsOrthonormalBasis (fun m : S ↦ Pi.single m (1 : ℂ)) := by
  refine ⟨fun m n ↦ ?_, ?_⟩
  · simp only [dotProduct, Pi.star_apply, Pi.single_apply, apply_ite star, star_one, star_zero]
    rw [Finset.sum_eq_single m]
    · by_cases hmn : m = n <;> simp [hmn]
    · intro k _ hk; simp [hk]
    · simp
  · ext i j
    simp only [Matrix.sum_apply, ketBra_single_single, Matrix.single_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij]
    · intro m _ hm; simp [hm]
    · simp

/-- Expanding any vector $|\psi\rangle$ in a complete orthonormal basis $\{|b_m\rangle\}$:
$|\psi\rangle = \sum_m \langle b_m | \psi \rangle\,|b_m\rangle$. -/
lemma eq_sum_innerAmp_smul_of_isOrthonormalBasis {ι S : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    {b : ι → S → ℂ} (hb : IsOrthonormalBasis b) (ψ : S → ℂ) :
    ψ = ∑ m : ι, innerAmp (b m) ψ • b m := by
  have h1 : (∑ m : ι, ketBra (b m) (b m)) *ᵥ ψ = ψ := by rw [hb.2, Matrix.one_mulVec]
  refine h1.symm.trans ?_
  ext s
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, ketBra_apply, Finset.sum_apply,
    Pi.smul_apply, innerAmp_def, Pi.star_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Every canonical Mathlib `OrthonormalBasis` of `EuclideanSpace ℂ S` induces a complete
orthonormal coordinate basis satisfying `IsOrthonormalBasis`. -/
theorem isOrthonormalBasis_of_orthonormalBasis {ι S : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    (B : OrthonormalBasis ι ℂ (EuclideanSpace ℂ S)) :
    IsOrthonormalBasis (fun m ↦ (B m).ofLp) := by
  have hinner (x y : EuclideanSpace ℂ S) : inner ℂ x y = star x.ofLp ⬝ᵥ y.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  refine ⟨fun m n ↦ ?_, ?_⟩
  · rw [← hinner]
    exact B.inner_eq_ite m n
  · ext i j
    have hsum := congrArg (fun v : EuclideanSpace ℂ S ↦ v.ofLp i)
      (B.sum_repr' (WithLp.toLp 2 (Pi.single j (1 : ℂ))))
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, hinner] at hsum
    simp only [Matrix.sum_apply, ketBra_apply, Matrix.one_apply]
    refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans (hsum.trans ?_)
    · simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.star_apply]
      ring
    · by_cases hij : i = j <;> simp [hij]

/-- Exact equivalence between `IsOrthonormalBasis` on coordinate vectors $b : \iota \to S \to
\mathbb{C}$ and Mathlib's canonical `OrthonormalBasis ι ℂ (EuclideanSpace ℂ S)`. -/
theorem isOrthonormalBasis_iff_exists_orthonormalBasis {ι S : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] (b : ι → S → ℂ) :
    IsOrthonormalBasis b ↔
      ∃ B : OrthonormalBasis ι ℂ (EuclideanSpace ℂ S), ∀ m, (B m).ofLp = b m := by
  refine ⟨fun hb ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
  · let v : ι → EuclideanSpace ℂ S := fun m ↦ WithLp.toLp 2 (b m)
    have hinner (m n : ι) : inner ℂ (v m) (v n) = star (b m) ⬝ᵥ b n := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have hon : Orthonormal ℂ v := by
      rw [orthonormal_iff_ite]
      intro m n
      rw [hinner, hb.1 m n]
    have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
      intro x _
      have hx := eq_sum_innerAmp_smul_of_isOrthonormalBasis hb x.ofLp
      have hx' : x = ∑ m : ι, innerAmp (b m) x.ofLp • v m := by
        ext s
        simpa [v] using congrFun hx s
      rw [hx']
      exact Submodule.sum_mem _ fun m _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    refine ⟨OrthonormalBasis.mk hon hsp, fun m ↦ ?_⟩
    simp [v]
  · have hfun : b = fun m ↦ (B m).ofLp := funext fun m ↦ (hB m).symm
    rw [hfun]
    exact isOrthonormalBasis_of_orthonormalBasis B

/-! ### Standard Single-Qubit Basis States and Pauli-$X$ -/

/-- The single-qubit computational basis vector $|0\rangle : \mathrm{Fin}\,2 \to \mathbb{C}$. -/
def ket0 : Fin 2 → ℂ := Pi.single 0 1

lemma ket0_def : ket0 = Pi.single 0 1 := by rfl

/-- The single-qubit computational basis vector $|1\rangle : \mathrm{Fin}\,2 \to \mathbb{C}$. -/
def ket1 : Fin 2 → ℂ := Pi.single 1 1

lemma ket1_def : ket1 = Pi.single 1 1 := by rfl

/-- The single-qubit Hadamard basis vector
$|+\rangle = \frac{1}{\sqrt{2}}(|0\rangle + |1\rangle)$. -/
noncomputable def ketPlus : Fin 2 → ℂ := ((1 / √2 : ℝ) : ℂ) • (ket0 + ket1)

lemma ketPlus_def : ketPlus = ((1 / √2 : ℝ) : ℂ) • (ket0 + ket1) := by rfl

/-- The single-qubit Hadamard basis vector
$|-\rangle = \frac{1}{\sqrt{2}}(|0\rangle - |1\rangle)$. -/
noncomputable def ketMinus : Fin 2 → ℂ := ((1 / √2 : ℝ) : ℂ) • (ket0 - ket1)

lemma ketMinus_def : ketMinus = ((1 / √2 : ℝ) : ℂ) • (ket0 - ket1) := by rfl

@[simp, grind =] lemma ket0_zero : ket0 0 = 1 := by rfl
@[simp, grind =] lemma ket0_one : ket0 1 = 0 := by rfl
@[simp, grind =] lemma ket1_zero : ket1 0 = 0 := by rfl
@[simp, grind =] lemma ket1_one : ket1 1 = 1 := by rfl
@[simp, grind =] lemma ketPlus_zero : ketPlus 0 = ((1 / √2 : ℝ) : ℂ) := by simp [ketPlus]
@[simp, grind =] lemma ketPlus_one : ketPlus 1 = ((1 / √2 : ℝ) : ℂ) := by simp [ketPlus]
@[simp, grind =] lemma ketMinus_zero : ketMinus 0 = ((1 / √2 : ℝ) : ℂ) := by simp [ketMinus]
@[simp, grind =] lemma ketMinus_one : ketMinus 1 = -((1 / √2 : ℝ) : ℂ) := by simp [ketMinus]

@[simp, grind =]
lemma innerAmp_ket0_ket0 : innerAmp ket0 ket0 = 1 := by
  simp [innerAmp, dotProduct, Fin.sum_univ_two]

@[simp, grind =]
lemma innerAmp_ket1_ket1 : innerAmp ket1 ket1 = 1 := by
  simp [innerAmp, dotProduct, Fin.sum_univ_two]

@[simp, grind =]
lemma innerAmp_ket0_ket1 : innerAmp ket0 ket1 = 0 := by
  simp [innerAmp, dotProduct, Fin.sum_univ_two]

@[simp, grind =]
lemma innerAmp_ket1_ket0 : innerAmp ket1 ket0 = 0 := by
  simp [innerAmp, dotProduct, Fin.sum_univ_two]

private lemma inv_sqrt_two_sq_real : (1 / √2 : ℝ) * (1 / √2 : ℝ) = 1 / 2 := by
  rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]

private lemma inv_sqrt_two_sq_complex :
    ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  calc
    ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = (((1 / √2 : ℝ) * (1 / √2 : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    _ = (1 / 2 : ℂ) := by rw [inv_sqrt_two_sq_real]; push_cast; rfl

private lemma inv_sqrt_two_mul_self_complex :
    ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) + ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 := by
  rw [inv_sqrt_two_sq_complex]; norm_num

@[simp, grind =]
lemma innerAmp_ketPlus_ketPlus : innerAmp ketPlus ketPlus = 1 := by
  simp only [innerAmp_apply, dotProduct, Fin.sum_univ_two, Pi.star_apply, ketPlus_zero,
    ketPlus_one, Complex.star_def, Complex.conj_ofReal]
  exact inv_sqrt_two_mul_self_complex

@[simp, grind =]
lemma innerAmp_ketMinus_ketMinus : innerAmp ketMinus ketMinus = 1 := by
  simp only [innerAmp_apply, dotProduct, Fin.sum_univ_two, Pi.star_apply, ketMinus_zero,
    ketMinus_one, Complex.star_def, map_neg, Complex.conj_ofReal, neg_mul_neg]
  exact inv_sqrt_two_mul_self_complex

@[simp, grind =]
lemma innerAmp_ketPlus_ketMinus : innerAmp ketPlus ketMinus = 0 := by
  simp [innerAmp, dotProduct, Fin.sum_univ_two]

@[simp, grind =]
lemma innerAmp_ketMinus_ketPlus : innerAmp ketMinus ketPlus = 0 := by
  simp [innerAmp, dotProduct, Fin.sum_univ_two]

@[simp, grind =]
lemma innerAmp_ket0_ketPlus : innerAmp ket0 ketPlus = ((1 / √2 : ℝ) : ℂ) := by
  simp [innerAmp, dotProduct, Fin.sum_univ_two]

@[simp, grind =]
lemma innerAmp_ket1_ketPlus : innerAmp ket1 ketPlus = ((1 / √2 : ℝ) : ℂ) := by
  simp [innerAmp, dotProduct, Fin.sum_univ_two]

@[simp, grind =]
lemma innerAmp_ket0_ketMinus : innerAmp ket0 ketMinus = ((1 / √2 : ℝ) : ℂ) := by
  simp [innerAmp, dotProduct, Fin.sum_univ_two]

@[simp, grind =]
lemma innerAmp_ket1_ketMinus : innerAmp ket1 ketMinus = -((1 / √2 : ℝ) : ℂ) := by
  simp [innerAmp, dotProduct, Fin.sum_univ_two]

/-- Two $2 \times 2$ complex matrices are equal if and only if they agree on $|0\rangle$ and
$|1\rangle$. -/
lemma matrix_fin2_eq_of_mulVec_ket {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (h0 : M *ᵥ ket0 = N *ᵥ ket0) (h1 : M *ᵥ ket1 = N *ᵥ ket1) :
    M = N := by
  ext i j
  fin_cases j
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta] using congrFun h0 i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one] using congrFun h1 i

/-- The single-qubit Pauli-$X$ (bit-flip) matrix $\sigma_x = \mathrm{pauli}(e_0) =
|0\rangle\langle 1| + |1\rangle\langle 0|$ via canonical `TauCeti.pauli`. -/
noncomputable def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single 0 1)

lemma pauliX_def : pauliX = TauCeti.pauli (Pi.single 0 1) := by rfl

/-- Ket-bra expansion $\sigma_x = |0\rangle\langle 1| + |1\rangle\langle 0|$ of `pauliX`. -/
lemma pauliX_eq_ketBra : pauliX = ketBra ket0 ket1 + ketBra ket1 ket0 := by
  ext i j
  rw [pauliX_def, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp [ketBra_apply, Fin.zero_eta, Fin.mk_one]

@[simp, grind =]
lemma pauliX_conjTranspose : pauliXᴴ = pauliX :=
  (TauCeti.isHermitian_pauli (Pi.single 0 1)).eq

/-- Square of Pauli-$X$: $\sigma_x^2 = I_2$. -/
@[simp, grind =]
lemma pauliX_mul_self : pauliX * pauliX = 1 := by
  rw [pauliX_def, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]


end Papers.arxiv_2207_08623
