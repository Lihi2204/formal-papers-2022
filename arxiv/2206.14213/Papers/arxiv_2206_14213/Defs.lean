module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas PD Sawaya, Joonsuk Huh, "Improved
   resource-tunable near-term quantum algorithms for transition probabilities, with applications
   in physics and variational quantum linear algebra", arXiv:2206.14213,
   https://arxiv.org/abs/2206.14213, DOI: https://doi.org/10.1002/qute.202300042. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.LinearAlgebra.Matrix.Pauli

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Core Definitions and Ancilla Orthogonalization for NOTraP (`arXiv:2206.14213`)

Core mathematical definitions and Lemmas 1--2 of Nicolas PD Sawaya and Joonsuk Huh,
*Improved resource-tunable near-term quantum algorithms for transition probabilities, with
applications in physics and variational quantum linear algebra* (`arXiv:2206.14213`), formalized
on `EuclideanSpace ℂ ι` and `Matrix ι ι ℂ` reusing `Cslib.Quantum.{ket, prodState, pauliX, pauliZ}`
and `Matrix.toEuclideanCLM`.

## Main definitions

- `transAmp`, `transProb`: transition amplitude `⟨a | A | b⟩` and transition probability
  `|⟨a | A | b⟩|²` (Eq. (1)).
- `pauliLinearComb`: real linear combination `∑ k, g k • P k` of operators
  (Eq. (2)).
- `pauliY`: single-qubit Pauli matrix `Y = [[0, -i], [i, 0]]` on `Bool`, matching
  `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ` (and equivalent to `TauCeti.pauli ![0, 1, 0]`).
- `acuteState`, `graveState`, `dotOp`: ancilla-augmented states `|acute a⟩ = |0⟩ ⊗ |a⟩`,
  `|grave b⟩ = |1⟩ ⊗ |b⟩` (Eq. `\eqref{eq:abxform}`), and bit-flip-augmented operator
  `dot A = X ⊗ A` (Eq. `\eqref{eq:Adot}`).

## Main results

- `inner_acuteState_graveState` (Lemma 1): `⟨acute a | grave b⟩ = 0`.
- `transAmp_dotOp` (Lemma 2): `⟨acute a | dot A | grave b⟩ = ⟨a | A | b⟩`.
- `transProb_dotOp`: `|⟨acute a | dot A | grave b⟩|² = |⟨a | A | b⟩|²`.
- `transAmp_dotOp_pow_even`, `transAmp_dotOp_pow_odd`: even powers of `dot A` have vanishing
  transition amplitude between `|acute a⟩` and `|grave b⟩`, while odd powers reproduce
  `⟨a | A^(2r+1) | b⟩`.
-/

public section

namespace Papers.arxiv_2206_14213

open Complex Matrix
open scoped Kronecker Matrix.Norms.L2Operator

/-! ### Transition Amplitudes and Probabilities -/

section PauliLinearComb

variable {ι : Type*}

/-- Real linear combination `A = ∑ k, g_k P_k` of operators (Eq. (2)). -/
noncomputable def pauliLinearComb {m : ℕ} (g : Fin m → ℝ) (P : Fin m → Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  ∑ k : Fin m, (g k : ℂ) • P k

/-- Sum expansion of `pauliLinearComb`. -/
theorem pauliLinearComb_eq_sum {m : ℕ} (g : Fin m → ℝ) (P : Fin m → Matrix ι ι ℂ) :
    pauliLinearComb g P = ∑ k : Fin m, (g k : ℂ) • P k := by
  rfl

/-- A real linear combination of Hermitian operators is Hermitian. -/
theorem pauliLinearComb_isHermitian {m : ℕ} (g : Fin m → ℝ) {P : Fin m → Matrix ι ι ℂ}
    (hP : ∀ k, (P k).IsHermitian) :
    (pauliLinearComb g P).IsHermitian := by
  rw [Matrix.IsHermitian, pauliLinearComb, conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hP k).eq]

end PauliLinearComb

section TransitionAmplitude

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transition amplitude `⟨a | A | b⟩` between states `a, b : EuclideanSpace ℂ ι` with respect
to operator `A : Matrix ι ι ℂ`. Uses Mathlib's inner product, which is conjugate-linear in the
first argument and linear in the second, matching physics bra-ket notation. -/
noncomputable def transAmp (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) : ℂ :=
  inner ℂ a (Matrix.toEuclideanCLM (𝕜 := ℂ) A b)

/-- Transition probability `|⟨a | A | b⟩|²` (Eq. (1)). -/
noncomputable def transProb (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) : ℝ :=
  ‖transAmp a b A‖ ^ 2

/-- Characterizes `transAmp` as the Hilbert-space inner product `⟨a, A b⟩`. -/
theorem transAmp_eq_inner (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    transAmp a b A = inner ℂ a (Matrix.toEuclideanCLM (𝕜 := ℂ) A b) := by rfl

/-- Characterizes `transProb` as the squared modulus of `transAmp`. -/
theorem transProb_eq_norm_sq (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    transProb a b A = ‖transAmp a b A‖ ^ 2 := by rfl

/-- Computational-basis matrix element: `⟨i | A | j⟩ = A i j`. -/
theorem transAmp_ket (i j : ι) (A : Matrix ι ι ℂ) :
    transAmp (Cslib.Quantum.ket i) (Cslib.Quantum.ket j) A = A i j := by
  simp [transAmp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Matrix.ofLp_toEuclideanCLM, mulVec, Cslib.Quantum.ket_apply]

/-- Transition amplitude is additive in the ket argument. -/
theorem transAmp_add_right (a b₁ b₂ : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    transAmp a (b₁ + b₂) A = transAmp a b₁ A + transAmp a b₂ A := by
  simp [transAmp, map_add, inner_add_right]

/-- Transition amplitude is linear in scalar multiplication of the ket argument. -/
theorem transAmp_smul_right (a b : EuclideanSpace ℂ ι) (c : ℂ) (A : Matrix ι ι ℂ) :
    transAmp a (c • b) A = c * transAmp a b A := by
  simp [transAmp, map_smul, inner_smul_right]

/-- Transition probability is nonnegative. -/
theorem transProb_nonneg (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    0 ≤ transProb a b A :=
  sq_nonneg _

/-- Transition amplitude for the identity matrix is the inner product `⟨a | b⟩`. -/
@[simp]
theorem transAmp_one (a b : EuclideanSpace ℂ ι) :
    transAmp a b (1 : Matrix ι ι ℂ) = inner ℂ a b := by
  simp [transAmp]

/-- Transition amplitude for the zero matrix vanishes. -/
@[simp]
theorem transAmp_zero (a b : EuclideanSpace ℂ ι) :
    transAmp a b (0 : Matrix ι ι ℂ) = 0 := by
  simp [transAmp]

/-- Transition amplitude is additive in the operator. -/
theorem transAmp_add (a b : EuclideanSpace ℂ ι) (A B : Matrix ι ι ℂ) :
    transAmp a b (A + B) = transAmp a b A + transAmp a b B := by
  simp [transAmp, map_add, inner_add_right]

/-- Transition amplitude respects subtraction in the operator. -/
theorem transAmp_sub (a b : EuclideanSpace ℂ ι) (A B : Matrix ι ι ℂ) :
    transAmp a b (A - B) = transAmp a b A - transAmp a b B := by
  simp [transAmp, map_sub, inner_sub_right]

/-- Transition amplitude is linear in scalar multiplication of the operator. -/
theorem transAmp_smul (a b : EuclideanSpace ℂ ι) (c : ℂ) (A : Matrix ι ι ℂ) :
    transAmp a b (c • A) = c * transAmp a b A := by
  simp [transAmp, map_smul, inner_smul_right]

/-- Transition amplitude distributes over finite sums of operators. -/
theorem transAmp_sum {κ : Type*} (s : Finset κ) (a b : EuclideanSpace ℂ ι)
    (F : κ → Matrix ι ι ℂ) :
    transAmp a b (∑ k ∈ s, F k) = ∑ k ∈ s, transAmp a b (F k) := by
  simp [transAmp, map_sum, inner_sum]

/-- Transition amplitude of a real linear combination `∑ k, g_k P_k`. -/
theorem transAmp_pauliLinearComb {m : ℕ} (a b : EuclideanSpace ℂ ι)
    (g : Fin m → ℝ) (P : Fin m → Matrix ι ι ℂ) :
    transAmp a b (pauliLinearComb g P) = ∑ k : Fin m, (g k : ℂ) * transAmp a b (P k) := by
  rw [pauliLinearComb, transAmp_sum]
  refine Finset.sum_congr rfl fun k _ ↦ transAmp_smul a b (g k : ℂ) (P k)

/-- Complex conjugation swaps bra and ket and takes the conjugate transpose of the operator:
`conj ⟨a | A | b⟩ = ⟨b | Aᴴ | a⟩`. -/
theorem star_transAmp (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    star (transAmp a b A) = transAmp b a Aᴴ := by
  have hstar : (Matrix.toEuclideanCLM (𝕜 := ℂ) Aᴴ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) =
      ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) A) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    rfl
  rw [transAmp, transAmp, Complex.star_def, inner_conj_symm, hstar,
    ContinuousLinearMap.adjoint_inner_right]

/-- For a Hermitian operator `A`, `conj ⟨a | A | b⟩ = ⟨b | A | a⟩`. -/
theorem star_transAmp_of_isHermitian (a b : EuclideanSpace ℂ ι) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) :
    star (transAmp a b A) = transAmp b a A := by
  rw [star_transAmp, hA.eq]

/-- Cauchy--Schwarz operator-norm bound: `|⟨a | A | b⟩| ≤ ‖a‖ * ‖A‖ * ‖b‖`. -/
theorem norm_transAmp_le (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    ‖transAmp a b A‖ ≤ ‖a‖ * ‖A‖ * ‖b‖ := by
  calc ‖transAmp a b A‖
      ≤ ‖a‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A b‖ := norm_inner_le_norm a _
    _ ≤ ‖a‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖b‖) :=
        mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm b) (norm_nonneg a)
    _ = ‖a‖ * ‖A‖ * ‖b‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, mul_assoc]

/-- The continuous linear functional `A ↦ ⟨a | A | b⟩` on `Matrix ι ι ℂ`. -/
noncomputable def transAmpCLM (a b : EuclideanSpace ℂ ι) : Matrix ι ι ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ transAmp a b A
      map_add' := fun A B ↦ transAmp_add a b A B
      map_smul' := fun c A ↦ transAmp_smul a b c A }
    (‖a‖ * ‖b‖)
    fun A ↦ by
      have h := norm_transAmp_le a b A
      simpa only [LinearMap.coe_mk, AddHom.coe_mk] using
        (by linarith : ‖transAmp a b A‖ ≤ ‖a‖ * ‖b‖ * ‖A‖)

/-- Evaluation of `transAmpCLM`. -/
@[simp]
theorem transAmpCLM_apply (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    transAmpCLM a b A = transAmp a b A := by rfl

/-- Action of a unitary matrix preserves the Euclidean norm of a state vector. -/
theorem norm_toEuclideanCLM_of_mem_unitaryGroup {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (b : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U b‖ = ‖b‖ := by
  have hinner : inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) U b)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) U b) = inner ℂ b b := by
    have hstar : (Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ :
        EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) =
        ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) U) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
      rfl
    rw [← ContinuousLinearMap.adjoint_inner_right, ← hstar,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      ← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU, map_one,
      one_apply_eq_self]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U b‖ ^ 2 = ‖b‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    exact_mod_cast hinner
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For unit states `|a⟩`, `|b⟩` and any unitary `U`, the transition probability `|⟨a | U | b⟩|²`
lies in `[0, 1]`. -/
theorem transProb_le_one_of_mem_unitaryGroup {a b : EuclideanSpace ℂ ι}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    transProb a b U ≤ 1 := by
  have hle : ‖transAmp a b U‖ ≤ 1 := by
    calc ‖transAmp a b U‖
        ≤ ‖a‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U b‖ := norm_inner_le_norm a _
      _ = ‖a‖ * ‖b‖ := by rw [norm_toEuclideanCLM_of_mem_unitaryGroup hU b]
      _ = 1 := by rw [ha, hb, mul_one]
  rw [transProb]
  nlinarith [norm_nonneg (transAmp a b U)]

/-- A Hermitian involution (`Pᴴ = P` and `P * P = 1`) is unitary. -/
private theorem mem_unitaryGroup_of_isHermitian_of_mul_self {P : Matrix ι ι ℂ}
    (hHerm : P.IsHermitian) (hSq : P * P = 1) :
    P ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, hHerm.eq, hSq]

end TransitionAmplitude

/-! ### Pauli `Y` Matrix on `Bool` -/

section PauliY

/-- The single-qubit **Pauli `Y` matrix** `Y = [[0, -i], [i, 0]]` indexed by `Bool`, matching
`Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦ if b = !c then (if b then Complex.I else -Complex.I) else 0

/-- Entry formula for `pauliY`. -/
@[simp]
theorem pauliY_apply (b c : Bool) :
    pauliY b c = if b = !c then (if b then Complex.I else -Complex.I) else 0 := by
  rfl

/-- `pauliY` is Hermitian (`Yᴴ = Y`). -/
theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.conjTranspose_apply]

/-- `pauliY` squares to the identity (`Y * Y = 1`). -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `pauliY` is unitary. -/
theorem pauliY_mem_unitaryGroup : pauliY ∈ Matrix.unitaryGroup Bool ℂ :=
  mem_unitaryGroup_of_isHermitian_of_mul_self pauliY_isHermitian pauliY_mul_self

/-- Action of `pauliY` on a single-qubit vector. -/
@[simp]
theorem pauliY_mulVec (v : Bool → ℂ) (b : Bool) :
    (pauliY *ᵥ v) b = (if b then Complex.I else -Complex.I) * v (!b) := by
  cases b <;> simp [mulVec, dotProduct]

/-- `pauliY` agrees with `TauCeti.pauli ![0, 1, 0]` under the canonical identification
`Bool ≃ Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
theorem pauliY_eq_tauCeti_pauli_submatrix :
    pauliY = (TauCeti.pauli ![0, 1, 0]).submatrix (fun b : Bool ↦ if b then (1 : Fin 2) else 0)
      (fun b : Bool ↦ if b then (1 : Fin 2) else 0) := by
  ext b c
  rw [Matrix.submatrix_apply, TauCeti.pauli_apply]
  cases b <;> cases c <;> simp

end PauliY

/-! ### Ancilla Orthogonalization (Eqs. `\eqref{eq:abxform}`, `\eqref{eq:Adot}` and Lemmas 1--2) -/

section AncillaDefs

variable {ι : Type*}

/-- Ancilla-augmented state `|acute a⟩ = |0⟩_a ⊗ |a⟩_s` (Eq. `\eqref{eq:abxform}`, L342). -/
noncomputable def acuteState (a : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (Bool × ι) :=
  Cslib.Quantum.prodState (Cslib.Quantum.ket false) a

/-- Ancilla-augmented state `|grave b⟩ = |1⟩_a ⊗ |b⟩_s` (Eq. `\eqref{eq:abxform}`, L343). -/
noncomputable def graveState (b : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (Bool × ι) :=
  Cslib.Quantum.prodState (Cslib.Quantum.ket true) b

/-- Bit-flip-augmented operator `dot A = X_a ⊗ A_s` (Eq. `\eqref{eq:Adot}`, L348). -/
noncomputable def dotOp (A : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  Cslib.Quantum.pauliX ⊗ₖ A

/-- `dotOp` preserves Hermiticity: if `A` is Hermitian then `dot A = X ⊗ A` is Hermitian. -/
theorem dotOp_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (dotOp A).IsHermitian := by
  rw [Matrix.IsHermitian, dotOp, Matrix.conjTranspose_kronecker,
    Cslib.Quantum.pauliX_isHermitian.eq, hA.eq]

/-- `dotOp` is linear in sums and real scalars on Pauli linear combinations. -/
theorem dotOp_pauliLinearComb {m : ℕ} (g : Fin m → ℝ) (P : Fin m → Matrix ι ι ℂ) :
    dotOp (pauliLinearComb g P) = pauliLinearComb g (fun k ↦ dotOp (P k)) := by
  ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
  simp [dotOp, pauliLinearComb, Matrix.sum_apply, Finset.mul_sum, mul_left_comm]

/-- `dotOp` preserves zero. -/
@[simp]
theorem dotOp_zero : dotOp (0 : Matrix ι ι ℂ) = 0 := by
  ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
  simp [dotOp]

/-- `dotOp` preserves addition. -/
theorem dotOp_add (A B : Matrix ι ι ℂ) : dotOp (A + B) = dotOp A + dotOp B := by
  ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
  simp [dotOp, mul_add]

/-- `dotOp` preserves complex scalar multiplication. -/
theorem dotOp_smul (c : ℂ) (A : Matrix ι ι ℂ) : dotOp (c • A) = c • dotOp A := by
  ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
  simp [dotOp, mul_left_comm]

/-- `dotOp` preserves finite sums. -/
theorem dotOp_sum {κ : Type*} (s : Finset κ) (F : κ → Matrix ι ι ℂ) :
    dotOp (∑ k ∈ s, F k) = ∑ k ∈ s, dotOp (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
    simp [dotOp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, dotOp_add, ih, Finset.sum_insert ha]

end AncillaDefs

section AncillaFintype

variable {ι : Type*} [Fintype ι]

/-- Norm preservation: `‖|acute a⟩‖ = ‖|a⟩‖`. -/
@[simp]
theorem norm_acuteState (a : EuclideanSpace ℂ ι) : ‖acuteState a‖ = ‖a‖ := by
  rw [acuteState, Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, one_mul]

/-- Norm preservation: `‖|grave b⟩‖ = ‖|b⟩‖`. -/
@[simp]
theorem norm_graveState (b : EuclideanSpace ℂ ι) : ‖graveState b‖ = ‖b‖ := by
  rw [graveState, Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, one_mul]

/-- Computational-basis orthogonality on the ancilla qubit: `⟨0 | 1⟩ = 0`. -/
private theorem inner_ket_false_ket_true :
    inner ℂ (Cslib.Quantum.ket false) (Cslib.Quantum.ket true) = 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Cslib.Quantum.ket_apply]

/-- **Lemma 1** (`\label{lem:1}`, `main.tex:353-365`): the ancilla-augmented states
`|acute a⟩ = |0⟩ ⊗ |a⟩` and `|grave b⟩ = |1⟩ ⊗ |b⟩` are orthogonal for arbitrary (possibly
non-orthogonal) input states `|a⟩` and `|b⟩`. -/
theorem inner_acuteState_graveState (a b : EuclideanSpace ℂ ι) :
    inner ℂ (acuteState a) (graveState b) = 0 := by
  rw [acuteState, graveState, Cslib.Quantum.inner_prodState, inner_ket_false_ket_true, zero_mul]

/-- Product of two bit-flip-augmented operators: `(X ⊗ A) * (X ⊗ B) = 1 ⊗ (A * B)`. -/
theorem dotOp_mul_dotOp (A B : Matrix ι ι ℂ) :
    dotOp A * dotOp B = (1 : Matrix Bool Bool ℂ) ⊗ₖ (A * B) := by
  rw [dotOp, dotOp, ← Matrix.mul_kronecker_mul, Cslib.Quantum.pauliX_mul_self]

end AncillaFintype

section AncillaOrthogonalization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise formula for `(A ⊗ₖ B)` acting on a product state via `toEuclideanCLM`. -/
theorem toEuclideanCLM_kronecker_prodState {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ B) (Cslib.Quantum.prodState ψ φ) =
      Cslib.Quantum.prodState (Matrix.toEuclideanCLM (𝕜 := ℂ) A ψ)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) B φ) := by
  ext ⟨i, k⟩
  simp [Matrix.ofLp_toEuclideanCLM, Cslib.Quantum.kronecker_mulVec_prodState,
    Cslib.Quantum.prodState_apply]

/-- Transition amplitude of a Kronecker product `A ⊗ₖ B` between product states factors as
`⟨ψ₁ ⊗ φ₁ | A ⊗ₖ B | ψ₂ ⊗ φ₂⟩ = ⟨ψ₁ | A | ψ₂⟩ * ⟨φ₁ | B | φ₂⟩`. -/
theorem transAmp_kronecker_prodState {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (ψ₁ ψ₂ : EuclideanSpace ℂ ι) (φ₁ φ₂ : EuclideanSpace ℂ κ) :
    transAmp (Cslib.Quantum.prodState ψ₁ φ₁) (Cslib.Quantum.prodState ψ₂ φ₂) (A ⊗ₖ B) =
      transAmp ψ₁ ψ₂ A * transAmp φ₁ φ₂ B := by
  rw [transAmp, toEuclideanCLM_kronecker_prodState, Cslib.Quantum.inner_prodState,
    transAmp, transAmp]

/-- Pauli-`X` matrix element on the ancilla qubit: `⟨0 | X | 1⟩ = 1`. -/
theorem transAmp_ket_false_ket_true_pauliX :
    transAmp (Cslib.Quantum.ket false) (Cslib.Quantum.ket true) Cslib.Quantum.pauliX = 1 := by
  simp [transAmp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Matrix.ofLp_toEuclideanCLM, Cslib.Quantum.ket_apply]

/-- Transition amplitude of any Kronecker operator `M ⊗ₖ A` between `|acute a⟩` and `|grave b⟩`
factors as `⟨0 | M | 1⟩ * ⟨a | A | b⟩`. -/
theorem transAmp_acute_grave_kronecker (a b : EuclideanSpace ℂ ι)
    (M : Matrix Bool Bool ℂ) (A : Matrix ι ι ℂ) :
    transAmp (acuteState a) (graveState b) (M ⊗ₖ A) =
      transAmp (Cslib.Quantum.ket false) (Cslib.Quantum.ket true) M * transAmp a b A :=
  transAmp_kronecker_prodState M A (Cslib.Quantum.ket false) (Cslib.Quantum.ket true) a b

/-- **Lemma 2** (`\label{lem:2}`, `main.tex:368-381`): the transition amplitude of `A` between
arbitrary states `|a⟩` and `|b⟩` equals the transition amplitude of `dot A = X ⊗ A` between the
orthogonalized states `|acute a⟩` and `|grave b⟩`. -/
theorem transAmp_dotOp (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    transAmp (acuteState a) (graveState b) (dotOp A) = transAmp a b A := by
  rw [acuteState, graveState, dotOp, transAmp_kronecker_prodState,
    transAmp_ket_false_ket_true_pauliX, one_mul]

/-- Transition probability equality immediate from Lemma 2:
`|⟨acute a | dot A | grave b⟩|² = |⟨a | A | b⟩|²`. -/
theorem transProb_dotOp (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    transProb (acuteState a) (graveState b) (dotOp A) = transProb a b A := by
  rw [transProb, transProb, transAmp_dotOp]

/-- If `P` squares to `1`, then `dot P = X ⊗ P` squares to `1`. -/
theorem dotOp_mul_self {P : Matrix ι ι ℂ} (hP : P * P = 1) :
    dotOp P * dotOp P = 1 := by
  rw [dotOp_mul_dotOp, hP, Matrix.one_kronecker_one]

/-- `dotOp` preserves unitarity. -/
theorem dotOp_mem_unitaryGroup {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    dotOp U ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, dotOp, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Cslib.Quantum.pauliX_isHermitian.eq, Cslib.Quantum.pauliX_mul_self]
  have hUU : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [hUU, Matrix.one_kronecker_one]

/-- Even powers of `dot A = X ⊗ A` act trivially on the ancilla qubit:
`(dot A)^(2r) = 1 ⊗ A^(2r)`. -/
theorem dotOp_pow_even (A : Matrix ι ι ℂ) (r : ℕ) :
    dotOp A ^ (2 * r) = (1 : Matrix Bool Bool ℂ) ⊗ₖ (A ^ (2 * r)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : 2 * (r + 1) = 2 * r + 2 := by ring
    rw [hpow, pow_add, ih, pow_two, dotOp_mul_dotOp, ← Matrix.mul_kronecker_mul, one_mul,
      ← pow_two, ← pow_add]

/-- Odd powers of `dot A = X ⊗ A` act by `X` on the ancilla qubit:
`(dot A)^(2r + 1) = X ⊗ A^(2r + 1)`. -/
theorem dotOp_pow_odd (A : Matrix ι ι ℂ) (r : ℕ) :
    dotOp A ^ (2 * r + 1) = dotOp (A ^ (2 * r + 1)) := by
  rw [pow_succ, dotOp_pow_even, dotOp, dotOp, ← Matrix.mul_kronecker_mul, one_mul, pow_succ]

/-- Transition amplitude of any even power of `dot A` between `|acute a⟩` and `|grave b⟩`
vanishes identically: `⟨acute a | (dot A)^(2r) | grave b⟩ = 0`. -/
theorem transAmp_dotOp_pow_even (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) (r : ℕ) :
    transAmp (acuteState a) (graveState b) (dotOp A ^ (2 * r)) = 0 := by
  rw [dotOp_pow_even, acuteState, graveState, transAmp_kronecker_prodState, transAmp_one,
    inner_ket_false_ket_true, zero_mul]

/-- Transition amplitude of any odd power of `dot A` between `|acute a⟩` and `|grave b⟩`
reproduces `⟨a | A^(2r + 1) | b⟩`. -/
theorem transAmp_dotOp_pow_odd (a b : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) (r : ℕ) :
    transAmp (acuteState a) (graveState b) (dotOp A ^ (2 * r + 1)) =
      transAmp a b (A ^ (2 * r + 1)) := by
  rw [dotOp_pow_odd, transAmp_dotOp]

/-- The operator norm of `dot A = X ⊗ A` equals `‖A‖`. -/
theorem norm_dotOp (A : Matrix ι ι ℂ) : ‖dotOp A‖ = ‖A‖ := by
  have hle : ‖dotOp A‖ ≤ ‖A‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (dotOp A) x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
      set hx0 : EuclideanSpace ℂ ι := Cslib.Quantum.condState false x
      set hx1 : EuclideanSpace ℂ ι := Cslib.Quantum.condState true x
      have hdecomp : ‖x‖ ^ 2 = ‖hx0‖ ^ 2 + ‖hx1‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool,
          hx0, hx1, Cslib.Quantum.condState_apply]
        ring
      have hcoord : ∀ b : Bool, ∀ i : ι,
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (dotOp A) x).ofLp (b, i) =
            (Matrix.toEuclideanCLM (𝕜 := ℂ) A (Cslib.Quantum.condState (!b) x)).ofLp i := by
        intro b i
        rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
        simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, dotOp,
          Matrix.kroneckerMap_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.condState_apply]
        cases b <;> simp
      have hact : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (dotOp A) x‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A hx1‖ ^ 2 +
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A hx0‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool,
          hcoord, Bool.not_true, Bool.not_false, hx0, hx1]
        ring
      have h0 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A hx0‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖hx0‖ ^ 2 := by
        rw [← mul_pow]
        have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm hx0
        rw [Matrix.l2_opNorm_toEuclideanCLM] at h
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
      have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A hx1‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖hx1‖ ^ 2 := by
        rw [← mul_pow]
        have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm hx1
        rw [Matrix.l2_opNorm_toEuclideanCLM] at h
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [hact, mul_pow, hdecomp]
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp hsq
  have hge : ‖A‖ ≤ ‖dotOp A‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (dotOp A)) fun x ↦ ?_
    have hact : Matrix.toEuclideanCLM (𝕜 := ℂ) (dotOp A) (graveState x) =
        acuteState (Matrix.toEuclideanCLM (𝕜 := ℂ) A x) := by
      rw [dotOp, graveState, toEuclideanCLM_kronecker_prodState, acuteState]
      congr 1
      ext b
      cases b <;> simp [Matrix.ofLp_toEuclideanCLM, Cslib.Quantum.ket_apply]
    have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) (dotOp A)).le_opNorm (graveState x)
    rw [hact, norm_acuteState, norm_graveState, Matrix.l2_opNorm_toEuclideanCLM] at h
    exact h
  exact le_antisymm hle hge

end AncillaOrthogonalization

end Papers.arxiv_2206_14213
