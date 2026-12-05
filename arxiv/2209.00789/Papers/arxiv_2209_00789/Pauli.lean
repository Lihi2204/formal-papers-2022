module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunou Lee, "Optimizing quantum circuit
   parameters via SDP", arXiv:2209.00789, https://arxiv.org/abs/2209.00789. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Sym.Sym2

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Pauli Algebra and Quantum Max Cut Hamiltonian

This module formalizes Definitions 1–3 of Eunou Lee,
*"Optimizing quantum circuit parameters via SDP"* (`arXiv:2209.00789`, `main.tex:68-129`):

* Single-qubit Pauli matrices `I, X, Y, Z` (reusing `Cslib.Quantum.pauliX`, `pauliY`, `pauliZ`)
  and indexed multi-qubit Pauli operators `P_i` on `(V → Bool)`.
* The set `PauliString V k` (`\mathcal{P}_n(k)`) of multi-qubit Pauli strings of Hamming weight at
  most `k`, together with its faithful matrix representation `pauliStringOp`.
* The Quantum Max Cut local Hamiltonian `qmcEdgeTerm i j` (`H_{ij} = (I - X_i X_j - Y_i Y_j -
  Z_i Z_j)/4`), the total Hamiltonian `qmcHamiltonian G w`, and its maximum eigenvalue `qmcOpt G w`.

## Main definitions

* `Papers.arxiv_2209_00789.PauliType`: the four single-qubit Pauli labels `I, X, Y, Z`.
* `Papers.arxiv_2209_00789.pauliMatrix`: the 2×2 single-qubit Pauli matrices.
* `Papers.arxiv_2209_00789.tensorOp`: Kronecker product of single-qubit operators over `V`.
* `Papers.arxiv_2209_00789.pauliAt`: the single-site operator `P_i` acting on qubit `i`.
* `Papers.arxiv_2209_00789.PauliString`: Pauli strings of Hamming weight at most `k`.
* `Papers.arxiv_2209_00789.qmcEdgeTerm`: local Quantum Max Cut projector `H_{ij}`.
* `Papers.arxiv_2209_00789.qmcHamiltonian`: Quantum Max Cut Hamiltonian `H`.
* `Papers.arxiv_2209_00789.qmcOpt`: maximum eigenvalue `OPT = λ_max(H)`.

## Main results

* `Papers.arxiv_2209_00789.pauliStringOp_injective`: distinct Pauli strings yield distinct
  matrices.
* `Papers.arxiv_2209_00789.qmcEdgeTerm_mul_self`: `H_{ij} * H_{ij} = H_{ij}` for `i ≠ j`.
* `Papers.arxiv_2209_00789.qmcEdgeTerm_posSemidef`: `H_{ij}` is positive semidefinite.
* `Papers.arxiv_2209_00789.stateEnergy_le_qmcOpt` and
  `Papers.arxiv_2209_00789.exists_unit_state_stateEnergy_eq_qmcOpt`: variational characterization
  of `OPT = λ_max(H)`.
-/

public section

namespace Papers.arxiv_2209_00789

open Complex Matrix
open scoped ComplexOrder InnerProductSpace

/-! ### Single-qubit Pauli matrices (Definition 1) -/

/-- The four single-qubit Pauli labels `I`, `X`, `Y`, `Z`. -/
inductive PauliType : Type
  | I
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

/-- Equivalence between `PauliType` and `Fin 4`. -/
def PauliType.equivFin4 : PauliType ≃ Fin 4 where
  toFun
    | .I => 0
    | .X => 1
    | .Y => 2
    | .Z => 3
  invFun
    | ⟨0, _⟩ => .I
    | ⟨1, _⟩ => .X
    | ⟨2, _⟩ => .Y
    | ⟨3, _⟩ => .Z
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype PauliType :=
  Fintype.ofEquiv (Fin 4) PauliType.equivFin4.symm

/-- Non-identity Pauli labels indexed by `Fin 3` (`0 ↦ X`, `1 ↦ Y`, `2 ↦ Z`). -/
def pauliOfFin3 : Fin 3 → PauliType
  | ⟨0, _⟩ => .X
  | ⟨1, _⟩ => .Y
  | ⟨2, _⟩ => .Z

@[simp]
theorem pauliOfFin3_zero : pauliOfFin3 0 = .X := by rfl

@[simp]
theorem pauliOfFin3_one : pauliOfFin3 1 = .Y := by rfl

@[simp]
theorem pauliOfFin3_two : pauliOfFin3 2 = .Z := by rfl

/-- `pauliOfFin3` never returns the identity Pauli. -/
theorem pauliOfFin3_ne_I (a : Fin 3) : pauliOfFin3 a ≠ .I := by
  fin_cases a <;> decide

/-- `pauliOfFin3` is injective. -/
theorem pauliOfFin3_injective : Function.Injective pauliOfFin3 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [pauliOfFin3]

/-- The standard 2×2 single-qubit Pauli matrices `I, X, Y, Z` over `ℂ`, reusing
`Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, and `Cslib.Quantum.pauliZ`
(Definition 1, `main.tex:68-91`). -/
noncomputable def pauliMatrix : PauliType → Matrix Bool Bool ℂ
  | .I => 1
  | .X => Cslib.Quantum.pauliX
  | .Y => Cslib.Quantum.pauliY
  | .Z => Cslib.Quantum.pauliZ

@[simp]
theorem pauliMatrix_I : pauliMatrix .I = 1 := by rfl

@[simp]
theorem pauliMatrix_X : pauliMatrix .X = Cslib.Quantum.pauliX := by rfl

@[simp]
theorem pauliMatrix_Y : pauliMatrix .Y = Cslib.Quantum.pauliY := by rfl

@[simp]
theorem pauliMatrix_Z : pauliMatrix .Z = Cslib.Quantum.pauliZ := by rfl

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem pauliMatrix_isHermitian (P : PauliType) : (pauliMatrix P).IsHermitian := by
  cases P
  · exact Matrix.isHermitian_one
  · exact Cslib.Quantum.pauliX_isHermitian
  · exact Cslib.Quantum.pauliY_isHermitian
  · exact Cslib.Quantum.pauliZ_isHermitian

/-- Every single-qubit Pauli matrix squares to the identity. -/
@[simp]
theorem pauliMatrix_mul_self (P : PauliType) : pauliMatrix P * pauliMatrix P = 1 := by
  cases P
  · simp [pauliMatrix]
  · exact Cslib.Quantum.pauliX_mul_self
  · exact Cslib.Quantum.pauliY_mul_self
  · exact Cslib.Quantum.pauliZ_mul_self

/-- `X * Y = i • Z`. -/
theorem pauliX_mul_pauliY_eq :
    Cslib.Quantum.pauliX * Cslib.Quantum.pauliY = Complex.I • Cslib.Quantum.pauliZ := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `Y * X = (-i) • Z`. -/
theorem pauliY_mul_pauliX_eq :
    Cslib.Quantum.pauliY * Cslib.Quantum.pauliX = (-Complex.I) • Cslib.Quantum.pauliZ := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `Y * Z = i • X`. -/
theorem pauliY_mul_pauliZ_eq :
    Cslib.Quantum.pauliY * Cslib.Quantum.pauliZ = Complex.I • Cslib.Quantum.pauliX := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `Z * Y = (-i) • X`. -/
theorem pauliZ_mul_pauliY_eq :
    Cslib.Quantum.pauliZ * Cslib.Quantum.pauliY = (-Complex.I) • Cslib.Quantum.pauliX := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `Z * X = i • Y`. -/
theorem pauliZ_mul_pauliX_eq :
    Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX = Complex.I • Cslib.Quantum.pauliY := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `X * Z = (-i) • Y`. -/
theorem pauliX_mul_pauliZ_eq :
    Cslib.Quantum.pauliX * Cslib.Quantum.pauliZ = (-Complex.I) • Cslib.Quantum.pauliY := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- Distinct non-identity single-qubit Pauli matrices anticommute. -/
theorem pauliMatrix_anticommute {P Q : PauliType} (hP : P ≠ .I) (hQ : Q ≠ .I) (hPQ : P ≠ Q) :
    pauliMatrix P * pauliMatrix Q = -(pauliMatrix Q * pauliMatrix P) := by
  cases P
  · exact absurd rfl hP
  · cases Q
    · exact absurd rfl hQ
    · exact absurd rfl hPQ
    · exact Cslib.Quantum.pauliX_mul_pauliY
    · rw [pauliMatrix_X, pauliMatrix_Z, Cslib.Quantum.pauliZ_mul_pauliX, neg_neg]
  · cases Q
    · exact absurd rfl hQ
    · rw [pauliMatrix_Y, pauliMatrix_X, Cslib.Quantum.pauliX_mul_pauliY, neg_neg]
    · exact absurd rfl hPQ
    · rw [pauliMatrix_Y, pauliMatrix_Z, Cslib.Quantum.pauliZ_mul_pauliY, neg_neg]
  · cases Q
    · exact absurd rfl hQ
    · exact Cslib.Quantum.pauliZ_mul_pauliX
    · exact Cslib.Quantum.pauliZ_mul_pauliY
    · exact absurd rfl hPQ

/-- Trace orthogonality of single-qubit Pauli matrices: `Tr(P * Q) = 2` if `P = Q`, else `0`. -/
theorem trace_pauliMatrix_mul (P Q : PauliType) :
    (pauliMatrix P * pauliMatrix Q).trace = if P = Q then 2 else 0 := by
  cases P <;> cases Q <;>
    simp [pauliMatrix, Matrix.trace, Matrix.diag, Matrix.mul_apply] <;> ring

/-! ### Multi-qubit tensor products and Pauli strings (Definitions 1 & 3) -/

section TensorOps

variable {V : Type*} [Fintype V]

/-- Tensor (Kronecker) product of single-qubit operators `(A_i)_{i ∈ V}` acting on the
computational basis `V → Bool`. -/
noncomputable def tensorOp (A : V → Matrix Bool Bool ℂ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.of fun x y ↦ ∏ i : V, A i (x i) (y i)

@[simp]
theorem tensorOp_apply (A : V → Matrix Bool Bool ℂ) (x y : V → Bool) :
    tensorOp A x y = ∏ i : V, A i (x i) (y i) := by rfl

/-- The tensor product of identity matrices is the identity matrix. -/
@[simp]
theorem tensorOp_one : tensorOp (fun _ : V ↦ (1 : Matrix Bool Bool ℂ)) = 1 := by
  classical
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [tensorOp]
  · have hne : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
    rcases hne with ⟨i, hi⟩
    simp only [tensorOp_apply, Matrix.one_apply, hxy, ite_false]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Conjugate transpose distributes componentwise over `tensorOp`. -/
theorem tensorOp_conjTranspose (A : V → Matrix Bool Bool ℂ) :
    (tensorOp A)ᴴ = tensorOp (fun i ↦ (A i)ᴴ) := by
  ext x y
  simp [tensorOp, Matrix.conjTranspose_apply]

/-- The matrix operator associated with a Pauli string `p : V → PauliType`. -/
noncomputable def pauliStringOp (p : V → PauliType) : Matrix (V → Bool) (V → Bool) ℂ :=
  tensorOp (fun i ↦ pauliMatrix (p i))

/-- Entrywise formula for a multi-qubit Pauli string operator. -/
theorem pauliStringOp_apply (p : V → PauliType) (x y : V → Bool) :
    pauliStringOp p x y = ∏ i : V, pauliMatrix (p i) (x i) (y i) := by
  rfl

@[simp]
theorem pauliStringOp_I :
    pauliStringOp (fun _ : V ↦ PauliType.I) = (1 : Matrix (V → Bool) (V → Bool) ℂ) := by
  simp [pauliStringOp]

/-- Every Pauli string operator is Hermitian. -/
theorem pauliStringOp_isHermitian (p : V → PauliType) : (pauliStringOp p).IsHermitian := by
  rw [Matrix.IsHermitian, pauliStringOp, tensorOp_conjTranspose]
  congr 1
  ext i b c
  exact congrArg (fun M : Matrix Bool Bool ℂ ↦ M b c) (pauliMatrix_isHermitian (p i))

/-- Hamming weight of a Pauli string `p : V → PauliType`, i.e., the number of non-identity sites. -/
def pauliWeight (p : V → PauliType) : ℕ :=
  (Finset.univ.filter fun i : V ↦ p i ≠ .I).card

end TensorOps

/-- The set `𝒫_n(k)` of multi-qubit Pauli strings of Hamming weight at most `k`
(Definition 3, `main.tex:124-129`). -/
abbrev PauliString (V : Type*) [Fintype V] (k : ℕ) : Type _ :=
  {p : V → PauliType // pauliWeight p ≤ k}

section PauliStringIdentity

variable {V : Type*} [Fintype V]

/-- The identity Pauli string in `𝒫_n(k)`. -/
def pauliStringI (k : ℕ) : PauliString V k :=
  ⟨fun _ ↦ .I, by simp [pauliWeight]⟩

@[simp]
theorem pauliStringOp_pauliStringI (k : ℕ) :
    pauliStringOp (pauliStringI (V := V) k).val = 1 :=
  pauliStringOp_I

end PauliStringIdentity

section MultiQubit

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Multiplication distributes componentwise over `tensorOp`. -/
theorem tensorOp_mul (A B : V → Matrix Bool Bool ℂ) :
    tensorOp A * tensorOp B = tensorOp (fun i ↦ A i * B i) := by
  ext x z
  simp only [Matrix.mul_apply, tensorOp_apply]
  have h1 : ∀ y : V → Bool,
      (∏ i : V, A i (x i) (y i)) * (∏ i : V, B i (y i) (z i)) =
        ∏ i : V, (A i (x i) (y i) * B i (y i) (z i)) := fun y ↦ by
    rw [← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i b ↦ A i (x i) b * B i b (z i))]

/-- Trace of a tensor product is the product of single-qubit traces. -/
theorem trace_tensorOp (A : V → Matrix Bool Bool ℂ) :
    (tensorOp A).trace = ∏ i : V, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorOp_apply]
  rw [← Fintype.prod_sum (fun i b ↦ A i b b)]

/-- Every Pauli string operator squares to the identity. -/
@[simp]
theorem pauliStringOp_mul_self (p : V → PauliType) :
    pauliStringOp p * pauliStringOp p = 1 := by
  rw [pauliStringOp, tensorOp_mul]
  simp_rw [pauliMatrix_mul_self]
  exact tensorOp_one

/-- Trace orthogonality of multi-qubit Pauli strings. -/
theorem trace_pauliStringOp_mul (p q : V → PauliType) :
    (pauliStringOp p * pauliStringOp q).trace =
      if p = q then (2 : ℂ) ^ Fintype.card V else 0 := by
  rw [pauliStringOp, pauliStringOp, tensorOp_mul, trace_tensorOp]
  simp_rw [trace_pauliMatrix_mul]
  by_cases hpq : p = q
  · subst hpq
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq)]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hpq
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- `pauliStringOp` is injective: distinct Pauli strings correspond to distinct matrices. -/
theorem pauliStringOp_injective {W : Type*} [Fintype W] :
    Function.Injective (pauliStringOp (V := W)) := by
  classical
  intro p q hpq
  by_contra hne
  have htr : (pauliStringOp p * pauliStringOp q).trace = 0 := by
    rw [trace_pauliStringOp_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  rw [hpq, pauliStringOp_mul_self, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool] at htr
  push_cast at htr
  exact (pow_ne_zero (Fintype.card W) (by norm_num : (2 : ℂ) ≠ 0)) htr

/-- Indexed Pauli operator `P_i = I ⊗ ⋯ ⊗ P ⊗ ⋯ ⊗ I` acting on qubit `i`
(Definition 1, `main.tex:92-94`). -/
noncomputable def pauliAt (i : V) (P : PauliType) : Matrix (V → Bool) (V → Bool) ℂ :=
  tensorOp (Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) i (pauliMatrix P))

/-- Entrywise formula for a single-site Pauli operator `P_i`. -/
theorem pauliAt_apply (i : V) (P : PauliType) (x y : V → Bool) :
    pauliAt i P x y =
      ∏ k : V,
        Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) i (pauliMatrix P) k (x k) (y k) := by
  rfl

/-- `pauliAt i P` is the Pauli string operator supported on `{i}`. -/
theorem pauliAt_eq_pauliStringOp (i : V) (P : PauliType) :
    pauliAt i P = pauliStringOp (Function.update (fun _ ↦ PauliType.I) i P) := by
  unfold pauliAt pauliStringOp
  congr 1
  ext k b c
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

@[simp]
theorem pauliAt_I (i : V) : pauliAt i .I = (1 : Matrix (V → Bool) (V → Bool) ℂ) := by
  rw [pauliAt]
  convert tensorOp_one (V := V) using 1
  congr 1
  ext k b c
  by_cases hk : k = i <;> simp [hk]

/-- Every single-site Pauli operator is Hermitian. -/
theorem pauliAt_isHermitian (i : V) (P : PauliType) : (pauliAt i P).IsHermitian := by
  rw [pauliAt_eq_pauliStringOp]
  exact pauliStringOp_isHermitian _

/-- Every single-site Pauli operator squares to the identity. -/
@[simp]
theorem pauliAt_mul_self (i : V) (P : PauliType) : pauliAt i P * pauliAt i P = 1 := by
  rw [pauliAt_eq_pauliStringOp]
  exact pauliStringOp_mul_self _

/-- Single-site operators on the same qubit multiply via their 2×2 Pauli matrices. -/
theorem pauliAt_mul_same (i : V) (P Q : PauliType) :
    pauliAt i P * pauliAt i Q =
      tensorOp (Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) i
        (pauliMatrix P * pauliMatrix Q)) := by
  rw [pauliAt, pauliAt, tensorOp_mul]
  congr 1
  ext k b c
  by_cases hk : k = i <;> simp [hk]

/-- Single-site Pauli operators on distinct qubits commute. -/
theorem pauliAt_commute_of_ne {i j : V} (hij : i ≠ j) (P Q : PauliType) :
    Commute (pauliAt i P) (pauliAt j Q) := by
  unfold Commute SemiconjBy
  rw [pauliAt, pauliAt, tensorOp_mul, tensorOp_mul]
  congr 1
  ext k b c
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hki, hkj]

/-- Distinct non-identity single-site Pauli operators on the same qubit anticommute. -/
theorem pauliAt_anticommute_same (i : V) {P Q : PauliType}
    (hP : P ≠ .I) (hQ : Q ≠ .I) (hPQ : P ≠ Q) :
    pauliAt i P * pauliAt i Q = -(pauliAt i Q * pauliAt i P) := by
  rw [pauliAt_mul_same, pauliAt_mul_same, pauliMatrix_anticommute hP hQ hPQ]
  ext x y
  simp only [tensorOp_apply, Matrix.neg_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest :
      ∏ k ∈ Finset.univ.erase i,
          Function.update (fun _ : V ↦ (1 : Matrix Bool Bool ℂ)) i
            (-(pauliMatrix Q * pauliMatrix P)) k (x k) (y k) =
      ∏ k ∈ Finset.univ.erase i,
          Function.update (fun _ : V ↦ (1 : Matrix Bool Bool ℂ)) i
            (pauliMatrix Q * pauliMatrix P) k (x k) (y k) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp [hki]
  rw [hrest]
  simp

/-- Product of two single-site Pauli operators on distinct qubits as a single `pauliStringOp`. -/
theorem pauliAt_mul_pauliAt_of_ne {i j : V} (hij : i ≠ j) (P Q : PauliType) :
    pauliAt i P * pauliAt j Q =
      pauliStringOp (Function.update (Function.update (fun _ ↦ PauliType.I) j Q) i P) := by
  rw [pauliAt, pauliAt, tensorOp_mul, pauliStringOp]
  congr 1
  ext k b c
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hki, hkj]

/-- The single-site Pauli string `P_i` in `𝒫_n(k)` for `1 ≤ k`. -/
def pauliStringSingle {k : ℕ} (hk : 1 ≤ k) (i : V) (P : PauliType) : PauliString V k :=
  ⟨Function.update (fun _ ↦ .I) i P, by
    refine le_trans ?_ hk
    calc pauliWeight (Function.update (fun _ : V ↦ PauliType.I) i P)
        ≤ ({i} : Finset V).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          by_contra hxi
          simp only [Finset.mem_singleton] at hxi
          exact hx (by simp [hxi])
      _ = 1 := Finset.card_singleton i⟩

/-- The two-site Pauli string `P_i Q_j` in `𝒫_n(k)` for `2 ≤ k`. -/
def pauliStringPair {k : ℕ} (hk : 2 ≤ k) (i j : V) (P Q : PauliType) : PauliString V k :=
  ⟨Function.update (Function.update (fun _ ↦ .I) j Q) i P, by
    refine le_trans ?_ hk
    calc pauliWeight (Function.update (Function.update (fun _ : V ↦ PauliType.I) j Q) i P)
        ≤ ({i, j} : Finset V).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          by_contra hxij
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxij
          exact hx (by simp [hxij.1, hxij.2])
      _ ≤ 2 := Finset.card_le_two⟩

@[simp]
theorem pauliStringOp_pauliStringSingle {k : ℕ} (hk : 1 ≤ k) (i : V) (P : PauliType) :
    pauliStringOp (pauliStringSingle hk i P).val = pauliAt i P :=
  (pauliAt_eq_pauliStringOp i P).symm

@[simp]
theorem pauliStringOp_pauliStringPair {k : ℕ} (hk : 2 ≤ k) {i j : V} (hij : i ≠ j)
    (P Q : PauliType) :
    pauliStringOp (pauliStringPair hk i j P Q).val = pauliAt i P * pauliAt j Q :=
  (pauliAt_mul_pauliAt_of_ne hij P Q).symm

/-- Equal-Pauli two-site strings `P_i P_j` are symmetric in `i` and `j`. -/
theorem pauliStringPair_symm_same {k : ℕ} (hk : 2 ≤ k) (i j : V) (P : PauliType) :
    pauliStringPair hk i j P P = pauliStringPair hk j i P P := by
  apply Subtype.ext
  funext x
  by_cases hxi : x = i
  · subst hxi; by_cases hij : x = j <;> simp [pauliStringPair, hij]
  · by_cases hxj : x = j
    · subst hxj; simp [pauliStringPair, hxi]
    · simp [pauliStringPair, hxi, hxj]

/-! ### Quantum Max Cut Hamiltonian and OPT (Definition 2) -/

/-- Local Quantum Max Cut edge Hamiltonian
`H_{ij} = (1 / 4) * (I - X_i X_j - Y_i Y_j - Z_i Z_j)` (Definition 2, `main.tex:96-102`). -/
noncomputable def qmcEdgeTerm (i j : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  ((1 / 4 : ℝ) : ℂ) •
    (1 - pauliAt i .X * pauliAt j .X - pauliAt i .Y * pauliAt j .Y -
      pauliAt i .Z * pauliAt j .Z)

/-- `H_{ij} = H_{ji}` for distinct qubits `i ≠ j`. -/
theorem qmcEdgeTerm_symm {i j : V} (hij : i ≠ j) : qmcEdgeTerm i j = qmcEdgeTerm j i := by
  unfold qmcEdgeTerm
  rw [(pauliAt_commute_of_ne hij .X .X).eq,
      (pauliAt_commute_of_ne hij .Y .Y).eq,
      (pauliAt_commute_of_ne hij .Z .Z).eq]

/-- `qmcEdgeTerm` lifted to unordered pairs `Sym2 V` (defined as `0` on diagonal `s(i, i)`). -/
noncomputable def qmcEdgeTermSym2 (e : Sym2 V) : Matrix (V → Bool) (V → Bool) ℂ :=
  Sym2.lift ⟨fun i j ↦ if i = j then 0 else qmcEdgeTerm i j, fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, qmcEdgeTerm_symm hij]⟩ e

@[simp]
theorem qmcEdgeTermSym2_mk {i j : V} (hij : i ≠ j) :
    qmcEdgeTermSym2 s(i, j) = qmcEdgeTerm i j := by
  simp [qmcEdgeTermSym2, hij]

/-- Every local term `H_{ij}` is Hermitian for `i ≠ j`. -/
theorem qmcEdgeTerm_isHermitian {i j : V} (hij : i ≠ j) : (qmcEdgeTerm i j).IsHermitian := by
  unfold qmcEdgeTerm
  have hmul (P : PauliType) : (pauliAt i P * pauliAt j P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
        (pauliAt_isHermitian j P).eq, (pauliAt_isHermitian i P).eq]
    exact (pauliAt_commute_of_ne hij P P).symm.eq
  have h1 : (1 - pauliAt i .X * pauliAt j .X - pauliAt i .Y * pauliAt j .Y -
      pauliAt i .Z * pauliAt j .Z).IsHermitian :=
    ((Matrix.isHermitian_one.sub (hmul .X)).sub (hmul .Y)).sub (hmul .Z)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, h1.eq]
  simp

/-- Helper: `(P_i P_j) * (Q_i Q_j) = -(R_i R_j)` for distinct non-identity Paulis `P, Q, R`
and distinct qubits `i ≠ j`. -/
theorem pauliPair_mul_pauliPair_of_ne {i j : V} (hij : i ≠ j)
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (pauliAt i (pauliOfFin3 a) * pauliAt j (pauliOfFin3 a)) *
      (pauliAt i (pauliOfFin3 b) * pauliAt j (pauliOfFin3 b)) =
      -(pauliAt i (pauliOfFin3 c) * pauliAt j (pauliOfFin3 c)) := by
  calc (pauliAt i (pauliOfFin3 a) * pauliAt j (pauliOfFin3 a)) *
        (pauliAt i (pauliOfFin3 b) * pauliAt j (pauliOfFin3 b))
      = (pauliAt i (pauliOfFin3 a) * pauliAt i (pauliOfFin3 b)) *
        (pauliAt j (pauliOfFin3 a) * pauliAt j (pauliOfFin3 b)) := by
          rw [mul_assoc, ← mul_assoc (pauliAt j _), (pauliAt_commute_of_ne hij.symm _ _).eq,
              mul_assoc, ← mul_assoc]
    _ = -(pauliAt i (pauliOfFin3 c) * pauliAt j (pauliOfFin3 c)) := by
          rw [pauliAt_mul_same, pauliAt_mul_same, tensorOp_mul, pauliAt_mul_pauliAt_of_ne hij]
          ext x y
          simp only [tensorOp_apply, pauliStringOp, Matrix.neg_apply]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have hj_mem : j ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem,
              ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
          have hrest :
              ∏ k ∈ (Finset.univ.erase i).erase j,
                (Function.update (fun _ : V ↦ (1 : Matrix Bool Bool ℂ)) i
                    (pauliMatrix (pauliOfFin3 a) * pauliMatrix (pauliOfFin3 b)) k *
                  Function.update (fun _ : V ↦ (1 : Matrix Bool Bool ℂ)) j
                    (pauliMatrix (pauliOfFin3 a) * pauliMatrix (pauliOfFin3 b)) k)
                  (x k) (y k) =
              ∏ k ∈ (Finset.univ.erase i).erase j,
                pauliMatrix (Function.update
                  (Function.update (fun _ : V ↦ PauliType.I) j (pauliOfFin3 c))
                  i (pauliOfFin3 c) k) (x k) (y k) := by
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [hki, hkj]
          rw [hrest]
          have hsite :
              (pauliMatrix (pauliOfFin3 a) * pauliMatrix (pauliOfFin3 b)) (x i) (y i) *
                (pauliMatrix (pauliOfFin3 a) * pauliMatrix (pauliOfFin3 b)) (x j) (y j) =
              -(pauliMatrix (pauliOfFin3 c) (x i) (y i) *
                pauliMatrix (pauliOfFin3 c) (x j) (y j)) := by
            have hmul_eq :
                pauliMatrix (pauliOfFin3 a) * pauliMatrix (pauliOfFin3 b) =
                  Complex.I • pauliMatrix (pauliOfFin3 c) ∨
                pauliMatrix (pauliOfFin3 a) * pauliMatrix (pauliOfFin3 b) =
                  (-Complex.I) • pauliMatrix (pauliOfFin3 c) := by
              fin_cases a <;> fin_cases b <;> fin_cases c <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl hac
                | exact absurd rfl hbc
                | exact Or.inl pauliX_mul_pauliY_eq
                | exact Or.inr pauliX_mul_pauliZ_eq
                | exact Or.inr pauliY_mul_pauliX_eq
                | exact Or.inl pauliY_mul_pauliZ_eq
                | exact Or.inl pauliZ_mul_pauliX_eq
                | exact Or.inr pauliZ_mul_pauliY_eq
            rcases hmul_eq with h | h <;> rw [h]
            · simp only [Matrix.smul_apply, smul_eq_mul]
              calc Complex.I * pauliMatrix (pauliOfFin3 c) (x i) (y i) *
                    (Complex.I * pauliMatrix (pauliOfFin3 c) (x j) (y j))
                  = (Complex.I * Complex.I) *
                    (pauliMatrix (pauliOfFin3 c) (x i) (y i) *
                      pauliMatrix (pauliOfFin3 c) (x j) (y j)) := by ring
                _ = -(pauliMatrix (pauliOfFin3 c) (x i) (y i) *
                      pauliMatrix (pauliOfFin3 c) (x j) (y j)) := by
                    rw [Complex.I_mul_I]; ring
            · simp only [Matrix.smul_apply, smul_eq_mul]
              calc (-Complex.I) * pauliMatrix (pauliOfFin3 c) (x i) (y i) *
                    ((-Complex.I) * pauliMatrix (pauliOfFin3 c) (x j) (y j))
                  = (Complex.I * Complex.I) *
                    (pauliMatrix (pauliOfFin3 c) (x i) (y i) *
                      pauliMatrix (pauliOfFin3 c) (x j) (y j)) := by ring
                _ = -(pauliMatrix (pauliOfFin3 c) (x i) (y i) *
                      pauliMatrix (pauliOfFin3 c) (x j) (y j)) := by
                    rw [Complex.I_mul_I]; ring
          simp only [Function.update_self, Function.update_of_ne hij.symm,
            Function.update_of_ne hij, mul_one, one_mul]
          rw [← mul_assoc, hsite]
          ring

/-- `H_{ij}` is an orthogonal projection: `H_{ij} * H_{ij} = H_{ij}` for `i ≠ j`. -/
theorem qmcEdgeTerm_mul_self {i j : V} (hij : i ≠ j) :
    qmcEdgeTerm i j * qmcEdgeTerm i j = qmcEdgeTerm i j := by
  let XX := pauliAt i .X * pauliAt j .X
  let YY := pauliAt i .Y * pauliAt j .Y
  let ZZ := pauliAt i .Z * pauliAt j .Z
  have hXX : XX * XX = 1 := by
    dsimp [XX]
    rw [mul_assoc, ← mul_assoc (pauliAt j .X), (pauliAt_commute_of_ne hij.symm .X .X).eq,
        mul_assoc, pauliAt_mul_self, mul_one, pauliAt_mul_self]
  have hYY : YY * YY = 1 := by
    dsimp [YY]
    rw [mul_assoc, ← mul_assoc (pauliAt j .Y), (pauliAt_commute_of_ne hij.symm .Y .Y).eq,
        mul_assoc, pauliAt_mul_self, mul_one, pauliAt_mul_self]
  have hZZ : ZZ * ZZ = 1 := by
    dsimp [ZZ]
    rw [mul_assoc, ← mul_assoc (pauliAt j .Z), (pauliAt_commute_of_ne hij.symm .Z .Z).eq,
        mul_assoc, pauliAt_mul_self, mul_one, pauliAt_mul_self]
  have hXY : XX * YY = -ZZ :=
    pauliPair_mul_pauliPair_of_ne hij (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have hYX : YY * XX = -ZZ :=
    pauliPair_mul_pauliPair_of_ne hij (a := 1) (b := 0) (c := 2) (by decide) (by decide) (by decide)
  have hYZ : YY * ZZ = -XX :=
    pauliPair_mul_pauliPair_of_ne hij (a := 1) (b := 2) (c := 0) (by decide) (by decide) (by decide)
  have hZY : ZZ * YY = -XX :=
    pauliPair_mul_pauliPair_of_ne hij (a := 2) (b := 1) (c := 0) (by decide) (by decide) (by decide)
  have hZX : ZZ * XX = -YY :=
    pauliPair_mul_pauliPair_of_ne hij (a := 2) (b := 0) (c := 1) (by decide) (by decide) (by decide)
  have hXZ : XX * ZZ = -YY :=
    pauliPair_mul_pauliPair_of_ne hij (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide)
  change (((1 / 4 : ℝ) : ℂ) • (1 - XX - YY - ZZ)) *
      (((1 / 4 : ℝ) : ℂ) • (1 - XX - YY - ZZ)) =
    ((1 / 4 : ℝ) : ℂ) • (1 - XX - YY - ZZ)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hexp : (1 - XX - YY - ZZ) * (1 - XX - YY - ZZ) = (4 : ℂ) • (1 - XX - YY - ZZ) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hXX, hYY, hZZ, hXY, hYX, hYZ, hZY, hZX, hXZ]
    ext x y
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexp, smul_smul]
  congr 1
  norm_num

/-- Every local term `H_{ij}` is positive semidefinite for `i ≠ j`. -/
theorem qmcEdgeTerm_posSemidef {i j : V} (hij : i ≠ j) : (qmcEdgeTerm i j).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (qmcEdgeTerm i j)
  rwa [(qmcEdgeTerm_isHermitian hij).eq, qmcEdgeTerm_mul_self hij] at h

/-- On a 2-qubit system (`Bool`), `H_{false, true}` is the projector onto the singlet state
`(|01⟩ - |10⟩) / √2` (`main.tex:65-66`). -/
theorem qmcEdgeTerm_eq_singlet_proj :
    let s : (Bool → Bool) → ℂ := fun x ↦
      if x false = false ∧ x true = true then (1 : ℂ)
      else if x false = true ∧ x true = false then (-1 : ℂ) else 0
    qmcEdgeTerm (V := Bool) false true =
      ((1 / 2 : ℝ) : ℂ) • Matrix.of fun x y ↦ s x * star (s y) := by
  intro s
  unfold qmcEdgeTerm
  rw [pauliAt_mul_pauliAt_of_ne (by decide : (false : Bool) ≠ true) .X .X,
      pauliAt_mul_pauliAt_of_ne (by decide : (false : Bool) ≠ true) .Y .Y,
      pauliAt_mul_pauliAt_of_ne (by decide : (false : Bool) ≠ true) .Z .Z]
  ext x y
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
    pauliStringOp, tensorOp_apply, Fintype.prod_bool, Function.update_self,
    Function.update_of_ne (by decide : (true : Bool) ≠ false), smul_eq_mul]
  have hxy : x = y ↔ x false = y false ∧ x true = y true := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; ext b; cases b <;> assumption
  simp only [hxy]
  cases hx0 : x false <;> cases hx1 : x true <;> cases hy0 : y false <;> cases hy1 : y true <;>
    simp [s, pauliMatrix, hx0, hx1, hy0, hy1] <;> norm_num

/-- The Quantum Max Cut Hamiltonian `H = ∑_{(i,j) ∈ E} w_{ij} H_{ij}` on a weighted simple graph
`(G, w)` (Definition 2, `main.tex:96-102`). -/
noncomputable def qmcHamiltonian (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) : Matrix (V → Bool) (V → Bool) ℂ :=
  ∑ e ∈ G.edgeFinset, (w e : ℂ) • qmcEdgeTermSym2 e

/-- The Quantum Max Cut Hamiltonian is Hermitian. -/
theorem qmcHamiltonian_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) : (qmcHamiltonian G w).IsHermitian := by
  rw [Matrix.IsHermitian, qmcHamiltonian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := G.ne_of_adj (G.mem_edgeFinset.mp he)
    rw [qmcEdgeTermSym2_mk hij, Matrix.conjTranspose_smul, (qmcEdgeTerm_isHermitian hij).eq]
    simp

/-- The Quantum Max Cut Hamiltonian is positive semidefinite when all edge weights are
nonnegative. -/
theorem qmcHamiltonian_posSemidef (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    (qmcHamiltonian G w).PosSemidef := by
  unfold qmcHamiltonian
  refine Finset.sum_induction _ (fun M : Matrix (V → Bool) (V → Bool) ℂ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := G.ne_of_adj (G.mem_edgeFinset.mp he)
    rw [qmcEdgeTermSym2_mk hij]
    have hnn : (0 : ℂ) ≤ (w s(i, j) : ℂ) := by
      exact_mod_cast hw s(i, j) he
    exact (qmcEdgeTerm_posSemidef hij).smul hnn

/-- Expected energy `Re ⟨φ | H | φ⟩` of a quantum state `φ` with respect to a matrix `H`. -/
noncomputable def stateEnergy (H : Matrix (V → Bool) (V → Bool) ℂ)
    (φ : EuclideanSpace ℂ (V → Bool)) : ℝ :=
  Complex.re ⟪φ, Matrix.toEuclideanLin H φ⟫_ℂ

/-- Evaluating `stateEnergy` on a local Quantum Max Cut term `H_{ij}`. -/
theorem stateEnergy_qmcEdgeTerm (i j : V) (φ : EuclideanSpace ℂ (V → Bool)) :
    stateEnergy (qmcEdgeTerm i j) φ =
      (1 / 4 : ℝ) *
        (Complex.re ⟪φ, Matrix.toEuclideanLin (1 : Matrix (V → Bool) (V → Bool) ℂ) φ⟫_ℂ
          - Complex.re ⟪φ, Matrix.toEuclideanLin (pauliAt i .X * pauliAt j .X) φ⟫_ℂ
          - Complex.re ⟪φ, Matrix.toEuclideanLin (pauliAt i .Y * pauliAt j .Y) φ⟫_ℂ
          - Complex.re ⟪φ, Matrix.toEuclideanLin (pauliAt i .Z * pauliAt j .Z) φ⟫_ℂ) := by
  unfold stateEnergy qmcEdgeTerm
  simp only [map_smul, LinearMap.smul_apply, inner_smul_right, map_sub, LinearMap.sub_apply,
    inner_sub_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re]

/-- Explicit coordinate formula for `⟪φ, H φ⟫_ℂ`. -/
theorem inner_toEuclideanLin_eq_dotProduct (H : Matrix (V → Bool) (V → Bool) ℂ)
    (φ : EuclideanSpace ℂ (V → Bool)) :
    ⟪φ, Matrix.toEuclideanLin H φ⟫_ℂ = star φ.ofLp ⬝ᵥ (H *ᵥ φ.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- For a Hermitian matrix `H`, `⟨φ | H | φ⟩` is real. -/
theorem inner_toEuclideanLin_eq_ofReal_stateEnergy {H : Matrix (V → Bool) (V → Bool) ℂ}
    (hH : H.IsHermitian) (φ : EuclideanSpace ℂ (V → Bool)) :
    ⟪φ, Matrix.toEuclideanLin H φ⟫_ℂ = (stateEnergy H φ : ℂ) := by
  have hconj : star ⟪φ, Matrix.toEuclideanLin H φ⟫_ℂ = ⟪φ, Matrix.toEuclideanLin H φ⟫_ℂ := by
    calc star ⟪φ, Matrix.toEuclideanLin H φ⟫_ℂ
        = ⟪Matrix.toEuclideanLin H φ, φ⟫_ℂ := inner_conj_symm _ _
      _ = ⟪φ, Matrix.toEuclideanLin Hᴴ φ⟫_ℂ := by
          rw [← Matrix.toEuclideanCLM_apply, ← ContinuousLinearMap.adjoint_inner_right,
              Matrix.adjoint_toEuclideanCLM, Matrix.toEuclideanCLM_apply]
      _ = ⟪φ, Matrix.toEuclideanLin H φ⟫_ℂ := by rw [hH.eq]
  exact (Complex.conj_eq_iff_re.mp hconj).symm

/-- Energy of `H = ∑ w_e H_e` decomposes linearly across edges. -/
theorem stateEnergy_qmcHamiltonian (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (φ : EuclideanSpace ℂ (V → Bool)) :
    stateEnergy (qmcHamiltonian G w) φ =
      ∑ e ∈ G.edgeFinset, w e * stateEnergy (qmcEdgeTermSym2 e) φ := by
  unfold stateEnergy qmcHamiltonian
  simp only [map_sum, LinearMap.sum_apply, inner_sum, map_smul, LinearMap.smul_apply,
    inner_smul_right, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- For a positive semidefinite matrix `H`, the state energy is nonnegative. -/
theorem stateEnergy_nonneg_of_posSemidef {H : Matrix (V → Bool) (V → Bool) ℂ}
    (hH : H.PosSemidef) (φ : EuclideanSpace ℂ (V → Bool)) : 0 ≤ stateEnergy H φ := by
  unfold stateEnergy
  rw [inner_toEuclideanLin_eq_dotProduct]
  exact hH.re_dotProduct_nonneg φ.ofLp

/-- The maximum eigenvalue `OPT := λ_max(H)` of the Quantum Max Cut Hamiltonian
(Definition 2, `main.tex:101`). -/
noncomputable def qmcOpt (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (qmcHamiltonian_isHermitian G w).eigenvalues

/-- Every eigenvalue of `H` is at most `qmcOpt G w`. -/
theorem eigenvalue_le_qmcOpt (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (k : V → Bool) :
    (qmcHamiltonian_isHermitian G w).eigenvalues k ≤ qmcOpt G w :=
  Finset.le_sup' (qmcHamiltonian_isHermitian G w).eigenvalues (Finset.mem_univ k)

/-- Every unit quantum state `φ` (`‖φ‖ = 1`) has energy at most `OPT = λ_max(H)`. -/
theorem stateEnergy_le_qmcOpt (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (φ : EuclideanSpace ℂ (V → Bool)) (hφ : ‖φ‖ = 1) :
    stateEnergy (qmcHamiltonian G w) φ ≤ qmcOpt G w := by
  set hH := qmcHamiltonian_isHermitian G w
  set b := hH.eigenvectorBasis
  have hrepr : ∑ j, b.repr φ j • b j = φ := b.sum_repr φ
  have hinner := hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun j ↦ b.repr φ j)
  rw [hrepr] at hinner
  have hnorm_sq : ∑ j : V → Bool, ‖b.repr φ j‖ ^ 2 = 1 := by
    have h := b.repr.norm_map φ
    rw [hφ] at h
    have hsq : ‖b.repr φ‖ ^ 2 = 1 := by rw [h]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq
    exact hsq
  unfold stateEnergy
  rw [hinner, Complex.re_sum]
  calc ∑ j : V → Bool, ((hH.eigenvalues j : ℂ) * (‖b.repr φ j‖ : ℂ) ^ 2).re
      = ∑ j : V → Bool, hH.eigenvalues j * ‖b.repr φ j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcast : (hH.eigenvalues j : ℂ) * (‖b.repr φ j‖ : ℂ) ^ 2 =
            ((hH.eigenvalues j * ‖b.repr φ j‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.ofReal_re]
    _ ≤ ∑ j : V → Bool, qmcOpt G w * ‖b.repr φ j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (eigenvalue_le_qmcOpt G w j) (sq_nonneg _)
    _ = qmcOpt G w * ∑ j : V → Bool, ‖b.repr φ j‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = qmcOpt G w := by rw [hnorm_sq, mul_one]

/-- There exists a unit quantum state `φ` achieving `⟨φ | H | φ⟩ = OPT = λ_max(H)`. -/
theorem exists_unit_state_stateEnergy_eq_qmcOpt (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) :
    ∃ φ : EuclideanSpace ℂ (V → Bool),
      ‖φ‖ = 1 ∧ stateEnergy (qmcHamiltonian G w) φ = qmcOpt G w := by
  set hH := qmcHamiltonian_isHermitian G w
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hH.eigenvalues
  refine ⟨hH.eigenvectorBasis k, hH.eigenvectorBasis.orthonormal.1 k, ?_⟩
  unfold stateEnergy
  rw [hH.toEuclideanLin_eigenvectorBasis k, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 k]
  simp [qmcOpt, hk]

/-- When edge weights are nonnegative, `0 ≤ qmcOpt G w`. -/
theorem qmcOpt_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) : 0 ≤ qmcOpt G w := by
  obtain ⟨φ, -, hφ⟩ := exists_unit_state_stateEnergy_eq_qmcOpt G w
  rw [← hφ]
  exact stateEnergy_nonneg_of_posSemidef (qmcHamiltonian_posSemidef G w hw) φ

end MultiQubit

end Papers.arxiv_2209_00789
