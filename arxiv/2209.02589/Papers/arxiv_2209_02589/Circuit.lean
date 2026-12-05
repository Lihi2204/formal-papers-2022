module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbie King, "An Improved Approximation
   Algorithm for Quantum Max-Cut", arXiv:2209.02589, https://arxiv.org/abs/2209.02589, DOI:
   https://doi.org/10.22331/q-2023-11-09-1180. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02589.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Commuting Anshu–Gosset–Morenz Quantum Circuits (`arXiv:2209.02589`, Section 4)

This module formalizes the general commuting 2-qubit quantum circuit machinery from Section 4 and
Appendix A of Robbie King, *An Improved Approximation Algorithm for Quantum Max-Cut*
(`arXiv:2209.02589`):

- Closed-form matrix exponential `NormedSpace.exp ((θ * I : ℂ) • A) = cos θ • 1 + (I * sin θ) • A`
  for involutions `A^2 = 1`, unitarity, and Heisenberg conjugation identities.
- Right-handed Pauli triples `PauliTriple` and `pauliTripleOfBloch` constructed from unit
  orthogonal Bloch vectors via the 3D cross product `cross3`.
- Order-independent commuting circuit unitaries `circuitUnitaryOfSet` and `circuitUnitary` defined
  via the matrix exponential of the commuting generator sum.
- Universal Heisenberg eigenoperator conjugation `U† (V_i ± i Q_i) U` and exact arbitrary-graph
  product-state expectation values `circuitUnitaryOfSet_expect_all_ops` (explicitly tracking
  common neighbors `C = K ∩ L`), plus single-edge conjugation rules for `P_i Q_j`, `Q_i P_j`,
  `V_i V_j`, and `Q_i Q_j`.
-/

public section

open Matrix Complex Finset
open scoped ComplexConjugate

namespace Papers.arxiv_2209_02589

/-! ### Matrix exponential of `i θ A` for an involution `A` (`A * A = 1`) -/

section InvolutionExp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed-form exponential `exp(i θ A) = cos θ · I + i sin θ · A` for any involution `A^2 = 1`. -/
theorem matrix_exp_I_smul_involution (A : Matrix ι ι ℂ) (hA : A * A = 1) (θ : ℝ) :
    NormedSpace.exp (((θ : ℂ) * I) • A) =
      (Real.cos θ : ℂ) • (1 : Matrix ι ι ℂ) + (I * (Real.sin θ : ℂ)) • A := by
  let Pp : Matrix ι ι ℂ := (1 / 2 : ℂ) • (1 + A)
  let Pm : Matrix ι ι ℂ := (1 / 2 : ℂ) • (1 - A)
  have hsum : Pp + Pm = 1 := by
    simp only [Pp, Pm, ← smul_add]
    have h1 : (1 : Matrix ι ι ℂ) + A + (1 - A) = (2 : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext x y; simp; ring
    rw [h1, smul_smul]
    norm_num
  have hsub : Pp - Pm = A := by
    simp only [Pp, Pm, ← smul_sub]
    have h1 : (1 : Matrix ι ι ℂ) + A - (1 - A) = (2 : ℂ) • A := by
      ext x y; simp; ring
    rw [h1, smul_smul]
    norm_num
  have hPpp : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one, hA]
    ext x y; simp; ring
  have hPmm : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one, hA]
    ext x y; simp; ring
  have hPpm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub, one_mul, mul_one, hA]
    ext x y; simp; ring
  have hPmp : Pm * Pp = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_add, one_mul, mul_one, hA]
    ext x y; simp; ring
  have hpow : ∀ k : ℕ, (((θ : ℂ) * I) • A) ^ k =
      (((θ : ℂ) * I) ^ k) • Pp + ((-((θ : ℂ) * I)) ^ k) • Pm := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_smul, hsum]
    | succ k ih =>
      rw [pow_succ, ih]
      have hAp : ((θ : ℂ) * I) • A = (((θ : ℂ) * I) • Pp) + ((-((θ : ℂ) * I)) • Pm) := by
        rw [← hsub, smul_sub, sub_eq_add_neg, ← neg_smul]
      rw [hAp]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPpp, hPpm, hPmp,
        hPmm, smul_zero, add_zero, zero_add]
      congr 1
      · rw [mul_comm, ← pow_succ]
      · rw [mul_comm, ← pow_succ]
  ext x y
  have hser := Matrix.exp_series_hasSum_exp_apply (((θ : ℂ) * I) • A) x y
  have hexp1 : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * ((θ : ℂ) * I) ^ k) * Pp x y)
      (Complex.exp ((θ : ℂ) * I) * Pp x y) := by
    have h1 : HasSum (fun k : ℕ ↦ ((θ : ℂ) * I) ^ k / k.factorial) (Complex.exp ((θ : ℂ) * I)) := by
      simpa [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div] using
        NormedSpace.expSeries_div_hasSum_exp ((θ : ℂ) * I)
    exact (h1.mul_right (Pp x y)).congr_fun fun k ↦ by ring
  have hexp2 : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * (-((θ : ℂ) * I)) ^ k) * Pm x y)
      (Complex.exp (-((θ : ℂ) * I)) * Pm x y) := by
    have h2 : HasSum (fun k : ℕ ↦ (-((θ : ℂ) * I)) ^ k / k.factorial)
        (Complex.exp (-((θ : ℂ) * I))) := by
      simpa [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div] using
        NormedSpace.expSeries_div_hasSum_exp (-((θ : ℂ) * I))
    exact (h2.mul_right (Pm x y)).congr_fun fun k ↦ by ring
  have hcomb : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((((θ : ℂ) * I) • A) ^ k) x y)
      (Complex.exp ((θ : ℂ) * I) * Pp x y + Complex.exp (-((θ : ℂ) * I)) * Pm x y) := by
    refine (hexp1.add hexp2).congr_fun fun k ↦ ?_
    rw [hpow k, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      Rat.smul_def]
    push_cast
    ring
  have heq : NormedSpace.exp (((θ : ℂ) * I) • A) x y =
      Complex.exp ((θ : ℂ) * I) * Pp x y + Complex.exp (-((θ : ℂ) * I)) * Pm x y :=
    hser.unique hcomb
  rw [heq]
  have he1 : Complex.exp ((θ : ℂ) * I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (θ : ℂ)
  have he2 : Complex.exp (-((θ : ℂ) * I)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
    have hneg : -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [hneg]
    simpa [Complex.ofReal_cos, Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
      using Complex.exp_mul_I ((-θ : ℝ) : ℂ)
  rw [he1, he2]
  simp only [Pp, Pm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem matrix_exp_I_smul_conjTranspose (A : Matrix ι ι ℂ) (hH : A.IsHermitian) (θ : ℝ) :
    (NormedSpace.exp (((θ : ℂ) * I) • A))ᴴ = NormedSpace.exp ((((-θ : ℝ) : ℂ) * I) • A) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  congr 1
  simp

theorem matrix_exp_I_smul_mem_unitaryGroup (A : Matrix ι ι ℂ) (hH : A.IsHermitian) (θ : ℝ) :
    NormedSpace.exp (((θ : ℂ) * I) • A) ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hneg : (((-θ : ℝ) : ℂ) * I) • A = -(((θ : ℂ) * I) • A) := by
    push_cast; rw [neg_mul, neg_smul]
  rw [matrix_exp_I_smul_conjTranspose A hH θ, hneg]
  exact Matrix.exp_mul_exp_neg (((θ : ℂ) * I) • A)

theorem conj_involution_exp_comm (A B : Matrix ι ι ℂ) (hH : A.IsHermitian) (hA : A * A = 1)
    (hcomm : A * B = B * A) (θ : ℝ) :
    (NormedSpace.exp (((θ : ℂ) * I) • A))ᴴ * B * NormedSpace.exp (((θ : ℂ) * I) • A) = B := by
  have hcommU : NormedSpace.exp (((θ : ℂ) * I) • A) * B =
      B * NormedSpace.exp (((θ : ℂ) * I) • A) := by
    rw [matrix_exp_I_smul_involution A hA θ]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hcomm]
  have hU_left : (NormedSpace.exp (((θ : ℂ) * I) • A))ᴴ *
      NormedSpace.exp (((θ : ℂ) * I) • A) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (matrix_exp_I_smul_mem_unitaryGroup A hH θ)
  rw [mul_assoc, ← hcommU, ← mul_assoc, hU_left, one_mul]

theorem conj_involution_exp_anticomm (A B : Matrix ι ι ℂ) (hH : A.IsHermitian) (hA : A * A = 1)
    (hanti : A * B = -(B * A)) (θ : ℝ) :
    (NormedSpace.exp (((θ : ℂ) * I) • A))ᴴ * B * NormedSpace.exp (((θ : ℂ) * I) • A) =
      (Real.cos (2 * θ) : ℂ) • B - (I * (Real.sin (2 * θ) : ℂ)) • (A * B) := by
  rw [matrix_exp_I_smul_conjTranspose A hH θ, matrix_exp_I_smul_involution A hA (-θ),
    matrix_exp_I_smul_involution A hA θ]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul]
  have hBA : B * A = -(A * B) := by rw [hanti, neg_neg]
  have hABA : A * B * A = -B := by
    rw [mul_assoc, hBA, mul_neg, ← mul_assoc, hA, one_mul]
  have hcos2 : (Real.cos (2 * θ) : ℂ) = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 := by
    rw [Real.cos_two_mul']
    push_cast; ring
  have hsin2 : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    rw [Real.sin_two_mul]
    push_cast; ring
  rw [hcos2, hsin2]
  simp only [add_mul, mul_add, neg_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    smul_smul, hBA, hABA, smul_neg, neg_neg]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  have hI2 : I * I = -1 := I_mul_I
  linear_combination (Real.sin θ : ℂ) * (Real.sin θ : ℂ) * B x y * hI2

end InvolutionExp

/-! ### Local right-handed Pauli triples and 3D cross product -/

/-- The standard right-handed cross product on `Fin 3 → ℝ`. -/
def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem cross3_eq (a b : Fin 3 → ℝ) :
    cross3 a b = ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] := by rfl

theorem cross3_dotProduct_left (a b : Fin 3 → ℝ) : cross3 a b ⬝ᵥ a = 0 := by
  simp [cross3, dotProduct, Fin.sum_univ_three]; ring

theorem cross3_dotProduct_right (a b : Fin 3 → ℝ) : cross3 a b ⬝ᵥ b = 0 := by
  simp [cross3, dotProduct, Fin.sum_univ_three]; ring

theorem cross3_dotProduct_self {a b : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (hab : a ⬝ᵥ b = 0) : cross3 a b ⬝ᵥ cross3 a b = 1 := by
  simp only [dotProduct, Fin.sum_univ_three] at ha hb hab
  simp only [cross3, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  nlinarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]

theorem cross3_cross3_left {a b : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (hab : a ⬝ᵥ b = 0) :
    cross3 (cross3 a b) a = b := by
  simp only [dotProduct, Fin.sum_univ_three] at ha hab
  ext i
  fin_cases i
  · simp [cross3]; linear_combination b 0 * ha - a 0 * hab
  · simp [cross3]; linear_combination b 1 * ha - a 1 * hab
  · simp [cross3]; linear_combination b 2 * ha - a 2 * hab

theorem cross3_cross3_right {a b : Fin 3 → ℝ} (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) :
    cross3 b (cross3 a b) = a := by
  simp only [dotProduct, Fin.sum_univ_three] at hb hab
  ext i
  fin_cases i
  · simp [cross3]; linear_combination a 0 * hb - b 0 * hab
  · simp [cross3]; linear_combination a 1 * hb - b 1 * hab
  · simp [cross3]; linear_combination a 2 * hb - b 2 * hab

/-- Product of two Pauli operators `(\vec{a}\cdot\vec{\sigma})(\vec{b}\cdot\vec{\sigma}) =
(\vec{a}\cdot\vec{b}) I + i (\vec{a}\times\vec{b})\cdot\vec{\sigma}`. -/
theorem pauli_mul_pauli_eq (a b : Fin 3 → ℝ) :
    TauCeti.pauli a * TauCeti.pauli b =
      ((a ⬝ᵥ b : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + I • TauCeti.pauli (cross3 a b) := by
  rw [pauli_eq_linear_comb a, pauli_eq_linear_comb b, pauli_eq_linear_comb (cross3 a b)]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliX_mul_self,
    pauliY_mul_self, pauliZ_mul_self, pauliX_mul_pauliY, pauliY_mul_pauliX, pauliY_mul_pauliZ,
    pauliZ_mul_pauliY, pauliZ_mul_pauliX, pauliX_mul_pauliZ, dotProduct, Fin.sum_univ_three,
    cross3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX_apply, pauliY_apply, pauliZ_apply] <;> ring

/-- A right-handed single-qubit Pauli triple `(P, Q, V)` (e.g. `P = n·σ`, `Q = (v×n)·σ`, `V = v·σ`)
satisfies `P^2 = Q^2 = V^2 = 1`, `P Q = i V`, `Q V = i P`, `V P = i Q`. -/
structure PauliTriple where
  /-- The generator axis operator `P = \vec{n}\cdot\vec{\sigma}`. -/
  P : Matrix (Fin 2) (Fin 2) ℂ
  /-- The transverse axis operator `Q = \vec{m}\cdot\vec{\sigma}`. -/
  Q : Matrix (Fin 2) (Fin 2) ℂ
  /-- The Bloch-state axis operator `V = \vec{v}\cdot\vec{\sigma}`. -/
  V : Matrix (Fin 2) (Fin 2) ℂ
  /-- Hermiticity of `P`. -/
  P_herm : P.IsHermitian
  /-- Hermiticity of `Q`. -/
  Q_herm : Q.IsHermitian
  /-- Hermiticity of `V`. -/
  V_herm : V.IsHermitian
  /-- Involution property `P^2 = 1`. -/
  P_sq : P * P = 1
  /-- Involution property `Q^2 = 1`. -/
  Q_sq : Q * Q = 1
  /-- Involution property `V^2 = 1`. -/
  V_sq : V * V = 1
  /-- Right-handed product `P Q = i V`. -/
  P_mul_Q : P * Q = I • V
  /-- Right-handed product `Q V = i P`. -/
  Q_mul_V : Q * V = I • P
  /-- Right-handed product `V P = i Q`. -/
  V_mul_P : V * P = I • Q

theorem PauliTriple.Q_mul_P (T : PauliTriple) : T.Q * T.P = -(I • T.V) := by
  have h := congrArg Matrix.conjTranspose T.P_mul_Q
  rw [Matrix.conjTranspose_mul, T.P_herm.eq, T.Q_herm.eq, Matrix.conjTranspose_smul,
    Complex.star_def, conj_I, T.V_herm.eq, neg_smul] at h
  exact h

theorem PauliTriple.P_mul_V (T : PauliTriple) : T.P * T.V = -(I • T.Q) := by
  have h := congrArg Matrix.conjTranspose T.V_mul_P
  rw [Matrix.conjTranspose_mul, T.P_herm.eq, T.V_herm.eq, Matrix.conjTranspose_smul,
    Complex.star_def, conj_I, T.Q_herm.eq, neg_smul] at h
  exact h

/-- Construct a `PauliTriple` from unit orthogonal Bloch vectors `v, n ∈ S²` via `m = v × n`. -/
noncomputable def pauliTripleOfBloch {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (hvn : n ⬝ᵥ v = 0) : PauliTriple where
  P := TauCeti.pauli n
  Q := TauCeti.pauli (cross3 v n)
  V := TauCeti.pauli v
  P_herm := TauCeti.isHermitian_pauli n
  Q_herm := TauCeti.isHermitian_pauli (cross3 v n)
  V_herm := TauCeti.isHermitian_pauli v
  P_sq := by
    rw [pauli_mul_pauli_eq, hn]
    have h0 : cross3 n n = 0 := by ext i; fin_cases i <;> simp [cross3] <;> ring
    rw [h0, map_zero, smul_zero, add_zero, Complex.ofReal_one, one_smul]
  Q_sq := by
    have hvn' : v ⬝ᵥ n = 0 := by rw [dotProduct_comm, hvn]
    rw [pauli_mul_pauli_eq, cross3_dotProduct_self hv hn hvn']
    have h0 : cross3 (cross3 v n) (cross3 v n) = 0 := by
      ext i; fin_cases i <;> simp [cross3] <;> ring
    rw [h0, map_zero, smul_zero, add_zero, Complex.ofReal_one, one_smul]
  V_sq := by
    rw [pauli_mul_pauli_eq, hv]
    have h0 : cross3 v v = 0 := by ext i; fin_cases i <;> simp [cross3] <;> ring
    rw [h0, map_zero, smul_zero, add_zero, Complex.ofReal_one, one_smul]
  P_mul_Q := by
    have hvn' : v ⬝ᵥ n = 0 := by rw [dotProduct_comm, hvn]
    rw [pauli_mul_pauli_eq, dotProduct_comm, cross3_dotProduct_right, Complex.ofReal_zero,
      zero_smul, zero_add, cross3_cross3_right hn hvn']
  Q_mul_V := by
    have hvn' : v ⬝ᵥ n = 0 := by rw [dotProduct_comm, hvn]
    rw [pauli_mul_pauli_eq, cross3_dotProduct_left, Complex.ofReal_zero, zero_smul, zero_add,
      cross3_cross3_left hv hvn']
  V_mul_P := by
    have hvn' : v ⬝ᵥ n = 0 := by rw [dotProduct_comm, hvn]
    rw [pauli_mul_pauli_eq, hvn', Complex.ofReal_zero, zero_smul, zero_add]

theorem pauliTripleOfBloch_P {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (hvn : n ⬝ᵥ v = 0) : (pauliTripleOfBloch hv hn hvn).P = TauCeti.pauli n := by rfl

theorem pauliTripleOfBloch_Q {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (hvn : n ⬝ᵥ v = 0) : (pauliTripleOfBloch hv hn hvn).Q = TauCeti.pauli (cross3 v n) := by rfl

theorem pauliTripleOfBloch_V {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (hvn : n ⬝ᵥ v = 0) : (pauliTripleOfBloch hv hn hvn).V = TauCeti.pauli v := by rfl

/-! ### Commuting AGM circuit unitary and universal Heisenberg conjugation -/

section CommutingCircuit

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two-qubit generator `P_i ⊗ P_j` lifted to unordered pairs `Sym2 V` (zero on diagonal pairs). -/
noncomputable def edgePauli (P : V → Matrix (Fin 2) (Fin 2) ℂ) :
    Sym2 V → Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  Sym2.lift ⟨fun i j ↦ if i = j then 0 else twoQubitOp i j (P i) (P j), fun i j ↦ by
    by_cases h : i = j
    · subst h; simp
    · simp only [h, Ne.symm h, ite_false, twoQubitOp_eq_mul, singleQubitOp_comm h]⟩

theorem edgePauli_mk (P : V → Matrix (Fin 2) (Fin 2) ℂ) {i j : V} (hij : i ≠ j) :
    edgePauli P s(i, j) = twoQubitOp i j (P i) (P j) := by
  simp [edgePauli, hij]

theorem edgePauli_isHermitian {P : V → Matrix (Fin 2) (Fin 2) ℂ}
    (hH : ∀ k, (P k).IsHermitian) (e : Sym2 V) : (edgePauli P e).IsHermitian := by
  induction e using Sym2.ind with
  | _ i j =>
    by_cases h : i = j
    · subst h; simp [edgePauli, isHermitian_zero]
    · rw [edgePauli_mk P h, Matrix.IsHermitian, twoQubitOp_conjTranspose h, (hH i).eq, (hH j).eq]

theorem edgePauli_mul_self {P : V → Matrix (Fin 2) (Fin 2) ℂ}
    (hsq : ∀ k, P k * P k = 1) {e : Sym2 V} (he : ¬ e.IsDiag) :
    edgePauli P e * edgePauli P e = 1 := by
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := by simpa using he
    rw [edgePauli_mk P hij, twoQubitOp_eq_mul]
    calc
      singleQubitOp i (P i) * singleQubitOp j (P j) *
          (singleQubitOp i (P i) * singleQubitOp j (P j)) =
          (singleQubitOp i (P i) * singleQubitOp i (P i)) *
          (singleQubitOp j (P j) * singleQubitOp j (P j)) := by
        rw [mul_assoc, ← mul_assoc (singleQubitOp j (P j)), singleQubitOp_comm hij.symm,
          mul_assoc, ← mul_assoc]
      _ = 1 := by
        rw [singleQubitOp_mul_same, singleQubitOp_mul_same, hsq i, hsq j,
          singleQubitOp_one, singleQubitOp_one, mul_one]

/-- All edge generators `edgePauli P e₁` and `edgePauli P e₂` pairwise commute. -/
theorem edgePauli_comm (P : V → Matrix (Fin 2) (Fin 2) ℂ) (e₁ e₂ : Sym2 V) :
    edgePauli P e₁ * edgePauli P e₂ = edgePauli P e₂ * edgePauli P e₁ := by
  have hsingle (k : V) (e : Sym2 V) :
      singleQubitOp k (P k) * edgePauli P e = edgePauli P e * singleQubitOp k (P k) := by
    induction e using Sym2.ind with
    | _ i j =>
      by_cases hij : i = j
      · subst hij; simp [edgePauli]
      · rw [edgePauli_mk P hij, twoQubitOp_eq_mul]
        have hc (q : V) :
            singleQubitOp k (P k) * singleQubitOp q (P q) =
              singleQubitOp q (P q) * singleQubitOp k (P k) := by
          by_cases hkq : k = q
          · subst hkq; rfl
          · exact singleQubitOp_comm hkq _ _
        rw [← mul_assoc, hc i, mul_assoc, hc j, ← mul_assoc]
  induction e₁ using Sym2.ind with
  | _ i j =>
    by_cases hij : i = j
    · subst hij; simp [edgePauli]
    · rw [edgePauli_mk P hij, twoQubitOp_eq_mul, mul_assoc, hsingle j e₂, ← mul_assoc,
        hsingle i e₂, mul_assoc]

/-- The commuting two-qubit gate `exp(i θ_e P_{e₁} ⊗ P_{e₂})` on an edge `e`. -/
noncomputable def edgeGate (P : V → Matrix (Fin 2) (Fin 2) ℂ) (θ : Sym2 V → ℝ) (e : Sym2 V) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  NormedSpace.exp (((θ e : ℂ) * I) • edgePauli P e)

theorem edgeGate_eq (P : V → Matrix (Fin 2) (Fin 2) ℂ) (θ : Sym2 V → ℝ) (e : Sym2 V) :
    edgeGate P θ e = NormedSpace.exp (((θ e : ℂ) * I) • edgePauli P e) := by
  rfl

/-- The commuting quantum circuit unitary `∏_{e ∈ S} exp(i θ_e P_{e₁} ⊗ P_{e₂})` on a finite edge
set `S`, defined order-independently as `exp(∑_{e ∈ S} i θ_e P_{e₁} ⊗ P_{e₂})`. -/
noncomputable def circuitUnitaryOfSet (S : Finset (Sym2 V))
    (P : V → Matrix (Fin 2) (Fin 2) ℂ) (θ : Sym2 V → ℝ) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  NormedSpace.exp (∑ e ∈ S, ((θ e : ℂ) * I) • edgePauli P e)

/-- The full commuting AGM circuit unitary on a simple graph `G` (`main.tex:230, 274, 312`). -/
noncomputable def circuitUnitary (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : V → Matrix (Fin 2) (Fin 2) ℂ) (θ : Sym2 V → ℝ) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  circuitUnitaryOfSet G.edgeFinset P θ

theorem circuitUnitary_eq_ofSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : V → Matrix (Fin 2) (Fin 2) ℂ) (θ : Sym2 V → ℝ) :
    circuitUnitary G P θ = circuitUnitaryOfSet G.edgeFinset P θ := by
  rfl

theorem circuitUnitaryOfSet_empty (P : V → Matrix (Fin 2) (Fin 2) ℂ) (θ : Sym2 V → ℝ) :
    circuitUnitaryOfSet (∅ : Finset (Sym2 V)) P θ = 1 := by
  simp [circuitUnitaryOfSet, NormedSpace.exp_zero]

theorem circuitUnitaryOfSet_union {S T : Finset (Sym2 V)} (hST : Disjoint S T)
    (P : V → Matrix (Fin 2) (Fin 2) ℂ) (θ : Sym2 V → ℝ) :
    circuitUnitaryOfSet (S ∪ T) P θ =
      circuitUnitaryOfSet S P θ * circuitUnitaryOfSet T P θ := by
  unfold circuitUnitaryOfSet
  rw [Finset.sum_union hST]
  refine Matrix.exp_add_of_commute _ _ ?_
  change (∑ e ∈ S, ((θ e : ℂ) * I) • edgePauli P e) * (∑ f ∈ T, ((θ f : ℂ) * I) • edgePauli P f) =
    (∑ f ∈ T, ((θ f : ℂ) * I) • edgePauli P f) * (∑ e ∈ S, ((θ e : ℂ) * I) • edgePauli P e)
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  rw [mul_comm ((θ e : ℂ) * I) ((θ f : ℂ) * I), edgePauli_comm]

theorem circuitUnitaryOfSet_insert {S : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ S)
    (P : V → Matrix (Fin 2) (Fin 2) ℂ) (θ : Sym2 V → ℝ) :
    circuitUnitaryOfSet (insert e S) P θ = edgeGate P θ e * circuitUnitaryOfSet S P θ := by
  have hdisj : Disjoint ({e} : Finset (Sym2 V)) S := Finset.disjoint_singleton_left.mpr he
  have hunion : ({e} : Finset (Sym2 V)) ∪ S = insert e S := Finset.singleton_union e S
  rw [← hunion, circuitUnitaryOfSet_union hdisj]
  simp [circuitUnitaryOfSet, edgeGate]

theorem circuitUnitaryOfSet_mem_unitaryGroup (S : Finset (Sym2 V))
    {P : V → Matrix (Fin 2) (Fin 2) ℂ} (hH : ∀ k, (P k).IsHermitian) (θ : Sym2 V → ℝ) :
    circuitUnitaryOfSet S P θ ∈ unitaryGroup (V → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  unfold circuitUnitaryOfSet
  have hconj : (NormedSpace.exp (∑ e ∈ S, ((θ e : ℂ) * I) • edgePauli P e))ᴴ =
      NormedSpace.exp (-(∑ e ∈ S, ((θ e : ℂ) * I) • edgePauli P e)) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Matrix.conjTranspose_smul, (edgePauli_isHermitian hH e).eq, Complex.star_def]
    simp [neg_smul]
  rw [hconj]
  exact Matrix.exp_mul_exp_neg _

theorem circuitUnitary_mem_unitaryGroup (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : V → Matrix (Fin 2) (Fin 2) ℂ} (hH : ∀ k, (P k).IsHermitian) (θ : Sym2 V → ℝ) :
    circuitUnitary G P θ ∈ unitaryGroup (V → Fin 2) ℂ :=
  circuitUnitaryOfSet_mem_unitaryGroup G.edgeFinset hH θ

/-- The single-qubit exponential product `exp(∑_{w ∈ T} i α_w P_w)` equals the tensor product
`kronFamily` of `cos α_w · I + i sin α_w · P_w` on `T` and `I` outside `T`. -/
theorem exp_sum_singleQubitOp_eq_kronFamily (T : Finset V)
    {P : V → Matrix (Fin 2) (Fin 2) ℂ} (hsq : ∀ k, P k * P k = 1) (α : V → ℝ) :
    NormedSpace.exp (∑ w ∈ T, ((α w : ℂ) * I) • singleQubitOp w (P w)) =
      kronFamily fun k ↦
        if k ∈ T then (Real.cos (α k) : ℂ) • 1 + (I * (Real.sin (α k) : ℂ)) • P k else 1 := by
  induction T using Finset.induction_on with
  | empty =>
    simp [NormedSpace.exp_zero, kronFamily_one]
  | insert w s hw ih =>
    rw [Finset.sum_insert hw]
    have hcomm : Commute (((α w : ℂ) * I) • singleQubitOp w (P w))
        (∑ u ∈ s, ((α u : ℂ) * I) • singleQubitOp u (P u)) := by
      change _ * _ = _ * _
      simp only [Finset.mul_sum, Finset.sum_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hwu : w ≠ u := fun h ↦ hw (h ▸ hu)
      rw [mul_comm ((α w : ℂ) * I) ((α u : ℂ) * I), singleQubitOp_comm hwu]
    rw [Matrix.exp_add_of_commute _ _ hcomm, ih,
      matrix_exp_I_smul_involution (singleQubitOp w (P w))
        (by rw [singleQubitOp_mul_same, hsq w, singleQubitOp_one]) (α w)]
    have hsingle : (Real.cos (α w) : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) +
        (I * (Real.sin (α w) : ℂ)) • singleQubitOp w (P w) =
        singleQubitOp w ((Real.cos (α w) : ℂ) • 1 + (I * (Real.sin (α w) : ℂ)) • P w) := by
      rw [singleQubitOp_add, singleQubitOp_smul, singleQubitOp_smul, singleQubitOp_one]
    rw [hsingle, singleQubitOp_eq_kronFamily, kronFamily_mul]
    congr 1
    funext k
    by_cases hkw : k = w
    · subst hkw; simp [hw]
    · by_cases hks : k ∈ s <;> simp [hkw, hks]

/-- Single-edge Heisenberg conjugation of the eigenoperator `V_i + ε i Q_i` (`ε = ±1`)
by an incident edge gate `exp(i θ P_i P_w)`. -/
theorem edgeGate_conj_eigenOp {T : V → PauliTriple} {i w : V} (hiw : i ≠ w) (θ : ℝ)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i w (T i).P (T w).P))ᴴ *
        (singleQubitOp i (T i).V + ((ε : ℂ) * I) • singleQubitOp i (T i).Q) *
        NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i w (T i).P (T w).P) =
      NormedSpace.exp ((((2 * ε * θ : ℝ) : ℂ) * I) • singleQubitOp w (T w).P) *
        (singleQubitOp i (T i).V + ((ε : ℂ) * I) • singleQubitOp i (T i).Q) := by
  let A := twoQubitOp i w (T i).P (T w).P
  have hAH : A.IsHermitian := by
    rw [Matrix.IsHermitian, twoQubitOp_conjTranspose hiw, (T i).P_herm.eq, (T w).P_herm.eq]
  have hAsq : A * A = 1 := by
    have := edgePauli_mul_self (P := fun k ↦ (T k).P) (fun k ↦ (T k).P_sq)
      (e := s(i, w)) (by simpa using hiw)
    simpa [edgePauli_mk _ hiw, A] using this
  have hantiV : A * singleQubitOp i (T i).V = -(singleQubitOp i (T i).V * A) := by
    simp only [A, twoQubitOp_eq_mul]
    calc
      singleQubitOp i (T i).P * singleQubitOp w (T w).P * singleQubitOp i (T i).V =
          (singleQubitOp i (T i).P * singleQubitOp i (T i).V) * singleQubitOp w (T w).P := by
        rw [mul_assoc, singleQubitOp_comm hiw.symm, ← mul_assoc]
      _ = (-(singleQubitOp i (T i).V * singleQubitOp i (T i).P)) * singleQubitOp w (T w).P := by
        rw [singleQubitOp_mul_same, singleQubitOp_mul_same, (T i).P_mul_V, (T i).V_mul_P,
          singleQubitOp_neg]
      _ = -(singleQubitOp i (T i).V * (singleQubitOp i (T i).P * singleQubitOp w (T w).P)) := by
        rw [neg_mul, mul_assoc]
  have hantiQ : A * singleQubitOp i (T i).Q = -(singleQubitOp i (T i).Q * A) := by
    simp only [A, twoQubitOp_eq_mul]
    calc
      singleQubitOp i (T i).P * singleQubitOp w (T w).P * singleQubitOp i (T i).Q =
          (singleQubitOp i (T i).P * singleQubitOp i (T i).Q) * singleQubitOp w (T w).P := by
        rw [mul_assoc, singleQubitOp_comm hiw.symm, ← mul_assoc]
      _ = (-(singleQubitOp i (T i).Q * singleQubitOp i (T i).P)) * singleQubitOp w (T w).P := by
        rw [singleQubitOp_mul_same, singleQubitOp_mul_same, (T i).P_mul_Q, (T i).Q_mul_P,
          singleQubitOp_neg, neg_neg]
      _ = -(singleQubitOp i (T i).Q * (singleQubitOp i (T i).P * singleQubitOp w (T w).P)) := by
        rw [neg_mul, mul_assoc]
  have hAV : A * singleQubitOp i (T i).V =
      (-I) • (singleQubitOp w (T w).P * singleQubitOp i (T i).Q) := by
    simp only [A, twoQubitOp_eq_mul]
    calc
      singleQubitOp i (T i).P * singleQubitOp w (T w).P * singleQubitOp i (T i).V =
          singleQubitOp w (T w).P * (singleQubitOp i (T i).P * singleQubitOp i (T i).V) := by
        rw [singleQubitOp_comm hiw, mul_assoc]
      _ = (-I) • (singleQubitOp w (T w).P * singleQubitOp i (T i).Q) := by
        rw [singleQubitOp_mul_same, (T i).P_mul_V, ← neg_smul, singleQubitOp_smul, Matrix.mul_smul]
  have hAQ : A * singleQubitOp i (T i).Q =
      I • (singleQubitOp w (T w).P * singleQubitOp i (T i).V) := by
    simp only [A, twoQubitOp_eq_mul]
    calc
      singleQubitOp i (T i).P * singleQubitOp w (T w).P * singleQubitOp i (T i).Q =
          singleQubitOp w (T w).P * (singleQubitOp i (T i).P * singleQubitOp i (T i).Q) := by
        rw [singleQubitOp_comm hiw, mul_assoc]
      _ = I • (singleQubitOp w (T w).P * singleQubitOp i (T i).V) := by
        rw [singleQubitOp_mul_same, (T i).P_mul_Q, singleQubitOp_smul, Matrix.mul_smul]
  have hconjV := conj_involution_exp_anticomm A (singleQubitOp i (T i).V) hAH hAsq hantiV θ
  have hconjQ := conj_involution_exp_anticomm A (singleQubitOp i (T i).Q) hAH hAsq hantiQ θ
  have hLHS : (NormedSpace.exp (((θ : ℂ) * I) • A))ᴴ *
      (singleQubitOp i (T i).V + ((ε : ℂ) * I) • singleQubitOp i (T i).Q) *
      NormedSpace.exp (((θ : ℂ) * I) • A) =
      (NormedSpace.exp (((θ : ℂ) * I) • A))ᴴ * singleQubitOp i (T i).V *
        NormedSpace.exp (((θ : ℂ) * I) • A) +
      ((ε : ℂ) * I) • ((NormedSpace.exp (((θ : ℂ) * I) • A))ᴴ * singleQubitOp i (T i).Q *
        NormedSpace.exp (((θ : ℂ) * I) • A)) := by
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hLHS, hconjV, hconjQ, hAV, hAQ,
    matrix_exp_I_smul_involution (singleQubitOp w (T w).P)
      (by rw [singleQubitOp_mul_same, (T w).P_sq, singleQubitOp_one]) (2 * ε * θ)]
  have hcos : Real.cos (2 * ε * θ) = Real.cos (2 * θ) := by
    rcases hε with rfl | rfl
    · simp
    · simp [Real.cos_neg]
  have hsin : Real.sin (2 * ε * θ) = ε * Real.sin (2 * θ) := by
    rcases hε with rfl | rfl
    · simp
    · simp [Real.sin_neg]
  rw [hcos, hsin]
  have hI2 : I * I = -1 := I_mul_I
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, smul_sub]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rcases hε with rfl | rfl
  · simp only [Complex.ofReal_one]
    linear_combination
      (-(Real.sin (2 * θ) : ℂ) *
          (singleQubitOp w (T w).P * singleQubitOp i (T i).V) x y * I) * hI2
  · simp only [Complex.ofReal_neg, Complex.ofReal_one]
    linear_combination
      ((Real.sin (2 * θ) : ℂ) *
          (singleQubitOp w (T w).P * singleQubitOp i (T i).V) x y * I) * hI2

/-- Commutation of any two exponentials of commuting matrices. -/
private theorem matrix_exp_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (h : A * B = B * A) :
    NormedSpace.exp A * NormedSpace.exp B = NormedSpace.exp B * NormedSpace.exp A := by
  have h1 : Commute A B := h
  rw [← Matrix.exp_add_of_commute A B h1, add_comm, Matrix.exp_add_of_commute B A h1.symm]

/-- Universal Heisenberg conjugation of `V_i + ε i Q_i` (`ε = ±1`) by `circuitUnitaryOfSet S`
over any set `S` of non-diagonal edges. -/
theorem circuitUnitaryOfSet_conj_eigenOp (S : Finset (Sym2 V))
    (hS : ∀ e ∈ S, ¬ e.IsDiag) (T : V → PauliTriple) (θ : Sym2 V → ℝ)
    (i : V) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (circuitUnitaryOfSet S (fun k ↦ (T k).P) θ)ᴴ *
        (singleQubitOp i (T i).V + ((ε : ℂ) * I) • singleQubitOp i (T i).Q) *
        circuitUnitaryOfSet S (fun k ↦ (T k).P) θ =
      NormedSpace.exp (∑ w ∈ (Finset.univ.erase i).filter (fun w ↦ s(i, w) ∈ S),
        (((2 * ε * θ s(i, w) : ℝ) : ℂ) * I) • singleQubitOp w (T w).P) *
      (singleQubitOp i (T i).V + ((ε : ℂ) * I) • singleQubitOp i (T i).Q) := by
  let P := fun k ↦ (T k).P
  let E_i := singleQubitOp i (T i).V + ((ε : ℂ) * I) • singleQubitOp i (T i).Q
  induction S using Finset.induction_on with
  | empty =>
    simp [circuitUnitaryOfSet_empty, NormedSpace.exp_zero]
  | insert e s he ih =>
    have hSs : ∀ f ∈ s, ¬ f.IsDiag := fun f hf ↦ hS f (Finset.mem_insert_of_mem hf)
    have he_nd : ¬ e.IsDiag := hS e (Finset.mem_insert_self e s)
    have hih := ih hSs
    rw [circuitUnitaryOfSet_insert he, Matrix.conjTranspose_mul]
    have hstep : (circuitUnitaryOfSet s P θ)ᴴ * (edgeGate P θ e)ᴴ * E_i *
        (edgeGate P θ e * circuitUnitaryOfSet s P θ) =
        (circuitUnitaryOfSet s P θ)ᴴ * ((edgeGate P θ e)ᴴ * E_i * edgeGate P θ e) *
          circuitUnitaryOfSet s P θ := by
      simp only [mul_assoc]
    rw [hstep]
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa using he_nd
      by_cases hi : i = a ∨ i = b
      · have hex : ∃ w : V, w ≠ i ∧ s(a, b) = s(i, w) := by
          rcases hi with rfl | rfl
          · exact ⟨b, hab.symm, rfl⟩
          · exact ⟨a, hab, Sym2.eq_swap⟩
        rcases hex with ⟨w, hwi, hsab⟩
        have hgate : edgeGate P θ s(a, b) =
            NormedSpace.exp (((θ s(i, w) : ℂ) * I) • twoQubitOp i w (T i).P (T w).P) := by
          rw [hsab, edgeGate_eq, edgePauli_mk P hwi.symm]
        rw [hgate, edgeGate_conj_eigenOp hwi.symm (θ s(i, w)) hε]
        have hcomm_exp :
            NormedSpace.exp ((((2 * ε * θ s(i, w) : ℝ) : ℂ) * I) • singleQubitOp w (T w).P) *
              circuitUnitaryOfSet s P θ =
            circuitUnitaryOfSet s P θ *
              NormedSpace.exp ((((2 * ε * θ s(i, w) : ℝ) : ℂ) * I) • singleQubitOp w (T w).P) := by
          unfold circuitUnitaryOfSet
          refine matrix_exp_comm _ _ ?_
          simp only [Finset.mul_sum, Finset.sum_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          have hcf : singleQubitOp w (T w).P * edgePauli P f =
              edgePauli P f * singleQubitOp w (T w).P := by
            induction f using Sym2.ind with
            | _ p q =>
              by_cases hpq : p = q
              · subst hpq; simp [edgePauli]
              · rw [edgePauli_mk P hpq, twoQubitOp_eq_mul]
                have hc (r : V) : singleQubitOp w (T w).P * singleQubitOp r (T r).P =
                    singleQubitOp r (T r).P * singleQubitOp w (T w).P := by
                  by_cases hrw : w = r
                  · subst hrw; rfl
                  · exact singleQubitOp_comm hrw _ _
                rw [← mul_assoc, hc p, mul_assoc, hc q, ← mul_assoc]
          rw [mul_comm _ ((θ f : ℂ) * I), hcf]
        have hcomm_expH : (circuitUnitaryOfSet s P θ)ᴴ *
            NormedSpace.exp ((((2 * ε * θ s(i, w) : ℝ) : ℂ) * I) • singleQubitOp w (T w).P) =
            NormedSpace.exp ((((2 * ε * θ s(i, w) : ℝ) : ℂ) * I) • singleQubitOp w (T w).P) *
              (circuitUnitaryOfSet s P θ)ᴴ := by
          have hmem := circuitUnitaryOfSet_mem_unitaryGroup s (fun k ↦ (T k).P_herm) θ
          have hU_left : (circuitUnitaryOfSet s P θ)ᴴ * circuitUnitaryOfSet s P θ = 1 :=
            Matrix.mem_unitaryGroup_iff'.mp hmem
          have hU_right : circuitUnitaryOfSet s P θ * (circuitUnitaryOfSet s P θ)ᴴ = 1 :=
            Matrix.mem_unitaryGroup_iff.mp hmem
          let Ew := NormedSpace.exp ((((2 * ε * θ s(i, w) : ℝ) : ℂ) * I) • singleQubitOp w (T w).P)
          let Us := circuitUnitaryOfSet s P θ
          calc
            Usᴴ * Ew = Usᴴ * (Ew * (Us * Usᴴ)) := by rw [hU_right, mul_one]
            _ = Usᴴ * ((Ew * Us) * Usᴴ) := by rw [mul_assoc]
            _ = Usᴴ * ((Us * Ew) * Usᴴ) := by rw [hcomm_exp]
            _ = (Usᴴ * Us) * (Ew * Usᴴ) := by simp only [mul_assoc]
            _ = Ew * Usᴴ := by rw [hU_left, one_mul]
        calc
          (circuitUnitaryOfSet s P θ)ᴴ *
              (NormedSpace.exp ((((2 * ε * θ s(i, w) : ℝ) : ℂ) * I) • singleQubitOp w (T w).P) *
                E_i) * circuitUnitaryOfSet s P θ =
              NormedSpace.exp ((((2 * ε * θ s(i, w) : ℝ) : ℂ) * I) • singleQubitOp w (T w).P) *
              ((circuitUnitaryOfSet s P θ)ᴴ * E_i * circuitUnitaryOfSet s P θ) := by
            rw [← mul_assoc (circuitUnitaryOfSet s P θ)ᴴ, hcomm_expH]
            simp only [mul_assoc]
          _ = NormedSpace.exp ((((2 * ε * θ s(i, w) : ℝ) : ℂ) * I) • singleQubitOp w (T w).P) *
              (NormedSpace.exp (∑ u ∈ (Finset.univ.erase i).filter (fun u ↦ s(i, u) ∈ s),
                (((2 * ε * θ s(i, u) : ℝ) : ℂ) * I) • singleQubitOp u (T u).P) * E_i) := by
            rw [hih]
          _ = NormedSpace.exp (∑ u ∈ (Finset.univ.erase i).filter
                (fun u ↦ s(i, u) ∈ insert s(a, b) s),
                (((2 * ε * θ s(i, u) : ℝ) : ℂ) * I) • singleQubitOp u (T u).P) * E_i := by
            rw [← mul_assoc]
            congr 1
            have hset : (Finset.univ.erase i).filter (fun u ↦ s(i, u) ∈ insert s(a, b) s) =
                insert w ((Finset.univ.erase i).filter (fun u ↦ s(i, u) ∈ s)) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
                Finset.mem_insert, hsab]
              constructor
              · rintro ⟨hui, hEq | hs'⟩
                · left
                  rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨_, h2⟩
                  · rfl
                  · exact absurd h2 hui
                · exact Or.inr ⟨hui, hs'⟩
              · rintro (rfl | ⟨hui, hs'⟩)
                · exact ⟨hwi, Or.inl rfl⟩
                · exact ⟨hui, Or.inr hs'⟩
            have hw_not_mem : w ∉ (Finset.univ.erase i).filter (fun u ↦ s(i, u) ∈ s) := by
              rw [hsab] at he
              intro h
              exact he (Finset.mem_filter.mp h).2
            rw [hset, Finset.sum_insert hw_not_mem]
            symm
            refine Matrix.exp_add_of_commute _ _ ?_
            change ((((2 * ε * θ s(i, w) : ℝ) : ℂ) * I) • singleQubitOp w (T w).P) *
                (∑ u ∈ (Finset.univ.erase i).filter (fun u ↦ s(i, u) ∈ s),
                  (((2 * ε * θ s(i, u) : ℝ) : ℂ) * I) • singleQubitOp u (T u).P) = _
            simp only [Finset.mul_sum, Finset.sum_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have hwu : w ≠ u := fun h ↦ hw_not_mem (h ▸ hu)
            rw [mul_comm _ (((2 * ε * θ s(i, u) : ℝ) : ℂ) * I), singleQubitOp_comm hwu]
      · push Not at hi
        rcases hi with ⟨hia, hib⟩
        have hcommE : edgePauli P s(a, b) * E_i = E_i * edgePauli P s(a, b) := by
          rw [edgePauli_mk P hab, twoQubitOp_eq_mul]
          have hc (M : Matrix (Fin 2) (Fin 2) ℂ) :
              singleQubitOp a (P a) * singleQubitOp b (P b) * singleQubitOp i M =
                singleQubitOp i M * (singleQubitOp a (P a) * singleQubitOp b (P b)) := by
            rw [mul_assoc, singleQubitOp_comm hib.symm, ← mul_assoc, singleQubitOp_comm hia.symm,
              mul_assoc]
          simp only [E_i, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hc]
        have hgate_conj : (edgeGate P θ s(a, b))ᴴ * E_i * edgeGate P θ s(a, b) = E_i :=
          conj_involution_exp_comm (edgePauli P s(a, b)) E_i
            (edgePauli_isHermitian (fun k ↦ (T k).P_herm) s(a, b))
            (edgePauli_mul_self (fun k ↦ (T k).P_sq) he_nd) hcommE (θ s(a, b))
        rw [hgate_conj, hih]
        have hset : (Finset.univ.erase i).filter (fun u ↦ s(i, u) ∈ insert s(a, b) s) =
            (Finset.univ.erase i).filter (fun u ↦ s(i, u) ∈ s) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_insert]
          constructor
          · rintro ⟨hui, hEq | hs'⟩
            · exfalso
              rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hia h1
              · exact hib h1
            · exact ⟨hui, hs'⟩
          · rintro ⟨hui, hs'⟩
            exact ⟨hui, Or.inr hs'⟩
        rw [hset]

/-- Conjugation of `P_i` by `circuitUnitaryOfSet S` leaves `P_i` invariant. -/
theorem circuitUnitaryOfSet_conj_P (S : Finset (Sym2 V)) (hS : ∀ e ∈ S, ¬ e.IsDiag)
    (T : V → PauliTriple) (θ : Sym2 V → ℝ) (i : V) :
    (circuitUnitaryOfSet S (fun k ↦ (T k).P) θ)ᴴ * singleQubitOp i (T i).P *
        circuitUnitaryOfSet S (fun k ↦ (T k).P) θ = singleQubitOp i (T i).P := by
  let P := fun k ↦ (T k).P
  induction S using Finset.induction_on with
  | empty => simp [circuitUnitaryOfSet_empty]
  | insert e s he ih =>
    have he_nd : ¬ e.IsDiag := hS e (Finset.mem_insert_self e s)
    have hih := ih fun f hf ↦ hS f (Finset.mem_insert_of_mem hf)
    rw [circuitUnitaryOfSet_insert he, Matrix.conjTranspose_mul]
    have hstep : (circuitUnitaryOfSet s P θ)ᴴ * (edgeGate P θ e)ᴴ * singleQubitOp i (P i) *
        (edgeGate P θ e * circuitUnitaryOfSet s P θ) =
        (circuitUnitaryOfSet s P θ)ᴴ *
          ((edgeGate P θ e)ᴴ * singleQubitOp i (P i) * edgeGate P θ e) *
          circuitUnitaryOfSet s P θ := by
      simp only [mul_assoc]
    rw [hstep]
    have hcomm : edgePauli P e * singleQubitOp i (P i) = singleQubitOp i (P i) * edgePauli P e := by
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa using he_nd
        rw [edgePauli_mk P hab, twoQubitOp_eq_mul]
        have hc (r : V) : singleQubitOp r (P r) * singleQubitOp i (P i) =
            singleQubitOp i (P i) * singleQubitOp r (P r) := by
          by_cases hri : r = i
          · subst hri; rfl
          · exact singleQubitOp_comm hri _ _
        rw [mul_assoc, hc b, ← mul_assoc, hc a, mul_assoc]
    have hg : (edgeGate P θ e)ᴴ * singleQubitOp i (P i) * edgeGate P θ e = singleQubitOp i (P i) :=
      conj_involution_exp_comm (edgePauli P e) (singleQubitOp i (P i))
        (edgePauli_isHermitian (fun k ↦ (T k).P_herm) e)
        (edgePauli_mul_self (fun k ↦ (T k).P_sq) he_nd) hcomm (θ e)
    rw [hg, hih]

/-- Exact complex expectation value of `(V_i + ε i Q_i)` under `circuitUnitaryOfSet S` on a product
state `productKet ψ` aligned with `T`. -/
theorem circuitUnitaryOfSet_expect_eigenOp (S : Finset (Sym2 V)) (hS : ∀ e ∈ S, ¬ e.IsDiag)
    (T : V → PauliTriple) (θ : Sym2 V → ℝ) (ψ : V → EuclideanSpace ℂ (Fin 2))
    (hnorm : ∀ k, ‖ψ k‖ = 1)
    (hP0 : ∀ k, star (ψ k).ofLp ⬝ᵥ ((T k).P *ᵥ (ψ k).ofLp) = 0)
    (hQ0 : ∀ k, star (ψ k).ofLp ⬝ᵥ ((T k).Q *ᵥ (ψ k).ofLp) = 0)
    (hV1 : ∀ k, star (ψ k).ofLp ⬝ᵥ ((T k).V *ᵥ (ψ k).ofLp) = 1)
    (i : V) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    star (productKet ψ).ofLp ⬝ᵥ
        (((circuitUnitaryOfSet S (fun k ↦ (T k).P) θ)ᴴ *
          (singleQubitOp i (T i).V + ((ε : ℂ) * I) • singleQubitOp i (T i).Q) *
          circuitUnitaryOfSet S (fun k ↦ (T k).P) θ) *ᵥ (productKet ψ).ofLp) =
      ∏ k ∈ (Finset.univ.erase i).filter (fun w ↦ s(i, w) ∈ S),
        (Real.cos (2 * θ s(i, k)) : ℂ) := by
  let N := (Finset.univ.erase i).filter (fun w ↦ s(i, w) ∈ S)
  rw [circuitUnitaryOfSet_conj_eigenOp S hS T θ i hε,
    exp_sum_singleQubitOp_eq_kronFamily N (fun k ↦ (T k).P_sq) (fun w ↦ 2 * ε * θ s(i, w))]
  have hE : singleQubitOp i (T i).V + ((ε : ℂ) * I) • singleQubitOp i (T i).Q =
      singleQubitOp i ((T i).V + ((ε : ℂ) * I) • (T i).Q) := by
    rw [singleQubitOp_add, singleQubitOp_smul]
  rw [hE, singleQubitOp_eq_kronFamily, kronFamily_mul,
    star_productKet_dotProduct_kronFamily_mulVec]
  have hiN : i ∉ N := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  rw [← Finset.prod_subset (Finset.subset_univ N)]
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
    have hkN : k ∈ N := hk
    simp only [hkN, ite_true, Function.update_of_ne hki, mul_one, add_mulVec, smul_mulVec,
      one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_norm_sq,
      hnorm k, hP0 k, mul_zero, add_zero, one_pow, Complex.ofReal_one]
    rcases hε with rfl | rfl
    · simp
    · simp [Real.cos_neg]
  · intro k _ hkN
    by_cases hki : k = i
    · subst hki
      simp only [hiN, ite_false, Function.update_self, one_mul, add_mulVec, smul_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul, hV1 k, hQ0 k, mul_zero, add_zero]
    · simp only [hkN, ite_false, Function.update_of_ne hki, mul_one, one_mulVec,
        star_dotProduct_self_eq_norm_sq, hnorm k, one_pow, Complex.ofReal_one]

/-- Exact complex expectation value of `(V_i + ε_i i Q_i)(V_j + ε_j i Q_j)` (`i ≠ j`) under
`circuitUnitaryOfSet S` when `s(i, j) ∉ S`. -/
theorem circuitUnitaryOfSet_expect_eigenOp_pair (S : Finset (Sym2 V))
    (hS : ∀ e ∈ S, ¬ e.IsDiag) {i j : V} (hij : i ≠ j) (hijS : s(i, j) ∉ S)
    (T : V → PauliTriple) (θ : Sym2 V → ℝ) (ψ : V → EuclideanSpace ℂ (Fin 2))
    (hnorm : ∀ k, ‖ψ k‖ = 1)
    (hP0 : ∀ k, star (ψ k).ofLp ⬝ᵥ ((T k).P *ᵥ (ψ k).ofLp) = 0)
    (hQ0 : ∀ k, star (ψ k).ofLp ⬝ᵥ ((T k).Q *ᵥ (ψ k).ofLp) = 0)
    (hV1 : ∀ k, star (ψ k).ofLp ⬝ᵥ ((T k).V *ᵥ (ψ k).ofLp) = 1)
    {εi εj : ℝ} (hεi : εi = 1 ∨ εi = -1) (hεj : εj = 1 ∨ εj = -1) :
    star (productKet ψ).ofLp ⬝ᵥ
        (((circuitUnitaryOfSet S (fun k ↦ (T k).P) θ)ᴴ *
          ((singleQubitOp i (T i).V + ((εi : ℂ) * I) • singleQubitOp i (T i).Q) *
           (singleQubitOp j (T j).V + ((εj : ℂ) * I) • singleQubitOp j (T j).Q)) *
          circuitUnitaryOfSet S (fun k ↦ (T k).P) θ) *ᵥ (productKet ψ).ofLp) =
      (∏ k ∈ ((Finset.univ.erase i).filter (fun w ↦ s(i, w) ∈ S)) \
             ((Finset.univ.erase j).filter (fun w ↦ s(j, w) ∈ S)),
        (Real.cos (2 * θ s(i, k)) : ℂ)) *
      (∏ l ∈ ((Finset.univ.erase j).filter (fun w ↦ s(j, w) ∈ S)) \
             ((Finset.univ.erase i).filter (fun w ↦ s(i, w) ∈ S)),
        (Real.cos (2 * θ s(l, j)) : ℂ)) *
      (∏ w ∈ ((Finset.univ.erase i).filter (fun w ↦ s(i, w) ∈ S)) ∩
             ((Finset.univ.erase j).filter (fun w ↦ s(j, w) ∈ S)),
        ((Real.cos (2 * θ s(i, w)) * Real.cos (2 * θ s(w, j)) -
          εi * εj * Real.sin (2 * θ s(i, w)) * Real.sin (2 * θ s(w, j)) : ℝ) : ℂ)) := by
  let U := circuitUnitaryOfSet S (fun k ↦ (T k).P) θ
  let K := (Finset.univ.erase i).filter (fun w ↦ s(i, w) ∈ S)
  let L := (Finset.univ.erase j).filter (fun w ↦ s(j, w) ∈ S)
  have hiK : i ∉ K := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hjK : j ∉ K := fun h ↦ hijS (Finset.mem_filter.mp h).2
  have hjL : j ∉ L := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hiL : i ∉ L := fun h ↦ hijS (by simpa [Sym2.eq_swap] using (Finset.mem_filter.mp h).2)
  let Ei := singleQubitOp i (T i).V + ((εi : ℂ) * I) • singleQubitOp i (T i).Q
  let Ej := singleQubitOp j (T j).V + ((εj : ℂ) * I) • singleQubitOp j (T j).Q
  have hU_right : U * Uᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp
      (circuitUnitaryOfSet_mem_unitaryGroup S (fun k ↦ (T k).P_herm) θ)
  have hsplit : Uᴴ * (Ei * Ej) * U = (Uᴴ * Ei * U) * (Uᴴ * Ej * U) := by
    calc
      Uᴴ * (Ei * Ej) * U = Uᴴ * (Ei * (1 * Ej)) * U := by rw [one_mul]
      _ = Uᴴ * (Ei * ((U * Uᴴ) * Ej)) * U := by rw [hU_right]
      _ = (Uᴴ * Ei * U) * (Uᴴ * Ej * U) := by simp only [mul_assoc]
  rw [hsplit,
    circuitUnitaryOfSet_conj_eigenOp S hS T θ i hεi,
    circuitUnitaryOfSet_conj_eigenOp S hS T θ j hεj,
    exp_sum_singleQubitOp_eq_kronFamily K (fun k ↦ (T k).P_sq) (fun w ↦ 2 * εi * θ s(i, w)),
    exp_sum_singleQubitOp_eq_kronFamily L (fun k ↦ (T k).P_sq) (fun w ↦ 2 * εj * θ s(j, w))]
  have hEi : singleQubitOp i (T i).V + ((εi : ℂ) * I) • singleQubitOp i (T i).Q =
      singleQubitOp i ((T i).V + ((εi : ℂ) * I) • (T i).Q) := by
    rw [singleQubitOp_add, singleQubitOp_smul]
  have hEj : singleQubitOp j (T j).V + ((εj : ℂ) * I) • singleQubitOp j (T j).Q =
      singleQubitOp j ((T j).V + ((εj : ℂ) * I) • (T j).Q) := by
    rw [singleQubitOp_add, singleQubitOp_smul]
  rw [hEi, hEj, singleQubitOp_eq_kronFamily, singleQubitOp_eq_kronFamily,
    kronFamily_mul, kronFamily_mul, kronFamily_mul, star_productKet_dotProduct_kronFamily_mulVec]
  let f (k : V) : ℂ :=
    if k ∈ K \ L then (Real.cos (2 * θ s(i, k)) : ℂ)
    else if k ∈ L \ K then (Real.cos (2 * θ s(k, j)) : ℂ)
    else if k ∈ K ∩ L then
      ((Real.cos (2 * θ s(i, k)) * Real.cos (2 * θ s(k, j)) -
        εi * εj * Real.sin (2 * θ s(i, k)) * Real.sin (2 * θ s(k, j)) : ℝ) : ℂ)
    else 1
  have hcos_eps (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (t : ℝ) :
      Real.cos (2 * ε * t) = Real.cos (2 * t) := by
    rcases hε with rfl | rfl
    · simp
    · simp [Real.cos_neg]
  have hsin_eps (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (t : ℝ) :
      Real.sin (2 * ε * t) = ε * Real.sin (2 * t) := by
    rcases hε with rfl | rfl
    · simp
    · simp [Real.sin_neg]
  have hpoint (k : V) :
      star (ψ k).ofLp ⬝ᵥ
        (((if k ∈ K then (Real.cos (2 * εi * θ s(i, k)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            (I * (Real.sin (2 * εi * θ s(i, k)) : ℂ)) • (T k).P else 1) *
          Function.update (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i
            ((T i).V + ((εi : ℂ) * I) • (T i).Q) k *
          ((if k ∈ L then (Real.cos (2 * εj * θ s(j, k)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            (I * (Real.sin (2 * εj * θ s(j, k)) : ℂ)) • (T k).P else 1) *
           Function.update (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) j
            ((T j).V + ((εj : ℂ) * I) • (T j).Q) k)) *ᵥ
          (ψ k).ofLp) = f k := by
    by_cases hki : k = i
    · subst hki
      simp only [hiK, hiL, ite_false, Function.update_self, Function.update_of_ne hij, one_mul,
        mul_one, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        hV1 k, hQ0 k, mul_zero, add_zero, f, Finset.mem_sdiff, Finset.mem_inter, false_and,
        and_false]
    · by_cases hkj : k = j
      · subst hkj
        simp only [hjK, hjL, ite_false, Function.update_self, Function.update_of_ne hij.symm,
          one_mul, mul_one, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
          hV1 k, hQ0 k, mul_zero, add_zero, f, Finset.mem_sdiff, Finset.mem_inter, false_and,
          and_false]
      · simp only [Function.update_of_ne hki, Function.update_of_ne hkj, mul_one]
        by_cases hkK : k ∈ K <;> by_cases hkL : k ∈ L
        · have hmem : k ∈ K ∩ L := Finset.mem_inter.mpr ⟨hkK, hkL⟩
          have h1 : k ∉ K \ L := by simp [hkL]
          have h2 : k ∉ L \ K := by simp [hkK]
          simp only [hkK, hkL, ite_true, f, h1, h2, hmem, ite_false]
          rw [add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            one_mul, mul_one, (T k).P_sq, smul_smul, smul_smul, smul_smul, smul_smul]
          simp only [add_mulVec, smul_mulVec, one_mul, one_mulVec, dotProduct_add, dotProduct_smul,
            smul_eq_mul, star_dotProduct_self_eq_norm_sq, hnorm k, hP0 k, mul_zero, add_zero,
            one_pow, Complex.ofReal_one, mul_one]
          rw [hcos_eps εi hεi, hcos_eps εj hεj, hsin_eps εi hεi, hsin_eps εj hεj,
            show s(j, k) = s(k, j) from Sym2.eq_swap]
          simp only [Complex.ofReal_sub, Complex.ofReal_mul]
          have hI2 : I * I = -1 := I_mul_I
          linear_combination
            (εi : ℂ) * (Real.sin (2 * θ s(i, k)) : ℂ) *
              ((εj : ℂ) * (Real.sin (2 * θ s(k, j)) : ℂ)) * hI2
        · have h1 : k ∈ K \ L := Finset.mem_sdiff.mpr ⟨hkK, hkL⟩
          simp only [hkK, hkL, ite_true, ite_false, mul_one, f, h1, add_mulVec, smul_mulVec,
            one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
            star_dotProduct_self_eq_norm_sq, hnorm k, hP0 k, mul_zero, add_zero, one_pow,
            Complex.ofReal_one, mul_one, hcos_eps εi hεi]
        · have h1 : k ∉ K \ L := by simp [hkK]
          have h2 : k ∈ L \ K := Finset.mem_sdiff.mpr ⟨hkL, hkK⟩
          simp only [hkK, hkL, ite_true, ite_false, one_mul, f, h1, h2, add_mulVec, smul_mulVec,
            one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
            star_dotProduct_self_eq_norm_sq, hnorm k, hP0 k, mul_zero, add_zero, one_pow,
            Complex.ofReal_one, mul_one, hcos_eps εj hεj, show s(j, k) = s(k, j) from Sym2.eq_swap]
        · have h1 : k ∉ K \ L := by simp [hkK]
          have h2 : k ∉ L \ K := by simp [hkL]
          have h3 : k ∉ K ∩ L := by simp [hkK]
          simp only [hkK, hkL, ite_false, mul_one, one_mulVec, star_dotProduct_self_eq_norm_sq,
            hnorm k, one_pow, Complex.ofReal_one, f, h1, h2, h3]
  rw [Finset.prod_congr rfl fun k _ ↦ hpoint k]
  have hd1 : Disjoint (K \ L) (L \ K) := disjoint_sdiff_sdiff
  have hd2 : Disjoint ((K \ L) ∪ (L \ K)) (K ∩ L) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_left.mpr fun x hx hI ↦
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hI).2,
      Finset.disjoint_left.mpr fun x hx hI ↦
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hI).1⟩
  rw [← Finset.prod_subset (Finset.subset_univ (((K \ L) ∪ (L \ K)) ∪ (K ∩ L))),
    Finset.prod_union hd2, Finset.prod_union hd1]
  · congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hk' : k ∈ K \ L := hk
        simp only [hk', ite_true]
      · refine Finset.prod_congr rfl fun l hl ↦ ?_
        have hl' : l ∈ L \ K := hl
        have h1 : l ∉ K \ L := Finset.disjoint_right.mp hd1 hl'
        simp only [h1, hl', ite_false, ite_true]
    · refine Finset.prod_congr rfl fun w hw ↦ ?_
      have hw' : w ∈ K ∩ L := hw
      have h1 : w ∉ K \ L := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hw').2
      have h2 : w ∉ L \ K := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hw').1
      simp only [h1, h2, hw', ite_false, ite_true]
  · intro k _ hk
    simp only [Finset.mem_union, not_or] at hk
    simp only [hk.1.1, hk.1.2, hk.2, ite_false]

/-- Vanishing of `⟨P_i * (V_j + ε_j i Q_j)⟩` under `circuitUnitaryOfSet S` when `s(i, j) ∉ S`. -/
theorem circuitUnitaryOfSet_expect_P_mul_eigenOp (S : Finset (Sym2 V))
    (hS : ∀ e ∈ S, ¬ e.IsDiag) {i j : V} (hij : i ≠ j) (hijS : s(i, j) ∉ S)
    (T : V → PauliTriple) (θ : Sym2 V → ℝ) (ψ : V → EuclideanSpace ℂ (Fin 2))
    (hP0 : ∀ k, star (ψ k).ofLp ⬝ᵥ ((T k).P *ᵥ (ψ k).ofLp) = 0)
    {εj : ℝ} (hεj : εj = 1 ∨ εj = -1) :
    star (productKet ψ).ofLp ⬝ᵥ
        (((circuitUnitaryOfSet S (fun k ↦ (T k).P) θ)ᴴ *
          (singleQubitOp i (T i).P *
           (singleQubitOp j (T j).V + ((εj : ℂ) * I) • singleQubitOp j (T j).Q)) *
          circuitUnitaryOfSet S (fun k ↦ (T k).P) θ) *ᵥ (productKet ψ).ofLp) = 0 := by
  let U := circuitUnitaryOfSet S (fun k ↦ (T k).P) θ
  let L := (Finset.univ.erase j).filter (fun w ↦ s(j, w) ∈ S)
  have hiL : i ∉ L := fun h ↦ hijS (by simpa [Sym2.eq_swap] using (Finset.mem_filter.mp h).2)
  let Ej := singleQubitOp j (T j).V + ((εj : ℂ) * I) • singleQubitOp j (T j).Q
  have hU_right : U * Uᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp
      (circuitUnitaryOfSet_mem_unitaryGroup S (fun k ↦ (T k).P_herm) θ)
  have hsplit : Uᴴ * (singleQubitOp i (T i).P * Ej) * U =
      (Uᴴ * singleQubitOp i (T i).P * U) * (Uᴴ * Ej * U) := by
    calc
      Uᴴ * (singleQubitOp i (T i).P * Ej) * U =
          Uᴴ * (singleQubitOp i (T i).P * (1 * Ej)) * U := by rw [one_mul]
      _ = Uᴴ * (singleQubitOp i (T i).P * ((U * Uᴴ) * Ej)) * U := by rw [hU_right]
      _ = (Uᴴ * singleQubitOp i (T i).P * U) * (Uᴴ * Ej * U) := by simp only [mul_assoc]
  rw [hsplit, circuitUnitaryOfSet_conj_P S hS T θ i,
    circuitUnitaryOfSet_conj_eigenOp S hS T θ j hεj,
    exp_sum_singleQubitOp_eq_kronFamily L (fun k ↦ (T k).P_sq) (fun w ↦ 2 * εj * θ s(j, w))]
  have hEj : singleQubitOp j (T j).V + ((εj : ℂ) * I) • singleQubitOp j (T j).Q =
      singleQubitOp j ((T j).V + ((εj : ℂ) * I) • (T j).Q) := by
    rw [singleQubitOp_add, singleQubitOp_smul]
  rw [hEj, singleQubitOp_eq_kronFamily, singleQubitOp_eq_kronFamily,
    kronFamily_mul, kronFamily_mul, star_productKet_dotProduct_kronFamily_mulVec]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [hiL, hij, hP0 i]

/-- Vanishing of `⟨P_i P_j⟩` under `circuitUnitaryOfSet S` on any product state with `⟨P_i⟩ = 0`. -/
theorem circuitUnitaryOfSet_expect_P_mul_P (S : Finset (Sym2 V)) (hS : ∀ e ∈ S, ¬ e.IsDiag)
    {i j : V} (hij : i ≠ j) (T : V → PauliTriple) (θ : Sym2 V → ℝ)
    (ψ : V → EuclideanSpace ℂ (Fin 2))
    (hP0 : ∀ k, star (ψ k).ofLp ⬝ᵥ ((T k).P *ᵥ (ψ k).ofLp) = 0) :
    star (productKet ψ).ofLp ⬝ᵥ
        (((circuitUnitaryOfSet S (fun k ↦ (T k).P) θ)ᴴ *
          twoQubitOp i j (T i).P (T j).P *
          circuitUnitaryOfSet S (fun k ↦ (T k).P) θ) *ᵥ (productKet ψ).ofLp) = 0 := by
  let U := circuitUnitaryOfSet S (fun k ↦ (T k).P) θ
  have hU_right : U * Uᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp
      (circuitUnitaryOfSet_mem_unitaryGroup S (fun k ↦ (T k).P_herm) θ)
  have hsplit : Uᴴ * twoQubitOp i j (T i).P (T j).P * U =
      (Uᴴ * singleQubitOp i (T i).P * U) * (Uᴴ * singleQubitOp j (T j).P * U) := by
    rw [twoQubitOp_eq_mul]
    calc
      Uᴴ * (singleQubitOp i (T i).P * singleQubitOp j (T j).P) * U =
          Uᴴ * (singleQubitOp i (T i).P * (1 * singleQubitOp j (T j).P)) * U := by rw [one_mul]
      _ = Uᴴ * (singleQubitOp i (T i).P * ((U * Uᴴ) * singleQubitOp j (T j).P)) * U := by
        rw [hU_right]
      _ = (Uᴴ * singleQubitOp i (T i).P * U) * (Uᴴ * singleQubitOp j (T j).P * U) := by
        simp only [mul_assoc]
  rw [hsplit, circuitUnitaryOfSet_conj_P S hS T θ i, circuitUnitaryOfSet_conj_P S hS T θ j,
    singleQubitOp_eq_kronFamily, singleQubitOp_eq_kronFamily, kronFamily_mul,
    star_productKet_dotProduct_kronFamily_mulVec]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [hij, hP0 i]

/-- Exact real expectations of `V_i`, `Q_i`, `V_i V_j`, `Q_i Q_j`, `V_i Q_j`, `Q_i V_j`, `P_i Q_j`,
`Q_i P_j`, `P_i V_j`, `V_i P_j` under `circuitUnitaryOfSet S` when `s(i, j) ∉ S`. -/
theorem circuitUnitaryOfSet_expect_all_ops (S : Finset (Sym2 V)) (hS : ∀ e ∈ S, ¬ e.IsDiag)
    {i j : V} (hij : i ≠ j) (hijS : s(i, j) ∉ S)
    (T : V → PauliTriple) (θ : Sym2 V → ℝ) (ψ : V → EuclideanSpace ℂ (Fin 2))
    (hnorm : ∀ k, ‖ψ k‖ = 1)
    (hP0 : ∀ k, star (ψ k).ofLp ⬝ᵥ ((T k).P *ᵥ (ψ k).ofLp) = 0)
    (hQ0 : ∀ k, star (ψ k).ofLp ⬝ᵥ ((T k).Q *ᵥ (ψ k).ofLp) = 0)
    (hV1 : ∀ k, star (ψ k).ofLp ⬝ᵥ ((T k).V *ᵥ (ψ k).ofLp) = 1) :
    let U := circuitUnitaryOfSet S (fun k ↦ (T k).P) θ
    let K := (Finset.univ.erase i).filter (fun w ↦ s(i, w) ∈ S)
    let L := (Finset.univ.erase j).filter (fun w ↦ s(j, w) ∈ S)
    let PK := ∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))
    let PL := ∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))
    let Ppos := ∏ w ∈ K ∩ L, Real.cos (2 * θ s(i, w) + 2 * θ s(w, j))
    let Pneg := ∏ w ∈ K ∩ L, Real.cos (2 * θ s(i, w) - 2 * θ s(w, j))
    stateEnergy (Uᴴ * singleQubitOp i (T i).V * U) (productKet ψ) =
        ∏ k ∈ K, Real.cos (2 * θ s(i, k)) ∧
    stateEnergy (Uᴴ * singleQubitOp i (T i).Q * U) (productKet ψ) = 0 ∧
    stateEnergy (Uᴴ * twoQubitOp i j (T i).V (T j).V * U) (productKet ψ) =
        PK * PL * ((Pneg + Ppos) / 2) ∧
    stateEnergy (Uᴴ * twoQubitOp i j (T i).Q (T j).Q * U) (productKet ψ) =
        PK * PL * ((Pneg - Ppos) / 2) ∧
    stateEnergy (Uᴴ * twoQubitOp i j (T i).V (T j).Q * U) (productKet ψ) = 0 ∧
    stateEnergy (Uᴴ * twoQubitOp i j (T i).Q (T j).V * U) (productKet ψ) = 0 ∧
    stateEnergy (Uᴴ * twoQubitOp i j (T i).P (T j).Q * U) (productKet ψ) = 0 ∧
    stateEnergy (Uᴴ * twoQubitOp i j (T i).Q (T j).P * U) (productKet ψ) = 0 ∧
    stateEnergy (Uᴴ * twoQubitOp i j (T i).P (T j).V * U) (productKet ψ) = 0 ∧
    stateEnergy (Uᴴ * twoQubitOp i j (T i).V (T j).P * U) (productKet ψ) = 0 := by
  intro U K L PK PL Ppos Pneg
  have hreal_exp (M : Matrix (V → Fin 2) (V → Fin 2) ℂ) (hM : M.IsHermitian) :
      star (productKet ψ).ofLp ⬝ᵥ (M *ᵥ (productKet ψ).ofLp) =
        (stateEnergy M (productKet ψ) : ℂ) := by
    have hstar : star (star (productKet ψ).ofLp ⬝ᵥ (M *ᵥ (productKet ψ).ofLp)) =
        star (productKet ψ).ofLp ⬝ᵥ (M *ᵥ (productKet ψ).ofLp) := by
      calc
        star (star (productKet ψ).ofLp ⬝ᵥ (M *ᵥ (productKet ψ).ofLp)) =
            star (M *ᵥ (productKet ψ).ofLp) ⬝ᵥ (productKet ψ).ofLp := (star_dotProduct _ _).symm
        _ = (star (productKet ψ).ofLp ᵥ* Mᴴ) ⬝ᵥ (productKet ψ).ofLp := by rw [star_mulVec]
        _ = (star (productKet ψ).ofLp ᵥ* M) ⬝ᵥ (productKet ψ).ofLp := by rw [hM.eq]
        _ = star (productKet ψ).ofLp ⬝ᵥ (M *ᵥ (productKet ψ).ofLp) := (dotProduct_mulVec _ _ _).symm
    have him : (star (productKet ψ).ofLp ⬝ᵥ (M *ᵥ (productKet ψ).ofLp)).im = 0 := by
      have := congrArg Complex.im hstar
      simp only [Complex.star_def, conj_im] at this
      linarith
    apply Complex.ext
    · rw [stateEnergy_eq_re, Complex.ofReal_re]
    · rw [Complex.ofReal_im]
      exact him
  have hconjH (M : Matrix (V → Fin 2) (V → Fin 2) ℂ) (hM : M.IsHermitian) :
      (Uᴴ * M * U).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      conjTranspose_conjTranspose, hM.eq, mul_assoc]
  have htwoH (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
      (twoQubitOp i j A B).IsHermitian := by
    rw [Matrix.IsHermitian, twoQubitOp_conjTranspose hij, hA.eq, hB.eq]
  have h1 := circuitUnitaryOfSet_expect_eigenOp S hS T θ ψ hnorm hP0 hQ0 hV1 i (ε := 1) (Or.inl rfl)
  simp only [Complex.ofReal_one, one_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
  rw [hreal_exp _ (hconjH _ (singleQubitOp_isHermitian i (T i).V_herm)),
    hreal_exp _ (hconjH _ (singleQubitOp_isHermitian i (T i).Q_herm))] at h1
  have hprodK : (∏ k ∈ K, (Real.cos (2 * θ s(i, k)) : ℂ)) =
      ((∏ k ∈ K, Real.cos (2 * θ s(i, k)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
  rw [hprodK] at h1
  have hVi : stateEnergy (Uᴴ * singleQubitOp i (T i).V * U) (productKet ψ) =
      ∏ k ∈ K, Real.cos (2 * θ s(i, k)) := by
    have := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at this
    exact this
  have hQi : stateEnergy (Uᴴ * singleQubitOp i (T i).Q * U) (productKet ψ) = 0 := by
    have := congrArg Complex.im h1
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, one_mul, zero_add] at this
    exact this
  have hp_pos := circuitUnitaryOfSet_expect_eigenOp_pair S hS hij hijS T θ ψ hnorm hP0 hQ0 hV1
    (εi := 1) (εj := 1) (Or.inl rfl) (Or.inl rfl)
  have hp_neg := circuitUnitaryOfSet_expect_eigenOp_pair S hS hij hijS T θ ψ hnorm hP0 hQ0 hV1
    (εi := 1) (εj := -1) (Or.inl rfl) (Or.inr rfl)
  have hexp_pair (ε : ℝ) :
      star (productKet ψ).ofLp ⬝ᵥ
          ((Uᴴ * ((singleQubitOp i (T i).V + (((1 : ℝ) : ℂ) * I) • singleQubitOp i (T i).Q) *
            (singleQubitOp j (T j).V + ((ε : ℂ) * I) • singleQubitOp j (T j).Q)) * U) *ᵥ
            (productKet ψ).ofLp) =
        ((stateEnergy (Uᴴ * twoQubitOp i j (T i).V (T j).V * U) (productKet ψ) -
          ε * stateEnergy (Uᴴ * twoQubitOp i j (T i).Q (T j).Q * U) (productKet ψ) : ℝ) : ℂ) +
        I * ((ε * stateEnergy (Uᴴ * twoQubitOp i j (T i).V (T j).Q * U) (productKet ψ) +
          stateEnergy (Uᴴ * twoQubitOp i j (T i).Q (T j).V * U) (productKet ψ) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_one, one_mul, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← twoQubitOp_eq_mul, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    rw [hreal_exp _ (hconjH _ (htwoH _ _ (T i).V_herm (T j).V_herm)),
      hreal_exp _ (hconjH _ (htwoH _ _ (T i).V_herm (T j).Q_herm)),
      hreal_exp _ (hconjH _ (htwoH _ _ (T i).Q_herm (T j).V_herm)),
      hreal_exp _ (hconjH _ (htwoH _ _ (T i).Q_herm (T j).Q_herm))]
    push_cast
    have hI2 : I * I = -1 := I_mul_I
    linear_combination
      (ε : ℂ) * (stateEnergy (Uᴴ * twoQubitOp i j (T i).Q (T j).Q * U) (productKet ψ) : ℂ) * hI2
  rw [hexp_pair 1] at hp_pos
  rw [hexp_pair (-1)] at hp_neg
  have hRHS_pos :
      (∏ k ∈ K \ L, (Real.cos (2 * θ s(i, k)) : ℂ)) *
      (∏ l ∈ L \ K, (Real.cos (2 * θ s(l, j)) : ℂ)) *
      (∏ w ∈ K ∩ L, ((Real.cos (2 * θ s(i, w)) * Real.cos (2 * θ s(w, j)) -
        1 * 1 * Real.sin (2 * θ s(i, w)) * Real.sin (2 * θ s(w, j)) : ℝ) : ℂ)) =
      ((PK * PL * Ppos : ℝ) : ℂ) := by
    have hc (w : V) : Real.cos (2 * θ s(i, w)) * Real.cos (2 * θ s(w, j)) -
        1 * 1 * Real.sin (2 * θ s(i, w)) * Real.sin (2 * θ s(w, j)) =
        Real.cos (2 * θ s(i, w) + 2 * θ s(w, j)) := by
      rw [Real.cos_add]; ring
    simp only [hc, PK, PL, Ppos, ← Complex.ofReal_prod, ← Complex.ofReal_mul]
  have hRHS_neg :
      (∏ k ∈ K \ L, (Real.cos (2 * θ s(i, k)) : ℂ)) *
      (∏ l ∈ L \ K, (Real.cos (2 * θ s(l, j)) : ℂ)) *
      (∏ w ∈ K ∩ L, ((Real.cos (2 * θ s(i, w)) * Real.cos (2 * θ s(w, j)) -
        1 * (-1) * Real.sin (2 * θ s(i, w)) * Real.sin (2 * θ s(w, j)) : ℝ) : ℂ)) =
      ((PK * PL * Pneg : ℝ) : ℂ) := by
    have hc (w : V) : Real.cos (2 * θ s(i, w)) * Real.cos (2 * θ s(w, j)) -
        1 * (-1) * Real.sin (2 * θ s(i, w)) * Real.sin (2 * θ s(w, j)) =
        Real.cos (2 * θ s(i, w) - 2 * θ s(w, j)) := by
      rw [Real.cos_sub]; ring
    simp only [hc, PK, PL, Pneg, ← Complex.ofReal_prod, ← Complex.ofReal_mul]
  rw [hRHS_pos] at hp_pos
  rw [hRHS_neg] at hp_neg
  have hre_pos := congrArg Complex.re hp_pos
  have him_pos := congrArg Complex.im hp_pos
  have hre_neg := congrArg Complex.re hp_neg
  have him_neg := congrArg Complex.im hp_neg
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    one_mul, add_zero, zero_add, sub_zero, neg_one_mul, sub_neg_eq_add]
    at hre_pos him_pos hre_neg him_neg
  have hPiEj := circuitUnitaryOfSet_expect_P_mul_eigenOp S hS hij hijS T θ ψ hP0
    (εj := 1) (Or.inl rfl)
  simp only [Complex.ofReal_one, one_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← twoQubitOp_eq_mul, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at hPiEj
  rw [hreal_exp _ (hconjH _ (htwoH _ _ (T i).P_herm (T j).V_herm)),
    hreal_exp _ (hconjH _ (htwoH _ _ (T i).P_herm (T j).Q_herm))] at hPiEj
  have hPiVj : stateEnergy (Uᴴ * twoQubitOp i j (T i).P (T j).V * U) (productKet ψ) = 0 := by
    have := congrArg Complex.re hPiEj
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at this
    exact this
  have hPiQj : stateEnergy (Uᴴ * twoQubitOp i j (T i).P (T j).Q * U) (productKet ψ) = 0 := by
    have := congrArg Complex.im hPiEj
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, one_mul, zero_add, Complex.zero_im] at this
    exact this
  have hijS' : s(j, i) ∉ S := by simpa [Sym2.eq_swap] using hijS
  have hPjEi := circuitUnitaryOfSet_expect_P_mul_eigenOp S hS hij.symm hijS' T θ ψ hP0
    (εj := 1) (Or.inl rfl)
  have hswapV : singleQubitOp j (T j).P * singleQubitOp i (T i).V =
      twoQubitOp i j (T i).V (T j).P := by
    rw [twoQubitOp_eq_mul, singleQubitOp_comm hij.symm]
  have hswapQ : singleQubitOp j (T j).P * singleQubitOp i (T i).Q =
      twoQubitOp i j (T i).Q (T j).P := by
    rw [twoQubitOp_eq_mul, singleQubitOp_comm hij.symm]
  simp only [Complex.ofReal_one, one_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    hswapV, hswapQ, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at hPjEi
  rw [hreal_exp _ (hconjH _ (htwoH _ _ (T i).V_herm (T j).P_herm)),
    hreal_exp _ (hconjH _ (htwoH _ _ (T i).Q_herm (T j).P_herm))] at hPjEi
  have hViPj : stateEnergy (Uᴴ * twoQubitOp i j (T i).V (T j).P * U) (productKet ψ) = 0 := by
    have := congrArg Complex.re hPjEi
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at this
    exact this
  have hQiPj : stateEnergy (Uᴴ * twoQubitOp i j (T i).Q (T j).P * U) (productKet ψ) = 0 := by
    have := congrArg Complex.im hPjEi
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, one_mul, zero_add, Complex.zero_im] at this
    exact this
  refine ⟨hVi, hQi, ?_, ?_, ?_, ?_, hPiQj, hQiPj, hPiVj, hViPj⟩ <;> linarith

private lemma twoQubitOp_P_isHermitian {T : V → PauliTriple} {i j : V} (hij : i ≠ j) :
    (twoQubitOp i j (T i).P (T j).P).IsHermitian := by
  rw [Matrix.IsHermitian, twoQubitOp_conjTranspose hij, (T i).P_herm.eq, (T j).P_herm.eq]

private lemma twoQubitOp_P_mul_self {T : V → PauliTriple} {i j : V} (hij : i ≠ j) :
    twoQubitOp i j (T i).P (T j).P * twoQubitOp i j (T i).P (T j).P = 1 := by
  have := edgePauli_mul_self (P := fun k ↦ (T k).P) (fun k ↦ (T k).P_sq)
    (e := s(i, j)) (by simpa using hij)
  simpa [edgePauli_mk _ hij] using this

/-- Single-edge conjugation of `P_i Q_j` by `exp(i θ P_i P_j)` gives
`cos(2θ) P_i Q_j + sin(2θ) V_j`. -/
theorem edgeGate_conj_P_mul_Q {T : V → PauliTriple} {i j : V} (hij : i ≠ j) (θ : ℝ) :
    (NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i j (T i).P (T j).P))ᴴ *
        twoQubitOp i j (T i).P (T j).Q *
        NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i j (T i).P (T j).P) =
      (Real.cos (2 * θ) : ℂ) • twoQubitOp i j (T i).P (T j).Q +
        (Real.sin (2 * θ) : ℂ) • singleQubitOp j (T j).V := by
  let A := twoQubitOp i j (T i).P (T j).P
  have hAH : A.IsHermitian := twoQubitOp_P_isHermitian hij
  have hAsq : A * A = 1 := twoQubitOp_P_mul_self hij
  have hAPQ : A * twoQubitOp i j (T i).P (T j).Q = I • singleQubitOp j (T j).V := by
    simp only [A, twoQubitOp_eq_mul]
    calc
      singleQubitOp i (T i).P * singleQubitOp j (T j).P *
          (singleQubitOp i (T i).P * singleQubitOp j (T j).Q) =
          (singleQubitOp i (T i).P * singleQubitOp i (T i).P) *
          (singleQubitOp j (T j).P * singleQubitOp j (T j).Q) := by
        rw [mul_assoc, ← mul_assoc (singleQubitOp j (T j).P), singleQubitOp_comm hij.symm,
          mul_assoc, ← mul_assoc]
      _ = I • singleQubitOp j (T j).V := by
        rw [singleQubitOp_mul_same, singleQubitOp_mul_same, (T i).P_sq, (T j).P_mul_Q,
          singleQubitOp_one, one_mul, singleQubitOp_smul]
  have hanti : A * twoQubitOp i j (T i).P (T j).Q = -(twoQubitOp i j (T i).P (T j).Q * A) := by
    rw [hAPQ]
    simp only [A, twoQubitOp_eq_mul]
    calc
      I • singleQubitOp j (T j).V =
          -((singleQubitOp i (T i).P * singleQubitOp i (T i).P) *
            (singleQubitOp j (T j).Q * singleQubitOp j (T j).P)) := by
        rw [singleQubitOp_mul_same, singleQubitOp_mul_same, (T i).P_sq, (T j).Q_mul_P,
          singleQubitOp_one, one_mul, singleQubitOp_neg, singleQubitOp_smul, neg_neg]
      _ = -(singleQubitOp i (T i).P * singleQubitOp j (T j).Q *
            (singleQubitOp i (T i).P * singleQubitOp j (T j).P)) := by
        congr 1
        conv_lhs =>
          rw [mul_assoc, ← mul_assoc (singleQubitOp i (T i).P) (singleQubitOp j (T j).Q),
            singleQubitOp_comm hij, mul_assoc, ← mul_assoc]
  rw [conj_involution_exp_anticomm A _ hAH hAsq hanti θ, hAPQ, smul_smul]
  have hcoeff : -((I * (Real.sin (2 * θ) : ℂ)) * I) = (Real.sin (2 * θ) : ℂ) := by
    have hI2 : I * I = -1 := I_mul_I
    linear_combination -(Real.sin (2 * θ) : ℂ) * hI2
  rw [sub_eq_add_neg, ← neg_smul, hcoeff]

/-- Single-edge conjugation of `Q_i P_j` by `exp(i θ P_i P_j)` gives
`cos(2θ) Q_i P_j + sin(2θ) V_i`. -/
theorem edgeGate_conj_Q_mul_P {T : V → PauliTriple} {i j : V} (hij : i ≠ j) (θ : ℝ) :
    (NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i j (T i).P (T j).P))ᴴ *
        twoQubitOp i j (T i).Q (T j).P *
        NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i j (T i).P (T j).P) =
      (Real.cos (2 * θ) : ℂ) • twoQubitOp i j (T i).Q (T j).P +
        (Real.sin (2 * θ) : ℂ) • singleQubitOp i (T i).V := by
  have h1 : twoQubitOp i j (T i).P (T j).P = twoQubitOp j i (T j).P (T i).P := by
    rw [twoQubitOp_eq_mul, twoQubitOp_eq_mul, singleQubitOp_comm hij]
  have h2 : twoQubitOp i j (T i).Q (T j).P = twoQubitOp j i (T j).P (T i).Q := by
    rw [twoQubitOp_eq_mul, twoQubitOp_eq_mul, singleQubitOp_comm hij]
  rw [h1, h2]
  exact edgeGate_conj_P_mul_Q hij.symm θ

/-- Single-edge conjugation of `V_i V_j` by `exp(i θ P_i P_j)` leaves `V_i V_j` invariant. -/
theorem edgeGate_conj_V_mul_V {T : V → PauliTriple} {i j : V} (hij : i ≠ j) (θ : ℝ) :
    (NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i j (T i).P (T j).P))ᴴ *
        twoQubitOp i j (T i).V (T j).V *
        NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i j (T i).P (T j).P) =
      twoQubitOp i j (T i).V (T j).V := by
  let A := twoQubitOp i j (T i).P (T j).P
  have hAH : A.IsHermitian := twoQubitOp_P_isHermitian hij
  have hAsq : A * A = 1 := twoQubitOp_P_mul_self hij
  have hcomm : A * twoQubitOp i j (T i).V (T j).V = twoQubitOp i j (T i).V (T j).V * A := by
    simp only [A, twoQubitOp_eq_mul]
    calc
      singleQubitOp i (T i).P * singleQubitOp j (T j).P *
          (singleQubitOp i (T i).V * singleQubitOp j (T j).V) =
          (singleQubitOp i (T i).P * singleQubitOp i (T i).V) *
          (singleQubitOp j (T j).P * singleQubitOp j (T j).V) := by
        rw [mul_assoc, ← mul_assoc (singleQubitOp j (T j).P), singleQubitOp_comm hij.symm,
          mul_assoc, ← mul_assoc]
      _ = (singleQubitOp i (T i).V * singleQubitOp i (T i).P) *
          (singleQubitOp j (T j).V * singleQubitOp j (T j).P) := by
        rw [singleQubitOp_mul_same, singleQubitOp_mul_same, singleQubitOp_mul_same,
          singleQubitOp_mul_same, (T i).P_mul_V, (T j).P_mul_V, (T i).V_mul_P, (T j).V_mul_P,
          singleQubitOp_neg, singleQubitOp_neg, neg_mul_neg]
      _ = singleQubitOp i (T i).V * singleQubitOp j (T j).V *
          (singleQubitOp i (T i).P * singleQubitOp j (T j).P) := by
        rw [mul_assoc, ← mul_assoc (singleQubitOp i (T i).P) (singleQubitOp j (T j).V),
          singleQubitOp_comm hij, mul_assoc, ← mul_assoc]
  exact conj_involution_exp_comm A _ hAH hAsq hcomm θ

/-- Single-edge conjugation of `Q_i Q_j` by `exp(i θ P_i P_j)` leaves `Q_i Q_j` invariant. -/
theorem edgeGate_conj_Q_mul_Q {T : V → PauliTriple} {i j : V} (hij : i ≠ j) (θ : ℝ) :
    (NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i j (T i).P (T j).P))ᴴ *
        twoQubitOp i j (T i).Q (T j).Q *
        NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i j (T i).P (T j).P) =
      twoQubitOp i j (T i).Q (T j).Q := by
  let A := twoQubitOp i j (T i).P (T j).P
  have hAH : A.IsHermitian := twoQubitOp_P_isHermitian hij
  have hAsq : A * A = 1 := twoQubitOp_P_mul_self hij
  have hcomm : A * twoQubitOp i j (T i).Q (T j).Q = twoQubitOp i j (T i).Q (T j).Q * A := by
    simp only [A, twoQubitOp_eq_mul]
    calc
      singleQubitOp i (T i).P * singleQubitOp j (T j).P *
          (singleQubitOp i (T i).Q * singleQubitOp j (T j).Q) =
          (singleQubitOp i (T i).P * singleQubitOp i (T i).Q) *
          (singleQubitOp j (T j).P * singleQubitOp j (T j).Q) := by
        rw [mul_assoc, ← mul_assoc (singleQubitOp j (T j).P), singleQubitOp_comm hij.symm,
          mul_assoc, ← mul_assoc]
      _ = (singleQubitOp i (T i).Q * singleQubitOp i (T i).P) *
          (singleQubitOp j (T j).Q * singleQubitOp j (T j).P) := by
        rw [singleQubitOp_mul_same, singleQubitOp_mul_same, singleQubitOp_mul_same,
          singleQubitOp_mul_same, (T i).P_mul_Q, (T j).P_mul_Q, (T i).Q_mul_P, (T j).Q_mul_P,
          singleQubitOp_neg, singleQubitOp_neg, neg_mul_neg]
      _ = singleQubitOp i (T i).Q * singleQubitOp j (T j).Q *
          (singleQubitOp i (T i).P * singleQubitOp j (T j).P) := by
        rw [mul_assoc, ← mul_assoc (singleQubitOp i (T i).P) (singleQubitOp j (T j).Q),
          singleQubitOp_comm hij, mul_assoc, ← mul_assoc]
  exact conj_involution_exp_comm A _ hAH hAsq hcomm θ

/-- Single-edge conjugation of `P_i V_j` by `exp(i θ P_i P_j)` gives
`cos(2θ) P_i V_j - sin(2θ) Q_j`. -/
theorem edgeGate_conj_P_mul_V {T : V → PauliTriple} {i j : V} (hij : i ≠ j) (θ : ℝ) :
    (NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i j (T i).P (T j).P))ᴴ *
        twoQubitOp i j (T i).P (T j).V *
        NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i j (T i).P (T j).P) =
      (Real.cos (2 * θ) : ℂ) • twoQubitOp i j (T i).P (T j).V -
        (Real.sin (2 * θ) : ℂ) • singleQubitOp j (T j).Q := by
  let A := twoQubitOp i j (T i).P (T j).P
  have hAH : A.IsHermitian := twoQubitOp_P_isHermitian hij
  have hAsq : A * A = 1 := twoQubitOp_P_mul_self hij
  have hAPV : A * twoQubitOp i j (T i).P (T j).V = (-I) • singleQubitOp j (T j).Q := by
    simp only [A, twoQubitOp_eq_mul]
    calc
      singleQubitOp i (T i).P * singleQubitOp j (T j).P *
          (singleQubitOp i (T i).P * singleQubitOp j (T j).V) =
          (singleQubitOp i (T i).P * singleQubitOp i (T i).P) *
          (singleQubitOp j (T j).P * singleQubitOp j (T j).V) := by
        rw [mul_assoc, ← mul_assoc (singleQubitOp j (T j).P), singleQubitOp_comm hij.symm,
          mul_assoc, ← mul_assoc]
      _ = (-I) • singleQubitOp j (T j).Q := by
        rw [singleQubitOp_mul_same, singleQubitOp_mul_same, (T i).P_sq, (T j).P_mul_V,
          singleQubitOp_one, one_mul, ← neg_smul, singleQubitOp_smul]
  have hanti : A * twoQubitOp i j (T i).P (T j).V = -(twoQubitOp i j (T i).P (T j).V * A) := by
    rw [hAPV]
    simp only [A, twoQubitOp_eq_mul]
    calc
      (-I) • singleQubitOp j (T j).Q =
          -((singleQubitOp i (T i).P * singleQubitOp i (T i).P) *
            (singleQubitOp j (T j).V * singleQubitOp j (T j).P)) := by
        rw [singleQubitOp_mul_same, singleQubitOp_mul_same, (T i).P_sq, (T j).V_mul_P,
          singleQubitOp_one, one_mul, singleQubitOp_smul, neg_smul]
      _ = -(singleQubitOp i (T i).P * singleQubitOp j (T j).V *
            (singleQubitOp i (T i).P * singleQubitOp j (T j).P)) := by
        congr 1
        conv_lhs =>
          rw [mul_assoc, ← mul_assoc (singleQubitOp i (T i).P) (singleQubitOp j (T j).V),
            singleQubitOp_comm hij, mul_assoc, ← mul_assoc]
  rw [conj_involution_exp_anticomm A _ hAH hAsq hanti θ, hAPV, smul_smul]
  have hcoeff : (I * (Real.sin (2 * θ) : ℂ)) * (-I) = (Real.sin (2 * θ) : ℂ) := by
    have hI2 : I * I = -1 := I_mul_I
    linear_combination -(Real.sin (2 * θ) : ℂ) * hI2
  rw [hcoeff]

/-- Single-edge conjugation of `V_i P_j` by `exp(i θ P_i P_j)` gives
`cos(2θ) V_i P_j - sin(2θ) Q_i`. -/
theorem edgeGate_conj_V_mul_P {T : V → PauliTriple} {i j : V} (hij : i ≠ j) (θ : ℝ) :
    (NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i j (T i).P (T j).P))ᴴ *
        twoQubitOp i j (T i).V (T j).P *
        NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i j (T i).P (T j).P) =
      (Real.cos (2 * θ) : ℂ) • twoQubitOp i j (T i).V (T j).P -
        (Real.sin (2 * θ) : ℂ) • singleQubitOp i (T i).Q := by
  have h1 : twoQubitOp i j (T i).P (T j).P = twoQubitOp j i (T j).P (T i).P := by
    rw [twoQubitOp_eq_mul, twoQubitOp_eq_mul, singleQubitOp_comm hij]
  have h2 : twoQubitOp i j (T i).V (T j).P = twoQubitOp j i (T j).P (T i).V := by
    rw [twoQubitOp_eq_mul, twoQubitOp_eq_mul, singleQubitOp_comm hij]
  rw [h1, h2]
  exact edgeGate_conj_P_mul_V hij.symm θ

/-- Single-edge conjugation of `V_i Q_j` by `exp(i θ P_i P_j)` leaves `V_i Q_j` invariant. -/
theorem edgeGate_conj_V_mul_Q {T : V → PauliTriple} {i j : V} (hij : i ≠ j) (θ : ℝ) :
    (NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i j (T i).P (T j).P))ᴴ *
        twoQubitOp i j (T i).V (T j).Q *
        NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i j (T i).P (T j).P) =
      twoQubitOp i j (T i).V (T j).Q := by
  let A := twoQubitOp i j (T i).P (T j).P
  have hAH : A.IsHermitian := twoQubitOp_P_isHermitian hij
  have hAsq : A * A = 1 := twoQubitOp_P_mul_self hij
  have hcomm : A * twoQubitOp i j (T i).V (T j).Q = twoQubitOp i j (T i).V (T j).Q * A := by
    simp only [A, twoQubitOp_eq_mul]
    calc
      singleQubitOp i (T i).P * singleQubitOp j (T j).P *
          (singleQubitOp i (T i).V * singleQubitOp j (T j).Q) =
          (singleQubitOp i (T i).P * singleQubitOp i (T i).V) *
          (singleQubitOp j (T j).P * singleQubitOp j (T j).Q) := by
        rw [mul_assoc, ← mul_assoc (singleQubitOp j (T j).P), singleQubitOp_comm hij.symm,
          mul_assoc, ← mul_assoc]
      _ = (singleQubitOp i (T i).V * singleQubitOp i (T i).P) *
          (singleQubitOp j (T j).Q * singleQubitOp j (T j).P) := by
        rw [singleQubitOp_mul_same, singleQubitOp_mul_same, singleQubitOp_mul_same,
          singleQubitOp_mul_same, (T i).P_mul_V, (T j).P_mul_Q, (T i).V_mul_P, (T j).Q_mul_P,
          singleQubitOp_neg, singleQubitOp_neg, neg_mul, mul_neg]
      _ = singleQubitOp i (T i).V * singleQubitOp j (T j).Q *
          (singleQubitOp i (T i).P * singleQubitOp j (T j).P) := by
        rw [mul_assoc, ← mul_assoc (singleQubitOp i (T i).P) (singleQubitOp j (T j).Q),
          singleQubitOp_comm hij, mul_assoc, ← mul_assoc]
  exact conj_involution_exp_comm A _ hAH hAsq hcomm θ

/-- Single-edge conjugation of `Q_i V_j` by `exp(i θ P_i P_j)` leaves `Q_i V_j` invariant. -/
theorem edgeGate_conj_Q_mul_V {T : V → PauliTriple} {i j : V} (hij : i ≠ j) (θ : ℝ) :
    (NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i j (T i).P (T j).P))ᴴ *
        twoQubitOp i j (T i).Q (T j).V *
        NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i j (T i).P (T j).P) =
      twoQubitOp i j (T i).Q (T j).V := by
  have h1 : twoQubitOp i j (T i).P (T j).P = twoQubitOp j i (T j).P (T i).P := by
    rw [twoQubitOp_eq_mul, twoQubitOp_eq_mul, singleQubitOp_comm hij]
  have h2 : twoQubitOp i j (T i).Q (T j).V = twoQubitOp j i (T j).V (T i).Q := by
    rw [twoQubitOp_eq_mul, twoQubitOp_eq_mul, singleQubitOp_comm hij]
  rw [h1, h2]
  exact edgeGate_conj_V_mul_Q hij.symm θ

/-- Single-edge conjugation of `P_i P_j` by `exp(i θ P_i P_j)` leaves `P_i P_j` invariant. -/
theorem edgeGate_conj_P_mul_P {T : V → PauliTriple} {i j : V} (hij : i ≠ j) (θ : ℝ) :
    (NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i j (T i).P (T j).P))ᴴ *
        twoQubitOp i j (T i).P (T j).P *
        NormedSpace.exp (((θ : ℂ) * I) • twoQubitOp i j (T i).P (T j).P) =
      twoQubitOp i j (T i).P (T j).P := by
  let A := twoQubitOp i j (T i).P (T j).P
  exact conj_involution_exp_comm A A
    (twoQubitOp_P_isHermitian hij) (twoQubitOp_P_mul_self hij) rfl θ

end CommutingCircuit

end Papers.arxiv_2209_02589
