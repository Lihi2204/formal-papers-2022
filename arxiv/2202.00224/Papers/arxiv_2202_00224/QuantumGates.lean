module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Rasoodl Faridi, Faraz Masood, Ali
   Haider Thabet Shamsan, Mohammad Luqman, Monir Yahya Salmony, "Blockchain in the Quantum
   World", arXiv:2202.00224, https://arxiv.org/abs/2202.00224, DOI:
   https://doi.org/10.14569/IJACSA.2022.0130167. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Gates, Qubit States, and the Hadamard Transform

Formalizes the quantum gate, qubit superposition, and Hadamard transform statements from
Section III.B (Equations (1)–(3)) of Faridi et al., *"Blockchain in the Quantum World"*
(`arXiv:2202.00224`), built directly on canonical `Cslib.Quantum` and `Mathlib` carriers under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2202_00224.nandBit`: classical two-input Boolean NAND gate.
* `Papers.arxiv_2202_00224.toffoliBit`, `toffoliMod2`: classical reversible Toffoli gate on
  `Fin 3 → Bool` and `(ZMod 2)³`.
* `Papers.arxiv_2202_00224.ketZero`, `ketOne`, `ketPlus`: single-qubit computational basis
  states `|0⟩`, `|1⟩` (Equation (1)) and equal superposition `(|0⟩ + |1⟩) / √2`.
* `Papers.arxiv_2202_00224.hadamardOuterProduct`: outer-product expansion
  `1/√2 ∑_{a,b} (-1)^{ab} |a⟩⟨b|` of the Hadamard matrix (repaired Equation (3)).
* `Papers.arxiv_2202_00224.printedEq3RHS`: literal printed outer-product sum in Equation (3)
  carrying an extra factor `(-1)`.
* `Papers.arxiv_2202_00224.hadamardN`: `n`-qubit Hadamard transform `H^{⊗ n}` via
  `Cslib.Quantum.hadamardTransform`.

## Main results

* `nandBit_not_injective`: classical NAND is non-reversible.
* `toffoliBit_bijective`, `toffoliMod2_bijective`, `toffoliBit_simulates_nand`,
  `toffoli_gate_apply_ket`, `toffoli_gate_mul_self`: Toffoli reversibility, NAND simulation at
  `γ = 1`, and unitary agreement with `Cslib.Quantum.Gate.toffoli`.
* `qubit_decomposition`, `qubit_decomposition_unique`, `norm_ketPlus`, `finrank_qubits`:
  Equation (2) expansion, normalized superposition probabilities, and `2^n` complex dimension of
  `n` qubits.
* `printedEq3RHS_eq_neg_hadamard`, `printedEq3RHS_ne_hadamard`,
  `hadamardMatrix_eq_outerProduct`, `hadamard_unitary`, `hadamard_hermitian`,
  `hadamard_involutive`: verified sign discrepancy in printed Equation (3) together with the
  repaired outer-product identity and unitary/Hermitian/involution properties.
* `hadamardN_ket_zero_apply`, `measureProb_hadamardN_ket_singleton`: `H^{⊗ n}` sends any
  computational basis state to a uniform-probability superposition over `{0, 1}^n`.
-/

public section

namespace Papers.arxiv_2202_00224

open Cslib.Quantum

/-! ### Classical NAND and Reversible Toffoli Gate (Section III.B, lines 173–176) -/

/-- Classical two-input Boolean NAND gate `(α, β) ↦ ¬(α ∧ β)`. -/
def nandBit (a b : Bool) : Bool :=
  !(a && b)

/-- Classical NAND is not reversible: distinct input pairs collide at output `true`. -/
theorem nandBit_not_injective : ¬ Function.Injective (fun p : Bool × Bool ↦ nandBit p.1 p.2) := by
  intro hinj
  have hEq : nandBit false false = nandBit false true := rfl
  have hPair : (false, false) = (false, true) := hinj hEq
  cases hPair

/-- Classical 3-bit Toffoli gate `(α, β, γ) ↦ (α, β, γ ⊕ (α ∧ β))`. -/
def toffoliBit (x : Fin 3 → Bool) : Fin 3 → Bool :=
  Function.update x 2 (x 2 ^^ (x 0 && x 1))

/-- The classical Toffoli gate is an involution. -/
theorem toffoliBit_involutive : Function.Involutive toffoliBit := by
  intro x
  funext i
  fin_cases i <;> simp [toffoliBit, Function.update]

/-- The classical Toffoli gate is reversible (bijective). -/
theorem toffoliBit_bijective : Function.Bijective toffoliBit :=
  toffoliBit_involutive.bijective

/-- With target bit `γ = true`, the Toffoli gate simulates `α NAND β` (Section III.B, line 176). -/
theorem toffoliBit_simulates_nand (a b : Bool) :
    toffoliBit ![a, b, true] = ![a, b, nandBit a b] := by
  funext i
  fin_cases i <;> cases a <;> cases b <;> rfl

/-- Arithmetic `ZMod 2` form `(α, β, γ) ↦ (α, β, γ + α * β)` of the Toffoli gate
(Section III.B, line 176). -/
def toffoliMod2 (p : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (p.1, p.2.1, p.2.2 + p.1 * p.2.1)

/-- The `ZMod 2` Toffoli gate is involutive (hence reversible). -/
theorem toffoliMod2_involutive : Function.Involutive toffoliMod2 := by
  rintro ⟨a, b, c⟩
  have h2 : (2 : ZMod 2) = 0 := rfl
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp [toffoliMod2]
  calc
    c + a * b + a * b = c + (2 : ZMod 2) * (a * b) := by ring
    _ = c := by rw [h2, zero_mul, add_zero]

/-- The `ZMod 2` Toffoli gate is bijective. -/
theorem toffoliMod2_bijective : Function.Bijective toffoliMod2 :=
  toffoliMod2_involutive.bijective

/-- Evaluating `toffoliMod2` at `γ = 1` produces `1 + α * β = 1 - α * β` in `ZMod 2`, i.e.
`α NAND β`. -/
theorem toffoliMod2_simulates_nand (a b : ZMod 2) :
    toffoliMod2 (a, b, 1) = (a, b, 1 + a * b) ∧
      (1 + a * b = 0 ↔ a = 1 ∧ b = 1) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    fin_cases a <;> fin_cases b <;> first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)
  · rintro ⟨rfl, rfl⟩
    decide

/-- Canonical quantum Toffoli gate placed on wires `0, 1, 2` agrees with `toffoliBit` on every
computational basis ket `|x⟩`. -/
theorem toffoli_gate_apply_ket (x : Fin 3 → Bool) :
    (PlacedGate.mk 3 Gate.toffoli (Function.Embedding.refl (Fin 3))).eval (ket x) =
      ket (toffoliBit x) := by
  change (PlacedGate.mk 3
      (Gate.ofPerm (Function.Involutive.toPerm toffoliBit toffoliBit_involutive))
      (Function.Embedding.refl (Fin 3))).eval (ket x) = ket (toffoliBit x)
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext i
  have h := splitEquiv_symm_apply_wire (Function.Embedding.refl (Fin 3))
    (Function.Involutive.toPerm toffoliBit toffoliBit_involutive
      (x ∘ Function.Embedding.refl (Fin 3)))
    (splitEquiv (Function.Embedding.refl (Fin 3)) x).2 i
  have hcomp : x ∘ ⇑(Function.Embedding.refl (Fin 3)) = x := rfl
  simpa [Function.Involutive.coe_toPerm, hcomp] using h

/-- The unitary quantum Toffoli gate `Cslib.Quantum.Gate.toffoli` is its own inverse. -/
theorem toffoli_gate_mul_self : Gate.toffoli * Gate.toffoli = 1 := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply]
  have hentry : ∀ a b : Fin 3 → Bool,
      (Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) a b =
        if a = toffoliBit b then 1 else 0 := fun a b ↦ by
    change (Gate.ofPerm (Function.Involutive.toPerm toffoliBit toffoliBit_involutive) :
        Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) a b = _
    rw [Gate.ofPerm_apply, Function.Involutive.coe_toPerm]
  simp only [hentry]
  rw [Finset.sum_eq_single (toffoliBit x)]
  · rw [toffoliBit_involutive x]
    simp
  · intro z _ hz
    simp [hz]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-! ### Qubit Basis States, Superposition, and Dimension (Equations (1)–(2)) -/

/-- Computational basis state `|0⟩ = (1, 0)ᵀ` in `EuclideanSpace ℂ Bool` (Equation (1)). -/
noncomputable def ketZero : EuclideanSpace ℂ Bool :=
  ket false

/-- Computational basis state `|1⟩ = (0, 1)ᵀ` in `EuclideanSpace ℂ Bool` (Equation (1)). -/
noncomputable def ketOne : EuclideanSpace ℂ Bool :=
  ket true

/-- Coordinate evaluation of `|0⟩` matches `(1, 0)ᵀ` (Equation (1)). -/
theorem ketZero_apply : ketZero.ofLp false = 1 ∧ ketZero.ofLp true = 0 := by
  simp [ketZero, ket_apply]

/-- Coordinate evaluation of `|1⟩` matches `(0, 1)ᵀ` (Equation (1)). -/
theorem ketOne_apply : ketOne.ofLp false = 0 ∧ ketOne.ofLp true = 1 := by
  simp [ketOne, ket_apply]

/-- Every single-qubit state `|ψ⟩` expands as `p|0⟩ + q|1⟩` (Equation (2)). -/
theorem qubit_decomposition (ψ : EuclideanSpace ℂ Bool) :
    ψ = ψ.ofLp false • ketZero + ψ.ofLp true • ketOne := by
  have h := sum_smul_ket ψ
  simpa [Fintype.sum_bool, ketZero, ketOne, add_comm] using h.symm

/-- The coefficients `(p, q)` in Equation (2) `|ψ⟩ = p|0⟩ + q|1⟩` are uniquely determined. -/
theorem qubit_decomposition_unique {p q p' q' : ℂ}
    (h : p • ketZero + q • ketOne = p' • ketZero + q' • ketOne) :
    p = p' ∧ q = q' := by
  have h0 := congrArg (fun v : EuclideanSpace ℂ Bool ↦ v.ofLp false) h
  have h1 := congrArg (fun v : EuclideanSpace ℂ Bool ↦ v.ofLp true) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ketZero_apply.1, ketZero_apply.2,
    ketOne_apply.1, ketOne_apply.2, mul_one, mul_zero, add_zero, zero_add] at h0 h1
  exact ⟨h0, h1⟩

/-- The equal superposition state `|+⟩ = (|0⟩ + |1⟩) / √2` (Section III.B, line 176). -/
noncomputable def ketPlus : EuclideanSpace ℂ Bool :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ketZero + ketOne)

/-- The superposition `|+⟩ = (|0⟩ + |1⟩) / √2` is a unit vector. -/
theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  have hsq : ‖ketPlus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [ketPlus, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ketZero_apply.1,
      ketZero_apply.2, ketOne_apply.1, ketOne_apply.2, add_zero, zero_add, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg 2),
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg ketPlus]

/-- Measuring `|+⟩` yields outcome `|0⟩` and outcome `|1⟩` each with probability `1/2`. -/
theorem measureProb_ketPlus :
    measureProb ketPlus {false} = 1 / 2 ∧ measureProb ketPlus {true} = 1 / 2 := by
  simp only [measureProb, Finset.sum_singleton, ketPlus, PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul, ketZero_apply.1, ketZero_apply.2, ketOne_apply.1, ketOne_apply.2, add_zero,
    zero_add, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The complex Hilbert space `Qubits n` of `n` qubits has complex dimension `2^n`
(Section III.B, line 192). -/
theorem finrank_qubits (n : ℕ) : Module.finrank ℂ (Qubits n) = 2 ^ n := by
  change Module.finrank ℂ (EuclideanSpace ℂ (Fin n → Bool)) = 2 ^ n
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-! ### Hadamard Gate, Equation (3) Discrepancy & Repair, and `H^{⊗ n}` -/

/-- Repaired outer-product expansion `(1 / √2) ∑_{a, b ∈ {0, 1}} (-1)^{ab} |a⟩⟨b|` for the
Hadamard matrix (repaired Equation (3)). -/
noncomputable def hadamardOuterProduct : Matrix Bool Bool ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    ∑ a : Bool, ∑ b : Bool,
      (if a && b then (-1 : ℂ) else 1) •
        Matrix.vecMulVec (ket a).ofLp (star (ket b).ofLp)

/-- Literal printed RHS of Equation (3) in `paper.md` (line 199),
which carries a spurious leading factor `(-1)`. -/
noncomputable def printedEq3RHS : Matrix Bool Bool ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    ∑ a : Bool, ∑ b : Bool,
      ((-1 : ℂ) * (if a && b then (-1 : ℂ) else 1)) •
        Matrix.vecMulVec (ket a).ofLp (star (ket b).ofLp)

/-- **Repaired Equation (3)**: `Cslib.Quantum.Gate.hadamardMatrix` equals the outer-product sum
`(1 / √2) ∑_{a, b} (-1)^{ab} |a⟩⟨b|`. -/
theorem hadamardMatrix_eq_outerProduct : Gate.hadamardMatrix = hadamardOuterProduct := by
  ext i j
  cases i <;> cases j <;>
    simp [Gate.hadamardMatrix, hadamardOuterProduct, Matrix.vecMulVec_apply, ket_apply, mul_comm]

/-- **Equation (3) printed sign discrepancy**: the literal printed RHS of Equation (3) equals
`-H` rather than `H`. -/
theorem printedEq3RHS_eq_neg_hadamard : printedEq3RHS = -Gate.hadamardMatrix := by
  ext i j
  cases i <;> cases j <;>
    simp [Gate.hadamardMatrix, printedEq3RHS, Matrix.vecMulVec_apply, ket_apply, mul_comm]

/-- Counterexample showing the literal printed RHS of Equation (3) differs from `H` at entry
`(false, false)`. -/
theorem printedEq3RHS_ne_hadamard : printedEq3RHS ≠ Gate.hadamardMatrix := by
  intro hEq
  have hEntry := congrArg (fun M : Matrix Bool Bool ℂ ↦ M false false) hEq
  rw [printedEq3RHS_eq_neg_hadamard] at hEntry
  simp only [Matrix.neg_apply, Gate.hadamardMatrix, Bool.false_and, Bool.false_eq_true,
    ite_false, one_mul] at hEntry
  have hInvNe : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    have hPos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    exact Complex.ofReal_ne_zero.mpr hPos.ne'
  have hTwo : (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 0 := by
    calc
      (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by ring
      _ = 0 := by rw [← neg_eq_iff_add_eq_zero]; exact hEntry
  exact mul_ne_zero (by norm_num) hInvNe hTwo

/-- The Hadamard matrix is unitary (recalled from `CslibFrontier`). -/
theorem hadamard_unitary : Gate.hadamardMatrix ∈ Matrix.unitaryGroup Bool ℂ :=
  Gate.hadamardMatrix_mem_unitaryGroup

/-- The Hadamard matrix is Hermitian (recalled from `CslibFrontier`). -/
theorem hadamard_hermitian : star Gate.hadamardMatrix = Gate.hadamardMatrix :=
  Gate.star_hadamardMatrix

/-- The Hadamard gate is its own inverse (recalled from `CslibFrontier`). -/
theorem hadamard_involutive : Gate.hadamard * Gate.hadamard = 1 :=
  Gate.hadamard_mul_self

/-- The `n`-qubit Hadamard transform `H^{⊗ n}` acting on `Qubits n`, instantiated from
`Cslib.Quantum.hadamardTransform`. -/
noncomputable def hadamardN (n : ℕ) : Qubits n →ₗᵢ[ℂ] Qubits n :=
  hadamardTransform (Equiv.prodUnique (Fin n → Bool) Unit).symm

/-- Applying `H^{⊗ n}` to `|0^n⟩` produces the uniform superposition over all `2^n` basis states
with identical amplitude `1 / √(2^n)` (Section III.B, line 202). -/
theorem hadamardN_ket_zero_apply (n : ℕ) (x : Fin n → Bool) :
    (hadamardN n (ket (fun _ : Fin n ↦ false))).ofLp x =
      (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := by
  have h := hadamardTransform_ket (Equiv.prodUnique (Fin n → Bool) Unit).symm
    (fun _ : Fin n ↦ false) x
  have hzero : (fun _ : Fin n ↦ false) = (0 : Fin n → Bool) := rfl
  simp only [Equiv.prodUnique_symm_apply, ite_true, Fintype.card_fin] at h
  change (hadamardTransform (Equiv.prodUnique (Fin n → Bool) Unit).symm
    (ket (fun _ : Fin n ↦ false))).ofLp x = _
  rw [h, hzero, zero_dotProduct]
  change (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * ((Cslib.BitString.signVal false : ℝ) : ℂ) = _
  simp [Cslib.BitString.signVal]

/-- Applying `H^{⊗ n}` to any computational basis state `|y⟩` (including all-`0` or all-`1`
states) yields an equal-probability superposition where every basis state `|x⟩` has Born
measurement probability `1 / 2^n` (Section III.B, line 202). -/
theorem measureProb_hadamardN_ket_singleton (n : ℕ) (y x : Fin n → Bool) :
    measureProb (hadamardN n (ket y)) {x} = ((2 : ℝ) ^ n)⁻¹ := by
  have h := hadamardTransform_ket (Equiv.prodUnique (Fin n → Bool) Unit).symm y x
  simp only [Equiv.prodUnique_symm_apply, ite_true, Fintype.card_fin] at h
  have hamp : (hadamardN n (ket y)).ofLp x =
      (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * ((Cslib.BitString.signVal (y ⬝ᵥ x) : ℝ) : ℂ) :=
    h
  have hsign : |Cslib.BitString.signVal (y ⬝ᵥ x)| = 1 := by
    cases y ⬝ᵥ x <;> simp [Cslib.BitString.signVal]
  simp only [measureProb, Finset.sum_singleton, hamp, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, hsign, mul_one, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]

end Papers.arxiv_2202_00224
