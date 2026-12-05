module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipe Chagas Ferraz, "Quantum Algorithm
   based on Quantum Fourier Transform for Register-by-Constant Addition", arXiv:2207.05309,
   https://arxiv.org/abs/2207.05309. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.Register
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2207_05309.KroneckerEquiv
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctness of the QFT Register-by-Constant Adder, Draper's Adder, and Gate Complexity

This module proves the full correctness of Filipe Chagas Ferraz's QFT register-by-constant
addition algorithm (`arXiv:2207.05309`, Algorithm 1, Section 3 Eqs. (4) & (7), Section 4
Eqs. (12)–(16)), formalizes Draper's register-by-register addition algorithm and its
`N(N + 1) / 2` controlled-`R_l` circuit (Section 2, Eqs. (1)–(3)), establishes the operation-count
and `O(N ^ 2)` complexity comparisons (Section 3, lines 198–200), and verifies concrete
non-degenerate witnesses.

## Main definitions

* `Papers.arxiv_2207_05309.regByConstAdderZMod`: the unitary operator
  `U_+(c) = U_QFT† · U_{φ(+)}(c) · U_QFT` on `ZMod (2 ^ N)` (Section 3, Eq. (4)).
* `Papers.arxiv_2207_05309.regByConstAdder`: Algorithm 1's unitary operator on `Qubits N` using
  the `N`-gate single-qubit circuit `fourierAdderCircuit N c` between `qftQubits N` and its inverse.
* `Papers.arxiv_2207_05309.draperControlledPhaseCircuit`: the `N(N + 1) / 2` two-qubit
  controlled-`R_l` circuit between QFT and IQFT in Draper's adder (Section 2, line 105).
* `Papers.arxiv_2207_05309.draperAdder`, `Papers.arxiv_2207_05309.draperAdderZMod`: Draper's
  register-by-register adder `D` on `Qubits (N + N)` and `ZMod (2 ^ N) × ZMod (2 ^ N)`.
* `Papers.arxiv_2207_05309.qftGateCount`, `Papers.arxiv_2207_05309.regByConstTotalGateCount`:
  gate-count expressions `T_QFT(N) = N(N + 1)/2` and `T(N) = T_QFT(N) + N + T_IQFT(N)`.

## Main results

* `Papers.arxiv_2207_05309.unitaryEquiv_regByConstAdderZMod_ket` and
  `Papers.arxiv_2207_05309.unitaryEquiv_regByConstAdder_ket`:
  `U_+(c) |a⟩ = |a + c mod 2 ^ N⟩` for all `N : ℕ` and `c : ℤ` (Eqs. (14) & (16)).
* `Papers.arxiv_2207_05309.unitaryEquiv_regByConstAdderZMod_superposition` and
  `Papers.arxiv_2207_05309.unitaryEquiv_regByConstAdder_superposition`:
  superposition action `U_+(c) (∑ w_k |x_k⟩) = ∑ w_k |x_k + c mod 2 ^ N⟩` (Eq. (7)).
* `Papers.arxiv_2207_05309.measureProb_regByConstAdder_ket`,
  `Papers.arxiv_2207_05309.measure_regByConstAdder_ket`: measuring `U_+(c) |x⟩` produces
  `bigEndianAdd N x c` with probability `1`.
* `Papers.arxiv_2207_05309.draperControlledPhaseCircuit_length`,
  `Papers.arxiv_2207_05309.unitaryEquiv_draperAdder_ket`,
  `Papers.arxiv_2207_05309.unitaryEquiv_draperAdder_tensor_superposition`: Draper's adder uses
  `N(N + 1) / 2` controlled-`R_l` gates and implements Eqs. (1) & (2).
* `Papers.arxiv_2207_05309.regByConstTotalGateCount_eq`,
  `Papers.arxiv_2207_05309.regByConstTotalGateCount_isBigO`,
  `Papers.arxiv_2207_05309.fourierAdderCircuit_length_lt_draper`:
  `T(N) = N ^ 2 + 2 * N = O(N ^ 2)` and `N < N(N + 1)/2` for `N ≥ 2`.
-/

public section

namespace Papers.arxiv_2207_05309

open Matrix Finset Cslib.Quantum
open scoped Real

/-! ### Register-by-constant adder on `ZMod (2 ^ N)` (Section 3 Eq. (4) & Section 4) -/

/-- The register-by-constant addition unitary `U_+(c) = U_QFT† · U_{φ(+)}(c) · U_QFT` on
`ZMod (2 ^ N)` (`main.tex`, Section 3, Eq. (4)). -/
noncomputable def regByConstAdderZMod (N : ℕ) (c : ℤ) : unitaryGroup (ZMod (2 ^ N)) ℂ :=
  (qftRegister N)⁻¹ * fourierAddDiag N c * qftRegister N

/-- Applying `U_{φ(+)}(c)` to `|φ(x)⟩` shifts the Fourier phase to `|φ(x + c)⟩`
(`main.tex`, Section 4, Eqs. (12)–(13)). -/
theorem unitaryEquiv_fourierAddDiag_fourierState (N : ℕ) (c x : ℤ) :
    unitaryEquiv (fourierAddDiag N c) (fourierState N x) = fourierState N (x + c) := by
  ext j
  rw [unitaryEquiv_apply, mulVec, dotProduct, fourierState_apply]
  simp only [fourierAddDiag_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte,
    fourierState_apply]
  rw [mul_left_comm, ← zpow_add₀ (qftOmega_ne_zero N), ← mul_add, add_comm c x]

/-- **Section 4 Main Correctness Theorem (`main.tex`, Eq. (16))**: for every `N : ℕ`, basis state
`a : ZMod (2 ^ N)`, and integer constant `c : ℤ`, `U_+(c) |a⟩ = |a + c mod 2 ^ N⟩`. -/
theorem unitaryEquiv_regByConstAdderZMod_ket (N : ℕ) (c : ℤ) (a : ZMod (2 ^ N)) :
    unitaryEquiv (regByConstAdderZMod N c) (ket a) = ket (a + (c : ZMod (2 ^ N))) := by
  have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
  rw [regByConstAdderZMod, unitaryEquiv_mul, unitaryEquiv_mul, unitaryEquiv_qftRegister_ket,
    unitaryEquiv_fourierAddDiag_fourierState, unitaryEquiv_qftRegister_inv_fourierState,
    Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- **Section 4 Eq. (14)** (non-overflowing case): if `0 ≤ a + c < 2 ^ N`, then
`U_+(c) |a⟩ = |a + c⟩` without modular wrap-around, i.e. the resulting `ZMod (2 ^ N)` basis index
equals `ZMod.finEquiv (2 ^ N) ⟨(a + c).toNat, _⟩` with exact canonical value `(a + c).toNat`. -/
theorem unitaryEquiv_regByConstAdderZMod_ket_of_lt (N : ℕ) (a : ℕ) (c : ℤ)
    (hlo : 0 ≤ (a : ℤ) + c) (hhi : (a : ℤ) + c < (2 ^ N : ℕ)) :
    have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
    unitaryEquiv (regByConstAdderZMod N c) (ket (a : ZMod (2 ^ N))) =
        ket (ZMod.finEquiv (2 ^ N) ⟨((a : ℤ) + c).toNat, by omega⟩) ∧
      ((a : ZMod (2 ^ N)) + (c : ZMod (2 ^ N))).val = ((a : ℤ) + c).toNat := by
  have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
  have hlt : ((a : ℤ) + c).toNat < 2 ^ N := by omega
  have hcast : (a : ZMod (2 ^ N)) + (c : ZMod (2 ^ N)) =
      (((a : ℤ) + c).toNat : ZMod (2 ^ N)) := by
    rw [← Int.cast_natCast ((a : ℤ) + c).toNat, Int.toNat_of_nonneg hlo, Int.cast_add,
      Int.cast_natCast]
  have hfin : ZMod.finEquiv (2 ^ N) ⟨((a : ℤ) + c).toNat, hlt⟩ =
      (((a : ℤ) + c).toNat : ZMod (2 ^ N)) := by
    apply ZMod.val_injective
    rw [ZMod.val_finEquiv, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  refine ⟨?_, ?_⟩
  · rw [unitaryEquiv_regByConstAdderZMod_ket, hcast, hfin]
  · rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- Explicit natural-number modular form of Eq. (16) (`main.tex`, lines 332–336):
for any `a, c : ℕ`, `U_+(c) |a⟩ = |(a + c) % 2 ^ N⟩`. -/
theorem unitaryEquiv_regByConstAdderZMod_ket_nat (N a c : ℕ) :
    unitaryEquiv (regByConstAdderZMod N (c : ℤ)) (ket (a : ZMod (2 ^ N))) =
      ket (((a + c) % 2 ^ N : ℕ) : ZMod (2 ^ N)) := by
  rw [unitaryEquiv_regByConstAdderZMod_ket, Int.cast_natCast, ← Nat.cast_add,
    ZMod.natCast_mod]

/-- **Section 3 Eq. (7) on `ZMod (2 ^ N)`**: linearity of `U_+(c)` on any finite superposition
`|ψ⟩ = ∑_k w_k |x_k⟩`. -/
theorem unitaryEquiv_regByConstAdderZMod_superposition {ι : Type*} [Fintype ι] (N : ℕ) (c : ℤ)
    (w : ι → ℂ) (x : ι → ZMod (2 ^ N)) :
    unitaryEquiv (regByConstAdderZMod N c) (∑ k : ι, w k • ket (x k)) =
      ∑ k : ι, w k • ket (x k + (c : ZMod (2 ^ N))) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, unitaryEquiv_regByConstAdderZMod_ket]

/-- Matrix entries of `regByConstAdderZMod N c`: the permutation matrix shifting every index by
`c` modulo `2 ^ N`. -/
theorem regByConstAdderZMod_apply (N : ℕ) (c : ℤ) (y x : ZMod (2 ^ N)) :
    (regByConstAdderZMod N c : Matrix (ZMod (2 ^ N)) (ZMod (2 ^ N)) ℂ) y x =
      if y = x + (c : ZMod (2 ^ N)) then 1 else 0 := by
  have h := congrArg (fun v : EuclideanSpace ℂ (ZMod (2 ^ N)) ↦ v.ofLp y)
    (unitaryEquiv_regByConstAdderZMod_ket N c x)
  simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using h

/-- Adding zero is the identity operator: `U_+(0) = 1`. -/
@[simp]
theorem regByConstAdderZMod_zero (N : ℕ) : regByConstAdderZMod N 0 = 1 := by
  apply Subtype.ext
  ext y x
  simp [regByConstAdderZMod_apply, Matrix.one_apply]

/-- Group composition law: `U_+(c₁) * U_+(c₂) = U_+(c₁ + c₂)`. -/
theorem regByConstAdderZMod_mul (N : ℕ) (c₁ c₂ : ℤ) :
    regByConstAdderZMod N c₁ * regByConstAdderZMod N c₂ = regByConstAdderZMod N (c₁ + c₂) := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, regByConstAdderZMod_apply]
  simp only [regByConstAdderZMod_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ↓reduceIte, Int.cast_add, add_assoc, add_comm (c₂ : ZMod (2 ^ N)) (c₁ : ZMod (2 ^ N))]

/-- Inverse of `U_+(c)` is `U_+(-c)`. -/
theorem regByConstAdderZMod_inv (N : ℕ) (c : ℤ) :
    (regByConstAdderZMod N c)⁻¹ = regByConstAdderZMod N (-c) := by
  apply inv_eq_of_mul_eq_one_right
  rw [regByConstAdderZMod_mul, add_neg_cancel, regByConstAdderZMod_zero]

/-! ### Algorithm 1 on `Qubits N` using the `N`-gate circuit (Section 3) -/

/-- **Algorithm 1 (`alg:reg-by-const-adder`) unitary on `Qubits N`**: applies `U_QFT`, then the
`N` single-qubit gates `fourierAdderCircuit N c`, then `U_QFT†`. -/
noncomputable def regByConstAdder (N : ℕ) (c : ℤ) : unitaryGroup (Fin N → Bool) ℂ :=
  (qftQubits N)⁻¹ * Circuit.matrix (fourierAdderCircuit N c) * qftQubits N

/-- Helper: conjugation of a unitary matrix by an index equivalence commutes with inverse. -/
private theorem submatrix_unitary_inv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {V : unitaryGroup ι ℂ} {U : unitaryGroup κ ℂ} {e : ι ≃ κ}
    (hV : (V : Matrix ι ι ℂ) = (U : Matrix κ κ ℂ).submatrix e e) :
    ((V⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) =
      ((U⁻¹ : unitaryGroup κ ℂ) : Matrix κ κ ℂ).submatrix e e := by
  have hmul :
      ((U⁻¹ : unitaryGroup κ ℂ) : Matrix κ κ ℂ).submatrix e e * (V : Matrix ι ι ℂ) = 1 := by
    rw [hV, Matrix.submatrix_mul_equiv, ← Submonoid.coe_mul, inv_mul_cancel,
      Submonoid.coe_one, Matrix.submatrix_one_equiv]
  calc ((V⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ)
      = 1 * ((V⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) := (Matrix.one_mul _).symm
    _ = (((U⁻¹ : unitaryGroup κ ℂ) : Matrix κ κ ℂ).submatrix e e * (V : Matrix ι ι ℂ)) *
          ((V⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) := by rw [hmul]
    _ = ((U⁻¹ : unitaryGroup κ ℂ) : Matrix κ κ ℂ).submatrix e e *
          ((V : Matrix ι ι ℂ) * ((V⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ)) := Matrix.mul_assoc ..
    _ = ((U⁻¹ : unitaryGroup κ ℂ) : Matrix κ κ ℂ).submatrix e e := by
        rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, Matrix.mul_one]

/-- `regByConstAdder N c` is exactly `regByConstAdderZMod N c` reindexed along
`bigEndianZModEquiv N`. -/
theorem regByConstAdder_matrix_eq_submatrix (N : ℕ) (c : ℤ) :
    (regByConstAdder N c : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      (regByConstAdderZMod N c : Matrix (ZMod (2 ^ N)) (ZMod (2 ^ N)) ℂ).submatrix
        (bigEndianZModEquiv N) (bigEndianZModEquiv N) := by
  rw [regByConstAdder, regByConstAdderZMod]
  simp only [Submonoid.coe_mul, fourierAdderCircuit_matrix_eq_fourierAddDiag]
  have hqft : (qftQubits N : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      (qftRegister N : Matrix (ZMod (2 ^ N)) (ZMod (2 ^ N)) ℂ).submatrix
        (bigEndianZModEquiv N) (bigEndianZModEquiv N) := by
    ext y x
    exact qftQubits_apply N y x
  have hinv := submatrix_unitary_inv hqft
  rw [hinv, hqft, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- **Algorithm 1 Correctness on `Qubits N` (`main.tex`, Sections 3 & 4)**: on any computational
basis state `|x⟩` of an `N`-qubit big-endian register, Algorithm 1 maps `|x⟩` to
`|bigEndianAdd N x c⟩`. -/
theorem unitaryEquiv_regByConstAdder_ket (N : ℕ) (c : ℤ) (x : Fin N → Bool) :
    unitaryEquiv (regByConstAdder N c) (ket x) = ket (bigEndianAdd N x c) := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, ket_apply]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
    regByConstAdder_matrix_eq_submatrix, Matrix.submatrix_apply, regByConstAdderZMod_apply]
  have hiff : bigEndianZModEquiv N y = bigEndianZModEquiv N x + (c : ZMod (2 ^ N)) ↔
      y = bigEndianAdd N x c := by
    rw [← bigEndianZModEquiv_bigEndianAdd N x c, (bigEndianZModEquiv N).injective.eq_iff]
  rw [if_congr hiff rfl rfl]

/-- **Section 3 Eq. (7) on `Qubits N`**: applying Algorithm 1 to a superposition
`|ψ⟩ = ∑_k w_k |x_k⟩` shifts every basis term by `c` modulo `2 ^ N`. -/
theorem unitaryEquiv_regByConstAdder_superposition {ι : Type*} [Fintype ι] (N : ℕ) (c : ℤ)
    (w : ι → ℂ) (x : ι → Fin N → Bool) :
    unitaryEquiv (regByConstAdder N c) (∑ k : ι, w k • ket (x k)) =
      ∑ k : ι, w k • ket (bigEndianAdd N (x k) c) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, unitaryEquiv_regByConstAdder_ket]

/-- Measuring the output of Algorithm 1 on basis state `|x⟩` yields an outcome in `S` with
probability `1` if `bigEndianAdd N x c ∈ S` and `0` otherwise. -/
theorem measureProb_regByConstAdder_ket (N : ℕ) (c : ℤ) (x : Fin N → Bool)
    (S : Finset (Fin N → Bool)) :
    measureProb (unitaryEquiv (regByConstAdder N c) (ket x)) S =
      if bigEndianAdd N x c ∈ S then 1 else 0 := by
  rw [unitaryEquiv_regByConstAdder_ket, measureProb_ket]

/-- Measuring the output of Algorithm 1 on basis state `|x⟩` returns `bigEndianAdd N x c` with
certainty (`PMF` value `1`). -/
theorem measure_regByConstAdder_ket (N : ℕ) (c : ℤ) (x : Fin N → Bool) :
    measure (unitaryEquiv (regByConstAdder N c) (ket x))
      (by rw [LinearIsometryEquiv.norm_map, norm_ket]) (bigEndianAdd N x c) = 1 := by
  rw [measure_apply, unitaryEquiv_regByConstAdder_ket, ket_apply]
  simp

/-- Adding `0` on `Qubits N` is the identity unitary. -/
@[simp]
theorem regByConstAdder_zero (N : ℕ) : regByConstAdder N 0 = 1 := by
  apply Subtype.ext
  rw [regByConstAdder_matrix_eq_submatrix, regByConstAdderZMod_zero, Submonoid.coe_one,
    Matrix.submatrix_one_equiv, Submonoid.coe_one]

/-- Composing Algorithm 1 for constants `c₁` and `c₂` equals Algorithm 1 for `c₁ + c₂`. -/
theorem regByConstAdder_mul (N : ℕ) (c₁ c₂ : ℤ) :
    regByConstAdder N c₁ * regByConstAdder N c₂ = regByConstAdder N (c₁ + c₂) := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, regByConstAdder_matrix_eq_submatrix, regByConstAdder_matrix_eq_submatrix,
    regByConstAdder_matrix_eq_submatrix, Matrix.submatrix_mul_equiv, ← Submonoid.coe_mul,
    regByConstAdderZMod_mul]

/-- Inverse of Algorithm 1 for constant `c` is Algorithm 1 for `-c`. -/
theorem regByConstAdder_inv (N : ℕ) (c : ℤ) :
    (regByConstAdder N c)⁻¹ = regByConstAdder N (-c) := by
  apply inv_eq_of_mul_eq_one_right
  rw [regByConstAdder_mul, add_neg_cancel, regByConstAdder_zero]

/-! ### Section 2: Draper's register-by-register addition algorithm (Eqs. (1)–(3)) -/

/-- Two-wire embedding `Fin 2 ↪ Fin (N + N)` selecting control qubit `i` from the first register
and target qubit `j` from the second register. -/
def draperWires (N : ℕ) (i j : Fin N) : Fin 2 ↪ Fin (N + N) :=
  ⟨fun k ↦ if k = 0 then Fin.castAdd N i else Fin.natAdd N j, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      have h : (Fin.castAdd N i : ℕ) = (Fin.natAdd N j : ℕ) := congrArg Fin.val hab
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h
      omega
    · exfalso
      have h : (Fin.natAdd N j : ℕ) = (Fin.castAdd N i : ℕ) := congrArg Fin.val hab
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h
      omega
    · rfl⟩

/-- A placed controlled-`R_l` two-qubit gate acting with control `i` in register 1 and target `j`
in register 2 (`main.tex`, Section 2, line 105 & Eq. (3)). -/
noncomputable def placedControlledR (N : ℕ) (i j : Fin N) (l : ℕ) : PlacedGate (N + N) :=
  ⟨2, Gate.controlled (rGate l), draperWires N i j⟩

/-- Diagonal matrix characterization of `placedControlledR N i j l`. -/
theorem placedControlledR_matrix_eq_diagonal (N : ℕ) (i j : Fin N) (l : ℕ) :
    ((placedControlledR N i j l).matrix :
        Matrix (Fin (N + N) → Bool) (Fin (N + N) → Bool) ℂ) =
      Matrix.diagonal fun z : Fin (N + N) → Bool ↦
        if z (Fin.castAdd N i) && z (Fin.natAdd N j) then
          Complex.exp (2 * π * Complex.I / (2 ^ l : ℕ))
        else 1 := by
  ext y x
  rw [PlacedGate.matrix_apply, Matrix.diagonal_apply]
  have hwire : ∀ k : Fin (placedControlledR N i j l).arity,
      (placedControlledR N i j l).wires k = Fin.castAdd N i ∨
      (placedControlledR N i j l).wires k = Fin.natAdd N j := by
    rintro ⟨v, hv⟩
    change v < 2 at hv
    have hv' : v = 0 ∨ v = 1 := by omega
    rcases hv' with rfl | rfl
    · left; rfl
    · right; rfl
  have hgate :
      ((placedControlledR N i j l).gate : Matrix _ _ ℂ)
        (y ∘ (placedControlledR N i j l).wires) (x ∘ (placedControlledR N i j l).wires) =
      if y (Fin.castAdd N i) = x (Fin.castAdd N i) ∧
          y (Fin.natAdd N j) = x (Fin.natAdd N j) then
        if x (Fin.castAdd N i) && x (Fin.natAdd N j) then
          Complex.exp (2 * π * Complex.I / (2 ^ l : ℕ))
        else 1
      else 0 := by
    change (Gate.controlled (rGate l) : Matrix _ _ ℂ)
      (y ∘ draperWires N i j) (x ∘ draperWires N i j) = _
    rw [Gate.controlled_apply, rGate_apply]
    have hd0 : draperWires N i j 0 = Fin.castAdd N i := rfl
    have hd1 : draperWires N i j 1 = Fin.natAdd N j := rfl
    simp only [Function.comp_apply, hd0, hd1]
    by_cases h0 : y (Fin.castAdd N i) = x (Fin.castAdd N i)
    · by_cases h1 : y (Fin.natAdd N j) = x (Fin.natAdd N j)
      · cases hb0 : x (Fin.castAdd N i) <;> cases hb1 : x (Fin.natAdd N j) <;>
          simp [h0, hb0]
      · cases hb0 : x (Fin.castAdd N i) <;> simp [h0, hb0]
    · simp [h0]
  rw [hgate]
  by_cases hyx : y = x
  · subst hyx
    simp
  · simp only [hyx, ↓reduceIte]
    rw [ite_eq_right_iff]
    intro hcond
    rw [ite_eq_right_iff]
    rintro ⟨h0, h1⟩
    exfalso
    apply hyx
    funext q
    by_cases hq0 : q = Fin.castAdd N i
    · subst hq0; exact h0
    · by_cases hq1 : q = Fin.natAdd N j
      · subst hq1; exact h1
      · refine hcond q ?_
        rintro ⟨k, hk⟩
        rcases hwire k with hk0 | hk1
        · exact hq0 (hk.symm.trans hk0)
        · exact hq1 (hk.symm.trans hk1)

/-- The list of `N(N + 1) / 2` wire pairs `(i, j) ∈ Fin N × Fin N` with `N - 1 ≤ i + j`
specifying Draper's controlled-`R_l` network between QFT and IQFT. -/
def draperPairs (N : ℕ) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun i : Fin N ↦
    ((List.finRange N).filter fun j : Fin N ↦ N - 1 ≤ (i : ℕ) + (j : ℕ)).map fun j ↦ (i, j)

/-- Exact count of pairs in `draperPairs N`: `N * (N + 1) / 2`. -/
theorem draperPairs_length (N : ℕ) : (draperPairs N).length = N * (N + 1) / 2 := by
  rw [draperPairs, List.length_flatMap]
  have hrow (i : Fin N) :
      (((List.finRange N).filter fun j : Fin N ↦ N - 1 ≤ (i : ℕ) + (j : ℕ)).map
        fun j ↦ (i, j)).length = (i : ℕ) + 1 := by
    rw [List.length_map]
    have hnd : ((List.finRange N).filter fun j : Fin N ↦ N - 1 ≤ (i : ℕ) + (j : ℕ)).Nodup :=
      (List.nodup_finRange N).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have hset : ((List.finRange N).filter fun j : Fin N ↦ N - 1 ≤ (i : ℕ) + (j : ℕ)).toFinset =
        Finset.univ.filter fun j : Fin N ↦ N - 1 ≤ (i : ℕ) + (j : ℕ) := by
      ext j
      simp
    rw [hset]
    have hbij : (Finset.univ.filter fun j : Fin N ↦ N - 1 ≤ (i : ℕ) + (j : ℕ)).card =
        (Finset.range ((i : ℕ) + 1)).card := by
      refine Finset.card_bij (fun j _ ↦ (j : ℕ) + (i : ℕ) + 1 - N) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        ext
        omega
      · intro r hr
        simp only [Finset.mem_range] at hr
        refine ⟨⟨r + N - 1 - (i : ℕ), by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · dsimp only
          omega
    rw [hbij, Finset.card_range]
  have hsum : ((List.finRange N).map fun i : Fin N ↦
      (((List.finRange N).filter fun j : Fin N ↦ N - 1 ≤ (i : ℕ) + (j : ℕ)).map
        fun j ↦ (i, j)).length).sum =
      ∑ i : Fin N, ((i : ℕ) + 1) := by
    rw [List.map_congr_left fun i _ ↦ hrow i, ← List.sum_toFinset _ (List.nodup_finRange N)]
    have huniv : (List.finRange N).toFinset = Finset.univ := by
      ext i; simp
    rw [huniv]
  rw [hsum, Fin.sum_univ_eq_sum_range (fun k ↦ k + 1) N]
  have hgauss (M : ℕ) : 2 * ∑ k ∈ Finset.range M, (k + 1) = M * (M + 1) := by
    induction M with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hN := hgauss N
  omega

/-- `draperPairs N` has no duplicate wire pairs. -/
private theorem draperPairs_nodup (N : ℕ) : (draperPairs N).Nodup := by
  rw [draperPairs, List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · exact ((List.nodup_finRange N).filter _).map fun j₁ j₂ h ↦ congrArg Prod.snd h
  · refine (List.nodup_finRange N).pairwise_of_forall_ne fun i₁ _ i₂ _ hne p hp₁ hp₂ ↦ ?_
    obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hp₁
    obtain ⟨j₂, _, heq⟩ := List.mem_map.mp hp₂
    exact hne (congrArg Prod.fst heq).symm

/-- Membership characterization of `draperPairs N`. -/
private theorem mem_draperPairs_iff (N : ℕ) (p : Fin N × Fin N) :
    p ∈ draperPairs N ↔ N - 1 ≤ (p.1 : ℕ) + (p.2 : ℕ) := by
  rcases p with ⟨i, j⟩
  simp [draperPairs]

/-- **Draper's controlled-`R_l` circuit between QFT and IQFT (`main.tex`, Section 2, line 105)**:
the sequence of `N(N + 1) / 2` two-qubit controlled-`R_l` gates with
`l = i + j + 2 - N`. -/
noncomputable def draperControlledPhaseCircuit (N : ℕ) : Circuit (N + N) :=
  (draperPairs N).map fun p ↦
    placedControlledR N p.1 p.2 ((p.1 : ℕ) + (p.2 : ℕ) + 2 - N)

/-- Draper's controlled-phase layer has exact length `N * (N + 1) / 2`
(`main.tex`, Section 2, line 105 & Section 3, line 200). -/
@[simp]
theorem draperControlledPhaseCircuit_length (N : ℕ) :
    (draperControlledPhaseCircuit N).length = N * (N + 1) / 2 := by
  simp [draperControlledPhaseCircuit, draperPairs_length]

/-- Every gate in Draper's controlled-phase layer is a two-qubit (`arity = 2`) controlled gate
(`main.tex`, Section 2, line 105 & Section 3, line 200). -/
theorem draperControlledPhaseCircuit_arity (N : ℕ) {g : PlacedGate (N + N)}
    (hg : g ∈ draperControlledPhaseCircuit N) : g.arity = 2 := by
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg
  rfl

/-- Helper: product of a list of `placedControlledR` gates on distinct wire pairs is the diagonal
product over those pairs. -/
private theorem circuit_matrix_map_placedControlledR (N : ℕ) (L : List (Fin N × Fin N))
    (hL : L.Nodup) (lfn : Fin N × Fin N → ℕ) :
    (Circuit.matrix (L.map fun p ↦ placedControlledR N p.1 p.2 (lfn p)) :
        Matrix (Fin (N + N) → Bool) (Fin (N + N) → Bool) ℂ) =
      Matrix.diagonal fun z : Fin (N + N) → Bool ↦
        ∏ p ∈ L.toFinset,
          if z (Fin.castAdd N p.1) && z (Fin.natAdd N p.2) then
            Complex.exp (2 * π * Complex.I / (2 ^ lfn p : ℕ))
          else 1 := by
  induction L with
  | nil => simp [Matrix.diagonal_one]
  | cons p L ih =>
    obtain ⟨hp, hnd⟩ := List.nodup_cons.mp hL
    rw [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul, ih hnd,
      placedControlledR_matrix_eq_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext z
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hp), mul_comm]

/-- Equivalence splitting an `(N + N)`-qubit register into two `N`-qubit `ZMod (2 ^ N)`
registers. -/
def twoRegisterEquiv (N : ℕ) : (Fin (N + N) → Bool) ≃ ZMod (2 ^ N) × ZMod (2 ^ N) :=
  (Fin.appendEquiv N N).symm.trans
    (Equiv.prodCongr (bigEndianZModEquiv N) (bigEndianZModEquiv N))

/-- Action of `twoRegisterEquiv N` on concatenated bit strings `Fin.append a b`. -/
@[simp]
theorem twoRegisterEquiv_append (N : ℕ) (a b : Fin N → Bool) :
    twoRegisterEquiv N (Fin.append a b) = (bigEndianZModEquiv N a, bigEndianZModEquiv N b) := by
  have hright : (fun i : Fin N ↦ Fin.append a b (Fin.addNat i N)) = b := by
    funext i
    rw [show Fin.addNat i N = Fin.natAdd N i from Fin.ext (Nat.add_comm _ _), Fin.append_right]
  simp [twoRegisterEquiv, hright]

/-- Value of `draperControlledPhaseCircuit N` on `Fin.append a b`: equals the diagonal Fourier
phase `ω ^ (a * b)` on `ZMod (2 ^ N) × ZMod (2 ^ N)`. -/
private theorem draperPhase_prod_eq_qftOmega (N : ℕ) (a b : Fin N → Bool) :
    (∏ p ∈ (draperPairs N).toFinset,
      if a p.1 && b p.2 then
        Complex.exp (2 * π * Complex.I / (2 ^ ((p.1 : ℕ) + (p.2 : ℕ) + 2 - N) : ℕ))
      else 1) =
    qftOmega N ^ ((bigEndianZModEquiv N a).val * (bigEndianZModEquiv N b).val) := by
  have hterm (p : Fin N × Fin N) :
      (if a p.1 && b p.2 then
        Complex.exp (2 * π * Complex.I *
          (((a p.1).toNat * 2 ^ (N - 1 - (p.1 : ℕ))) *
            ((b p.2).toNat * 2 ^ (N - 1 - (p.2 : ℕ))) : ℕ) / (2 ^ N : ℕ))
      else 1) =
      qftOmega N ^ (((a p.1).toNat * 2 ^ (N - 1 - (p.1 : ℕ))) *
        ((b p.2).toNat * 2 ^ (N - 1 - (p.2 : ℕ)))) := by
    cases ha : a p.1 <;> cases hb : b p.2 <;> simp [qftOmega_pow]
  have hfull : qftOmega N ^ ((bigEndianZModEquiv N a).val * (bigEndianZModEquiv N b).val) =
      ∏ p : Fin N × Fin N,
        qftOmega N ^ (((a p.1).toNat * 2 ^ (N - 1 - (p.1 : ℕ))) *
          ((b p.2).toNat * 2 ^ (N - 1 - (p.2 : ℕ)))) := by
    rw [val_bigEndianZModEquiv, val_bigEndianZModEquiv, val_bigEndianEquiv_eq_sum_msb,
      val_bigEndianEquiv_eq_sum_msb, Finset.sum_mul_sum, ← Finset.sum_product',
      Finset.univ_product_univ, Finset.prod_pow_eq_pow_sum]
  rw [hfull]
  have hsub : (∏ p ∈ (draperPairs N).toFinset,
        qftOmega N ^ (((a p.1).toNat * 2 ^ (N - 1 - (p.1 : ℕ))) *
          ((b p.2).toNat * 2 ^ (N - 1 - (p.2 : ℕ))))) =
      ∏ p : Fin N × Fin N,
        qftOmega N ^ (((a p.1).toNat * 2 ^ (N - 1 - (p.1 : ℕ))) *
          ((b p.2).toNat * 2 ^ (N - 1 - (p.2 : ℕ)))) := by
    refine Finset.prod_subset (Finset.subset_univ (draperPairs N).toFinset) fun p _ hp ↦ ?_
    rw [List.mem_toFinset, mem_draperPairs_iff] at hp
    have hge : N ≤ (N - 1 - (p.1 : ℕ)) + (N - 1 - (p.2 : ℕ)) := by omega
    have hdvd : 2 ^ N ∣ ((a p.1).toNat * 2 ^ (N - 1 - (p.1 : ℕ))) *
        ((b p.2).toNat * 2 ^ (N - 1 - (p.2 : ℕ))) := by
      have h1 : 2 ^ N ∣ 2 ^ ((N - 1 - (p.1 : ℕ)) + (N - 1 - (p.2 : ℕ))) :=
        Nat.pow_dvd_pow 2 hge
      rw [pow_add] at h1
      calc 2 ^ N ∣ 2 ^ (N - 1 - (p.1 : ℕ)) * 2 ^ (N - 1 - (p.2 : ℕ)) := h1
        _ ∣ ((a p.1).toNat * 2 ^ (N - 1 - (p.1 : ℕ))) *
              ((b p.2).toNat * 2 ^ (N - 1 - (p.2 : ℕ))) := by
          refine ⟨(a p.1).toNat * (b p.2).toNat, ?_⟩
          ring
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, pow_mul, qftOmega_pow_two_pow, one_pow]
  rw [← hsub]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [List.mem_toFinset, mem_draperPairs_iff] at hp
  rw [← hterm p]
  cases ha : a p.1 <;> cases hb : b p.2
  · simp
  · simp
  · simp
  · simp only [Bool.and_self, ↓reduceIte, Bool.toNat_true, one_mul]
    congr 1
    have hexp : ((p.1 : ℕ) + (p.2 : ℕ) + 2 - N) +
        ((N - 1 - (p.1 : ℕ)) + (N - 1 - (p.2 : ℕ))) = N := by omega
    have hpow : (2 : ℂ) ^ ((p.1 : ℕ) + (p.2 : ℕ) + 2 - N) *
        ((2 : ℂ) ^ (N - 1 - (p.1 : ℕ)) * (2 : ℂ) ^ (N - 1 - (p.2 : ℕ))) = (2 : ℂ) ^ N := by
      rw [← pow_add, ← pow_add, hexp]
    have h2l : (2 : ℂ) ^ ((p.1 : ℕ) + (p.2 : ℕ) + 2 - N) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2N : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast
    field_simp [h2l, h2N]
    rw [← hpow]
    ring

/-- Diagonal Fourier-domain phase operator of Draper's adder on `ZMod (2 ^ N) × ZMod (2 ^ N)`:
entry `(a, j)` is `ω ^ (a * j)`. -/
noncomputable def draperPhaseZMod (N : ℕ) : unitaryGroup (ZMod (2 ^ N) × ZMod (2 ^ N)) ℂ :=
  ⟨Matrix.diagonal fun p : ZMod (2 ^ N) × ZMod (2 ^ N) ↦
      qftOmega N ^ (p.1.val * p.2.val), by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext p
    simp only [Pi.star_apply, Complex.star_def, qftOmega_pow, ← Complex.exp_conj,
      ← Complex.exp_add]
    have h0 : 2 * (π : ℂ) * Complex.I * ((p.1.val * p.2.val : ℕ) : ℂ) / ((2 ^ N : ℕ) : ℂ) +
        (starRingEnd ℂ)
          (2 * (π : ℂ) * Complex.I * ((p.1.val * p.2.val : ℕ) : ℂ) / ((2 ^ N : ℕ) : ℂ)) = 0 := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      ring
    rw [h0, Complex.exp_zero]⟩

/-- Entry characterization of `draperPhaseZMod N`. -/
theorem draperPhaseZMod_apply (N : ℕ) (p q : ZMod (2 ^ N) × ZMod (2 ^ N)) :
    (draperPhaseZMod N : Matrix (ZMod (2 ^ N) × ZMod (2 ^ N)) _ ℂ) p q =
      if p = q then qftOmega N ^ (p.1.val * p.2.val) else 0 := by
  simp only [draperPhaseZMod, Matrix.diagonal_apply]

/-- Draper's `N(N + 1) / 2` controlled-`R_l` circuit equals `draperPhaseZMod N` reindexed along
`twoRegisterEquiv N`. -/
theorem draperControlledPhaseCircuit_matrix_eq (N : ℕ) :
    (Circuit.matrix (draperControlledPhaseCircuit N) :
        Matrix (Fin (N + N) → Bool) (Fin (N + N) → Bool) ℂ) =
      (draperPhaseZMod N : Matrix (ZMod (2 ^ N) × ZMod (2 ^ N)) _ ℂ).submatrix
        (twoRegisterEquiv N) (twoRegisterEquiv N) := by
  rw [draperControlledPhaseCircuit, circuit_matrix_map_placedControlledR N (draperPairs N)
    (draperPairs_nodup N)]
  ext y x
  rw [Matrix.diagonal_apply, Matrix.submatrix_apply, draperPhaseZMod_apply]
  rw [if_congr (twoRegisterEquiv N).injective.eq_iff.symm rfl rfl]
  split_ifs with hyx
  · have hyx' : y = x := (twoRegisterEquiv N).injective hyx
    subst y
    let a : Fin N → Bool := ((Fin.appendEquiv N N).symm x).1
    let b : Fin N → Bool := ((Fin.appendEquiv N N).symm x).2
    have hx : x = Fin.append a b := by
      have h := (Fin.appendEquiv N N).apply_symm_apply x
      simpa [a, b, Fin.appendEquiv] using h.symm
    rw [hx, twoRegisterEquiv_append]
    simp only [Fin.append_left, Fin.append_right]
    exact draperPhase_prod_eq_qftOmega N a b
  · rfl

/-- **Draper's register-by-register adder `D` on `ZMod (2 ^ N) × ZMod (2 ^ N)`**
(`main.tex`, Section 2, Eqs. (1)–(3)): applies `I ⊗ U_QFT` (`Cslib.Quantum.onSecond`), then
`draperPhaseZMod N`, then `I ⊗ U_QFT†`. -/
noncomputable def draperAdderZMod (N : ℕ) : unitaryGroup (ZMod (2 ^ N) × ZMod (2 ^ N)) ℂ :=
  (onSecond (ι := ZMod (2 ^ N)) (qftRegister N))⁻¹ * draperPhaseZMod N *
    onSecond (ι := ZMod (2 ^ N)) (qftRegister N)

/-- **Section 2 Eq. (1) on `ZMod (2 ^ N) × ZMod (2 ^ N)`**: Draper's adder performs
`D |a, b⟩ = |a, b + a mod 2 ^ N⟩`. -/
theorem unitaryEquiv_draperAdderZMod_ket (N : ℕ) (a b : ZMod (2 ^ N)) :
    unitaryEquiv (draperAdderZMod N) (ket (a, b)) = ket (a, b + a) := by
  have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
  have h1 : unitaryEquiv (onSecond (ι := ZMod (2 ^ N)) (qftRegister N)) (ket (a, b)) =
      WithLp.toLp 2 fun p : ZMod (2 ^ N) × ZMod (2 ^ N) ↦
        if p.1 = a then (fourierState N (b.val : ℤ)).ofLp p.2 else 0 := by
    ext ⟨a', j⟩
    rw [unitaryEquiv_apply, mulVec, dotProduct]
    simp only [ket_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
      onSecond_apply, fourierState_apply, qftRegister_apply_eq_qftOmega, ← Nat.cast_mul,
      zpow_natCast]
    split_ifs <;> simp
  have h2 : unitaryEquiv (draperPhaseZMod N)
      (WithLp.toLp 2 fun p : ZMod (2 ^ N) × ZMod (2 ^ N) ↦
        if p.1 = a then (fourierState N (b.val : ℤ)).ofLp p.2 else 0) =
      WithLp.toLp 2 fun p : ZMod (2 ^ N) × ZMod (2 ^ N) ↦
        if p.1 = a then (fourierState N ((b + a).val : ℤ)).ofLp p.2 else 0 := by
    ext ⟨a', j⟩
    rw [unitaryEquiv_apply, mulVec, dotProduct]
    simp only [draperPhaseZMod_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    split_ifs with ha
    · rw [ha]
      simp only [fourierState_apply]
      rw [mul_left_comm, ← zpow_natCast (qftOmega N) (a.val * j.val),
        ← zpow_add₀ (qftOmega_ne_zero N), qftOmega_zpow_eq_stdAddChar,
        qftOmega_zpow_eq_stdAddChar]
      congr 2
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
      ring
    · simp
  have h3 : unitaryEquiv (onSecond (ι := ZMod (2 ^ N)) (qftRegister N)) (ket (a, b + a)) =
      WithLp.toLp 2 fun p : ZMod (2 ^ N) × ZMod (2 ^ N) ↦
        if p.1 = a then (fourierState N ((b + a).val : ℤ)).ofLp p.2 else 0 := by
    ext ⟨a', j⟩
    rw [unitaryEquiv_apply, mulVec, dotProduct]
    simp only [ket_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
      onSecond_apply, fourierState_apply, qftRegister_apply_eq_qftOmega, ← Nat.cast_mul,
      zpow_natCast]
    split_ifs <;> simp
  rw [draperAdderZMod, unitaryEquiv_mul, unitaryEquiv_mul, h1, h2, ← h3, ← unitaryEquiv_mul,
    inv_mul_cancel, unitaryEquiv_one]

/-- **Section 2 Eq. (2)**: action of Draper's adder on a tensor product of two superpositions
`(|ψ₁⟩ ⊗ |ψ₂⟩) = ∑_j ∑_k α_j β_k |x_j, y_k⟩`. -/
theorem unitaryEquiv_draperAdderZMod_tensor_superposition {ι κ : Type*} [Fintype ι] [Fintype κ]
    (N : ℕ) (α : ι → ℂ) (β : κ → ℂ) (x : ι → ZMod (2 ^ N)) (y : κ → ZMod (2 ^ N)) :
    unitaryEquiv (draperAdderZMod N)
        (∑ j : ι, ∑ k : κ, (α j * β k) • ket (x j, y k)) =
      ∑ j : ι, ∑ k : κ, (α j * β k) • ket (x j, x j + y k) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, unitaryEquiv_draperAdderZMod_ket, add_comm (y k) (x j)]

/-- `I ⊗ U_QFT` reindexed onto the `(N + N)`-qubit register `Qubits (N + N)`. -/
noncomputable def qftSecondQubits (N : ℕ) : unitaryGroup (Fin (N + N) → Bool) ℂ :=
  ⟨(onSecond (ι := ZMod (2 ^ N)) (qftRegister N) :
      Matrix (ZMod (2 ^ N) × ZMod (2 ^ N)) _ ℂ).submatrix
      (twoRegisterEquiv N) (twoRegisterEquiv N),
    Matrix.submatrix_equiv_mem_unitary.mpr
      (onSecond (ι := ZMod (2 ^ N)) (qftRegister N)).2⟩

/-- **Draper's register-by-register adder `D` on `Qubits (N + N)`**, using the exact
`N(N + 1) / 2`-gate circuit `draperControlledPhaseCircuit N` between `I ⊗ U_QFT` and
`I ⊗ U_QFT†`. -/
noncomputable def draperAdder (N : ℕ) : unitaryGroup (Fin (N + N) → Bool) ℂ :=
  (qftSecondQubits N)⁻¹ * Circuit.matrix (draperControlledPhaseCircuit N) * qftSecondQubits N

/-- `draperAdder N` equals `draperAdderZMod N` reindexed along `twoRegisterEquiv N`. -/
theorem draperAdder_matrix_eq_submatrix (N : ℕ) :
    (draperAdder N : Matrix (Fin (N + N) → Bool) (Fin (N + N) → Bool) ℂ) =
      (draperAdderZMod N : Matrix (ZMod (2 ^ N) × ZMod (2 ^ N)) _ ℂ).submatrix
        (twoRegisterEquiv N) (twoRegisterEquiv N) := by
  rw [draperAdder, draperAdderZMod]
  simp only [Submonoid.coe_mul, draperControlledPhaseCircuit_matrix_eq]
  have hqft : (qftSecondQubits N : Matrix (Fin (N + N) → Bool) (Fin (N + N) → Bool) ℂ) =
      (onSecond (ι := ZMod (2 ^ N)) (qftRegister N) :
        Matrix (ZMod (2 ^ N) × ZMod (2 ^ N)) _ ℂ).submatrix
        (twoRegisterEquiv N) (twoRegisterEquiv N) := by
    rfl
  have hinv := submatrix_unitary_inv hqft
  rw [hinv, hqft, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- **Section 2 Eq. (1) on `Qubits (N + N)`**: Draper's circuit maps `|a, b⟩` to
`|a, b + a mod 2 ^ N⟩`. -/
theorem unitaryEquiv_draperAdder_ket (N : ℕ) (a b : Fin N → Bool) :
    unitaryEquiv (draperAdder N) (ket (Fin.append a b)) =
      ket (Fin.append a (bigEndianAdd N b (bigEndianEquiv N a : ℤ))) := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, ket_apply]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
    draperAdder_matrix_eq_submatrix, Matrix.submatrix_apply]
  have hdz := congrArg (fun v : EuclideanSpace ℂ (ZMod (2 ^ N) × ZMod (2 ^ N)) ↦
      v.ofLp (twoRegisterEquiv N y))
    (unitaryEquiv_draperAdderZMod_ket N (bigEndianZModEquiv N a) (bigEndianZModEquiv N b))
  have hentry : (draperAdderZMod N : Matrix (ZMod (2 ^ N) × ZMod (2 ^ N)) _ ℂ)
      (twoRegisterEquiv N y) (twoRegisterEquiv N (Fin.append a b)) =
      if twoRegisterEquiv N y =
          (bigEndianZModEquiv N a, bigEndianZModEquiv N b + bigEndianZModEquiv N a) then
        1 else 0 := by
    rw [twoRegisterEquiv_append]
    simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using hdz
  rw [hentry]
  have htarget : twoRegisterEquiv N (Fin.append a (bigEndianAdd N b (bigEndianEquiv N a : ℤ))) =
      (bigEndianZModEquiv N a, bigEndianZModEquiv N b + bigEndianZModEquiv N a) := by
    have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
    rw [twoRegisterEquiv_append, bigEndianZModEquiv_bigEndianAdd]
    congr 2
    rw [Int.cast_natCast, ← val_bigEndianZModEquiv N a, ZMod.natCast_zmod_val]
  rw [← htarget, if_congr (twoRegisterEquiv N).injective.eq_iff rfl rfl]

/-- **Section 2 Eq. (2) on `Qubits (N + N)`**: action of Draper's circuit on a tensor product
of two superpositions on `N`-qubit registers. -/
theorem unitaryEquiv_draperAdder_tensor_superposition {ι κ : Type*} [Fintype ι] [Fintype κ]
    (N : ℕ) (α : ι → ℂ) (β : κ → ℂ) (x : ι → Fin N → Bool) (y : κ → Fin N → Bool) :
    unitaryEquiv (draperAdder N)
        (∑ j : ι, ∑ k : κ, (α j * β k) • ket (Fin.append (x j) (y k))) =
      ∑ j : ι, ∑ k : κ,
        (α j * β k) •
          ket (Fin.append (x j) (bigEndianAdd N (y k) (bigEndianEquiv N (x j) : ℤ))) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, unitaryEquiv_draperAdder_ket]

/-! ### Section 3: Operation counts and `O(N ^ 2)` complexity (lines 198–200) -/

/-- Number of operations `T_QFT(N) = T_IQFT(N) = N(N + 1) / 2` for QFT/IQFT on `N` qubits
(`main.tex`, Section 3, line 198, citing Barenco et al.). -/
def qftGateCount (N : ℕ) : ℕ :=
  N * (N + 1) / 2

/-- Total number of operations `T(N) = T_QFT(N) + N + T_IQFT(N)` for the register-by-constant
addition algorithm (`main.tex`, Section 3, line 198). -/
def regByConstTotalGateCount (N : ℕ) : ℕ :=
  qftGateCount N + N + qftGateCount N

/-- Exact closed form `T(N) = N(N + 1) + N = N ^ 2 + 2 * N` (`main.tex`, Section 3, line 198). -/
theorem regByConstTotalGateCount_eq (N : ℕ) :
    regByConstTotalGateCount N = N ^ 2 + 2 * N := by
  have heven : 2 ∣ N * (N + 1) := Nat.even_mul_succ_self N |>.two_dvd
  obtain ⟨k, hk⟩ := heven
  simp only [regByConstTotalGateCount, qftGateCount, hk,
    Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  nlinarith

/-- **Section 3 Asymptotic Complexity (`main.tex`, line 198)**: `T(N) = O(N ^ 2)` as `N → ∞`. -/
theorem regByConstTotalGateCount_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ ↦ (regByConstTotalGateCount N : ℝ))
      (fun N : ℕ ↦ (N : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
  rw [regByConstTotalGateCount_eq, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  push_cast
  nlinarith

/-- **Section 3 Comparison with Draper's Adder (`main.tex`, line 200)**: between QFT and IQFT,
Algorithm 1 uses `N` single-qubit gates, which is at most Draper's `N(N + 1) / 2` controlled
gates for all `N`. -/
theorem fourierAdderCircuit_length_le_draper (N : ℕ) (c : ℤ) :
    (fourierAdderCircuit N c).length ≤ (draperControlledPhaseCircuit N).length := by
  rw [fourierAdderCircuit_length, draperControlledPhaseCircuit_length]
  have heven : 2 ∣ N * (N + 1) := Nat.even_mul_succ_self N |>.two_dvd
  obtain ⟨k, hk⟩ := heven
  rw [hk, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  nlinarith

/-- For every register size `N ≥ 2`, Algorithm 1 uses strictly fewer operations between QFT and
IQFT than Draper's register-by-register adder (`N < N(N + 1) / 2`). -/
theorem fourierAdderCircuit_length_lt_draper {N : ℕ} (hN : 2 ≤ N) (c : ℤ) :
    (fourierAdderCircuit N c).length < (draperControlledPhaseCircuit N).length := by
  rw [fourierAdderCircuit_length, draperControlledPhaseCircuit_length]
  have heven : 2 ∣ N * (N + 1) := Nat.even_mul_succ_self N |>.two_dvd
  obtain ⟨k, hk⟩ := heven
  rw [hk, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  nlinarith

/-! ### Concrete non-degenerate witnesses -/

/-- Non-degenerate 3-qubit witness with modular wrap-around: adding `c = 4` to `|5⟩ = |1, 0, 1⟩`
yields `|1⟩ = |0, 0, 1⟩` (`5 + 4 ≡ 1 mod 8`), using `3 < 6` phase gates. -/
theorem witness_regByConstAdder_wraparound :
    let x : Fin 3 → Bool := ![true, false, true]
    let y : Fin 3 → Bool := ![false, false, true]
    (bigEndianEquiv 3 x : ℕ) = 5 ∧
      (bigEndianEquiv 3 y : ℕ) = 1 ∧
      unitaryEquiv (regByConstAdder 3 4) (ket x) = ket y ∧
      (fourierAdderCircuit 3 4).length = 3 ∧
      (draperControlledPhaseCircuit 3).length = 6 := by
  dsimp only
  have hx : (bigEndianEquiv 3 ![true, false, true] : ℕ) = 5 := by
    rw [val_bigEndianEquiv_eq_sum_msb, Fin.sum_univ_three]
    decide
  have hy : (bigEndianEquiv 3 ![false, false, true] : ℕ) = 1 := by
    rw [val_bigEndianEquiv_eq_sum_msb, Fin.sum_univ_three]
    decide
  have hadd : bigEndianAdd 3 ![true, false, true] 4 = ![false, false, true] := by
    apply (bigEndianZModEquiv 3).injective
    rw [bigEndianZModEquiv_bigEndianAdd]
    apply ZMod.val_injective
    have : NeZero (2 ^ 3) := ⟨by norm_num⟩
    have hlhs :
        (bigEndianZModEquiv 3 ![true, false, true] + ((4 : ℤ) : ZMod (2 ^ 3))).val = 1 := by
      rw [ZMod.val_add, val_bigEndianZModEquiv, hx]
      decide
    rw [hlhs, val_bigEndianZModEquiv, hy]
  refine ⟨hx, hy, ?_, fourierAdderCircuit_length 3 4, by rw [draperControlledPhaseCircuit_length]⟩
  rw [unitaryEquiv_regByConstAdder_ket, hadd]

/-- Non-degenerate 3-qubit witness with negative constant (`c = -6`): adding `-6` to `|5⟩` yields
`|7⟩ = |1, 1, 1⟩` (`5 - 6 ≡ 7 mod 8`). -/
theorem witness_regByConstAdder_negative :
    let x : Fin 3 → Bool := ![true, false, true]
    let y : Fin 3 → Bool := ![true, true, true]
    unitaryEquiv (regByConstAdder 3 (-6)) (ket x) = ket y := by
  dsimp only
  rw [unitaryEquiv_regByConstAdder_ket]
  congr 1
  apply (bigEndianZModEquiv 3).injective
  rw [bigEndianZModEquiv_bigEndianAdd]
  have hx : (bigEndianEquiv 3 ![true, false, true] : ℕ) = 5 := by
    rw [val_bigEndianEquiv_eq_sum_msb, Fin.sum_univ_three]; decide
  have hy : (bigEndianEquiv 3 ![true, true, true] : ℕ) = 7 := by
    rw [val_bigEndianEquiv_eq_sum_msb, Fin.sum_univ_three]; decide
  have : NeZero (2 ^ 3) := ⟨by norm_num⟩
  have h5 : bigEndianZModEquiv 3 ![true, false, true] = (5 : ZMod (2 ^ 3)) := by
    apply ZMod.val_injective; rw [val_bigEndianZModEquiv, hx]; decide
  have h7 : bigEndianZModEquiv 3 ![true, true, true] = (7 : ZMod (2 ^ 3)) := by
    apply ZMod.val_injective; rw [val_bigEndianZModEquiv, hy]; decide
  rw [h5, h7]
  decide

/-- Non-degenerate 2-qubit Draper adder witness: `D |3, 2⟩ = |3, 1⟩` (`2 + 3 ≡ 1 mod 4`). -/
theorem witness_draperAdder_wraparound :
    let a : Fin 2 → Bool := ![true, true]
    let b : Fin 2 → Bool := ![true, false]
    let out : Fin 2 → Bool := ![false, true]
    unitaryEquiv (draperAdder 2) (ket (Fin.append a b)) = ket (Fin.append a out) := by
  dsimp only
  rw [unitaryEquiv_draperAdder_ket]
  congr 2
  apply (bigEndianZModEquiv 2).injective
  rw [bigEndianZModEquiv_bigEndianAdd]
  have ha : (bigEndianEquiv 2 ![true, true] : ℕ) = 3 := by
    rw [val_bigEndianEquiv_eq_sum_msb, Fin.sum_univ_two]; decide
  have hb : (bigEndianEquiv 2 ![true, false] : ℕ) = 2 := by
    rw [val_bigEndianEquiv_eq_sum_msb, Fin.sum_univ_two]; decide
  have ho : (bigEndianEquiv 2 ![false, true] : ℕ) = 1 := by
    rw [val_bigEndianEquiv_eq_sum_msb, Fin.sum_univ_two]; decide
  have : NeZero (2 ^ 2) := ⟨by norm_num⟩
  have h2 : bigEndianZModEquiv 2 ![true, false] = (2 : ZMod (2 ^ 2)) := by
    apply ZMod.val_injective; rw [val_bigEndianZModEquiv, hb]; decide
  have h1 : bigEndianZModEquiv 2 ![false, true] = (1 : ZMod (2 ^ 2)) := by
    apply ZMod.val_injective; rw [val_bigEndianZModEquiv, ho]; decide
  rw [h2, h1, ha]
  decide

end Papers.arxiv_2207_05309
