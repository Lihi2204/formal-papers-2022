module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongzhen Xu, Shihao Zhang, Lvzhou Li,
   "Quantum algorithm for learning secret strings and its experimental demonstration",
   arXiv:2206.11221, https://arxiv.org/abs/2206.11221, DOI:
   https://doi.org/10.1016/j.physa.2022.128372. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Papers.arxiv_2206_11221.Defs
public import Papers.arxiv_2206_11221.QuantumAlgorithm
public import Papers.arxiv_2206_11221.QuantumOracle

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Circuit Synthesis, Compilation, Optimization, and `n = 2, 3` Oracles

This module formalizes the mathematical circuit synthesis, gate compilation, and optimization
identities from Section 2.4 (`\eqref{CircuitOpti}`, Table 1) and the explicit diagonal oracle
characterizations and noise-tolerance remarks for `n = 2` and `n = 3` from Supplementary
Information Sections A and B of Xu, Zhang, and Li (`arXiv:2206.11221`).

## Main definitions

* `Papers.arxiv_2206_11221.rotZ`: single-qubit `Z`-axis rotation gate `R_Z(θ)` (Table 1).
* `Papers.arxiv_2206_11221.sqrtX`: single-qubit `√X` gate (Table 1).
* `Papers.arxiv_2206_11221.diffuserRCircuit`: elementary-gate circuit
  `(H ⊗ I)(Z ⊗ X) CNOT (H ⊗ I)` synthesizing `R` (Section 2.4, line 388, Fig. 3(b)).
* `Papers.arxiv_2206_11221.phaseOracleDiagList`: big-endian diagonal list of `O_s`.

## Main results

* `Papers.arxiv_2206_11221.sqrtX_mul_self`: `(√X)² = X`.
* `Papers.arxiv_2206_11221.diffuserRCircuit_matrix_eq`: exact synthesis of `R`.
* `Papers.arxiv_2206_11221.hadamard_eq_phase_rotZ_sqrtX_rotZ`:
  `R_Z(π/2) √X R_Z(π/2) = e^{-iπ/4} H` (Section 2.4, line 397).
* `Papers.arxiv_2206_11221.cnot_bridge_four`: 4-CNOT identity on a 3-qubit linear chain
  `Q_0 - Q_1 - Q_2` (Section 2.4, line 397, Fig. 4(b)).
* `Papers.arxiv_2206_11221.rotZ_mul`, `Papers.arxiv_2206_11221.cnot_mul_self`,
  `Papers.arxiv_2206_11221.cnot_comm_rotZ_control`,
  `Papers.arxiv_2206_11221.cnot_rotZ_target_comm`: Eq. `\eqref{CircuitOpti}`.
* `Papers.arxiv_2206_11221.phaseOracle_n2_diag`: exact diagonal vectors of `O_s` for all four
  `n = 2` secrets (Figs. 3(c) and S1).
* `Papers.arxiv_2206_11221.phaseOracle_n3_indep_last_bit`,
  `Papers.arxiv_2206_11221.phaseOracle_n3_diag`,
  `Papers.arxiv_2206_11221.suppB_n3_noise_tolerant`: `n = 3` oracle invariance, exact diagonal
  vectors (Figs. 6(b) and S3), and last-bit noise tolerance (Supplementary Section B).
-/

public section

namespace Papers.arxiv_2206_11221

open Cslib Cslib.Quantum Finset Matrix

/-! ### Additional Table 1 gates: `R_Z(θ)` and `√X` -/

/-- Matrix of the single-qubit `Z`-axis rotation gate `R_Z(θ) = diag(e^{-iθ/2}, e^{iθ/2})`
(Table 1, line 359). -/
noncomputable def rotZMatrix (θ : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.diagonal fun b ↦
    if b 0 then Complex.exp (Complex.I * (θ / 2 : ℝ))
    else Complex.exp (-(Complex.I * (θ / 2 : ℝ)))

/-- `rotZMatrix θ` is unitary for every angle `θ : ℝ`. -/
theorem rotZMatrix_mem_unitaryGroup (θ : ℝ) :
    rotZMatrix θ ∈ unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  simp only [rotZMatrix, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single y]
  · by_cases hyx : y = x
    · subst hyx
      cases hy : y 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Complex.star_def, ← Complex.exp_conj]
        simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
        rw [← Complex.exp_add]
        simp
      · simp only [↓reduceIte]
        rw [Complex.star_def, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
        rw [← Complex.exp_add]
        simp
    · have hxy : x ≠ y := Ne.symm hyx
      simp [hyx, hxy]
  · intro k _ hky
    simp [hky.symm]
  · intro h
    exact absurd (Finset.mem_univ y) h

/-- The single-qubit `Z`-axis rotation gate `R_Z(θ)` (Table 1). -/
noncomputable def rotZ (θ : ℝ) : Gate 1 :=
  ⟨rotZMatrix θ, rotZMatrix_mem_unitaryGroup θ⟩

/-- Matrix entries of `rotZ θ`. -/
theorem rotZ_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotZ θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then
        if x 0 then Complex.exp (Complex.I * (θ / 2 : ℝ))
        else Complex.exp (-(Complex.I * (θ / 2 : ℝ)))
      else 0 := by
  unfold rotZ rotZMatrix
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- Matrix of the single-qubit `√X = (1/2) [[1 + i, 1 - i], [1 - i, 1 + i]]` gate
(Table 1, line 361). -/
noncomputable def sqrtXMatrix : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  fun y x ↦ if y 0 = x 0 then (1 + Complex.I) / 2 else (1 - Complex.I) / 2

private theorem univ_fin1_bool :
    (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
  ext v
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases hv : v 0
  · left; funext i; fin_cases i; exact hv
  · right; funext i; fin_cases i; exact hv

/-- `sqrtXMatrix` is unitary. -/
theorem sqrtXMatrix_mem_unitaryGroup :
    sqrtXMatrix ∈ unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply, sqrtXMatrix]
  rw [univ_fin1_bool]
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
    simpa using congrFun h 0
  rw [Finset.sum_pair hne]
  have hy : y = (fun _ ↦ false) ∨ y = (fun _ ↦ true) := by
    cases h : y 0
    · left; funext i; fin_cases i; exact h
    · right; funext i; fin_cases i; exact h
  have hx : x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) := by
    cases h : x 0
    · left; funext i; fin_cases i; exact h
    · right; funext i; fin_cases i; exact h
  rcases hy with rfl | rfl <;> rcases hx with rfl | rfl <;>
    simp [hne, hne.symm] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- The single-qubit `√X` gate (Table 1). -/
noncomputable def sqrtX : Gate 1 :=
  ⟨sqrtXMatrix, sqrtXMatrix_mem_unitaryGroup⟩

/-- Matrix entries of `sqrtX`. -/
theorem sqrtX_apply (y x : Fin 1 → Bool) :
    (sqrtX : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (1 + Complex.I) / 2 else (1 - Complex.I) / 2 := by
  rfl

/-- `(√X)² = X` (justifying the square-root-of-`X` nomenclature of Table 1). -/
theorem sqrtX_mul_self : sqrtX * sqrtX = Gate.not := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, sqrtX_apply, Gate.not_apply]
  rw [univ_fin1_bool]
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
    simpa using congrFun h 0
  rw [Finset.sum_pair hne]
  have hy : y = (fun _ ↦ false) ∨ y = (fun _ ↦ true) := by
    cases h : y 0
    · left; funext i; fin_cases i; exact h
    · right; funext i; fin_cases i; exact h
  have hx : x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) := by
    cases h : x 0
    · left; funext i; fin_cases i; exact h
    · right; funext i; fin_cases i; exact h
  rcases hy with rfl | rfl <;> rcases hx with rfl | rfl <;>
    simp [hne, hne.symm] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-! ### Decomposition of `R` (Section 2.4, line 388, Fig. 3(b)) -/

/-- The elementary-gate circuit implementing `R = (H ⊗ I)(Z ⊗ X) CNOT (H ⊗ I)`
(Section 2.4, line 388, Fig. 3(b)). -/
noncomputable def diffuserRCircuit : Circuit 2 :=
  [⟨1, Gate.hadamard, wire1 0⟩,
   ⟨2, Gate.cnot, Function.Embedding.refl _⟩,
   ⟨1, Gate.pauliZ, wire1 0⟩,
   ⟨1, Gate.not, wire1 1⟩,
   ⟨1, Gate.hadamard, wire1 0⟩]

private theorem placed_wire1_fin2_matrix_apply (g : Gate 1) (w : Fin 2)
    (y x : Fin 2 → Bool) :
    ((PlacedGate.mk 1 g (wire1 w)).matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y (1 - w) = x (1 - w) then
        (g : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y w) (fun _ ↦ x w)
      else 0 := by
  rw [PlacedGate.matrix_apply]
  dsimp only
  have hiff : (∀ j : Fin 2, (¬∃ i : Fin 1, wire1 w i = j) → y j = x j) ↔
      y (1 - w) = x (1 - w) := by
    fin_cases w
    · constructor
      · intro h
        exact h 1 fun ⟨_, hi⟩ ↦ by simp [wire1_apply] at hi
      · intro h j hj
        fin_cases j
        · exact False.elim (hj ⟨0, wire1_apply _ 0⟩)
        · exact h
    · constructor
      · intro h
        exact h 0 fun ⟨_, hi⟩ ↦ by simp [wire1_apply] at hi
      · intro h j hj
        fin_cases j
        · exact h
        · exact False.elim (hj ⟨0, wire1_apply _ 0⟩)
  by_cases h : y (1 - w) = x (1 - w)
  · have h' := hiff.mpr h
    simp only [eq_true h', eq_true h, ↓reduceIte]
    have hyw : y ∘ wire1 w = fun _ ↦ y w := by funext i; simp [wire1_apply]
    have hxw : x ∘ wire1 w = fun _ ↦ x w := by funext i; simp [wire1_apply]
    rw [hyw, hxw]
  · have h' : ¬ ∀ j : Fin 2, (¬∃ i : Fin 1, wire1 w i = j) → y j = x j :=
      fun ha ↦ h (hiff.mp ha)
    simp only [eq_false h', eq_false h, ↓reduceIte]

private theorem eval_hadamard_wire0_fin2_ket (a b : Bool) :
    (PlacedGate.mk 1 Gate.hadamard (wire1 0)).eval (ket ![a, b]) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket ![false, b] + (if a then (-1 : ℂ) else 1) • ket ![true, b]) := by
  ext z
  rw [PlacedGate.eval_ket_apply, placed_wire1_fin2_matrix_apply, Gate.hadamard_apply,
    PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, ket_apply, ket_apply, smul_eq_mul,
    smul_eq_mul]
  have h01 : (1 - 0 : Fin 2) = 1 := rfl
  rw [h01]
  have hz0 : z = ![false, b] ↔ z 0 = false ∧ z 1 = b := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [h0, h1]
  have hz1 : z = ![true, b] ↔ z 0 = true ∧ z 1 = b := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [h0, h1]
  by_cases hzb : z 1 = b
  · cases hz : z 0 <;> cases a <;> simp [hz0, hz1, hzb, hz]
  · simp [hz0, hz1, hzb]

private theorem eval_pauliZ_wire0_fin2_ket (a b : Bool) :
    (PlacedGate.mk 1 Gate.pauliZ (wire1 0)).eval (ket ![a, b]) =
      (if a then (-1 : ℂ) else 1) • ket ![a, b] := by
  ext z
  rw [PlacedGate.eval_ket_apply, placed_wire1_fin2_matrix_apply, Gate.pauliZ_apply,
    PiLp.smul_apply, ket_apply, smul_eq_mul]
  have h01 : (1 - 0 : Fin 2) = 1 := rfl
  rw [h01]
  have hzeq : z = ![a, b] ↔ z 0 = a ∧ z 1 = b := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [h0, h1]
  by_cases hz1 : z 1 = b
  · by_cases hz0 : z 0 = a
    · simp [hzeq, hz0, hz1]
    · simp [hzeq, hz0, hz1]
  · simp [hzeq, hz1]

private theorem eval_cnot_refl_fin2_ket (a b : Bool) :
    (PlacedGate.mk 2 Gate.cnot (Function.Embedding.refl _)).eval (ket ![a, b]) =
      ket ![a, b ^^ a] := by
  ext z
  rw [PlacedGate.eval_ket_apply, placedGate_matrix_refl, Gate.cnot_apply, ket_apply]
  have hupd : Function.update (![a, b] : Fin 2 → Bool) 1 (b ^^ a) = ![a, b ^^ a] := by
    funext i; fin_cases i <;> simp [Function.update]
  simp [hupd]

private theorem eval_not_wire1_fin2_ket (a b : Bool) :
    (PlacedGate.mk 1 Gate.not (wire1 1)).eval (ket ![a, b]) = ket ![a, !b] := by
  rw [eval_not_wire1_ket]
  congr 1
  funext i
  fin_cases i <;> simp [Function.update]

/-- **Synthesis of `R`** (Section 2.4, line 388, Fig. 3(b)):
`R = (H ⊗ I)(Z ⊗ X) CNOT (H ⊗ I)` holds as an exact equality of 2-qubit unitary gates. -/
theorem diffuserRCircuit_matrix_eq : Circuit.matrix diffuserRCircuit = diffuserR := by
  have hsqrt_inv_sq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  apply Subtype.ext
  ext y x
  have hx_eq : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
  have hket :
      Circuit.eval diffuserRCircuit (ket ![x 0, x 1]) =
        unitaryEquiv diffuserR (ket ![x 0, x 1]) := by
    unfold diffuserRCircuit
    simp only [Circuit.eval_cons, Circuit.eval_nil]
    rw [eval_hadamard_wire0_fin2_ket]
    simp only [map_smul, map_add]
    rw [eval_cnot_refl_fin2_ket, eval_cnot_refl_fin2_ket,
      eval_pauliZ_wire0_fin2_ket, eval_pauliZ_wire0_fin2_ket]
    simp only [map_smul]
    rw [eval_not_wire1_fin2_ket, eval_not_wire1_fin2_ket,
      eval_hadamard_wire0_fin2_ket, eval_hadamard_wire0_fin2_ket]
    ext z
    have hz_eq : z = ![z 0, z 1] := by funext i; fin_cases i <;> rfl
    rw [hz_eq]
    rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ![x 0, x 1]]
    · simp only [ket_apply, ↓reduceIte, mul_one, diffuserR_apply, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, Complex.ofReal_inv]
      cases hz0 : z 0 <;> cases hz1 : z 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
          Matrix.vecCons_inj, and_true, and_false, false_and, true_and,
          mul_zero, one_mul, add_zero, zero_add] <;>
        ring_nf <;> simp only [hsqrt_inv_sq] <;> norm_num
    · intro k _ hk
      simp [ket_apply, hk]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hval := congrArg (fun ψ : Qubits 2 ↦ ψ.ofLp y) hket
  rw [Circuit.eval_ket_apply, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single ![x 0, x 1]] at hval
  · simpa only [ket_apply, ↓reduceIte, mul_one, ← hx_eq] using hval
  · intro k _ hk; simp [ket_apply, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Compilation and optimization identities (Section 2.4, Eq. `\eqref{CircuitOpti}`) -/

/-- **Hadamard compilation identity** (Section 2.4, line 397, Fig. 4(b)):
`R_Z(π/2) √X R_Z(π/2) = e^{-iπ/4} H`. -/
theorem hadamard_eq_phase_rotZ_sqrtX_rotZ :
    ((rotZ (Real.pi / 2) * sqrtX * rotZ (Real.pi / 2) : Gate 1) :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Complex.exp (-(Complex.I * (Real.pi / 4 : ℝ))) •
        (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  have hcos_val : Real.cos (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
    rw [Real.cos_pi_div_four, div_eq_mul_inv]
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hne]
    linarith
  have hsin_val : Real.sin (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
    rw [Real.sin_pi_div_four, div_eq_mul_inv]
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hne]
    linarith
  have hexp_neg :
      Complex.exp (-(Complex.I * (Real.pi / 4 : ℝ))) =
        (1 - Complex.I) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have harg : -(Complex.I * (Real.pi / 4 : ℝ)) = ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, neg_div,
      Real.cos_neg, Real.sin_neg, hcos_val, hsin_val, Complex.ofReal_neg]
    ring
  have hexp_pos :
      Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) =
        (1 + Complex.I) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have harg : Complex.I * (Real.pi / 4 : ℝ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_val, hsin_val]
    ring
  have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hangle : (Real.pi / 2 / 2 : ℝ) = Real.pi / 4 := by ring
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    rotZ_apply, sqrtX_apply, Gate.hadamard_apply, hangle, hexp_neg, hexp_pos]
  rw [univ_fin1_bool]
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
    simpa using congrFun h 0
  have hy : y = (fun _ ↦ false) ∨ y = (fun _ ↦ true) := by
    cases h : y 0
    · left; funext i; fin_cases i; exact h
    · right; funext i; fin_cases i; exact h
  have hx : x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) := by
    cases h : x 0
    · left; funext i; fin_cases i; exact h
    · right; funext i; fin_cases i; exact h
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  rcases hy with rfl | rfl <;> rcases hx with rfl | rfl <;>
    simp only [Finset.sum_pair hne, ↓reduceIte, eq_false hne, eq_false hne.symm,
      Bool.false_eq_true, Bool.true_eq_false, Bool.and_false, Bool.and_true,
      mul_zero, zero_mul, add_zero, zero_add, one_mul] <;>
    ring_nf <;> simp only [Complex.I_sq, hI3] <;> ring

/-- **4-CNOT bridging identity** (Section 2.4, line 397, Fig. 4(b)): on a 3-qubit linear chain
`Q_0 - Q_1 - Q_2`, a CNOT from `Q_0` to `Q_2` equals four nearest-neighbor CNOT gates. -/
theorem cnot_bridge_four :
    Circuit.matrix
        [⟨2, Gate.cnot, wire2 (show (0 : Fin 3) ≠ 1 by decide)⟩,
         ⟨2, Gate.cnot, wire2 (show (1 : Fin 3) ≠ 2 by decide)⟩,
         ⟨2, Gate.cnot, wire2 (show (0 : Fin 3) ≠ 1 by decide)⟩,
         ⟨2, Gate.cnot, wire2 (show (1 : Fin 3) ≠ 2 by decide)⟩] =
      (PlacedGate.mk 2 Gate.cnot (wire2 (show (0 : Fin 3) ≠ 2 by decide))).matrix := by
  apply Subtype.ext
  ext y x
  have hket :
      Circuit.eval
          [⟨2, Gate.cnot, wire2 (show (0 : Fin 3) ≠ 1 by decide)⟩,
           ⟨2, Gate.cnot, wire2 (show (1 : Fin 3) ≠ 2 by decide)⟩,
           ⟨2, Gate.cnot, wire2 (show (0 : Fin 3) ≠ 1 by decide)⟩,
           ⟨2, Gate.cnot, wire2 (show (1 : Fin 3) ≠ 2 by decide)⟩]
          (ket x) =
        (PlacedGate.mk 2 Gate.cnot (wire2 (show (0 : Fin 3) ≠ 2 by decide))).eval (ket x) := by
    simp only [Circuit.eval_cons, Circuit.eval_nil, eval_cnot_wire2_ket]
    congr 1
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne]
    · simp only [Fin.mk_one, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne, Function.update_self, Bool.bne_assoc]
      cases x 0 <;> cases x 1 <;> decide
    · simp only [Fin.reduceFinMk, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne, Function.update_self]
      cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
  have hval := congrArg (fun ψ : Qubits 3 ↦ ψ.ofLp y) hket
  simpa only [Circuit.eval_ket_apply, PlacedGate.eval_ket_apply] using hval

/-- **Eq. `\eqref{CircuitOpti}` — `R_Z` gate merging**: `R_Z(θ₂) R_Z(θ₁) = R_Z(θ₁ + θ₂)`. -/
theorem rotZ_mul (θ₂ θ₁ : ℝ) : rotZ θ₂ * rotZ θ₁ = rotZ (θ₁ + θ₂) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, rotZ_apply]
  rw [Finset.sum_eq_single y]
  · by_cases hyx : y = x
    · subst hyx
      cases hy : y 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      · simp only [↓reduceIte]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
    · simp [hyx]
  · intro k _ hky
    simp [hky.symm]
  · intro h
    exact absurd (Finset.mem_univ y) h

/-- **Eq. `\eqref{CircuitOpti}` — CNOT cancellation**: `CNOT · CNOT = I`. -/
theorem cnot_mul_self : Gate.cnot * Gate.cnot = 1 := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, Matrix.one_apply,
    Gate.cnot_apply]
  rw [Finset.sum_eq_single (Function.update x 1 (x 1 ^^ x 0))]
  · have hinv : Function.update (Function.update x 1 (x 1 ^^ x 0)) 1
        ((Function.update x 1 (x 1 ^^ x 0)) 1 ^^ (Function.update x 1 (x 1 ^^ x 0)) 0) = x := by
      funext i
      fin_cases i <;> simp [Function.update]
    simp only [↓reduceIte, mul_one, hinv]
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Eq. `\eqref{CircuitOpti}` — commutation rule 1**:
`CNOT (R_Z(θ) ⊗ I) = (R_Z(θ) ⊗ I) CNOT`. -/
theorem cnot_comm_rotZ_control (θ : ℝ) :
    Gate.cnot * (PlacedGate.mk 1 (rotZ θ) (wire1 (m := 2) 0)).matrix =
      (PlacedGate.mk 1 (rotZ θ) (wire1 (m := 2) 0)).matrix * Gate.cnot := by
  have hdiag : ∀ (y x : Fin 2 → Bool),
      ((PlacedGate.mk 1 (rotZ θ) (wire1 (m := 2) 0)).matrix :
          Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
        if y = x then
          if x 0 then Complex.exp (Complex.I * (θ / 2 : ℝ))
          else Complex.exp (-(Complex.I * (θ / 2 : ℝ)))
        else 0 := by
    intro y x
    rw [placed_wire1_fin2_matrix_apply, rotZ_apply]
    have h01 : (1 - 0 : Fin 2) = 1 := rfl
    rw [h01]
    have hiff : (y 1 = x 1 ∧ (fun _ : Fin 1 ↦ y 0) = (fun _ : Fin 1 ↦ x 0)) ↔ y = x := by
      constructor
      · rintro ⟨h1, h0⟩
        funext i
        fin_cases i
        · exact congrFun h0 0
        · exact h1
      · rintro rfl; exact ⟨rfl, rfl⟩
    by_cases hyx : y = x
    · subst hyx; simp
    · rcases not_and_or.mp (fun h ↦ hyx (hiff.mp h)) with h1 | h0
      · simp [hyx, h1]
      · simp [hyx, h0]
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Gate.cnot_apply, hdiag]
  rw [Finset.sum_eq_single x, Finset.sum_eq_single (Function.update x 1 (x 1 ^^ x 0))]
  · by_cases hy : y = Function.update x 1 (x 1 ^^ x 0)
    · simp [hy]
    · simp [hy]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hkx; simp [hkx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Eq. `\eqref{CircuitOpti}` — commutation rule 2**:
`CNOT (I ⊗ R_Z(θ₂)) CNOT (I ⊗ R_Z(θ₁)) = (I ⊗ R_Z(θ₁)) CNOT (I ⊗ R_Z(θ₂)) CNOT`. -/
theorem cnot_rotZ_target_comm (θ₁ θ₂ : ℝ) :
    let R₁ := (PlacedGate.mk 1 (rotZ θ₁) (wire1 (m := 2) 1)).matrix
    let R₂ := (PlacedGate.mk 1 (rotZ θ₂) (wire1 (m := 2) 1)).matrix
    Gate.cnot * R₂ * Gate.cnot * R₁ = R₁ * Gate.cnot * R₂ * Gate.cnot := by
  intro R₁ R₂
  have hdiag : ∀ (θ : ℝ) (y x : Fin 2 → Bool),
      ((PlacedGate.mk 1 (rotZ θ) (wire1 (m := 2) 1)).matrix :
          Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
        if y = x then
          if x 1 then Complex.exp (Complex.I * (θ / 2 : ℝ))
          else Complex.exp (-(Complex.I * (θ / 2 : ℝ)))
        else 0 := by
    intro θ y x
    rw [placed_wire1_fin2_matrix_apply, rotZ_apply]
    have h10 : (1 - 1 : Fin 2) = 0 := rfl
    rw [h10]
    have hiff : (y 0 = x 0 ∧ (fun _ : Fin 1 ↦ y 1) = (fun _ : Fin 1 ↦ x 1)) ↔ y = x := by
      constructor
      · rintro ⟨h0, h1⟩
        funext i
        fin_cases i
        · exact h0
        · exact congrFun h1 0
      · rintro rfl; exact ⟨rfl, rfl⟩
    by_cases hyx : y = x
    · subst hyx; simp
    · rcases not_and_or.mp (fun h ↦ hyx (hiff.mp h)) with h0 | h1
      · simp [hyx, h0]
      · simp [hyx, h1]
  have hconj : ∀ (θ : ℝ) (y x : Fin 2 → Bool),
      ((Gate.cnot * (PlacedGate.mk 1 (rotZ θ) (wire1 (m := 2) 1)).matrix * Gate.cnot : Gate 2) :
          Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
        if y = x then
          if (x 1 ^^ x 0) then Complex.exp (Complex.I * (θ / 2 : ℝ))
          else Complex.exp (-(Complex.I * (θ / 2 : ℝ)))
        else 0 := by
    intro θ y x
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Gate.cnot_apply, hdiag]
    rw [Finset.sum_eq_single (Function.update x 1 (x 1 ^^ x 0))]
    · rw [Finset.sum_eq_single (Function.update x 1 (x 1 ^^ x 0))]
      · have hinv : Function.update (Function.update x 1 (x 1 ^^ x 0)) 1
            ((Function.update x 1 (x 1 ^^ x 0)) 1 ^^ (Function.update x 1 (x 1 ^^ x 0)) 0) = x := by
          funext i; fin_cases i <;> simp [Function.update]
        rw [hinv]
        by_cases hyx : y = x <;> by_cases hx01 : (x 1 ^^ x 0) = true <;> simp [hyx, hx01]
      · intro k _ hk
        simp [hk]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ _) h
  apply Subtype.ext
  ext y x
  have hL :
      ((Gate.cnot * R₂ * Gate.cnot * R₁ : Gate 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
        ∑ k : Fin 2 → Bool,
          ((Gate.cnot * R₂ * Gate.cnot : Gate 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y k *
            (R₁ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) k x := by
    rw [Submonoid.coe_mul, Matrix.mul_apply]
  have hR :
      ((R₁ * Gate.cnot * R₂ * Gate.cnot : Gate 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
        ∑ k : Fin 2 → Bool,
          (R₁ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y k *
            ((Gate.cnot * R₂ * Gate.cnot : Gate 2) :
              Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) k x := by
    have hassoc : R₁ * Gate.cnot * R₂ * Gate.cnot = R₁ * (Gate.cnot * R₂ * Gate.cnot) := by
      simp [mul_assoc]
    rw [hassoc, Submonoid.coe_mul, Matrix.mul_apply]
  rw [hL, hR]
  dsimp only [R₁, R₂]
  simp only [hconj, hdiag]
  rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
  · by_cases hyx : y = x
    · subst hyx; simp [mul_comm]
    · simp [hyx]
  · intro k _ hky; simp [Ne.symm hky]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hkx; simp [hkx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Explicit `n = 2` and `n = 3` oracle diagonal characterizations (Figs. 3, 6, S1, S3) -/

/-- Ordered list of all `2^(n + t)` diagonal entries of the phase oracle `O_s`
(Eq. `\eqref{OsMatrix}`) in big-endian computational basis order `0, ..., 2^(n + t) - 1`. -/
noncomputable def phaseOracleDiagList {n t : ℕ} (s : BitString n) : List ℂ :=
  (List.range (2 ^ (n + t))).map fun k ↦
    (phaseOracleGate (t := t) s : Matrix (BitString (n + t)) (BitString (n + t)) ℂ)
      (bitEncode (n + t) k) (bitEncode (n + t) k)

private theorem bitDecode_fin1_eq (u : BitString 1) : bitDecode u = (u 0).toNat := by
  cases hu : u 0
  · have henc : u = bitEncode 1 0 := by
      funext i; fin_cases i; rw [bitEncode_apply]; simp [hu]
    rw [henc, bitDecode_bitEncode (by decide)]
    rfl
  · have henc : u = bitEncode 1 1 := by
      funext i; fin_cases i; rw [bitEncode_apply]; simp [hu]
    rw [henc, bitDecode_bitEncode (by decide)]
    rfl

private theorem lcpOracleNat_q_lt_two {n : ℕ} (hn : 2 ≤ n) (s x : BitString n) (q : Bool) :
    lcpOracleNat s x q.toNat =
      (decide (x ⟨0, by omega⟩ = s ⟨0, by omega⟩) &&
        (!q || decide (x ⟨1, by omega⟩ = s ⟨1, by omega⟩))) := by
  apply Bool.eq_iff_iff.mpr
  rw [lcpOracleNat_eq_true_iff, lt_lcp_iff]
  cases q
  · simp only [Bool.toNat_false, Bool.not_false, Bool.true_or, Bool.and_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, h⟩
      exact h ⟨0, by omega⟩ le_rfl
    · intro h0
      refine ⟨by omega, fun j hj ↦ ?_⟩
      have : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [this]
  · simp only [Bool.toNat_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨h ⟨0, by omega⟩ (by dsimp; omega), h ⟨1, by omega⟩ le_rfl⟩
    · rintro ⟨h0, h1⟩
      refine ⟨by omega, fun j hj ↦ ?_⟩
      by_cases hj0 : j.val = 0
      · have : j = ⟨0, by omega⟩ := Fin.ext hj0
        rwa [this]
      · have : j = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [this]

/-- **Explicit `n = 2` oracle diagonals** (Fig. 3(c), line 393 & 418; Fig. S1, line 735):
the 8-entry diagonal vectors of `O_s` for all four secrets `s ∈ {00, 01, 10, 11}` with `t = 1`. -/
theorem phaseOracle_n2_diag :
    phaseOracleDiagList (t := 1) ![false, false] = [-1, -1, -1, 1, 1, 1, 1, 1] ∧
    phaseOracleDiagList (t := 1) ![false, true] = [-1, 1, -1, -1, 1, 1, 1, 1] ∧
    phaseOracleDiagList (t := 1) ![true, false] = [1, 1, 1, 1, -1, -1, -1, 1] ∧
    phaseOracleDiagList (t := 1) ![true, true] = [1, 1, 1, 1, -1, 1, -1, -1] := by
  have hrow : ∀ (s : BitString 2),
      phaseOracleDiagList (t := 1) s =
        ((List.range 8).map fun k ↦
          decide (k.testBit 2 = s 0) && (!(k.testBit 0) || decide (k.testBit 1 = s 1))).map
          (fun b : Bool ↦ if b then (-1 : ℂ) else 1) := by
    intro s
    unfold phaseOracleDiagList
    rw [List.map_map]
    refine List.map_congr_left fun k _ ↦ ?_
    simp only [Function.comp_apply, phaseOracleGate_apply, ↓reduceIte]
    rw [bitDecode_fin1_eq, lcpOracleNat_q_lt_two (by decide)]
    simp only [BitString.fstBits_apply, BitString.sndBits_apply, bitEncode_apply, Fin.val_castAdd,
      Fin.val_natAdd, Fin.val_zero]
    rfl
  rw [hrow, hrow, hrow, hrow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (congrArg (List.map fun c : Bool ↦ if c then (-1 : ℂ) else 1)
      (show _ = [true, true, true, false, false, false, false, false] by decide)).trans (by simp)
  · exact (congrArg (List.map fun c : Bool ↦ if c then (-1 : ℂ) else 1)
      (show _ = [true, false, true, true, false, false, false, false] by decide)).trans (by simp)
  · exact (congrArg (List.map fun c : Bool ↦ if c then (-1 : ℂ) else 1)
      (show _ = [false, false, false, false, true, true, true, false] by decide)).trans (by simp)
  · exact (congrArg (List.map fun c : Bool ↦ if c then (-1 : ℂ) else 1)
      (show _ = [false, false, false, false, true, false, true, true] by decide)).trans (by simp)

/-- **Supplementary Section B oracle invariance** (line 749): for `n = 3` and `t = 1`, the phase
oracles `O_{s₁ s₂ 0}` and `O_{s₁ s₂ 1}` are identical for every `s₁, s₂ ∈ {0, 1}`. -/
theorem phaseOracle_n3_indep_last_bit (s₁ s₂ : Bool) :
    phaseOracleGate (t := 1) ![s₁, s₂, false] = phaseOracleGate (t := 1) ![s₁, s₂, true] := by
  apply Subtype.ext
  ext y x
  rw [phaseOracleGate_apply, phaseOracleGate_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte]
    have hq : bitDecode (BitString.sndBits (a := 3) (b := 1) y) < 2 :=
      bitDecode_lt (BitString.sndBits (a := 3) (b := 1) y)
    have heq :
        lcpOracleNat ![s₁, s₂, false] (BitString.fstBits (a := 3) (b := 1) y)
            (bitDecode (BitString.sndBits (a := 3) (b := 1) y)) =
          lcpOracleNat ![s₁, s₂, true] (BitString.fstBits (a := 3) (b := 1) y)
            (bitDecode (BitString.sndBits (a := 3) (b := 1) y)) := by
      apply Bool.eq_iff_iff.mpr
      rw [lcpOracleNat_eq_true_iff, lcpOracleNat_eq_true_iff, lt_lcp_iff, lt_lcp_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun j hj ↦ ?_⟩
        have hlt2 : j.val < 2 := by omega
        have hjs : (![s₁, s₂, false] : BitString 3) j = (![s₁, s₂, true] : BitString 3) j := by
          fin_cases j <;> simp at hlt2 ⊢
        exact (h2 j hj).trans hjs
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun j hj ↦ ?_⟩
        have hlt2 : j.val < 2 := by omega
        have hjs : (![s₁, s₂, true] : BitString 3) j = (![s₁, s₂, false] : BitString 3) j := by
          fin_cases j <;> simp at hlt2 ⊢
        exact (h2 j hj).trans hjs
    rw [heq]
  · simp [hyx]

/-- **Explicit `n = 3` oracle diagonals** (Fig. 6(b), line 436 & 441; Fig. S3, line 754):
the 16-entry diagonal vectors of `O_{s₁ s₂ b}` for all 8 three-bit secrets with `t = 1`. -/
theorem phaseOracle_n3_diag (b : Bool) :
    phaseOracleDiagList (t := 1) ![false, false, b] =
      [-1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    phaseOracleDiagList (t := 1) ![false, true, b] =
      [-1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    phaseOracleDiagList (t := 1) ![true, false, b] =
      [1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 1] ∧
    phaseOracleDiagList (t := 1) ![true, true, b] =
      [1, 1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1] := by
  have hrow : ∀ (s : BitString 3),
      phaseOracleDiagList (t := 1) s =
        ((List.range 16).map fun k ↦
          decide (k.testBit 3 = s 0) && (!(k.testBit 0) || decide (k.testBit 2 = s 1))).map
          (fun c : Bool ↦ if c then (-1 : ℂ) else 1) := by
    intro s
    unfold phaseOracleDiagList
    rw [List.map_map]
    refine List.map_congr_left fun k _ ↦ ?_
    simp only [Function.comp_apply, phaseOracleGate_apply, ↓reduceIte]
    rw [bitDecode_fin1_eq, lcpOracleNat_q_lt_two (by decide)]
    simp only [BitString.fstBits_apply, BitString.sndBits_apply, bitEncode_apply, Fin.val_castAdd,
      Fin.val_natAdd, Fin.val_zero]
    rfl
  rw [hrow, hrow, hrow, hrow]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (congrArg (List.map fun c : Bool ↦ if c then (-1 : ℂ) else 1)
      (show (List.range 16).map (fun k ↦ decide (k.testBit 3 = false) &&
        (!(k.testBit 0) || decide (k.testBit 2 = false))) =
        [true, true, true, true, true, false, true, false,
          false, false, false, false, false, false, false, false] by decide)).trans (by simp)
  · exact (congrArg (List.map fun c : Bool ↦ if c then (-1 : ℂ) else 1)
      (show (List.range 16).map (fun k ↦ decide (k.testBit 3 = false) &&
        (!(k.testBit 0) || decide (k.testBit 2 = true))) =
        [true, false, true, false, true, true, true, true,
          false, false, false, false, false, false, false, false] by decide)).trans (by simp)
  · exact (congrArg (List.map fun c : Bool ↦ if c then (-1 : ℂ) else 1)
      (show (List.range 16).map (fun k ↦ decide (k.testBit 3 = true) &&
        (!(k.testBit 0) || decide (k.testBit 2 = false))) =
        [false, false, false, false, false, false, false, false,
          true, true, true, true, true, false, true, false] by decide)).trans (by simp)
  · exact (congrArg (List.map fun c : Bool ↦ if c then (-1 : ℂ) else 1)
      (show (List.range 16).map (fun k ↦ decide (k.testBit 3 = true) &&
        (!(k.testBit 0) || decide (k.testBit 2 = true))) =
        [false, false, false, false, false, false, false, false,
          true, false, true, false, true, true, true, true] by decide)).trans (by simp)

/-- **Supplementary Section B noise-tolerance property** (line 749): for `n = 3`, whether the
quantum measurement yields `s₁ s₂ s₃` or `s₁ s₂ (s₃ ⊕ 1)`, the final classical query
`f_s(x, 2)` recovers `s = s₁ s₂ s₃` with certainty. -/
theorem suppB_n3_noise_tolerant (s₁ s₂ s₃ b : Bool) :
    oddLastBitRecover (by decide : 0 < 3) (lcpOracle ![s₁, s₂, s₃]) ![s₁, s₂, b] =
      ![s₁, s₂, s₃] := by
  exact oddLastBitRecover_correct (by decide : 0 < 3) ![s₁, s₂, s₃] ![s₁, s₂, b] fun j hj ↦ by
    fin_cases j
    · rfl
    · rfl
    · simp at hj

end Papers.arxiv_2206_11221
