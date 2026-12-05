module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyou Chen, Hideyuki Miyahara, Louis-S.
   Bouchard, Vwani Roychowdhury, "Quantum Approximation of Normalized Schatten Norms and
   Applications to Learning", arXiv:2206.11506, https://arxiv.org/abs/2206.11506, DOI:
   https://doi.org/10.1103/PhysRevA.106.052409. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11506.TraceSampling
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Quantum Circuits for Hadamard Tests and Depth-1 Sampling

This module formalizes the quantum circuit constructions in Section 1 (Table 1), Section 2.2
(Tables 2–3), and Section 4.1–4.2 (Equations (3)–(5), Tables 4–5) of Chen, Miyahara, Bouchard, and
Roychowdhury, *Quantum Approximation of Normalized Schatten Norms and Applications to Learning*
(`arXiv:2206.11506`, `main.tex:184-191, 215-262, 447-504`), on top of `Cslib.Quantum.Circuit` and
`Cslib.Quantum.measureProb` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2206_11506.bitstringEquivFin` and
  `Papers.arxiv_2206_11506.qubitsEquivEuclidean`: canonical linear-isometric identification
  between `Cslib.Quantum.Qubits n` and `EuclideanSpace ℂ (Fin (2 ^ n))`.
* `Papers.arxiv_2206_11506.ryGate`, `Papers.arxiv_2206_11506.phaseSAdjGate`, and
  `Papers.arxiv_2206_11506.controlledUnitary`: the `R_y(α)`, `S†`, and clean-qubit
  controlled-`V` gates (`main.tex:226-262`).
* `Papers.arxiv_2206_11506.hadamardTestReCircuit` and
  `Papers.arxiv_2206_11506.hadamardTestImCircuit`: Tables 2–3 Hadamard test circuits.
* `Papers.arxiv_2206_11506.preparedHadamardTestReCircuit`: Table 1
  state-prepared Hadamard test circuit (`main.tex:184-191`).
* `Papers.arxiv_2206_11506.samplingCircuit`: the depth-1 `n`-qubit sampling circuit
  `S(θ) = ⨂_{j=1}^n R_y(2 ω_j θ)` (eq. (5) `\label{Sdef}`, Table 4 `\label{U2}`, `main.tex:471`).
* `Papers.arxiv_2206_11506.measurementCircuit`: the Table 5
  measurement circuit (`main.tex:498-504`).

## Main results

* `Papers.arxiv_2206_11506.hadamardTestRe_one_sub_two_prob_one`,
  `Papers.arxiv_2206_11506.hadamardTestIm_one_sub_two_prob_one`, and
  `Papers.arxiv_2206_11506.preparedHadamardTestReCircuit_one_sub_two_prob_one`: exact Table 1–3
  Hadamard test identities `1 - 2 Pr(1) = Re/Im⟨ψ|V|ψ⟩`.
* `Papers.arxiv_2206_11506.halfSub_sqrtTwo_quadForm_eq` and
  `mixedQuantumOp_quadForm_eq`: Equations (3) and (4) (`\label{eq1}`, `main.tex:454-466`).
* `Papers.arxiv_2206_11506.samplingCircuit_pairwise_disjoint_wires` and
  `Papers.arxiv_2206_11506.samplingCircuit_run_zero_eq_samplingVec`: `S(θ)` has parallel depth
  `1` and prepares `S(θ)|0⟩ = |x(θ)⟩` (`main.tex:473`).
* `Papers.arxiv_2206_11506.measurementCircuit_one_sub_two_prob_one`: Table 5 circuit
  correctness (`main.tex:498-504`).
-/

public section

namespace Papers.arxiv_2206_11506

open Matrix Cslib.Quantum
open scoped BigOperators InnerProductSpace

/-! ### Canonical Equivalence Between `Qubits n` and `EuclideanSpace ℂ (Fin (2 ^ n))` -/

/-- Canonical bijection between `n`-bit strings and `Fin (2 ^ n)`, inverse to `samplingBits`. -/
noncomputable def bitstringEquivFin (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Equiv.ofBijective (fun i : Fin (2 ^ n) ↦ samplingBits n i.val) <| by
    have hinj : Function.Injective (fun i : Fin (2 ^ n) ↦ samplingBits n i.val) :=
      fun i j hij ↦ Fin.ext (samplingBits_injective i.isLt j.isLt hij)
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
    simp [Fintype.card_pi]).symm

/-- `bitstringEquivFin n` maps `samplingBits n i.val` back to `i`. -/
@[simp] theorem bitstringEquivFin_samplingBits (n : ℕ) (i : Fin (2 ^ n)) :
    bitstringEquivFin n (samplingBits n i.val) = i :=
  (Equiv.ofBijective _ _).symm_apply_apply i

/-- `(bitstringEquivFin n).symm i = samplingBits n i.val`. -/
@[simp] theorem bitstringEquivFin_symm_apply (n : ℕ) (i : Fin (2 ^ n)) :
    (bitstringEquivFin n).symm i = samplingBits n i.val := by
  unfold bitstringEquivFin
  rfl

/-- `bitstringEquivFin n` sends the all-false bitstring to `0 : Fin (2 ^ n)`. -/
theorem bitstringEquivFin_false (n : ℕ) :
    bitstringEquivFin n (fun _ ↦ false) = ⟨0, pow_pos (by decide) n⟩ := by
  have h0 : samplingBits n (⟨0, pow_pos (by decide) n⟩ : Fin (2 ^ n)).val = fun _ ↦ false := by
    funext j
    exact samplingBits_zero n j
  rw [← h0, bitstringEquivFin_samplingBits]

/-- Reindexing `Qubits n` to `EuclideanSpace ℂ (Fin (2 ^ n))` as a linear isometry equivalence. -/
noncomputable def qubitsEquivEuclidean (n : ℕ) :
    Qubits n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n)) :=
  let e : Qubits n ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n)) :=
    (EuclideanSpace.equiv (Fin n → Bool) ℂ).toLinearEquiv.trans
      ((LinearEquiv.funCongrLeft ℂ ℂ (bitstringEquivFin n).symm).trans
        (EuclideanSpace.equiv (Fin (2 ^ n)) ℂ).toLinearEquiv.symm)
  { toLinearEquiv := e
    norm_map' := fun ψ ↦ by
      have hsq : ‖e ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Fintype.sum_bijective (bitstringEquivFin n).symm
          (bitstringEquivFin n).symm.bijective _ _ fun i ↦ ?_
        simp [e, EuclideanSpace.equiv]
      have h1 : 0 ≤ ‖e ψ‖ := norm_nonneg _
      have h2 : 0 ≤ ‖ψ‖ := norm_nonneg _
      nlinarith }

/-- Coordinate formula for `qubitsEquivEuclidean n`. -/
theorem qubitsEquivEuclidean_apply (n : ℕ) (ψ : Qubits n) (i : Fin (2 ^ n)) :
    (qubitsEquivEuclidean n ψ).ofLp i = ψ.ofLp (samplingBits n i.val) := by
  unfold qubitsEquivEuclidean
  simp [EuclideanSpace.equiv, bitstringEquivFin_symm_apply]

/-- Reindexing a matrix on `Fin (2 ^ n)` to `Fin n → Bool`. -/
noncomputable def matrixToQubits {n : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  A.submatrix (bitstringEquivFin n) (bitstringEquivFin n)

/-- Reindexing a unitary matrix on `Fin (2 ^ n)` to `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def unitaryToQubits {n : ℕ} (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨matrixToQubits (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
    by
      rw [Matrix.mem_unitaryGroup_iff]
      have hU : (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
      change (U : Matrix _ _ ℂ).submatrix (bitstringEquivFin n) (bitstringEquivFin n) *
          star ((U : Matrix _ _ ℂ).submatrix (bitstringEquivFin n) (bitstringEquivFin n)) = 1
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv, hU, Matrix.submatrix_one_equiv]⟩

/-- Action of `unitaryEquiv (unitaryToQubits U)` equals
`Matrix.toEuclideanLin (matrixToQubits U)`. -/
theorem unitaryEquiv_unitaryToQubits {n : ℕ} (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (ψ : Qubits n) :
    unitaryEquiv (unitaryToQubits U) ψ =
      Matrix.toEuclideanLin (matrixToQubits (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) ψ := by
  ext b
  simp [unitaryEquiv_apply, unitaryToQubits, Matrix.toEuclideanLin]

/-- Intertwining of `matrixToQubits` with `qubitsEquivEuclidean`. -/
theorem qubitsEquivEuclidean_toEuclideanLin {n : ℕ}
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ψ : Qubits n) :
    qubitsEquivEuclidean n (Matrix.toEuclideanLin (matrixToQubits A) ψ) =
      Matrix.toEuclideanLin A (qubitsEquivEuclidean n ψ) := by
  ext i
  simp only [qubitsEquivEuclidean_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, matrixToQubits, Matrix.submatrix_apply,
    bitstringEquivFin_samplingBits]
  exact (Fintype.sum_bijective (bitstringEquivFin n).symm
    (bitstringEquivFin n).symm.bijective _ _ fun j ↦ by simp).symm

/-- Inner-product preservation under `matrixToQubits` and `qubitsEquivEuclidean`. -/
theorem inner_matrixToQubits {n : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ψ : Qubits n) :
    ⟪ψ, Matrix.toEuclideanLin (matrixToQubits A) ψ⟫_ℂ =
      ⟪qubitsEquivEuclidean n ψ, Matrix.toEuclideanLin A (qubitsEquivEuclidean n ψ)⟫_ℂ := by
  rw [← (qubitsEquivEuclidean n).inner_map_map, qubitsEquivEuclidean_toEuclideanLin]

/-! ### Single-Qubit Gates `R_y(α)`, `S†`, and Controlled Unitaries (`main.tex:215-262`) -/

/-- The `Y`-rotation matrix `R_y(α) = [[cos(α/2), -sin(α/2)], [sin(α/2), cos(α/2)]]`
(`main.tex:235-238`). -/
noncomputable def ryMatrix (α : ℝ) : Matrix Bool Bool ℂ :=
  fun b c ↦
    match b, c with
    | false, false => (Real.cos (α / 2) : ℂ)
    | false, true => -(Real.sin (α / 2) : ℂ)
    | true, false => (Real.sin (α / 2) : ℂ)
    | true, true => (Real.cos (α / 2) : ℂ)

/-- `ryMatrix α` is unitary for every `α : ℝ`. -/
theorem ryMatrix_mem_unitaryGroup (α : ℝ) : ryMatrix α ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have htrig : ((Real.cos (α / 2) : ℂ) * (Real.cos (α / 2) : ℂ) +
      (Real.sin (α / 2) : ℂ) * (Real.sin (α / 2) : ℂ)) = 1 := by
    exact_mod_cast (by simpa [sq] using Real.cos_sq_add_sin_sq (α / 2))
  ext b c
  cases b <;> cases c <;>
    simp only [ryMatrix, Matrix.mul_apply, Fintype.sum_bool, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, Complex.star_def, map_neg, Complex.conj_ofReal]
  · linear_combination htrig
  · ring
  · ring
  · linear_combination htrig

/-- The 1-qubit `R_y(α)` quantum gate (`Cslib.Quantum.Gate 1`). -/
noncomputable def ryGate (α : ℝ) : Gate 1 :=
  ⟨(ryMatrix α).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    by
      rw [Matrix.mem_unitaryGroup_iff]
      have hU : ryMatrix α * (ryMatrix α)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp (ryMatrix_mem_unitaryGroup α)
      change (ryMatrix α).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) *
          star ((ryMatrix α).submatrix (Equiv.funUnique (Fin 1) Bool)
            (Equiv.funUnique (Fin 1) Bool)) = 1
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv, hU, Matrix.submatrix_one_equiv]⟩

/-- The `S†` phase gate matrix `diag(1, -i)` (`main.tex:226-229, 258`). -/
noncomputable def phaseSAdjMatrix : Matrix Bool Bool ℂ :=
  fun b c ↦ if b = c then (if b then -Complex.I else 1) else 0

/-- `phaseSAdjMatrix` is unitary. -/
theorem phaseSAdjMatrix_mem_unitaryGroup : phaseSAdjMatrix ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp [phaseSAdjMatrix, Matrix.mul_apply, Matrix.star_eq_conjTranspose]

/-- The 1-qubit `S†` quantum gate (`Cslib.Quantum.Gate 1`). -/
noncomputable def phaseSAdjGate : Gate 1 :=
  ⟨phaseSAdjMatrix.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    by
      rw [Matrix.mem_unitaryGroup_iff]
      have hU : phaseSAdjMatrix * phaseSAdjMatrixᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp phaseSAdjMatrix_mem_unitaryGroup
      change phaseSAdjMatrix.submatrix (Equiv.funUnique (Fin 1) Bool)
            (Equiv.funUnique (Fin 1) Bool) *
          star (phaseSAdjMatrix.submatrix (Equiv.funUnique (Fin 1) Bool)
            (Equiv.funUnique (Fin 1) Bool)) = 1
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv, hU, Matrix.submatrix_one_equiv]⟩

/-- Clean-qubit controlled unitary matrix `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ V` on `n + 1` qubits. -/
private noncomputable def controlledUnitaryMatrix {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ :=
  fun y x ↦
    if y 0 = x 0 then
      if x 0 then V.val (y ∘ Fin.succ) (x ∘ Fin.succ)
      else if y = x then 1 else 0
    else 0

/-- Splitting a sum over `(n + 1)`-qubit bitstrings into its `true` and `false` control
branches. -/
private theorem sum_fin_succ_bool {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin (n + 1) → Bool) → M) :
    ∑ x : Fin (n + 1) → Bool, f x =
      (∑ r : Fin n → Bool, f (Fin.cons true r)) + (∑ r : Fin n → Bool, f (Fin.cons false r)) := by
  let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
    { toFun := fun x ↦ (x 0, x ∘ Fin.succ)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun x ↦ by funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
  have hsum := Fintype.sum_bijective e.symm e.symm.bijective (fun p ↦ f (e.symm p)) f (fun _ ↦ rfl)
  rw [← hsum, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- Clean-qubit controlled unitary `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ V` on `n + 1` qubits, where wire `0`
is the control qubit and wires `1..n` (`Fin.succ`) form the target register. -/
noncomputable def controlledUnitary {n : ℕ} (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    Matrix.unitaryGroup (Fin (n + 1) → Bool) ℂ :=
  ⟨controlledUnitaryMatrix V, by
    have hV : V.val * V.valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.2
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, controlledUnitaryMatrix]
    rw [sum_fin_succ_bool]
    have hyx : y = x ↔ y 0 = x 0 ∧ y ∘ Fin.succ = x ∘ Fin.succ := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, hs⟩
        funext i
        refine Fin.cases h0 (fun j ↦ congrFun hs j) i
    cases hy0 : y 0 <;> cases hx0 : x 0
    · simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte,
        zero_mul, Finset.sum_const_zero, zero_add]
      have hterm (r : Fin n → Bool) :
          (if y = Fin.cons false r then (1 : ℂ) else 0) *
            star (if x = Fin.cons false r then (1 : ℂ) else 0) =
          if r = y ∘ Fin.succ then (if y = x then 1 else 0) else 0 := by
        by_cases hr : r = y ∘ Fin.succ
        · subst hr
          have hy_eq : y = Fin.cons false (y ∘ Fin.succ) := by
            funext i; refine Fin.cases hy0 (fun _ ↦ rfl) i
          rw [← hy_eq]
          simp only [↓reduceIte, one_mul]
          by_cases hxy : x = y
          · subst hxy; simp
          · simp [hxy, Ne.symm hxy]
        · have hy_ne : y ≠ Fin.cons false r := fun h ↦ hr (by simp [h])
          simp only [hy_ne, hr, ↓reduceIte, zero_mul]
      simp_rw [hterm]
      simp
    · simp [hyx, hy0, hx0]
    · simp [hyx, hy0, hx0]
    · simp only [Fin.cons_zero, Bool.true_eq_false, ↓reduceIte,
        zero_mul, Finset.sum_const_zero, add_zero]
      have hcomp (r : Fin n → Bool) : Fin.cons true r ∘ Fin.succ = r := by funext i; rfl
      simp_rw [hcomp]
      have hmul := congrFun (congrFun hV (y ∘ Fin.succ)) (x ∘ Fin.succ)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hmul
      rw [hmul]
      by_cases hs : y ∘ Fin.succ = x ∘ Fin.succ <;> simp [hs, hyx, hy0, hx0]⟩

/-- Wire `0` embedding `Fin 1 ↪ Fin (n + 1)` for single-qubit gates on the clean control qubit. -/
def wireZero (n : ℕ) : Fin 1 ↪ Fin (n + 1) :=
  ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Tensor product `|a⟩ ⊗ |ψ⟩` of a 1-qubit ancilla state and an `n`-qubit register state. -/
noncomputable def tensorAncilla {n : ℕ} (a : EuclideanSpace ℂ Bool) (ψ : Qubits n) :
    Qubits (n + 1) :=
  WithLp.toLp 2 fun x ↦ a.ofLp (x 0) * ψ.ofLp (x ∘ Fin.succ)

/-- The `(n + 1)`-qubit computational basis state `|0⟩^{⊗(n+1)}` factors as
`|0⟩ ⊗ |0⟩^{⊗n}`. -/
theorem ket_false_eq_tensorAncilla (n : ℕ) :
    ket (fun _ : Fin (n + 1) ↦ false) =
      tensorAncilla (ket false) (ket (fun _ : Fin n ↦ false)) := by
  ext y
  simp only [ket_apply, tensorAncilla, WithLp.ofLp_toLp]
  have hiff : y = (fun _ ↦ false) ↔ y 0 = false ∧ y ∘ Fin.succ = (fun _ ↦ false) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, hs⟩
      funext i
      refine Fin.cases h0 (fun j ↦ congrFun hs j) i
  by_cases h0 : y 0 = false <;> by_cases hs : y ∘ Fin.succ = (fun _ ↦ false) <;>
    simp [hiff, h0, hs]

/-- Hadamard test circuit for `Re⟨ψ|V|ψ⟩` (Table 2, `main.tex:250-255`):
`H_0`, then controlled-`V`, then `H_0`. -/
noncomputable def hadamardTestReCircuit {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Circuit (n + 1) :=
  [ { arity := 1, gate := Gate.hadamard, wires := wireZero n },
    { arity := n + 1, gate := controlledUnitary V, wires := Function.Embedding.refl _ },
    { arity := 1, gate := Gate.hadamard, wires := wireZero n } ]

/-- Hadamard test circuit for `Im⟨ψ|V|ψ⟩` (Table 3, `main.tex:257-262`):
`H_0`, then `S†_0`, then controlled-`V`, then `H_0`. -/
noncomputable def hadamardTestImCircuit {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Circuit (n + 1) :=
  [ { arity := 1, gate := Gate.hadamard, wires := wireZero n },
    { arity := 1, gate := phaseSAdjGate, wires := wireZero n },
    { arity := n + 1, gate := controlledUnitary V, wires := Function.Embedding.refl _ },
    { arity := 1, gate := Gate.hadamard, wires := wireZero n } ]

/-- Action of a single-qubit gate placed on wire `0` on any `(n + 1)`-qubit state. -/
private theorem eval_wireZero_apply {n : ℕ} (G : Gate 1) (Φ : Qubits (n + 1))
    (y : Fin (n + 1) → Bool) :
    (({ arity := 1, gate := G, wires := wireZero n } : PlacedGate (n + 1)).eval Φ).ofLp y =
      G.val (fun _ ↦ y 0) (fun _ ↦ false) * Φ.ofLp (Fin.cons false (y ∘ Fin.succ)) +
      G.val (fun _ ↦ y 0) (fun _ ↦ true) * Φ.ofLp (Fin.cons true (y ∘ Fin.succ)) := by
  have hw (i : Fin 1) : wireZero n i = 0 := rfl
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    PlacedGate.matrix_apply]
  have hterm0 (x : Fin (n + 1) → Bool) :
      (if ∀ j : Fin (n + 1), (¬∃ i : Fin 1, wireZero n i = j) → y j = x j then
        G.val (y ∘ wireZero n) (x ∘ wireZero n) else 0) =
      if ∀ j : Fin (n + 1), (¬∃ _ : Fin 1, (0 : Fin (n + 1)) = j) → y j = x j then
        G.val (fun _ ↦ y 0) (fun _ ↦ x 0) else 0 := by
    have hcomp (f : Fin (n + 1) → Bool) : f ∘ wireZero n = fun _ ↦ f 0 := by funext i; rfl
    simp_rw [hw, hcomp]
  change ∑ x : Fin (n + 1) → Bool,
      (if ∀ j : Fin (n + 1), (¬∃ i : Fin 1, wireZero n i = j) → y j = x j then
        G.val (y ∘ wireZero n) (x ∘ wireZero n) else 0) * Φ.ofLp x = _
  simp_rw [hterm0]
  rw [sum_fin_succ_bool]
  have hcond (b : Bool) (r : Fin n → Bool) :
      (∀ j : Fin (n + 1), (¬∃ _ : Fin 1, (0 : Fin (n + 1)) = j) →
        y j = (Fin.cons b r : Fin (n + 1) → Bool) j) ↔ r = y ∘ Fin.succ := by
    constructor
    · intro h
      funext k
      have hk := h k.succ (by rintro ⟨_, h0⟩; exact Fin.succ_ne_zero k h0.symm)
      simpa using hk.symm
    · rintro rfl j
      refine Fin.cases ?_ (fun _ _ ↦ rfl) j
      intro hj
      exact absurd ⟨0, rfl⟩ hj
  simp only [Fin.cons_zero, hcond, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [add_comm]

/-- Action of `controlledUnitary V` placed on all wires on any `(n + 1)`-qubit state. -/
private theorem eval_controlledUnitary_apply {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (Φ : Qubits (n + 1)) (y : Fin (n + 1) → Bool) :
    (({ arity := n + 1, gate := controlledUnitary V,
        wires := Function.Embedding.refl _ } : PlacedGate (n + 1)).eval Φ).ofLp y =
      if y 0 then
        ((unitaryEquiv V (WithLp.toLp 2 fun r ↦ Φ.ofLp (Fin.cons true r))).ofLp) (y ∘ Fin.succ)
      else Φ.ofLp y := by
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    PlacedGate.matrix_apply, Function.Embedding.refl_apply]
  have hterm0 (x : Fin (n + 1) → Bool) :
      (if ∀ j : Fin (n + 1), (¬∃ i : Fin (n + 1), i = j) → y j = x j then
        (controlledUnitary V).val (y ∘ id) (x ∘ id) else 0) =
      (controlledUnitary V).val y x := by
    have hall : ∀ j : Fin (n + 1), (¬∃ i : Fin (n + 1), i = j) → y j = x j :=
      fun j hj ↦ absurd ⟨j, rfl⟩ hj
    split_ifs
    rfl
  change ∑ x : Fin (n + 1) → Bool,
      (if ∀ j : Fin (n + 1), (¬∃ i : Fin (n + 1), i = j) → y j = x j then
        (controlledUnitary V).val (y ∘ id) (x ∘ id) else 0) * Φ.ofLp x = _
  simp_rw [hterm0]
  rw [sum_fin_succ_bool]
  cases hy0 : y 0
  · simp only [controlledUnitary, controlledUnitaryMatrix, hy0,
      Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
    have hterm (r : Fin n → Bool) :
        (if y = Fin.cons false r then (1 : ℂ) else 0) * Φ.ofLp (Fin.cons false r) =
          if r = y ∘ Fin.succ then Φ.ofLp y else 0 := by
      by_cases hr : r = y ∘ Fin.succ
      · subst hr
        have hy_eq : y = Fin.cons false (y ∘ Fin.succ) := by
          funext i; refine Fin.cases hy0 (fun _ ↦ rfl) i
        rw [← hy_eq]
        simp
      · have hy_ne : y ≠ Fin.cons false r := fun h ↦ hr (by simp [h])
        simp only [hy_ne, hr, ↓reduceIte, zero_mul]
    simp_rw [hterm]
    simp
  · simp only [controlledUnitary, controlledUnitaryMatrix, hy0,
      Fin.cons_zero, Bool.true_eq_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    have hcomp (r : Fin n → Bool) : Fin.cons true r ∘ Fin.succ = r := by funext i; rfl
    simp_rw [hcomp]

/-- Explicit amplitude of the output of `hadamardTestReCircuit V` on `|0⟩ ⊗ |ψ⟩`. -/
theorem hadamardTestReCircuit_eval_apply {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) (y : Fin (n + 1) → Bool) :
    ((hadamardTestReCircuit V).eval (tensorAncilla (ket false) ψ)).ofLp y =
      ((1 / 2 : ℝ) : ℂ) *
        (ψ.ofLp (y ∘ Fin.succ) +
          (if y 0 then (-1 : ℂ) else 1) * (unitaryEquiv V ψ).ofLp (y ∘ Fin.succ)) := by
  simp only [hadamardTestReCircuit, Circuit.eval_cons, Circuit.eval_nil]
  rw [eval_wireZero_apply, eval_controlledUnitary_apply, eval_controlledUnitary_apply]
  have h1 (b : Bool) (r : Fin n → Bool) :
      (({ arity := 1, gate := Gate.hadamard, wires := wireZero n } : PlacedGate (n + 1)).eval
        (tensorAncilla (ket false) ψ)).ofLp (Fin.cons b r) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp r := by
    rw [eval_wireZero_apply]
    simp [Gate.hadamard_apply, tensorAncilla, ket_apply]
  have hstate :
      (WithLp.toLp 2 fun r ↦
        (({ arity := 1, gate := Gate.hadamard, wires := wireZero n } : PlacedGate (n + 1)).eval
          (tensorAncilla (ket false) ψ)).ofLp (Fin.cons true r)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ψ := by
    ext r
    simp [h1]
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hstate]
  simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, h1, map_smul,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Gate.hadamard_apply]
  have hcomp (b : Bool) : Fin.cons b (y ∘ Fin.succ) ∘ Fin.succ = y ∘ Fin.succ := by funext i; rfl
  rw [hcomp true]
  cases hy0 : y 0 <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  · calc
      1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp (y ∘ Fin.succ)) +
          1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (unitaryEquiv V ψ).ofLp (y ∘ Fin.succ))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (ψ.ofLp (y ∘ Fin.succ) + 1 * (unitaryEquiv V ψ).ofLp (y ∘ Fin.succ)) := by ring
      _ = ((1 / 2 : ℝ) : ℂ) *
            (ψ.ofLp (y ∘ Fin.succ) + 1 * (unitaryEquiv V ψ).ofLp (y ∘ Fin.succ)) := by rw [h2]
  · calc
      1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp (y ∘ Fin.succ)) +
          -1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (unitaryEquiv V ψ).ofLp (y ∘ Fin.succ))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (ψ.ofLp (y ∘ Fin.succ) + -1 * (unitaryEquiv V ψ).ofLp (y ∘ Fin.succ)) := by ring
      _ = ((1 / 2 : ℝ) : ℂ) *
            (ψ.ofLp (y ∘ Fin.succ) + -1 * (unitaryEquiv V ψ).ofLp (y ∘ Fin.succ)) := by rw [h2]

/-- Explicit amplitude of the output of `hadamardTestImCircuit V` on `|0⟩ ⊗ |ψ⟩`. -/
theorem hadamardTestImCircuit_eval_apply {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) (y : Fin (n + 1) → Bool) :
    ((hadamardTestImCircuit V).eval (tensorAncilla (ket false) ψ)).ofLp y =
      ((1 / 2 : ℝ) : ℂ) *
        (ψ.ofLp (y ∘ Fin.succ) +
          (if y 0 then Complex.I else -Complex.I) * (unitaryEquiv V ψ).ofLp (y ∘ Fin.succ)) := by
  simp only [hadamardTestImCircuit, Circuit.eval_cons, Circuit.eval_nil]
  rw [eval_wireZero_apply, eval_controlledUnitary_apply, eval_controlledUnitary_apply]
  have hH (b : Bool) (r : Fin n → Bool) :
      (({ arity := 1, gate := Gate.hadamard, wires := wireZero n } : PlacedGate (n + 1)).eval
        (tensorAncilla (ket false) ψ)).ofLp (Fin.cons b r) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp r := by
    rw [eval_wireZero_apply]
    simp [Gate.hadamard_apply, tensorAncilla, ket_apply]
  have hSH (b : Bool) (r : Fin n → Bool) :
      (({ arity := 1, gate := phaseSAdjGate, wires := wireZero n } : PlacedGate (n + 1)).eval
        (({ arity := 1, gate := Gate.hadamard, wires := wireZero n } : PlacedGate (n + 1)).eval
          (tensorAncilla (ket false) ψ))).ofLp (Fin.cons b r) =
        (if b then -Complex.I else 1) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp r) := by
    rw [eval_wireZero_apply]
    have hcomp : Fin.cons b r ∘ Fin.succ = r := by funext i; rfl
    rw [hcomp]
    cases b <;> simp [phaseSAdjGate, phaseSAdjMatrix, hH]
  have hstate :
      (WithLp.toLp 2 fun r ↦
        (({ arity := 1, gate := phaseSAdjGate, wires := wireZero n } : PlacedGate (n + 1)).eval
          (({ arity := 1, gate := Gate.hadamard, wires := wireZero n } : PlacedGate (n + 1)).eval
            (tensorAncilla (ket false) ψ))).ofLp (Fin.cons true r)) =
        (-Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • ψ := by
    ext r
    simp [hSH, mul_assoc]
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hstate]
  simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, hSH, map_smul,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Gate.hadamard_apply]
  have hcomp (b : Bool) : Fin.cons b (y ∘ Fin.succ) ∘ Fin.succ = y ∘ Fin.succ := by funext i; rfl
  rw [hcomp true]
  cases hy0 : y 0 <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  · calc
      1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (1 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp (y ∘ Fin.succ))) +
          1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (-Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (unitaryEquiv V ψ).ofLp (y ∘ Fin.succ))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (ψ.ofLp (y ∘ Fin.succ) +
              -Complex.I * (unitaryEquiv V ψ).ofLp (y ∘ Fin.succ)) := by ring
      _ = ((1 / 2 : ℝ) : ℂ) *
            (ψ.ofLp (y ∘ Fin.succ) + -Complex.I * (unitaryEquiv V ψ).ofLp (y ∘ Fin.succ)) := by
          rw [h2]
  · calc
      1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (1 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp (y ∘ Fin.succ))) +
          -1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (-Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (unitaryEquiv V ψ).ofLp (y ∘ Fin.succ))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (ψ.ofLp (y ∘ Fin.succ) +
              Complex.I * (unitaryEquiv V ψ).ofLp (y ∘ Fin.succ)) := by ring
      _ = ((1 / 2 : ℝ) : ℂ) *
            (ψ.ofLp (y ∘ Fin.succ) + Complex.I * (unitaryEquiv V ψ).ofLp (y ∘ Fin.succ)) := by
          rw [h2]

/-- The set of `(n + 1)`-qubit basis outcomes where the clean control qubit (wire `0`) is `|1⟩`. -/
def controlOneOutcomes (n : ℕ) : Finset (Fin (n + 1) → Bool) :=
  Finset.univ.filter fun y ↦ y 0 = true

/-- Summing over `controlOneOutcomes n` is equivalent to summing over target bitstrings `r`
with control bit fixed to `true`. -/
private theorem sum_controlOneOutcomes {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ y ∈ controlOneOutcomes n, f y = ∑ r : Fin n → Bool, f (Fin.cons true r) := by
  unfold controlOneOutcomes
  symm
  refine Finset.sum_nbij (fun r ↦ Fin.cons true r) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro r _; simp
  · intro r₁ _ r₂ _ h
    funext i
    have := congrFun h i.succ
    simpa using this
  · intro y hy
    have hy0 : y 0 = true := (Finset.mem_filter.mp hy).2
    refine ⟨y ∘ Fin.succ, Finset.mem_univ _, ?_⟩
    funext i
    refine Fin.cases hy0.symm (fun _ ↦ rfl) i

/-- Real inner product on `EuclideanSpace ℂ ι` equals the real part of the complex inner product. -/
private theorem real_inner_eq_re_complex_inner {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℂ ι) : ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
  simp only [PiLp.inner_apply, Complex.re_sum, Complex.inner, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, Complex.mul_re]

/-- **Hadamard test (Table 2, `main.tex:248-255`)**: measuring the control
qubit yields `Pr(1) = (1 - Re⟨ψ|V|ψ⟩) / 2`. -/
theorem hadamardTestRe_measureProb_one {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    measureProb ((hadamardTestReCircuit V).eval (tensorAncilla (ket false) ψ))
      (controlOneOutcomes n) =
      (1 - (⟪ψ, unitaryEquiv V ψ⟫_ℂ).re) / 2 := by
  unfold measureProb
  rw [sum_controlOneOutcomes]
  have hterm (r : Fin n → Bool) :
      ‖((hadamardTestReCircuit V).eval
        (tensorAncilla (ket false) ψ)).ofLp (Fin.cons true r)‖ ^ 2 =
        (1 / 4 : ℝ) * ‖(ψ - unitaryEquiv V ψ).ofLp r‖ ^ 2 := by
    rw [hadamardTestReCircuit_eval_apply]
    have hcomp : Fin.cons true r ∘ Fin.succ = r := by funext i; rfl
    simp only [Fin.cons_zero, ↓reduceIte, hcomp, neg_one_mul, ← sub_eq_add_neg,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
    norm_num
  simp_rw [hterm, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
  rw [norm_sub_sq_real, hψ, (unitaryEquiv V).norm_map, hψ, real_inner_eq_re_complex_inner]
  ring

/-- **Hadamard test identity (Table 2, `main.tex:248`)**:
`1 - 2 Pr(1) = Re⟨ψ|V|ψ⟩`. -/
theorem hadamardTestRe_one_sub_two_prob_one {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    1 - 2 * measureProb ((hadamardTestReCircuit V).eval (tensorAncilla (ket false) ψ))
      (controlOneOutcomes n) =
      (⟪ψ, unitaryEquiv V ψ⟫_ℂ).re := by
  rw [hadamardTestRe_measureProb_one V hψ]
  ring

/-- **Hadamard test (Table 3, `main.tex:248, 256-262`)**: measuring the
control qubit yields `Pr(1) = (1 - Im⟨ψ|V|ψ⟩) / 2`. -/
theorem hadamardTestIm_measureProb_one {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    measureProb ((hadamardTestImCircuit V).eval (tensorAncilla (ket false) ψ))
      (controlOneOutcomes n) =
      (1 - (⟪ψ, unitaryEquiv V ψ⟫_ℂ).im) / 2 := by
  unfold measureProb
  rw [sum_controlOneOutcomes]
  have hterm (r : Fin n → Bool) :
      ‖((hadamardTestImCircuit V).eval
        (tensorAncilla (ket false) ψ)).ofLp (Fin.cons true r)‖ ^ 2 =
        (1 / 4 : ℝ) * ‖(ψ + Complex.I • unitaryEquiv V ψ).ofLp r‖ ^ 2 := by
    rw [hadamardTestImCircuit_eval_apply]
    have hcomp : Fin.cons true r ∘ Fin.succ = r := by funext i; rfl
    simp only [Fin.cons_zero, ↓reduceIte, hcomp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
    norm_num
  simp_rw [hterm, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
  rw [norm_add_sq_real, hψ, norm_smul, Complex.norm_I, one_mul, (unitaryEquiv V).norm_map, hψ,
    real_inner_eq_re_complex_inner, inner_smul_right]
  simp
  ring

/-- **Hadamard test identity (Table 3, `main.tex:248`)**:
`1 - 2 Pr(1) = Im⟨ψ|V|ψ⟩`. -/
theorem hadamardTestIm_one_sub_two_prob_one {n : ℕ}
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    1 - 2 * measureProb ((hadamardTestImCircuit V).eval (tensorAncilla (ket false) ψ))
      (controlOneOutcomes n) =
      (⟪ψ, unitaryEquiv V ψ⟫_ℂ).im := by
  rw [hadamardTestIm_measureProb_one V hψ]
  ring

/-! ### Mixed-Operation Quadratic Form Expansions (Equations (3) and (4), `main.tex:454-466`) -/

/-- Identity matrix acts as the identity under `Matrix.toEuclideanLin`. -/
private theorem toEuclideanLin_one_apply {N : ℕ} (x : EuclideanSpace ℂ (Fin N)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℂ) x = x := by
  ext i
  simp [Matrix.toEuclideanLin]

/-- **Equation (3)** (`\label{eq1}`, `main.tex:455-458`): for unitary `U₁, U₂`,
`Ũ = (1/√2)(U₁ - U₂)`, and any unit vector `x`,
`⟨x, Ũ Ũᴴ x⟩ = 1 - Re⟨x, U₁ U₂ᴴ x⟩`. -/
theorem halfSub_sqrtTwo_quadForm_eq {N : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin N) ℂ)
    {x : EuclideanSpace ℂ (Fin N)} (hx : ‖x‖ = 1) :
    ⟪x, Matrix.toEuclideanLin
      ((((Real.sqrt 2)⁻¹ : ℝ) •
          ((U₁ : Matrix (Fin N) (Fin N) ℂ) - (U₂ : Matrix (Fin N) (Fin N) ℂ))) *
        (((Real.sqrt 2)⁻¹ : ℝ) •
          ((U₁ : Matrix (Fin N) (Fin N) ℂ) - (U₂ : Matrix (Fin N) (Fin N) ℂ)))ᴴ) x⟫_ℂ =
      ((1 - (⟪x, Matrix.toEuclideanLin ((U₁ : Matrix (Fin N) (Fin N) ℂ) *
        (U₂ : Matrix (Fin N) (Fin N) ℂ)ᴴ) x⟫_ℂ).re : ℝ) : ℂ) := by
  let U : Matrix (Fin N) (Fin N) ℂ :=
    ((Real.sqrt 2)⁻¹ : ℝ) • ((U₁ : Matrix (Fin N) (Fin N) ℂ) - (U₂ : Matrix (Fin N) (Fin N) ℂ))
  change ⟪x, Matrix.toEuclideanLin (U * Uᴴ) x⟫_ℂ = _
  let M₁ : Matrix (Fin N) (Fin N) ℂ := U₁.val
  let M₂ : Matrix (Fin N) (Fin N) ℂ := U₂.val
  have hM₁ : M₁ * M₁ᴴ = 1 := by
    simpa [M₁, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U₁.2
  have hM₂ : M₂ * M₂ᴴ = 1 := by
    simpa [M₂, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U₂.2
  have hUU : U * Uᴴ = ((1 / 2 : ℝ) : ℂ) •
      (2 • (1 : Matrix (Fin N) (Fin N) ℂ) - M₁ * M₂ᴴ - M₂ * M₁ᴴ) := by
    have h2 : (Real.sqrt 2)⁻¹ * star (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [star_trivial, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    change (((Real.sqrt 2)⁻¹ : ℝ) • (M₁ - M₂)) * (((Real.sqrt 2)⁻¹ : ℝ) • (M₁ - M₂))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2,
      Complex.coe_smul]
    congr 1
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hM₁, hM₂]
    simp only [two_smul]
    abel
  have h1 : ⟪x, Matrix.toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℂ) x⟫_ℂ = 1 := by
    rw [toEuclideanLin_one_apply, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hx]
    simp
  let z : ℂ := ⟪x, Matrix.toEuclideanLin (M₁ * M₂ᴴ) x⟫_ℂ
  have hadj : ⟪x, Matrix.toEuclideanLin (M₂ * M₁ᴴ) x⟫_ℂ = star z := by
    have hct : (M₁ * M₂ᴴ)ᴴ = M₂ * M₁ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [← hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    exact (inner_conj_symm (𝕜 := ℂ) (Matrix.toEuclideanLin (M₁ * M₂ᴴ) x) x).symm
  have hadd : z + star z = ((2 * z.re : ℝ) : ℂ) := by
    simpa [Complex.star_def, mul_comm] using Complex.add_conj z
  rw [hUU, map_smul, LinearMap.smul_apply, inner_smul_right]
  simp only [two_smul, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
    inner_sub_right, inner_add_right, h1, hadj]
  change ((1 / 2 : ℝ) : ℂ) * ((1 + 1 : ℂ) - z - star z) = ((1 - z.re : ℝ) : ℂ)
  push_cast at hadd ⊢
  linear_combination -((1 / 2 : ℂ) * hadd)

/-- **Equation (4)** (`\label{eq2}`, `main.tex:461-466`): for any mixed quantum operation
`Ũ = ∑_κ α_κ U_κ` and any unit vector `x`,
`Re⟨x, Ũ Ũᴴ x⟩ = ∑_κ |α_κ|² + ∑_{κ₁ < κ₂} 2 Re(α_{κ₁} α_{κ₂}*) Re⟨x, U_{κ₁} U_{κ₂}ᴴ x⟩
  - ∑_{κ₁ < κ₂} 2 Im(α_{κ₁} α_{κ₂}*) Im⟨x, U_{κ₁} U_{κ₂}ᴴ x⟩`. -/
theorem mixedQuantumOp_quadForm_eq {N K : ℕ} (U : MixedQuantumOp N K)
    {x : EuclideanSpace ℂ (Fin N)} (hx : ‖x‖ = 1) :
    (⟪x, Matrix.toEuclideanLin (U.toMatrix * U.toMatrixᴴ) x⟫_ℂ).re =
      (∑ κ : Fin K, ‖U.coeff κ‖ ^ 2) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 < p.2),
        2 * (U.coeff p.1 * star (U.coeff p.2)).re *
          (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
            (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).re) -
      (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 < p.2),
        2 * (U.coeff p.1 * star (U.coeff p.2)).im *
          (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
            (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).im) := by
  let term (κ₁ κ₂ : Fin K) : ℂ :=
    (U.coeff κ₁ * star (U.coeff κ₂)) *
      ⟪x, Matrix.toEuclideanLin ((U.unitary κ₁ : Matrix (Fin N) (Fin N) ℂ) *
        (U.unitary κ₂ : Matrix (Fin N) (Fin N) ℂ)ᴴ) x⟫_ℂ
  have h1 : ⟪x, Matrix.toEuclideanLin (U.toMatrix * U.toMatrixᴴ) x⟫_ℂ =
      ∑ p : Fin K × Fin K, term p.1 p.2 := by
    rw [U.toMatrix_mul_conjTranspose, Fintype.sum_prod_type]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
      inner_smul_right, term]
  have hdiag (κ : Fin K) : (term κ κ).re = ‖U.coeff κ‖ ^ 2 := by
    have hUU : (U.unitary κ : Matrix (Fin N) (Fin N) ℂ) *
        (U.unitary κ : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (U.unitary κ).2
    have hinner1 : ⟪x, Matrix.toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℂ) x⟫_ℂ = 1 := by
      rw [toEuclideanLin_one_apply, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hx]
      simp
    simp only [term, hUU, hinner1, mul_one, Complex.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsym (κ₁ κ₂ : Fin K) : (term κ₂ κ₁).re = (term κ₁ κ₂).re := by
    let M₁ : Matrix (Fin N) (Fin N) ℂ := (U.unitary κ₁).val
    let M₂ : Matrix (Fin N) (Fin N) ℂ := (U.unitary κ₂).val
    have hct : (M₁ * M₂ᴴ)ᴴ = M₂ * M₁ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hinner : ⟪x, Matrix.toEuclideanLin (M₂ * M₁ᴴ) x⟫_ℂ =
        star ⟪x, Matrix.toEuclideanLin (M₁ * M₂ᴴ) x⟫_ℂ := by
      rw [← hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      exact (inner_conj_symm (𝕜 := ℂ) (Matrix.toEuclideanLin (M₁ * M₂ᴴ) x) x).symm
    have hstar : term κ₂ κ₁ = star (term κ₁ κ₂) := by
      change (U.coeff κ₂ * star (U.coeff κ₁)) * ⟪x, Matrix.toEuclideanLin (M₂ * M₁ᴴ) x⟫_ℂ =
        star ((U.coeff κ₁ * star (U.coeff κ₂)) * ⟪x, Matrix.toEuclideanLin (M₁ * M₂ᴴ) x⟫_ℂ)
      rw [hinner, star_mul, star_mul, star_star]
      ring
    rw [hstar, Complex.star_def, Complex.conj_re]
  let S_eq := Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 = p.2)
  let S_lt := Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 < p.2)
  let S_gt := Finset.univ.filter (fun p : Fin K × Fin K ↦ p.2 < p.1)
  have hpart :
      ∑ p : Fin K × Fin K, (term p.1 p.2).re =
        (∑ p ∈ S_eq, (term p.1 p.2).re) + (∑ p ∈ S_lt, (term p.1 p.2).re) +
          (∑ p ∈ S_gt, (term p.1 p.2).re) := by
    have hunion : (Finset.univ : Finset (Fin K × Fin K)) = (S_eq ∪ S_lt) ∪ S_gt := by
      ext ⟨a, b⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
        S_eq, S_lt, S_gt]
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    have hd1 : Disjoint S_eq S_lt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ne_of_lt h2 h1
    have hd2 : Disjoint (S_eq ∪ S_lt) S_gt := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ne_of_gt h2 h1,
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2⟩
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
  have hsum_eq : ∑ p ∈ S_eq, (term p.1 p.2).re = ∑ κ : Fin K, ‖U.coeff κ‖ ^ 2 := by
    refine (Finset.sum_nbij (fun κ ↦ (κ, κ)) ?_ ?_ ?_ fun κ _ ↦ (hdiag κ).symm).symm
    · intro κ _; simp [S_eq]
    · intro a _ b _ h; exact (Prod.mk.inj h).1
    · intro ⟨a, b⟩ h
      have hab : a = b := (Finset.mem_filter.mp h).2
      subst hab
      exact ⟨a, Finset.mem_univ a, rfl⟩
  have hsum_gt : ∑ p ∈ S_gt, (term p.1 p.2).re = ∑ p ∈ S_lt, (term p.1 p.2).re := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ h
      have hab : b < a := (Finset.mem_filter.mp h).2
      simp [S_lt, hab]
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro ⟨a, b⟩ h
      have hab : a < b := (Finset.mem_filter.mp h).2
      exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩
    · intro ⟨a, b⟩ _
      exact hsym b a
  rw [h1, Complex.re_sum, hpart, hsum_eq, hsum_gt, add_assoc, ← two_mul, Finset.mul_sum,
    add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [term, Complex.mul_re]
  ring

/-! ### Depth-1 Sampling Circuit `S(θ)` and Tables 1, 4, 5 (`main.tex:184-191, 470-504`) -/

/-- Single-wire embedding `Fin 1 ↪ Fin n` selecting qubit `j`. -/
def singleWire {n : ℕ} (j : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩

/-- The `n`-qubit sampling circuit `S(θ) = ⨂_{j=1}^n R_y(2 ω_j θ)` (eq. (5) `\label{Sdef}`,
Table 4 `\label{U2}`, `main.tex:471`). -/
noncomputable def samplingCircuit (n : ℕ) (θ : ℝ) : Circuit n :=
  List.ofFn fun j : Fin n ↦
    { arity := 1
      gate := ryGate (2 * (lacunaryFreq j : ℝ) * θ)
      wires := singleWire j }

/-- `samplingCircuit n θ` consists of `n` single-qubit gates. -/
theorem samplingCircuit_length (n : ℕ) (θ : ℝ) : (samplingCircuit n θ).length = n := by
  simp [samplingCircuit]

/-- All gates in `samplingCircuit n θ` act on pairwise distinct single wires (parallel depth `1`,
i.e., `O(1)` circuit depth overhead, `main.tex:470-482, 548`). -/
theorem samplingCircuit_pairwise_disjoint_wires (n : ℕ) (θ : ℝ) :
    ((samplingCircuit n θ).map fun g ↦ Set.range g.wires).Pairwise Disjoint := by
  rw [samplingCircuit, List.map_ofFn, List.pairwise_ofFn]
  intro i j hij
  rw [Set.disjoint_iff]
  intro w ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  simp only [singleWire] at ha hb
  exact ne_of_lt hij (ha.trans hb.symm)

/-- Action of the `k`-gate prefix of `samplingCircuit n θ` on `|0⟩^{⊗n}`. -/
private theorem samplingCircuit_prefix_apply (n : ℕ) (θ : ℝ) (k : ℕ) (hk : k ≤ n)
    (b : Fin n → Bool) :
    (Circuit.run (List.ofFn fun j : Fin k ↦
      ({ arity := 1
         gate := ryGate (2 * (lacunaryFreq ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : ℝ) * θ)
         wires := singleWire ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ } : PlacedGate n))
      (fun _ ↦ false)).ofLp b =
      if ∀ j : Fin n, k ≤ j.val → b j = false then
        ∏ j : Fin k,
          (trigBitFactor (b ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
            ((lacunaryFreq ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : ℝ) * θ) : ℂ)
      else 0 := by
  induction k generalizing b with
  | zero =>
    simp only [List.ofFn_zero, Circuit.run, Circuit.eval_nil, ket_apply, Finset.univ_eq_empty,
      Finset.prod_empty, zero_le, forall_const]
    have hiff : b = (fun _ ↦ false) ↔ ∀ j : Fin n, b j = false := funext_iff
    simp [hiff]
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    let g_last : PlacedGate n :=
      { arity := 1
        gate := ryGate (2 * (lacunaryFreq ⟨k, hk⟩ : ℝ) * θ)
        wires := singleWire ⟨k, hk⟩ }
    have hlist :
        (List.ofFn fun j : Fin (k + 1) ↦
          ({ arity := 1
             gate := ryGate (2 * (lacunaryFreq ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : ℝ) * θ)
             wires := singleWire ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ } : PlacedGate n)) =
        (List.ofFn fun j : Fin k ↦
          ({ arity := 1
             gate := ryGate (2 * (lacunaryFreq ⟨j.val, lt_of_lt_of_le j.isLt hk'⟩ : ℝ) * θ)
             wires := singleWire ⟨j.val, lt_of_lt_of_le j.isLt hk'⟩ } : PlacedGate n)) ++
          [g_last] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    rw [hlist, Circuit.run, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
    set Φ := Circuit.run (List.ofFn fun j : Fin k ↦
      ({ arity := 1
         gate := ryGate (2 * (lacunaryFreq ⟨j.val, lt_of_lt_of_le j.isLt hk'⟩ : ℝ) * θ)
         wires := singleWire ⟨j.val, lt_of_lt_of_le j.isLt hk'⟩ } : PlacedGate n))
      (fun _ ↦ false)
    change (g_last.eval Φ).ofLp b = _
    simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      PlacedGate.matrix_apply, g_last]
    have hw (i : Fin 1) : singleWire ⟨k, hk⟩ i = ⟨k, hk⟩ := rfl
    have hcomp_w (f : Fin n → Bool) : f ∘ singleWire ⟨k, hk⟩ = fun _ ↦ f ⟨k, hk⟩ := by
      funext i; rfl
    have hterm0 (x : Fin n → Bool) :
        (if ∀ j : Fin n, (¬∃ i : Fin 1, singleWire ⟨k, hk⟩ i = j) → b j = x j then
          (ryGate (2 * (lacunaryFreq ⟨k, hk⟩ : ℝ) * θ)).val
            (b ∘ singleWire ⟨k, hk⟩) (x ∘ singleWire ⟨k, hk⟩)
        else 0) =
        if ∀ j : Fin n, (¬∃ _ : Fin 1, (⟨k, hk⟩ : Fin n) = j) → b j = x j then
          (ryGate (2 * (lacunaryFreq ⟨k, hk⟩ : ℝ) * θ)).val
            (fun _ ↦ b ⟨k, hk⟩) (fun _ ↦ x ⟨k, hk⟩)
        else 0 := by
      simp_rw [hw, hcomp_w]
    change ∑ x : Fin n → Bool,
        (if ∀ j : Fin n, (¬∃ i : Fin 1, singleWire ⟨k, hk⟩ i = j) → b j = x j then
          (ryGate (2 * (lacunaryFreq ⟨k, hk⟩ : ℝ) * θ)).val
            (b ∘ singleWire ⟨k, hk⟩) (x ∘ singleWire ⟨k, hk⟩)
        else 0) * Φ.ofLp x = _
    simp_rw [hterm0]
    let b0 : Fin n → Bool := Function.update b ⟨k, hk⟩ false
    have hsum_single :
        ∑ x : Fin n → Bool,
          (if ∀ j : Fin n, (¬∃ _ : Fin 1, (⟨k, hk⟩ : Fin n) = j) → b j = x j then
            (ryGate (2 * (lacunaryFreq ⟨k, hk⟩ : ℝ) * θ)).val
              (fun _ ↦ b ⟨k, hk⟩) (fun _ ↦ x ⟨k, hk⟩)
          else 0) * Φ.ofLp x =
        (ryGate (2 * (lacunaryFreq ⟨k, hk⟩ : ℝ) * θ)).val
          (fun _ ↦ b ⟨k, hk⟩) (fun _ ↦ false) * Φ.ofLp b0 := by
      rw [Finset.sum_eq_single b0]
      · have hagree : ∀ j : Fin n, (¬∃ _ : Fin 1, (⟨k, hk⟩ : Fin n) = j) → b j = b0 j := by
          intro j hj
          have hne : j ≠ ⟨k, hk⟩ := fun h ↦ hj ⟨0, h.symm⟩
          simp [b0, Function.update_of_ne hne]
        split_ifs
        simp [b0]
      · intro x _ hxne
        by_cases hagree : ∀ j : Fin n, (¬∃ _ : Fin 1, (⟨k, hk⟩ : Fin n) = j) → b j = x j
        · have hx_true : x ⟨k, hk⟩ = true := by
            by_contra hnt
            have hxf : x ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hnt
            apply hxne
            funext j
            by_cases hjk : j = ⟨k, hk⟩
            · subst hjk; simp [b0, hxf]
            · have := hagree j (by rintro ⟨_, h⟩; exact hjk h.symm)
              simp [b0, Function.update_of_ne hjk, this]
          have hΦ0 : Φ.ofLp x = 0 := by
            rw [ih hk' x]
            have hnot : ¬∀ j : Fin n, k ≤ j.val → x j = false := by
              intro h
              have := h ⟨k, hk⟩ (le_refl k)
              simp [hx_true] at this
            simp [hnot]
          simp [hΦ0]
        · simp only [hagree, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ b0) h
    rw [hsum_single, ih hk' b0]
    have hgate_entry :
        (ryGate (2 * (lacunaryFreq ⟨k, hk⟩ : ℝ) * θ)).val
          (fun _ ↦ b ⟨k, hk⟩) (fun _ ↦ false) =
        (trigBitFactor (b ⟨k, hk⟩) ((lacunaryFreq ⟨k, hk⟩ : ℝ) * θ) : ℂ) := by
      have hdiv : 2 * (lacunaryFreq ⟨k, hk⟩ : ℝ) * θ / 2 = (lacunaryFreq ⟨k, hk⟩ : ℝ) * θ := by
        ring
      cases hb : b ⟨k, hk⟩ <;> simp [ryGate, ryMatrix, hdiv]
    rw [hgate_entry]
    have hcond_iff :
        (∀ j : Fin n, k ≤ j.val → b0 j = false) ↔
          (∀ j : Fin n, k + 1 ≤ j.val → b j = false) := by
      constructor
      · intro h j hj
        have hne : j ≠ ⟨k, hk⟩ := fun hjk ↦ by
          have : j.val = k := congrArg Fin.val hjk
          omega
        have := h j (by omega)
        simpa [b0, Function.update_of_ne hne] using this
      · intro h j hj
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk; simp [b0]
        · have hlt : k + 1 ≤ j.val := by
            have : j.val ≠ k := fun hv ↦ hjk (Fin.ext hv)
            omega
          simpa [b0, Function.update_of_ne hjk] using h j hlt
    simp only [hcond_iff]
    split_ifs with hcond
    · rw [Fin.prod_univ_castSucc, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hne : (⟨j.val, lt_of_lt_of_le j.isLt hk'⟩ : Fin n) ≠ ⟨k, hk⟩ := by
        intro h
        have := congrArg Fin.val h
        dsimp at this
        omega
      simp [b0, Function.update_of_ne hne]
    · simp

/-- Coordinate formula for `S(θ)|0⟩`: amplitude at bitstring `b` is
`∏_j trigBitFactor (b j) (ω_j θ)`. -/
theorem samplingCircuit_run_zero_apply (n : ℕ) (θ : ℝ) (b : Fin n → Bool) :
    ((samplingCircuit n θ).run (fun _ ↦ false)).ofLp b =
      ∏ j : Fin n, (trigBitFactor (b j) ((lacunaryFreq j : ℝ) * θ) : ℂ) := by
  have h := samplingCircuit_prefix_apply n θ n (le_refl n) b
  have hall : ∀ j : Fin n, n ≤ j.val → b j = false := fun j hj ↦ absurd j.isLt (not_lt.mpr hj)
  simpa [samplingCircuit, hall] using h

/-- **Circuit state identity** (`main.tex:473`): `S(θ)|0⟩ = |x(θ)⟩` under the canonical
identification `Qubits n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n))`. -/
theorem samplingCircuit_run_zero_eq_samplingVec (n : ℕ) (θ : ℝ) :
    qubitsEquivEuclidean n ((samplingCircuit n θ).run (fun _ ↦ false)) =
      samplingVec (2 ^ n) θ := by
  ext i
  rw [qubitsEquivEuclidean_apply, samplingCircuit_run_zero_apply, samplingVec_apply,
    samplingVecReal_pow_two, Complex.ofReal_prod]

/-- Lifting an `n`-qubit circuit onto the target wires `1..n` (`Fin.succ`) of an `(n + 1)`-qubit
register. -/
def liftToTarget {n : ℕ} (C : Circuit n) : Circuit (n + 1) :=
  C.map fun g ↦ { arity := g.arity, gate := g.gate, wires := g.wires.trans (Fin.succEmb n) }

/-- Table 1 state-prepared Hadamard test circuit (`\label{vqackt}`, `main.tex:184-191`): prepares
`|0⟩ ⊗ U_prep|0⟩` and runs the real-part Hadamard test for `V`. -/
noncomputable def preparedHadamardTestReCircuit {n : ℕ} (U_prep : Circuit n)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Circuit (n + 1) :=
  liftToTarget U_prep ++ hadamardTestReCircuit V

/-- Table 5 measurement circuit (`\label{measurement_ckt}`, `main.tex:498-504`): prepares
`|0⟩ ⊗ S(θ)|0⟩` and runs the real-part Hadamard test for `U_{κ₁} U_{κ₂}ᴴ`. -/
noncomputable def measurementCircuit {n : ℕ} (θ : ℝ)
    (U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Circuit (n + 1) :=
  preparedHadamardTestReCircuit (samplingCircuit n θ) (U₁ * star U₂)

/-- `liftToTarget C` acts as `I ⊗ C` on `|a⟩ ⊗ |ψ⟩`. -/
theorem liftToTarget_eval_tensorAncilla {n : ℕ} (C : Circuit n)
    (a : EuclideanSpace ℂ Bool) (ψ : Qubits n) :
    (liftToTarget C).eval (tensorAncilla a ψ) = tensorAncilla a (C.eval ψ) := by
  induction C generalizing ψ with
  | nil => simp [liftToTarget]
  | cons g C ih =>
    simp only [liftToTarget, List.map_cons, Circuit.eval_cons]
    have hstep :
        ({ arity := g.arity, gate := g.gate,
           wires := g.wires.trans (Fin.succEmb n) } : PlacedGate (n + 1)).eval
          (tensorAncilla a ψ) = tensorAncilla a (g.eval ψ) := by
      ext y
      simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
        PlacedGate.matrix_apply, tensorAncilla, WithLp.ofLp_toLp]
      have hsucc (i : Fin g.arity) : (g.wires.trans (Fin.succEmb n)) i = (g.wires i).succ := rfl
      have hcomp_w (f : Fin (n + 1) → Bool) :
          f ∘ (g.wires.trans (Fin.succEmb n)) = f ∘ Fin.succ ∘ g.wires := by
        funext i; rfl
      have hterm0 (x : Fin (n + 1) → Bool) :
          (if ∀ j : Fin (n + 1),
              (¬∃ i : Fin g.arity, (g.wires.trans (Fin.succEmb n)) i = j) → y j = x j then
            g.gate.val (y ∘ (g.wires.trans (Fin.succEmb n)))
              (x ∘ (g.wires.trans (Fin.succEmb n)))
          else 0) =
          if ∀ j : Fin (n + 1), (¬∃ i : Fin g.arity, (g.wires i).succ = j) → y j = x j then
            g.gate.val (y ∘ Fin.succ ∘ g.wires) (x ∘ Fin.succ ∘ g.wires)
          else 0 := by
        simp_rw [hsucc, hcomp_w]
      change ∑ x : Fin (n + 1) → Bool,
          (if ∀ j : Fin (n + 1),
              (¬∃ i : Fin g.arity, (g.wires.trans (Fin.succEmb n)) i = j) → y j = x j then
            g.gate.val (y ∘ (g.wires.trans (Fin.succEmb n)))
              (x ∘ (g.wires.trans (Fin.succEmb n)))
          else 0) * (a.ofLp (x 0) * ψ.ofLp (x ∘ Fin.succ)) = _
      simp_rw [hterm0]
      rw [sum_fin_succ_bool]
      have hcond (b : Bool) (r : Fin n → Bool) :
          (∀ j : Fin (n + 1), (¬∃ i : Fin g.arity, (g.wires i).succ = j) →
            y j = (Fin.cons b r : Fin (n + 1) → Bool) j) ↔
          (y 0 = b ∧
            ∀ j : Fin n, (¬∃ i : Fin g.arity, g.wires i = j) → (y ∘ Fin.succ) j = r j) := by
        constructor
        · intro h
          refine ⟨h 0 (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero _ hi), fun j hj ↦ ?_⟩
          have := h j.succ (by rintro ⟨i, hi⟩; exact hj ⟨i, Fin.succ_injective _ hi⟩)
          simpa using this
        · rintro ⟨h0, hs⟩ j
          refine Fin.cases (fun _ ↦ h0) (fun k hj ↦ ?_) j
          exact hs k (by rintro ⟨i, hi⟩; exact hj ⟨i, congrArg Fin.succ hi⟩)
      have hcomp (b : Bool) (r : Fin n → Bool) : Fin.cons b r ∘ Fin.succ = r := by funext i; rfl
      simp only [Fin.cons_zero, hcond]
      have hcomp2 (b : Bool) (r : Fin n → Bool) :
          Fin.cons b r ∘ Fin.succ ∘ g.wires = r ∘ g.wires := by
        funext i; rfl
      simp_rw [hcomp, hcomp2]
      have hassoc : (y ∘ Fin.succ) ∘ g.wires = y ∘ Fin.succ ∘ g.wires := rfl
      cases hy0 : y 0
      · simp only [Bool.false_eq_true, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero,
          zero_add, true_and, Finset.mul_sum, hassoc]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs <;> ring
      · simp only [Bool.true_eq_false, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero,
          add_zero, true_and, Finset.mul_sum, hassoc]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs <;> ring
    rw [hstep]
    exact ih (g.eval ψ)

/-- **Table 1 circuit correctness** (`\label{vqackt}`, `main.tex:184-191`): measuring wire `0` of
`preparedHadamardTestReCircuit U_prep V` started in `|0⟩ ⊗ |0⟩` satisfies
`1 - 2 Pr(1) = Re⟨ψ| V |ψ⟩` where `|ψ⟩ = U_prep |0⟩`. -/
theorem preparedHadamardTestReCircuit_one_sub_two_prob_one {n : ℕ} (U_prep : Circuit n)
    (V : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    1 - 2 * measureProb ((preparedHadamardTestReCircuit U_prep V).run (fun _ ↦ false))
      (controlOneOutcomes n) =
      (⟪U_prep.run (fun _ ↦ false), unitaryEquiv V (U_prep.run (fun _ ↦ false))⟫_ℂ).re := by
  rw [preparedHadamardTestReCircuit, Circuit.run, ket_false_eq_tensorAncilla, Circuit.eval_append,
    liftToTarget_eval_tensorAncilla]
  exact hadamardTestRe_one_sub_two_prob_one V (Circuit.norm_run U_prep (fun _ ↦ false))

/-- **Table 5 circuit correctness** (`\label{measurement_ckt}`, `main.tex:498-504`): measuring wire
`0` of `measurementCircuit θ U₁ U₂` started in `|0⟩ ⊗ |0⟩` satisfies
`1 - 2 Pr(1) = Re⟨0| S†(θ) U₁ U₂† S(θ) |0⟩`. -/
theorem measurementCircuit_one_sub_two_prob_one {n : ℕ} (θ : ℝ)
    (U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    1 - 2 * measureProb ((measurementCircuit θ U₁ U₂).run (fun _ ↦ false))
      (controlOneOutcomes n) =
      (⟪(samplingCircuit n θ).run (fun _ ↦ false),
        unitaryEquiv (U₁ * star U₂) ((samplingCircuit n θ).run (fun _ ↦ false))⟫_ℂ).re :=
  preparedHadamardTestReCircuit_one_sub_two_prob_one (samplingCircuit n θ) (U₁ * star U₂)

end Papers.arxiv_2206_11506
