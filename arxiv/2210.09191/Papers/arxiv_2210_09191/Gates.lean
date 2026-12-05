module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niall F. Robertson, Albert Akhriev, Jiri
   Vala, Sergiy Zhuk, "Escaping barren plateaus in approximate quantum compiling",
   arXiv:2210.09191, https://arxiv.org/abs/2210.09191. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Single-Qubit Rotations, CNOT-Block Ansatz, and Bit-Flip Operators

Formalizes Section 2.1 (Equation (1), Figures 1–2, Equation (2)) and the `n`-qubit bit-flip and
product-`R_x` ansatz infrastructure for Section 3 (Equation (15)) of Robertson, Akhriev, Vala, and
Zhuk, *"Escaping barren plateaus in approximate quantum compiling"* (`arXiv:2210.09191`), directly
on top of `Cslib.Quantum` (`Qubits`, `Gate`, `PlacedGate`, `Circuit`, `pauliX`, `pauliY`,
`pauliZ`, `Gate.cnot`, `Gate.not`).

## Main definitions

* `rotX`, `rotY`, `rotZ`: single-qubit rotation matrices `R_x(θ), R_y(θ), R_z(θ)` (Eq. (1)).
* `rotXGate`, `rotYGate`, `rotZGate`: single-qubit rotation gates as `Cslib.Quantum.Gate 1`.
* `cnotBlock`, `initRotationLayer`, `paramCircuit`: CNOT block `CU_{jk}(θ₁, θ₂, θ₃, θ₄)` (Fig. 2)
  and full parameterized circuit `V_ct(θ)` (Eq. (2)) as `Cslib.Quantum.Circuit n`.
* `pauliXAt`, `pauliXSubset`: single-qubit and multi-qubit bit-flip unitaries `X_j` and `X_S`.
* `productRxCircuit`, `productRxUnitary`: product-`R_x` ansatz `⊗_j exp(-i θ_j σ_x / 2)` (Eq. (15)).

## Main results

* `exp_I_smul_of_sq_eq_one`, `rotX_eq_exp`, `rotY_eq_exp`, `rotZ_eq_exp`: matrix exponential
  identities of Equation (1).
* `cnotPlaced_eval_ket`: computational-basis action of CNOT (Figure 1).
* `pauliXSubset_eq_listProd`, `trace_pauliXSubset_mul`: bit-flip factorization and orthogonality.
* `productRxUnitary_apply`, `norm_sq_bitFlip_productRx`: exact amplitudes for the product ansatz.
-/

public section

namespace Papers.arxiv_2210_09191

open Complex Matrix Cslib.Quantum
open scoped Matrix ComplexOrder

/-! ### Matrix exponential identities for involutions and Hermitian generators -/

/-- For any complex square matrix `A` satisfying `A * A = 1` and any real angle `t`,
`exp(i t A) = cos t • 1 + (i sin t) • A`. -/
theorem exp_I_smul_of_sq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A * A = 1) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • A) =
      (Real.cos t : ℂ) • (1 : Matrix ι ι ℂ) + (Complex.I * (Real.sin t : ℂ)) • A := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.frobeniusNormedRing
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.frobeniusNormedAlgebra
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.frobeniusNormedAlgebra
  let B : Matrix ι ι ℂ := Complex.I • A
  let f : ℝ → Matrix ι ι ℂ := fun u ↦
    (Real.cos u : ℂ) • (1 : Matrix ι ι ℂ) + (Complex.I * (Real.sin u : ℂ)) • A
  let g : ℝ → Matrix ι ι ℂ := fun u ↦ NormedSpace.exp (u • (-B)) * f u
  have hderiv : ∀ u : ℝ, HasDerivAt g 0 u := by
    intro u
    have hexp : HasDerivAt (fun v : ℝ ↦ NormedSpace.exp (v • (-B)))
        (NormedSpace.exp (u • (-B)) * (-B)) u :=
      hasDerivAt_exp_smul_const (-B) u
    have hcos : HasDerivAt (fun v : ℝ ↦ (Real.cos v : ℂ)) (-(Real.sin u : ℂ)) u := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (Real.hasDerivAt_cos u)
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg] using h
    have hsin : HasDerivAt (fun v : ℝ ↦ (Real.sin v : ℂ)) (Real.cos u : ℂ) u := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (Real.hasDerivAt_sin u)
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using h
    have hf1 : HasDerivAt (fun v : ℝ ↦ (Real.cos v : ℂ) • (1 : Matrix ι ι ℂ))
        ((-(Real.sin u : ℂ)) • (1 : Matrix ι ι ℂ)) u :=
      hcos.smul_const (1 : Matrix ι ι ℂ)
    have hIsin : HasDerivAt (fun v : ℝ ↦ Complex.I * (Real.sin v : ℂ))
        (Complex.I * (Real.cos u : ℂ)) u := by
      simpa using hsin.const_mul Complex.I
    have hf2 : HasDerivAt (fun v : ℝ ↦ (Complex.I * (Real.sin v : ℂ)) • A)
        ((Complex.I * (Real.cos u : ℂ)) • A) u :=
      hIsin.smul_const A
    have hf : HasDerivAt f
        ((-(Real.sin u : ℂ)) • (1 : Matrix ι ι ℂ) + (Complex.I * (Real.cos u : ℂ)) • A) u :=
      hf1.add hf2
    have hmul := hexp.mul hf
    have hzero : (NormedSpace.exp (u • (-B)) * (-B)) * f u +
        NormedSpace.exp (u • (-B)) *
          ((-(Real.sin u : ℂ)) • (1 : Matrix ι ι ℂ) + (Complex.I * (Real.cos u : ℂ)) • A) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_add]
      have hinner : (-B) * f u +
          ((-(Real.sin u : ℂ)) • (1 : Matrix ι ι ℂ) + (Complex.I * (Real.cos u : ℂ)) • A) = 0 := by
        simp only [B, f, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
          Matrix.mul_one, hA]
        ext i j
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply,
          smul_eq_mul]
        linear_combination -(Real.sin u : ℂ) * (1 : Matrix ι ι ℂ) i j * Complex.I_sq
      rw [hinner, Matrix.mul_zero]
    rwa [hzero] at hmul
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
      (fun u ↦ (hderiv u).deriv) t 0
  have hg0 : g 0 = 1 := by
    simp [g, f, NormedSpace.exp_zero]
  have hgt : NormedSpace.exp (t • (-B)) * f t = 1 := hconst.trans hg0
  have htB : (Complex.I * (t : ℂ)) • A = t • B := by
    ext i j
    simp only [B, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  have htneg : t • (-B) = -(t • B) := by simp
  rw [htB]
  calc NormedSpace.exp (t • B)
      = NormedSpace.exp (t • B) * (NormedSpace.exp (-(t • B)) * f t) := by
          rw [← htneg, hgt, Matrix.mul_one]
    _ = (NormedSpace.exp (t • B) * NormedSpace.exp (-(t • B))) * f t := by
          rw [Matrix.mul_assoc]
    _ = f t := by
          rw [Matrix.exp_mul_exp_neg, Matrix.one_mul]

/-- The matrix exponential `exp(-i t H)` of a Hermitian matrix `H` and real `t` is unitary. -/
theorem exp_neg_I_smul_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) =
      NormedSpace.exp (-((-Complex.I * (t : ℂ)) • H)) := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
      hH.eq, ← neg_smul]
    congr 2
    simp only [star_mul, star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    ring
  rw [hstar]
  exact Matrix.exp_mul_exp_neg _

/-! ### Single-qubit rotation gates (Section 2.1, Equation (1)) -/

/-- Single-qubit X-rotation matrix `R_x(θ) = exp(-i σ_x θ / 2)` (Eq. (1)). -/
noncomputable def rotX (θ : ℝ) : Matrix Bool Bool ℂ :=
  fun b c ↦ if b = c then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ)

/-- Single-qubit Y-rotation matrix `R_y(θ) = exp(-i σ_y θ / 2)` (Eq. (1)). -/
noncomputable def rotY (θ : ℝ) : Matrix Bool Bool ℂ :=
  fun b c ↦
    if b = c then (Real.cos (θ / 2) : ℂ)
    else if b then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)

/-- Single-qubit Z-rotation matrix `R_z(θ) = exp(-i σ_z θ / 2)` (Eq. (1)). -/
noncomputable def rotZ (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦
    if b then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
    else Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))

@[simp] theorem rotX_apply (θ : ℝ) (b c : Bool) :
    rotX θ b c = if b = c then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rfl

@[simp] theorem rotY_apply (θ : ℝ) (b c : Bool) :
    rotY θ b c =
      if b = c then (Real.cos (θ / 2) : ℂ)
      else if b then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ) := by
  rfl

@[simp] theorem rotZ_apply (θ : ℝ) (b c : Bool) :
    rotZ θ b c =
      if b = c then
        if b then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
        else Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))
      else 0 := by
  simp [rotZ, Matrix.diagonal_apply]

/-- Equation (1): `R_x(θ) = exp(-i σ_x θ / 2)`. -/
theorem rotX_eq_exp (θ : ℝ) :
    rotX θ = NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliX) := by
  have hneg : (-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliX =
      (Complex.I * ((-(θ / 2) : ℝ) : ℂ)) • pauliX := by
    congr 1; push_cast; ring
  rw [hneg, exp_I_smul_of_sq_eq_one pauliX pauliX_mul_self (-(θ / 2))]
  ext b c
  cases b <;> cases c <;> simp [Real.cos_neg, Real.sin_neg]

/-- Equation (1): `R_y(θ) = exp(-i σ_y θ / 2)`. -/
theorem rotY_eq_exp (θ : ℝ) :
    rotY θ = NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliY) := by
  have hneg : (-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliY =
      (Complex.I * ((-(θ / 2) : ℝ) : ℂ)) • pauliY := by
    congr 1; push_cast; ring
  rw [hneg, exp_I_smul_of_sq_eq_one pauliY pauliY_mul_self (-(θ / 2))]
  ext b c
  cases b <;> cases c <;> simp [Real.cos_neg, Real.sin_neg]
  · linear_combination -Complex.sin ((θ : ℂ) / 2) * Complex.I_sq
  · linear_combination Complex.sin ((θ : ℂ) / 2) * Complex.I_sq

/-- Equation (1): `R_z(θ) = exp(-i σ_z θ / 2)`. -/
theorem rotZ_eq_exp (θ : ℝ) :
    rotZ θ = NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliZ) := by
  have hneg : (-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliZ =
      (Complex.I * ((-(θ / 2) : ℝ) : ℂ)) • pauliZ := by
    congr 1; push_cast; ring
  rw [hneg, exp_I_smul_of_sq_eq_one pauliZ pauliZ_mul_self (-(θ / 2))]
  ext b c
  cases b <;> cases c
  · simp only [rotZ_apply, ↓reduceIte, Bool.false_eq_true, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, pauliZ_apply, smul_eq_mul, mul_one, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    rw [show -Complex.I * ((θ / 2 : ℝ) : ℂ) = (-((θ / 2 : ℝ) : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  · simp
  · simp
  · simp only [rotZ_apply, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      pauliZ_apply, smul_eq_mul, mul_one, mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    rw [show Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring

/-- The X-rotation matrix `R_x(θ)` is unitary. -/
theorem rotX_mem_unitaryGroup (θ : ℝ) : rotX θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [rotX_eq_exp]
  exact exp_neg_I_smul_mem_unitaryGroup pauliX_isHermitian (θ / 2)

/-- The Y-rotation matrix `R_y(θ)` is unitary. -/
theorem rotY_mem_unitaryGroup (θ : ℝ) : rotY θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [rotY_eq_exp]
  exact exp_neg_I_smul_mem_unitaryGroup pauliY_isHermitian (θ / 2)

/-- The Z-rotation matrix `R_z(θ)` is unitary. -/
theorem rotZ_mem_unitaryGroup (θ : ℝ) : rotZ θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [rotZ_eq_exp]
  exact exp_neg_I_smul_mem_unitaryGroup pauliZ_isHermitian (θ / 2)

/-- Adjoint of `R_x(θ)` is `R_x(-θ)`. -/
@[simp] theorem rotX_conjTranspose (θ : ℝ) : (rotX θ)ᴴ = rotX (-θ) := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.conjTranspose_apply, neg_div, Real.cos_neg, Real.sin_neg,
      -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Adjoint of `R_y(θ)` is `R_y(-θ)`. -/
@[simp] theorem rotY_conjTranspose (θ : ℝ) : (rotY θ)ᴴ = rotY (-θ) := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.conjTranspose_apply, neg_div, Real.cos_neg, Real.sin_neg,
      -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Adjoint of `R_z(θ)` is `R_z(-θ)`. -/
@[simp] theorem rotZ_conjTranspose (θ : ℝ) : (rotZ θ)ᴴ = rotZ (-θ) := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.conjTranspose_apply, neg_div, ← Complex.exp_conj, map_ofNat]

/-- `R_x(0) = 1`. -/
@[simp] theorem rotX_zero : rotX 0 = 1 := by
  ext b c; cases b <;> cases c <;> simp

/-- `R_y(0) = 1`. -/
@[simp] theorem rotY_zero : rotY 0 = 1 := by
  ext b c; cases b <;> cases c <;> simp

/-- `R_z(0) = 1`. -/
@[simp] theorem rotZ_zero : rotZ 0 = 1 := by
  ext b c; cases b <;> cases c <;> simp

/-- Lift a single-qubit unitary matrix indexed by `Bool` to a `Cslib.Quantum.Gate 1`. -/
noncomputable def gateOfBoolUnitary (U : Matrix.unitaryGroup Bool ℂ) : Gate 1 :=
  ⟨(U : Matrix Bool Bool ℂ).submatrix (Equiv.funUnique (Fin 1) Bool)
      (Equiv.funUnique (Fin 1) Bool),
    by
      rw [Matrix.mem_unitaryGroup_iff]
      have hU := Matrix.mem_unitaryGroup_iff.mp U.2
      ext y x
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.submatrix_apply,
        Matrix.conjTranspose_apply, Matrix.one_apply, Equiv.funUnique_apply, Fin.default_eq_zero]
      have hsum : (∑ j : Fin 1 → Bool, (U : Matrix Bool Bool ℂ) (y 0) (j 0) *
          star ((U : Matrix Bool Bool ℂ) (x 0) (j 0))) =
          ∑ b : Bool, (U : Matrix Bool Bool ℂ) (y 0) b *
            star ((U : Matrix Bool Bool ℂ) (x 0) b) :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ (fun _ ↦ rfl)
      rw [hsum]
      have h := congrFun (congrFun hU (y 0)) (x 0)
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply] at h
      rw [h]
      have heq : (y = x) ↔ (y 0 = x 0) := by
        constructor
        · intro hyx; rw [hyx]
        · intro h0; ext i; fin_cases i; exact h0
      simp [heq]⟩

@[simp] theorem gateOfBoolUnitary_apply (U : Matrix.unitaryGroup Bool ℂ)
    (y x : Fin 1 → Bool) :
    (gateOfBoolUnitary U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      (U : Matrix Bool Bool ℂ) (y 0) (x 0) := by
  rfl

/-- Single-qubit `R_x(θ)` as a `Cslib.Quantum.Gate 1`. -/
noncomputable def rotXGate (θ : ℝ) : Gate 1 :=
  gateOfBoolUnitary ⟨rotX θ, rotX_mem_unitaryGroup θ⟩

/-- Single-qubit `R_y(θ)` as a `Cslib.Quantum.Gate 1`. -/
noncomputable def rotYGate (θ : ℝ) : Gate 1 :=
  gateOfBoolUnitary ⟨rotY θ, rotY_mem_unitaryGroup θ⟩

/-- Single-qubit `R_z(θ)` as a `Cslib.Quantum.Gate 1`. -/
noncomputable def rotZGate (θ : ℝ) : Gate 1 :=
  gateOfBoolUnitary ⟨rotZ θ, rotZ_mem_unitaryGroup θ⟩

@[simp] theorem rotXGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotXGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = rotX θ (y 0) (x 0) := by
  rfl

@[simp] theorem rotYGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotYGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = rotY θ (y 0) (x 0) := by
  rfl

@[simp] theorem rotZGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotZGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = rotZ θ (y 0) (x 0) := by
  rfl

/-! ### Wire embeddings, CNOT blocks (Figure 2), and parameterized circuit ansatz (Eq. (2)) -/

/-- Embedding of a single wire `j : Fin n`. -/
def wire1 {n : ℕ} (j : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩

@[simp] theorem wire1_apply {n : ℕ} (j : Fin n) (i : Fin 1) : wire1 j i = j := by
  rfl

/-- Embedding of an ordered pair of distinct wires `(j, k)` in `Fin n`. -/
def wire2 {n : ℕ} {j k : Fin n} (hjk : j ≠ k) : Fin 2 ↪ Fin n :=
  ⟨![j, k], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

@[simp] theorem wire2_zero {n : ℕ} {j k : Fin n} (hjk : j ≠ k) : wire2 hjk 0 = j := by
  rfl

@[simp] theorem wire2_one {n : ℕ} {j k : Fin n} (hjk : j ≠ k) : wire2 hjk 1 = k := by
  rfl

/-- A `CNOT` gate placed with control qubit `j` and target qubit `k` (`j ≠ k`, Figure 1). -/
noncomputable def cnotPlaced {n : ℕ} {j k : Fin n} (hjk : j ≠ k) : PlacedGate n :=
  ⟨2, Gate.cnot, wire2 hjk⟩

/-- Figure 1: `CNOT` on control `j` and target `k` maps `|x⟩` to `|x'⟩` where `x'_k = x_k ⊕ x_j`
and all other qubits are unchanged. -/
theorem cnotPlaced_eval_ket {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (x : Fin n → Bool) :
    (cnotPlaced hjk).eval (ket x) = ket (Function.update x k (xor (x k) (x j))) := by
  ext y
  dsimp only [cnotPlaced]
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
  simp only [Gate.cnot_apply]
  have hiff :
      ((∀ m, (¬∃ i : Fin 2, wire2 hjk i = m) → y m = x m) ∧
        y ∘ wire2 hjk = Function.update (x ∘ wire2 hjk) 1
          (xor ((x ∘ wire2 hjk) 1) ((x ∘ wire2 hjk) 0))) ↔
        y = Function.update x k (xor (x k) (x j)) := by
    constructor
    · rintro ⟨h1, h2⟩
      ext m
      by_cases hmk : m = k
      · subst hmk
        have h := congrFun h2 1
        simpa [wire2_zero, wire2_one] using h
      · by_cases hmj : m = j
        · subst hmj
          have h := congrFun h2 0
          simp only [Function.comp_apply, wire2_zero,
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h
          rw [h, Function.update_of_ne hjk]
        · have hnot : ¬∃ i : Fin 2, wire2 hjk i = m := by
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hmj (wire2_zero hjk ▸ hi).symm
            · exact hmk (wire2_one hjk ▸ hi).symm
          rw [h1 m hnot, Function.update_of_ne hmk]
    · intro hy
      refine ⟨?_, ?_⟩
      · intro m hm
        have hmk : m ≠ k := fun h ↦ hm ⟨1, by rw [wire2_one, h]⟩
        rw [hy, Function.update_of_ne hmk]
      · ext i
        fin_cases i
        · simp [hy, wire2_zero, hjk]
        · simp [hy, wire2_zero, wire2_one]
  split_ifs with h1 h2 hy hy hy
  · rfl
  · exact absurd (hiff.mp ⟨h1, h2⟩) hy
  · exact absurd (hiff.mpr hy).2 h2
  · rfl
  · exact absurd (hiff.mpr hy).1 h1
  · rfl

/-- Figure 2: A `CNOT` block `CU_{jk}(θ₁, θ₂, θ₃, θ₄)` consisting of `CNOT_{j→k}` followed by
`R_y(θ₁)` and `R_z(θ₂)` on qubit `j` and `R_y(θ₃)` and `R_x(θ₄)` on qubit `k`. -/
noncomputable def cnotBlock {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (θ₁ θ₂ θ₃ θ₄ : ℝ) : Circuit n :=
  [ cnotPlaced hjk,
    ⟨1, rotYGate θ₁, wire1 j⟩,
    ⟨1, rotZGate θ₂, wire1 j⟩,
    ⟨1, rotYGate θ₃, wire1 k⟩,
    ⟨1, rotXGate θ₄, wire1 k⟩ ]

/-- Initial single-qubit layer applying `R_z(θ_{j,2})`, `R_y(θ_{j,1})`, `R_z(θ_{j,0})` to each
qubit `j` (Equation (2): `[R_z(θ_{3j-2}) R_y(θ_{3j-1}) R_z(θ_{3j})]`). Note that `Circuit.matrix`
applies gates left-to-right, so the right-most matrix factor `R_z(θ_{j,2})` is listed first. -/
noncomputable def initRotationLayer (n : ℕ) (θ : Fin n → Fin 3 → ℝ) : Circuit n :=
  (List.finRange n).flatMap fun j ↦
    [ ⟨1, rotZGate (θ j 2), wire1 j⟩,
      ⟨1, rotYGate (θ j 1), wire1 j⟩,
      ⟨1, rotZGate (θ j 0), wire1 j⟩ ]

/-- Equation (2): Full parameterized quantum circuit `V_ct(θ)` built from the initial single-qubit
rotation layer followed by `L` parameterized CNOT blocks specified by connectivity `ct`. -/
noncomputable def paramCircuit {n L : ℕ}
    (ct : Fin L → { p : Fin n × Fin n // p.1 ≠ p.2 })
    (θInit : Fin n → Fin 3 → ℝ)
    (θBlock : Fin L → Fin 4 → ℝ) : Circuit n :=
  initRotationLayer n θInit ++
    (List.finRange L).flatMap fun l ↦
      cnotBlock (ct l).2 (θBlock l 0) (θBlock l 1) (θBlock l 2) (θBlock l 3)

/-! ### Computational-basis zero state and `n`-qubit bit-flip operators `X_j`, `X_S` -/

/-- The `n`-qubit all-zeros fiducial state `|0⟩^{⊗ n}`. -/
noncomputable def ketZero (n : ℕ) : Qubits n :=
  ket (fun _ : Fin n ↦ false)

@[simp] theorem ketZero_apply (n : ℕ) (x : Fin n → Bool) :
    (ketZero n).ofLp x = if x = (fun _ ↦ false) then 1 else 0 :=
  ket_apply _ _

@[simp] theorem norm_ketZero (n : ℕ) : ‖ketZero n‖ = 1 :=
  norm_ket _

/-- Bit-flip map on bit strings flipping all coordinates in `S : Finset (Fin n)`. -/
def flipBits {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : Fin n → Bool :=
  fun j ↦ if j ∈ S then !x j else x j

/-- Characteristic bit string of a subset `S : Finset (Fin n)`. -/
def indicatorBits {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun j ↦ decide (j ∈ S)

@[simp] theorem indicatorBits_apply {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    indicatorBits S j = decide (j ∈ S) := by
  rfl

@[simp] theorem indicatorBits_empty (n : ℕ) :
    indicatorBits (∅ : Finset (Fin n)) = fun _ ↦ false := by
  ext j; simp [indicatorBits_apply]

theorem flipBits_involutive {n : ℕ} (S : Finset (Fin n)) :
    Function.Involutive (flipBits S) := by
  intro x
  ext j
  simp only [flipBits]
  split_ifs <;> simp

theorem flipBits_zero {n : ℕ} (S : Finset (Fin n)) :
    flipBits S (fun _ ↦ false) = indicatorBits S := by
  ext j
  simp [flipBits, indicatorBits]

theorem flipBits_indicatorBits {n : ℕ} (S : Finset (Fin n)) :
    flipBits S (indicatorBits S) = fun _ ↦ false := by
  rw [← flipBits_zero, flipBits_involutive]

theorem flipBits_empty {n : ℕ} (x : Fin n → Bool) :
    flipBits (∅ : Finset (Fin n)) x = x := by
  ext j; simp [flipBits]

theorem flipBits_symmDiff {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    flipBits S (flipBits T x) = flipBits (symmDiff S T) x := by
  ext j
  simp only [flipBits, Finset.mem_symmDiff]
  by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> simp [hS, hT]

/-- The single-qubit bit-flip operator `X_j` acting on qubit `j` of an `n`-qubit register. -/
noncomputable def pauliXAt {n : ℕ} (j : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  place (wire1 j) Gate.not

/-- The multi-qubit bit-flip operator `X_S = ∏_{j ∈ S} X_j` flipping qubits in `S`. -/
noncomputable def pauliXSubset {n : ℕ} (S : Finset (Fin n)) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  Gate.ofInvolutive (flipBits S) (flipBits_involutive S)

theorem pauliXSubset_apply {n : ℕ} (S : Finset (Fin n)) (y x : Fin n → Bool) :
    (pauliXSubset S : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = flipBits S x then 1 else 0 := by
  exact Gate.ofPerm_apply _ y x

theorem pauliXAt_eq_pauliXSubset_singleton {n : ℕ} (j : Fin n) :
    pauliXAt j = pauliXSubset {j} := by
  apply Subtype.ext
  ext y x
  rw [pauliXAt, place_apply, pauliXSubset_apply, Gate.not_apply]
  have hiff :
      ((∀ m, (¬∃ i : Fin 1, wire1 j i = m) → y m = x m) ∧
        y ∘ wire1 j = fun _ ↦ !(x ∘ wire1 j) 0) ↔ y = flipBits {j} x := by
    constructor
    · rintro ⟨h1, h2⟩
      ext m
      by_cases hmj : m = j
      · subst hmj
        have h := congrFun h2 0
        simpa [flipBits, wire1_apply] using h
      · have hnot : ¬∃ i : Fin 1, wire1 j i = m := by
          rintro ⟨_, hi⟩; exact hmj (wire1_apply j _ ▸ hi).symm
        simpa [flipBits, hmj] using h1 m hnot
    · intro hy
      refine ⟨?_, ?_⟩
      · intro m hm
        have hmj : m ≠ j := fun h ↦ hm ⟨0, by rw [wire1_apply, h]⟩
        simpa [flipBits, hmj] using congrFun hy m
      · ext i
        fin_cases i
        simpa [flipBits, wire1_apply] using congrFun hy j
  split_ifs with h1 h2 hy hy hy
  · rfl
  · exact absurd (hiff.mp ⟨h1, h2⟩) hy
  · exact absurd (hiff.mpr hy).2 h2
  · rfl
  · exact absurd (hiff.mpr hy).1 h1
  · rfl

@[simp] theorem pauliXSubset_empty (n : ℕ) :
    pauliXSubset (∅ : Finset (Fin n)) = 1 := by
  apply Subtype.ext
  ext y x
  simp [pauliXSubset_apply, flipBits_empty, Matrix.one_apply]

theorem pauliXSubset_mul {n : ℕ} (S T : Finset (Fin n)) :
    pauliXSubset S * pauliXSubset T = pauliXSubset (symmDiff S T) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, pauliXSubset_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, flipBits_symmDiff]

@[simp] theorem pauliXSubset_mul_self {n : ℕ} (S : Finset (Fin n)) :
    pauliXSubset S * pauliXSubset S = 1 := by
  rw [pauliXSubset_mul, symmDiff_self, Finset.bot_eq_empty, pauliXSubset_empty]

@[simp] theorem pauliXSubset_conjTranspose {n : ℕ} (S : Finset (Fin n)) :
    (pauliXSubset S : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ = pauliXSubset S := by
  ext y x
  simp only [Matrix.conjTranspose_apply, pauliXSubset_apply]
  have h : (x = flipBits S y) ↔ (y = flipBits S x) := by
    constructor <;> intro heq <;> rw [heq, flipBits_involutive]
  split_ifs with hx hy hy
  · exact star_one ℂ
  · exact absurd (h.mp hx) hy
  · exact absurd (h.mpr hy) hx
  · exact star_zero ℂ

@[simp] theorem star_pauliXSubset {n : ℕ} (S : Finset (Fin n)) :
    star (pauliXSubset S) = pauliXSubset S := by
  apply Subtype.ext
  exact pauliXSubset_conjTranspose S

theorem pauliXSubset_commute {n : ℕ} (S T : Finset (Fin n)) :
    Commute (pauliXSubset S) (pauliXSubset T) := by
  change pauliXSubset S * pauliXSubset T = pauliXSubset T * pauliXSubset S
  rw [pauliXSubset_mul, pauliXSubset_mul, symmDiff_comm]

/-- For any duplicate-free list `l` of qubits, the ordered product `X_{l_1} ⋯ X_{l_k}` equals
`X_{l.toFinset}`. In particular, `X_S = X_{j_1} ⋯ X_{j_m}` for `j_1 < ⋯ < j_m` (Eq. (14)). -/
theorem pauliXSubset_eq_listProd {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) :
    pauliXSubset l.toFinset = (l.map pauliXAt).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ← ih hl.2, pauliXAt_eq_pauliXSubset_singleton,
      pauliXSubset_mul]
    congr 1
    ext x
    simp only [List.toFinset_cons, Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton,
      List.mem_toFinset]
    by_cases hxa : x = a
    · subst hxa; simp [hl.1]
    · simp [hxa]

/-- Action of `X_S` on a computational basis state `|x⟩`. -/
theorem unitaryEquiv_pauliXSubset_ket {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    unitaryEquiv (pauliXSubset S) (ket x) = ket (flipBits S x) := by
  ext y
  simp [unitaryEquiv_apply, mulVec, dotProduct, pauliXSubset_apply, ket_apply]

/-- Amplitude `⟨0| X_S |ψ⟩` equals `ψ(1_S)`. -/
theorem inner_ketZero_pauliXSubset {n : ℕ} (S : Finset (Fin n)) (ψ : Qubits n) :
    inner ℂ (ketZero n) (unitaryEquiv (pauliXSubset S) ψ) = ψ.ofLp (indicatorBits S) := by
  rw [PiLp.inner_apply]
  have h1 : ∀ y : Fin n → Bool,
      inner ℂ ((ketZero n).ofLp y) ((unitaryEquiv (pauliXSubset S) ψ).ofLp y) =
        if y = (fun _ ↦ false) then (unitaryEquiv (pauliXSubset S) ψ).ofLp (fun _ ↦ false)
        else 0 := by
    intro y
    rw [ketZero_apply]
    split_ifs with hy
    · subst hy; simp
    · simp
  simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [unitaryEquiv_apply, mulVec, dotProduct, pauliXSubset_apply]
  have h2 : ∀ z : Fin n → Bool,
      (if (fun _ : Fin n ↦ false) = flipBits S z then (1 : ℂ) else 0) * ψ.ofLp z =
        if z = indicatorBits S then ψ.ofLp (indicatorBits S) else 0 := by
    intro z
    have hiff : ((fun _ : Fin n ↦ false) = flipBits S z) ↔ z = indicatorBits S := by
      constructor
      · intro h
        have := congrArg (flipBits S) h
        rw [flipBits_zero, flipBits_involutive] at this
        exact this.symm
      · intro h
        rw [h, flipBits_indicatorBits]
    by_cases hA : (fun _ : Fin n ↦ false) = flipBits S z
    · simp [hA, hiff.mp hA]
    · have hB : z ≠ indicatorBits S := fun h ↦ hA (hiff.mpr h)
      simp [hA, hB]
  simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Amplitude `⟨0|ψ⟩` equals `ψ(0, …, 0)`. -/
theorem inner_ketZero_eq {n : ℕ} (ψ : Qubits n) :
    inner ℂ (ketZero n) ψ = ψ.ofLp (fun _ ↦ false) := by
  have h := inner_ketZero_pauliXSubset (∅ : Finset (Fin n)) ψ
  simpa [indicatorBits_empty] using h

/-- Hilbert-Schmidt orthogonality of the bit-flip operators `X_S`:
`Tr(X_S† X_T) = 2^n` if `S = T` and `0` otherwise. -/
theorem trace_pauliXSubset_mul {n : ℕ} (S T : Finset (Fin n)) :
    ((pauliXSubset S : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
      (pauliXSubset T : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).trace =
      if S = T then (2 ^ n : ℂ) else 0 := by
  rw [pauliXSubset_conjTranspose, ← Submonoid.coe_mul, pauliXSubset_mul]
  simp only [Matrix.trace, Matrix.diag, pauliXSubset_apply]
  by_cases hST : S = T
  · subst hST
    simp only [symmDiff_self, Finset.bot_eq_empty, flipBits_empty, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · have hne : ∀ x : Fin n → Bool, x ≠ flipBits (symmDiff S T) x := by
      intro x hx
      have hne_set : symmDiff S T ≠ ∅ := by
        intro hemp
        exact hST (symmDiff_eq_bot.mp hemp)
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne_set
      have hxj := congrFun hx j
      simp only [flipBits, hj, ↓reduceIte] at hxj
      cases h : x j <;> simp [h] at hxj
    simp [hST, hne]

/-! ### Product `R_x` ansatz (Section 3, Equation (15)) -/

/-- Equation (15): Product circuit `V(θ) = ⊗_{j=1}^n exp(-i θ_j σ_x / 2)`. -/
noncomputable def productRxCircuit {n : ℕ} (θ : Fin n → ℝ) : Circuit n :=
  (List.finRange n).map fun j ↦ ⟨1, rotXGate (θ j), wire1 j⟩

/-- The unitary matrix of the product `R_x` ansatz `V(θ) = ⊗_{j=1}^n R_x(θ_j)` (Eq. (15)). -/
noncomputable def productRxUnitary {n : ℕ} (θ : Fin n → ℝ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  (productRxCircuit θ).matrix

private theorem productRxList_apply {n : ℕ} (θ : Fin n → ℝ) :
    ∀ (l : List (Fin n)) (_ : l.Nodup) (y x : Fin n → Bool),
      ((Circuit.matrix (l.map fun j ↦ (⟨1, rotXGate (θ j), wire1 j⟩ : PlacedGate n)) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x) =
        if ∀ j, j ∉ l → y j = x j then ∏ j ∈ l.toFinset, rotX (θ j) (y j) (x j) else 0
  | [], _, y, x => by
    simp only [List.map_nil, Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply,
      List.not_mem_nil, not_false_eq_true, forall_const, List.toFinset_nil, Finset.prod_empty]
    have hiff : (y = x) ↔ ∀ j, y j = x j := funext_iff
    simp [hiff]
  | a :: l, hnd, y, x => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hal, hl⟩
    simp only [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
    have ih := productRxList_apply θ l hl
    have hg : ∀ z : Fin n → Bool,
        ((⟨1, rotXGate (θ a), wire1 a⟩ : PlacedGate n).matrix :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z x =
          if ∀ j, j ≠ a → z j = x j then rotX (θ a) (z a) (x a) else 0 := by
      intro z
      rw [PlacedGate.matrix_apply]
      have hcond : (∀ j, (¬∃ i : Fin 1, wire1 a i = j) → z j = x j) ↔
          ∀ j, j ≠ a → z j = x j := by
        constructor
        · intro h j hja; exact h j (by rintro ⟨_, hi⟩; exact hja (wire1_apply a _ ▸ hi).symm)
        · intro h j hj; exact h j (fun hja ↦ hj ⟨0, by rw [wire1_apply, hja]⟩)
      rw [if_congr hcond rfl rfl]
      simp [rotXGate_apply, wire1_apply]
    simp_rw [ih, hg]
    let z0 : Fin n → Bool := Function.update x a (y a)
    have hz0_self : z0 a = y a := Function.update_self a (y a) x
    have hz0_ne : ∀ j, j ≠ a → z0 j = x j := fun j hj ↦ Function.update_of_ne hj (y a) x
    have hterm : ∀ z : Fin n → Bool,
        (if ∀ j, j ∉ l → y j = z j then ∏ j ∈ l.toFinset, rotX (θ j) (y j) (z j) else 0) *
          (if ∀ j, j ≠ a → z j = x j then rotX (θ a) (z a) (x a) else 0) =
          if z = z0 then
            if ∀ j, j ∉ a :: l → y j = x j then
              (∏ j ∈ l.toFinset, rotX (θ j) (y j) (x j)) * rotX (θ a) (y a) (x a)
            else 0
          else 0 := by
      intro z
      by_cases hz : z = z0
      · subst hz
        have hcond1 : (∀ j, j ∉ l → y j = z0 j) ↔ (∀ j, j ∉ a :: l → y j = x j) := by
          constructor
          · intro h j hj
            rw [List.mem_cons, not_or] at hj
            rw [h j hj.2, hz0_ne j hj.1]
          · intro h j hj
            by_cases hja : j = a
            · subst hja; exact hz0_self.symm
            · rw [hz0_ne j hja]
              exact h j (by simp [hja, hj])
        have hprod : ∏ j ∈ l.toFinset, rotX (θ j) (y j) (z0 j) =
            ∏ j ∈ l.toFinset, rotX (θ j) (y j) (x j) := by
          apply Finset.prod_congr rfl
          intro j hj
          have hja : j ≠ a := fun h ↦ hal (h ▸ List.mem_toFinset.mp hj)
          rw [hz0_ne j hja]
        simp only [↓reduceIte, hcond1, hprod, hz0_self]
        split_ifs <;> simp
      · simp only [hz, ↓reduceIte]
        split_ifs with h1 h2
        · exfalso
          apply hz
          ext j
          by_cases hja : j = a
          · rw [hja, hz0_self]
            exact (h1 a hal).symm
          · rw [h2 j hja, hz0_ne j hja]
        · simp
        · simp
        · simp
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [List.toFinset_cons, Finset.prod_insert (by simp [hal])]
    split_ifs <;> ring

/-- Exact tensor-product matrix entry formula for the product `R_x` ansatz `V(θ)` (Eq. (15)). -/
theorem productRxUnitary_apply {n : ℕ} (θ : Fin n → ℝ) (y x : Fin n → Bool) :
    (productRxUnitary θ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      ∏ j : Fin n, rotX (θ j) (y j) (x j) := by
  have h := productRxList_apply θ (List.finRange n) (List.nodup_finRange n) y x
  have hall : ∀ j : Fin n, j ∉ List.finRange n → y j = x j := fun j hj ↦
    absurd (List.mem_finRange j) hj
  have hto : (List.finRange n).toFinset = Finset.univ := by
    ext j; simp
  simpa [productRxUnitary, productRxCircuit, hall, hto] using h

/-- Exact matrix entry formula for `V(θ)†` of the product `R_x` ansatz. -/
theorem star_productRxUnitary_apply {n : ℕ} (θ : Fin n → ℝ) (y x : Fin n → Bool) :
    (star (productRxUnitary θ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      ∏ j : Fin n, rotX (-θ j) (y j) (x j) := by
  change ((productRxUnitary θ : Matrix _ _ ℂ)ᴴ) y x = _
  rw [Matrix.conjTranspose_apply, productRxUnitary_apply, star_prod]
  apply Finset.prod_congr rfl
  intro j _
  have h := congrFun (congrFun (rotX_conjTranspose (θ j)) (y j)) (x j)
  simpa [Matrix.conjTranspose_apply] using h

/-- Exact squared bit-flip amplitude `|⟨0| X_S V(θ)† |0⟩|²` for the product `R_x` ansatz
`V(θ) = ⊗_j exp(-i θ_j σ_x / 2)` (Eqs. (15)–(16)). -/
theorem norm_sq_bitFlip_productRx {n : ℕ} (θ : Fin n → ℝ) (S : Finset (Fin n)) :
    ‖inner ℂ (ketZero n)
        (unitaryEquiv (pauliXSubset S * star (productRxUnitary θ)) (ketZero n))‖ ^ 2 =
      (∏ j ∈ S, Real.sin (θ j / 2) ^ 2) * (∏ j ∈ Sᶜ, Real.cos (θ j / 2) ^ 2) := by
  rw [unitaryEquiv_mul, inner_ketZero_pauliXSubset]
  have hamp : (unitaryEquiv (star (productRxUnitary θ)) (ketZero n)).ofLp (indicatorBits S) =
      ∏ j : Fin n, rotX (-θ j) (indicatorBits S j) false := by
    simp only [unitaryEquiv_apply, mulVec, dotProduct, ketZero_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact star_productRxUnitary_apply θ (indicatorBits S) (fun _ ↦ false)
  rw [hamp, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_prod_compl S]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    simp only [indicatorBits, hj, decide_true, rotX_apply, Bool.true_eq_false, ↓reduceIte,
      neg_div, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · apply Finset.prod_congr rfl
    intro j hj
    have hj' : j ∉ S := Finset.mem_compl.mp hj
    simp only [indicatorBits, hj', decide_false, rotX_apply, ↓reduceIte, neg_div, Real.cos_neg,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]

end Papers.arxiv_2210_09191
