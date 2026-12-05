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
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Papers.arxiv_2206_11221.Defs

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quantum Oracle, Phase Kickback, Diffuser `R`, and Circuit Primitives (Section 2.3)

This module defines the quantum circuit building blocks for Xu, Zhang, and Li (`arXiv:2206.11221`,
Section 2.3):

* Register wire embeddings, tensor product states `tensorState`, and sub-register circuit
  evaluation lemmas on `Cslib.Quantum.Circuit`.
* The coherent bit-flip oracle `bitFlipOracle` (Eq. `\eqref{qxy}`) built directly from
  `Cslib.Quantum.xorQuery`, the diagonal phase oracle `phaseOracleGate` (Eqs. `\eqref{qxOs}`,
  `\eqref{OsMatrix}`), the ancilla state `|−⟩` (`minusKet`), and the phase-kickback identity
  `bitFlipOracle_phase_kickback`.
* The 2-qubit unitary operator `diffuserR` (Eq. `\eqref{Rmatrix}`) and its basis extraction
  property `diffuserR_transform` (Eqs. `\eqref{Rtransform}`–`\eqref{alphak}`).
* Pauli-`X` register update circuits `xorMaskCircuit` and `qUpdateCircuit` (`Q_i`).
* Secret-independent quantum oracle programs (`OracleCircuitStep`, `OracleProgram`) enforcing
  that only explicit `.query` slots depend on the secret string `s`.

## Main definitions

* `Papers.arxiv_2206_11221.bitFlipOracle`: coherent bit-flip oracle `O_s` (Eq. `\eqref{qxy}`).
* `Papers.arxiv_2206_11221.phaseOracleGate`: diagonal phase oracle `O_s` (Eq. `\eqref{OsMatrix}`).
* `Papers.arxiv_2206_11221.diffuserR`: 4×4 unitary operator `R` (Eq. `\eqref{Rmatrix}`).
* `Papers.arxiv_2206_11221.qUpdateCircuit`: Pauli-`X` circuit `Q_i`.
* `Papers.arxiv_2206_11221.OracleProgram`: secret-independent quantum query circuit.

## Main results

* `Papers.arxiv_2206_11221.bitFlipOracle_phase_kickback`: phase kickback on `|ψ⟩ ⊗ |−⟩`.
* `Papers.arxiv_2206_11221.diffuserR_transform`: Eq. `\eqref{Rtransform}`.
* `Papers.arxiv_2206_11221.eval_qUpdateCircuit_ket`: `Q_i |q^(i-1)⟩ = |q^(i)⟩`.
-/

public section

namespace Papers.arxiv_2206_11221

open Cslib Cslib.Quantum Finset Matrix

/-! ### Wire embeddings and tensor product of qubit registers -/

/-- Embedding a single wire `w : Fin m` as `Fin 1 ↪ Fin m`. -/
def wire1 {m : ℕ} (w : Fin m) : Fin 1 ↪ Fin m :=
  ⟨fun _ ↦ w, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Evaluation of `wire1 w`. -/
@[simp] theorem wire1_apply {m : ℕ} (w : Fin m) (i : Fin 1) : wire1 w i = w := by
  rfl

/-- Embedding two distinct wires `w₀ ≠ w₁` as `Fin 2 ↪ Fin m`. -/
def wire2 {m : ℕ} {w₀ w₁ : Fin m} (hne : w₀ ≠ w₁) : Fin 2 ↪ Fin m :=
  ⟨fun i ↦ if i = 0 then w₀ else w₁, by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h hne
    · exact absurd h.symm hne
    · rfl⟩

/-- Evaluation of `wire2` at `0`. -/
@[simp] theorem wire2_zero {m : ℕ} {w₀ w₁ : Fin m} (hne : w₀ ≠ w₁) : wire2 hne 0 = w₀ := by
  rfl

/-- Evaluation of `wire2` at `1`. -/
@[simp] theorem wire2_one {m : ℕ} {w₀ w₁ : Fin m} (hne : w₀ ≠ w₁) : wire2 hne 1 = w₁ := by
  rfl

/-- Embedding the first `a` wires into an `(a + b)`-qubit register. -/
def castAddEmb (a b : ℕ) : Fin a ↪ Fin (a + b) :=
  ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩

/-- Evaluation of `castAddEmb`. -/
@[simp] theorem castAddEmb_apply (a b : ℕ) (i : Fin a) :
    castAddEmb a b i = Fin.castAdd b i := by
  rfl

/-- Embedding the last `b` wires into an `(a + b)`-qubit register. -/
def natAddEmb (a b : ℕ) : Fin b ↪ Fin (a + b) :=
  ⟨Fin.natAdd a, Fin.natAdd_injective b a⟩

/-- Evaluation of `natAddEmb`. -/
@[simp] theorem natAddEmb_apply (a b : ℕ) (i : Fin b) :
    natAddEmb a b i = Fin.natAdd a i := by
  rfl

/-- Tensor product of an `m`-qubit state `ψ` and a `k`-qubit state `φ` as an `(m + k)`-qubit state
using `BitString.fstBits` and `BitString.sndBits`. -/
noncomputable def tensorState {m k : ℕ} (ψ : Qubits m) (φ : Qubits k) : Qubits (m + k) :=
  WithLp.toLp 2 fun z ↦ ψ.ofLp (BitString.fstBits z) * φ.ofLp (BitString.sndBits z)

/-- Amplitude of a tensor product state at an arbitrary basis string `z`. -/
theorem tensorState_apply {m k : ℕ} (ψ : Qubits m) (φ : Qubits k) (z : BitString (m + k)) :
    (tensorState ψ φ).ofLp z = ψ.ofLp (BitString.fstBits z) * φ.ofLp (BitString.sndBits z) := by
  rfl

/-- Amplitude of a tensor product state at an appended basis string `Fin.append x y`. -/
@[simp] theorem tensorState_apply_append {m k : ℕ} (ψ : Qubits m) (φ : Qubits k)
    (x : BitString m) (y : BitString k) :
    (tensorState ψ φ).ofLp (Fin.append x y) = ψ.ofLp x * φ.ofLp y := by
  simp only [tensorState_apply, BitString.fstBits_append, BitString.sndBits_append]

/-- Tensor product of computational basis kets is the ket of the appended bit string. -/
@[simp] theorem tensorState_ket {m k : ℕ} (x : BitString m) (y : BitString k) :
    tensorState (ket x) (ket y) = ket (Fin.append x y) := by
  ext z
  rw [tensorState_apply, ket_apply, ket_apply, ket_apply]
  have hiff : z = Fin.append x y ↔ BitString.fstBits z = x ∧ BitString.sndBits z = y := by
    constructor
    · rintro rfl
      exact ⟨BitString.fstBits_append x y, BitString.sndBits_append x y⟩
    · rintro ⟨h1, h2⟩
      rw [← BitString.append_fstBits_sndBits z, h1, h2]
  by_cases h1 : BitString.fstBits z = x <;> by_cases h2 : BitString.sndBits z = y <;>
    simp [hiff, h1, h2]

/-- Left additivity of `tensorState`. -/
theorem tensorState_add_left {m k : ℕ} (ψ₁ ψ₂ : Qubits m) (φ : Qubits k) :
    tensorState (ψ₁ + ψ₂) φ = tensorState ψ₁ φ + tensorState ψ₂ φ := by
  ext z
  simp [tensorState_apply, add_mul]

/-- Left scalar linearity of `tensorState`. -/
theorem tensorState_smul_left {m k : ℕ} (c : ℂ) (ψ : Qubits m) (φ : Qubits k) :
    tensorState (c • ψ) φ = c • tensorState ψ φ := by
  ext z
  simp [tensorState_apply, mul_assoc]

/-- Left finite-sum linearity of `tensorState`. -/
theorem tensorState_sum_left {α : Type*} {m k : ℕ} (S : Finset α) (f : α → Qubits m)
    (φ : Qubits k) :
    tensorState (∑ a ∈ S, f a) φ = ∑ a ∈ S, tensorState (f a) φ := by
  ext z
  simp [tensorState_apply, Finset.sum_mul]

/-- Right subtraction linearity of `tensorState`. -/
theorem tensorState_sub_right {m k : ℕ} (ψ : Qubits m) (φ₁ φ₂ : Qubits k) :
    tensorState ψ (φ₁ - φ₂) = tensorState ψ φ₁ - tensorState ψ φ₂ := by
  ext z
  simp [tensorState_apply, mul_sub]

/-- Right scalar linearity of `tensorState`. -/
theorem tensorState_smul_right {m k : ℕ} (c : ℂ) (ψ : Qubits m) (φ : Qubits k) :
    tensorState ψ (c • φ) = c • tensorState ψ φ := by
  ext z
  simp [tensorState_apply]
  ring

/-- Action of a placed gate mapped onto the first `m` wires of an `(m + k)`-qubit register on a
tensor product state `tensorState ψ φ`. -/
theorem eval_placedGate_mapWires_castAdd {m k : ℕ} (g : PlacedGate m)
    (ψ : Qubits m) (φ : Qubits k) :
    (g.mapWires (castAddEmb m k)).eval (tensorState ψ φ) = tensorState (g.eval ψ) φ := by
  ext z
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, tensorState_apply]
  have hsum :
      ∑ w : BitString (m + k),
        ((g.mapWires (castAddEmb m k)).matrix : Matrix _ _ ℂ) z w *
          (ψ.ofLp (BitString.fstBits w) * φ.ofLp (BitString.sndBits w)) =
      ∑ x : BitString m,
        (g.matrix : Matrix _ _ ℂ) (BitString.fstBits z) x *
          (ψ.ofLp x * φ.ofLp (BitString.sndBits z)) := by
    rw [← (Fin.appendEquiv m k).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single (BitString.sndBits z)]
    · have happ : (Fin.appendEquiv m k) (x, BitString.sndBits z) =
          Fin.append x (BitString.sndBits z) := rfl
      rw [happ]
      have hagree : AgreeOff (castAddEmb m k) z (Fin.append x (BitString.sndBits z)) := by
        intro j hj
        by_cases hjm : j.val < m
        · exfalso
          exact hj ⟨j.val, hjm⟩ (Fin.ext rfl)
        · let j' : Fin k := ⟨j.val - m, by omega⟩
          have hj_eq : j = Fin.natAdd m j' := Fin.ext (by simp [j']; omega)
          rw [hj_eq, Fin.append_right]
          rfl
      have hcomp_z : z ∘ castAddEmb m k = BitString.fstBits z := rfl
      have hcomp_x : Fin.append x (BitString.sndBits z) ∘ castAddEmb m k = x := by
        funext i
        exact Fin.append_left x (BitString.sndBits z) i
      simp only [PlacedGate.matrix_mapWires, hagree, ↓reduceIte, hcomp_z, hcomp_x,
        BitString.fstBits_append, BitString.sndBits_append]
    · intro y _ hy
      have happ : (Fin.appendEquiv m k) (x, y) = Fin.append x y := rfl
      rw [happ]
      have hnot : ¬ AgreeOff (castAddEmb m k) z (Fin.append x y) := by
        intro hagree
        apply hy
        funext j
        have hne : ∀ i : Fin m, castAddEmb m k i ≠ Fin.natAdd m j := by
          intro i heq
          have hv := congrArg Fin.val heq
          simp only [castAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hv
          omega
        have h := hagree (Fin.natAdd m j) hne
        rw [Fin.append_right] at h
        exact h.symm
      simp only [PlacedGate.matrix_mapWires, hnot, ↓reduceIte, zero_mul]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  rw [hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Action of a circuit mapped onto the first `m` wires of an `(m + k)`-qubit register on a
tensor product state `tensorState ψ φ`. -/
theorem eval_circuit_mapWires_castAdd {m k : ℕ} (C : Circuit m)
    (ψ : Qubits m) (φ : Qubits k) :
    (C.mapWires (castAddEmb m k)).eval (tensorState ψ φ) = tensorState (C.eval ψ) φ := by
  induction C generalizing ψ with
  | nil =>
    simp [Circuit.mapWires, Circuit.eval_nil]
  | cons g C ih =>
    simp only [Circuit.mapWires, List.map_cons, Circuit.eval_cons]
    rw [eval_placedGate_mapWires_castAdd]
    exact ih (g.eval ψ)

/-- Action of a placed gate mapped onto the last `k` wires of an `(m + k)`-qubit register on a
tensor product state `tensorState ψ φ`. -/
theorem eval_placedGate_mapWires_natAdd {m k : ℕ} (g : PlacedGate k)
    (ψ : Qubits m) (φ : Qubits k) :
    (g.mapWires (natAddEmb m k)).eval (tensorState ψ φ) = tensorState ψ (g.eval φ) := by
  ext z
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, tensorState_apply]
  have hsum :
      ∑ w : BitString (m + k),
        ((g.mapWires (natAddEmb m k)).matrix : Matrix _ _ ℂ) z w *
          (ψ.ofLp (BitString.fstBits w) * φ.ofLp (BitString.sndBits w)) =
      ∑ y : BitString k,
        (g.matrix : Matrix _ _ ℂ) (BitString.sndBits z) y *
          (ψ.ofLp (BitString.fstBits z) * φ.ofLp y) := by
    rw [← (Fin.appendEquiv m k).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single (BitString.fstBits z)]
    · have happ : (Fin.appendEquiv m k) (BitString.fstBits z, y) =
          Fin.append (BitString.fstBits z) y := rfl
      rw [happ]
      have hagree : AgreeOff (natAddEmb m k) z (Fin.append (BitString.fstBits z) y) := by
        intro j hj
        by_cases hjm : j.val < m
        · let j' : Fin m := ⟨j.val, hjm⟩
          have hj_eq : j = Fin.castAdd k j' := Fin.ext rfl
          rw [hj_eq, Fin.append_left]
          rfl
        · exfalso
          exact hj ⟨j.val - m, by omega⟩ (Fin.ext (by simp [natAddEmb]; omega))
      have hcomp_z : z ∘ natAddEmb m k = BitString.sndBits z := rfl
      have hcomp_y : Fin.append (BitString.fstBits z) y ∘ natAddEmb m k = y := by
        funext i
        exact Fin.append_right (BitString.fstBits z) y i
      simp only [PlacedGate.matrix_mapWires, hagree, ↓reduceIte, hcomp_z, hcomp_y,
        BitString.fstBits_append, BitString.sndBits_append]
    · intro x _ hx
      have happ : (Fin.appendEquiv m k) (x, y) = Fin.append x y := rfl
      rw [happ]
      have hnot : ¬ AgreeOff (natAddEmb m k) z (Fin.append x y) := by
        intro hagree
        apply hx
        funext j
        have hne : ∀ i : Fin k, natAddEmb m k i ≠ Fin.castAdd k j := by
          intro i heq
          have hv := congrArg Fin.val heq
          simp only [natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hv
          omega
        have h := hagree (Fin.castAdd k j) hne
        rw [Fin.append_left] at h
        exact h.symm
      simp only [PlacedGate.matrix_mapWires, hnot, ↓reduceIte, zero_mul]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Action of a circuit mapped onto the last `k` wires of an `(m + k)`-qubit register on a
tensor product state `tensorState ψ φ`. -/
theorem eval_circuit_mapWires_natAdd {m k : ℕ} (C : Circuit k)
    (ψ : Qubits m) (φ : Qubits k) :
    (C.mapWires (natAddEmb m k)).eval (tensorState ψ φ) = tensorState ψ (C.eval φ) := by
  induction C generalizing φ with
  | nil =>
    simp [Circuit.mapWires, Circuit.eval_nil]
  | cons g C ih =>
    simp only [Circuit.mapWires, List.map_cons, Circuit.eval_cons]
    rw [eval_placedGate_mapWires_natAdd]
    exact ih (g.eval φ)

/-! ### Elementary placed-gate evaluation lemmas -/

/-- A placed gate with identity wire embedding `Function.Embedding.refl` has matrix equal to the
underlying gate. -/
theorem placedGate_matrix_refl {m : ℕ} (U : Gate m) :
    (PlacedGate.mk m U (Function.Embedding.refl _)).matrix = U := by
  apply Subtype.ext
  ext y x
  rw [PlacedGate.matrix_apply]
  dsimp only
  have hall : ∀ j : Fin m, (¬∃ i : Fin m, (Function.Embedding.refl _) i = j) → y j = x j :=
    fun j hj ↦ False.elim (hj ⟨j, rfl⟩)
  simp only [eq_true hall, ↓reduceIte]
  rfl

/-- Applying `Gate.not` on wire `w` to `|u⟩` flips bit `w`. -/
theorem eval_not_wire1_ket {t : ℕ} (w : Fin t) (u : BitString t) :
    (PlacedGate.mk 1 Gate.not (wire1 w)).eval (ket u) = ket (Function.update u w (!(u w))) := by
  ext z
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
  dsimp only
  have hiff :
      (∀ k : Fin t, (¬∃ i : Fin 1, wire1 w i = k) → z k = u k) ∧
        (z ∘ wire1 w = fun _ ↦ !(u w)) ↔ z = Function.update u w (!(u w)) := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext k
      by_cases hkw : k = w
      · subst hkw
        simpa only [Function.update_self, Function.comp_apply, wire1_apply] using congrFun hon 0
      · rw [Function.update_of_ne hkw]
        exact hoff k fun ⟨_, hi⟩ ↦ hkw hi.symm
    · rintro rfl
      refine ⟨fun k hk ↦ Function.update_of_ne (fun h ↦ hk ⟨0, h.symm⟩) _ _, ?_⟩
      funext i
      simp only [Function.comp_apply, wire1_apply, Function.update_self]
  by_cases hoff : ∀ k : Fin t, (¬∃ i : Fin 1, wire1 w i = k) → z k = u k
  · simp only [eq_true hoff, ↓reduceIte]
    rw [Gate.not_apply]
    simp only [Function.comp_apply, wire1_apply]
    have hcond : (z ∘ wire1 w = fun _ ↦ !(u w)) ↔ z = Function.update u w (!(u w)) :=
      ⟨fun hon ↦ hiff.mp ⟨hoff, hon⟩, fun h ↦ (hiff.mpr h).2⟩
    by_cases hon : z ∘ wire1 w = fun _ ↦ !(u w)
    · have hz := hcond.mp hon
      simp only [eq_true hon, eq_true hz, ↓reduceIte]
    · have hz : z ≠ Function.update u w (!(u w)) := fun h ↦ hon (hcond.mpr h)
      simp only [eq_false hon, eq_false hz, ↓reduceIte]
  · have hz : z ≠ Function.update u w (!(u w)) := fun h ↦ hoff (hiff.mpr h).1
    simp only [eq_false hoff, eq_false hz, ↓reduceIte]

/-- Applying `Gate.hadamard` on wire `w` to `|x⟩` when `x w = false` produces
`(1 / √2) (|x⟩ + |Function.update x w true⟩)`. -/
theorem eval_hadamard_wire1_ket {m : ℕ} (w : Fin m) (x : BitString m) (hx : x w = false) :
    (PlacedGate.mk 1 Gate.hadamard (wire1 w)).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket x + ket (Function.update x w true)) := by
  ext z
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, PiLp.smul_apply, PiLp.add_apply,
    ket_apply, ket_apply, smul_eq_mul]
  dsimp only
  by_cases hoff : ∀ j : Fin m, (¬∃ i : Fin 1, wire1 w i = j) → z j = x j
  · simp only [eq_true hoff, ↓reduceIte]
    rw [Gate.hadamard_apply]
    simp only [Function.comp_apply, wire1_apply, hx, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, one_mul]
    have hcases : z = x ∨ z = Function.update x w true := by
      cases hzw : z w
      · left
        funext j
        by_cases hj : j = w
        · subst hj; exact hzw.trans hx.symm
        · exact hoff j fun ⟨_, hi⟩ ↦ hj hi.symm
      · right
        funext j
        by_cases hj : j = w
        · subst hj; simp [hzw]
        · rw [Function.update_of_ne hj]
          exact hoff j fun ⟨_, hi⟩ ↦ hj hi.symm
    have hne : x ≠ Function.update x w true := by
      intro h
      have := congrFun h w
      simp [hx] at this
    rcases hcases with rfl | rfl
    · simp [hne]
    · simp [hne.symm]
  · have hzx : z ≠ x := by
      rintro rfl
      exact hoff fun _ _ ↦ rfl
    have hzu : z ≠ Function.update x w true := by
      rintro rfl
      exact hoff fun j hj ↦ Function.update_of_ne (fun h ↦ hj ⟨0, h.symm⟩) _ _
    simp only [eq_false hoff, eq_false hzx, eq_false hzu, ↓reduceIte, add_zero, mul_zero]

/-- Applying `Gate.cnot` with control wire `c` and target wire `tgt` (`c ≠ tgt`) to `|x⟩` XORs
bit `c` into bit `tgt`. -/
theorem eval_cnot_wire2_ket {m : ℕ} {c tgt : Fin m} (hne : c ≠ tgt) (x : BitString m) :
    (PlacedGate.mk 2 Gate.cnot (wire2 hne)).eval (ket x) =
      ket (Function.update x tgt (x tgt ^^ x c)) := by
  ext z
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
  dsimp only
  have hiff :
      (∀ k : Fin m, (¬∃ i : Fin 2, wire2 hne i = k) → z k = x k) ∧
        (z ∘ wire2 hne =
          Function.update (x ∘ wire2 hne) 1 ((x ∘ wire2 hne) 1 ^^ (x ∘ wire2 hne) 0)) ↔
      z = Function.update x tgt (x tgt ^^ x c) := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext k
      by_cases hkt : k = tgt
      · subst hkt
        have h1 := congrFun hon 1
        simpa only [Function.comp_apply, wire2_zero, wire2_one, Function.update_self] using h1
      · rw [Function.update_of_ne hkt]
        by_cases hkc : k = c
        · subst hkc
          have h0 := congrFun hon 0
          have h01 : (0 : Fin 2) ≠ 1 := by decide
          simpa only [Function.comp_apply, wire2_zero, Function.update_of_ne h01] using h0
        · exact hoff k fun ⟨i, hi⟩ ↦ by
            fin_cases i
            · exact hkc (by simpa [wire2_zero] using hi.symm)
            · exact hkt (by simpa [wire2_one] using hi.symm)
    · rintro rfl
      refine ⟨fun k hk ↦ Function.update_of_ne (fun h ↦ hk ⟨1, by simp [wire2_one, h]⟩) _ _, ?_⟩
      funext i
      fin_cases i
      · change Function.update x tgt (x tgt ^^ x c) (wire2 hne 0) =
            Function.update (x ∘ wire2 hne) 1 ((x ∘ wire2 hne) 1 ^^ (x ∘ wire2 hne) 0) 0
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        rw [wire2_zero, Function.update_of_ne hne, Function.update_of_ne h01]
        simp only [Function.comp_apply, wire2_zero]
      · change Function.update x tgt (x tgt ^^ x c) (wire2 hne 1) =
            Function.update (x ∘ wire2 hne) 1 ((x ∘ wire2 hne) 1 ^^ (x ∘ wire2 hne) 0) 1
        rw [wire2_one, Function.update_self, Function.update_self]
        simp only [Function.comp_apply, wire2_zero, wire2_one]
  by_cases hoff : ∀ k : Fin m, (¬∃ i : Fin 2, wire2 hne i = k) → z k = x k
  · simp only [eq_true hoff, ↓reduceIte, Gate.cnot_apply]
    have hcond :
        (z ∘ wire2 hne =
          Function.update (x ∘ wire2 hne) 1 ((x ∘ wire2 hne) 1 ^^ (x ∘ wire2 hne) 0)) ↔
        z = Function.update x tgt (x tgt ^^ x c) :=
      ⟨fun hon ↦ hiff.mp ⟨hoff, hon⟩, fun h ↦ (hiff.mpr h).2⟩
    by_cases hon : z ∘ wire2 hne =
        Function.update (x ∘ wire2 hne) 1 ((x ∘ wire2 hne) 1 ^^ (x ∘ wire2 hne) 0)
    · have hz := hcond.mp hon
      simp only [eq_true hon, eq_true hz, ↓reduceIte]
    · have hz : z ≠ Function.update x tgt (x tgt ^^ x c) := fun h ↦ hon (hcond.mpr h)
      simp only [eq_false hon, eq_false hz, ↓reduceIte]
  · have hz : z ≠ Function.update x tgt (x tgt ^^ x c) := fun h ↦ hoff (hiff.mpr h).1
    simp only [eq_false hoff, eq_false hz, ↓reduceIte]

/-! ### Quantum oracle `O_s` and phase kickback (Eqs. `\eqref{qxy}`, `\eqref{qxOs}`) -/

/-- The 1-bit oracle function on the `(n + t)`-qubit query register `(x, q)` returning `f_s(x, q)`
as a 1-bit string. -/
def oracleFun {n t : ℕ} (s : BitString n) (xq : BitString (n + t)) : BitString 1 :=
  fun _ ↦ lcpOracleNat s (BitString.fstBits xq) (bitDecode (BitString.sndBits xq))

/-- The coherent bit-flip quantum oracle `O_s` (Eq. `\eqref{qxy}`), acting on `((n + t) + 1)`
qubits as `|x, q⟩|y⟩ ↦ |x, q⟩|y ⊕ f_s(x, q)⟩`, defined directly via `Cslib.Quantum.xorQuery`. -/
noncomputable def bitFlipOracle {n t : ℕ} (s : BitString n) : PlacedGate ((n + t) + 1) :=
  Cslib.Quantum.xorQuery (oracleFun s) (Function.Embedding.refl _)

/-- Action of `bitFlipOracle s` on computational basis states (Eq. `\eqref{qxy}`). -/
theorem bitFlipOracle_eval_ket {n t : ℕ} (s : BitString n)
    (x : BitString n) (u : BitString t) (b : Bool) :
    (bitFlipOracle s).eval (ket (Fin.append (Fin.append x u) (fun _ : Fin 1 ↦ b))) =
      ket (Fin.append (Fin.append x u)
        (fun _ : Fin 1 ↦ b ^^ lcpOracleNat s x (bitDecode u))) := by
  unfold bitFlipOracle
  let A : Fin ((n + t) + 1) ↪ Fin ((n + t) + 1) := Function.Embedding.refl _
  let w0 : {j // ¬∃ i, A i = j} → Bool := fun j ↦ False.elim (j.2 ⟨j.1, rfl⟩)
  have hsymm : ∀ (xq : BitString (n + t)) (y : BitString 1),
      (queryRegisters A).symm (xq, y, w0) = Fin.append xq y := by
    intro xq y
    funext j
    by_cases hj : j.val < n + t
    · let i : Fin (n + t) := ⟨j.val, hj⟩
      have hj_eq : j = A (Fin.castAdd 1 i) := Fin.ext rfl
      rw [hj_eq, queryRegisters_symm_query]
      exact (Fin.append_left xq y i).symm
    · have hj_eq : j = A (Fin.natAdd (n + t) 0) := by
        apply Fin.ext
        simp only [A, Function.Embedding.refl_apply, Fin.val_natAdd, Fin.val_zero, add_zero]
        omega
      rw [hj_eq, queryRegisters_symm_response]
      exact (Fin.append_right xq y 0).symm
  rw [← hsymm (Fin.append x u) (fun _ ↦ b), xorQuery_eval_ket, hsymm]
  congr 1
  funext j
  by_cases hj : j.val < n + t
  · let i : Fin (n + t) := ⟨j.val, hj⟩
    have hj_eq : j = Fin.castAdd 1 i := Fin.ext rfl
    rw [hj_eq, Fin.append_left, Fin.append_left]
  · have hj_eq : j = Fin.natAdd (n + t) 0 := Fin.ext (by simp; omega)
    rw [hj_eq, Fin.append_right, Fin.append_right]
    simp only [Pi.add_apply, oracleFun, BitString.fstBits_append, BitString.sndBits_append]
    rfl

/-- Diagonal matrix representation of the phase-kickback oracle `O_s` (Eq. `\eqref{OsMatrix}`). -/
noncomputable def phaseOracleMatrix {n t : ℕ} (s : BitString n) :
    Matrix (BitString (n + t)) (BitString (n + t)) ℂ :=
  Matrix.diagonal fun z ↦
    if lcpOracleNat s (BitString.fstBits z) (bitDecode (BitString.sndBits z)) then (-1 : ℂ) else 1

/-- The diagonal phase oracle matrix is unitary. -/
theorem phaseOracleMatrix_mem_unitaryGroup {n t : ℕ} (s : BitString n) :
    phaseOracleMatrix (t := t) s ∈ unitaryGroup (BitString (n + t)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  simp only [phaseOracleMatrix, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single y]
  · by_cases hyx : y = x
    · subst hyx
      cases lcpOracleNat s (BitString.fstBits y) (bitDecode (BitString.sndBits y)) <;> simp
    · have hxy : x ≠ y := Ne.symm hyx
      simp [hyx, hxy]
  · intro k _ hky
    simp [hky.symm]
  · intro h
    exact absurd (Finset.mem_univ y) h

/-- The phase-kickback oracle `O_s` (Eq. `\eqref{qxOs}`) as an `(n + t)`-qubit quantum gate. -/
noncomputable def phaseOracleGate {n t : ℕ} (s : BitString n) : Gate (n + t) :=
  ⟨phaseOracleMatrix (t := t) s, phaseOracleMatrix_mem_unitaryGroup (t := t) s⟩

/-- Matrix entries of `phaseOracleGate s` (Eq. `\eqref{OsMatrix}`). -/
theorem phaseOracleGate_apply {n t : ℕ} (s : BitString n) (y x : BitString (n + t)) :
    (phaseOracleGate (t := t) s : Matrix _ _ ℂ) y x =
      if y = x then
        if lcpOracleNat s (BitString.fstBits x) (bitDecode (BitString.sndBits x)) then
          (-1 : ℂ)
        else 1
      else 0 := by
  unfold phaseOracleGate phaseOracleMatrix
  by_cases h : y = x
  · subst h
    simp
  · simp [h]

/-- Placed gate version of the phase oracle `O_s` acting on all `n + t` qubits. -/
noncomputable def phaseOraclePlaced {n t : ℕ} (s : BitString n) : PlacedGate (n + t) :=
  ⟨n + t, phaseOracleGate (t := t) s, Function.Embedding.refl _⟩

/-- Action of `phaseOraclePlaced s` on computational basis states (Eq. `\eqref{qxOs}`). -/
theorem phaseOraclePlaced_eval_ket {n t : ℕ} (s : BitString n)
    (x : BitString n) (u : BitString t) :
    (phaseOraclePlaced s).eval (ket (Fin.append x u)) =
      (if lcpOracleNat s x (bitDecode u) then (-1 : ℂ) else 1) • ket (Fin.append x u) := by
  ext z
  unfold phaseOraclePlaced
  rw [PlacedGate.eval_ket_apply, placedGate_matrix_refl, phaseOracleGate_apply,
    PiLp.smul_apply, smul_eq_mul, ket_apply, BitString.fstBits_append, BitString.sndBits_append]
  by_cases hz : z = Fin.append x u <;> simp [hz]

/-- The single-qubit oracle ancilla state `|−⟩ = (|0⟩ - |1⟩) / √2`. -/
noncomputable def minusKet : Qubits 1 :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (fun _ : Fin 1 ↦ false) - ket (fun _ : Fin 1 ↦ true))

/-- Amplitudes of `|−⟩`: `1 / √2` on `|0⟩` and `-1 / √2` on `|1⟩`. -/
theorem minusKet_apply (y : BitString 1) :
    minusKet.ofLp y = (if y 0 then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  unfold minusKet
  simp only [PiLp.smul_apply, PiLp.sub_apply, ket_apply, smul_eq_mul]
  have hy0 : y = (fun _ : Fin 1 ↦ false) ↔ y 0 = false := by
    constructor
    · intro h; simp [h]
    · intro h; funext i; fin_cases i; exact h
  have hy1 : y = (fun _ : Fin 1 ↦ true) ↔ y 0 = true := by
    constructor
    · intro h; simp [h]
    · intro h; funext i; fin_cases i; exact h
  cases h : y 0 <;> simp [hy0, hy1, h]

/-- Preparing `|−⟩` from `|0⟩` by applying Pauli-`X` followed by Hadamard `H`. -/
theorem minusKet_eq_hadamard_not :
    minusKet =
      Circuit.eval
        [⟨1, Gate.not, Function.Embedding.refl _⟩,
         ⟨1, Gate.hadamard, Function.Embedding.refl _⟩]
        (ket (fun _ : Fin 1 ↦ false)) := by
  ext y
  rw [minusKet_apply, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil]
  have hnot :
      (PlacedGate.mk 1 Gate.not (Function.Embedding.refl _)).eval
          (ket (fun _ : Fin 1 ↦ false)) = ket (fun _ : Fin 1 ↦ true) := by
    ext z
    rw [PlacedGate.eval_ket_apply, placedGate_matrix_refl, Gate.not_apply, ket_apply]
    simp
  rw [hnot, PlacedGate.eval_ket_apply, placedGate_matrix_refl, Gate.hadamard_apply]
  simp

/-- The state `|−⟩` has unit norm. -/
theorem norm_minusKet : ‖minusKet‖ = 1 := by
  rw [minusKet_eq_hadamard_not, Circuit.norm_eval, norm_ket]

/-- Resetting `|−⟩` back to `|0⟩` via `H` followed by `X`. -/
theorem eval_reset_minusKet :
    Circuit.eval
        [⟨1, Gate.hadamard, Function.Embedding.refl _⟩,
         ⟨1, Gate.not, Function.Embedding.refl _⟩]
        minusKet =
      ket (fun _ : Fin 1 ↦ false) := by
  rw [minusKet_eq_hadamard_not, ← Circuit.eval_append]
  have hnot2 : Gate.not * Gate.not = 1 := by
    apply Subtype.ext
    ext y x
    simp only [Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, Matrix.one_apply,
      Gate.not_apply]
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ !(x 0))]
    · have heq : (fun _ : Fin 1 ↦ x 0) = x := by
        funext i; fin_cases i; rfl
      simp [heq]
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hmat :
      Circuit.matrix
          ([⟨1, Gate.not, Function.Embedding.refl _⟩,
            ⟨1, Gate.hadamard, Function.Embedding.refl _⟩] ++
           [⟨1, Gate.hadamard, Function.Embedding.refl _⟩,
            ⟨1, Gate.not, Function.Embedding.refl _⟩]) = 1 := by
    simp only [List.cons_append, List.nil_append, Circuit.matrix_cons, Circuit.matrix_nil,
      one_mul, placedGate_matrix_refl]
    calc
      Gate.not * Gate.hadamard * Gate.hadamard * Gate.not
          = Gate.not * (Gate.hadamard * Gate.hadamard) * Gate.not := by simp [mul_assoc]
      _ = Gate.not * 1 * Gate.not := by rw [Gate.hadamard_mul_self]
      _ = 1 := by rw [mul_one, hnot2]
  rw [Circuit.eval, hmat, unitaryEquiv_one]

/-- **Phase kickback** (Eqs. 182–196 of `arXiv:2206.11221`): applying the bit-flip oracle
`bitFlipOracle s` to `|ψ⟩ ⊗ |−⟩` applies `phaseOraclePlaced s` to `|ψ⟩` while leaving the
ancilla qubit in `|−⟩`. -/
theorem bitFlipOracle_phase_kickback {n t : ℕ} (s : BitString n) (ψ : Qubits (n + t)) :
    (bitFlipOracle s).eval (tensorState ψ minusKet) =
      tensorState ((phaseOraclePlaced s).eval ψ) minusKet := by
  have hbasis : ∀ xq : BitString (n + t),
      (bitFlipOracle s).eval (tensorState (ket xq) minusKet) =
        tensorState ((phaseOraclePlaced s).eval (ket xq)) minusKet := by
    intro xq
    rw [← BitString.append_fstBits_sndBits xq]
    set x := BitString.fstBits xq
    set u := BitString.sndBits xq
    rw [phaseOraclePlaced_eval_ket, tensorState_smul_left]
    have hsplit :
        tensorState (ket (Fin.append x u)) minusKet =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (ket (Fin.append (Fin.append x u) (fun _ : Fin 1 ↦ false)) -
             ket (Fin.append (Fin.append x u) (fun _ : Fin 1 ↦ true))) := by
      rw [minusKet, tensorState_smul_right, tensorState_sub_right, tensorState_ket, tensorState_ket]
    rw [hsplit, map_smul, map_sub, bitFlipOracle_eval_ket, bitFlipOracle_eval_ket]
    cases hf : lcpOracleNat s x (bitDecode u)
    · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte, one_smul]
    · simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, ↓reduceIte, neg_smul, one_smul]
      rw [← smul_neg, neg_sub]
  rw [← sum_smul_ket ψ, tensorState_sum_left, map_sum, map_sum, tensorState_sum_left]
  refine Finset.sum_congr rfl fun xq _ ↦ ?_
  rw [tensorState_smul_left, map_smul, hbasis xq, map_smul, tensorState_smul_left]

/-! ### The 4×4 unitary operator `R` (Eq. `\eqref{Rmatrix}`, `\eqref{Rtransform}`) -/

/-- The 4×4 diffusion matrix `R` of Eq. `\eqref{Rmatrix}`: `-1/2` on the diagonal and `+1/2` off
the diagonal. -/
noncomputable def diffuserRMatrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  fun y x ↦ if y = x then (-1 / 2 : ℂ) else (1 / 2 : ℂ)

/-- `diffuserRMatrix` is Hermitian. -/
theorem diffuserRMatrix_star : star diffuserRMatrix = diffuserRMatrix := by
  ext y x
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, diffuserRMatrix]
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

/-- `diffuserRMatrix` is an involution (`R² = I`). -/
theorem diffuserRMatrix_mul_self : diffuserRMatrix * diffuserRMatrix = 1 := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.one_apply, diffuserRMatrix]
  have huniv :
      (Finset.univ : Finset (Fin 2 → Bool)) =
        {![false, false], ![false, true], ![true, false], ![true, true]} := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h0 : v 0 <;> cases h1 : v 1
    · left; funext i; fin_cases i <;> simp [h0, h1]
    · right; left; funext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; funext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; funext i; fin_cases i <;> simp [h0, h1]
  rw [huniv]
  have hy : y = ![false, false] ∨ y = ![false, true] ∨ y = ![true, false] ∨
      y = ![true, true] := by
    cases h0 : y 0 <;> cases h1 : y 1
    · left; funext i; fin_cases i <;> simp [h0, h1]
    · right; left; funext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; funext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; funext i; fin_cases i <;> simp [h0, h1]
  have hx : x = ![false, false] ∨ x = ![false, true] ∨ x = ![true, false] ∨
      x = ![true, true] := by
    cases h0 : x 0 <;> cases h1 : x 1
    · left; funext i; fin_cases i <;> simp [h0, h1]
    · right; left; funext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; funext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; funext i; fin_cases i <;> simp [h0, h1]
  rcases hy with rfl | rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl | rfl <;>
    simp <;> ring

/-- `diffuserRMatrix` is unitary. -/
theorem diffuserRMatrix_mem_unitaryGroup :
    diffuserRMatrix ∈ unitaryGroup (Fin 2 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, diffuserRMatrix_star]
  exact diffuserRMatrix_mul_self

/-- The 2-qubit unitary gate `R` of Eq. `\eqref{Rmatrix}`. -/
noncomputable def diffuserR : Gate 2 :=
  ⟨diffuserRMatrix, diffuserRMatrix_mem_unitaryGroup⟩

/-- Matrix entries of `diffuserR`. -/
theorem diffuserR_apply (y x : Fin 2 → Bool) :
    (diffuserR : Matrix _ _ ℂ) y x = if y = x then (-1 / 2 : ℂ) else (1 / 2 : ℂ) := by
  rfl

/-- `diffuserR` is self-inverse as a unitary gate. -/
theorem diffuserR_mul_self : diffuserR * diffuserR = 1 :=
  Subtype.ext diffuserRMatrix_mul_self

/-- **Action of `R`** (Eqs. `\eqref{Rtransform}`–`\eqref{alphak}`): for any 2-bit string `k₀`,
`R` maps `∑ k, α_k |k⟩` (where `α_k = -1/2` if `k = k₀` else `1/2`) to `|k₀⟩`. -/
theorem diffuserR_transform (k₀ : Fin 2 → Bool) :
    unitaryEquiv diffuserR
        (∑ k : Fin 2 → Bool, (if k = k₀ then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) • ket k) =
      ket k₀ := by
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply]
  have hcol : ∀ k : Fin 2 → Bool,
      (∑ j : Fin 2 → Bool, (if j = k₀ then (-1 / 2 : ℂ) else 1 / 2) • ket j).ofLp k =
        (diffuserR : Matrix _ _ ℂ) k k₀ := by
    intro k
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
    · rcases eq_or_ne k k₀ with rfl | hkk₀
      · simp [PiLp.smul_apply, ket_apply, diffuserR_apply]
      · simp [hkk₀, PiLp.smul_apply, ket_apply, diffuserR_apply]
    · intro j _ hjk
      rcases eq_or_ne j k₀ with rfl | hjk₀
      · simp [PiLp.smul_apply, ket_apply, Ne.symm hjk]
      · simp [hjk₀, PiLp.smul_apply, ket_apply, Ne.symm hjk]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have hmul :
      ∑ k : Fin 2 → Bool, (diffuserR : Matrix _ _ ℂ) y k * (diffuserR : Matrix _ _ ℂ) k k₀ =
        (diffuserRMatrix * diffuserRMatrix) y k₀ := rfl
  simp only [hcol]
  rw [hmul, diffuserRMatrix_mul_self, Matrix.one_apply]

/-! ### Query-register Pauli-`X` circuits `Q_i` -/

/-- The sequence of `q`-register thresholds in Lemma 1 (`q^(0) = 0`, `q^(i) = 2i - 1` for
`i ≥ 1`). -/
def qSeq (i : ℕ) : ℕ :=
  if i = 0 then 0 else 2 * i - 1

/-- `qSeq 0 = 0`. -/
@[simp] theorem qSeq_zero : qSeq 0 = 0 := by rfl

/-- For `i ≥ 1`, `qSeq i = 2 * i - 1`. -/
theorem qSeq_of_pos {i : ℕ} (hi : 1 ≤ i) : qSeq i = 2 * i - 1 := by
  unfold qSeq
  have hne : i ≠ 0 := by omega
  simp [hne]

/-- A circuit of Pauli-`X` (`Gate.not`) gates flipping every wire `j` where `mask j = true`. -/
noncomputable def xorMaskCircuit {t : ℕ} (mask : BitString t) : Circuit t :=
  (List.finRange t).filterMap fun j ↦
    if mask j then some ⟨1, Gate.not, wire1 j⟩ else none

private theorem eval_xorMaskList_ket {t : ℕ} (mask : BitString t) (l : List (Fin t))
    (hnd : l.Nodup) (u : BitString t) :
    Circuit.eval
        (l.filterMap fun j ↦ if mask j then some ⟨1, Gate.not, wire1 j⟩ else none) (ket u) =
      ket (fun k ↦ if k ∈ l then (u k ^^ mask k) else u k) := by
  induction l generalizing u with
  | nil =>
    simp [Circuit.eval_nil]
  | cons j l ih =>
    have hnd' := List.nodup_cons.mp hnd
    cases hm : mask j
    · simp only [List.filterMap_cons, hm, Bool.false_eq_true, ↓reduceIte]
      rw [ih hnd'.2 u]
      congr 1
      funext k
      by_cases hkj : k = j
      · subst hkj
        simp [hnd'.1, hm]
      · simp [hkj]
    · simp only [List.filterMap_cons, hm, ↓reduceIte, Circuit.eval_cons]
      rw [eval_not_wire1_ket, ih hnd'.2 (Function.update u j (!(u j)))]
      congr 1
      funext k
      by_cases hkj : k = j
      · subst hkj
        simp [hnd'.1, hm]
      · simp [hkj]

/-- Applying `xorMaskCircuit mask` to `|u⟩` XORs `mask` into `u`. -/
theorem eval_xorMaskCircuit_ket {t : ℕ} (mask u : BitString t) :
    (xorMaskCircuit mask).eval (ket u) = ket (u + mask) := by
  unfold xorMaskCircuit
  rw [eval_xorMaskList_ket mask (List.finRange t) (List.nodup_finRange t) u]
  congr 1
  funext k
  simp [List.mem_finRange]
  rfl

/-- Every gate in `xorMaskCircuit mask` is the single-qubit Pauli-`X` gate `Gate.not`. -/
theorem xorMaskCircuit_isOver_not {t : ℕ} (mask : BitString t) :
    Circuit.IsOver {⟨1, Gate.not⟩} (xorMaskCircuit mask) := by
  intro g hg
  unfold xorMaskCircuit at hg
  rw [List.mem_filterMap] at hg
  rcases hg with ⟨j, _, hj⟩
  cases h : mask j
  · simp only [h, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hj
  · simp only [h, ↓reduceIte, Option.some.injEq] at hj
    subst hj
    rfl

/-- The Pauli-`X` circuit `Q_i` transforming `|q^(i-1)⟩` to `|q^(i)⟩` (Section 2.3, Step 2 &
Section 2.4). -/
noncomputable def qUpdateCircuit (t i : ℕ) : Circuit t :=
  xorMaskCircuit (bitEncode t (qSeq (i - 1)) + bitEncode t (qSeq i))

/-- `Q_i` transforms `|q^(i-1)⟩` into `|q^(i)⟩`. -/
theorem eval_qUpdateCircuit_ket (t i : ℕ) :
    (qUpdateCircuit t i).eval (ket (bitEncode t (qSeq (i - 1)))) =
      ket (bitEncode t (qSeq i)) := by
  unfold qUpdateCircuit
  rw [eval_xorMaskCircuit_ket, BitString.add_cancel_left]

/-- `Q_i` uses only Pauli-`X` gates. -/
theorem qUpdateCircuit_isOver_not (t i : ℕ) :
    Circuit.IsOver {⟨1, Gate.not⟩} (qUpdateCircuit t i) :=
  xorMaskCircuit_isOver_not _

/-! ### Secret-independent quantum oracle programs (`bitFlipOracle` = `xorQuery`) -/

/-- A single step of a secret-independent quantum oracle circuit on `m` qubits: either a fixed
unitary gate `g` independent of the secret `s`, or a coherent oracle call `.query`. -/
inductive OracleCircuitStep (m : ℕ) where
  /-- A secret-independent placed unitary gate. -/
  | fixed (g : PlacedGate m) : OracleCircuitStep m
  /-- A single coherent query to the bit-flip oracle `O_s`. -/
  | query : OracleCircuitStep m

/-- A secret-independent quantum query circuit on `m` qubits. -/
abbrev OracleProgram (m : ℕ) := List (OracleCircuitStep m)

/-- The exact number of quantum oracle queries in an `OracleProgram`. -/
def OracleProgram.queryCount {m : ℕ} (P : OracleProgram m) : ℕ :=
  P.countP fun step ↦ match step with
    | .fixed _ => false
    | .query => true

/-- Query count of an empty program is `0`. -/
@[simp] theorem OracleProgram.queryCount_nil {m : ℕ} :
    OracleProgram.queryCount ([] : OracleProgram m) = 0 := by rfl

/-- Query count of a fixed gate followed by `P`. -/
@[simp] theorem OracleProgram.queryCount_cons_fixed {m : ℕ} (g : PlacedGate m)
    (P : OracleProgram m) :
    OracleProgram.queryCount (.fixed g :: P) = P.queryCount := by
  unfold OracleProgram.queryCount
  simp

/-- Query count of an oracle call followed by `P`. -/
@[simp] theorem OracleProgram.queryCount_cons_query {m : ℕ} (P : OracleProgram m) :
    OracleProgram.queryCount (.query :: P) = P.queryCount + 1 := by
  unfold OracleProgram.queryCount
  simp

/-- Query count is additive under concatenation. -/
@[simp] theorem OracleProgram.queryCount_append {m : ℕ} (P₁ P₂ : OracleProgram m) :
    (P₁ ++ P₂).queryCount = P₁.queryCount + P₂.queryCount := by
  unfold OracleProgram.queryCount
  exact List.countP_append

/-- Lifting a secret-independent circuit `C` into an `OracleProgram` (`0` queries). -/
def OracleProgram.ofCircuit {m : ℕ} (C : Circuit m) : OracleProgram m :=
  C.map OracleCircuitStep.fixed

/-- A lifted fixed circuit makes `0` oracle queries. -/
@[simp] theorem OracleProgram.queryCount_ofCircuit {m : ℕ} (C : Circuit m) :
    (OracleProgram.ofCircuit C).queryCount = 0 := by
  induction C with
  | nil => rfl
  | cons g C ih => simpa [OracleProgram.ofCircuit] using ih

/-- Instantiating an `OracleProgram ((n + t) + 1)` with the secret `s` replaces every `.query`
step by `bitFlipOracle s` (`Cslib.Quantum.xorQuery`) and leaves all `.fixed` gates unchanged. -/
noncomputable def OracleProgram.instantiate {n t : ℕ} (s : BitString n)
    (P : OracleProgram ((n + t) + 1)) : Circuit ((n + t) + 1) :=
  P.map fun step ↦ match step with
    | .fixed g => g
    | .query => bitFlipOracle s

/-- Instantiating the empty program yields the empty circuit. -/
@[simp] theorem OracleProgram.instantiate_nil {n t : ℕ} (s : BitString n) :
    OracleProgram.instantiate (t := t) s [] = [] := by rfl

/-- Instantiating a lifted fixed circuit recovers the circuit verbatim. -/
@[simp] theorem OracleProgram.instantiate_ofCircuit {n t : ℕ} (s : BitString n)
    (C : Circuit ((n + t) + 1)) :
    (OracleProgram.ofCircuit C).instantiate s = C := by
  induction C with
  | nil => rfl
  | cons g C ih => simpa [OracleProgram.ofCircuit, OracleProgram.instantiate] using ih

/-- Instantiation commutes with concatenation. -/
@[simp] theorem OracleProgram.instantiate_append {n t : ℕ} (s : BitString n)
    (P₁ P₂ : OracleProgram ((n + t) + 1)) :
    (P₁ ++ P₂).instantiate s = P₁.instantiate s ++ P₂.instantiate s :=
  List.map_append

/-- Instantiating a single `.query` step yields `[bitFlipOracle s]`. -/
@[simp] theorem OracleProgram.instantiate_singleton_query {n t : ℕ} (s : BitString n) :
    OracleProgram.instantiate (t := t) s [.query] = [bitFlipOracle s] := by
  rfl

end Papers.arxiv_2206_11221
