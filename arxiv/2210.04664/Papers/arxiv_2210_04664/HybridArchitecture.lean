module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxiang Guo, "Depth-First Grover Search
   Algorithm on Hybrid Quantum-Classical Computer", arXiv:2210.04664,
   https://arxiv.org/abs/2210.04664. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hybrid Quantum-Classical Components: INITIALIZER, ENCODER, and Modified ENCODER

This module formalizes the quantum-classical interface components from Section 2 and Section 3.2
of Haoxiang Guo, *Depth-First Grover Search Algorithm on Hybrid Quantum-Classical Computer*
(`arXiv:2210.04664`), using the `Cslib.Quantum` quantum circuit model
(`CslibFrontier.Computability.Circuit.Quantum.Basic`).

## Main definitions

* `Papers.arxiv_2210_04664.productState`: separable `n`-qubit tensor product state.
* `Papers.arxiv_2210_04664.initializerCircuit`: the 1-qubit `INITIALIZER` circuit `HX`
  (`main.tex:93`).
* `Papers.arxiv_2210_04664.classicalEncoderCircuit`: the `n`-qubit `ENCODER` copying classical
  bits `c : Fin n → Bool` via classically controlled `X` gates (Figure 1, `main.tex:94-109`).
* `Papers.arxiv_2210_04664.modifiedEncoderCircuit`: the modified `ENCODER` with classical bit
  register `c` and determination mask `d` (Figure 5, `main.tex:178-198`).
* `Papers.arxiv_2210_04664.prefixSuperposition`: the uniform superposition over strings matching
  a determined prefix (Equation (3), `main.tex:193`).

## Main results

* `Papers.arxiv_2210_04664.run_initializerCircuit_zero`: `INITIALIZER` maps `|0⟩` to `|−⟩`.
* `Papers.arxiv_2210_04664.run_classicalEncoderCircuit_zero`: `ENCODER` maps `|0⟩^{⊗n}` to
  `|c⟩`.
* `Papers.arxiv_2210_04664.run_modifiedEncoderCircuit_zero`: the modified `ENCODER` maps
  `|0⟩^{⊗n}` to the exact product state fixing determined bits `d i = true` to `c i` and placing
  undetermined bits `d i = false` into `|+⟩` (independent of `c i` on undetermined bits).
* `Papers.arxiv_2210_04664.run_modifiedEncoderCircuit_prefix`: Equation (3) specialization when
  the first `r` bits are determined (`main.tex:193`).
* `Papers.arxiv_2210_04664.modifiedEncoder_example_0110`: Equation (4) example with determined
  prefix `0110` (`main.tex:195-198`).
-/

public section

namespace Papers.arxiv_2210_04664

open Cslib.Quantum Finset

/-! ### Single-qubit placement and separable product states -/

/-- Embedding of the single-qubit wire `Fin 1` onto qubit `i` of an `n`-qubit register. -/
def wireEmb {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Place a 1-qubit gate `G` on qubit `i` of an `n`-qubit register. -/
noncomputable def singleGate {n : ℕ} (G : Gate 1) (i : Fin n) : PlacedGate n :=
  PlacedGate.mk 1 G (wireEmb i)

/-- The computational basis amplitude vector of single-qubit basis state `|b⟩`. -/
def bitAmp (b : Bool) : Bool → ℂ := fun a ↦ if a = b then 1 else 0

/-- The single-qubit plus state amplitude vector `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
noncomputable def plusAmp : Bool → ℂ := fun _ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- The single-qubit minus state amplitude vector `|−⟩ = (|0⟩ − |1⟩) / √2`. -/
noncomputable def minusAmp : Bool → ℂ :=
  fun a ↦ (if a then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- The separable `n`-qubit product state `⨂_{j : Fin n} |v_j⟩` in `Qubits n`. -/
noncomputable def productState {n : ℕ} (v : Fin n → Bool → ℂ) : Qubits n :=
  WithLp.toLp 2 fun x ↦ ∏ j : Fin n, v j (x j)

/-- Amplitude of `productState v` at computational basis string `x`. -/
theorem productState_apply {n : ℕ} (v : Fin n → Bool → ℂ) (x : Fin n → Bool) :
    (productState v).ofLp x = ∏ j : Fin n, v j (x j) := by
  unfold productState
  rfl

/-- The basis state `|x⟩` equals the product state of single-qubit amplitudes `bitAmp (x j)`. -/
theorem ket_eq_productState {n : ℕ} (x : Fin n → Bool) :
    ket x = productState (fun j ↦ bitAmp (x j)) := by
  ext y
  rw [ket_apply, productState_apply]
  by_cases hy : y = x
  · subst hy
    simp [bitAmp]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    have hne : ∃ j : Fin n, y j ≠ x j := by
      by_contra hall
      push Not at hall
      exact hy (funext hall)
    rcases hne with ⟨j, hj⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [bitAmp, hj])).symm

private lemma singleGate_matrix_apply {n : ℕ} (G : Gate 1) (i : Fin n) (y z : Fin n → Bool) :
    ((singleGate G i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y z =
      if ∀ j, j ≠ i → y j = z j then
        (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y i) (fun _ ↦ z i)
      else 0 := by
  unfold singleGate
  rw [PlacedGate.matrix_apply]
  have hiff : (∀ j, (¬ ∃ a : Fin 1, wireEmb i a = j) → y j = z j) ↔ (∀ j, j ≠ i → y j = z j) := by
    constructor
    · intro h j hj
      exact h j (fun ⟨_, ha⟩ ↦ hj ha.symm)
    · intro h j hj
      exact h j (fun hji ↦ hj ⟨0, hji.symm⟩)
  change (if ∀ j, (¬ ∃ a : Fin 1, wireEmb i a = j) → y j = z j then
      (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y i) (fun _ ↦ z i) else 0) = _
  rw [if_congr hiff rfl rfl]

/-- Applying a 1-qubit gate `G` on wire `i` to a separable product state updates only wire `i`. -/
theorem singleGate_eval_productState {n : ℕ} (G : Gate 1) (i : Fin n) (v : Fin n → Bool → ℂ) :
    (singleGate G i).eval (productState v) =
      productState (Function.update v i
        (fun b ↦ (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ false) *
            v i false +
          (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ true) *
            v i true)) := by
  ext y
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, productState_apply,
    singleGate_matrix_apply]
  have hsupp : ∀ z ∈ (univ : Finset (Fin n → Bool)),
      z ∉ ({Function.update y i false, Function.update y i true} : Finset (Fin n → Bool)) →
        (if ∀ j, j ≠ i → y j = z j then
            (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y i) (fun _ ↦ z i)
          else 0) * ∏ j : Fin n, v j (z j) = 0 := by
    intro z _ hz
    simp only [mem_insert, mem_singleton, not_or] at hz
    have hnot : ¬ ∀ j, j ≠ i → y j = z j := by
      intro hall
      cases hzi : z i with
      | false =>
        apply hz.1
        ext j
        by_cases hji : j = i
        · subst hji; simp [hzi]
        · rw [Function.update_of_ne hji]; exact (hall j hji).symm
      | true =>
        apply hz.2
        ext j
        by_cases hji : j = i
        · subst hji; simp [hzi]
        · rw [Function.update_of_ne hji]; exact (hall j hji).symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ
    ({Function.update y i false, Function.update y i true} : Finset (Fin n → Bool))) hsupp]
  have hne : Function.update y i false ≠ Function.update y i true := by
    intro heq
    have := congrFun heq i
    simp at this
  rw [Finset.sum_pair hne]
  have hcond_f : ∀ j, j ≠ i → y j = Function.update y i false j := fun j hj ↦ by
    rw [Function.update_of_ne hj]
  have hcond_t : ∀ j, j ≠ i → y j = Function.update y i true j := fun j hj ↦ by
    rw [Function.update_of_ne hj]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond_f h, ite_eq_left_iff.mpr fun h ↦ absurd hcond_t h,
    Function.update_self, Function.update_self]
  have hprod_f :
      (∏ j : Fin n, v j (Function.update y i false j)) =
        v i false * ∏ j ∈ univ.erase i, v j (y j) := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ i), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hprod_t :
      (∏ j : Fin n, v j (Function.update y i true j)) =
        v i true * ∏ j ∈ univ.erase i, v j (y j) := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ i), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hrhs :
      (∏ j : Fin n, Function.update v i
          (fun b ↦ (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ false) *
              v i false +
            (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ true) *
              v i true) j (y j)) =
        ((G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y i) (fun _ ↦ false) * v i false +
          (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y i) (fun _ ↦ true) * v i true) *
          ∏ j ∈ univ.erase i, v j (y j) := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ i), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod_f, hprod_t, hrhs]
  ring

private lemma gate_not_apply (b a : Bool) :
    (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ a) =
      if b = !a then 1 else 0 := by
  simp only [Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply]
  have hiff : ((fun _ : Fin 1 ↦ b) = (fun _ : Fin 1 ↦ !a)) ↔ b = !a :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
  exact if_congr hiff rfl rfl

/-- Action of a placed `NOT` (`X`) gate on wire `i` of a separable product state. -/
theorem singleGate_not_productState {n : ℕ} (i : Fin n) (v : Fin n → Bool → ℂ) :
    (singleGate Gate.not i).eval (productState v) =
      productState (Function.update v i (fun b ↦ v i (!b))) := by
  rw [singleGate_eval_productState]
  congr 1
  ext j b
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self, gate_not_apply]
    cases b <;> simp
  · simp [Function.update_of_ne hji]

/-- Action of a placed Hadamard (`H`) gate on wire `i` of a separable product state. -/
theorem singleGate_hadamard_productState {n : ℕ} (i : Fin n) (v : Fin n → Bool → ℂ) :
    (singleGate Gate.hadamard i).eval (productState v) =
      productState (Function.update v i
        (fun b ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (v i false + (if b then -1 else 1) * v i true))) := by
  rw [singleGate_eval_productState]
  congr 1
  ext j b
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self, Gate.hadamard_apply]
    cases b <;> simp <;> ring
  · simp [Function.update_of_ne hji]

private lemma inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-! ### Section 2: INITIALIZER (`HX|0⟩ = |−⟩`) and Classical ENCODER (Figure 1) -/

/-- The 1-qubit `INITIALIZER` circuit from Section 2 (`main.tex:93`): applies `X` then `H` to
prepare `|−⟩` for phase kickback. -/
noncomputable def initializerCircuit : Circuit 1 :=
  [singleGate Gate.not 0, singleGate Gate.hadamard 0]

/-- The 1-qubit minus state `|−⟩ = (|0⟩ − |1⟩) / √2` in `Qubits 1`. -/
noncomputable def ketMinus : Qubits 1 :=
  productState (fun _ ↦ minusAmp)

/-- **INITIALIZER specification** (`main.tex:93`): running `HX` on `|0⟩` produces `|−⟩`. -/
theorem run_initializerCircuit_zero :
    Circuit.run initializerCircuit (fun _ ↦ false) = ketMinus := by
  rw [Circuit.run, initializerCircuit, ket_eq_productState]
  simp only [Circuit.eval_cons, Circuit.eval_nil, singleGate_not_productState,
    singleGate_hadamard_productState]
  ext y
  simp only [ketMinus, productState_apply, Fin.prod_univ_one, Function.update_self, bitAmp,
    minusAmp]
  cases y 0 <;> simp

/-- `|−⟩` is a unit quantum state. -/
theorem norm_ketMinus : ‖ketMinus‖ = 1 := by
  rw [← run_initializerCircuit_zero]
  exact Circuit.norm_run initializerCircuit (fun _ ↦ false)

/-- Single-qubit gate list for the basic classical `ENCODER` on wire `i` with classical bit `c_i`:
applies `X` iff `c_i = true` (Figure 1, `main.tex:94-109`). -/
noncomputable def classicalEncoderWire {n : ℕ} (c : Fin n → Bool) (i : Fin n) : Circuit n :=
  if c i then [singleGate Gate.not i] else []

/-- The `n`-qubit classical `ENCODER` circuit from Figure 1 (`main.tex:94-109`): classically
controlled `NOT` gates copying `c : Fin n → Bool` onto `|0⟩^{⊗n}`. -/
noncomputable def classicalEncoderCircuit {n : ℕ} (c : Fin n → Bool) : Circuit n :=
  (List.finRange n).flatMap (classicalEncoderWire c)

private lemma eval_wireCircuit_list {n : ℕ} (wireCirc : Fin n → Circuit n)
    (step : Fin n → (Bool → ℂ) → (Bool → ℂ))
    (hwire : ∀ (i : Fin n) (v : Fin n → Bool → ℂ),
      Circuit.eval (wireCirc i) (productState v) =
        productState (Function.update v i (step i (v i))))
    (L : List (Fin n)) (hnd : L.Nodup) (v : Fin n → Bool → ℂ) :
    Circuit.eval (L.flatMap wireCirc) (productState v) =
      productState (fun j ↦ if j ∈ L then step j (v j) else v j) := by
  induction L generalizing v with
  | nil =>
    simp [Circuit.eval_nil]
  | cons a t ih =>
    rw [List.flatMap_cons, Circuit.eval_append, hwire]
    rw [List.nodup_cons] at hnd
    rw [ih hnd.2]
    congr 1
    ext j b
    by_cases hja : j = a
    · subst hja
      simp [hnd.1]
    · by_cases hjt : j ∈ t
      · simp [hja, hjt]
      · simp [hja, hjt]

private lemma eval_classicalEncoderWire_productState {n : ℕ} (c : Fin n → Bool) (i : Fin n)
    (v : Fin n → Bool → ℂ) :
    Circuit.eval (classicalEncoderWire c i) (productState v) =
      productState (Function.update v i (fun b ↦ if c i then v i (!b) else v i b)) := by
  unfold classicalEncoderWire
  split_ifs with hci
  · simp [Circuit.eval_cons, Circuit.eval_nil, singleGate_not_productState]
  · rw [Circuit.eval_nil]
    congr 1
    ext j b
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji]

/-- **Classical ENCODER specification** (Figure 1, `main.tex:94-109`): starting from `|0⟩^{⊗n}`,
the classically controlled `NOT` encoder prepares the exact computational basis state `|c⟩`. -/
theorem run_classicalEncoderCircuit_zero {n : ℕ} (c : Fin n → Bool) :
    Circuit.run (classicalEncoderCircuit c) (fun _ ↦ false) = ket c := by
  rw [Circuit.run, classicalEncoderCircuit, ket_eq_productState, ket_eq_productState]
  rw [eval_wireCircuit_list (classicalEncoderWire c)
    (fun i w b ↦ if c i then w (!b) else w b)
    (eval_classicalEncoderWire_productState c)
    (List.finRange n) (List.nodup_finRange n)]
  congr 1
  ext j b
  simp only [List.mem_finRange, ite_true, bitAmp]
  cases c j <;> cases b <;> simp

/-! ### Section 3.2: Modified ENCODER with arrays `(c, d)` (Figure 5, Equations (3)–(4)) -/

/-- Single-qubit modified `ENCODER` gate sequence on wire `i` for bit value `c i` and
determination flag `d i` (Figure 5 caption, `main.tex:185`): applies `H`, then `H` if `d i = true`
(collapsing superposition back to `|0⟩`), then `X` if `c i = true`. -/
noncomputable def modifiedEncoderWire {n : ℕ} (c d : Fin n → Bool) (i : Fin n) : Circuit n :=
  [singleGate Gate.hadamard i] ++
    (if d i then [singleGate Gate.hadamard i] else []) ++
    (if c i then [singleGate Gate.not i] else [])

/-- The `n`-qubit modified `ENCODER` circuit (Figure 5, `main.tex:178-198`). -/
noncomputable def modifiedEncoderCircuit {n : ℕ} (c d : Fin n → Bool) : Circuit n :=
  (List.finRange n).flatMap (modifiedEncoderWire c d)

/-- Target single-qubit amplitude prepared by the modified `ENCODER`: `|c_i⟩` if `d_i = true`,
and `|+⟩` if `d_i = false`. -/
noncomputable def encodedBitAmp (c_i d_i : Bool) : Bool → ℂ :=
  if d_i then bitAmp c_i else plusAmp

private lemma hadamard_bitAmp_false :
    (fun b ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (bitAmp false false + (if b then -1 else 1) * bitAmp false true)) = plusAmp := by
  ext b
  cases b <;> simp [bitAmp, plusAmp]

private lemma hadamard_plusAmp :
    (fun b ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (plusAmp false + (if b then -1 else 1) * plusAmp true)) = bitAmp false := by
  ext b
  cases b
  · simp only [plusAmp, bitAmp, Bool.false_eq_true, ite_false, ite_true, one_mul]
    linear_combination 2 * inv_sqrt_two_mul_self
  · simp only [plusAmp, bitAmp, ite_true, Bool.true_eq_false, ite_false, neg_one_mul]
    ring

private lemma not_plusAmp : (fun b ↦ plusAmp (!b)) = plusAmp := rfl

private lemma eval_modifiedEncoderWire_on_zero {n : ℕ} (c d : Fin n → Bool) (i : Fin n)
    (v : Fin n → Bool → ℂ) (hvi : v i = bitAmp false) :
    Circuit.eval (modifiedEncoderWire c d i) (productState v) =
      productState (Function.update v i (encodedBitAmp (c i) (d i))) := by
  unfold modifiedEncoderWire
  rw [Circuit.eval_append, Circuit.eval_append]
  simp only [Circuit.eval_cons, Circuit.eval_nil, singleGate_hadamard_productState, hvi,
    hadamard_bitAmp_false]
  cases hdi : d i
  · simp only [Bool.false_eq_true, ite_false, Circuit.eval_nil]
    cases hci : c i
    · simp [encodedBitAmp]
    · simp only [ite_true, Circuit.eval_cons, Circuit.eval_nil, singleGate_not_productState,
        Function.update_self, not_plusAmp, Function.update_idem, encodedBitAmp,
        Bool.false_eq_true, ite_false]
  · simp only [ite_true, Circuit.eval_cons, Circuit.eval_nil, singleGate_hadamard_productState,
      Function.update_self, hadamard_plusAmp, Function.update_idem]
    cases hci : c i
    · simp [encodedBitAmp]
    · simp only [ite_true, Circuit.eval_cons, Circuit.eval_nil, singleGate_not_productState,
        Function.update_self, Function.update_idem, encodedBitAmp]
      congr 1
      ext j b
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, bitAmp]
        cases b <;> simp
      · simp [Function.update_of_ne hji]

private lemma eval_modifiedEncoder_list {n : ℕ} (c d : Fin n → Bool) (L : List (Fin n))
    (hnd : L.Nodup) (v : Fin n → Bool → ℂ) (hv : ∀ j ∈ L, v j = bitAmp false) :
    Circuit.eval (L.flatMap (modifiedEncoderWire c d)) (productState v) =
      productState (fun j ↦ if j ∈ L then encodedBitAmp (c j) (d j) else v j) := by
  induction L generalizing v with
  | nil =>
    simp [Circuit.eval_nil]
  | cons a t ih =>
    rw [List.flatMap_cons, Circuit.eval_append]
    rw [List.nodup_cons] at hnd
    rw [eval_modifiedEncoderWire_on_zero c d a v (hv a List.mem_cons_self)]
    rw [ih hnd.2]
    · congr 1
      ext j b
      by_cases hja : j = a
      · subst hja
        simp [hnd.1]
      · by_cases hjt : j ∈ t
        · simp [hja, hjt]
        · simp [hja, hjt]
    · intro j hjt
      have hja : j ≠ a := fun h ↦ hnd.1 (h ▸ hjt)
      rw [Function.update_of_ne hja]
      exact hv j (List.mem_cons_of_mem a hjt)

/-- Number of undetermined bits in mask `d : Fin n → Bool`. -/
def undeterminedCount {n : ℕ} (d : Fin n → Bool) : ℕ :=
  (univ.filter fun i : Fin n ↦ d i = false).card

/-- Predicate that a bit string `x` matches the classical array `c` on all determined bits `d`. -/
def MatchesMask {n : ℕ} (c d x : Fin n → Bool) : Prop :=
  ∀ i : Fin n, d i = true → x i = c i

instance {n : ℕ} (c d x : Fin n → Bool) : Decidable (MatchesMask c d x) :=
  inferInstanceAs (Decidable (∀ i : Fin n, d i = true → x i = c i))

/-- **Modified ENCODER state preparation theorem** (Figure 5 & Equation (3), `main.tex:178-194`):
running `modifiedEncoderCircuit c d` on `|0⟩^{⊗n}` prepares the product state fixing every
determined qubit (`d i = true`) to `|c i⟩` and putting every undetermined qubit (`d i = false`)
into `|+⟩` (regardless of the value of `c i` on undetermined qubits). -/
theorem run_modifiedEncoderCircuit_zero {n : ℕ} (c d : Fin n → Bool) :
    Circuit.run (modifiedEncoderCircuit c d) (fun _ ↦ false) =
      productState (fun i ↦ encodedBitAmp (c i) (d i)) := by
  rw [Circuit.run, modifiedEncoderCircuit, ket_eq_productState]
  rw [eval_modifiedEncoder_list c d (List.finRange n) (List.nodup_finRange n) _ (fun _ _ ↦ rfl)]
  congr 1
  ext j b
  simp

private lemma sqrt_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ∀ k : ℕ, Real.sqrt (x ^ k) = Real.sqrt x ^ k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), sqrt_pow_of_nonneg hx k]

/-- Exact amplitude formula for the state prepared by `modifiedEncoderCircuit c d`: amplitude
`(√(2 ^ u))⁻¹` on every basis string matching `(c, d)` and `0` elsewhere, where `u` is the number
of undetermined bits. -/
theorem run_modifiedEncoderCircuit_zero_apply {n : ℕ} (c d x : Fin n → Bool) :
    (Circuit.run (modifiedEncoderCircuit c d) (fun _ ↦ false)).ofLp x =
      if MatchesMask c d x then
        (((Real.sqrt (2 ^ undeterminedCount d : ℕ))⁻¹ : ℝ) : ℂ)
      else 0 := by
  rw [run_modifiedEncoderCircuit_zero, productState_apply]
  by_cases hm : MatchesMask c d x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    have hterm : ∀ i : Fin n,
        encodedBitAmp (c i) (d i) (x i) =
          if d i = false then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 1 := by
      intro i
      cases hdi : d i
      · simp [encodedBitAmp, plusAmp]
      · simp [encodedBitAmp, bitAmp, hm i hdi]
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ undeterminedCount d = _
    rw [← Complex.ofReal_pow, inv_pow, ← sqrt_pow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_cast
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    unfold MatchesMask at hm
    push Not at hm
    rcases hm with ⟨i, hdi, hne⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [encodedBitAmp, hdi, bitAmp, hne]

/-- Determination mask marking the first `r` bits as determined (`d i = true ↔ i < r`). -/
def prefixMask (n r : ℕ) : Fin n → Bool := fun i ↦ decide (i.val < r)

/-- The canonical prefix-fixed uniform superposition state from Equation (3) (`main.tex:193`):
`|c_0 … c_{r-1}⟩ ⊗ |+⟩^{⊗(n-r)}`. -/
noncomputable def prefixSuperposition {n : ℕ} (r : ℕ) (c : Fin n → Bool) : Qubits n :=
  WithLp.toLp 2 fun x ↦
    if ∀ i : Fin n, i.val < r → x i = c i then
      (((Real.sqrt (2 ^ (n - r) : ℕ))⁻¹ : ℝ) : ℂ)
    else 0

/-- For `r ≤ n`, `prefixMask n r` leaves exactly `n - r` bits undetermined. -/
theorem undeterminedCount_prefixMask {n r : ℕ} (hr : r ≤ n) :
    undeterminedCount (prefixMask n r) = n - r := by
  unfold undeterminedCount prefixMask
  have hcard :
      (univ.filter fun i : Fin n ↦ decide (i.val < r) = false).card =
        n - (univ.filter fun i : Fin n ↦ i.val < r).card := by
    have hsum := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun i : Fin n ↦ i.val < r) (univ : Finset (Fin n)))
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have heq : (univ.filter fun i : Fin n ↦ decide (i.val < r) = false) =
        univ \ (univ.filter fun i : Fin n ↦ i.val < r) := by
      ext i
      simp
    rw [heq]
    omega
  rw [hcard]
  let emb : Fin r ↪ Fin n := ⟨Fin.castLE hr, Fin.castLE_injective hr⟩
  have hlt : (univ.filter fun i : Fin n ↦ i.val < r).card = r := by
    have hbij :
        (univ.filter fun i : Fin n ↦ i.val < r) = (Finset.univ : Finset (Fin r)).map emb := by
      ext ⟨k, hk⟩
      simp only [mem_filter, mem_univ, true_and, mem_map]
      constructor
      · intro hkr
        exact ⟨⟨k, hkr⟩, rfl⟩
      · rintro ⟨⟨j, hj⟩, heq⟩
        have : j = k := congrArg Fin.val heq
        omega
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hlt]

/-- **Equation (3) (`main.tex:193`)**: when the first `r ≤ n` bits are marked determined by
`prefixMask n r`, the modified `ENCODER` prepares `|c_0 … c_{r-1}⟩ ⊗ |+⟩^{⊗(n-r)}`. -/
theorem run_modifiedEncoderCircuit_prefix {n r : ℕ} (hr : r ≤ n) (c : Fin n → Bool) :
    Circuit.run (modifiedEncoderCircuit c (prefixMask n r)) (fun _ ↦ false) =
      prefixSuperposition r c := by
  ext x
  rw [run_modifiedEncoderCircuit_zero_apply, undeterminedCount_prefixMask hr]
  simp only [prefixSuperposition, MatchesMask, prefixMask, decide_eq_true_eq]

/-- **Equation (4) example (`main.tex:195-198`)**: for `n ≥ 4`, when the first `4` bits are
determined to `0110`, the modified `ENCODER` prepares `|0110⟩ ⊗ |+⟩^{⊗(n-4)}`. -/
theorem modifiedEncoder_example_0110 {n : ℕ} (hn : 4 ≤ n) (c : Fin n → Bool)
    (hc0 : c ⟨0, by omega⟩ = false) (hc1 : c ⟨1, by omega⟩ = true)
    (hc2 : c ⟨2, by omega⟩ = true) (hc3 : c ⟨3, by omega⟩ = false) (x : Fin n → Bool) :
    (Circuit.run (modifiedEncoderCircuit c (prefixMask n 4)) (fun _ ↦ false)).ofLp x =
      if x ⟨0, by omega⟩ = false ∧ x ⟨1, by omega⟩ = true ∧
          x ⟨2, by omega⟩ = true ∧ x ⟨3, by omega⟩ = false then
        (((Real.sqrt (2 ^ (n - 4) : ℕ))⁻¹ : ℝ) : ℂ)
      else 0 := by
  rw [run_modifiedEncoderCircuit_prefix hn c]
  simp only [prefixSuperposition]
  have hiff : (∀ i : Fin n, i.val < 4 → x i = c i) ↔
      (x ⟨0, by omega⟩ = false ∧ x ⟨1, by omega⟩ = true ∧
        x ⟨2, by omega⟩ = true ∧ x ⟨3, by omega⟩ = false) := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [hc0] using h ⟨0, by omega⟩ (by simp)
      · simpa [hc1] using h ⟨1, by omega⟩ (by simp)
      · simpa [hc2] using h ⟨2, by omega⟩ (by simp)
      · simpa [hc3] using h ⟨3, by omega⟩ (by simp)
    · rintro ⟨h0, h1, h2, h3⟩ ⟨k, hk⟩ hk4
      have hk4' : k < 4 := hk4
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact h0.trans hc0.symm
      · exact h1.trans hc1.symm
      · exact h2.trans hc2.symm
      · exact h3.trans hc3.symm
  rw [if_congr hiff rfl rfl]

/-- Concrete non-vacuity witness for `HybridArchitecture` on `n = 6` qubits with `r = 4`
determined bits `0110`. -/
theorem nonvacuity_hybridArchitecture :
    ∃ (c : Fin 6 → Bool),
      ‖Circuit.run (modifiedEncoderCircuit c (prefixMask 6 4)) (fun _ ↦ false)‖ = 1 ∧
      (Circuit.run (modifiedEncoderCircuit c (prefixMask 6 4)) (fun _ ↦ false)).ofLp
        (fun i ↦ i.val == 1 || i.val == 2) = (((Real.sqrt 4)⁻¹ : ℝ) : ℂ) := by
  let c : Fin 6 → Bool := fun i ↦ i.val == 1 || i.val == 2
  refine ⟨c, Circuit.norm_run _ _, ?_⟩
  have h := modifiedEncoder_example_0110 (n := 6) (by decide) c rfl rfl rfl rfl c
  simpa [c] using h

end Papers.arxiv_2210_04664
