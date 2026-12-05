module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. A. Jothishwaran, Abhishek Chakraborty,
   Vishvendra Singh Poonia, Pantelimon Stanica, Sugata Gangopadhyay, "A quantum algorithm to
   estimate the closeness to the Strict Avalanche criterion in Boolean functions",
   arXiv:2211.15356, https://arxiv.org/abs/2211.15356. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15356.StrictAvalanche
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.Measurement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Circuits and the QSAC Algorithm

Formalization of Sections 4 and 5 of `arXiv:2211.15356` (`main.tex:323-443`) using the canonical
quantum circuit and measurement carriers of `CslibFrontier` (`Cslib.Quantum.Qubits`,
`Cslib.Quantum.Circuit`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Gate.hadamard`,
`Cslib.Quantum.Gate.not`, `Cslib.Quantum.Gate.pauliZ`, `Cslib.Quantum.Gate.controlled`,
`Cslib.Quantum.xorQuery`, `Cslib.Quantum.ket`, `Cslib.Quantum.measure`,
`Cslib.Quantum.measureProb`).

## Main definitions

* `Papers.arxiv_2211_15356.hadamardGate`, `notGate`, `pauliZGate`, `ctrlZGate`, `bitOracle`,
  `hadamardInputLayer`: concrete placed quantum gates and the `n`-qubit Hadamard layer.
* `Papers.arxiv_2211_15356.hadamardMat`: recursive `2ⁿ × 2ⁿ` Hadamard matrix `H_n` (Eq. (10),
  `main.tex:360-366`).
* `Papers.arxiv_2211_15356.qsacCircuit`, `qsacCircuitZH`: the `(n + 1)`-qubit QSAC circuit
  (Figure 1 and Eq. (11)).
* `Papers.arxiv_2211_15356.qsacProbZero`, `qsacProbOne`: target-qubit measurement probabilities.

## Main results

* `Papers.arxiv_2211_15356.bitOracle_eval_ket`, `bitOracle_phase_kickback`: Eq. (8)
  and phase-oracle kickback (`main.tex:344-348`).
* `Papers.arxiv_2211_15356.ctrlZGate_eval_minus`: Eq. (9) (`main.tex:355`).
* `Papers.arxiv_2211_15356.hadamardInputLayer_eval_ket`, `hadamardMat_apply`: action of `H_n`
  on computational basis states (`main.tex:367`).
* `Papers.arxiv_2211_15356.qsacCircuit_run_eq`, `qsacCircuitZH_run_eq`: exact final state of
  the QSAC circuit (Eq. (11), `main.tex:374-383`).
* `Papers.arxiv_2211_15356.qsacProbZero_eq`, `qsacProbOne_eq`, `qsacExpect_eq_qsacProbOne`,
  `satisfiesSAC_iff_qsacProbOne_eq_half`: target-qubit measurement probabilities and SAC
  characterization (Eq. (12), `main.tex:405-412`).
* `Papers.arxiv_2211_15356.autocorr_eq_qsac_repaired`, `eq_class_quant_literal_refuted`,
  `algo2_step5_literal_refuted`: exact repaired sign for Eq. (13) (`main.tex:415-422`) and
  counterexamples to the literal sign in Eq. (13) and the missing factor of `2` in Algorithm 2
  Step 5 (`main.tex:436`).
-/

public section

namespace Papers.arxiv_2211_15356

open Cslib Cslib.BitString Cslib.Quantum Finset

/-! ### Wire embeddings and elementary placed gates (Section 4) -/

/-- Append a single target-qubit bit `b` to an `n`-bit input string `x`. -/
abbrev snocBit {n : ℕ} (x : BitString n) (b : Bool) : BitString (n + 1) :=
  Fin.snoc (α := fun _ ↦ Bool) x b

/-- Evaluating `snocBit x b` at an input wire `Fin.castSucc i` returns `x i`. -/
theorem snocBit_castSucc {n : ℕ} (x : BitString n) (b : Bool) (i : Fin n) :
    snocBit x b (Fin.castSucc i) = x i := by
  simp [snocBit]

/-- Evaluating `snocBit x b` at the target wire `Fin.last n` returns `b`. -/
theorem snocBit_last {n : ℕ} (x : BitString n) (b : Bool) :
    snocBit x b (Fin.last n) = b := by
  simp [snocBit]

/-- Embedding of a single wire `q : Fin m` into an `m`-qubit register. -/
def wireEmb {m : ℕ} (q : Fin m) : Fin 1 ↪ Fin m :=
  ⟨fun _ ↦ q, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Evaluating `wireEmb q` at any index returns `q`. -/
@[simp] theorem wireEmb_apply {m : ℕ} (q : Fin m) (i : Fin 1) : wireEmb q i = q := by
  rfl

/-- Embedding of an ordered pair of distinct wires `(q0, q1)` into an `m`-qubit register. -/
def pairEmb {m : ℕ} (q0 q1 : Fin m) (hne : q0 ≠ q1) : Fin 2 ↪ Fin m :=
  ⟨fun i ↦ if i = 0 then q0 else q1, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim (hne (by simpa using hab))
    · exact False.elim (hne (by simpa using hab.symm))
    · rfl⟩

/-- First wire of `pairEmb`. -/
@[simp] theorem pairEmb_zero {m : ℕ} (q0 q1 : Fin m) (hne : q0 ≠ q1) :
    pairEmb q0 q1 hne 0 = q0 := by
  rfl

/-- Second wire of `pairEmb`. -/
@[simp] theorem pairEmb_one {m : ℕ} (q0 q1 : Fin m) (hne : q0 ≠ q1) :
    pairEmb q0 q1 hne 1 = q1 := by
  rfl

/-- Single-qubit Hadamard gate placed on wire `q`. -/
noncomputable def hadamardGate {m : ℕ} (q : Fin m) : PlacedGate m :=
  ⟨1, Gate.hadamard, wireEmb q⟩

/-- Single-qubit Pauli-`X` (NOT) gate placed on wire `q`. -/
noncomputable def notGate {m : ℕ} (q : Fin m) : PlacedGate m :=
  ⟨1, Gate.not, wireEmb q⟩

/-- Single-qubit Pauli-`Z` gate placed on wire `q`. -/
noncomputable def pauliZGate {m : ℕ} (q : Fin m) : PlacedGate m :=
  ⟨1, Gate.pauliZ, wireEmb q⟩

/-- Controlled-`Z` gate `CZ^i` with control on input qubit `i` and target on the ancilla qubit
`Fin.last n` (Section 4, Eq. (9), `main.tex:353-357`). -/
noncomputable def ctrlZGate {n : ℕ} (i : Fin n) : PlacedGate (n + 1) :=
  ⟨2, Gate.controlled Gate.pauliZ,
    pairEmb (Fin.castSucc i) (Fin.last n) (Fin.castSucc_ne_last i)⟩

/-- Bit-oracle implementation `U_F` of a Boolean function `F ∈ 𝔅_n` on `n + 1` qubits:
`|x⟩|ε⟩ ↦ |x⟩|ε ⊕ F(x)⟩` (Section 4, Eq. (8), `main.tex:340-346`), built directly
from `Cslib.Quantum.xorQuery`. -/
noncomputable def bitOracle {n : ℕ} (F : BooleanFunction n) : PlacedGate (n + 1) :=
  xorQuery (fun x _ ↦ F x) (Function.Embedding.refl (Fin (n + 1)))

/-- The `|+⟩ = (|0⟩ + |1⟩)/√2` target state paired with computational basis input `|x⟩`
(`main.tex:337`). -/
noncomputable def ketPlus {n : ℕ} (x : BitString n) : Qubits (n + 1) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (snocBit x false) + ket (snocBit x true))

/-- The `|-⟩ = (|0⟩ - |1⟩)/√2` target state paired with computational basis input `|x⟩`
(`main.tex:337`). -/
noncomputable def ketMinus {n : ℕ} (x : BitString n) : Qubits (n + 1) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (snocBit x false) - ket (snocBit x true))

/-- Expansion of `ketMinus x` in the computational basis. -/
theorem ketMinus_eq {n : ℕ} (x : BitString n) :
    ketMinus x = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (snocBit x false) - ket (snocBit x true)) := by
  rfl

/-- Helper: `1 / √2 * (1 / √2) = 1 / 2` in `ℂ`. -/
private theorem inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Action of a placed Hadamard gate on any state `ψ` at basis string `z`. -/
theorem hadamardGate_eval_apply {m : ℕ} (q : Fin m) (ψ : Qubits m) (z : Fin m → Bool) :
    ((hadamardGate q).eval ψ).ofLp z =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update z q false) +
          (if z q then (-1 : ℂ) else 1) * ψ.ofLp (Function.update z q true)) := by
  rw [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  have hrow : ∀ x : Fin m → Bool,
      ((hadamardGate q).matrix : Matrix _ _ ℂ) z x =
        if x = Function.update z q false then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else if x = Function.update z q true then
          (if z q then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else 0 := by
    intro x
    rw [hadamardGate, PlacedGate.matrix_apply]
    have hcond : (∀ j : Fin m, (¬∃ i : Fin 1, wireEmb q i = j) → z j = x j) ↔
        x = Function.update z q false ∨ x = Function.update z q true := by
      constructor
      · intro h
        cases hx : x q
        · left
          funext j
          by_cases hj : j = q
          · subst hj; simp [hx]
          · rw [Function.update_of_ne hj]
            exact (h j (by rintro ⟨i, hi⟩; exact hj (by simpa using hi.symm))).symm
        · right
          funext j
          by_cases hj : j = q
          · subst hj; simp [hx]
          · rw [Function.update_of_ne hj]
            exact (h j (by rintro ⟨i, hi⟩; exact hj (by simpa using hi.symm))).symm
      · rintro (rfl | rfl) j hj
        · have hne : j ≠ q := fun h ↦ hj ⟨0, h.symm⟩
          simp [Function.update_of_ne hne]
        · have hne : j ≠ q := fun h ↦ hj ⟨0, h.symm⟩
          simp [Function.update_of_ne hne]
    by_cases h1 : x = Function.update z q false
    · subst h1
      rw [ite_eq_left (hcond.mpr (Or.inl rfl)), ite_eq_left rfl]
      simp [Gate.hadamard_apply]
    · by_cases h2 : x = Function.update z q true
      · subst h2
        rw [ite_eq_left (hcond.mpr (Or.inr rfl)), ite_eq_right h1, ite_eq_left rfl]
        simp [Gate.hadamard_apply]
      · rw [ite_eq_right (by rw [hcond]; push Not; exact ⟨h1, h2⟩),
          ite_eq_right h1, ite_eq_right h2]
  have hne_ft : Function.update z q false ≠ Function.update z q true := by
    intro h
    have := congrFun h q
    simp at this
  have hsum : ∑ x : Fin m → Bool, ((hadamardGate q).matrix : Matrix _ _ ℂ) z x * ψ.ofLp x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp (Function.update z q false) +
      ((if z q then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
        ψ.ofLp (Function.update z q true) := by
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [hrow x]]
    rw [← Finset.sum_subset (Finset.subset_univ
        {Function.update z q false, Function.update z q true})]
    · rw [Finset.sum_pair hne_ft, ite_eq_left rfl, ite_eq_right hne_ft.symm, ite_eq_left rfl]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [ite_eq_right hx.1, ite_eq_right hx.2, zero_mul]
  rw [hsum]
  ring

/-- Action of a placed Hadamard gate on a computational basis state `|x⟩`. -/
theorem hadamardGate_eval_ket {m : ℕ} (q : Fin m) (x : Fin m → Bool) :
    (hadamardGate q).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update x q false) +
          (if x q then (-1 : ℂ) else 1) • ket (Function.update x q true)) := by
  ext z
  rw [hadamardGate_eval_apply]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    ket_apply]
  by_cases hrest : ∀ j : Fin m, j ≠ q → z j = x j
  · have hz_upd : ∀ b : Bool, Function.update z q b = Function.update x q b := by
      intro b
      funext j
      by_cases hj : j = q
      · subst hj; simp
      · simp [Function.update_of_ne hj, hrest j hj]
    have hupd_eq : ∀ b : Bool, Function.update x q b = x ↔ x q = b := by
      intro b
      constructor
      · intro h; simpa using (congrFun h q).symm
      · intro h; funext j; by_cases hj : j = q
        · subst hj; simp [h]
        · simp [Function.update_of_ne hj]
    have hz_eq : ∀ b : Bool, z = Function.update x q b ↔ z q = b := by
      intro b
      constructor
      · intro h; simpa using congrFun h q
      · intro h; funext j; by_cases hj : j = q
        · subst hj; simp [h]
        · simp [Function.update_of_ne hj, hrest j hj]
    simp only [hz_upd, hupd_eq, hz_eq]
    cases hxq : x q <;> cases hzq : z q <;> simp
  · have hne1 : Function.update z q false ≠ x := by
      intro h; apply hrest; intro j hj; simpa [Function.update_of_ne hj] using congrFun h j
    have hne2 : Function.update z q true ≠ x := by
      intro h; apply hrest; intro j hj; simpa [Function.update_of_ne hj] using congrFun h j
    have hne3 : z ≠ Function.update x q false := by
      intro h; apply hrest; intro j hj; simpa [Function.update_of_ne hj] using congrFun h j
    have hne4 : z ≠ Function.update x q true := by
      intro h; apply hrest; intro j hj; simpa [Function.update_of_ne hj] using congrFun h j
    simp [hne1, hne2, hne3, hne4]

/-- Action of a placed Pauli-`X` gate on a computational basis state `|x⟩`. -/
theorem notGate_eval_ket {m : ℕ} (q : Fin m) (x : Fin m → Bool) :
    (notGate q).eval (ket x) = ket (Function.update x q (!x q)) := by
  have hinv : Function.Involutive (fun v : Fin 1 → Bool ↦ fun _ : Fin 1 ↦ !v 0) := fun v ↦ by
    funext i; fin_cases i; simp
  have hperm := PlacedGate.eval_ofPerm_ket (hinv.toPerm _) (wireEmb q) x
  change (PlacedGate.mk 1 (Gate.ofPerm (hinv.toPerm _)) (wireEmb q)).eval (ket x) = _
  rw [hperm]
  congr 1
  funext j
  by_cases hj : j = q
  · subst hj
    have h0 := splitEquiv_symm_apply_wire (wireEmb j)
      ((hinv.toPerm _) (x ∘ wireEmb j)) (splitEquiv (wireEmb j) x).2 0
    simpa [Function.Involutive.toPerm] using h0
  · have hnot : ¬∃ i : Fin 1, wireEmb q i = j := by
      rintro ⟨i, hi⟩
      exact hj (by simpa using hi.symm)
    rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, Function.update_of_ne hj]
    rfl

/-- Action of a placed Pauli-`Z` gate on a computational basis state `|x⟩`. -/
theorem pauliZGate_eval_ket {m : ℕ} (q : Fin m) (x : Fin m → Bool) :
    (pauliZGate q).eval (ket x) = (if x q then (-1 : ℂ) else 1) • ket x := by
  ext z
  rw [pauliZGate, PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, Gate.pauliZ_apply,
    Function.comp_apply, wireEmb_apply]
  by_cases hzx : z = x
  · subst hzx
    simp
  · rw [ite_eq_right hzx, mul_zero]
    by_cases hall : ∀ j : Fin m, (¬∃ _ : Fin 1, q = j) → z j = x j
    · have hne : z q ≠ x q := by
        intro hq
        apply hzx
        funext j
        by_cases hj : j = q
        · subst hj; exact hq
        · exact hall j (by rintro ⟨_, rfl⟩; exact hj rfl)
      rw [ite_eq_left hall, ite_eq_right hne]
    · rw [ite_eq_right hall]

/-- Applying `X` then `H` to target qubit `|0⟩` prepares `|-⟩` (Figure 1, `main.tex:396`). -/
theorem not_hadamard_target_ket {n : ℕ} (x : BitString n) :
    Circuit.eval [notGate (Fin.last n), hadamardGate (Fin.last n)] (ket (snocBit x false)) =
      ketMinus x := by
  simp only [Circuit.eval_cons, Circuit.eval_nil, notGate_eval_ket, hadamardGate_eval_ket]
  have h1 : Function.update (snocBit x false) (Fin.last n)
      (!(snocBit x false) (Fin.last n)) = snocBit x true := by
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [snocBit]
    · simp [snocBit, Fin.castSucc_ne_last]
  have h2 : Function.update (snocBit x true) (Fin.last n) false = snocBit x false := by
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [snocBit, Fin.castSucc_ne_last]
  have h3 : Function.update (snocBit x true) (Fin.last n) true = snocBit x true := by
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [snocBit, Fin.castSucc_ne_last]
  rw [h1, h2, h3]
  simp only [snocBit, Fin.snoc_last, ↓reduceIte, neg_smul, one_smul, ← sub_eq_add_neg]
  rfl

/-- Applying `H` then `Z` to target qubit `|0⟩` also prepares `|-⟩` (Eq. (11),
`main.tex:376`), matching Figure 1's `X` followed by `H`. -/
theorem hadamard_pauliZ_target_ket {n : ℕ} (x : BitString n) :
    Circuit.eval [hadamardGate (Fin.last n), pauliZGate (Fin.last n)] (ket (snocBit x false)) =
      ketMinus x := by
  simp only [Circuit.eval_cons, Circuit.eval_nil, hadamardGate_eval_ket]
  have h0 : Function.update (snocBit x false) (Fin.last n) false = snocBit x false := by
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [snocBit, Fin.castSucc_ne_last]
  have h1 : Function.update (snocBit x false) (Fin.last n) true = snocBit x true := by
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [snocBit, Fin.castSucc_ne_last]
  rw [h0, h1]
  simp only [snocBit, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, one_smul, map_smul, map_add,
    pauliZGate_eval_ket, neg_smul, ← sub_eq_add_neg]
  rfl

/-- Applying `H` to the target qubit transforms `|+⟩` to `|0⟩`. -/
theorem hadamard_target_ketPlus {n : ℕ} (x : BitString n) :
    (hadamardGate (Fin.last n)).eval (ketPlus x) = ket (snocBit x false) := by
  ext z
  rw [hadamardGate_eval_apply]
  simp only [ketPlus, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, ket_apply]
  have hne1 : Function.update z (Fin.last n) false ≠ snocBit x true := fun h ↦ by
    have := congrFun h (Fin.last n); simp [snocBit] at this
  have hne2 : Function.update z (Fin.last n) true ≠ snocBit x false := fun h ↦ by
    have := congrFun h (Fin.last n); simp [snocBit] at this
  rw [ite_eq_right hne1, ite_eq_right hne2, add_zero, zero_add]
  by_cases hinit : ∀ i : Fin n, z (Fin.castSucc i) = x i
  · have h0 : Function.update z (Fin.last n) false = snocBit x false := by
      funext j
      refine Fin.lastCases (by simp [snocBit]) (fun i ↦ ?_) j
      simp [snocBit, Fin.castSucc_ne_last, hinit i]
    have h1 : Function.update z (Fin.last n) true = snocBit x true := by
      funext j
      refine Fin.lastCases (by simp [snocBit]) (fun i ↦ ?_) j
      simp [snocBit, Fin.castSucc_ne_last, hinit i]
    have hz : z = snocBit x false ↔ z (Fin.last n) = false := by
      constructor
      · intro h; simpa [snocBit] using congrFun h (Fin.last n)
      · intro h; funext j
        refine Fin.lastCases (by simp [snocBit, h]) (fun i ↦ by simp [snocBit, hinit i]) j
    rw [ite_eq_left h0, ite_eq_left h1]
    simp only [hz]
    cases hzlast : z (Fin.last n)
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one]
      calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
        _ = 2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
        _ = 2 * (2 : ℂ)⁻¹ := by rw [inv_sqrt_two_mul_self]
        _ = 1 := by norm_num
    · simp only [↓reduceIte, mul_one, Bool.true_eq_false]
      ring
  · have hne0 : Function.update z (Fin.last n) false ≠ snocBit x false := by
      intro h; apply hinit; intro i
      simpa [snocBit, Fin.castSucc_ne_last] using congrFun h (Fin.castSucc i)
    have hne1' : Function.update z (Fin.last n) true ≠ snocBit x true := by
      intro h; apply hinit; intro i
      simpa [snocBit, Fin.castSucc_ne_last] using congrFun h (Fin.castSucc i)
    have hnez : z ≠ snocBit x false := by
      intro h; apply hinit; intro i
      simpa [snocBit] using congrFun h (Fin.castSucc i)
    simp [hne0, hne1', hnez]

/-- Applying `H` to the target qubit transforms `|-⟩` to `|1⟩`. -/
theorem hadamard_target_ketMinus {n : ℕ} (x : BitString n) :
    (hadamardGate (Fin.last n)).eval (ketMinus x) = ket (snocBit x true) := by
  ext z
  rw [hadamardGate_eval_apply]
  simp only [ketMinus, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, ket_apply]
  have hne1 : Function.update z (Fin.last n) false ≠ snocBit x true := fun h ↦ by
    have := congrFun h (Fin.last n); simp [snocBit] at this
  have hne2 : Function.update z (Fin.last n) true ≠ snocBit x false := fun h ↦ by
    have := congrFun h (Fin.last n); simp [snocBit] at this
  rw [ite_eq_right hne1, ite_eq_right hne2, sub_zero, zero_sub]
  by_cases hinit : ∀ i : Fin n, z (Fin.castSucc i) = x i
  · have h0 : Function.update z (Fin.last n) false = snocBit x false := by
      funext j
      refine Fin.lastCases (by simp [snocBit]) (fun i ↦ ?_) j
      simp [snocBit, Fin.castSucc_ne_last, hinit i]
    have h1 : Function.update z (Fin.last n) true = snocBit x true := by
      funext j
      refine Fin.lastCases (by simp [snocBit]) (fun i ↦ ?_) j
      simp [snocBit, Fin.castSucc_ne_last, hinit i]
    have hz : z = snocBit x true ↔ z (Fin.last n) = true := by
      constructor
      · intro h; simpa [snocBit] using congrFun h (Fin.last n)
      · intro h; funext j
        refine Fin.lastCases (by simp [snocBit, h]) (fun i ↦ by simp [snocBit, hinit i]) j
    rw [ite_eq_left h0, ite_eq_left h1]
    simp only [hz]
    cases hzlast : z (Fin.last n)
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, mul_neg]
      ring
    · simp only [↓reduceIte, mul_one, one_mul, mul_neg, neg_mul, neg_neg]
      calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
        _ = 2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
        _ = 2 * (2 : ℂ)⁻¹ := by rw [inv_sqrt_two_mul_self]
        _ = 1 := by norm_num
  · have hne0 : Function.update z (Fin.last n) false ≠ snocBit x false := by
      intro h; apply hinit; intro i
      simpa [snocBit, Fin.castSucc_ne_last] using congrFun h (Fin.castSucc i)
    have hne1' : Function.update z (Fin.last n) true ≠ snocBit x true := by
      intro h; apply hinit; intro i
      simpa [snocBit, Fin.castSucc_ne_last] using congrFun h (Fin.castSucc i)
    have hnez : z ≠ snocBit x true := by
      intro h; apply hinit; intro i
      simpa [snocBit] using congrFun h (Fin.castSucc i)
    simp [hne0, hne1', hnez]

/-! ### Bit oracle `U_F`, phase kickback, and controlled-`Z` gate `CZ^i` (Eqs. (8)–(9)) -/

/-- Bit-oracle action (Eq. (8), `main.tex:344`):
`U_F |x⟩|ε⟩ = |x⟩|ε ⊕ F(x)⟩`. -/
theorem bitOracle_eval_ket {n : ℕ} (F : BooleanFunction n) (x : BitString n) (ε : Bool) :
    (bitOracle F).eval (ket (snocBit x ε)) = ket (snocBit x (ε ^^ F x)) := by
  let A : Fin (n + 1) ↪ Fin (n + 1) := Function.Embedding.refl (Fin (n + 1))
  let w : {j : Fin (n + 1) // ¬∃ i : Fin (n + 1), A i = j} → Bool := fun j ↦
    False.elim (j.2 ⟨j.1, rfl⟩)
  have hsnoc : ∀ b : Bool, (queryRegisters A).symm (x, fun _ : Fin 1 ↦ b, w) = snocBit x b := by
    intro b
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have h := queryRegisters_symm_response (a := n) (b := 1) A x (fun _ ↦ b) w 0
      have hidx : A (Fin.natAdd n (0 : Fin 1)) = Fin.last n := Fin.ext (by simp [A])
      rw [hidx] at h
      simpa [snocBit] using h
    · have h := queryRegisters_symm_query (a := n) (b := 1) A x (fun _ ↦ b) w i
      have hidx : A (Fin.castAdd 1 i) = Fin.castSucc i := Fin.ext (by simp [A])
      rw [hidx] at h
      simpa [snocBit] using h
  have hadd : (fun _ : Fin 1 ↦ ε) + (fun _ : Fin 1 ↦ F x) = fun _ : Fin 1 ↦ ε ^^ F x := by
    funext i
    simp [Pi.add_apply, Bool.add_eq_xor]
  rw [bitOracle, ← hsnoc ε, xorQuery_eval_ket, hadd, hsnoc (ε ^^ F x)]

/-- Phase-oracle kickback (`main.tex:348`): `U_F |x⟩|-⟩ = (-1)^{F(x)} |x⟩|-⟩ = f(x) |x⟩|-⟩`. -/
theorem bitOracle_phase_kickback {n : ℕ} (F : BooleanFunction n) (x : BitString n) :
    (bitOracle F).eval (ketMinus x) = (charForm F x : ℂ) • ketMinus x := by
  simp only [ketMinus, map_smul, map_sub, bitOracle_eval_ket]
  cases hFx : F x
  · simp [charForm_eq, hFx]
  · simp only [charForm_eq, hFx, signVal_true, Complex.ofReal_neg, Complex.ofReal_one,
      Bool.false_xor, Bool.true_xor, Bool.not_true, neg_smul, one_smul]
    rw [smul_sub, smul_sub, neg_sub]

/-- Action of `CZ^i` on computational basis states: `CZ^i |x⟩|b⟩ = (-1)^{x_i ∧ b} |x⟩|b⟩`. -/
theorem ctrlZGate_eval_ket {n : ℕ} (i : Fin n) (x : BitString n) (b : Bool) :
    (ctrlZGate i).eval (ket (snocBit x b)) =
      (if x i && b then (-1 : ℂ) else 1) • ket (snocBit x b) := by
  ext z
  rw [ctrlZGate, PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, Gate.controlled_apply,
    Gate.pauliZ_apply, Function.comp_apply, pairEmb_zero, pairEmb_one]
  by_cases hz : z = snocBit x b
  · subst hz
    simp only [↓reduceIte, snocBit, Fin.snoc_castSucc, Fin.snoc_last, mul_one]
    cases x i <;> cases b <;> simp
  · rw [ite_eq_right hz, mul_zero]
    by_cases hall : ∀ j : Fin (n + 1),
        (¬∃ k : Fin 2, pairEmb (Fin.castSucc i) (Fin.last n) (Fin.castSucc_ne_last i) k = j) →
          z j = snocBit x b j
    · by_cases hi : z (Fin.castSucc i) = snocBit x b (Fin.castSucc i)
      · have hlast : z (Fin.last n) ≠ snocBit x b (Fin.last n) := by
          intro hl
          apply hz
          funext j
          by_cases hj1 : j = Fin.castSucc i
          · subst hj1; exact hi
          · by_cases hj2 : j = Fin.last n
            · subst hj2; exact hl
            · refine hall j ?_
              rintro ⟨k, hk⟩
              fin_cases k
              · exact hj1 (by simpa using hk.symm)
              · exact hj2 (by simpa using hk.symm)
        have hlast' : z (Fin.last n) ≠ b := by simpa [snocBit] using hlast
        rw [ite_eq_left hall, ite_eq_left hi]
        cases snocBit x b (Fin.castSucc i) <;> simp [snocBit, hlast']
      · rw [ite_eq_left hall, ite_eq_right hi]
    · rw [ite_eq_right hall]

/-- Action of `CZ^i` on `|x⟩|-⟩` (Eq. (9), `main.tex:355`):
`CZ^i |x⟩|-⟩ = |x⟩ (|0⟩ - (-1)^{x_i} |1⟩) / √2`, flipping `|-⟩` to `|+⟩` iff `x_i = 1`. -/
theorem ctrlZGate_eval_minus {n : ℕ} (i : Fin n) (x : BitString n) :
    (ctrlZGate i).eval (ketMinus x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (snocBit x false) - ((-1 : ℂ) ^ (x i).toNat) • ket (snocBit x true)) := by
  simp only [ketMinus, map_smul, map_sub, ctrlZGate_eval_ket]
  cases x i <;> simp

/-- Simplified form of `ctrlZGate_eval_minus`: `CZ^i |x⟩|-⟩ = if x_i = 1 then |x⟩|+⟩ else |x⟩|-⟩`
(`main.tex:357, 381`). -/
theorem ctrlZGate_eval_minus_ite {n : ℕ} (i : Fin n) (x : BitString n) :
    (ctrlZGate i).eval (ketMinus x) = if x i then ketPlus x else ketMinus x := by
  rw [ctrlZGate_eval_minus]
  cases x i
  · simp [ketMinus]
  · simp [ketPlus, sub_neg_eq_add]

/-! ### `n`-qubit Hadamard layer `H_n` and recursive matrix (Eq. (10)) -/

/-- Hadamard gates placed on input qubits `0, 1, …, k - 1` of an `(n + 1)`-qubit register. -/
noncomputable def hadamardPrefix (n : ℕ) : (k : ℕ) → k ≤ n → Circuit (n + 1)
  | 0, _ => []
  | k + 1, hk =>
      hadamardPrefix n k (Nat.le_of_succ_le hk) ++
        [hadamardGate (Fin.castSucc ⟨k, hk⟩)]

/-- Length of `hadamardPrefix n k hk` is `k`. -/
theorem hadamardPrefix_length (n : ℕ) (k : ℕ) (hk : k ≤ n) :
    (hadamardPrefix n k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [hadamardPrefix, ih (Nat.le_of_succ_le hk)]

/-- The `n`-qubit Hadamard layer `H_n ⊗ I` acting on the `n` input qubits of an `(n + 1)`-qubit
register. -/
noncomputable def hadamardInputLayer (n : ℕ) : Circuit (n + 1) :=
  hadamardPrefix n n le_rfl

/-- `hadamardInputLayer n` consists of `n` Hadamard gates. -/
@[simp] theorem hadamardInputLayer_length (n : ℕ) :
    (hadamardInputLayer n).length = n :=
  hadamardPrefix_length n n le_rfl

/-- Amplitude of `hadamardPrefix n k hk` applied to `|x⟩|b⟩`. -/
private theorem hadamardPrefix_eval_ket_apply {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (x y : BitString n) (b c : Bool) :
    ((hadamardPrefix n k hk).eval (ket (snocBit x b))).ofLp (snocBit y c) =
      if c = b ∧ ∀ j : Fin n, k ≤ j.val → y j = x j then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k *
          ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
            if x j && y j then (-1 : ℂ) else 1
      else 0 := by
  induction k generalizing y with
  | zero =>
    simp only [hadamardPrefix, Circuit.eval_nil, ket_apply, pow_zero, one_mul, Nat.not_lt_zero,
      Finset.filter_false, Finset.prod_empty, Nat.zero_le, forall_const]
    have hiff : snocBit y c = snocBit x b ↔ c = b ∧ ∀ j : Fin n, y j = x j := by
      constructor
      · intro h
        exact ⟨by simpa [snocBit] using congrFun h (Fin.last n),
          fun j ↦ by simpa [snocBit] using congrFun h (Fin.castSucc j)⟩
      · rintro ⟨rfl, hy⟩
        have : y = x := funext hy
        subst this
        rfl
    simp only [hiff]
  | succ k ih =>
    let q : Fin n := ⟨k, hk⟩
    rw [hadamardPrefix, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
      hadamardGate_eval_apply]
    have hupd_snoc : ∀ d : Bool,
        Function.update (snocBit y c) (Fin.castSucc q) d = snocBit (Function.update y q d) c := by
      intro d
      funext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [snocBit, (Fin.castSucc_ne_last q).symm]
      · by_cases hi : i = q
        · subst hi; simp [snocBit]
        · simp [snocBit, hi, Fin.castSucc_inj]
    rw [hupd_snoc false, hupd_snoc true, ih (Nat.le_of_succ_le hk), ih (Nat.le_of_succ_le hk)]
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.val < k + 1) =
        insert q (Finset.univ.filter (fun j : Fin n ↦ j.val < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, q]
      omega
    have hq_notmem : q ∉ Finset.univ.filter (fun j : Fin n ↦ j.val < k) := by
      simp [q]
    have hprod_upd : ∀ d : Bool,
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
            (if x j && Function.update y q d j then (-1 : ℂ) else 1) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
            (if x j && y j then (-1 : ℂ) else 1) := by
      intro d
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ q := by
        intro h; subst h; exact hq_notmem hj
      simp [Function.update_of_ne hne]
    by_cases hcb : c = b ∧ ∀ j : Fin n, k + 1 ≤ j.val → y j = x j
    · have hcond_upd : ∀ d : Bool,
          (c = b ∧ ∀ j : Fin n, k ≤ j.val → Function.update y q d j = x j) ↔ d = x q := by
        intro d
        constructor
        · intro h
          have hq := h.2 q le_rfl
          simpa [q] using hq
        · intro hd
          refine ⟨hcb.1, fun j hj ↦ ?_⟩
          by_cases hjk : j = q
          · subst hjk; simpa [q] using hd
          · have hgt : k + 1 ≤ j.val := by
              have : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
              omega
            rw [Function.update_of_ne hjk]
            exact hcb.2 j hgt
      rw [ite_eq_left hcb, hfilt, Finset.prod_insert hq_notmem,
        hprod_upd false, hprod_upd true]
      simp only [hcond_upd, snocBit, Fin.snoc_castSucc]
      cases x q <;> cases y q <;>
        simp [pow_succ] <;> ring
    · have hfalse : ∀ d : Bool,
          ¬(c = b ∧ ∀ j : Fin n, k ≤ j.val → Function.update y q d j = x j) := by
        intro d hd
        apply hcb
        refine ⟨hd.1, fun j hj ↦ ?_⟩
        have hqval : q.val = k := rfl
        have hne : j ≠ q := fun h ↦ by subst h; omega
        have := hd.2 j (by omega)
        rwa [Function.update_of_ne hne] at this
      rw [ite_eq_right hcb, ite_eq_right (hfalse false), ite_eq_right (hfalse true)]
      simp

/-- Product of `(-1)^{x_j ∧ y_j}` over all `j : Fin n` equals `(-1)^{x · y}`. -/
theorem prod_sign_and_eq_neg_one_pow_dotProduct {n : ℕ} (x y : BitString n) :
    (∏ j : Fin n, if x j && y j then (-1 : ℂ) else 1) = (-1 : ℂ) ^ (x ⬝ᵥ y).toNat := by
  have hreal : (∏ j : Fin n, if x j && y j then (-1 : ℝ) else 1) =
      (-1 : ℝ) ^ (x ⬝ᵥ y).toNat := by
    rw [← chi_supportEquiv_eq_neg_one_pow_dotProduct, chi_eq_prod_univ]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [mem_supportEquiv]
    cases x j <;> cases y j <;> simp
  have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
  simpa [Complex.ofReal_prod, apply_ite] using hcast

/-- Action of `H_n ⊗ I` on `|x⟩|b⟩` (`main.tex:367`):
`(H_n ⊗ I) |x⟩|b⟩ = 2^{-n/2} ∑_{x' ∈ 𝔽₂ⁿ} (-1)^{x · x'} |x'⟩|b⟩`. -/
theorem hadamardInputLayer_eval_ket {n : ℕ} (x : BitString n) (b : Bool) :
    (hadamardInputLayer n).eval (ket (snocBit x b)) =
      ∑ x' : BitString n,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (-1 : ℂ) ^ (x ⬝ᵥ x').toNat) •
          ket (snocBit x' b) := by
  ext z
  obtain ⟨y, c, rfl⟩ : ∃ (y : BitString n) (c : Bool), z = snocBit y c :=
    ⟨Fin.init z, z (Fin.last n), (Fin.snoc_init_self z).symm⟩
  rw [hadamardInputLayer, hadamardPrefix_eval_ket_apply]
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.val < n) = Finset.univ := by
    ext j; simp
  have hv : ∀ j : Fin n, n ≤ j.val → y j = x j :=
    fun j hj ↦ False.elim (Nat.not_le_of_lt j.isLt hj)
  simp only [hfilt, prod_sign_and_eq_neg_one_pow_dotProduct, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  by_cases hcb : c = b
  · subst hcb
    rw [ite_eq_left ⟨rfl, hv⟩]
    have hinj : ∀ x' : BitString n, snocBit y c = snocBit x' c ↔ x' = y := by
      intro x'
      constructor
      · intro h; funext j; simpa [snocBit] using (congrFun h (Fin.castSucc j)).symm
      · rintro rfl; rfl
    simp only [hinj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rw [ite_eq_right (fun h ↦ hcb h.1)]
    symm
    refine Finset.sum_eq_zero fun x' _ ↦ ?_
    have hne : snocBit y c ≠ snocBit x' b := fun h ↦
      hcb (by simpa [snocBit] using congrFun h (Fin.last n))
    simp [hne]

/-- Action of `H_n ⊗ I` on `|x⟩|-⟩`:
`(H_n ⊗ I) |x⟩|-⟩ = 2^{-n/2} ∑_{x' ∈ 𝔽₂ⁿ} (-1)^{x · x'} |x'⟩|-⟩`. -/
theorem hadamardInputLayer_eval_ketMinus {n : ℕ} (x : BitString n) :
    (hadamardInputLayer n).eval (ketMinus x) =
      ∑ x' : BitString n,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (-1 : ℂ) ^ (x ⬝ᵥ x').toNat) •
          ketMinus x' := by
  simp only [ketMinus, map_smul, map_sub, hadamardInputLayer_eval_ket, ← Finset.sum_sub_distrib,
    ← smul_sub, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [smul_comm]

/-- Recursive `2ⁿ × 2ⁿ` Hadamard matrix `H_n` defined by Kronecker product
(Section 4, Eq. (10), `main.tex:360-366`). -/
noncomputable def hadamardMat : (n : ℕ) → Matrix (BitString n) (BitString n) ℂ
  | 0 => fun _ _ ↦ 1
  | n + 1 => fun y x ↦
      Gate.hadamardMatrix (y 0) (x 0) * hadamardMat n (Fin.tail y) (Fin.tail x)

/-- Closed-form entry formula for the recursive Hadamard matrix `H_n` (`main.tex:367`):
`(H_n)_{y, x} = 2^{-n/2} (-1)^{x · y}`. -/
theorem hadamardMat_apply : ∀ (n : ℕ) (y x : BitString n),
    hadamardMat n y x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (-1 : ℂ) ^ (x ⬝ᵥ y).toNat
  | 0, y, x => by
    have hdot : x ⬝ᵥ y = false := by
      change ∑ i : Fin 0, x i * y i = false
      simp [Bool.zero_eq_false]
    rw [hdot]
    simp [hadamardMat]
  | n + 1, y, x => by
    change Gate.hadamardMatrix (y 0) (x 0) * hadamardMat n (Fin.tail y) (Fin.tail x) = _
    rw [hadamardMat_apply n (Fin.tail y) (Fin.tail x)]
    have hdot : x ⬝ᵥ y = ((x 0 && y 0) ^^ (Fin.tail x ⬝ᵥ Fin.tail y)) := by
      simp only [dotProduct, Fin.sum_univ_succ, Bool.add_eq_xor, Bool.mul_eq_and, Fin.tail]
    rw [hdot, neg_one_pow_toNat_xor]
    have hhead : Gate.hadamardMatrix (y 0) (x 0) =
        (-1 : ℂ) ^ (x 0 && y 0).toNat * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      simp only [Gate.hadamardMatrix]
      cases x 0 <;> cases y 0 <;> simp
    rw [hhead, pow_succ]
    ring

/-! ### The QSAC circuit and its state evolution (Section 5, Eq. (11)) -/

/-- The `(n + 1)`-qubit QSAC circuit for coordinate `i : Fin n` (Figure 1, `main.tex:386-401`):
prepares `|0_n⟩|-⟩` via `X` and `H` on the target qubit and `H_n` on the inputs, queries the bit
oracle `U_F`, applies `H_n`, applies `CZ^i`, and applies `H` to the target qubit. -/
noncomputable def qsacCircuit {n : ℕ} (F : BooleanFunction n) (i : Fin n) : Circuit (n + 1) :=
  [notGate (Fin.last n), hadamardGate (Fin.last n)] ++
    hadamardInputLayer n ++
    [bitOracle F] ++
    hadamardInputLayer n ++
    [ctrlZGate i, hadamardGate (Fin.last n)]

/-- Variant of the QSAC circuit matching Eq. (11) (`main.tex:376`) literally by
preparing `|-⟩` via `Z ∘ H` instead of `H ∘ X`. -/
noncomputable def qsacCircuitZH {n : ℕ} (F : BooleanFunction n) (i : Fin n) : Circuit (n + 1) :=
  [hadamardGate (Fin.last n), pauliZGate (Fin.last n)] ++
    hadamardInputLayer n ++
    [bitOracle F] ++
    hadamardInputLayer n ++
    [ctrlZGate i, hadamardGate (Fin.last n)]

/-- Time complexity of one iteration of the QSAC circuit (Section 7.2, `main.tex:556`):
`1` oracle call and `2n + 4` non-oracle gates. -/
def qsacTimeComplexity (n : ℕ) : TimeComplexity :=
  ⟨1, 2 * n + 4⟩

/-- Oracle call count of one iteration of the QSAC circuit is `1`. -/
@[simp] theorem qsacTimeComplexity_oracleCalls (n : ℕ) :
    (qsacTimeComplexity n).oracleCalls = 1 := by
  rfl

/-- Non-oracle gate count of one iteration of the QSAC circuit is `2n + 4`. -/
@[simp] theorem qsacTimeComplexity_gateCount (n : ℕ) :
    (qsacTimeComplexity n).gateCount = 2 * n + 4 := by
  rfl

/-- The total gate list length of `qsacCircuit F i` equals `1 + (2n + 4)`. -/
theorem qsacCircuit_length {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    (qsacCircuit F i).length =
      (qsacTimeComplexity n).oracleCalls + (qsacTimeComplexity n).gateCount := by
  simp [qsacCircuit, qsacTimeComplexity]
  omega

/-- The total gate list length of `qsacCircuitZH F i` also equals `1 + (2n + 4)`. -/
theorem qsacCircuitZH_length {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    (qsacCircuitZH F i).length =
      (qsacTimeComplexity n).oracleCalls + (qsacTimeComplexity n).gateCount := by
  simp [qsacCircuitZH, qsacTimeComplexity]
  omega

/-- Auxiliary state-evolution theorem shared by `qsacCircuit` and `qsacCircuitZH` starting from
`|0_n⟩|-⟩` (`main.tex:376-383`). -/
private theorem qsacTail_eval_ketMinus {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    Circuit.eval (hadamardInputLayer n ++ [bitOracle F] ++ hadamardInputLayer n ++
        [ctrlZGate i, hadamardGate (Fin.last n)])
      (ketMinus (fun _ : Fin n ↦ false)) =
      ∑ w : BitString n, (fourierF F w : ℂ) • ket (snocBit w (!w i)) := by
  -- Step 1: H_n ⊗ I maps |0_n⟩|-⟩ to 2^{-n/2} ∑_x |x⟩|-⟩.
  have h1 : (hadamardInputLayer n).eval (ketMinus (fun _ : Fin n ↦ false)) =
      ∑ x : BitString n, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n • ketMinus x := by
    rw [hadamardInputLayer_eval_ketMinus]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hdot : (fun _ : Fin n ↦ false) ⬝ᵥ x = false := by
      simp [dotProduct, Bool.mul_eq_and]
    simp [hdot]
  -- Step 2: U_F applies phase kickback f(x) to each |x⟩|-⟩.
  have h2 : (bitOracle F).eval
      (∑ x : BitString n, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n • ketMinus x) =
      ∑ x : BitString n, ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (charForm F x : ℂ)) • ketMinus x := by
    simp only [map_sum, map_smul, bitOracle_phase_kickback, smul_smul]
  -- Step 3: H_n ⊗ I yields ∑_w f̂(w) |w⟩|-⟩.
  have h3 : (hadamardInputLayer n).eval
      (∑ x : BitString n, ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (charForm F x : ℂ)) • ketMinus x) =
      ∑ w : BitString n, (fourierF F w : ℂ) • ketMinus w := by
    simp only [map_sum, map_smul, hadamardInputLayer_eval_ketMinus, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [fourierF_eq_sum]
    push_cast
    rw [Finset.mul_sum]
    have hpow : (((Real.sqrt 2 : ℂ)⁻¹) ^ n) * (((Real.sqrt 2 : ℂ)⁻¹) ^ n) =
        ((2 : ℂ)⁻¹) ^ n := by
      have hsq : (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) = (2 : ℂ)⁻¹ := by
        simpa [Complex.ofReal_inv] using inv_sqrt_two_mul_self
      rw [← mul_pow, hsq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hcomm : w ⬝ᵥ x = x ⬝ᵥ w := dotProduct_comm w x
    rw [hcomm]
    calc (Real.sqrt 2 : ℂ)⁻¹ ^ n * (charForm F x : ℂ) *
          ((Real.sqrt 2 : ℂ)⁻¹ ^ n * (-1 : ℂ) ^ (x ⬝ᵥ w).toNat)
      _ = ((Real.sqrt 2 : ℂ)⁻¹ ^ n * (Real.sqrt 2 : ℂ)⁻¹ ^ n) *
            ((charForm F x : ℂ) * (-1 : ℂ) ^ (x ⬝ᵥ w).toNat) := by ring
      _ = ((2 : ℂ)⁻¹) ^ n * ((charForm F x : ℂ) * (-1 : ℂ) ^ (x ⬝ᵥ w).toNat) := by rw [hpow]
  -- Step 4: CZ^i followed by I_n ⊗ H sends |w⟩|-⟩ to |w⟩|¬w_i⟩.
  have h4 : Circuit.eval [ctrlZGate i, hadamardGate (Fin.last n)]
      (∑ w : BitString n, (fourierF F w : ℂ) • ketMinus w) =
      ∑ w : BitString n, (fourierF F w : ℂ) • ket (snocBit w (!w i)) := by
    simp only [Circuit.eval_cons, Circuit.eval_nil, map_sum, map_smul, ctrlZGate_eval_minus_ite]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    cases hwi : w i
    · simp [hadamard_target_ketMinus]
    · simp [hadamard_target_ketPlus]
  simp only [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil] at h4 ⊢
  rw [h1, h2, h3, h4]

/-- Exact final state of the QSAC circuit (Eq. (11), `main.tex:374-383`):
`∑_{w_i = 1} f̂(w) |w⟩|0⟩ + ∑_{w_i = 0} f̂(w) |w⟩|1⟩`. -/
theorem qsacCircuit_run_eq {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    (qsacCircuit F i).run (fun _ ↦ false) =
      ∑ w : BitString n, (fourierF F w : ℂ) • ket (snocBit w (!w i)) := by
  have hinit : (fun _ : Fin (n + 1) ↦ false) = snocBit (fun _ : Fin n ↦ false) false := by
    funext j
    refine Fin.lastCases (by simp [snocBit]) (fun _ ↦ by simp [snocBit]) j
  rw [Circuit.run, hinit, qsacCircuit]
  simp only [List.append_assoc, Circuit.eval_append]
  rw [not_hadamard_target_ket]
  simpa only [List.append_assoc, Circuit.eval_append] using qsacTail_eval_ketMinus F i

/-- The `Z ∘ H` variant (`qsacCircuitZH`, Eq. (11)) produces the exact same
final state as Figure 1's `qsacCircuit`. -/
theorem qsacCircuitZH_run_eq {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    (qsacCircuitZH F i).run (fun _ ↦ false) =
      ∑ w : BitString n, (fourierF F w : ℂ) • ket (snocBit w (!w i)) := by
  have hinit : (fun _ : Fin (n + 1) ↦ false) = snocBit (fun _ : Fin n ↦ false) false := by
    funext j
    refine Fin.lastCases (by simp [snocBit]) (fun _ ↦ by simp [snocBit]) j
  rw [Circuit.run, hinit, qsacCircuitZH]
  simp only [List.append_assoc, Circuit.eval_append]
  rw [hadamard_pauliZ_target_ket]
  simpa only [List.append_assoc, Circuit.eval_append] using qsacTail_eval_ketMinus F i

/-- Amplitude of `qsacCircuit F i` at any computational basis string `|w⟩|b⟩`. -/
theorem qsacCircuit_run_apply {n : ℕ} (F : BooleanFunction n) (i : Fin n)
    (w : BitString n) (b : Bool) :
    ((qsacCircuit F i).run (fun _ ↦ false)).ofLp (snocBit w b) =
      if b = !w i then (fourierF F w : ℂ) else 0 := by
  rw [qsacCircuit_run_eq]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ket_apply]
  have hsnoc : ∀ u : BitString n, snocBit w b = snocBit u (!u i) ↔ u = w ∧ b = !w i := by
    intro u
    constructor
    · intro h
      have hu : u = w := funext fun j ↦ by simpa [snocBit] using (congrFun h (Fin.castSucc j)).symm
      subst hu
      exact ⟨rfl, by simpa [snocBit] using congrFun h (Fin.last n)⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  by_cases hb : b = !w i
  · rw [ite_eq_left hb]
    have hcongr : ∀ u : BitString n,
        (fourierF F u : ℂ) * (if snocBit w b = snocBit u (!u i) then 1 else 0) =
        if u = w then (fourierF F u : ℂ) else 0 := by
      intro u
      by_cases hu : u = w
      · subst hu
        rw [ite_eq_left (by simp [hb]), ite_eq_left rfl, mul_one]
      · have hne : snocBit w b ≠ snocBit u (!u i) := fun h ↦ hu ((hsnoc u).mp h).1
        rw [ite_eq_right hne, ite_eq_right hu, mul_zero]
    rw [Finset.sum_congr rfl fun u _ ↦ hcongr u, Finset.sum_ite_eq']
    simp
  · rw [ite_eq_right hb]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hne : snocBit w b ≠ snocBit u (!u i) := by
      rw [ne_eq, hsnoc u]
      rintro ⟨rfl, h⟩
      exact hb h
    simp [hne]

/-! ### Target-qubit measurement probabilities and SAC equivalence (Eq. (12)) -/

/-- Event that measuring the `(n + 1)`-qubit register yields target qubit equal to `b`. -/
def targetBitEvent (n : ℕ) (b : Bool) : Finset (BitString (n + 1)) :=
  Finset.univ.filter fun z : BitString (n + 1) ↦ z (Fin.last n) = b

/-- Probability `Pr[ε_i = 0]` of measuring `0` on the target qubit of `qsacCircuit F i`
(Eq. (12), `main.tex:407`). -/
noncomputable def qsacProbZero {n : ℕ} (F : BooleanFunction n) (i : Fin n) : ℝ :=
  measureProb ((qsacCircuit F i).run (fun _ ↦ false)) (targetBitEvent n false)

/-- Probability `Pr[ε_i = 1]` of measuring `1` on the target qubit of `qsacCircuit F i`
(Eq. (12), `main.tex:408`). -/
noncomputable def qsacProbOne {n : ℕ} (F : BooleanFunction n) (i : Fin n) : ℝ :=
  measureProb ((qsacCircuit F i).run (fun _ ↦ false)) (targetBitEvent n true)

/-- Target-qubit measurement probability formula for outcome `b`. -/
private theorem qsacProb_eq {n : ℕ} (F : BooleanFunction n) (i : Fin n) (b : Bool) :
    measureProb ((qsacCircuit F i).run (fun _ ↦ false)) (targetBitEvent n b) =
      ∑ w ∈ Finset.univ.filter (fun w : BitString n ↦ w i = !b), fourierF F w ^ 2 := by
  rw [measureProb, targetBitEvent]
  have hbij : ∑ z ∈ Finset.univ.filter (fun z : BitString (n + 1) ↦ z (Fin.last n) = b),
        ‖((qsacCircuit F i).run (fun _ ↦ false)).ofLp z‖ ^ 2 =
      ∑ w : BitString n,
        ‖((qsacCircuit F i).run (fun _ ↦ false)).ofLp (snocBit w b)‖ ^ 2 := by
    symm
    refine Finset.sum_nbij (fun w ↦ snocBit w b) ?_ ?_ ?_ ?_
    · intro w _
      simp [snocBit]
    · intro w1 _ w2 _ h
      funext j
      simpa [snocBit] using congrFun h (Fin.castSucc j)
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨Fin.init z, Finset.mem_univ _, ?_⟩
      funext j
      refine Fin.lastCases (by simp [snocBit, hz]) (fun k ↦ by simp [snocBit, Fin.init]) j
    · intro _ _
      rfl
  rw [hbij]
  have hterm : ∀ w : BitString n,
      ‖((qsacCircuit F i).run (fun _ ↦ false)).ofLp (snocBit w b)‖ ^ 2 =
        if w i = !b then fourierF F w ^ 2 else 0 := by
    intro w
    rw [qsacCircuit_run_apply]
    have hiff : b = !w i ↔ w i = !b := by cases b <;> cases w i <;> decide
    by_cases h : b = !w i
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h), Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hiff.mpr h'))]
      simp
  rw [Finset.sum_congr rfl fun w _ ↦ hterm w, ← Finset.sum_filter]

/-- Eq. (12) (`main.tex:407`): `Pr[ε_i = 0] = ∑_{w : w_i = 1} f̂(w)²`. -/
theorem qsacProbZero_eq {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    qsacProbZero F i =
      ∑ w ∈ Finset.univ.filter (fun w : BitString n ↦ w i = true), fourierF F w ^ 2 := by
  simpa [qsacProbZero] using qsacProb_eq F i false

/-- Eq. (12) (`main.tex:408`): `Pr[ε_i = 1] = ∑_{w : w_i = 0} f̂(w)²`. -/
theorem qsacProbOne_eq {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    qsacProbOne F i =
      ∑ w ∈ Finset.univ.filter (fun w : BitString n ↦ w i = false), fourierF F w ^ 2 := by
  simpa [qsacProbOne] using qsacProb_eq F i true

/-- The two target-qubit measurement probabilities sum to `1`. -/
theorem qsacProbZero_add_qsacProbOne {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    qsacProbZero F i + qsacProbOne F i = 1 := by
  rw [qsacProbZero_eq, qsacProbOne_eq, add_comm]
  exact sum_fourierF_sq_split F i

/-- Both target-qubit measurement probabilities lie in `[0, 1]`. -/
theorem qsacProbOne_mem_Icc {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    qsacProbOne F i ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact measureProb_nonneg _ _
  · have h0 : 0 ≤ qsacProbZero F i := measureProb_nonneg _ _
    linarith [qsacProbZero_add_qsacProbOne F i]

/-- Under the quantum measurement PMF `(qsacCircuit F i).measure (fun _ ↦ false)`, the expected
value `⟨ε_i⟩` of the `0/1`-valued target qubit measurement equals `qsacProbOne F i`
(`main.tex:411`). -/
theorem qsacExpect_eq_qsacProbOne {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    ∑ z : BitString (n + 1),
        (((qsacCircuit F i).measure (fun _ ↦ false) z).toReal) * bitVal ℝ (z (Fin.last n)) =
      qsacProbOne F i := by
  rw [qsacProbOne, measureProb, targetBitEvent]
  have hterm : ∀ z : BitString (n + 1),
      (((qsacCircuit F i).measure (fun _ ↦ false) z).toReal) * bitVal ℝ (z (Fin.last n)) =
        if z (Fin.last n) = true then
          ‖((qsacCircuit F i).run (fun _ ↦ false)).ofLp z‖ ^ 2
        else 0 := by
    intro z
    rw [Circuit.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _)]
    cases z (Fin.last n) <;> simp
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z, ← Finset.sum_filter]

/-- SAC characterization via QSAC (`main.tex:411`): `F` satisfies SAC iff every iteration
`i : Fin n` measures `1` on the target qubit with probability `1/2`. -/
theorem satisfiesSAC_iff_qsacProbOne_eq_half {n : ℕ} (F : BooleanFunction n) :
    SatisfiesSAC F ↔ ∀ i : Fin n, qsacProbOne F i = 1 / 2 := by
  rw [satisfiesSAC_iff_half_split]
  refine forall_congr' fun i ↦ ?_
  rw [← qsacProbOne_eq, ← qsacProbZero_eq]
  have hsum := qsacProbZero_add_qsacProbOne F i
  constructor
  · rintro ⟨h1, _⟩
    exact h1
  · intro h1
    exact ⟨h1, by linarith⟩

/-- Equivalent SAC characterization via `Pr[ε_i = 0] = 1/2`. -/
theorem satisfiesSAC_iff_qsacProbZero_eq_half {n : ℕ} (F : BooleanFunction n) :
    SatisfiesSAC F ↔ ∀ i : Fin n, qsacProbZero F i = 1 / 2 := by
  rw [satisfiesSAC_iff_qsacProbOne_eq_half]
  refine forall_congr' fun i ↦ ?_
  have hsum := qsacProbZero_add_qsacProbOne F i
  constructor <;> intro h <;> linarith

/-! ### Repaired Eq. (13) and counterexamples to literal sign / Algorithm 2 -/

/-- Repaired Eq. (13) (`main.tex:415-422`):
`f̆(e_i) = 2ⁿ (Pr[ε_i = 1] - Pr[ε_i = 0]) = 2ⁿ (2 ⟨ε_i⟩ - 1)`.
Note: the source text reverses the subtraction to `Pr[ε_i = 0] - Pr[ε_i = 1] = 1 - 2 ⟨ε_i⟩`. -/
theorem autocorr_eq_qsac_repaired {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    autocorr F (unitVec i) = (2 : ℝ) ^ n * (qsacProbOne F i - qsacProbZero F i) ∧
      autocorr F (unitVec i) = (2 : ℝ) ^ n * (2 * qsacProbOne F i - 1) := by
  have h1 : autocorr F (unitVec i) = (2 : ℝ) ^ n * (qsacProbOne F i - qsacProbZero F i) := by
    rw [autocorr_unitVec_eq_fourier_sum, sum_sign_fourierF_sq_eq_sub, ← qsacProbOne_eq,
      ← qsacProbZero_eq]
  have hsum := qsacProbZero_add_qsacProbOne F i
  refine ⟨h1, ?_⟩
  rw [h1]
  have hsub : qsacProbOne F i - qsacProbZero F i = 2 * qsacProbOne F i - 1 := by linarith
  rw [hsub]

/-- Compiling counterexample to the literal sign in Eq. (13) (`main.tex:418-420`):
for the all-zero Boolean function `F ≡ false` (`f ≡ 1`) on `n ≥ 1` variables,
`f̆(e_i) = 2ⁿ`, whereas `2ⁿ (Pr[ε_i = 0] - Pr[ε_i = 1]) = 2ⁿ (1 - 2 ⟨ε_i⟩) = -2ⁿ ≠ 2ⁿ`. -/
theorem eq_class_quant_literal_refuted {n : ℕ} (i : Fin n) :
    let F : BooleanFunction n := fun _ ↦ false
    autocorr F (unitVec i) = (2 : ℝ) ^ n ∧
      (2 : ℝ) ^ n * (qsacProbZero F i - qsacProbOne F i) = -(2 : ℝ) ^ n ∧
      autocorr F (unitVec i) ≠ (2 : ℝ) ^ n * (1 - 2 * qsacProbOne F i) := by
  intro F
  have hauto : autocorr F (unitVec i) = (2 : ℝ) ^ n := by
    rw [autocorr_eq_sum]
    simp [F, charForm_eq, Fintype.card_bool]
  have hrep := autocorr_eq_qsac_repaired F i
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine ⟨hauto, ?_, ?_⟩
  · linarith [hrep.1]
  · intro heq
    linarith [hrep.2]

/-- Compiling counterexample to literal Algorithm 2 Step 5 (`main.tex:436`), which writes
`∑_{i ∈ [n]} 2^{n-1} (1 - ⟨ε_i⟩)` without the factor of `2` multiplying `⟨ε_i⟩`: on the
`2`-variable SAC function `sacExample`, every `⟨ε_i⟩ = 1/2`, yet this literal expression evaluates
to `2 ≠ 0`. -/
theorem algo2_step5_literal_refuted :
    let F : BooleanFunction 2 := sacExample (n := 2) le_rfl
    SatisfiesSAC F ∧
      (∑ i : Fin 2, (2 : ℝ) ^ (2 - 1) * (1 - qsacProbOne F i)) = 2 := by
  intro F
  have hsac : SatisfiesSAC F := satisfiesSAC_sacExample (n := 2) le_rfl
  refine ⟨hsac, ?_⟩
  have hp := (satisfiesSAC_iff_qsacProbOne_eq_half F).mp hsac
  simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

end Papers.arxiv_2211_15356
