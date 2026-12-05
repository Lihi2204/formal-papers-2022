module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jin, Nana Liu, Yue Yu, "Quantum
   simulation of partial differential equations via Schrodingerisation", arXiv:2212.13969,
   https://arxiv.org/abs/2212.13969, DOI: https://doi.org/10.1103/PhysRevLett.133.230602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Papers.arxiv_2212_13969.OracleModel
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Two-Qubit Quantum Circuits and Unary State Preparation

This module constructs elementary 1- and 2-qubit quantum circuit building blocks needed for
sparse Hamiltonian simulation (Lemma 2, `eq:lemmasimulation`, `main.tex:130-133`) and
Schrödingerisation state preparation (Theorems 3–4, `main.tex:166-170, 208-210`, Appendix B):

## Main definitions

* `Papers.arxiv_2212_13969.gateRY`, `Papers.arxiv_2212_13969.gatePhase`,
  `Papers.arxiv_2212_13969.gateGlobalPhase`, `Papers.arxiv_2212_13969.gateSqrtX`,
  `Papers.arxiv_2212_13969.gateSwap`: elementary 1- and 2-qubit unitaries in `Cslib.Quantum.Gate`.
* `Papers.arxiv_2212_13969.ccGateCircuit`, `Papers.arxiv_2212_13969.toffoliCircuit`,
  `Papers.arxiv_2212_13969.cswapCircuit`, `Papers.arxiv_2212_13969.mcGateCircuit`:
  Barenco 5-gate doubly-controlled unitaries, 7-gate Fredkin controlled-SWAP, and clean-ancilla
  linear-size multi-controlled gates over 1- and 2-qubit gates.
* `Papers.arxiv_2212_13969.preparePrefixUnaryCircuit`: `L`-gate elementary circuit preparing
  any prefix-ones unary state `∑_k √(w_k) |1^k 0^{L-k}⟩`.

## Main results

* `Papers.arxiv_2212_13969.ccGateCircuit_eval_ket`,
  `Papers.arxiv_2212_13969.toffoliCircuit_eval_ket`,
  `Papers.arxiv_2212_13969.cswapCircuit_eval_ket`,
  `Papers.arxiv_2212_13969.mcGateCircuit_eval_ket`: exact computational-basis semantics of
  all multi-controlled circuit gadgets.
* `Papers.arxiv_2212_13969.preparePrefixUnaryCircuit_eval_ket`: exact output of the
  `L`-gate prefix-ones unary state preparation circuit.
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder

/-! ### Elementary 1- and 2-qubit gates and helpers -/

/-- One-qubit rotation `RY` mapping `|0⟩ ↦ α|0⟩ + β|1⟩` and `|1⟩ ↦ -β|0⟩ + α|1⟩` for
`α, β ∈ ℝ` with `α² + β² = 1`. -/
noncomputable def gateRY (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
    match y 0, x 0 with
    | false, false => (α : ℂ)
    | true, false => (β : ℂ)
    | false, true => (-β : ℂ)
    | true, true => (α : ℂ), by
    change _ ∈ unitaryGroup (Fin 1 → Bool) ℂ
    rw [mem_unitaryGroup_iff]
    ext y x
    have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
        ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ false) + f (fun _ ↦ true) := by
      intro f
      have h1 := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b ↦ f (fun _ ↦ b))
        (fun z ↦ by congr 1; ext i; fin_cases i; rfl)
      rw [h1, Fintype.sum_bool, add_comm]
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, hsum]
    have hc : (α : ℂ) ^ 2 + (β : ℂ) ^ 2 = 1 := by exact_mod_cast h
    have hyx : (y = x) ↔ (y 0 = x 0) :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
    simp only [hyx]
    cases hy0 : y 0 <;> cases hx0 : x 0 <;> simp
    · linear_combination hc
    · ring
    · ring
    · linear_combination hc⟩

theorem gateRY_apply (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) (y x : Fin 1 → Bool) :
    (gateRY α β h : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      match y 0, x 0 with
      | false, false => (α : ℂ)
      | true, false => (β : ℂ)
      | false, true => (-β : ℂ)
      | true, true => (α : ℂ) := by rfl

/-- One-qubit phase gate `diag(1, e^{i θ})`. -/
noncomputable def gatePhase (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
    if y = x then (if x 0 then Complex.exp (Complex.I * (θ : ℂ)) else 1) else 0, by
    change _ ∈ unitaryGroup (Fin 1 → Bool) ℂ
    rw [mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        cases hy0 : y 0
        · simp
        · simp only [↓reduceIte]
          rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
            ← Complex.exp_add]
          simp
      · have hxy : x ≠ y := Ne.symm hyx
        simp [hyx, hxy]
    · intro z _ hzy
      have hyz : y ≠ z := Ne.symm hzy
      simp [hyz]
    · intro h; exact absurd (Finset.mem_univ y) h⟩

theorem gatePhase_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gatePhase θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then (if x 0 then Complex.exp (Complex.I * (θ : ℂ)) else 1) else 0 := by rfl

theorem gatePhase_mul (θ₁ θ₂ : ℝ) : gatePhase θ₁ * gatePhase θ₂ = gatePhase (θ₁ + θ₂) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, gatePhase_apply, mul_ite, mul_zero, ite_mul,
    zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  split_ifs with hx0 hyx
  · rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rfl
  · simp
  · rfl

theorem gatePhase_pi : gatePhase Real.pi = Gate.pauliZ := by
  apply Subtype.ext
  ext y x
  have hyx : (y = x) ↔ (y 0 = x 0) :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  simp only [gatePhase_apply, Gate.pauliZ_apply, hyx]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  rw [mul_comm, Complex.exp_pi_mul_I]

/-- One-qubit global phase gate `e^{i θ} • I`. -/
noncomputable def gateGlobalPhase (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦ if y = x then Complex.exp (Complex.I * (θ : ℂ)) else 0, by
    change _ ∈ unitaryGroup (Fin 1 → Bool) ℂ
    rw [mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          ← Complex.exp_add]
        simp
      · have hxy : x ≠ y := Ne.symm hyx
        simp [hyx, hxy]
    · intro z _ hzy
      have hyz : y ≠ z := Ne.symm hzy
      simp [hyz]
    · intro h; exact absurd (Finset.mem_univ y) h⟩

theorem gateGlobalPhase_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateGlobalPhase θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then Complex.exp (Complex.I * (θ : ℂ)) else 0 := by rfl

/-- Principal square root of the Pauli-X (NOT) gate: `V = (1/2) [[1+i, 1-i], [1-i, 1+i]]`,
satisfying `V * V = Gate.not`. -/
noncomputable def gateSqrtX : Gate 1 :=
  ⟨Matrix.of fun y x ↦
    if y 0 = x 0 then ((1 + Complex.I) / 2) else ((1 - Complex.I) / 2), by
    change _ ∈ unitaryGroup (Fin 1 → Bool) ℂ
    rw [mem_unitaryGroup_iff]
    ext y x
    have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
        ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ false) + f (fun _ ↦ true) := by
      intro f
      have h1 := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b ↦ f (fun _ ↦ b))
        (fun z ↦ by congr 1; ext i; fin_cases i; rfl)
      rw [h1, Fintype.sum_bool, add_comm]
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, hsum]
    have hyx : (y = x) ↔ (y 0 = x 0) :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
    simp only [hyx]
    cases hy0 : y 0 <;> cases hx0 : x 0 <;>
      simp <;> ring_nf <;> rw [Complex.I_sq] <;> ring⟩

theorem gateSqrtX_mul_self : gateSqrtX * gateSqrtX = Gate.not := by
  apply Subtype.ext
  ext y x
  have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
      ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    intro f
    have h1 := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b ↦ f (fun _ ↦ b))
      (fun z ↦ by congr 1; ext i; fin_cases i; rfl)
    rw [h1, Fintype.sum_bool, add_comm]
  simp only [Submonoid.coe_mul, Matrix.mul_apply, hsum, gateSqrtX, Matrix.of_apply, Gate.not_apply]
  have hyx : (y = fun _ ↦ !x 0) ↔ (y 0 = !x 0) :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  simp only [hyx]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;>
    simp <;> ring_nf <;> rw [Complex.I_sq] <;> ring

/-- Two-qubit SWAP gate exchanging wires `0` and `1`. -/
noncomputable def gateSwap : Gate 2 :=
  Gate.ofPerm (Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl Bool))

theorem gateSwap_apply (y x : Fin 2 → Bool) :
    (gateSwap : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 0 = x 1 ∧ y 1 = x 0 then 1 else 0 := by
  simp only [gateSwap, Gate.ofPerm_apply]
  have heq : (y = Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl Bool) x) ↔
      (y 0 = x 1 ∧ y 1 = x 0) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp [Equiv.arrowCongr_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  simp only [heq]

/-- Wire embedding for a 1-qubit gate placed on wire `w`. -/
def wire1 {n : ℕ} (w : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ w, fun a b _ ↦ by fin_cases a; fin_cases b; rfl⟩

/-- Wire embedding for a 2-qubit gate placed on distinct wires `w₀, w₁`. -/
def wire2 {n : ℕ} (w₀ w₁ : Fin n) (h : w₀ ≠ w₁) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then w₀ else w₁, fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all⟩

/-- Elementary 1-qubit step on wire `w` (0 queries, 1 gate). -/
def elem1 {oracles : Set (Σ k, Gate k)} {n : ℕ} (U : Gate 1) (w : Fin n) :
    OracleCircuit oracles n :=
  [.elem ⟨1, U, wire1 w⟩ (show (1 : ℕ) ≤ 2 by omega)]

/-- Elementary 2-qubit step on distinct wires `w₀, w₁` (0 queries, 1 gate). -/
def elem2 {oracles : Set (Σ k, Gate k)} {n : ℕ} (U : Gate 2) (w₀ w₁ : Fin n) (h : w₀ ≠ w₁) :
    OracleCircuit oracles n :=
  [.elem ⟨2, U, wire2 w₀ w₁ h⟩ (show (2 : ℕ) ≤ 2 by omega)]

@[simp]
theorem queryCount_elem1 {oracles : Set (Σ k, Gate k)} {n : ℕ} (U : Gate 1) (w : Fin n) :
    OracleCircuit.queryCount (elem1 (oracles := oracles) U w) = 0 := by simp [elem1]

@[simp]
theorem gateCount_elem1 {oracles : Set (Σ k, Gate k)} {n : ℕ} (U : Gate 1) (w : Fin n) :
    OracleCircuit.gateCount (elem1 (oracles := oracles) U w) = 1 := by simp [elem1]

@[simp]
theorem queryCount_elem2 {oracles : Set (Σ k, Gate k)} {n : ℕ} (U : Gate 2) (w₀ w₁ : Fin n)
    (h : w₀ ≠ w₁) :
    OracleCircuit.queryCount (elem2 (oracles := oracles) U w₀ w₁ h) = 0 := by simp [elem2]

@[simp]
theorem gateCount_elem2 {oracles : Set (Σ k, Gate k)} {n : ℕ} (U : Gate 2) (w₀ w₁ : Fin n)
    (h : w₀ ≠ w₁) :
    OracleCircuit.gateCount (elem2 (oracles := oracles) U w₀ w₁ h) = 1 := by simp [elem2]

/-- Action of a placed 1-qubit gate on a computational basis state `|x⟩`. -/
theorem elem1_eval_ket {oracles : Set (Σ k, Gate k)} {n : ℕ} (U : Gate 1) (w : Fin n)
    (x : Fin n → Bool) :
    OracleCircuit.eval (elem1 (oracles := oracles) U w) (ket x) =
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ x w) •
        ket (Function.update x w false) +
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ x w) •
        ket (Function.update x w true) := by
  ext y
  simp only [elem1, OracleCircuit.eval_singleton_elem, PlacedGate.eval_ket_apply,
    PlacedGate.matrix_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, ket_apply]
  change (if ∀ j, (¬ ∃ _ : Fin 1, w = j) → y j = x j then
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y w) (fun _ ↦ x w) else 0) = _
  by_cases hoff : ∀ j : Fin n, (¬ ∃ _ : Fin 1, w = j) → y j = x j
  · simp only [eq_true hoff, ↓reduceIte]
    have heq_f : (y = Function.update x w false) ↔ y w = false := by
      constructor
      · intro h; rw [h, Function.update_self]
      · intro hw; ext j
        by_cases hj : j = w
        · subst hj; simp [hw]
        · rw [Function.update_of_ne hj]; exact hoff j (by rintro ⟨_, rfl⟩; exact hj rfl)
    have heq_t : (y = Function.update x w true) ↔ y w = true := by
      constructor
      · intro h; rw [h, Function.update_self]
      · intro hw; ext j
        by_cases hj : j = w
        · subst hj; simp [hw]
        · rw [Function.update_of_ne hj]; exact hoff j (by rintro ⟨_, rfl⟩; exact hj rfl)
    simp only [heq_f, heq_t]
    cases hyw : y w <;> simp
  · simp only [eq_false hoff, ↓reduceIte]
    have hne_f : y ≠ Function.update x w false := by
      intro h; apply hoff; intro j hj; rw [h, Function.update_of_ne]
      intro hjw; exact hj ⟨0, hjw.symm⟩
    have hne_t : y ≠ Function.update x w true := by
      intro h; apply hoff; intro j hj; rw [h, Function.update_of_ne]
      intro hjw; exact hj ⟨0, hjw.symm⟩
    simp [hne_f, hne_t]

/-- Action of a placed `CNOT` gate on a computational basis state `|x⟩`. -/
theorem elem2_cnot_eval_ket {oracles : Set (Σ k, Gate k)} {n : ℕ} (c t : Fin n) (h : c ≠ t)
    (x : Fin n → Bool) :
    OracleCircuit.eval (elem2 (oracles := oracles) Gate.cnot c t h) (ket x) =
      ket (Function.update x t (x t ^^ x c)) := by
  ext y
  simp only [elem2, OracleCircuit.eval_singleton_elem, PlacedGate.eval_ket_apply,
    PlacedGate.matrix_apply, Gate.cnot_apply, ket_apply]
  change (if ∀ j, (¬ ∃ i : Fin 2, (if i = 0 then c else t) = j) → y j = x j then
      if (y ∘ fun i : Fin 2 ↦ if i = 0 then c else t) =
        Function.update (x ∘ fun i : Fin 2 ↦ if i = 0 then c else t) 1
          ((x ∘ fun i : Fin 2 ↦ if i = 0 then c else t) 1 ^^
            (x ∘ fun i : Fin 2 ↦ if i = 0 then c else t) 0) then (1 : ℂ) else 0 else 0) = _
  have hiff : (∀ j, (¬ ∃ i : Fin 2, (if i = 0 then c else t) = j) → y j = x j) ∧
      ((y ∘ fun i : Fin 2 ↦ if i = 0 then c else t) =
        Function.update (x ∘ fun i : Fin 2 ↦ if i = 0 then c else t) 1
          ((x ∘ fun i : Fin 2 ↦ if i = 0 then c else t) 1 ^^
            (x ∘ fun i : Fin 2 ↦ if i = 0 then c else t) 0)) ↔
      y = Function.update x t (x t ^^ x c) := by
    constructor
    · rintro ⟨hoff, hon⟩
      have h0 := congrFun hon 0
      have h1 := congrFun hon 1
      simp only [Function.comp_apply, ↓reduceIte,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Function.update_self, show (1 : Fin 2) ≠ 0 by decide] at h0 h1
      ext j
      by_cases hjc : j = c
      · subst hjc; rw [Function.update_of_ne h, h0]
      · by_cases hjt : j = t
        · subst hjt; rw [Function.update_self, h1]
        · rw [Function.update_of_ne hjt]
          exact hoff j fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all
    · rintro rfl
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · rw [Function.update_of_ne]
        intro hjt; exact hj ⟨1, by simp [hjt]⟩
      · ext i
        fin_cases i
        · simp [Function.update_of_ne h]
        · simp
  by_cases h1 : ∀ j, (¬ ∃ i : Fin 2, (if i = 0 then c else t) = j) → y j = x j
  · by_cases h2 : (y ∘ fun i : Fin 2 ↦ if i = 0 then c else t) =
        Function.update (x ∘ fun i : Fin 2 ↦ if i = 0 then c else t) 1
          ((x ∘ fun i : Fin 2 ↦ if i = 0 then c else t) 1 ^^
            (x ∘ fun i : Fin 2 ↦ if i = 0 then c else t) 0)
    · simp only [eq_true h1, eq_true h2, eq_true (hiff.mp ⟨h1, h2⟩), ↓reduceIte]
    · have hne : y ≠ Function.update x t (x t ^^ x c) := fun heq ↦ h2 (hiff.mpr heq).2
      simp only [eq_true h1, eq_false h2, eq_false hne, ↓reduceIte]
  · have hne : y ≠ Function.update x t (x t ^^ x c) := fun heq ↦ h1 (hiff.mpr heq).1
    simp only [eq_false h1, eq_false hne, ↓reduceIte]

/-- Action of a placed controlled 1-qubit gate `C-V(c, t)` on a computational basis state `|x⟩`. -/
theorem elem2_controlled_eval_ket {oracles : Set (Σ k, Gate k)} {n : ℕ} (V : Gate 1)
    (c t : Fin n) (h : c ≠ t) (x : Fin n → Bool) :
    OracleCircuit.eval (elem2 (oracles := oracles) (Gate.controlled V) c t h) (ket x) =
      if x c then OracleCircuit.eval (elem1 (oracles := oracles) V t) (ket x) else ket x := by
  ext y
  rw [elem1_eval_ket]
  simp only [elem2, OracleCircuit.eval_singleton_elem, PlacedGate.eval_ket_apply,
    PlacedGate.matrix_apply, Gate.controlled_apply]
  change (if ∀ j, (¬ ∃ i : Fin 2, (if i = 0 then c else t) = j) → y j = x j then
      if y c = x c then
        if x c = true then
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y t) (fun _ ↦ x t)
        else if y t = x t then 1 else 0
      else 0 else 0) = _
  by_cases hxc : x c = true
  · simp only [hxc, ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ket_apply]
    by_cases hoff : ∀ j, (¬ ∃ i : Fin 2, (if i = 0 then c else t) = j) → y j = x j
    · by_cases hyc : y c = true
      · simp only [eq_true hoff, hyc, ↓reduceIte]
        have heq_f : (y = Function.update x t false) ↔ y t = false := by
          constructor
          · intro he; rw [he, Function.update_self]
          · intro ht; ext j
            by_cases hjt : j = t
            · subst hjt; simp [ht]
            · rw [Function.update_of_ne hjt]
              by_cases hjc : j = c
              · subst hjc; rw [hyc, hxc]
              · exact hoff j fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all
        have heq_t : (y = Function.update x t true) ↔ y t = true := by
          constructor
          · intro he; rw [he, Function.update_self]
          · intro ht; ext j
            by_cases hjt : j = t
            · subst hjt; simp [ht]
            · rw [Function.update_of_ne hjt]
              by_cases hjc : j = c
              · subst hjc; rw [hyc, hxc]
              · exact hoff j fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all
        simp only [heq_f, heq_t]
        cases hyt : y t <;> simp
      · simp only [eq_true hoff, eq_false hyc, ↓reduceIte]
        have hne_f : y ≠ Function.update x t false := by
          intro he; apply hyc; rw [he, Function.update_of_ne h, hxc]
        have hne_t : y ≠ Function.update x t true := by
          intro he; apply hyc; rw [he, Function.update_of_ne h, hxc]
        simp [hne_f, hne_t]
    · simp only [eq_false hoff, ↓reduceIte]
      have hne_f : y ≠ Function.update x t false := by
        intro he; apply hoff; intro j hj; rw [he, Function.update_of_ne]
        intro hjt; exact hj ⟨1, by simp [hjt]⟩
      have hne_t : y ≠ Function.update x t true := by
        intro he; apply hoff; intro j hj; rw [he, Function.update_of_ne]
        intro hjt; exact hj ⟨1, by simp [hjt]⟩
      simp [hne_f, hne_t]
  · have hxcf : x c = false := Bool.eq_false_iff.mpr hxc
    simp only [hxcf, Bool.false_eq_true, ↓reduceIte, ket_apply]
    have hiff : (∀ j, (¬ ∃ i : Fin 2, (if i = 0 then c else t) = j) → y j = x j) ∧
        y c = false ∧ y t = x t ↔ y = x := by
      constructor
      · rintro ⟨hoff, hyc, hyt⟩
        ext j
        by_cases hjc : j = c
        · subst hjc; rw [hyc, hxcf]
        · by_cases hjt : j = t
          · subst hjt; exact hyt
          · exact hoff j fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all
      · rintro rfl
        exact ⟨fun _ _ ↦ rfl, hxcf, rfl⟩
    by_cases h1 : ∀ j, (¬ ∃ i : Fin 2, (if i = 0 then c else t) = j) → y j = x j
    · by_cases hyc : y c = false
      · by_cases hyt : y t = x t
        · simp only [eq_true h1, eq_true hyc, eq_true hyt, eq_true (hiff.mp ⟨h1, hyc, hyt⟩),
            ↓reduceIte]
        · have hne : y ≠ x := fun heq ↦ hyt (hiff.mpr heq).2.2
          simp only [eq_true h1, eq_true hyc, eq_false hyt, eq_false hne, ↓reduceIte]
      · have hne : y ≠ x := fun heq ↦ hyc (hiff.mpr heq).2.1
        simp only [eq_true h1, eq_false hyc, eq_false hne, ↓reduceIte]
    · have hne : y ≠ x := fun heq ↦ h1 (hiff.mpr heq).1
      simp only [eq_false h1, eq_false hne, ↓reduceIte]

/-- Action of a placed `SWAP` gate on a computational basis state `|x⟩`. -/
theorem elem2_swap_eval_ket {oracles : Set (Σ k, Gate k)} {n : ℕ} (w₀ w₁ : Fin n) (h : w₀ ≠ w₁)
    (x : Fin n → Bool) :
    OracleCircuit.eval (elem2 (oracles := oracles) gateSwap w₀ w₁ h) (ket x) =
      ket (Function.update (Function.update x w₀ (x w₁)) w₁ (x w₀)) := by
  ext y
  simp only [elem2, OracleCircuit.eval_singleton_elem, PlacedGate.eval_ket_apply,
    PlacedGate.matrix_apply, gateSwap_apply, ket_apply]
  change (if ∀ j, (¬ ∃ i : Fin 2, (if i = 0 then w₀ else w₁) = j) → y j = x j then
      if y w₀ = x w₁ ∧ y w₁ = x w₀ then (1 : ℂ) else 0 else 0) = _
  have hiff : (∀ j, (¬ ∃ i : Fin 2, (if i = 0 then w₀ else w₁) = j) → y j = x j) ∧
      (y w₀ = x w₁ ∧ y w₁ = x w₀) ↔
      y = Function.update (Function.update x w₀ (x w₁)) w₁ (x w₀) := by
    constructor
    · rintro ⟨hoff, h0, h1⟩
      ext j
      by_cases hj1 : j = w₁
      · subst hj1; simp [h1]
      · by_cases hj0 : j = w₀
        · subst hj0; rw [Function.update_of_ne hj1, Function.update_self, h0]
        · rw [Function.update_of_ne hj1, Function.update_of_ne hj0]
          exact hoff j fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all
    · rintro rfl
      refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
      · rw [Function.update_of_ne, Function.update_of_ne]
        · intro hj0; exact hj ⟨0, by simp [hj0]⟩
        · intro hj1; exact hj ⟨1, by simp [hj1]⟩
      · rw [Function.update_of_ne h, Function.update_self]
      · rw [Function.update_self]
  by_cases h1 : ∀ j, (¬ ∃ i : Fin 2, (if i = 0 then w₀ else w₁) = j) → y j = x j
  · by_cases h2 : y w₀ = x w₁ ∧ y w₁ = x w₀
    · simp only [eq_true h1, eq_true h2, eq_true (hiff.mp ⟨h1, h2⟩), ↓reduceIte]
    · have hne : y ≠ Function.update (Function.update x w₀ (x w₁)) w₁ (x w₀) :=
        fun heq ↦ h2 (hiff.mpr heq).2
      simp only [eq_true h1, eq_false h2, eq_false hne, ↓reduceIte]
  · have hne : y ≠ Function.update (Function.update x w₀ (x w₁)) w₁ (x w₀) :=
      fun heq ↦ h1 (hiff.mpr heq).1
    simp only [eq_false h1, eq_false hne, ↓reduceIte]

/-! ### Barenco 5-gate doubly-controlled gate, Toffoli, Fredkin, and multi-controlled gates -/

/-- **Barenco 5-gate doubly-controlled unitary `CC-U(c₁, c₂, t)`** for any 1-qubit gate `U = V²`:
uses exactly 5 two-qubit gates and 0 oracle queries. -/
noncomputable def ccGateCircuit {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (V : Gate 1) (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    OracleCircuit oracles n :=
  elem2 (Gate.controlled V) c₁ t h₁t ++
  elem2 Gate.cnot c₁ c₂ h₁₂ ++
  elem2 (Gate.controlled V⁻¹) c₂ t h₂t ++
  elem2 Gate.cnot c₁ c₂ h₁₂ ++
  elem2 (Gate.controlled V) c₂ t h₂t

@[simp]
theorem queryCount_ccGateCircuit {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (V : Gate 1) (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    OracleCircuit.queryCount (ccGateCircuit (oracles := oracles) V c₁ c₂ t h₁₂ h₁t h₂t) = 0 := by
  simp [ccGateCircuit]

@[simp]
theorem gateCount_ccGateCircuit {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (V : Gate 1) (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    OracleCircuit.gateCount (ccGateCircuit (oracles := oracles) V c₁ c₂ t h₁₂ h₁t h₂t) = 5 := by
  simp [ccGateCircuit]

/-- Helper: applying two 1-qubit gates on the same wire `t` composes their matrices. -/
private theorem elem1_eval_comp {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (U V : Gate 1) (w : Fin n) (ψ : Qubits n) :
    OracleCircuit.eval (elem1 (oracles := oracles) U w)
      (OracleCircuit.eval (elem1 (oracles := oracles) V w) ψ) =
    OracleCircuit.eval (elem1 (oracles := oracles) (U * V) w) ψ := by
  simp only [elem1, OracleCircuit.eval_singleton_elem, PlacedGate.eval, PlacedGate.matrix,
    ← unitaryEquiv_mul, map_mul]

/-- Helper: `elem1 1 w` acts as the identity on any vector `ψ`. -/
private theorem elem1_one_eval {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (w : Fin n) (ψ : Qubits n) :
    OracleCircuit.eval (elem1 (oracles := oracles) 1 w) ψ = ψ := by
  simp [elem1, OracleCircuit.eval_singleton_elem, PlacedGate.eval, PlacedGate.matrix]

/-- Helper: `C-V(c, t)` commutes past a 1-qubit operation on wire `t` when `x c` is fixed. -/
private theorem elem2_controlled_eval_elem1_ket {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (V W : Gate 1) (c t : Fin n) (h : c ≠ t) (x : Fin n → Bool) :
    OracleCircuit.eval (elem2 (oracles := oracles) (Gate.controlled V) c t h)
      (OracleCircuit.eval (elem1 (oracles := oracles) W t) (ket x)) =
      if x c then OracleCircuit.eval (elem1 (oracles := oracles) (V * W) t) (ket x)
      else OracleCircuit.eval (elem1 (oracles := oracles) W t) (ket x) := by
  rw [elem1_eval_ket, map_add, map_smul, map_smul,
    elem2_controlled_eval_ket, elem2_controlled_eval_ket,
    Function.update_of_ne h, Function.update_of_ne h]
  split_ifs with hxc
  · rw [← map_smul, ← map_smul, ← map_add, ← elem1_eval_ket, elem1_eval_comp]
  · rfl

/-- Helper: `CNOT(c₁, c₂)` commutes with a 1-qubit operation on wire `t` (`t ≠ c₁, c₂`). -/
private theorem elem2_cnot_eval_elem1_ket {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (W : Gate 1) (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)
    (x : Fin n → Bool) :
    OracleCircuit.eval (elem2 (oracles := oracles) Gate.cnot c₁ c₂ h₁₂)
      (OracleCircuit.eval (elem1 (oracles := oracles) W t) (ket x)) =
      OracleCircuit.eval (elem1 (oracles := oracles) W t)
        (ket (Function.update x c₂ (x c₂ ^^ x c₁))) := by
  rw [elem1_eval_ket, map_add, map_smul, map_smul, elem2_cnot_eval_ket, elem2_cnot_eval_ket,
    elem1_eval_ket]
  have hf1 : Function.update x t false c₂ = x c₂ := Function.update_of_ne h₂t _ _
  have hf2 : Function.update x t false c₁ = x c₁ := Function.update_of_ne h₁t _ _
  have ht1 : Function.update x t true c₂ = x c₂ := Function.update_of_ne h₂t _ _
  have ht2 : Function.update x t true c₁ = x c₁ := Function.update_of_ne h₁t _ _
  have hxt : Function.update x c₂ (x c₂ ^^ x c₁) t = x t := Function.update_of_ne h₂t.symm _ _
  rw [hf1, hf2, ht1, ht2, hxt, Function.update_comm h₂t.symm, Function.update_comm h₂t.symm]

/-- **Exact basis semantics of `ccGateCircuit`**: applies `V²` on wire `t` iff `x c₁ = true`
and `x c₂ = true`, leaving all other basis states unchanged. -/
theorem ccGateCircuit_eval_ket {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (V : Gate 1) (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)
    (x : Fin n → Bool) :
    OracleCircuit.eval (ccGateCircuit (oracles := oracles) V c₁ c₂ t h₁₂ h₁t h₂t) (ket x) =
      if x c₁ && x c₂ then OracleCircuit.eval (elem1 (oracles := oracles) (V * V) t) (ket x)
      else ket x := by
  unfold ccGateCircuit
  simp only [OracleCircuit.eval_append]
  cases hc1 : x c₁ <;> cases hc2 : x c₂
  · have huf : Function.update x c₂ false = x := Function.update_eq_self_iff.mpr hc2.symm
    simp [elem2_controlled_eval_ket, elem2_cnot_eval_ket, hc1, hc2, huf]
  · have hut : Function.update x c₂ true = x := Function.update_eq_self_iff.mpr hc2.symm
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, elem2_controlled_eval_ket, hc1,
      elem2_cnot_eval_ket, hc2, Bool.xor_false, hut]
    rw [elem2_cnot_eval_elem1_ket V⁻¹ c₁ c₂ t h₁₂ h₁t h₂t x, hc1, hc2, Bool.xor_false, hut,
      elem2_controlled_eval_elem1_ket, hc2]
    simp [elem1_one_eval]
  · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    have huf : Function.update x c₂ false = x := Function.update_eq_self_iff.mpr hc2.symm
    have hflip : Function.update (Function.update x c₂ true) c₂
        (Function.update x c₂ true c₂ ^^ Function.update x c₂ true c₁) = x := by
      rw [Function.update_self, Function.update_of_ne h₁₂, hc1, Function.update_idem]
      exact huf
    rw [elem2_controlled_eval_ket, hc1]
    simp only [↓reduceIte]
    rw [elem2_cnot_eval_elem1_ket V c₁ c₂ t h₁₂ h₁t h₂t x, hc2, hc1]
    change OracleCircuit.eval (elem2 (Gate.controlled V) c₂ t h₂t)
      (OracleCircuit.eval (elem2 Gate.cnot c₁ c₂ h₁₂)
        (OracleCircuit.eval (elem2 (Gate.controlled V⁻¹) c₂ t h₂t)
          (OracleCircuit.eval (elem1 V t) (ket (Function.update x c₂ true))))) = ket x
    rw [elem2_controlled_eval_elem1_ket, Function.update_self]
    simp only [↓reduceIte, inv_mul_cancel]
    rw [elem2_cnot_eval_elem1_ket 1 c₁ c₂ t h₁₂ h₁t h₂t, hflip, elem1_one_eval,
      elem2_controlled_eval_ket, hc2]
    simp
  · simp only [Bool.true_and, ↓reduceIte]
    have hut : Function.update x c₂ true = x := Function.update_eq_self_iff.mpr hc2.symm
    have hflip : Function.update (Function.update x c₂ false) c₂
        (Function.update x c₂ false c₂ ^^ Function.update x c₂ false c₁) = x := by
      rw [Function.update_self, Function.update_of_ne h₁₂, hc1, Function.update_idem]
      exact hut
    rw [elem2_controlled_eval_ket, hc1]
    simp only [↓reduceIte]
    rw [elem2_cnot_eval_elem1_ket V c₁ c₂ t h₁₂ h₁t h₂t x, hc2, hc1]
    change OracleCircuit.eval (elem2 (Gate.controlled V) c₂ t h₂t)
      (OracleCircuit.eval (elem2 Gate.cnot c₁ c₂ h₁₂)
        (OracleCircuit.eval (elem2 (Gate.controlled V⁻¹) c₂ t h₂t)
          (OracleCircuit.eval (elem1 V t) (ket (Function.update x c₂ false))))) =
      OracleCircuit.eval (elem1 (V * V) t) (ket x)
    rw [elem2_controlled_eval_elem1_ket, Function.update_self]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [elem2_cnot_eval_elem1_ket V c₁ c₂ t h₁₂ h₁t h₂t, hflip,
      elem2_controlled_eval_elem1_ket, hc2]
    simp

/-- Action of a placed Pauli-`X` (`Gate.not`) gate on a basis state `|x⟩`. -/
theorem elem1_not_eval_ket {oracles : Set (Σ k, Gate k)} {n : ℕ} (w : Fin n) (x : Fin n → Bool) :
    OracleCircuit.eval (elem1 (oracles := oracles) Gate.not w) (ket x) =
      ket (Function.update x w (!x w)) := by
  rw [elem1_eval_ket]
  simp only [Gate.not_apply]
  cases hxw : x w <;> simp [funext_iff]

/-- **Toffoli (CCX) circuit** in exactly 5 two-qubit gates. -/
noncomputable def toffoliCircuit {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    OracleCircuit oracles n :=
  ccGateCircuit gateSqrtX c₁ c₂ t h₁₂ h₁t h₂t

@[simp]
theorem queryCount_toffoliCircuit {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    OracleCircuit.queryCount (toffoliCircuit (oracles := oracles) c₁ c₂ t h₁₂ h₁t h₂t) = 0 := by
  simp [toffoliCircuit]

@[simp]
theorem gateCount_toffoliCircuit {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    OracleCircuit.gateCount (toffoliCircuit (oracles := oracles) c₁ c₂ t h₁₂ h₁t h₂t) = 5 := by
  simp [toffoliCircuit]

theorem toffoliCircuit_eval_ket {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)
    (x : Fin n → Bool) :
    OracleCircuit.eval (toffoliCircuit (oracles := oracles) c₁ c₂ t h₁₂ h₁t h₂t) (ket x) =
      ket (Function.update x t (x t ^^ (x c₁ && x c₂))) := by
  unfold toffoliCircuit
  rw [ccGateCircuit_eval_ket, gateSqrtX_mul_self]
  cases h : x c₁ && x c₂
  · simp
  · simp only [↓reduceIte, Bool.xor_true]
    rw [elem1_eval_ket]
    simp only [Gate.not_apply]
    cases hxt : x t <;> simp [funext_iff]

/-- **Fredkin (controlled-SWAP) circuit** in exactly 7 two-qubit gates. -/
noncomputable def cswapCircuit {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (c t₁ t₂ : Fin n) (hc1 : c ≠ t₁) (hc2 : c ≠ t₂) (h12 : t₁ ≠ t₂) :
    OracleCircuit oracles n :=
  elem2 Gate.cnot t₂ t₁ h12.symm ++
  toffoliCircuit c t₁ t₂ hc1 hc2 h12 ++
  elem2 Gate.cnot t₂ t₁ h12.symm

@[simp]
theorem queryCount_cswapCircuit {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (c t₁ t₂ : Fin n) (hc1 : c ≠ t₁) (hc2 : c ≠ t₂) (h12 : t₁ ≠ t₂) :
    OracleCircuit.queryCount (cswapCircuit (oracles := oracles) c t₁ t₂ hc1 hc2 h12) = 0 := by
  simp [cswapCircuit, toffoliCircuit]

@[simp]
theorem gateCount_cswapCircuit {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (c t₁ t₂ : Fin n) (hc1 : c ≠ t₁) (hc2 : c ≠ t₂) (h12 : t₁ ≠ t₂) :
    OracleCircuit.gateCount (cswapCircuit (oracles := oracles) c t₁ t₂ hc1 hc2 h12) = 7 := by
  simp [cswapCircuit, toffoliCircuit]

theorem cswapCircuit_eval_ket {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (c t₁ t₂ : Fin n) (hc1 : c ≠ t₁) (hc2 : c ≠ t₂) (h12 : t₁ ≠ t₂) (x : Fin n → Bool) :
    OracleCircuit.eval (cswapCircuit (oracles := oracles) c t₁ t₂ hc1 hc2 h12) (ket x) =
      if x c then ket (Function.update (Function.update x t₁ (x t₂)) t₂ (x t₁)) else ket x := by
  unfold cswapCircuit
  simp only [OracleCircuit.eval_append, elem2_cnot_eval_ket, toffoliCircuit_eval_ket]
  cases hxc : x c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    ext j
    by_cases hj1 : j = t₁
    · subst hj1
      simp only [Function.update_self, Function.update_of_ne h12, Function.update_of_ne h12.symm,
        Function.update_of_ne hc1, hxc, Bool.false_and, Bool.xor_false]
      cases x j <;> cases x t₂ <;> rfl
    · by_cases hj2 : j = t₂
      · subst hj2
        simp [Function.update_of_ne h12.symm, Function.update_of_ne hc1, hxc]
      · simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
  · simp only [↓reduceIte]
    congr 1
    ext j
    by_cases hj1 : j = t₁
    · subst hj1
      simp only [Function.update_self, Function.update_of_ne h12, Function.update_of_ne hc1,
        Function.update_of_ne h12.symm, hxc, Bool.true_and]
      cases x j <;> cases x t₂ <;> rfl
    · by_cases hj2 : j = t₂
      · subst hj2
        simp only [Function.update_of_ne h12.symm, Function.update_self,
          Function.update_of_ne hc1, hxc, Bool.true_and]
        cases x t₁ <;> cases x j <;> rfl
      · simp [Function.update_of_ne hj1, Function.update_of_ne hj2]

/-! ### Multi-controlled 1-qubit gates and basis reflections with clean ancillas -/

/-- Compute the AND of `k + 1` control wires `ctrl` into clean ancilla wire `anc k` using a
ladder of `k` Toffoli gates (or a single CNOT when `k = 0`). -/
noncomputable def andLadder {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (ctrl : Fin (k + 1) → Fin n) (anc : Fin (k + 1) → Fin n)
    (hdisj : ∀ i j, ctrl i ≠ anc j) (hanc_inj : Function.Injective anc) :
    OracleCircuit oracles n :=
  match k with
  | 0 => elem2 Gate.cnot (ctrl 0) (anc 0) (hdisj 0 0)
  | k' + 1 =>
    andLadder (fun i : Fin (k' + 1) ↦ ctrl i.castSucc) (fun i : Fin (k' + 1) ↦ anc i.castSucc)
      (fun i j ↦ hdisj i.castSucc j.castSucc) (fun _ _ h ↦ Fin.castSucc_injective _ (hanc_inj h)) ++
    toffoliCircuit (anc (Fin.last k').castSucc) (ctrl (Fin.last (k' + 1))) (anc (Fin.last (k' + 1)))
      (hdisj _ _).symm
      (fun h ↦ by
        have := hanc_inj h
        exact absurd (congrArg Fin.val this) (by simp))
      (hdisj _ _)

theorem queryCount_andLadder {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (ctrl : Fin (k + 1) → Fin n) (anc : Fin (k + 1) → Fin n)
    (hdisj : ∀ i j, ctrl i ≠ anc j) (hanc_inj : Function.Injective anc) :
    OracleCircuit.queryCount (andLadder (oracles := oracles) ctrl anc hdisj hanc_inj) = 0 := by
  induction k with
  | zero => simp [andLadder]
  | succ k' ih =>
    simp only [andLadder, OracleCircuit.queryCount_append, toffoliCircuit, queryCount_ccGateCircuit,
      add_zero]
    exact ih _ _ _ _

theorem gateCount_andLadder {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (ctrl : Fin (k + 1) → Fin n) (anc : Fin (k + 1) → Fin n)
    (hdisj : ∀ i j, ctrl i ≠ anc j) (hanc_inj : Function.Injective anc) :
    OracleCircuit.gateCount (andLadder (oracles := oracles) ctrl anc hdisj hanc_inj) =
      5 * k + 1 := by
  induction k with
  | zero => simp [andLadder]
  | succ k' ih =>
    simp only [andLadder, OracleCircuit.gateCount_append, toffoliCircuit, gateCount_ccGateCircuit]
    have hrec := ih (fun i ↦ ctrl i.castSucc) (fun i ↦ anc i.castSucc)
      (fun i j ↦ hdisj i.castSucc j.castSucc) (fun _ _ h ↦ Fin.castSucc_injective _ (hanc_inj h))
    rw [hrec]
    omega

/-- Exact action of `andLadder` on a basis state `|x⟩` whose ancillas `anc` are initially `false`:
sets `anc j` to `⋀_{i ≤ j} x (ctrl i)` for every `j`. -/
theorem andLadder_eval_ket {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (ctrl : Fin (k + 1) → Fin n) (anc : Fin (k + 1) → Fin n)
    (hdisj : ∀ i j, ctrl i ≠ anc j) (hanc_inj : Function.Injective anc)
    (x : Fin n → Bool) (hclean : ∀ j, x (anc j) = false) :
    let out : Fin n → Bool := fun w ↦
      if h : ∃ j : Fin (k + 1), anc j = w then
        decide (∀ i : Fin (k + 1), i ≤ h.choose → x (ctrl i) = true)
      else x w
    OracleCircuit.eval (andLadder (oracles := oracles) ctrl anc hdisj hanc_inj) (ket x) =
      ket out := by
  induction k with
  | zero =>
    intro out
    simp only [andLadder, elem2_cnot_eval_ket]
    congr 1
    ext w
    by_cases hw : w = anc 0
    · subst hw
      have hex : ∃ j : Fin 1, anc j = anc 0 := ⟨0, rfl⟩
      simp only [Function.update_self, hclean 0, Bool.false_xor, out, hex, ↓reduceDIte]
      have h0 : hex.choose = 0 := Fin.eq_zero _
      rw [h0]
      cases hxc : x (ctrl 0)
      · exact (decide_eq_false_iff_not.mpr fun h ↦ by have := h 0 le_rfl; simp [hxc] at this).symm
      · exact (decide_eq_true fun i _ ↦ by rw [Fin.eq_zero i, hxc]).symm
    · have hnex : ¬ ∃ j : Fin 1, anc j = w := by
        rintro ⟨j, rfl⟩
        exact hw (congrArg anc (Fin.eq_zero j))
      rw [Function.update_of_ne hw]
      simp only [out, hnex, ↓reduceDIte]
  | succ k' ih =>
    intro out
    simp only [andLadder, OracleCircuit.eval_append]
    rw [ih (fun i ↦ ctrl i.castSucc) (fun i ↦ anc i.castSucc)
      (fun i j ↦ hdisj i.castSucc j.castSucc)
      (fun _ _ h ↦ Fin.castSucc_injective _ (hanc_inj h))
      (fun j ↦ hclean j.castSucc)]
    rw [toffoliCircuit_eval_ket]
    congr 1
    ext w
    set prev : Fin n → Bool := fun w ↦
      if h : ∃ j : Fin (k' + 1), anc j.castSucc = w then
        decide (∀ i : Fin (k' + 1), i ≤ h.choose → x (ctrl i.castSucc) = true)
      else x w
    change Function.update prev (anc (Fin.last (k' + 1)))
      (prev (anc (Fin.last (k' + 1))) ^^
        (prev (anc (Fin.last k').castSucc) && prev (ctrl (Fin.last (k' + 1))))) w = out w
    have hprev_last : prev (anc (Fin.last (k' + 1))) = false := by
      have hnex : ¬ ∃ j : Fin (k' + 1), anc j.castSucc = anc (Fin.last (k' + 1)) := by
        rintro ⟨j, hj⟩
        have := hanc_inj hj
        exact absurd (congrArg Fin.val this) (by simp; omega)
      simp [prev, hnex, hclean]
    have hprev_ctrl : prev (ctrl (Fin.last (k' + 1))) = x (ctrl (Fin.last (k' + 1))) := by
      have hnex : ¬ ∃ j : Fin (k' + 1), anc j.castSucc = ctrl (Fin.last (k' + 1)) := by
        rintro ⟨j, hj⟩
        exact hdisj _ _ hj.symm
      simp [prev, hnex]
    have hprev_prev : prev (anc (Fin.last k').castSucc) =
        decide (∀ i : Fin (k' + 1), x (ctrl i.castSucc) = true) := by
      have hex : ∃ j : Fin (k' + 1), anc j.castSucc = anc (Fin.last k').castSucc :=
        ⟨Fin.last k', rfl⟩
      simp only [prev, hex, ↓reduceDIte]
      have hch : hex.choose = Fin.last k' :=
        Fin.castSucc_injective _ (hanc_inj hex.choose_spec)
      rw [hch]
      congr 1
      exact propext ⟨fun h i ↦ h i (Fin.le_last i), fun h i _ ↦ h i⟩
    by_cases hw : w = anc (Fin.last (k' + 1))
    · subst hw
      have hex : ∃ j : Fin (k' + 2), anc j = anc (Fin.last (k' + 1)) := ⟨Fin.last (k' + 1), rfl⟩
      have hch : hex.choose = Fin.last (k' + 1) := hanc_inj hex.choose_spec
      simp only [Function.update_self, hprev_last, Bool.false_xor, hprev_prev, hprev_ctrl,
        out, hex, ↓reduceDIte, hch]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hall, hlast⟩ i _
        exact Fin.lastCases hlast (fun j ↦ hall j) i
      · intro hall
        exact ⟨fun j ↦ hall j.castSucc (Fin.le_last _), hall (Fin.last (k' + 1)) le_rfl⟩
    · rw [Function.update_of_ne hw]
      by_cases hex1 : ∃ j : Fin (k' + 1), anc j.castSucc = w
      · have hex2 : ∃ j : Fin (k' + 2), anc j = w := ⟨hex1.choose.castSucc, hex1.choose_spec⟩
        have hch : hex2.choose = hex1.choose.castSucc :=
          hanc_inj (hex2.choose_spec.trans hex1.choose_spec.symm)
        simp only [prev, hex1, ↓reduceDIte, out, hex2, hch]
        congr 1
        refine propext ⟨fun h i hi ↦ ?_, fun h i hi ↦ h i.castSucc (by simpa using hi)⟩
        refine Fin.lastCases (fun hle ↦ ?_) (fun j hle ↦ h j (by simpa using hle)) i hi
        have hlt : hex1.choose.castSucc < Fin.last (k' + 1) := Fin.castSucc_lt_last _
        exact absurd hle (not_le_of_gt hlt)
      · have hnex2 : ¬ ∃ j : Fin (k' + 2), anc j = w := by
          rintro ⟨j, hj⟩
          refine Fin.lastCases (motive := fun j ↦ anc j = w → False)
            (fun h ↦ hw h.symm) (fun i h ↦ hex1 ⟨i, h⟩) j hj
        simp only [prev, hex1, out, hnex2, ↓reduceDIte]

/-- **Multi-controlled 1-qubit gate `MC-U`** on `k + 1` control wires `ctrl` targeting wire `t`
using `k + 1` clean ancillas `anc`, in `10 * k + 3` two-qubit gates and `0` queries. -/
noncomputable def mcGateCircuit {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (U : Gate 1) (ctrl : Fin (k + 1) → Fin n) (anc : Fin (k + 1) → Fin n) (t : Fin n)
    (hdisj : ∀ i j, ctrl i ≠ anc j) (hanc_inj : Function.Injective anc)
    (ht_anc : ∀ j, t ≠ anc j) :
    OracleCircuit oracles n :=
  let lad : OracleCircuit ∅ n := andLadder ctrl anc hdisj hanc_inj
  OracleCircuit.liftOracles (Set.empty_subset _) lad ++
  elem2 (Gate.controlled U) (anc (Fin.last k)) t (ht_anc (Fin.last k)).symm ++
  OracleCircuit.liftOracles (Set.empty_subset _) (OracleCircuit.inv (fun _ h ↦ h.elim) lad)

theorem queryCount_mcGateCircuit {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (U : Gate 1) (ctrl : Fin (k + 1) → Fin n) (anc : Fin (k + 1) → Fin n) (t : Fin n)
    (hdisj : ∀ i j, ctrl i ≠ anc j) (hanc_inj : Function.Injective anc)
    (ht_anc : ∀ j, t ≠ anc j) :
    OracleCircuit.queryCount
      (mcGateCircuit (oracles := oracles) U ctrl anc t hdisj hanc_inj ht_anc) = 0 := by
  simp [mcGateCircuit, queryCount_andLadder]

theorem gateCount_mcGateCircuit {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (U : Gate 1) (ctrl : Fin (k + 1) → Fin n) (anc : Fin (k + 1) → Fin n) (t : Fin n)
    (hdisj : ∀ i j, ctrl i ≠ anc j) (hanc_inj : Function.Injective anc)
    (ht_anc : ∀ j, t ≠ anc j) :
    OracleCircuit.gateCount
      (mcGateCircuit (oracles := oracles) U ctrl anc t hdisj hanc_inj ht_anc) = 10 * k + 3 := by
  simp only [mcGateCircuit, OracleCircuit.gateCount_append, OracleCircuit.gateCount_liftOracles,
    OracleCircuit.gateCount_inv, gateCount_andLadder, gateCount_elem2]
  omega

/-- **Exact basis semantics of `mcGateCircuit`**: on any basis state `|x⟩` whose ancillas `anc`
start at `false` (and `t ∉ range ctrl`), restores all ancillas to `false` and applies `U` on wire
`t` iff `∀ i, x (ctrl i) = true`. -/
theorem mcGateCircuit_eval_ket {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (U : Gate 1) (ctrl : Fin (k + 1) → Fin n) (anc : Fin (k + 1) → Fin n) (t : Fin n)
    (hdisj : ∀ i j, ctrl i ≠ anc j) (hanc_inj : Function.Injective anc)
    (ht_anc : ∀ j, t ≠ anc j) (ht_ctrl : ∀ i, t ≠ ctrl i)
    (x : Fin n → Bool) (hclean : ∀ j, x (anc j) = false) :
    OracleCircuit.eval (mcGateCircuit (oracles := oracles) U ctrl anc t hdisj hanc_inj ht_anc)
      (ket x) =
      if ∀ i, x (ctrl i) = true then OracleCircuit.eval (elem1 (oracles := oracles) U t) (ket x)
      else ket x := by
  unfold mcGateCircuit
  set lad : OracleCircuit ∅ n := andLadder ctrl anc hdisj hanc_inj
  have hinv_cancel : ∀ ψ : Qubits n,
      OracleCircuit.eval (OracleCircuit.inv (fun _ (h : _ ∈ (∅ : Set _)) ↦ h.elim) lad)
        (OracleCircuit.eval lad ψ) = ψ := by
    intro ψ
    rw [OracleCircuit.eval_eq_unitaryEquiv_matrix, OracleCircuit.eval_eq_unitaryEquiv_matrix,
      ← unitaryEquiv_mul, OracleCircuit.matrix_inv, inv_mul_cancel, unitaryEquiv_one]
  simp only [OracleCircuit.eval_append, OracleCircuit.eval_liftOracles]
  have hout := andLadder_eval_ket (oracles := ∅) ctrl anc hdisj hanc_inj x hclean
  rw [hout, elem2_controlled_eval_ket]
  set out : Fin n → Bool := fun w ↦
    if h : ∃ j : Fin (k + 1), anc j = w then
      decide (∀ i : Fin (k + 1), i ≤ h.choose → x (ctrl i) = true)
    else x w
  have hout_last : out (anc (Fin.last k)) = decide (∀ i : Fin (k + 1), x (ctrl i) = true) := by
    have hex : ∃ j : Fin (k + 1), anc j = anc (Fin.last k) := ⟨Fin.last k, rfl⟩
    have hch : hex.choose = Fin.last k := hanc_inj hex.choose_spec
    simp only [out, hex, ↓reduceDIte, hch]
    congr 1
    exact propext ⟨fun h i ↦ h i (Fin.le_last i), fun h i _ ↦ h i⟩
  change OracleCircuit.eval (OracleCircuit.inv (fun _ (h : _ ∈ (∅ : Set _)) ↦ h.elim) lad)
      (if out (anc (Fin.last k)) = true then
        OracleCircuit.eval (elem1 (oracles := oracles) U t) (ket out)
       else ket out) = _
  rw [hout_last]
  by_cases hall : ∀ i : Fin (k + 1), x (ctrl i) = true
  · simp only [eq_true hall, decide_true, ↓reduceIte]
    rw [elem1_eval_ket, map_add, map_smul, map_smul]
    have hout_t : out t = x t := by
      have hnex : ¬ ∃ j : Fin (k + 1), anc j = t := by
        rintro ⟨j, hj⟩; exact ht_anc j hj.symm
      simp [out, hnex]
    have hupd : ∀ b : Bool,
        OracleCircuit.eval lad (ket (Function.update x t b)) = ket (Function.update out t b) := by
      intro b
      have hcl : ∀ j, Function.update x t b (anc j) = false := fun j ↦ by
        rw [Function.update_of_ne (ht_anc j).symm, hclean j]
      rw [andLadder_eval_ket ctrl anc hdisj hanc_inj _ hcl]
      congr 1
      ext w
      by_cases hwt : w = t
      · subst hwt
        have hnex : ¬ ∃ j : Fin (k + 1), anc j = w := by
          rintro ⟨j, hj⟩; exact ht_anc j hj.symm
        simp only [hnex, ↓reduceDIte, Function.update_self]
      · by_cases hex : ∃ j : Fin (k + 1), anc j = w
        · simp only [hex, ↓reduceDIte, Function.update_of_ne hwt, out]
          congr 1
          refine propext (forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_)
          rw [Function.update_of_ne (ht_ctrl i).symm]
        · simp only [hex, ↓reduceDIte, Function.update_of_ne hwt, out]
    rw [hout_t, ← hupd false, ← hupd true, hinv_cancel, hinv_cancel, elem1_eval_ket]
  · simp only [eq_false hall, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [← hout, hinv_cancel]

/-! ### Prefix-ones unary state preparation (`preparePrefixUnaryCircuit`) -/

/-- Elementary circuit of at most `L` two-qubit gates (0 queries) mapping `|0^L⟩` to the
prefix-ones unary state `∑_{k=0}^L √(w k) |1^k 0^{L-k}⟩` for nonnegative weights summing to 1. -/
noncomputable def preparePrefixUnaryAux {oracles : Set (Σ k, Gate k)} {n L : ℕ}
    (wires : Fin L ↪ Fin n) (w : Fin (L + 1) → ℝ) :
    (step : ℕ) → step ≤ L → OracleCircuit oracles n
  | 0, _ => []
  | 1, h1 =>
    let S0 : ℝ := ∑ k : Fin (L + 1), w k
    let p0 : ℝ := if 0 < S0 then w 0 / S0 else 1
    let a0 : ℝ := Real.sqrt (max 0 (min 1 p0))
    let b0 : ℝ := Real.sqrt (1 - max 0 (min 1 p0))
    have hab : a0 ^ 2 + b0 ^ 2 = 1 := by
      have h0 : 0 ≤ max 0 (min 1 p0) := le_max_left _ _
      have h1' : max 0 (min 1 p0) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [Real.sq_sqrt h0, Real.sq_sqrt (by linarith)]
      ring
    elem1 (gateRY a0 b0 hab) (wires ⟨0, h1⟩)
  | j + 2, hj =>
    let prev := preparePrefixUnaryAux wires w (j + 1) (by omega)
    let tail : ℝ := ∑ k : Fin (L + 1), if j + 1 ≤ k.val then w k else 0
    let pj : ℝ := if 0 < tail then w ⟨j + 1, by omega⟩ / tail else 1
    let aj : ℝ := Real.sqrt (max 0 (min 1 pj))
    let bj : ℝ := Real.sqrt (1 - max 0 (min 1 pj))
    have hab : aj ^ 2 + bj ^ 2 = 1 := by
      have h0 : 0 ≤ max 0 (min 1 pj) := le_max_left _ _
      have h1' : max 0 (min 1 pj) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [Real.sq_sqrt h0, Real.sq_sqrt (by linarith)]
      ring
    prev ++ elem2 (Gate.controlled (gateRY aj bj hab))
      (wires ⟨j, by omega⟩) (wires ⟨j + 1, by omega⟩)
      (fun h ↦ by
        have := wires.injective h
        exact absurd (congrArg Fin.val this) (by simp))

/-- Prefix-ones unary state preparation circuit on `L` wires using `L` elementary gates. -/
noncomputable def preparePrefixUnaryCircuit {oracles : Set (Σ k, Gate k)} {n L : ℕ}
    (wires : Fin L ↪ Fin n) (w : Fin (L + 1) → ℝ) : OracleCircuit oracles n :=
  preparePrefixUnaryAux wires w L le_rfl

theorem queryCount_preparePrefixUnaryAux {oracles : Set (Σ k, Gate k)} {n L : ℕ}
    (wires : Fin L ↪ Fin n) (w : Fin (L + 1) → ℝ) :
    ∀ (s : ℕ) (hs : s ≤ L),
      OracleCircuit.queryCount (preparePrefixUnaryAux (oracles := oracles) wires w s hs) = 0
  | 0, _ => by simp [preparePrefixUnaryAux]
  | 1, _ => by simp [preparePrefixUnaryAux]
  | j + 2, hj => by
    simp [preparePrefixUnaryAux, queryCount_preparePrefixUnaryAux wires w (j + 1) (by omega)]

theorem gateCount_preparePrefixUnaryAux {oracles : Set (Σ k, Gate k)} {n L : ℕ}
    (wires : Fin L ↪ Fin n) (w : Fin (L + 1) → ℝ) :
    ∀ (s : ℕ) (hs : s ≤ L),
      OracleCircuit.gateCount (preparePrefixUnaryAux (oracles := oracles) wires w s hs) = s
  | 0, _ => by simp [preparePrefixUnaryAux]
  | 1, _ => by simp [preparePrefixUnaryAux]
  | j + 2, hj => by
    simp only [preparePrefixUnaryAux, OracleCircuit.gateCount_append, gateCount_elem2,
      gateCount_preparePrefixUnaryAux wires w (j + 1) (by omega)]

@[simp]
theorem queryCount_preparePrefixUnary {oracles : Set (Σ k, Gate k)} {n L : ℕ}
    (wires : Fin L ↪ Fin n) (w : Fin (L + 1) → ℝ) :
    OracleCircuit.queryCount (preparePrefixUnaryCircuit (oracles := oracles) wires w) = 0 :=
  queryCount_preparePrefixUnaryAux wires w L le_rfl

@[simp]
theorem gateCount_preparePrefixUnary {oracles : Set (Σ k, Gate k)} {n L : ℕ}
    (wires : Fin L ↪ Fin n) (w : Fin (L + 1) → ℝ) :
    OracleCircuit.gateCount (preparePrefixUnaryCircuit (oracles := oracles) wires w) = L :=
  gateCount_preparePrefixUnaryAux wires w L le_rfl

/-- Prefix-ones bitstring `|1^k 0^{L-k}⟩` placed on wires `wires`, leaving other wires at `x`. -/
noncomputable def prefixOnesState {n L : ℕ} (wires : Fin L ↪ Fin n) (x : Fin n → Bool) (k : ℕ) :
    Fin n → Bool :=
  fun w ↦
    if h : ∃ i : Fin L, wires i = w then decide (h.choose.val < k) else x w

theorem prefixOnesState_apply_emb {n L : ℕ} (wires : Fin L ↪ Fin n) (x : Fin n → Bool) (k : ℕ)
    (i : Fin L) :
    prefixOnesState wires x k (wires i) = decide (i.val < k) := by
  have hex : ∃ j : Fin L, wires j = wires i := ⟨i, rfl⟩
  have hch : hex.choose = i := wires.injective hex.choose_spec
  simp only [prefixOnesState, hex, ↓reduceDIte, hch]

theorem prefixOnesState_apply_of_not_mem {n L : ℕ} (wires : Fin L ↪ Fin n) (x : Fin n → Bool)
    (k : ℕ) {w : Fin n} (hw : ∀ i : Fin L, wires i ≠ w) :
    prefixOnesState wires x k w = x w := by
  have hnex : ¬ ∃ i : Fin L, wires i = w := by rintro ⟨i, hi⟩; exact hw i hi
  simp only [prefixOnesState, hnex, ↓reduceDIte]

theorem prefixOnesState_zero {n L : ℕ} (wires : Fin L ↪ Fin n) (x : Fin n → Bool)
    (hx : ∀ i : Fin L, x (wires i) = false) :
    prefixOnesState wires x 0 = x := by
  ext w
  unfold prefixOnesState
  split_ifs with h
  · obtain ⟨i, rfl⟩ := h
    simp [hx i]
  · rfl

theorem prefixOnesState_update_succ {n L : ℕ} (wires : Fin L ↪ Fin n) (x : Fin n → Bool)
    {s : ℕ} (hs : s < L) :
    Function.update (prefixOnesState wires x s) (wires ⟨s, hs⟩) true =
      prefixOnesState wires x (s + 1) := by
  ext w
  by_cases hw : w = wires ⟨s, hs⟩
  · subst hw
    have hex : ∃ i : Fin L, wires i = wires ⟨s, hs⟩ := ⟨⟨s, hs⟩, rfl⟩
    have hch : hex.choose = ⟨s, hs⟩ := wires.injective hex.choose_spec
    simp [prefixOnesState]
  · rw [Function.update_of_ne hw]
    unfold prefixOnesState
    split_ifs with h
    · have hne : h.choose.val ≠ s := by
        intro heq
        apply hw
        rw [← h.choose_spec]
        congr 1
        exact Fin.ext heq
      have hiff : (h.choose.val < s) ↔ (h.choose.val < s + 1) := by omega
      simp [hiff]
    · rfl

/-- Exact invariant of `preparePrefixUnaryAux`: after step `s ≤ L`, maps `|0^L⟩` (with arbitrary
environment bits `x` off `wires`) to
`∑_{k < s} √(w k) |1^k 0^{L-k}⟩ + √(∑_{k ≥ s} w k) |1^s 0^{L-s}⟩`. -/
theorem preparePrefixUnaryAux_eval_ket {oracles : Set (Σ k, Gate k)} {n L : ℕ}
    (wires : Fin L ↪ Fin n) (w : Fin (L + 1) → ℝ)
    (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k, w k = 1)
    (x : Fin n → Bool) (hx : ∀ i : Fin L, x (wires i) = false) :
    ∀ (s : ℕ) (hs : s ≤ L),
      OracleCircuit.eval (preparePrefixUnaryAux (oracles := oracles) wires w s hs) (ket x) =
        (∑ k : Fin (L + 1), if k.val < s then
          ((Real.sqrt (w k) : ℝ) : ℂ) • ket (prefixOnesState wires x k.val) else 0) +
        ((Real.sqrt (∑ k : Fin (L + 1), if s ≤ k.val then w k else 0) : ℝ) : ℂ) •
          ket (prefixOnesState wires x s) := by
  intro s
  induction s with
  | zero =>
    intro _
    simp [preparePrefixUnaryAux, hw_sum, prefixOnesState_zero wires x hx]
  | succ s' ih =>
    cases s' with
    | zero =>
      intro h1
      simp only [preparePrefixUnaryAux, elem1_eval_ket, gateRY_apply, hx]
      have hS0 : (∑ k : Fin (L + 1), w k) = 1 := hw_sum
      have hw0_le : w 0 ≤ 1 := by
        rw [← hw_sum]
        exact Finset.single_le_sum (fun k _ ↦ hw_nonneg k) (Finset.mem_univ 0)
      have hclamp : max 0 (min 1 (if (0 : ℝ) < 1 then w 0 / 1 else 1)) = w 0 := by
        simp [min_eq_right hw0_le, max_eq_right (hw_nonneg 0)]
      have htail : (∑ k : Fin (L + 1), if 1 ≤ k.val then w k else 0) = 1 - w 0 := by
        have hsplit : ∑ k : Fin (L + 1), w k =
            w 0 + ∑ k : Fin (L + 1), if 1 ≤ k.val then w k else 0 := by
          rw [Fin.sum_univ_succ]
          congr 1
          rw [Fin.sum_univ_succ]
          simp
        linarith
      have hsum0 : (∑ k : Fin (L + 1), if k.val < 1 then
          ((Real.sqrt (w k) : ℝ) : ℂ) • ket (prefixOnesState wires x k.val) else 0) =
          ((Real.sqrt (w 0) : ℝ) : ℂ) • ket (prefixOnesState wires x 0) := by
        rw [Fin.sum_univ_succ]
        simp
      have hupd_f : Function.update x (wires ⟨0, h1⟩) false = prefixOnesState wires x 0 := by
        rw [prefixOnesState_zero wires x hx, Function.update_eq_self_iff.mpr (hx _).symm]
      have hupd_t : Function.update x (wires ⟨0, h1⟩) true = prefixOnesState wires x 1 := by
        conv_lhs => rw [← prefixOnesState_zero wires x hx]
        exact prefixOnesState_update_succ wires x h1
      rw [hS0, hclamp, htail, hsum0, hupd_f, hupd_t]
    | succ j =>
      intro hj
      simp only [preparePrefixUnaryAux, OracleCircuit.eval_append]
      rw [ih (by omega), map_add, map_sum, map_smul]
      have hfix : ∀ (V : Gate 1) (hne : wires ⟨j, by omega⟩ ≠ wires ⟨j + 1, by omega⟩)
          (k : Fin (L + 1)), k.val < j + 1 →
          OracleCircuit.eval
            (elem2 (oracles := oracles) (Gate.controlled V)
              (wires ⟨j, by omega⟩) (wires ⟨j + 1, by omega⟩) hne)
            (ket (prefixOnesState wires x k.val)) = ket (prefixOnesState wires x k.val) := by
        intro V hne k hk
        rw [elem2_controlled_eval_ket]
        have hbit : prefixOnesState wires x k.val (wires ⟨j, by omega⟩) = false := by
          have hex : ∃ i : Fin L, wires i = wires ⟨j, by omega⟩ := ⟨⟨j, by omega⟩, rfl⟩
          have hch : hex.choose = ⟨j, by omega⟩ := wires.injective hex.choose_spec
          simp only [prefixOnesState, hex, ↓reduceDIte, hch, decide_eq_false_iff_not]
          omega
        rw [hbit]
        rfl
      have hsum_fix : ∀ (V : Gate 1) (hne : wires ⟨j, by omega⟩ ≠ wires ⟨j + 1, by omega⟩),
          (∑ k : Fin (L + 1),
            OracleCircuit.eval (elem2 (oracles := oracles) (Gate.controlled V)
              (wires ⟨j, by omega⟩) (wires ⟨j + 1, by omega⟩) hne)
              (if k.val < j + 1 then
                ((Real.sqrt (w k) : ℝ) : ℂ) • ket (prefixOnesState wires x k.val) else 0)) =
          ∑ k : Fin (L + 1), if k.val < j + 1 then
            ((Real.sqrt (w k) : ℝ) : ℂ) • ket (prefixOnesState wires x k.val) else 0 := by
        intro V hne
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk
        · rw [map_smul, hfix V hne k hk]
        · exact map_zero _
      rw [hsum_fix, elem2_controlled_eval_ket]
      have hbit_on : prefixOnesState wires x (j + 1) (wires ⟨j, by omega⟩) = true := by
        have hex : ∃ i : Fin L, wires i = wires ⟨j, by omega⟩ := ⟨⟨j, by omega⟩, rfl⟩
        have hch : hex.choose = ⟨j, by omega⟩ := wires.injective hex.choose_spec
        simp only [prefixOnesState, hex, ↓reduceDIte, hch, decide_eq_true_eq]
        omega
      have hbit_off : prefixOnesState wires x (j + 1) (wires ⟨j + 1, by omega⟩) = false := by
        have hex : ∃ i : Fin L, wires i = wires ⟨j + 1, by omega⟩ := ⟨⟨j + 1, by omega⟩, rfl⟩
        have hch : hex.choose = ⟨j + 1, by omega⟩ := wires.injective hex.choose_spec
        simp only [prefixOnesState, hex, ↓reduceDIte, hch, decide_eq_false_iff_not]
        omega
      rw [hbit_on]
      simp only [↓reduceIte]
      rw [elem1_eval_ket, hbit_off, gateRY_apply, gateRY_apply]
      have hupd_f : Function.update (prefixOnesState wires x (j + 1))
          (wires ⟨j + 1, by omega⟩) false = prefixOnesState wires x (j + 1) :=
        Function.update_eq_self_iff.mpr hbit_off.symm
      have hupd_t : Function.update (prefixOnesState wires x (j + 1))
          (wires ⟨j + 1, by omega⟩) true = prefixOnesState wires x (j + 2) :=
        prefixOnesState_update_succ wires x (by omega)
      rw [hupd_f, hupd_t, smul_add, smul_smul, smul_smul, ← add_assoc]
      set tail := ∑ k : Fin (L + 1), if j + 1 ≤ k.val then w k else 0
      set tail' := ∑ k : Fin (L + 1), if j + 2 ≤ k.val then w k else 0
      have htail_split : tail = w ⟨j + 1, by omega⟩ + tail' := by
        have h1 : ∀ k : Fin (L + 1),
            (if j + 1 ≤ k.val then w k else 0) =
              (if k = ⟨j + 1, by omega⟩ then w k else 0) + (if j + 2 ≤ k.val then w k else 0) := by
          intro k
          by_cases hk : k = ⟨j + 1, by omega⟩
          · subst hk; simp
          · have hne : k.val ≠ j + 1 := fun h ↦ hk (Fin.ext h)
            by_cases hge : j + 1 ≤ k.val
            · have hge2 : j + 2 ≤ k.val := by omega
              simp [hk, hge, hge2]
            · have hge2 : ¬ (j + 2 ≤ k.val) := by omega
              simp [hk, hge, hge2]
        simp only [tail, tail', h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      have htail_nn : 0 ≤ tail :=
        Finset.sum_nonneg fun k _ ↦ by split_ifs <;> linarith [hw_nonneg k]
      have htail'_nn : 0 ≤ tail' :=
        Finset.sum_nonneg fun k _ ↦ by split_ifs <;> linarith [hw_nonneg k]
      have hterm1 : ((Real.sqrt tail : ℝ) : ℂ) *
          ((Real.sqrt (max 0 (min 1
            (if 0 < tail then w ⟨j + 1, by omega⟩ / tail else 1))) : ℝ) : ℂ) =
          ((Real.sqrt (w ⟨j + 1, by omega⟩) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul htail_nn]
        congr 2
        by_cases hpos : 0 < tail
        · have hle : w ⟨j + 1, by omega⟩ / tail ≤ 1 := by
            rw [div_le_one hpos]
            linarith [htail_split, htail'_nn]
          have hnn : 0 ≤ w ⟨j + 1, by omega⟩ / tail := div_nonneg (hw_nonneg _) hpos.le
          simp only [hpos, ↓reduceIte, min_eq_right hle, max_eq_right hnn]
          exact mul_div_cancel₀ _ hpos.ne'
        · have h0 : tail = 0 := le_antisymm (not_lt.mp hpos) htail_nn
          have hw0 : w ⟨j + 1, by omega⟩ = 0 := by linarith [hw_nonneg ⟨j + 1, by omega⟩]
          simp [h0, hw0]
      have hterm2 : ((Real.sqrt tail : ℝ) : ℂ) *
          ((Real.sqrt (1 - max 0 (min 1
            (if 0 < tail then w ⟨j + 1, by omega⟩ / tail else 1))) : ℝ) : ℂ) =
          ((Real.sqrt tail' : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul htail_nn]
        congr 2
        by_cases hpos : 0 < tail
        · have hle : w ⟨j + 1, by omega⟩ / tail ≤ 1 := by
            rw [div_le_one hpos]
            linarith [htail_split, htail'_nn]
          have hnn : 0 ≤ w ⟨j + 1, by omega⟩ / tail := div_nonneg (hw_nonneg _) hpos.le
          simp only [hpos, ↓reduceIte, min_eq_right hle, max_eq_right hnn]
          rw [mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne']
          linarith [htail_split]
        · have h0 : tail = 0 := le_antisymm (not_lt.mp hpos) htail_nn
          have ht0 : tail' = 0 := by linarith [hw_nonneg ⟨j + 1, by omega⟩]
          simp [h0, ht0]
      rw [hterm1, hterm2]
      congr 1
      have hsum_step : (∑ k : Fin (L + 1), if k.val < j + 2 then
            ((Real.sqrt (w k) : ℝ) : ℂ) • ket (prefixOnesState wires x k.val) else 0) =
          (∑ k : Fin (L + 1), if k.val < j + 1 then
            ((Real.sqrt (w k) : ℝ) : ℂ) • ket (prefixOnesState wires x k.val) else 0) +
          ((Real.sqrt (w ⟨j + 1, by omega⟩) : ℝ) : ℂ) • ket (prefixOnesState wires x (j + 1)) := by
        have h2 : ∀ k : Fin (L + 1),
            (if k.val < j + 2 then
              ((Real.sqrt (w k) : ℝ) : ℂ) • ket (prefixOnesState wires x k.val) else 0) =
            (if k.val < j + 1 then
              ((Real.sqrt (w k) : ℝ) : ℂ) • ket (prefixOnesState wires x k.val) else 0) +
            (if k = ⟨j + 1, by omega⟩ then
              ((Real.sqrt (w k) : ℝ) : ℂ) • ket (prefixOnesState wires x k.val) else 0) := by
          intro k
          by_cases hk : k = ⟨j + 1, by omega⟩
          · subst hk; simp
          · have hne : k.val ≠ j + 1 := fun h ↦ hk (Fin.ext h)
            by_cases hlt : k.val < j + 1
            · have hlt2 : k.val < j + 2 := by omega
              simp [hk, hlt, hlt2]
            · have hlt2 : ¬ (k.val < j + 2) := by omega
              simp [hk, hlt, hlt2]
        simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hsum_step.symm

/-- **Exact output of `preparePrefixUnaryCircuit`**: prepares
`∑_{k : Fin (L+1)} √(w k) |1^k 0^{L-k}⟩` from `|0^L⟩` using `L` elementary gates and `0` queries. -/
theorem preparePrefixUnaryCircuit_eval_ket {oracles : Set (Σ k, Gate k)} {n L : ℕ}
    (wires : Fin L ↪ Fin n) (w : Fin (L + 1) → ℝ)
    (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k, w k = 1)
    (x : Fin n → Bool) (hx : ∀ i : Fin L, x (wires i) = false) :
    OracleCircuit.eval (preparePrefixUnaryCircuit (oracles := oracles) wires w) (ket x) =
      ∑ k : Fin (L + 1),
        ((Real.sqrt (w k) : ℝ) : ℂ) • ket (prefixOnesState wires x k.val) := by
  unfold preparePrefixUnaryCircuit
  rw [preparePrefixUnaryAux_eval_ket wires w hw_nonneg hw_sum x hx L le_rfl]
  have hlast : (∑ k : Fin (L + 1), if L ≤ k.val then w k else 0) = w (Fin.last L) := by
    have h1 : ∀ k : Fin (L + 1), (if L ≤ k.val then w k else 0) =
        if k = Fin.last L then w k else 0 := by
      intro k
      by_cases hk : k = Fin.last L
      · subst hk; simp
      · have hlt : k.val < L :=
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (fun h ↦ hk (Fin.ext h))
        simp [hk, not_le.mpr hlt]
    simp [h1]
  rw [hlast]
  have hsplit : (∑ k : Fin (L + 1),
      ((Real.sqrt (w k) : ℝ) : ℂ) • ket (prefixOnesState wires x k.val)) =
      (∑ k : Fin (L + 1), if k.val < L then
        ((Real.sqrt (w k) : ℝ) : ℂ) • ket (prefixOnesState wires x k.val) else 0) +
      ((Real.sqrt (w (Fin.last L)) : ℝ) : ℂ) • ket (prefixOnesState wires x L) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_self_iff_false, add_zero]
  exact hsplit.symm

/-! ### Wire-mapping and 1-qubit-controlled prefix-unary state preparation -/

theorem elem1_mapWires {oracles : Set (Σ k, Gate k)} {m N : ℕ}
    (e : Fin m ↪ Fin N) (U : Gate 1) (w : Fin m) :
    OracleCircuit.mapWires e (elem1 (oracles := oracles) U w) = elem1 U (e w) := by
  simp only [elem1, OracleCircuit.mapWires_singleton_elem]
  rfl

theorem elem2_mapWires {oracles : Set (Σ k, Gate k)} {m N : ℕ}
    (e : Fin m ↪ Fin N) (U : Gate 2) (w₀ w₁ : Fin m) (hne : w₀ ≠ w₁) :
    OracleCircuit.mapWires e (elem2 (oracles := oracles) U w₀ w₁ hne) =
      elem2 U (e w₀) (e w₁) (fun h ↦ hne (e.injective h)) := by
  simp only [elem2, OracleCircuit.mapWires_singleton_elem]
  congr 1
  congr 1
  congr 1
  ext i
  fin_cases i <;> rfl

theorem preparePrefixUnaryCircuit_mapWires {oracles : Set (Σ k, Gate k)} {m N L : ℕ}
    (e : Fin m ↪ Fin N) (wires : Fin L ↪ Fin m) (w : Fin (L + 1) → ℝ) :
    OracleCircuit.mapWires e (preparePrefixUnaryCircuit (oracles := oracles) wires w) =
      preparePrefixUnaryCircuit (wires.trans e) w := by
  have haux : ∀ (s : ℕ) (hs : s ≤ L),
      OracleCircuit.mapWires e (preparePrefixUnaryAux (oracles := oracles) wires w s hs) =
        preparePrefixUnaryAux (wires.trans e) w s hs := by
    intro s
    induction s with
    | zero => intro _; simp [preparePrefixUnaryAux]
    | succ s' ih =>
      cases s' with
      | zero =>
        intro h1
        simp only [preparePrefixUnaryAux]
        exact elem1_mapWires e _ _
      | succ j =>
        intro hj
        simp only [preparePrefixUnaryAux, OracleCircuit.mapWires_append]
        rw [ih (by omega), elem2_mapWires]
        rfl
  exact haux L le_rfl

/-- Auxiliary recursion for 1-qubit-controlled prefix-unary state preparation: controls only the
initial rotation on `wires 0` by `c`, so when `c = false` and `wires` are zeroed it is the exact
identity, and when `c = true` it agrees identically with `preparePrefixUnaryAux`. -/
noncomputable def ctrlPreparePrefixUnaryAux {oracles : Set (Σ k, Gate k)} {n L : ℕ}
    (c : Fin n) (wires : Fin L ↪ Fin n) (hc : ∀ i, c ≠ wires i)
    (w : Fin (L + 1) → ℝ) : (step : ℕ) → step ≤ L → OracleCircuit oracles n
  | 0, _ => []
  | 1, h1 =>
    let S0 : ℝ := ∑ k : Fin (L + 1), w k
    let p0 : ℝ := if 0 < S0 then w 0 / S0 else 1
    let a0 : ℝ := Real.sqrt (max 0 (min 1 p0))
    let b0 : ℝ := Real.sqrt (1 - max 0 (min 1 p0))
    have hab : a0 ^ 2 + b0 ^ 2 = 1 := by
      have h0 : 0 ≤ max 0 (min 1 p0) := le_max_left _ _
      have h1' : max 0 (min 1 p0) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [Real.sq_sqrt h0, Real.sq_sqrt (by linarith)]
      ring
    elem2 (Gate.controlled (gateRY a0 b0 hab)) c (wires ⟨0, h1⟩) (hc _)
  | j + 2, hj =>
    let prev := ctrlPreparePrefixUnaryAux c wires hc w (j + 1) (by omega)
    let tail : ℝ := ∑ k : Fin (L + 1), if j + 1 ≤ k.val then w k else 0
    let pj : ℝ := if 0 < tail then w ⟨j + 1, by omega⟩ / tail else 1
    let aj : ℝ := Real.sqrt (max 0 (min 1 pj))
    let bj : ℝ := Real.sqrt (1 - max 0 (min 1 pj))
    have hab : aj ^ 2 + bj ^ 2 = 1 := by
      have h0 : 0 ≤ max 0 (min 1 pj) := le_max_left _ _
      have h1' : max 0 (min 1 pj) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [Real.sq_sqrt h0, Real.sq_sqrt (by linarith)]
      ring
    prev ++ elem2 (Gate.controlled (gateRY aj bj hab))
      (wires ⟨j, by omega⟩) (wires ⟨j + 1, by omega⟩)
      (fun h ↦ by
        have := wires.injective h
        exact absurd (congrArg Fin.val this) (by simp))

/-- Controlled `L`-qubit prefix-unary state preparation (`L` elementary 2-qubit gates, `0` queries).
-/
noncomputable def ctrlPreparePrefixUnaryCircuit {oracles : Set (Σ k, Gate k)} {n L : ℕ}
    (c : Fin n) (wires : Fin L ↪ Fin n) (hc : ∀ i, c ≠ wires i)
    (w : Fin (L + 1) → ℝ) : OracleCircuit oracles n :=
  ctrlPreparePrefixUnaryAux c wires hc w L le_rfl

theorem queryCount_ctrlPreparePrefixUnaryAux {oracles : Set (Σ k, Gate k)} {n L : ℕ}
    (c : Fin n) (wires : Fin L ↪ Fin n) (hc : ∀ i, c ≠ wires i) (w : Fin (L + 1) → ℝ) :
    ∀ (s : ℕ) (hs : s ≤ L),
      OracleCircuit.queryCount
        (ctrlPreparePrefixUnaryAux (oracles := oracles) c wires hc w s hs) = 0
  | 0, _ => by simp [ctrlPreparePrefixUnaryAux]
  | 1, _ => by simp [ctrlPreparePrefixUnaryAux]
  | j + 2, hj => by
    simp [ctrlPreparePrefixUnaryAux,
      queryCount_ctrlPreparePrefixUnaryAux c wires hc w (j + 1) (by omega)]

theorem gateCount_ctrlPreparePrefixUnaryAux {oracles : Set (Σ k, Gate k)} {n L : ℕ}
    (c : Fin n) (wires : Fin L ↪ Fin n) (hc : ∀ i, c ≠ wires i) (w : Fin (L + 1) → ℝ) :
    ∀ (s : ℕ) (hs : s ≤ L),
      OracleCircuit.gateCount
        (ctrlPreparePrefixUnaryAux (oracles := oracles) c wires hc w s hs) = s
  | 0, _ => by simp [ctrlPreparePrefixUnaryAux]
  | 1, _ => by simp [ctrlPreparePrefixUnaryAux]
  | j + 2, hj => by
    simp only [ctrlPreparePrefixUnaryAux, OracleCircuit.gateCount_append, gateCount_elem2,
      gateCount_ctrlPreparePrefixUnaryAux c wires hc w (j + 1) (by omega)]

@[simp]
theorem queryCount_ctrlPreparePrefixUnaryCircuit {oracles : Set (Σ k, Gate k)} {n L : ℕ}
    (c : Fin n) (wires : Fin L ↪ Fin n) (hc : ∀ i, c ≠ wires i) (w : Fin (L + 1) → ℝ) :
    OracleCircuit.queryCount
      (ctrlPreparePrefixUnaryCircuit (oracles := oracles) c wires hc w) = 0 :=
  queryCount_ctrlPreparePrefixUnaryAux c wires hc w L le_rfl

@[simp]
theorem gateCount_ctrlPreparePrefixUnaryCircuit {oracles : Set (Σ k, Gate k)} {n L : ℕ}
    (c : Fin n) (wires : Fin L ↪ Fin n) (hc : ∀ i, c ≠ wires i) (w : Fin (L + 1) → ℝ) :
    OracleCircuit.gateCount
      (ctrlPreparePrefixUnaryCircuit (oracles := oracles) c wires hc w) = L :=
  gateCount_ctrlPreparePrefixUnaryAux c wires hc w L le_rfl

/-- When `c = false` and `wires` are zeroed, `ctrlPreparePrefixUnaryCircuit` is the identity. -/
theorem ctrlPreparePrefixUnaryCircuit_eval_false {oracles : Set (Σ k, Gate k)} {n L : ℕ}
    (c : Fin n) (wires : Fin L ↪ Fin n) (hc : ∀ i, c ≠ wires i) (w : Fin (L + 1) → ℝ)
    (x : Fin n → Bool) (hcf : x c = false) (hx : ∀ i : Fin L, x (wires i) = false) :
    OracleCircuit.eval (ctrlPreparePrefixUnaryCircuit (oracles := oracles) c wires hc w) (ket x) =
      ket x := by
  have haux : ∀ (s : ℕ) (hs : s ≤ L),
      OracleCircuit.eval (ctrlPreparePrefixUnaryAux (oracles := oracles) c wires hc w s hs)
        (ket x) = ket x := by
    intro s
    induction s with
    | zero => intro _; simp [ctrlPreparePrefixUnaryAux]
    | succ s' ih =>
      cases s' with
      | zero =>
        intro h1
        simp only [ctrlPreparePrefixUnaryAux, elem2_controlled_eval_ket, hcf, Bool.false_eq_true,
          ↓reduceIte]
      | succ j =>
        intro hj
        simp only [ctrlPreparePrefixUnaryAux, OracleCircuit.eval_append]
        rw [ih (by omega), elem2_controlled_eval_ket, hx]
        rfl
  exact haux L le_rfl

/-- When `c = true`, `ctrlPreparePrefixUnaryCircuit` agrees identically with
`preparePrefixUnaryCircuit` on any `|x⟩` with `x c = true`. -/
theorem ctrlPreparePrefixUnaryCircuit_eval_true {oracles : Set (Σ k, Gate k)} {n L : ℕ}
    (c : Fin n) (wires : Fin L ↪ Fin n) (hc : ∀ i, c ≠ wires i) (w : Fin (L + 1) → ℝ)
    (x : Fin n → Bool) (hct : x c = true) :
    OracleCircuit.eval (ctrlPreparePrefixUnaryCircuit (oracles := oracles) c wires hc w) (ket x) =
      OracleCircuit.eval (preparePrefixUnaryCircuit (oracles := oracles) wires w) (ket x) := by
  have haux : ∀ (s : ℕ) (hs : s ≤ L),
      OracleCircuit.eval (ctrlPreparePrefixUnaryAux (oracles := oracles) c wires hc w s hs)
        (ket x) =
      OracleCircuit.eval (preparePrefixUnaryAux (oracles := oracles) wires w s hs) (ket x) := by
    intro s
    induction s with
    | zero => intro _; rfl
    | succ s' ih =>
      cases s' with
      | zero =>
        intro h1
        simp only [ctrlPreparePrefixUnaryAux, preparePrefixUnaryAux, elem2_controlled_eval_ket,
          hct, ↓reduceIte]
      | succ j =>
        intro hj
        simp only [ctrlPreparePrefixUnaryAux, preparePrefixUnaryAux, OracleCircuit.eval_append]
        rw [ih (by omega)]
  exact haux L le_rfl

end Papers.arxiv_2212_13969
