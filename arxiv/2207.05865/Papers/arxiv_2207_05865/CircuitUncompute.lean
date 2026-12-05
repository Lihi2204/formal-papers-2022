module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Jäger, Roman V. Krems, "Universal
   expressiveness of variational quantum classifiers and quantum kernels for support vector
   machines", arXiv:2207.05865v2, https://arxiv.org/abs/2207.05865v2, DOI:
   https://doi.org/10.1038/s41467-023-36144-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05865.Defs
public import Papers.arxiv_2207_05865.TrainingData
public import CslibFrontier.Computability.Circuit.Quantum.Classical

import Mathlib.Tactic.FinCases

/-!
# Quantum Circuit Adjoint, Register Lifting, and One-Ancilla Uncomputation

This module provides the quantum-circuit infrastructure shared by the `PromiseBQP`-hardness
compilation (`HardnessCompilation.lean`) and `PromiseBQP`-membership circuit
(`ForrelationEvalCircuit.lean`):

1. **Unitary extensionality on computational basis kets** (`unitary_eq_of_eval_ket`).
2. **Self-inverse & reverse-circuit adjoint** (`circuit_matrix_ofCodes_reverse`): every gate in
   `{H, NOT, CNOT, Toffoli}` is Hermitian and involutive, so `gs.reverse` implements `U†`.
3. **Register extension** (`liftState`, `circuit_eval_ofCodes_liftState`): a well-formed circuit
   on `m` qubits extends identically to `N ≥ m` qubits acting as the identity on qubits
   `m, …, N - 1`.
4. **One-ancilla uncomputation trick** (`acceptInnerCodes`, `acceptInnerCodes_apply_zero`,
   `even_hadamardCount_acceptInnerCodes`): for `m ≥ 1`, `V ++ [CNOT(0 → m)] ++ V.reverse ++ [X_m]`
   on `m + 1` qubits satisfies `⟨0^{m+1} | U | 0^{m+1}⟩ = Cslib.Quantum.acceptProb m gs x`
   **identically** and uses an **even** number of Hadamard gates.
-/

public section

namespace Papers.arxiv_2207_05865

open Cslib.Quantum
open Matrix Finset BigOperators

/-! ### Unitary extensionality on computational basis kets -/

theorem unitary_eq_of_eval_ket {n : ℕ} {U V : unitaryGroup (Fin n → Bool) ℂ}
    (h : ∀ x : Fin n → Bool, unitaryEquiv U (ket x) = unitaryEquiv V (ket x)) : U = V := by
  apply Subtype.ext
  ext y x
  have hxy := congrArg (fun ψ : Qubits n => ψ.ofLp y) (h x)
  simpa [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply] using hxy

/-! ### Self-inverse and reverse-circuit adjoint for `GateCode` -/

private theorem star_gate_ofInvolutive {k : ℕ} (f : (Fin k → Bool) → Fin k → Bool)
    (hf : Function.Involutive f) :
    star (Gate.ofInvolutive f hf) = Gate.ofInvolutive f hf := by
  apply Subtype.ext
  ext y x
  change (star (Gate.ofInvolutive f hf : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) y x =
    (Gate.ofInvolutive f hf : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x
  rw [Matrix.star_apply, Gate.ofInvolutive, Gate.ofPerm_apply, Gate.ofPerm_apply]
  split_ifs with h1 h2 h3
  · exact star_one ℂ
  · rw [Function.Involutive.coe_toPerm] at h1 h2
    exact absurd (by rw [h1, hf y]) h2
  · rw [Function.Involutive.coe_toPerm] at h1 h3
    exact absurd (by rw [h3, hf x]) h1
  · exact star_zero ℂ

private theorem star_gate_hadamard : star Gate.hadamard = Gate.hadamard := by
  apply Subtype.ext
  ext y x
  change (star (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) y x =
    (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x
  rw [Matrix.star_apply, Gate.hadamard_apply, Gate.hadamard_apply]
  simp only [Bool.and_comm]
  split_ifs <;> simp

private theorem star_place {n k : ℕ} (A : Fin k ↪ Fin n) (U : unitaryGroup (Fin k → Bool) ℂ) :
    star (place A U) = place A (star U) := by
  apply Subtype.ext
  ext y x
  change (star (place A U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) y x =
    (place A (star U) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x
  rw [Matrix.star_apply, place_apply, place_apply]
  have hsymm :
      (∀ j, (¬∃ i, A i = j) → x j = y j) ↔ (∀ j, (¬∃ i, A i = j) → y j = x j) :=
    forall_congr' fun j => imp_congr_right fun _ => eq_comm
  by_cases h : ∀ j, (¬∃ i, A i = j) → y j = x j
  · rw [ite_eq_left (hsymm.mpr h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (mt hsymm.mp h), ite_eq_right h, star_zero]

private theorem star_toPlacedGate?_matrix {m : ℕ} {g : GateCode} {pg : PlacedGate m}
    (hpg : GateCode.toPlacedGate? m g = some pg) :
    star pg.matrix = pg.matrix := by
  match g with
  | (true, t, []) =>
    simp only [GateCode.toPlacedGate?] at hpg
    split_ifs at hpg with h
    simp only [Option.some.injEq] at hpg
    subst hpg
    rw [PlacedGate.matrix, star_place]
    exact congrArg (place _) star_gate_hadamard
  | (true, _, _ :: _) => simp [GateCode.toPlacedGate?] at hpg
  | (false, t, []) =>
    simp only [GateCode.toPlacedGate?] at hpg
    split_ifs at hpg with h
    simp only [Option.some.injEq] at hpg
    subst hpg
    rw [PlacedGate.matrix, star_place]
    exact congrArg (place _) (star_gate_ofInvolutive _ _)
  | (false, t, [c]) =>
    simp only [GateCode.toPlacedGate?] at hpg
    split_ifs at hpg with h
    simp only [Option.some.injEq] at hpg
    subst hpg
    rw [PlacedGate.matrix, star_place]
    exact congrArg (place _) (star_gate_ofInvolutive _ _)
  | (false, t, [c₁, c₂]) =>
    simp only [GateCode.toPlacedGate?] at hpg
    split_ifs at hpg with h
    simp only [Option.some.injEq] at hpg
    subst hpg
    rw [PlacedGate.matrix, star_place]
    exact congrArg (place _) (star_gate_ofInvolutive _ _)
  | (false, _, _ :: _ :: _ :: _) => simp [GateCode.toPlacedGate?] at hpg

/-- Reversing a list of gate codes produces the exact unitary adjoint `U†` of its circuit. -/
theorem circuit_matrix_ofCodes_reverse (m : ℕ) (gs : List GateCode) :
    Circuit.matrix (Circuit.ofCodes m gs.reverse) =
      star (Circuit.matrix (Circuit.ofCodes m gs)) := by
  induction gs with
  | nil => simp [Circuit.ofCodes]
  | cons g gs ih =>
    rw [List.reverse_cons, Circuit.ofCodes_append, Circuit.matrix_append, ih]
    cases hpg : GateCode.toPlacedGate? m g with
    | none =>
      simp [Circuit.ofCodes, hpg]
    | some pg =>
      simp only [Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, hpg,
        Circuit.matrix_cons, Circuit.matrix_nil, one_mul, star_mul,
        star_toPlacedGate?_matrix hpg]

/-! ### Filtering well-formed gates and preparing the input basis state -/

/-- Filter a gate-code list to those well-formed on `m` qubits. -/
def filterWellFormed (m : ℕ) (gs : List GateCode) : List GateCode :=
  gs.filter (fun g => decide (GateCode.WellFormed m g))

theorem ofCodes_filterWellFormed (m : ℕ) (gs : List GateCode) :
    Circuit.ofCodes m (filterWellFormed m gs) = Circuit.ofCodes m gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    unfold filterWellFormed at ih ⊢
    rw [List.filter_cons]
    by_cases hw : GateCode.WellFormed m g
    · cases hpg : GateCode.toPlacedGate? m g with
      | none => exact absurd (GateCode.isSome_toPlacedGate?_iff.mpr hw) (by simp [hpg])
      | some pg =>
        simp only [decide_eq_true hw, ↓reduceIte, Circuit.ofCodes, List.filterMap_cons, hpg]
        exact congrArg (pg :: ·) ih
    · have hnone : GateCode.toPlacedGate? m g = none := by
        cases hpg : GateCode.toPlacedGate? m g with
        | none => rfl
        | some pg => exact absurd (GateCode.isSome_toPlacedGate?_iff.mp (by simp [hpg])) hw
      simp only [decide_eq_false hw, Bool.false_eq_true, ↓reduceIte, Circuit.ofCodes,
        List.filterMap_cons, hnone]
      exact ih

theorem wellFormed_of_mem_filterWellFormed {m : ℕ} {gs : List GateCode} {g : GateCode}
    (hg : g ∈ filterWellFormed m gs) : GateCode.WellFormed m g :=
  of_decide_eq_true (List.mem_filter.mp hg).2

theorem filterWellFormed_eq_self {m : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, GateCode.WellFormed m g) : filterWellFormed m gs = gs :=
  List.filter_eq_self.mpr fun g hg => decide_eq_true (hgs g hg)

theorem wellFormed_mono {m n : ℕ} (hmn : m ≤ n) {g : GateCode}
    (hg : GateCode.WellFormed m g) : GateCode.WellFormed n g := by
  match g with
  | (true, t, cs) => exact ⟨lt_of_lt_of_le hg.1 hmn, hg.2⟩
  | (false, t, cs) => exact ⟨hg.1, hg.2.1, fun i hi => lt_of_lt_of_le (hg.2.2 i hi) hmn⟩

/-- Input-preparation classical gates: flips qubit `i < m` whenever `x.getD i false = true`. -/
def prepCodes (m : ℕ) (x : List Bool) : List GateCode :=
  ((List.range m).filter (fun i => x.getD i false)).map (fun i => (false, i, []))

theorem prepCodes_eq (m : ℕ) (x : List Bool) :
    prepCodes m x =
      ((List.range m).filter (fun i => x.getD i false)).map (fun i => (false, i, [])) := by
  rfl

theorem isClassical_prepCodes {m n : ℕ} (hmn : m ≤ n) (x : List Bool) :
    GateCode.IsClassical n (prepCodes m x) := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨i, hi, rfl⟩
  have hilt : i < m := List.mem_range.mp (List.mem_filter.mp hi).1
  refine ⟨rfl, ?_⟩
  simp [GateCode.WellFormed, lt_of_lt_of_le hilt hmn]

theorem wellFormed_of_mem_prepCodes {m : ℕ} {x : List Bool} {g : GateCode}
    (hg : g ∈ prepCodes m x) : GateCode.WellFormed m g :=
  (isClassical_prepCodes le_rfl x g hg).2

private theorem foldl_xor_filter (l : List ℕ) (p f : ℕ → Bool) (b : Bool) :
    (l.filter p).foldl (fun acc i => acc ^^ f i) b =
      l.foldl (fun acc i => acc ^^ (if p i then f i else false)) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.foldl_cons]
    cases hp : p a
    · simp [ih]
    · simp [ih]

theorem classicalRun_prepCodes_zeroBits (m : ℕ) (x : List Bool) :
    GateCode.classicalRun (prepCodes m x) (zeroBits m) = inputState m x := by
  refine funext_readBit fun c => ?_
  rw [GateCode.readBit_classicalRun_of_forall_notMem (isClassical_prepCodes le_rfl x)
    (fun _ _ g' hg' => by rcases List.mem_map.mp hg' with ⟨_, _, rfl⟩; simp)]
  unfold prepCodes
  rw [List.foldl_map]
  simp only [GateCode.target_mk, GateCode.controls_mk, List.all_nil, Bool.and_true]
  rw [foldl_xor_filter,
    GateCode.foldl_xor_range m c (fun i => if x.getD i false then decide (c = i) else false) _
      (fun i _ hne => by simp [Ne.symm hne])]
  by_cases hc : c < m
  · rw [readBit_of_lt _ hc, readBit_of_lt _ hc]
    simp [zeroBits_apply, inputState, hc]
  · rw [readBit_of_le _ (not_lt.mp hc), readBit_of_le _ (not_lt.mp hc)]
    simp [hc]

/-! ### Register extension: lifting `m`-qubit circuits to `N ≥ m` qubits -/

/-- Lift an `m`-qubit state `ψ` to an `N`-qubit state (`m ≤ N`) tensoring with `|tail|_{≥ m}⟩`. -/
noncomputable def liftState {m N : ℕ} (h : m ≤ N) (ψ : Qubits m) (tail : Fin N → Bool) :
    Qubits N :=
  WithLp.toLp 2 fun z =>
    if ∀ j : Fin N, m ≤ j.1 → z j = tail j then
      ψ.ofLp (fun i => z ⟨i.1, lt_of_lt_of_le i.isLt h⟩)
    else 0

theorem liftState_apply {m N : ℕ} (h : m ≤ N) (ψ : Qubits m) (tail z : Fin N → Bool) :
    (liftState h ψ tail).ofLp z =
      if ∀ j : Fin N, m ≤ j.1 → z j = tail j then
        ψ.ofLp (fun i => z ⟨i.1, lt_of_lt_of_le i.isLt h⟩)
      else 0 := by
  rfl

theorem liftState_ket {m N : ℕ} (h : m ≤ N) (x : Fin m → Bool) (tail : Fin N → Bool) :
    liftState h (ket x) tail =
      ket (fun j : Fin N => if hj : j.1 < m then x ⟨j.1, hj⟩ else tail j) := by
  ext z
  rw [liftState_apply, ket_apply]
  by_cases htail : ∀ j : Fin N, m ≤ j.1 → z j = tail j
  · rw [ite_eq_left htail, ket_apply]
    have heq :
        ((fun i : Fin m => z ⟨i.1, lt_of_lt_of_le i.isLt h⟩) = x) ↔
          z = (fun j : Fin N => if hj : j.1 < m then x ⟨j.1, hj⟩ else tail j) := by
      constructor
      · intro hfx
        funext j
        by_cases hj : j.1 < m
        · simp only [hj, ↓reduceDIte]
          exact congrFun hfx ⟨j.1, hj⟩
        · simp only [hj, ↓reduceDIte]
          exact htail j (not_lt.mp hj)
      · intro hz
        funext i
        rw [hz]
        simp [i.isLt]
    by_cases h1 : (fun i : Fin m => z ⟨i.1, lt_of_lt_of_le i.isLt h⟩) = x
    · rw [ite_eq_left h1, ite_eq_left (heq.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (mt heq.mpr h1)]
  · rw [ite_eq_right htail]
    have hne : z ≠ (fun j : Fin N => if hj : j.1 < m then x ⟨j.1, hj⟩ else tail j) := by
      intro hz
      apply htail
      intro j hj
      rw [hz]
      simp [not_lt.mpr hj]
    rw [ket_apply, ite_eq_right hne]

private theorem placedGate_eval_liftState_of_code {m N : ℕ} (h : m ≤ N) {g : GateCode}
    {pgM : PlacedGate m} {pgN : PlacedGate N}
    (hm : GateCode.toPlacedGate? m g = some pgM)
    (hN : GateCode.toPlacedGate? N g = some pgN)
    (ψ : Qubits m) (tail : Fin N → Bool) :
    pgN.eval (liftState h ψ tail) = liftState h (pgM.eval ψ) tail := by
  have hshape :
      ∃ (e : Fin pgM.arity ≃ Fin pgN.arity),
        (∀ i : Fin pgM.arity, (pgN.wires (e i)).1 = (pgM.wires i).1) ∧
        (∀ (y x : Fin N → Bool),
          (∀ j : Fin N, m ≤ j.1 → y j = x j) →
          (pgN.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
            (pgM.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
              (fun i : Fin m => y ⟨i.1, lt_of_lt_of_le i.isLt h⟩)
              (fun i : Fin m => x ⟨i.1, lt_of_lt_of_le i.isLt h⟩)) := by
    have hwf_mat : ∀ (k : ℕ) (U : Gate k) (A : Fin k ↪ Fin m) (B : Fin k ↪ Fin N),
        (∀ i, (B i).1 = (A i).1) →
        ∀ (y x : Fin N → Bool),
          (∀ j : Fin N, m ≤ j.1 → y j = x j) →
          (place B U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
            (place A U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
              (fun i : Fin m => y ⟨i.1, lt_of_lt_of_le i.isLt h⟩)
              (fun i : Fin m => x ⟨i.1, lt_of_lt_of_le i.isLt h⟩) := by
      intro k U A B hBA y x htail_eq
      rw [place_apply, place_apply]
      have hcond :
          (∀ j : Fin N, (¬∃ i, B i = j) → y j = x j) ↔
            (∀ j : Fin m, (¬∃ i, A i = j) →
              y ⟨j.1, lt_of_lt_of_le j.isLt h⟩ = x ⟨j.1, lt_of_lt_of_le j.isLt h⟩) := by
        constructor
        · intro h1 j hj
          apply h1 ⟨j.1, lt_of_lt_of_le j.isLt h⟩
          rintro ⟨i, hi⟩
          apply hj
          exact ⟨i, Fin.ext ((hBA i).symm.trans (congrArg Fin.val hi))⟩
        · intro h1 j hj
          by_cases hjm : j.1 < m
          · exact h1 ⟨j.1, hjm⟩ fun ⟨i, hi⟩ =>
              hj ⟨i, Fin.ext ((hBA i).trans (congrArg Fin.val hi))⟩
          · exact htail_eq j (not_lt.mp hjm)
      have hcompY : y ∘ B = (fun i : Fin m => y ⟨i.1, lt_of_lt_of_le i.isLt h⟩) ∘ A := by
        funext i; exact congrArg y (Fin.ext (hBA i))
      have hcompX : x ∘ B = (fun i : Fin m => x ⟨i.1, lt_of_lt_of_le i.isLt h⟩) ∘ A := by
        funext i; exact congrArg x (Fin.ext (hBA i))
      by_cases hc : ∀ j : Fin N, (¬∃ i, B i = j) → y j = x j
      · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc), hcompY, hcompX]
      · rw [ite_eq_right hc, ite_eq_right (mt hcond.mpr hc)]
    match g, hm, hN with
    | (true, t, []), hm, hN =>
      simp only [GateCode.toPlacedGate?] at hm hN
      split_ifs at hm with h1
      split_ifs at hN with h2
      simp only [Option.some.injEq] at hm hN
      subst hm; subst hN
      refine ⟨Equiv.refl _, fun i => by fin_cases i; rfl,
        hwf_mat 1 Gate.hadamard _ _ (fun i => by fin_cases i; rfl)⟩
    | (true, _, _ :: _), hm, _ => simp [GateCode.toPlacedGate?] at hm
    | (false, t, []), hm, hN =>
      simp only [GateCode.toPlacedGate?] at hm hN
      split_ifs at hm with h1
      split_ifs at hN with h2
      simp only [Option.some.injEq] at hm hN
      subst hm; subst hN
      refine ⟨Equiv.refl _, fun i => by fin_cases i; rfl,
        hwf_mat 1 Gate.not _ _ (fun i => by fin_cases i; rfl)⟩
    | (false, t, [c]), hm, hN =>
      simp only [GateCode.toPlacedGate?] at hm hN
      split_ifs at hm with h1
      split_ifs at hN with h2
      simp only [Option.some.injEq] at hm hN
      subst hm; subst hN
      refine ⟨Equiv.refl _, fun i => by fin_cases i <;> rfl,
        hwf_mat 2 Gate.cnot _ _ (fun i => by fin_cases i <;> rfl)⟩
    | (false, t, [c₁, c₂]), hm, hN =>
      simp only [GateCode.toPlacedGate?] at hm hN
      split_ifs at hm with h1
      split_ifs at hN with h2
      simp only [Option.some.injEq] at hm hN
      subst hm; subst hN
      refine ⟨Equiv.refl _, fun i => by fin_cases i <;> rfl,
        hwf_mat 3 Gate.toffoli _ _ (fun i => by fin_cases i <;> rfl)⟩
    | (false, _, _ :: _ :: _ :: _), hm, _ => simp [GateCode.toPlacedGate?] at hm
  obtain ⟨e, hwires, hmat⟩ := hshape
  have hwlt : ∀ i : Fin pgN.arity, (pgN.wires i).1 < m := fun i => by
    have := hwires (e.symm i)
    simp only [Equiv.apply_symm_apply] at this
    rw [this]
    exact (pgM.wires (e.symm i)).isLt
  ext y
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, liftState_apply]
  by_cases hy : ∀ j : Fin N, m ≤ j.1 → y j = tail j
  · rw [ite_eq_left hy]
    let extFn : (Fin m → Bool) → (Fin N → Bool) :=
      fun x' j => if hj : j.1 < m then x' ⟨j.1, hj⟩ else tail j
    rw [← Finset.sum_subset (s₁ := Finset.univ.image extFn) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun a _ b _ hab => by
        funext i
        have := congrFun hab ⟨i.1, lt_of_lt_of_le i.isLt h⟩
        simpa [extFn, i.isLt] using this)]
      refine sum_congr rfl fun x' _ => ?_
      have hxt : ∀ j : Fin N, m ≤ j.1 → extFn x' j = tail j := fun j hj => by
        simp [extFn, not_lt.mpr hj]
      have hrestr : (fun i : Fin m => extFn x' ⟨i.1, lt_of_lt_of_le i.isLt h⟩) = x' := by
        funext i; simp [extFn, i.isLt]
      rw [ite_eq_left hxt, hmat y (extFn x') (fun j hj => (hy j hj).trans (hxt j hj).symm),
        hrestr]
    · intro x _ hxnot
      by_cases hxt : ∀ j : Fin N, m ≤ j.1 → x j = tail j
      · exfalso
        apply hxnot
        rw [Finset.mem_image]
        refine ⟨fun i => x ⟨i.1, lt_of_lt_of_le i.isLt h⟩, mem_univ _, ?_⟩
        funext j
        by_cases hj : j.1 < m
        · simp [extFn, hj]
        · simp [extFn, hj, (hxt j (not_lt.mp hj)).symm]
      · rw [ite_eq_right hxt, mul_zero]
  · rw [ite_eq_right hy]
    refine sum_eq_zero fun x _ => ?_
    by_cases hxt : ∀ j : Fin N, m ≤ j.1 → x j = tail j
    · have hnot : ∃ j : Fin N, m ≤ j.1 ∧ y j ≠ tail j := by
        by_contra hall
        apply hy
        intro j hj
        by_contra hne
        exact hall ⟨j, hj, hne⟩
      obtain ⟨j, hj, hyn⟩ := hnot
      have hjw : ¬∃ i, pgN.wires i = j := by
        rintro ⟨i, hi⟩
        have := hwlt i
        rw [hi] at this
        omega
      have hynx : y j ≠ x j := by rw [hxt j hj]; exact hyn
      have hzero : (pgN.matrix : Matrix _ _ ℂ) y x = 0 := by
        rw [PlacedGate.matrix_apply, ite_eq_right (fun hall => hynx (hall j hjw))]
      rw [hzero, zero_mul]
    · rw [ite_eq_right hxt, mul_zero]

/-- **Register extension theorem**: a list of `m`-qubit well-formed gate codes acting on an
`N`-qubit lifted state (`m ≤ N`) applies the `m`-qubit circuit to the first `m` qubits and leaves
qubits `m, …, N - 1` untouched. -/
theorem circuit_eval_ofCodes_liftState {m N : ℕ} (h : m ≤ N) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, GateCode.WellFormed m g) (ψ : Qubits m) (tail : Fin N → Bool) :
    (Circuit.ofCodes N gs).eval (liftState h ψ tail) =
      liftState h ((Circuit.ofCodes m gs).eval ψ) tail := by
  induction gs generalizing ψ with
  | nil => simp [Circuit.ofCodes]
  | cons g gs ih =>
    have hg : GateCode.WellFormed m g := hgs g (List.mem_cons_self ..)
    have hgs' : ∀ g' ∈ gs, GateCode.WellFormed m g' :=
      fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    obtain ⟨pgM, hpgM⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hg)
    obtain ⟨pgN, hpgN⟩ :=
      Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr (wellFormed_mono h hg))
    simp only [Circuit.ofCodes, List.filterMap_cons, hpgM, hpgN, Circuit.eval_cons]
    rw [placedGate_eval_liftState_of_code h hpgM hpgN ψ tail]
    exact ih hgs' (pgM.eval ψ)

/-! ### One-ancilla uncomputation circuit (`⟨0^{m+1} | U | 0^{m+1}⟩ = acceptProb`) -/

/-- Number of Hadamard gate codes in a gate list. -/
def hadamardCount (gs : List GateCode) : ℕ :=
  (gs.filter (fun g => g.1)).length

theorem hadamardCount_nil : hadamardCount [] = 0 := by
  rfl

theorem hadamardCount_cons (g : GateCode) (gs : List GateCode) :
    hadamardCount (g :: gs) = (if g.1 then 1 else 0) + hadamardCount gs := by
  unfold hadamardCount
  rw [List.filter_cons]
  cases g.1 <;> simp [Nat.add_comm]

theorem hadamardCount_append (gs hs : List GateCode) :
    hadamardCount (gs ++ hs) = hadamardCount gs + hadamardCount hs := by
  unfold hadamardCount
  rw [List.filter_append, List.length_append]

theorem hadamardCount_reverse (gs : List GateCode) :
    hadamardCount gs.reverse = hadamardCount gs := by
  unfold hadamardCount
  rw [List.filter_reverse, List.length_reverse]

/-- One-ancilla uncomputation circuit on `m + 1` qubits (`m ≥ 1`):
`V ++ [CNOT(0 → m)] ++ V.reverse ++ [X_m]`, where `V = prepCodes m x ++ filterWellFormed m gs`. -/
def acceptInnerCodes (m : ℕ) (x : List Bool) (gs : List GateCode) : List GateCode :=
  let V := prepCodes m x ++ filterWellFormed m gs
  V ++ [(false, m, [0])] ++ V.reverse ++ [(false, m, [])]

theorem acceptInnerCodes_eq (m : ℕ) (x : List Bool) (gs : List GateCode) :
    acceptInnerCodes m x gs =
      let V := prepCodes m x ++ filterWellFormed m gs
      V ++ [(false, m, [0])] ++ V.reverse ++ [(false, m, [])] := by
  rfl

theorem wellFormed_acceptInnerCodes {m : ℕ} (hm : 1 ≤ m) (x : List Bool) (gs : List GateCode) :
    ∀ g ∈ acceptInnerCodes m x gs, GateCode.WellFormed (m + 1) g := by
  intro g hg
  set V := prepCodes m x ++ filterWellFormed m gs
  have hV : ∀ g' ∈ V, GateCode.WellFormed m g' := by
    intro g' hg'
    rcases List.mem_append.mp hg' with h1 | h2
    · exact wellFormed_of_mem_prepCodes h1
    · exact wellFormed_of_mem_filterWellFormed h2
  have hg' : g ∈ V ++ [(false, m, [0])] ++ V.reverse ++ [(false, m, [])] := hg
  simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hg'
  rcases hg' with ((h1 | rfl) | h2) | rfl
  · exact wellFormed_mono (Nat.le_succ m) (hV g h1)
  · simp [GateCode.WellFormed, show m ≠ 0 by omega]
  · exact wellFormed_mono (Nat.le_succ m) (hV g h2)
  · simp [GateCode.WellFormed]

/-- `acceptInnerCodes` always contains an even number of Hadamard gates (because `V` and
`V.reverse` pair up every Hadamard gate). -/
theorem even_hadamardCount_acceptInnerCodes (m : ℕ) (x : List Bool) (gs : List GateCode) :
    Even (hadamardCount (acceptInnerCodes m x gs)) := by
  unfold acceptInnerCodes
  rw [hadamardCount_append, hadamardCount_append, hadamardCount_append, hadamardCount_reverse]
  have h0 : hadamardCount [(false, m, [0])] = 0 := rfl
  have h1 : hadamardCount [(false, m, [])] = 0 := rfl
  rw [h0, h1]
  exact ⟨hadamardCount (prepCodes m x ++ filterWellFormed m gs), by omega⟩

/-- **Exact amplitude-to-acceptance-probability identity**: for `m ≥ 1`, the `(m + 1)`-qubit
uncomputation circuit `acceptInnerCodes m x gs` has amplitude
`⟨0^{m+1} | U | 0^{m+1}⟩ = acceptProb m gs x`. -/
theorem acceptInnerCodes_apply_zero {m : ℕ} (hm : 1 ≤ m) (x : List Bool) (gs : List GateCode) :
    ((Circuit.ofCodes (m + 1) (acceptInnerCodes m x gs)).run (zeroBits (m + 1))).ofLp
        (zeroBits (m + 1)) =
      (Cslib.Quantum.acceptProb m gs x : ℂ) := by
  set V := prepCodes m x ++ filterWellFormed m gs
  have hVwf : ∀ g ∈ V, GateCode.WellFormed m g := fun g hg => by
    rcases List.mem_append.mp hg with h1 | h2
    · exact wellFormed_of_mem_prepCodes h1
    · exact wellFormed_of_mem_filterWellFormed h2
  set ψ := (Circuit.ofCodes m gs).run (inputState m x)
  have hV_run : (Circuit.ofCodes m V).eval (ket (zeroBits m)) = ψ := by
    dsimp only [V, ψ, Circuit.run]
    rw [Circuit.ofCodes_append, Circuit.eval_append,
      Circuit.eval_ofCodes_ket (isClassical_prepCodes le_rfl x),
      classicalRun_prepCodes_zeroBits, ofCodes_filterWellFormed]
  have hxm_cl : GateCode.IsClassical (m + 1) [(false, m, [])] := by
    intro g hg; rcases List.mem_singleton.mp hg with rfl
    exact ⟨rfl, by simp [GateCode.WellFormed]⟩
  have hcnot_cl : GateCode.IsClassical (m + 1) [(false, m, [0])] := by
    intro g hg; rcases List.mem_singleton.mp hg with rfl
    exact ⟨rfl, by simp [GateCode.WellFormed, show m ≠ 0 by omega]⟩
  have hlast_eq : Fin.last m = (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) := rfl
  have hxm_ket :
      (Circuit.ofCodes (m + 1) [(false, m, [])]).eval (ket (zeroBits (m + 1))) =
        ket (basisBit (m + 1) (Fin.last m)) := by
    rw [Circuit.eval_ofCodes_ket hxm_cl]
    congr 1
    refine funext_readBit fun c => ?_
    simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
      GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, List.all_nil,
      Bool.and_true]
    by_cases hc : c < m + 1
    · rw [readBit_of_lt _ hc, readBit_of_lt _ hc]
      simp [zeroBits_apply, basisBit_apply, Fin.ext_iff]
    · rw [readBit_of_le _ (not_lt.mp hc), readBit_of_le _ (not_lt.mp hc)]
      have hne : c ≠ m := by omega
      simp [hne]
  have hzero_lift :
      ket (zeroBits (m + 1)) = liftState (Nat.le_succ m) (ket (zeroBits m)) (zeroBits (m + 1)) := by
    rw [liftState_ket]
    congr 1; funext j; by_cases hj : j.1 < m <;> simp [hj, zeroBits_apply]
  have hbasis_lift :
      ket (basisBit (m + 1) (Fin.last m)) =
        liftState (Nat.le_succ m) (ket (zeroBits m)) (basisBit (m + 1) (Fin.last m)) := by
    rw [liftState_ket]
    congr 1; funext j
    by_cases hj : j.1 < m
    · simp [hj, zeroBits_apply, basisBit_apply, Fin.ext_iff, show j.1 ≠ m by omega]
    · simp [hj]
  have hV_zero :
      (Circuit.ofCodes (m + 1) V).eval (ket (zeroBits (m + 1))) =
        liftState (Nat.le_succ m) ψ (zeroBits (m + 1)) := by
    rw [hzero_lift, circuit_eval_ofCodes_liftState (Nat.le_succ m) hVwf, hV_run]
  have hV_one :
      (Circuit.ofCodes (m + 1) V).eval (ket (basisBit (m + 1) (Fin.last m))) =
        liftState (Nat.le_succ m) ψ (basisBit (m + 1) (Fin.last m)) := by
    rw [hbasis_lift, circuit_eval_ofCodes_liftState (Nat.le_succ m) hVwf, hV_run]
  have hstar_xm :
      star (Circuit.matrix (Circuit.ofCodes (m + 1) [(false, m, [])])) =
        Circuit.matrix (Circuit.ofCodes (m + 1) [(false, m, [])]) := by
    simpa using (circuit_matrix_ofCodes_reverse (m + 1) [(false, m, [])]).symm
  have hinner_eq :
      ((Circuit.ofCodes (m + 1) (acceptInnerCodes m x gs)).run (zeroBits (m + 1))).ofLp
          (zeroBits (m + 1)) =
        inner ℂ (liftState (Nat.le_succ m) ψ (basisBit (m + 1) (Fin.last m)))
          ((Circuit.ofCodes (m + 1) [(false, m, [0])]).eval
            (liftState (Nat.le_succ m) ψ (zeroBits (m + 1)))) := by
    have h0 :
        ((Circuit.ofCodes (m + 1) (acceptInnerCodes m x gs)).run (zeroBits (m + 1))).ofLp
            (zeroBits (m + 1)) =
          inner ℂ (ket (zeroBits (m + 1)))
            ((Circuit.ofCodes (m + 1) (acceptInnerCodes m x gs)).run (zeroBits (m + 1))) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Finset.sum_eq_single (zeroBits (m + 1))]
      · simp [ket_apply]
      · intro z _ hz; simp [ket_apply, hz]
      · intro h; exact absurd (mem_univ _) h
    rw [h0]
    unfold acceptInnerCodes Circuit.run
    rw [Circuit.ofCodes_append, Circuit.eval_append,
      Circuit.ofCodes_append, Circuit.eval_append,
      Circuit.ofCodes_append, Circuit.eval_append]
    have hmove1 : ∀ (φ : Qubits (m + 1)),
        inner ℂ (ket (zeroBits (m + 1)))
            ((Circuit.ofCodes (m + 1) [(false, m, [])]).eval φ) =
          inner ℂ ((Circuit.ofCodes (m + 1) [(false, m, [])]).eval (ket (zeroBits (m + 1)))) φ := by
      intro φ
      set Xm := Circuit.matrix (Circuit.ofCodes (m + 1) [(false, m, [])])
      have hself : Xm * Xm = 1 := by
        calc
          Xm * Xm = star Xm * Xm := by rw [hstar_xm]
          _ = 1 := Subtype.ext (Unitary.star_mul_self_of_mem Xm.2)
      calc
        inner ℂ (ket (zeroBits (m + 1))) ((Circuit.ofCodes (m + 1) [(false, m, [])]).eval φ)
            = inner ℂ ((Circuit.ofCodes (m + 1) [(false, m, [])]).eval (ket (zeroBits (m + 1))))
                ((Circuit.ofCodes (m + 1) [(false, m, [])]).eval
                  ((Circuit.ofCodes (m + 1) [(false, m, [])]).eval φ)) :=
              ((Circuit.ofCodes (m + 1) [(false, m, [])]).eval.inner_map_map _ _).symm
        _ = inner ℂ ((Circuit.ofCodes (m + 1) [(false, m, [])]).eval (ket (zeroBits (m + 1))))
              φ := by
              rw [Circuit.eval, ← unitaryEquiv_mul, hself, unitaryEquiv_one]
    have hmove2 : ∀ (φ₁ φ₂ : Qubits (m + 1)),
        inner ℂ φ₁ ((Circuit.ofCodes (m + 1) V.reverse).eval φ₂) =
          inner ℂ ((Circuit.ofCodes (m + 1) V).eval φ₁) φ₂ := by
      intro φ₁ φ₂
      have hmul :
          Circuit.matrix (Circuit.ofCodes (m + 1) V) *
            Circuit.matrix (Circuit.ofCodes (m + 1) V.reverse) = 1 := by
        rw [circuit_matrix_ofCodes_reverse]
        exact Subtype.ext
          (Unitary.mul_star_self_of_mem (Circuit.matrix (Circuit.ofCodes (m + 1) V)).2)
      calc
        inner ℂ φ₁ ((Circuit.ofCodes (m + 1) V.reverse).eval φ₂)
            = inner ℂ ((Circuit.ofCodes (m + 1) V).eval φ₁)
                ((Circuit.ofCodes (m + 1) V).eval ((Circuit.ofCodes (m + 1) V.reverse).eval φ₂)) :=
              ((Circuit.ofCodes (m + 1) V).eval.inner_map_map _ _).symm
        _ = inner ℂ ((Circuit.ofCodes (m + 1) V).eval φ₁) φ₂ := by
              rw [Circuit.eval, Circuit.eval, ← unitaryEquiv_mul, hmul, unitaryEquiv_one]
    rw [hmove1, hxm_ket, hmove2, hV_one, hV_zero]
  rw [hinner_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply, Complex.star_def, Circuit.eval_ofCodes_apply hcnot_cl]
  let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
    { toFun := fun z => (fun i => z i.castSucc, z (Fin.last m))
      invFun := fun p => Fin.snoc (α := fun _ => Bool) p.1 p.2
      left_inv := fun z => by
        funext i
        refine Fin.lastCases ?_ (fun r => ?_) i <;> simp
      right_inv := fun p => by
        ext i <;> simp }
  rw [Fintype.sum_equiv e _
    (fun p : (Fin m → Bool) × Bool =>
      if p.2 = true ∧ p.1 ⟨0, hm⟩ = true then ((‖ψ.ofLp p.1‖ ^ 2 : ℝ) : ℂ) else 0) (fun z => by
    simp only [e, Equiv.coe_fn_mk, liftState_apply, GateCode.classicalUnrun_cons,
      GateCode.classicalUnrun_nil]
    have hzm_iff :
        (∀ j : Fin (m + 1), m ≤ j.1 → z j = basisBit (m + 1) (Fin.last m) j) ↔
          z (Fin.last m) = true := by
      constructor
      · intro h
        have hm1 := h (Fin.last m) (by simp)
        simpa [basisBit_apply] using hm1
      · intro hz j hj
        have hjeq : j = Fin.last m := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
        subst hjeq
        simpa [basisBit_apply] using hz
    have hstep_m :
        GateCode.classicalStep (false, m, [0]) z (Fin.last m) =
          (z (Fin.last m) ^^ z (Fin.castSucc ⟨0, hm⟩)) := by
      have h1 := GateCode.readBit_classicalStep (false, m, [0]) z m
      rw [readBit_of_lt _ (Nat.lt_succ_self m), readBit_of_lt _ (Nat.lt_succ_self m)] at h1
      have h0 : readBit z 0 = z (Fin.castSucc ⟨0, hm⟩) := by
        rw [readBit_of_lt _ (by omega : 0 < m + 1)]; rfl
      simpa [h0, hlast_eq] using h1
    have hstep_cast :
        (fun i : Fin m =>
          GateCode.classicalStep (false, m, [0]) z ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) =
          (fun i : Fin m => z i.castSucc) := by
      funext i
      have h1 := GateCode.readBit_classicalStep (false, m, [0]) z i.1
      rw [readBit_of_lt _ (Nat.lt_succ_of_lt i.isLt),
        readBit_of_lt _ (Nat.lt_succ_of_lt i.isLt)] at h1
      have hne : i.1 ≠ m := Nat.ne_of_lt i.isLt
      have hic : (⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = i.castSucc := rfl
      simpa [hne, hic] using h1
    have hstep_zero_iff :
        (∀ j : Fin (m + 1), m ≤ j.1 →
          GateCode.classicalStep (false, m, [0]) z j = zeroBits (m + 1) j) ↔
          (z (Fin.last m) ^^ z (Fin.castSucc ⟨0, hm⟩)) = false := by
      constructor
      · intro h
        have := h (Fin.last m) (by simp)
        rw [hstep_m, zeroBits_apply] at this
        exact this
      · intro h j hj
        have hjeq : j = Fin.last m := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
        subst hjeq
        rw [hstep_m, zeroBits_apply]; exact h
    by_cases hlast : z (Fin.last m) = true
    · rw [ite_eq_left (hzm_iff.mpr hlast)]
      by_cases h0 : z (Fin.castSucc ⟨0, hm⟩) = true
      · have hxor : (z (Fin.last m) ^^ z (Fin.castSucc ⟨0, hm⟩)) = false := by
          rw [hlast, h0]; rfl
        rw [ite_eq_left (hstep_zero_iff.mpr hxor), ite_eq_left ⟨hlast, h0⟩, hstep_cast]
        change ψ.ofLp (fun i => z i.castSucc) * (starRingEnd ℂ) (ψ.ofLp fun i => z i.castSucc) = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · have h0f : z (Fin.castSucc ⟨0, hm⟩) = false := Bool.eq_false_iff.mpr h0
        have hxor : ¬(z (Fin.last m) ^^ z (Fin.castSucc ⟨0, hm⟩)) = false := by
          rw [hlast, h0f]; decide
        rw [ite_eq_right (mt hstep_zero_iff.mp hxor), ite_eq_right (fun h => h0 h.2), zero_mul]
    · rw [ite_eq_right (mt hzm_iff.mp hlast), map_zero, mul_zero,
        ite_eq_right (fun h => hlast h.1)])]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.false_eq_true, false_and, ↓reduceIte, true_and, add_zero]
  unfold Cslib.Quantum.acceptProb measureProb
  rw [Complex.ofReal_sum, ← Finset.sum_filter]
  refine sum_congr ?_ fun y _ => by simp [ψ]
  ext y
  simp [mem_accepting hm]

end Papers.arxiv_2207_05865
