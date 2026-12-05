module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhao Wang, Tianyuan Zheng, Lior Horesh,
   "From String Detection to Orthogonal Vector Problem", arXiv:2209.11452,
   https://arxiv.org/abs/2209.11452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for "From String Detection to Orthogonal Vector Problem"

This module defines the quantum gates, circuits, parallel circuit depth, and the five formal
definitions from Yunhao Wang, Tianyuan Zheng, and Lior Horesh, *From String Detection to
Orthogonal Vector Problem* (`arXiv:2209.11452`):

* Definition 1 (`def:search_prob`, `main.tex:64-66`): Unstructured Search Problem
  (`IsUnstructuredSearchWinner`, `phaseOracleOp`).
* Definition 2 (`def:sdp`, `main.tex:77-80`): String Detection Problem
  (`IsTopMeasurement`, `IsStrictTopMeasurement`, `SolvesStringDetection`,
  `SolvesMultiStringDetection`).
* Definition 3 (`def:ovp_1`, `main.tex:89-91`): Basic Orthogonal Vector Problem
  (`binDot`, `AreOrthogonalBinVec`, `encodeTwoBitQubit`, `IsBasicOVPSolution`).
* Definition 4 (`modified_gsa`, `main.tex:350-365`): Modified Grover's Search Algorithm
  (`modifiedGSAStep`, `modifiedGSA`).
* Definition 5 (`def:one_comp`, `main.tex:380-382`): Quantum One's Complement
  (`onesComplement`, `SolvesQuantumOnesComplement`).

All quantum states, gates, circuits, and measurements are built directly on the canonical
`Cslib.Quantum` framework from `CslibFrontier.Computability.Circuit.Quantum.Basic` and
`CslibFrontier.Foundations.Quantum.Measurement`. All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2209_11452

open Cslib.Quantum Matrix Finset
open scoped ComplexConjugate InnerProductSpace

/-! ### Binary dot product and one's complement -/

/-- The inner product of two `n`-bit binary vectors `u, v : Fin n → Bool` viewed in `{0, 1}^n`,
counting the number of coordinates where both bits are `true`. -/
def binDot {n : ℕ} (u v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => u i && v i).card

/-- Evaluation of `binDot` as a finite sum over coordinates. -/
theorem binDot_eq_sum {n : ℕ} (u v : Fin n → Bool) :
    binDot u v = ∑ i : Fin n, if u i && v i then 1 else 0 := by
  simp [binDot, Finset.sum_boole]

/-- Two `n`-bit binary vectors `u, v ∈ {0, 1}^n` are orthogonal iff their inner product
`⟨u, v⟩ = 0` (`main.tex:90`, `main.tex:384`). -/
def AreOrthogonalBinVec {n : ℕ} (u v : Fin n → Bool) : Prop :=
  binDot u v = 0

/-- Characterization of binary vector orthogonality in terms of coordinates. -/
theorem areOrthogonalBinVec_iff {n : ℕ} (u v : Fin n → Bool) :
    AreOrthogonalBinVec u v ↔ ∀ i : Fin n, (u i && v i) = false := by
  simp only [AreOrthogonalBinVec, binDot, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_implies, Bool.not_eq_true]

/-- The bitwise one's complement of an `n`-bit binary vector `v ∈ {0, 1}^n` (`main.tex:380-384`). -/
def onesComplement {n : ℕ} (v : Fin n → Bool) : Fin n → Bool :=
  fun i => !v i

/-- Evaluation of `onesComplement` at coordinate `i`. -/
theorem onesComplement_apply {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    onesComplement v i = !v i := by
  rfl

/-- Bitwise one's complement is an involution. -/
theorem onesComplement_involutive (n : ℕ) : Function.Involutive (@onesComplement n) := by
  intro v
  funext i
  simp [onesComplement]

/-- Every coordinate of `onesComplement v` differs from `v` (`main.tex:384`). -/
theorem onesComplement_ne {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    v i ≠ onesComplement v i := by
  cases h : v i <;> simp [onesComplement, h]

/-- Every binary vector is orthogonal to its one's complement (`main.tex:384`). -/
theorem areOrthogonalBinVec_onesComplement {n : ℕ} (v : Fin n → Bool) :
    AreOrthogonalBinVec v (onesComplement v) := by
  rw [areOrthogonalBinVec_iff]
  intro i
  cases h : v i <;> simp [onesComplement, h]

/-! ### Diagonal phase gates, Pauli-Z, CZ, multi-controlled Z, and c-SWAP -/

/-- The diagonal phase-flip gate `|x⟩ ↦ (-1)^{f(x)} |x⟩` on `k` qubits for any boolean predicate
`f : (Fin k → Bool) → Bool` (`main.tex:70`). -/
noncomputable def phaseGate {k : ℕ} (f : (Fin k → Bool) → Bool) : Gate k :=
  ⟨Matrix.diagonal (fun x => if f x then (-1 : ℂ) else 1), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    ext x y
    by_cases hxy : x = y
    · subst hxy
      by_cases hfx : f x <;> simp [hfx]
    · simp [hxy]⟩

/-- Matrix entries of the diagonal phase gate `phaseGate f`. -/
theorem phaseGate_apply {k : ℕ} (f : (Fin k → Bool) → Bool) (y x : Fin k → Bool) :
    (phaseGate f : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x =
      if y = x then (if f x then -1 else 1) else 0 := by
  by_cases h : y = x
  · subst h
    simp [phaseGate]
  · simp [phaseGate, h]

/-- Action of a placed diagonal phase gate on an arbitrary `n`-qubit state. -/
theorem eval_placedPhaseGate_apply {n k : ℕ} (f : (Fin k → Bool) → Bool) (A : Fin k ↪ Fin n)
    (ψ : Qubits n) (y : Fin n → Bool) :
    ((PlacedGate.mk k (phaseGate f) A).eval ψ).ofLp y =
      (if f (y ∘ A) then (-1 : ℂ) else 1) * ψ.ofLp y := by
  have hrow : ∀ x : Fin n → Bool,
      ((PlacedGate.mk k (phaseGate f) A).matrix : Matrix _ _ ℂ) y x =
        if x = y then (if f (y ∘ A) then (-1 : ℂ) else 1) else 0 := by
    intro x
    change (place A (phaseGate f) : Matrix _ _ ℂ) y x = _
    rw [place_apply, phaseGate_apply]
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp only [hxy, ↓reduceIte]
      by_cases hoff : ∀ j : Fin n, (¬∃ i : Fin k, A i = j) → y j = x j
      · simp only [eq_true hoff, ↓reduceIte]
        have hcomp : y ∘ A ≠ x ∘ A := by
          intro h
          apply hxy
          funext j
          by_cases hj : ∃ i, A i = j
          · rcases hj with ⟨i, rfl⟩
            exact (congrFun h i).symm
          · exact (hoff j hj).symm
        simp only [hcomp, ↓reduceIte]
      · simp only [eq_false hoff, ↓reduceIte]
  simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, hrow, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The single-qubit Pauli-Z gate `|0⟩ ↦ |0⟩`, `|1⟩ ↦ -|1⟩`. -/
noncomputable def pauliZ : Gate 1 :=
  phaseGate (fun x => x 0)

/-- The 2-qubit controlled-Z gate `CZ` flipping the phase of `|11⟩` (`main.tex:123`,
`main.tex:275`, `main.tex:386`). -/
noncomputable def ctrlZ : Gate 2 :=
  phaseGate (fun x => x 0 && x 1)

/-- The `k`-qubit multi-controlled-Z gate `C^{k-1}Z` flipping the phase of `|1⋯1⟩`
(`main.tex:188`). -/
noncomputable def multiCtrlZ (k : ℕ) : Gate k :=
  phaseGate (fun x => decide (∀ i : Fin k, x i = true))

/-- The `n`-qubit phase oracle gate `U_f |x⟩ = (-1)^{f(x)} |x⟩` (`main.tex:70`). -/
noncomputable def phaseOracle {n : ℕ} (f : (Fin n → Bool) → Bool) : Gate n :=
  phaseGate f

/-- The permutation underlying the 3-qubit controlled-SWAP (Fredkin) gate (`main.tex:219`). -/
def cswapPerm (x : Fin 3 → Bool) : Fin 3 → Bool :=
  if x 0 then ![x 0, x 2, x 1] else x

/-- The controlled-SWAP permutation on 3 bits is an involution. -/
theorem cswapPerm_involutive : Function.Involutive cswapPerm := by
  intro x
  funext i
  cases h0 : x 0 <;> fin_cases i <;> simp [cswapPerm, h0]

/-- When control bit `x 0 = false`, `cswapPerm` acts as the identity. -/
theorem cswapPerm_of_false {x : Fin 3 → Bool} (h0 : x 0 = false) : cswapPerm x = x := by
  simp [cswapPerm, h0]

/-- When control bit `x 0 = true`, `cswapPerm` swaps wires `1` and `2`. -/
theorem cswapPerm_of_true {x : Fin 3 → Bool} (h0 : x 0 = true) :
    cswapPerm x = ![true, x 2, x 1] := by
  funext i
  fin_cases i <;> simp [cswapPerm, h0]

/-- The 3-qubit controlled-SWAP (`c-SWAP` / Fredkin) gate (`main.tex:218-230`, Eq. (7)). -/
noncomputable def cswap : Gate 3 :=
  Gate.ofInvolutive cswapPerm cswapPerm_involutive

/-- Exact matrix entries of the 3-qubit `c-SWAP` gate (Eq. (7), `main.tex:218-230`):
`⟨y| c-SWAP |x⟩ = 1` iff `y = cswapPerm x` (fixing `000, 001, 010, 011, 100, 111` and swapping
`101 ↔ 110`). -/
theorem cswap_matrix_apply (y x : Fin 3 → Bool) :
    (cswap : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = cswapPerm x then 1 else 0 := by
  dsimp only [cswap, Gate.ofInvolutive]
  rw [Gate.ofPerm_apply]
  rfl

/-! ### Standard placed gates and single-qubit gate evaluation lemmas -/

/-- Embedding a single wire `i : Fin n` as `Fin 1 ↪ Fin n`. -/
def singleWire {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

/-- Embedding two distinct wires `c ≠ t` as `Fin 2 ↪ Fin n`. -/
def pairWires {n : ℕ} (c t : Fin n) (hct : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨![c, t], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

/-- A placed Hadamard gate `H` on qubit `i`. -/
noncomputable def placedHadamard {n : ℕ} (i : Fin n) : PlacedGate n :=
  ⟨1, Gate.hadamard, singleWire i⟩

/-- A placed Pauli-X (`NOT`) gate on qubit `i`. -/
noncomputable def placedNot {n : ℕ} (i : Fin n) : PlacedGate n :=
  ⟨1, Gate.not, singleWire i⟩

/-- A placed Pauli-Z gate on qubit `i`. -/
noncomputable def placedPauliZ {n : ℕ} (i : Fin n) : PlacedGate n :=
  ⟨1, pauliZ, singleWire i⟩

/-- A placed controlled-Z gate `CZ` on distinct qubits `c` and `t`. -/
noncomputable def placedCtrlZ {n : ℕ} (c t : Fin n) (hct : c ≠ t) : PlacedGate n :=
  ⟨2, ctrlZ, pairWires c t hct⟩

/-- A placed `C^{n-1}Z` gate acting on all `n` qubits in order. -/
noncomputable def placedMultiCtrlZ (n : ℕ) : PlacedGate n :=
  ⟨n, multiCtrlZ n, Function.Embedding.refl _⟩

/-- A placed phase oracle `U_f` acting on all `n` qubits in order. -/
noncomputable def placedPhaseOracle {n : ℕ} (f : (Fin n → Bool) → Bool) : PlacedGate n :=
  ⟨n, phaseOracle f, Function.Embedding.refl _⟩

/-- Exact coordinate action of a placed Pauli-X gate on an arbitrary state. -/
theorem eval_placedNot_apply {n : ℕ} (i : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((placedNot i).eval ψ).ofLp y = ψ.ofLp (Function.update y i (!y i)) := by
  have hinv : Function.Involutive (fun x : Fin n → Bool => Function.update x i (!x i)) := by
    intro x
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
  apply PlacedGate.eval_apply_of_involutive (placedNot i) hinv
  intro x
  dsimp only [placedNot, Gate.not, Gate.ofInvolutive]
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    change (splitEquiv (singleWire j)).symm _ ((singleWire j) 0) = _
    rw [splitEquiv_symm_apply_wire]
    rw [Function.update_self]
    rfl
  · have hnot : ¬∃ a : Fin 1, singleWire i a = j := by
      rintro ⟨a, ha⟩
      exact hj ha.symm
    rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd,
      Function.update_of_ne hj]

/-- Exact coordinate action of a placed Hadamard gate on an arbitrary state. -/
theorem eval_placedHadamard_apply {n : ℕ} (i : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((placedHadamard i).eval ψ).ofLp y =
      ((Real.sqrt 2)⁻¹ : ℝ) *
        (ψ.ofLp (Function.update y i false) +
          (if y i then (-1 : ℂ) else 1) * ψ.ofLp (Function.update y i true)) := by
  have hne : Function.update y i false ≠ Function.update y i true := by
    intro h
    have := congrFun h i
    simp at this
  have hsum :
      ∑ x : Fin n → Bool,
        ((placedHadamard i).matrix : Matrix _ _ ℂ) y x * ψ.ofLp x =
      ∑ x ∈ ({Function.update y i false, Function.update y i true} : Finset (Fin n → Bool)),
        ((placedHadamard i).matrix : Matrix _ _ ℂ) y x * ψ.ofLp x := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro x _ hx
    change (place (singleWire i) Gate.hadamard : Matrix _ _ ℂ) y x * ψ.ofLp x = 0
    rw [place_apply]
    have hnot : ¬∀ j : Fin n, (¬∃ a : Fin 1, singleWire i a = j) → y j = x j := by
      intro hall
      apply hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      cases hxi : x i
      · left
        funext j
        by_cases hj : j = i
        · subst hj
          simp [hxi]
        · rw [Function.update_of_ne hj]
          exact (hall j (by rintro ⟨a, ha⟩; exact hj ha.symm)).symm
      · right
        funext j
        by_cases hj : j = i
        · subst hj
          simp [hxi]
        · rw [Function.update_of_ne hj]
          exact (hall j (by rintro ⟨a, ha⟩; exact hj ha.symm)).symm
    simp only [hnot, ↓reduceIte, zero_mul]
  have hmat : ∀ b : Bool,
      ((placedHadamard i).matrix : Matrix _ _ ℂ) y (Function.update y i b) =
        (if y i && b then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ) := by
    intro b
    change (place (singleWire i) Gate.hadamard : Matrix _ _ ℂ) y (Function.update y i b) = _
    rw [place_apply]
    have hoff : ∀ j : Fin n, (¬∃ a : Fin 1, singleWire i a = j) →
        y j = Function.update y i b j := by
      intro j hj
      have hji : j ≠ i := fun h => hj ⟨0, h.symm⟩
      rw [Function.update_of_ne hji]
    have h0 : singleWire i 0 = i := rfl
    simp only [eq_true hoff, ↓reduceIte, Gate.hadamard_apply, Function.comp_apply, h0,
      Function.update_self]
  simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
  rw [hsum, Finset.sum_pair hne, hmat false, hmat true]
  cases hyi : y i <;> simp <;> ring

/-- Exact coordinate action of a placed Pauli-Z gate on an arbitrary state. -/
theorem eval_placedPauliZ_apply {n : ℕ} (i : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((placedPauliZ i).eval ψ).ofLp y = (if y i then (-1 : ℂ) else 1) * ψ.ofLp y := by
  dsimp only [placedPauliZ, pauliZ]
  rw [eval_placedPhaseGate_apply]
  rfl

/-- Exact coordinate action of a placed controlled-Z gate on an arbitrary state. -/
theorem eval_placedCtrlZ_apply {n : ℕ} (c t : Fin n) (hct : c ≠ t) (ψ : Qubits n)
    (y : Fin n → Bool) :
    ((placedCtrlZ c t hct).eval ψ).ofLp y =
      (if y c && y t then (-1 : ℂ) else 1) * ψ.ofLp y := by
  dsimp only [placedCtrlZ, ctrlZ]
  rw [eval_placedPhaseGate_apply]
  rfl

/-- Exact coordinate action of `placedMultiCtrlZ n` on an arbitrary state. -/
theorem eval_placedMultiCtrlZ_apply {n : ℕ} (ψ : Qubits n) (y : Fin n → Bool) :
    ((placedMultiCtrlZ n).eval ψ).ofLp y =
      (if ∀ i : Fin n, y i = true then (-1 : ℂ) else 1) * ψ.ofLp y := by
  dsimp only [placedMultiCtrlZ, multiCtrlZ]
  rw [eval_placedPhaseGate_apply]
  simp

/-- Exact coordinate action of `placedPhaseOracle f` on an arbitrary state. -/
theorem eval_placedPhaseOracle_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (ψ : Qubits n)
    (y : Fin n → Bool) :
    ((placedPhaseOracle f).eval ψ).ofLp y = (if f y then (-1 : ℂ) else 1) * ψ.ofLp y := by
  dsimp only [placedPhaseOracle, phaseOracle]
  rw [eval_placedPhaseGate_apply]
  rfl

/-! ### Global `X^{\otimes n}`, `H^{\otimes n}`, uniform state, and Grover diffuser -/

/-- Applying `NOT` (`X`) gates to all `n` qubits. -/
noncomputable def notAll (n : ℕ) : Circuit n :=
  (List.finRange n).map placedNot

/-- Applying Hadamard (`H`) gates to all `n` qubits. -/
noncomputable def hadamardAll (n : ℕ) : Circuit n :=
  (List.finRange n).map placedHadamard

private theorem eval_notList_apply {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) (ψ : Qubits n)
    (y : Fin n → Bool) :
    (Circuit.eval (l.map placedNot) ψ).ofLp y = ψ.ofLp (fun i => if i ∈ l then !y i else y i) := by
  induction l generalizing ψ y with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, Circuit.eval_cons, ih hl.2, eval_placedNot_apply]
    apply congrArg ψ.ofLp
    funext j
    by_cases hja : j = a
    · subst hja
      simp [hl.1]
    · simp [hja]

/-- Applying `X^{\otimes n}` bitwise-complements the basis labels of any `n`-qubit state. -/
theorem eval_notAll_apply {n : ℕ} (ψ : Qubits n) (y : Fin n → Bool) :
    ((notAll n).eval ψ).ofLp y = ψ.ofLp (onesComplement y) := by
  rw [notAll, eval_notList_apply _ (List.nodup_finRange n)]
  apply congrArg ψ.ofLp
  funext i
  simp [onesComplement]

private theorem eval_hadamardList_apply {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) (ψ : Qubits n)
    (y : Fin n → Bool) :
    (Circuit.eval (l.map placedHadamard) ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ l.length *
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ j, j ∉ l → x j = y j),
          (-1 : ℂ) ^ ((l.toFinset.filter fun i => y i && x i).card) * ψ.ofLp x := by
  induction l generalizing ψ y with
  | nil =>
    have hfilt : (Finset.univ.filter fun x : Fin n → Bool => ∀ j, x j = y j) = {y} := by
      ext x
      simp [funext_iff]
    simp [hfilt]
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, Circuit.eval_cons, ih hl.2]
    set S : Finset (Fin n → Bool) :=
      Finset.univ.filter (fun x : Fin n → Bool => ∀ j, j ∉ t → x j = y j)
    set T : Finset (Fin n → Bool) :=
      Finset.univ.filter (fun x : Fin n → Bool => ∀ j, j ∉ a :: t → x j = y j)
    have hT0 :
        Finset.image (fun x => Function.update x a false) S =
          T.filter (fun x => x a = false) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S, T,
        List.mem_cons, not_or]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨fun j hj => ?_, by simp⟩
        rw [Function.update_of_ne hj.1]
        exact hx j hj.2
      · rintro ⟨hz, hza⟩
        refine ⟨Function.update z a (y a), fun j hj => ?_, ?_⟩
        · by_cases hja : j = a
          · subst hja
            simp
          · rw [Function.update_of_ne hja]
            exact hz j ⟨hja, hj⟩
        · funext j
          by_cases hja : j = a
          · subst hja
            simp [hza]
          · simp [Function.update_of_ne hja]
    have hT1 :
        Finset.image (fun x => Function.update x a true) S =
          T.filter (fun x => x a = true) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S, T,
        List.mem_cons, not_or]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨fun j hj => ?_, by simp⟩
        rw [Function.update_of_ne hj.1]
        exact hx j hj.2
      · rintro ⟨hz, hza⟩
        refine ⟨Function.update z a (y a), fun j hj => ?_, ?_⟩
        · by_cases hja : j = a
          · subst hja
            simp
          · rw [Function.update_of_ne hja]
            exact hz j ⟨hja, hj⟩
        · funext j
          by_cases hja : j = a
          · subst hja
            simp [hza]
          · simp [Function.update_of_ne hja]
    have hinj : ∀ b : Bool, Set.InjOn (fun x : Fin n → Bool => Function.update x a b) ↑S := by
      intro b x₁ hx₁ x₂ hx₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hx₁ hx₂
      funext j
      by_cases hja : j = a
      · subst hja
        rw [hx₁ j hl.1, hx₂ j hl.1]
      · have := congrFun hEq j
        simpa [Function.update_of_ne hja] using this
    have hcard_upd : ∀ (x : Fin n → Bool) (b : Bool),
        ((a :: t).toFinset.filter fun i => y i && Function.update x a b i).card =
          (if y a && b then 1 else 0) + (t.toFinset.filter fun i => y i && x i).card := by
      intro x b
      have hmem : a ∉ t.toFinset := by simpa using hl.1
      have hfilter_t :
          (t.toFinset.filter fun i => y i && Function.update x a b i) =
            (t.toFinset.filter fun i => y i && x i) := by
        refine Finset.filter_congr ?_
        intro i hi
        have hia : i ≠ a := fun h => hmem (h ▸ hi)
        simp [Function.update_of_ne hia]
      rw [List.toFinset_cons, Finset.filter_insert]
      by_cases hab : y a && b
      · have hab' : (y a && Function.update x a b a) = true := by simpa using hab
        simp only [hab', hab, ↓reduceIte, hfilter_t,
          Finset.card_insert_of_notMem (fun h => hmem (Finset.mem_of_mem_filter a h))]
        omega
      · have hab' : (y a && Function.update x a b a) ≠ true := by simpa using hab
        simp only [eq_false hab', eq_false hab, ↓reduceIte, hfilter_t, zero_add]
    have hsplit :
        ∑ x ∈ S, (-1 : ℂ) ^ (t.toFinset.filter fun i => y i && x i).card *
            ((placedHadamard a).eval ψ).ofLp x =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((∑ x ∈ S, (-1 : ℂ) ^ (t.toFinset.filter fun i => y i && x i).card *
              ψ.ofLp (Function.update x a false)) +
           (∑ x ∈ S, (-1 : ℂ) ^ (t.toFinset.filter fun i => y i && x i).card *
              (if y a then (-1 : ℂ) else 1) * ψ.ofLp (Function.update x a true))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hxa : x a = y a := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hx
        exact hx a hl.1
      rw [eval_placedHadamard_apply, hxa]
      ring
    have hsum0 :
        ∑ x ∈ S, (-1 : ℂ) ^ (t.toFinset.filter fun i => y i && x i).card *
            ψ.ofLp (Function.update x a false) =
        ∑ z ∈ T.filter (fun z => z a = false),
          (-1 : ℂ) ^ ((a :: t).toFinset.filter fun i => y i && z i).card * ψ.ofLp z := by
      rw [← hT0, Finset.sum_image (hinj false)]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [hcard_upd x false]
      simp
    have hsum1 :
        ∑ x ∈ S, (-1 : ℂ) ^ (t.toFinset.filter fun i => y i && x i).card *
            (if y a then (-1 : ℂ) else 1) * ψ.ofLp (Function.update x a true) =
        ∑ z ∈ T.filter (fun z => z a = true),
          (-1 : ℂ) ^ ((a :: t).toFinset.filter fun i => y i && z i).card * ψ.ofLp z := by
      rw [← hT1, Finset.sum_image (hinj true)]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [hcard_upd x true]
      cases hya : y a <;> simp [pow_add]
    have hpart :
        (∑ z ∈ T.filter (fun z => z a = false),
          (-1 : ℂ) ^ ((a :: t).toFinset.filter fun i => y i && z i).card * ψ.ofLp z) +
        (∑ z ∈ T.filter (fun z => z a = true),
          (-1 : ℂ) ^ ((a :: t).toFinset.filter fun i => y i && z i).card * ψ.ofLp z) =
        ∑ z ∈ T,
          (-1 : ℂ) ^ ((a :: t).toFinset.filter fun i => y i && z i).card * ψ.ofLp z := by
      rw [← Finset.sum_union]
      · congr 1
        ext z
        simp only [Finset.mem_union, Finset.mem_filter]
        cases hz : z a <;> simp
      · rw [Finset.disjoint_filter]
        intro z _ h1 h2
        rw [h1] at h2
        exact Bool.noConfusion h2
    rw [hsplit, hsum0, hsum1, hpart, List.length_cons, pow_succ]
    ring

/-- Exact coordinate formula for the Walsh–Hadamard transform `H^{\otimes n}` on any `n`-qubit
state. -/
theorem eval_hadamardAll_apply {n : ℕ} (ψ : Qubits n) (y : Fin n → Bool) :
    ((hadamardAll n).eval ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
        ∑ x : Fin n → Bool, (-1 : ℂ) ^ binDot y x * ψ.ofLp x := by
  rw [hadamardAll, eval_hadamardList_apply _ (List.nodup_finRange n)]
  have hlen : (List.finRange n).length = n := List.length_finRange
  have hfilt :
      (Finset.univ.filter fun x : Fin n → Bool => ∀ j, j ∉ List.finRange n → x j = y j) =
        Finset.univ := by
    ext x
    simp [List.mem_finRange]
  have htoFinset : (List.finRange n).toFinset = Finset.univ := by
    ext i
    simp
  rw [hlen, hfilt, htoFinset]
  rfl

/-- Applying `H^{\otimes n}` twice is the identity on any `n`-qubit state. -/
theorem eval_hadamardAll_self {n : ℕ} (ψ : Qubits n) :
    (hadamardAll n).eval ((hadamardAll n).eval ψ) = ψ := by
  have h_inv : ∀ (l : List (Fin n)), l.Nodup →
      ∀ φ : Qubits n,
        Circuit.eval (l.map placedHadamard) (Circuit.eval (l.map placedHadamard) φ) = φ := by
    intro l hl
    induction l with
    | nil => intro φ; simp
    | cons a t ih =>
      intro φ
      rw [List.nodup_cons] at hl
      have hcomm : ∀ (b : Fin n) (m : List (Fin n)), b ∉ m →
          ∀ χ : Qubits n,
            (placedHadamard b).eval (Circuit.eval (m.map placedHadamard) χ) =
              Circuit.eval (m.map placedHadamard) ((placedHadamard b).eval χ) := by
        intro b m hm χ
        induction m generalizing χ with
        | nil => simp
        | cons c ms ihms =>
          rw [List.mem_cons, not_or] at hm
          simp only [List.map_cons, Circuit.eval_cons]
          rw [ihms hm.2]
          congr 1
          ext y
          rw [eval_placedHadamard_apply, eval_placedHadamard_apply,
            eval_placedHadamard_apply, eval_placedHadamard_apply,
            eval_placedHadamard_apply, eval_placedHadamard_apply]
          simp only [Function.update_of_ne hm.1, Function.update_of_ne (Ne.symm hm.1),
            Function.update_comm (Ne.symm hm.1)]
          ring
      simp only [List.map_cons, Circuit.eval_cons]
      rw [← hcomm a t hl.1, ih hl.2]
      have hsq : ((placedHadamard a).eval ((placedHadamard a).eval φ)) = φ := by
        rw [PlacedGate.eval, ← unitaryEquiv_mul, PlacedGate.matrix, ← map_mul,
          placedHadamard, Gate.hadamard_mul_self, map_one, unitaryEquiv_one]
      exact hsq
  exact h_inv (List.finRange n) (List.nodup_finRange n) ψ

/-- The uniform superposition state `|s⟩ = (1 / √(2^n)) ∑_{x ∈ {0,1}^n} |x⟩` on `n` qubits
(`main.tex:70`, `main.tex:160`). -/
noncomputable def uniformState (n : ℕ) : Qubits n :=
  WithLp.toLp 2 (fun _ : Fin n → Bool => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n)

/-- Coordinate evaluation of the uniform superposition state `uniformState n`. -/
theorem uniformState_apply {n : ℕ} (y : Fin n → Bool) :
    (uniformState n).ofLp y = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
  rfl

/-- Applying `H^{\otimes n}` to `|0^n⟩` produces the uniform superposition `|s⟩`. -/
theorem hadamardAll_run_zero (n : ℕ) :
    (hadamardAll n).run (fun _ => false) = uniformState n := by
  ext y
  rw [Circuit.run, eval_hadamardAll_apply, uniformState_apply]
  have hsum :
      ∑ x : Fin n → Bool, (-1 : ℂ) ^ binDot y x * (ket (fun _ : Fin n => false)).ofLp x = 1 := by
    simp [ket_apply, binDot]
  rw [hsum, mul_one]

/-- The uniform superposition `|s⟩` is a unit vector. -/
theorem norm_uniformState (n : ℕ) : ‖uniformState n‖ = 1 := by
  rw [← hadamardAll_run_zero]
  exact Circuit.norm_run (hadamardAll n) (fun _ => false)

/-- The `n`-qubit Grover diffuser circuit `H^{\otimes n} X^{\otimes n} C^{n-1}Z X^{\otimes n}
H^{\otimes n}` implementing `I - 2|s⟩⟨s| = -(2|s⟩⟨s| - I)` (`main.tex:170-209`). -/
noncomputable def groverDiffuserCircuit (n : ℕ) : Circuit n :=
  hadamardAll n ++ notAll n ++ [placedMultiCtrlZ n] ++ notAll n ++ hadamardAll n

/-- Stage-by-stage evaluation of `groverDiffuserCircuit n`. -/
theorem eval_groverDiffuserCircuit_stages (n : ℕ) (ψ : Qubits n) :
    (groverDiffuserCircuit n).eval ψ =
      (hadamardAll n).eval ((notAll n).eval
        ((placedMultiCtrlZ n).eval ((notAll n).eval ((hadamardAll n).eval ψ)))) := by
  simp only [groverDiffuserCircuit, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]

/-- The `n`-qubit reflection-about-the-mean operator `D_n = 2|s⟩⟨s| - I` on `Qubits n`
(`main.tex:181`, `main.tex:360-362`). -/
noncomputable def groverDiffuserOp (n : ℕ) (ψ : Qubits n) : Qubits n :=
  WithLp.toLp 2 (fun y : Fin n → Bool =>
    (2 / (2 ^ n : ℂ)) * (∑ x : Fin n → Bool, ψ.ofLp x) - ψ.ofLp y)

/-- Coordinate evaluation of the reflection-about-the-mean operator `groverDiffuserOp n`. -/
theorem groverDiffuserOp_apply {n : ℕ} (ψ : Qubits n) (y : Fin n → Bool) :
    (groverDiffuserOp n ψ).ofLp y =
      (2 / (2 ^ n : ℂ)) * (∑ x : Fin n → Bool, ψ.ofLp x) - ψ.ofLp y := by
  rfl

/-- The Grover diffuser circuit `H^{\otimes n} X^{\otimes n} C^{n-1}Z X^{\otimes n} H^{\otimes n}`
equals `-groverDiffuserOp n` (equal to `2|s⟩⟨s| - I` up to the global phase `-1`). -/
theorem eval_groverDiffuserCircuit (n : ℕ) (ψ : Qubits n) :
    (groverDiffuserCircuit n).eval ψ = -(groverDiffuserOp n ψ) := by
  set φ : Qubits n := (hadamardAll n).eval ψ
  have hstep1 :
      ((notAll n ++ [placedMultiCtrlZ n] ++ notAll n).eval φ) =
        φ - (2 * φ.ofLp (fun _ => false)) • ket (fun _ : Fin n => false) := by
    ext y
    simp only [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil, eval_notAll_apply,
      eval_placedMultiCtrlZ_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
    have hcomp : onesComplement (onesComplement y) = y := onesComplement_involutive n y
    rw [hcomp]
    by_cases hy : y = (fun _ => false)
    · subst hy
      have hall : ∀ i : Fin n, onesComplement (fun _ : Fin n => false) i = true := by
        intro i; simp [onesComplement]
      simp [hall]
      ring
    · have hnotall : ¬∀ i : Fin n, onesComplement y i = true := by
        intro hall
        apply hy
        funext i
        have hi := hall i
        rw [onesComplement_apply, Bool.not_eq_true'] at hi
        exact hi
      simp [hnotall, hy]
  have hphi0 : φ.ofLp (fun _ => false) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * ∑ x : Fin n → Bool, ψ.ofLp x := by
    simp only [φ, eval_hadamardAll_apply]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro x _
    simp [binDot]
  have hinv_sq :
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) =
        (2 ^ n : ℂ)⁻¹ := by
    rw [← mul_pow]
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [h2, inv_pow]
  have hfull :
      (groverDiffuserCircuit n).eval ψ =
        (hadamardAll n).eval ((notAll n ++ [placedMultiCtrlZ n] ++ notAll n).eval φ) := by
    simp [groverDiffuserCircuit, φ, Circuit.eval_append, List.append_assoc]
  rw [hfull, hstep1, map_sub, map_smul, eval_hadamardAll_self]
  change ψ - (2 * φ.ofLp (fun _ => false)) • (hadamardAll n).run (fun _ => false) =
    -(groverDiffuserOp n ψ)
  rw [hadamardAll_run_zero]
  ext y
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, uniformState_apply,
    groverDiffuserOp_apply, hphi0]
  have hmul :
      2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * ∑ x : Fin n → Bool, ψ.ofLp x) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n =
      2 / (2 ^ n : ℂ) * ∑ x : Fin n → Bool, ψ.ofLp x := by
    calc
      2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * ∑ x : Fin n → Bool, ψ.ofLp x) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n
        = 2 * (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n)) *
            ∑ x : Fin n → Bool, ψ.ofLp x := by ring
      _ = 2 * (2 ^ n : ℂ)⁻¹ * ∑ x : Fin n → Bool, ψ.ofLp x := by rw [hinv_sq]
      _ = 2 / (2 ^ n : ℂ) * ∑ x : Fin n → Bool, ψ.ofLp x := by rw [div_eq_mul_inv]
  rw [hmul]
  ring

/-- The reflection-about-the-mean operator `D_n = 2|s⟩⟨s| - I` preserves Euclidean norm. -/
theorem norm_groverDiffuserOp (n : ℕ) (ψ : Qubits n) :
    ‖groverDiffuserOp n ψ‖ = ‖ψ‖ := by
  have h : groverDiffuserOp n ψ = -((groverDiffuserCircuit n).eval ψ) := by
    rw [eval_groverDiffuserCircuit, neg_neg]
  rw [h, norm_neg, Circuit.norm_eval]

/-! ### Parallel circuit depth -/

/-- The finite set of qubit wire indices touched by a placed gate `g`. -/
def gateWires {n : ℕ} (g : PlacedGate n) : Finset (Fin n) :=
  Finset.univ.image g.wires

/-- Wires touched by a placed `NOT` gate. -/
theorem gateWires_placedNot {n : ℕ} (i : Fin n) : gateWires (placedNot i) = {i} := by
  ext w
  simp only [gateWires, placedNot, Finset.mem_image, Finset.mem_singleton]
  exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, Finset.mem_univ _, h.symm⟩⟩

/-- Wires touched by a placed Hadamard gate. -/
theorem gateWires_placedHadamard {n : ℕ} (i : Fin n) : gateWires (placedHadamard i) = {i} := by
  ext w
  simp only [gateWires, placedHadamard, Finset.mem_image, Finset.mem_singleton]
  exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, Finset.mem_univ _, h.symm⟩⟩

/-- Wires touched by a placed controlled-Z gate. -/
theorem gateWires_placedCtrlZ {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    gateWires (placedCtrlZ c t hct) = {c, t} := by
  ext w
  simp only [gateWires, placedCtrlZ, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
    Fin.exists_fin_two]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · left; exact h.symm
    · right; exact h.symm
  · rintro (rfl | rfl)
    · left; exact ⟨Finset.mem_univ _, rfl⟩
    · right; exact ⟨Finset.mem_univ _, rfl⟩

/-- A list of placed gates forms a single parallel layer if its gates act on pairwise disjoint
sets of qubit wires. -/
def IsParallelLayer {n : ℕ} (L : List (PlacedGate n)) : Prop :=
  L.Pairwise fun g₁ g₂ => Disjoint (gateWires g₁) (gateWires g₂)

/-- Characterization of `IsParallelLayer`. -/
theorem isParallelLayer_iff {n : ℕ} (L : List (PlacedGate n)) :
    IsParallelLayer L ↔ L.Pairwise fun g₁ g₂ => Disjoint (gateWires g₁) (gateWires g₂) := by
  rfl

/-- A quantum circuit `C` has parallel depth `d` if `C` can be partitioned into `d` sequential
parallel layers of pairwise wire-disjoint gates (`main.tex:411`). -/
def HasDepth {n : ℕ} (C : Circuit n) (d : ℕ) : Prop :=
  ∃ layers : List (List (PlacedGate n)),
    layers.length = d ∧ (∀ L ∈ layers, IsParallelLayer L) ∧ layers.flatten = C

/-- Characterization of `HasDepth`. -/
theorem hasDepth_iff {n : ℕ} (C : Circuit n) (d : ℕ) :
    HasDepth C d ↔
      ∃ layers : List (List (PlacedGate n)),
        layers.length = d ∧ (∀ L ∈ layers, IsParallelLayer L) ∧ layers.flatten = C := by
  rfl

/-- Every parallel layer touches any given wire at most once. -/
theorem count_wire_le_one_of_isParallelLayer {n : ℕ} {L : List (PlacedGate n)}
    (hL : IsParallelLayer L) (w : Fin n) :
    (L.filter fun g => decide (w ∈ gateWires g)).length ≤ 1 := by
  induction L with
  | nil => simp
  | cons g gs ih =>
    rw [IsParallelLayer, List.pairwise_cons] at hL
    by_cases hw : w ∈ gateWires g
    · have hnone : (gs.filter fun g' => decide (w ∈ gateWires g')).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro g' hg'
        simp only [decide_eq_true_eq]
        exact Finset.disjoint_left.mp (hL.1 g' hg') hw
      simp [hw, hnone]
    · simp only [List.filter_cons, decide_eq_true_eq, hw, ↓reduceIte]
      exact ih hL.2

/-- Wire-count lower bound on parallel circuit depth: if wire `w` is touched by `m` gates in `C`,
then any valid layered decomposition of `C` requires at least `m` layers. -/
theorem wire_gate_count_le_depth {n : ℕ} {C : Circuit n} {d : ℕ} (hd : HasDepth C d) (w : Fin n) :
    (C.filter fun g => decide (w ∈ gateWires g)).length ≤ d := by
  rcases hd with ⟨layers, rfl, hvalid, rfl⟩
  induction layers with
  | nil => simp
  | cons L Ls ih =>
    simp only [List.flatten_cons, List.filter_append, List.length_append, List.length_cons]
    have h1 := count_wire_le_one_of_isParallelLayer (hvalid L List.mem_cons_self) w
    have h2 := ih (fun L' hL' => hvalid L' (List.mem_cons_of_mem L hL'))
    omega

/-! ### Formal Definitions 1–5 from `arXiv:2209.11452` -/

/-- **Definition 1 (Unstructured Search Problem, `def:search_prob`, `main.tex:64-66`)**:
Given a boolean function `f : {0, 1}^n → {0, 1}`, a string `w ∈ {0, 1}^n` is a winner iff
`f w = true`. -/
def IsUnstructuredSearchWinner {n : ℕ} (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : Prop :=
  f w = true

/-- The oracle unitary operator `U_f : Qubits n ≃ₗᵢ[ℂ] Qubits n` satisfying
`U_f |q⟩ = (-1)^{f(q)} |q⟩` (`main.tex:70`). -/
noncomputable def phaseOracleOp {n : ℕ} (f : (Fin n → Bool) → Bool) : Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  (placedPhaseOracle f).eval

/-- `phaseOracleOp f` equals the evaluation of `placedPhaseOracle f`. -/
theorem phaseOracleOp_eq_eval {n : ℕ} (f : (Fin n → Bool) → Bool) (ψ : Qubits n) :
    phaseOracleOp f ψ = (placedPhaseOracle f).eval ψ := by
  rfl

/-- Coordinate action of the phase oracle operator `phaseOracleOp f`. -/
theorem phaseOracleOp_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (ψ : Qubits n)
    (y : Fin n → Bool) :
    (phaseOracleOp f ψ).ofLp y = (if f y then (-1 : ℂ) else 1) * ψ.ofLp y :=
  eval_placedPhaseOracle_apply f ψ y

/-- A basis state `w` is a top measurement outcome of `ψ` if no basis state has strictly larger
measurement probability (`main.tex:78`). -/
def IsTopMeasurement {n : ℕ} (ψ : Qubits n) (w : Fin n → Bool) : Prop :=
  ∀ y : Fin n → Bool, measureProb ψ {y} ≤ measureProb ψ {w}

/-- Characterization of `IsTopMeasurement`. -/
theorem isTopMeasurement_iff {n : ℕ} (ψ : Qubits n) (w : Fin n → Bool) :
    IsTopMeasurement ψ w ↔ ∀ y : Fin n → Bool, measureProb ψ {y} ≤ measureProb ψ {w} := by
  rfl

/-- A basis state `w` is the unique strict top measurement outcome of `ψ` if every other basis
state has strictly smaller measurement probability (`main.tex:78`). -/
def IsStrictTopMeasurement {n : ℕ} (ψ : Qubits n) (w : Fin n → Bool) : Prop :=
  ∀ y : Fin n → Bool, y ≠ w → measureProb ψ {y} < measureProb ψ {w}

/-- Characterization of `IsStrictTopMeasurement`. -/
theorem isStrictTopMeasurement_iff {n : ℕ} (ψ : Qubits n) (w : Fin n → Bool) :
    IsStrictTopMeasurement ψ w ↔
      ∀ y : Fin n → Bool, y ≠ w → measureProb ψ {y} < measureProb ψ {w} := by
  rfl

/-- **Definition 2 (String Detection Problem, `def:sdp`, `main.tex:77-80`)**:
A quantum circuit `C` on `n` qubits solves the single-winner String Detection Problem for winner
`w ∈ {0, 1}^n` if starting from `|0^n⟩`, `|w⟩` is the strict top measurement outcome of `C`. -/
def SolvesStringDetection {n : ℕ} (w : Fin n → Bool) (C : Circuit n) : Prop :=
  IsStrictTopMeasurement (C.run (fun _ => false)) w

/-- Characterization of `SolvesStringDetection`. -/
theorem solvesStringDetection_iff {n : ℕ} (w : Fin n → Bool) (C : Circuit n) :
    SolvesStringDetection w C ↔
      ∀ y : Fin n → Bool, y ≠ w →
        measureProb (C.run (fun _ => false)) {y} < measureProb (C.run (fun _ => false)) {w} := by
  rfl

/-- Multi-winner extension of Definition 2 (`main.tex:82`, `main.tex:127`):
a circuit `C` solves the multi-winner String Detection Problem for winner set `W` if every winner
in `W` has strictly larger measurement probability than every non-winner outside `W`. -/
def SolvesMultiStringDetection {n : ℕ} (W : Finset (Fin n → Bool)) (C : Circuit n) : Prop :=
  ∀ w ∈ W, ∀ y ∉ W, measureProb (C.run (fun _ => false)) {y} <
    measureProb (C.run (fun _ => false)) {w}

/-- Characterization of `SolvesMultiStringDetection`. -/
theorem solvesMultiStringDetection_iff {n : ℕ} (W : Finset (Fin n → Bool)) (C : Circuit n) :
    SolvesMultiStringDetection W C ↔
      ∀ w ∈ W, ∀ y ∉ W, measureProb (C.run (fun _ => false)) {y} <
        measureProb (C.run (fun _ => false)) {w} := by
  rfl

/-- Encoding of a 2-bit binary vector `v ∈ {0, 1}^2` as a single-qubit state `|v⟩ ∈ Qubits 1`
(`main.tex:89-99`): `(1, 0) ↦ |0⟩`, `(0, 1) ↦ |1⟩`, `(1, 1) ↦ |+⟩ = (|0⟩ + |1⟩)/√2`, and
`(0, 0) ↦ 0`. -/
noncomputable def encodeTwoBitQubit (v : Fin 2 → Bool) : Qubits 1 :=
  let w : ℝ := (if v 0 then 1 else 0) + (if v 1 then 1 else 0)
  WithLp.toLp 2 (fun b : Fin 1 → Bool =>
    ((Real.sqrt w)⁻¹ : ℝ) * (if (if b 0 then v 1 else v 0) then (1 : ℂ) else 0))

/-- Coordinate evaluation of `encodeTwoBitQubit v`. -/
theorem encodeTwoBitQubit_apply (v : Fin 2 → Bool) (b : Fin 1 → Bool) :
    (encodeTwoBitQubit v).ofLp b =
      ((Real.sqrt ((if v 0 then 1 else 0) + (if v 1 then 1 else 0)))⁻¹ : ℝ) *
        (if (if b 0 then v 1 else v 0) then (1 : ℂ) else 0) := by
  rfl

/-- For any nonzero binary vector `v ∈ {0, 1}^2`, `encodeTwoBitQubit v` is a unit qubit state. -/
theorem norm_encodeTwoBitQubit {v : Fin 2 → Bool} (hv : v ≠ fun _ => false) :
    ‖encodeTwoBitQubit v‖ = 1 := by
  have hcases : (v 0 = true ∧ v 1 = false) ∨ (v 0 = false ∧ v 1 = true) ∨
      (v 0 = true ∧ v 1 = true) := by
    cases h0 : v 0 <;> cases h1 : v 1
    · exfalso
      apply hv
      funext i
      fin_cases i <;> assumption
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have huniv :
      (Finset.univ : Finset (Fin 1 → Bool)) =
        {fun _ => false, fun _ => true} := by
    ext b
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hb : b 0
    · left; funext i; fin_cases i; exact hb
    · right; funext i; fin_cases i; exact hb
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
    intro h; exact Bool.noConfusion (congrFun h 0)
  have hsq : ‖encodeTwoBitQubit v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, huniv, Finset.sum_pair hne]
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp [encodeTwoBitQubit, h0, h1]
    · simp [encodeTwoBitQubit, h0, h1]
    · simp only [encodeTwoBitQubit, h0, h1, ↓reduceIte, mul_one, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 + 1)]
      norm_num
  nlinarith [norm_nonneg (encodeTwoBitQubit v)]

/-- Two nonzero binary vectors in `{0, 1}^2` are orthogonal as binary vectors iff their encoded
qubit states are orthogonal in `Qubits 1` (`main.tex:89-91`). -/
theorem inner_encodeTwoBitQubit_eq_zero_iff {u v : Fin 2 → Bool}
    (hu : u ≠ fun _ => false) (hv : v ≠ fun _ => false) :
    ⟪encodeTwoBitQubit u, encodeTwoBitQubit v⟫_ℂ = 0 ↔ AreOrthogonalBinVec u v := by
  have huniv :
      (Finset.univ : Finset (Fin 1 → Bool)) =
        {fun _ => false, fun _ => true} := by
    ext b
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hb : b 0
    · left; funext i; fin_cases i; exact hb
    · right; funext i; fin_cases i; exact hb
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
    intro h; exact Bool.noConfusion (congrFun h 0)
  rw [PiLp.inner_apply, huniv, Finset.sum_pair hne, areOrthogonalBinVec_iff]
  have hcu : (u 0 = true ∧ u 1 = false) ∨ (u 0 = false ∧ u 1 = true) ∨
      (u 0 = true ∧ u 1 = true) := by
    cases h0 : u 0 <;> cases h1 : u 1
    · exfalso; apply hu; funext i; fin_cases i <;> assumption
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hcv : (v 0 = true ∧ v 1 = false) ∨ (v 0 = false ∧ v 1 = true) ∨
      (v 0 = true ∧ v 1 = true) := by
    cases h0 : v 0 <;> cases h1 : v 1
    · exfalso; apply hv; funext i; fin_cases i <;> assumption
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  rcases hcu with ⟨hu0, hu1⟩ | ⟨hu0, hu1⟩ | ⟨hu0, hu1⟩ <;>
    rcases hcv with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩ <;>
    simp [encodeTwoBitQubit, hu0, hu1, hv0, hv1, Fin.forall_fin_two]

/-- **Definition 3 (Basic Orthogonal Vector Problem, `def:ovp_1`, `main.tex:89-91`)**:
Given a binary reference vector `v_r ∈ {0, 1}^2` and two testing vectors `v_1, v_2 ∈ {0, 1}^2`,
index `i ∈ {0, 1}` solves the Basic Orthogonal Vector Problem iff `⟨v_r, v_{i+1}⟩ = 0`. -/
def IsBasicOVPSolution (vr v1 v2 : Fin 2 → Bool) (i : Fin 2) : Prop :=
  AreOrthogonalBinVec vr (if i = 0 then v1 else v2)

/-- **Definition 4 (Modified GSA, `modified_gsa`, `main.tex:350-365`)**:
One iteration of the Biron et al. Modified GSA update on `n` qubits (`N = 2^n`) with marked set
`W`:
* for `i ∈ W`: `k_i(t+1) = (2/N) (∑_{j ∉ W} l_j(t) - ∑_{i' ∈ W} k_{i'}(t)) + k_i(t)`,
* for `j ∉ W`: `l_j(t+1) = (2/N) (∑_{j' ∉ W} l_{j'}(t) - ∑_{i ∈ W} k_i(t)) - l_j(t)`. -/
noncomputable def modifiedGSAStep {n : ℕ} (W : Finset (Fin n → Bool)) (ψ : Qubits n) : Qubits n :=
  let diffSum : ℂ := (∑ j ∈ Wᶜ, ψ.ofLp j) - (∑ i ∈ W, ψ.ofLp i)
  let twoMean : ℂ := (2 / (2 ^ n : ℂ)) * diffSum
  WithLp.toLp 2 (fun x => if x ∈ W then twoMean + ψ.ofLp x else twoMean - ψ.ofLp x)

/-- Marked-state recurrence of Modified GSA (`main.tex:360`). -/
theorem modifiedGSAStep_apply_mem {n : ℕ} {W : Finset (Fin n → Bool)} {ψ : Qubits n}
    {i : Fin n → Bool} (hi : i ∈ W) :
    (modifiedGSAStep W ψ).ofLp i =
      (2 / (2 ^ n : ℂ)) * ((∑ j ∈ Wᶜ, ψ.ofLp j) - (∑ i' ∈ W, ψ.ofLp i')) + ψ.ofLp i := by
  simp [modifiedGSAStep, hi]

/-- Unmarked-state recurrence of Modified GSA (`main.tex:362`). -/
theorem modifiedGSAStep_apply_notMem {n : ℕ} {W : Finset (Fin n → Bool)} {ψ : Qubits n}
    {j : Fin n → Bool} (hj : j ∉ W) :
    (modifiedGSAStep W ψ).ofLp j =
      (2 / (2 ^ n : ℂ)) * ((∑ j' ∈ Wᶜ, ψ.ofLp j') - (∑ i ∈ W, ψ.ofLp i)) - ψ.ofLp j := by
  simp [modifiedGSAStep, hj]

/-- `T` iterations of Modified GSA (`modified_gsa`, `main.tex:350-365`) starting from an arbitrary
initial state `ψ₀ : Qubits n`. -/
noncomputable def modifiedGSA {n : ℕ} (W : Finset (Fin n → Bool)) (ψ₀ : Qubits n) (t : ℕ) :
    Qubits n :=
  (modifiedGSAStep W)^[t] ψ₀

/-- Base case `t = 0` of Modified GSA. -/
theorem modifiedGSA_zero {n : ℕ} (W : Finset (Fin n → Bool)) (ψ₀ : Qubits n) :
    modifiedGSA W ψ₀ 0 = ψ₀ := by
  rfl

/-- Successor step of Modified GSA. -/
theorem modifiedGSA_succ {n : ℕ} (W : Finset (Fin n → Bool)) (ψ₀ : Qubits n) (t : ℕ) :
    modifiedGSA W ψ₀ (t + 1) = modifiedGSAStep W (modifiedGSA W ψ₀ t) :=
  Function.iterate_succ_apply' (modifiedGSAStep W) t ψ₀

/-- One step of Modified GSA equals the Grover diffuser `2|s⟩⟨s| - I` composed with the marked-set
phase oracle `U_W`. -/
theorem modifiedGSAStep_eq_diffuser_oracle {n : ℕ} (W : Finset (Fin n → Bool)) (ψ : Qubits n) :
    modifiedGSAStep W ψ = groverDiffuserOp n (phaseOracleOp (fun x => decide (x ∈ W)) ψ) := by
  ext y
  have hsum :
      ∑ x : Fin n → Bool, (phaseOracleOp (fun z => decide (z ∈ W)) ψ).ofLp x =
        (∑ j ∈ Wᶜ, ψ.ofLp j) - (∑ i ∈ W, ψ.ofLp i) := by
    rw [← Finset.sum_compl_add_sum W]
    have hcompl :
        ∑ j ∈ Wᶜ, (phaseOracleOp (fun z => decide (z ∈ W)) ψ).ofLp j = ∑ j ∈ Wᶜ, ψ.ofLp j := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [phaseOracleOp_apply]
      have hj' : j ∉ W := Finset.mem_compl.mp hj
      simp [hj']
    have hmem :
        ∑ i ∈ W, (phaseOracleOp (fun z => decide (z ∈ W)) ψ).ofLp i = -(∑ i ∈ W, ψ.ofLp i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [phaseOracleOp_apply]
      simp [hi]
    rw [hcompl, hmem, sub_eq_add_neg]
  rw [groverDiffuserOp_apply, hsum, phaseOracleOp_apply]
  by_cases hy : y ∈ W
  · rw [modifiedGSAStep_apply_mem hy]
    simp [hy, sub_eq_add_neg]
  · rw [modifiedGSAStep_apply_notMem hy]
    simp [hy]

/-- Modified GSA preserves the Euclidean norm of the state at every iteration `t`. -/
theorem norm_modifiedGSA {n : ℕ} (W : Finset (Fin n → Bool)) (ψ₀ : Qubits n) (t : ℕ) :
    ‖modifiedGSA W ψ₀ t‖ = ‖ψ₀‖ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [modifiedGSA_succ, modifiedGSAStep_eq_diffuser_oracle, norm_groverDiffuserOp,
      LinearIsometryEquiv.norm_map, ih]

/-- Splitting a `2 * n`-qubit basis string into its `n` reference bits (indices `0..n-1`). -/
def referenceBits {n : ℕ} (y : Fin (2 * n) → Bool) : Fin n → Bool :=
  fun i => y ⟨i.1, by omega⟩

/-- Coordinate evaluation of `referenceBits`. -/
theorem referenceBits_apply {n : ℕ} (y : Fin (2 * n) → Bool) (i : Fin n) :
    referenceBits y i = y ⟨i.1, by omega⟩ := by
  rfl

/-- Splitting a `2 * n`-qubit basis string into its `n` testing bits (indices `n..2*n-1`). -/
def testingBits {n : ℕ} (y : Fin (2 * n) → Bool) : Fin n → Bool :=
  fun i => y ⟨n + i.1, by omega⟩

/-- Coordinate evaluation of `testingBits`. -/
theorem testingBits_apply {n : ℕ} (y : Fin (2 * n) → Bool) (i : Fin n) :
    testingBits y i = y ⟨n + i.1, by omega⟩ := by
  rfl

/-- Concatenating `n` reference bits `r` and `n` testing bits `t` into a `2 * n`-qubit basis
string. -/
def refTestConcat {n : ℕ} (r t : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun j => if h : j.1 < n then r ⟨j.1, h⟩ else t ⟨j.1 - n, by omega⟩

/-- Coordinate evaluation of `refTestConcat` on a reference wire (`j < n`). -/
theorem refTestConcat_apply_lt {n : ℕ} (r t : Fin n → Bool) (j : Fin (2 * n)) (hj : j.1 < n) :
    refTestConcat r t j = r ⟨j.1, hj⟩ := by
  simp [refTestConcat, hj]

/-- Coordinate evaluation of `refTestConcat` on a testing wire (`n ≤ j`). -/
theorem refTestConcat_apply_ge {n : ℕ} (r t : Fin n → Bool) (j : Fin (2 * n)) (hj : ¬j.1 < n) :
    refTestConcat r t j = t ⟨j.1 - n, by omega⟩ := by
  simp [refTestConcat, hj]

/-- Extracting reference bits from `refTestConcat r t` recovers `r`. -/
theorem referenceBits_refTestConcat {n : ℕ} (r t : Fin n → Bool) :
    referenceBits (refTestConcat r t) = r := by
  funext i
  simp [referenceBits, refTestConcat, i.2]

/-- Extracting testing bits from `refTestConcat r t` recovers `t`. -/
theorem testingBits_refTestConcat {n : ℕ} (r t : Fin n → Bool) :
    testingBits (refTestConcat r t) = t := by
  funext i
  simp [testingBits, refTestConcat]

/-- Re-concatenating `referenceBits y` and `testingBits y` recovers `y`. -/
theorem refTestConcat_referenceBits_testingBits {n : ℕ} (y : Fin (2 * n) → Bool) :
    refTestConcat (referenceBits y) (testingBits y) = y := by
  funext j
  by_cases hj : j.1 < n
  · simp [refTestConcat, referenceBits, hj]
  · simp only [refTestConcat, testingBits, hj, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp only
    omega

/-- **Definition 5 (Quantum One's Complement, `def:one_comp`, `main.tex:380-382`)**:
A `2 * n`-qubit quantum circuit `C` solves the Quantum One's Complement problem if, for every
`n`-bit binary vector `v ∈ {0, 1}^n` initialized on the `n` reference qubits (with the `n`
testing qubits starting in `|0^n⟩` and placed into uniform superposition by the circuit),
measuring the `n` testing qubits yields `onesComplement v` with probability `1`. -/
def SolvesQuantumOnesComplement (n : ℕ) (C : Circuit (2 * n)) : Prop :=
  ∀ v : Fin n → Bool,
    measureProb (C.run (refTestConcat v (fun _ => false)))
      (Finset.univ.filter fun y => testingBits y = onesComplement v) = 1

/-- Characterization of `SolvesQuantumOnesComplement`. -/
theorem solvesQuantumOnesComplement_iff (n : ℕ) (C : Circuit (2 * n)) :
    SolvesQuantumOnesComplement n C ↔
      ∀ v : Fin n → Bool,
        measureProb (C.run (refTestConcat v (fun _ => false)))
          (Finset.univ.filter fun y => testingBits y = onesComplement v) = 1 := by
  rfl

end Papers.arxiv_2209_11452
