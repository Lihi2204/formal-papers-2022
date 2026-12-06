module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Wang, Ziyang Lu, Zhaojun Lan, Gennian
   Ge, Yiwei Zhang, "Coding schemes for locally balanced constraints", arXiv:2201.12238 (v1),
   https://arxiv.org/abs/2201.12238. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.LocallyBalanced

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Six-State Transducer Coding Scheme for Strongly Locally Balanced Constraints

This module formalizes the rate-`2/3` six-state transducer coding scheme for binary strongly
`(4, 1)`-locally balanced constraints from Wang, Lu, Lan, Ge, and Zhang (`arXiv:2201.12238v1`)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_12238.TransducerState`, `Papers.arxiv_2201_12238.stateHeight`,
  `Papers.arxiv_2201_12238.transducerEndBit`, `Papers.arxiv_2201_12238.transducerStep`:
  the six-state running-digital-sum (RDS) transducer over states
  `{-1, 0^+, 0^-, 1^+, 1^-, 2}` mapping `2`-bit input blocks to `3`-bit output blocks while
  maintaining the RDS trajectory inside `[-1, 2]`.
- `Papers.arxiv_2201_12238.transducerStep_outDegree_four`,
  `Papers.arxiv_2201_12238.transducerStep_incoming_injective`,
  `Papers.arxiv_2201_12238.transducerStep_rds_mem_Icc`,
  `Papers.arxiv_2201_12238.transducer_endState_unique`:
  out-degree `4` injectivity of outgoing transitions, unique incoming-label decodability,
  `[-1, 2]` RDS invariance per step, and unique terminal-state recovery from `(s_{3k}, y_{3k})`.
- `Papers.arxiv_2201_12238.modifiedDyckEncode`,
  `Papers.arxiv_2201_12238.modifiedDyckDecode`,
  `Papers.arxiv_2201_12238.modifiedDyckDecode_modifiedDyckEncode`:
  the sequential encoder `Σ^{2k} → Σ^{3k+1}` and backward table-based decoder
  `Σ^{3k+1} → Σ^{2k}` with exact left-inverse correctness.
- `Papers.arxiv_2201_12238.rdsSeq_modifiedDyckEncode_mem_Icc`,
  `Papers.arxiv_2201_12238.rdsDiscrepancy_modifiedDyckEncode_le`,
  `Papers.arxiv_2201_12238.modifiedDyckEncode_mem_stronglyLocallyBalancedWords`,
  `Papers.arxiv_2201_12238.modifiedDyckRate_tendsto`:
  `[-1, 2]` RDS confinement, discrepancy bound `dis(y) ≤ 3`, membership in
  `Σ^{3k+1}(≥ 4, 1)`, and asymptotic rate `2k / (3k + 1) → 2 / 3`.

## Source correspondence

Corresponds to the second half of the strongly locally balanced coding section in
`Coding-for-locally-balanced-ISIT.tex`:
- Six-state transition diagram and transition table: `TransducerState`, `stateHeight`,
  `transducerEndBit`, `transducerStep`, `transducerPrevStep`.
- Sequential transducer encoder, backward decoder, worked example, and main theorem:
  `modifiedDyckEncode`, `modifiedDyckDecode`, `modifiedDyckDecode_modifiedDyckEncode`,
  `rdsDiscrepancy_modifiedDyckEncode_le`, `modifiedDyckEncode_mem_stronglyLocallyBalancedWords`,
  `modifiedDyckRate_tendsto`, `modifiedDyckEncode_example`, `modifiedDyckDecode_example`.
- Structural out-degree `4` and incoming-label injectivity properties:
  `transducerStep_outDegree_four`, `transducerStep_incoming_injective`.

## Formalization Notes

When appending the final parity bit `1` (at states `-1, 0^+, 1^+`) or `0` (at states
`0^-, 1^-, 2`) after the `3k`-bit transducer output, the source prose states that this guarantees
`s_{3k+1} ∈ [-2, 1]`. In fact, the transducer maintains `s_i ∈ [-1, 2]` for all `0 ≤ i ≤ 3k`,
and when ending in state `1^+` (height `1`, e.g., on `k = 1` with input `00`), appending `1`
yields `s_{3k+1} = 2 ∈ [-1, 2] \ [-2, 1]`. The true invariant interval throughout is `[-1, 2]`,
which preserves `dis(y) ≤ 3` and strong `(4, 1)`-local balance.
-/

public section

namespace Papers.arxiv_2201_12238

section SixStateTransducer

/-- The six states `-1, 0^+, 0^-, 1^+, 1^-, 2` of the running-digital-sum transducer. -/
inductive TransducerState : Type
  | negOne
  | zeroPlus
  | zeroMinus
  | onePlus
  | oneMinus
  | two
  deriving DecidableEq, Repr

instance : Fintype TransducerState where
  elems := {.negOne, .zeroPlus, .zeroMinus, .onePlus, .oneMinus, .two}
  complete q := by cases q <;> decide

private lemma fin2_zmod2_eq (b : Fin 2 → ZMod 2) :
    b = ![0, 0] ∨ b = ![0, 1] ∨ b = ![1, 0] ∨ b = ![1, 1] := by
  rcases Coding.zmod_two_eq_zero_or_one (b 0) with h0 | h0 <;>
    rcases Coding.zmod_two_eq_zero_or_one (b 1) with h1 | h1
  · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1])
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1]))
  · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1])))
  · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1])))

/-- Running digital sum height associated with each state of the six-state transducer. -/
def stateHeight : TransducerState → ℤ
  | .negOne => -1
  | .zeroPlus => 0
  | .zeroMinus => 0
  | .onePlus => 1
  | .oneMinus => 1
  | .two => 2

@[simp]
lemma stateHeight_negOne : stateHeight .negOne = -1 := by rfl

@[simp]
lemma stateHeight_zeroPlus : stateHeight .zeroPlus = 0 := by rfl

@[simp]
lemma stateHeight_zeroMinus : stateHeight .zeroMinus = 0 := by rfl

@[simp]
lemma stateHeight_onePlus : stateHeight .onePlus = 1 := by rfl

@[simp]
lemma stateHeight_oneMinus : stateHeight .oneMinus = 1 := by rfl

@[simp]
lemma stateHeight_two : stateHeight .two = 2 := by rfl

/-- Final parity bit appended after `3k` output bits according to the ending state:
`1` for `-1, 0^+, 1^+` and `0` for `0^-, 1^-, 2`. -/
def transducerEndBit : TransducerState → ZMod 2
  | .negOne => 1
  | .zeroPlus => 1
  | .zeroMinus => 0
  | .onePlus => 1
  | .oneMinus => 0
  | .two => 0

@[simp]
lemma transducerEndBit_negOne : transducerEndBit .negOne = 1 := by rfl

@[simp]
lemma transducerEndBit_zeroPlus : transducerEndBit .zeroPlus = 1 := by rfl

@[simp]
lemma transducerEndBit_zeroMinus : transducerEndBit .zeroMinus = 0 := by rfl

@[simp]
lemma transducerEndBit_onePlus : transducerEndBit .onePlus = 1 := by rfl

@[simp]
lemma transducerEndBit_oneMinus : transducerEndBit .oneMinus = 0 := by rfl

@[simp]
lemma transducerEndBit_two : transducerEndBit .two = 0 := by rfl

/-- Transition function of the six-state transducer, mapping `(q, b) : TransducerState ×
(Fin 2 → ZMod 2)` to `(nextState, label) : TransducerState × (Fin 3 → ZMod 2)`. -/
def transducerStep (q : TransducerState) (b : Fin 2 → ZMod 2) :
    TransducerState × (Fin 3 → ZMod 2) :=
  if b 0 = 0 then
    if b 1 = 0 then
      match q with
      | .negOne => (.zeroPlus, ![1, 1, 0])
      | .zeroPlus => (.onePlus, ![1, 0, 1])
      | .zeroMinus => (.oneMinus, ![1, 0, 1])
      | .onePlus => (.zeroPlus, ![0, 1, 0])
      | .oneMinus => (.zeroMinus, ![0, 1, 0])
      | .two => (.negOne, ![0, 0, 0])
    else
      match q with
      | .negOne => (.zeroMinus, ![1, 1, 0])
      | .zeroPlus => (.onePlus, ![1, 1, 0])
      | .zeroMinus => (.oneMinus, ![1, 1, 0])
      | .onePlus => (.zeroPlus, ![0, 0, 1])
      | .oneMinus => (.zeroMinus, ![0, 0, 1])
      | .two => (.onePlus, ![0, 1, 0])
  else
    if b 1 = 0 then
      match q with
      | .negOne => (.zeroMinus, ![1, 0, 1])
      | .zeroPlus => (.onePlus, ![0, 1, 1])
      | .zeroMinus => (.oneMinus, ![0, 1, 1])
      | .onePlus => (.zeroPlus, ![1, 0, 0])
      | .oneMinus => (.zeroMinus, ![1, 0, 0])
      | .two => (.onePlus, ![0, 0, 1])
    else
      match q with
      | .negOne => (.two, ![1, 1, 1])
      | .zeroPlus => (.negOne, ![1, 0, 0])
      | .zeroMinus => (.negOne, ![0, 1, 0])
      | .onePlus => (.two, ![0, 1, 1])
      | .oneMinus => (.two, ![1, 0, 1])
      | .two => (.oneMinus, ![0, 0, 1])

/-- Backward lookup table inverting `transducerStep`: given target state `q'` and `3`-bit
incoming edge label `w`, returns the unique `(predecessorState, inputBits)`. -/
def transducerPrevStep (q' : TransducerState) (w : Fin 3 → ZMod 2) :
    TransducerState × (Fin 2 → ZMod 2) :=
  match q' with
  | .negOne =>
      if w 0 = 1 then (.zeroPlus, ![1, 1])
      else if w 1 = 1 then (.zeroMinus, ![1, 1])
      else (.two, ![0, 0])
  | .zeroPlus =>
      if w 0 = 1 ∧ w 1 = 1 then (.negOne, ![0, 0])
      else if w 1 = 1 then (.onePlus, ![0, 0])
      else if w 2 = 1 then (.onePlus, ![0, 1])
      else (.onePlus, ![1, 0])
  | .zeroMinus =>
      if w 0 = 1 ∧ w 1 = 1 then (.negOne, ![0, 1])
      else if w 0 = 1 ∧ w 2 = 1 then (.negOne, ![1, 0])
      else if w 1 = 1 then (.oneMinus, ![0, 0])
      else if w 2 = 1 then (.oneMinus, ![0, 1])
      else (.oneMinus, ![1, 0])
  | .onePlus =>
      if w 0 = 1 ∧ w 2 = 1 then (.zeroPlus, ![0, 0])
      else if w 0 = 1 then (.zeroPlus, ![0, 1])
      else if w 1 = 1 ∧ w 2 = 1 then (.zeroPlus, ![1, 0])
      else if w 1 = 1 then (.two, ![0, 1])
      else (.two, ![1, 0])
  | .oneMinus =>
      if w 0 = 1 ∧ w 2 = 1 then (.zeroMinus, ![0, 0])
      else if w 0 = 1 then (.zeroMinus, ![0, 1])
      else if w 1 = 1 then (.zeroMinus, ![1, 0])
      else (.two, ![1, 1])
  | .two =>
      if w 0 = 1 ∧ w 1 = 1 then (.negOne, ![1, 1])
      else if w 0 = 1 then (.oneMinus, ![1, 1])
      else (.onePlus, ![1, 1])

@[simp]
lemma transducerPrevStep_transducerStep (q : TransducerState) (b : Fin 2 → ZMod 2) :
    transducerPrevStep (transducerStep q b).1 (transducerStep q b).2 = (q, b) := by
  rcases fin2_zmod2_eq b with rfl | rfl | rfl | rfl <;> cases q <;> decide

/-- Incoming arrows into each target state have distinct labels, so `(nextState, label)`
uniquely determines both the predecessor state and the `2`-bit input block. -/
theorem transducerStep_incoming_injective {q₁ q₂ : TransducerState}
    {b₁ b₂ : Fin 2 → ZMod 2} (h : transducerStep q₁ b₁ = transducerStep q₂ b₂) :
    q₁ = q₂ ∧ b₁ = b₂ := by
  have h1 := congr_arg (fun p ↦ transducerPrevStep p.1 p.2) h
  rw [transducerPrevStep_transducerStep, transducerPrevStep_transducerStep] at h1
  exact Prod.mk.inj h1

/-- Every state has out-degree `4` in the labeled transition multigraph: the map sending each
`2`-bit input block to the outgoing transition `(nextState, label)` is injective. -/
theorem transducerStep_outDegree_four (q : TransducerState) :
    Function.Injective (transducerStep q) :=
  fun _ _ h ↦ (transducerStep_incoming_injective h).2

/-- For the four middle states `0^+, 0^-, 1^+, 1^-`, the `3`-bit output labels on the four
outgoing arrows are already pairwise distinct. (On states `-1` and `2`, two outgoing arrows
share label `110` or `001` and are distinguished by their target states `0^+`/`0^-` and
`1^+`/`1^-`.) -/
theorem transducerStep_label_injective_middle {q : TransducerState}
    (hq : q = .zeroPlus ∨ q = .zeroMinus ∨ q = .onePlus ∨ q = .oneMinus) :
    Function.Injective (fun b ↦ (transducerStep q b).2) := by
  intro b₁ b₂ h
  rcases fin2_zmod2_eq b₁ with rfl | rfl | rfl | rfl <;>
    rcases fin2_zmod2_eq b₂ with rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl <;>
    first | rfl | (exfalso; revert h; decide)

/-- Every `3`-bit transition keeps the running digital sum within `[-1, 2]` at every step and
updates the running digital sum to the target state's height. -/
theorem transducerStep_rds_mem_Icc (q : TransducerState) (b : Fin 2 → ZMod 2) (r : Fin 4) :
    -1 ≤ stateHeight q + Coding.rdsSeq (transducerStep q b).2 r ∧
      stateHeight q + Coding.rdsSeq (transducerStep q b).2 r ≤ 2 ∧
      stateHeight q + Coding.rdsPrefixSum (transducerStep q b).2 3 =
        stateHeight (transducerStep q b).1 := by
  rcases fin2_zmod2_eq b with rfl | rfl | rfl | rfl <;>
    cases q <;> fin_cases r <;> decide

/-- Recovers the unique terminal transducer state from `(s_{3k}, y_{3k})`. -/
def endStateOfHeightAndBit (s : ℤ) (b : ZMod 2) : TransducerState :=
  if s = -1 ∧ b = 1 then .negOne
  else if s = 0 ∧ b = 1 then .zeroPlus
  else if s = 0 ∧ b = 0 then .zeroMinus
  else if s = 1 ∧ b = 1 then .onePlus
  else if s = 1 ∧ b = 0 then .oneMinus
  else if s = 2 ∧ b = 0 then .two
  else .zeroPlus

@[simp]
lemma endStateOfHeightAndBit_stateHeight_transducerEndBit (q : TransducerState) :
    endStateOfHeightAndBit (stateHeight q) (transducerEndBit q) = q := by
  cases q <;> decide

/-- The terminal state `q` is uniquely determined by `(stateHeight q, transducerEndBit q)`. -/
theorem transducer_endState_unique {q₁ q₂ : TransducerState}
    (hh : stateHeight q₁ = stateHeight q₂)
    (hb : transducerEndBit q₁ = transducerEndBit q₂) :
    q₁ = q₂ := by
  have h1 := congr_arg₂ endStateOfHeightAndBit hh hb
  simpa using h1

/-- Appending the terminal bit at any state keeps the final running digital sum in `[-1, 2]`. -/
theorem transducer_endState_rds_mem_Icc (q : TransducerState) :
    -1 ≤ stateHeight q + (if transducerEndBit q = 1 then (1 : ℤ) else -1) ∧
      stateHeight q + (if transducerEndBit q = 1 then (1 : ℤ) else -1) ≤ 2 := by
  cases q <;> decide

/-- At state `1^+`, appending the terminal bit `1` yields final running digital sum `2`,
exhibiting that the true invariant interval is `[-1, 2]` rather than `[-2, 1]`. -/
theorem transducer_endState_onePlus_eq_two :
    stateHeight TransducerState.onePlus +
        (if transducerEndBit TransducerState.onePlus = 1 then (1 : ℤ) else -1) = 2 ∧
      ¬ (stateHeight TransducerState.onePlus +
        (if transducerEndBit TransducerState.onePlus = 1 then (1 : ℤ) else -1) ≤ 1) := by
  decide

end SixStateTransducer

section EncoderAndDecoder

/-- Sequential `k`-step run of the transducer starting from `0^+`, returning the terminal state
and the `3k`-bit encoded body. -/
def transducerEncodeBody :
    ∀ k : ℕ, (Fin (2 * k) → ZMod 2) → TransducerState × (Fin (3 * k) → ZMod 2)
  | 0, _ => (.zeroPlus, fun i ↦ Fin.elim0 i)
  | k + 1, x =>
      let prev := transducerEncodeBody k (fun i ↦ x (Fin.castAdd 2 i))
      let step := transducerStep prev.1 (fun j ↦ x (Fin.natAdd (2 * k) j))
      (step.1, Fin.append prev.2 step.2)

private lemma transducerEncodeBody_fst_succ (k : ℕ) (x : Fin (2 * (k + 1)) → ZMod 2) :
    (transducerEncodeBody (k + 1) x).1 =
      (transducerStep (transducerEncodeBody k fun i ↦ x (Fin.castAdd 2 i)).1
        (fun j ↦ x (Fin.natAdd (2 * k) j))).1 :=
  rfl

private lemma rdsPrefixSum_transducerEncodeBody_succ (k : ℕ)
    (x : Fin (2 * (k + 1)) → ZMod 2) (m : ℕ) :
    Coding.rdsPrefixSum (transducerEncodeBody (k + 1) x).2 m =
      Coding.rdsPrefixSum
        (Fin.append (transducerEncodeBody k fun i ↦ x (Fin.castAdd 2 i)).2
          (transducerStep (transducerEncodeBody k fun i ↦ x (Fin.castAdd 2 i)).1
            (fun j ↦ x (Fin.natAdd (2 * k) j))).2) m := by
  rfl

/-- Six-state transducer encoder mapping a `2k`-bit binary message to a `(3k + 1)`-bit
strongly `(4, 1)`-locally balanced codeword. -/
def modifiedDyckEncode (k : ℕ) (x : Fin (2 * k) → ZMod 2) : Fin (3 * k + 1) → ZMod 2 :=
  let res := transducerEncodeBody k x
  Fin.append res.2 ![transducerEndBit res.1]

/-- Backward `k`-step decoder recovering the `2k`-bit message from the `3k`-bit body and
terminal state `qEnd`. -/
def transducerDecodeBody :
    ∀ k : ℕ, TransducerState → (Fin (3 * k) → ZMod 2) → (Fin (2 * k) → ZMod 2)
  | 0, _, _ => fun i ↦ Fin.elim0 i
  | k + 1, qEnd, body =>
      let prevStep := transducerPrevStep qEnd (fun j ↦ body (Fin.natAdd (3 * k) j))
      let xPrev := transducerDecodeBody k prevStep.1 (fun i ↦ body (Fin.castAdd 3 i))
      Fin.append xPrev prevStep.2

private lemma transducerDecodeBody_succ (k : ℕ) (qEnd : TransducerState)
    (body : Fin (3 * (k + 1)) → ZMod 2) :
    transducerDecodeBody (k + 1) qEnd body =
      Fin.append
        (transducerDecodeBody k
          (transducerPrevStep qEnd (fun j ↦ body (Fin.natAdd (3 * k) j))).1
          (fun i ↦ body (Fin.castAdd 3 i)))
        (transducerPrevStep qEnd (fun j ↦ body (Fin.natAdd (3 * k) j))).2 := by
  rfl

/-- Six-state transducer decoder mapping a `(3k + 1)`-bit codeword back to its `2k`-bit
information word by reading `(s_{3k}, y_{3k})` and stepping backwards `3` bits at a time. -/
def modifiedDyckDecode (k : ℕ) (y : Fin (3 * k + 1) → ZMod 2) : Fin (2 * k) → ZMod 2 :=
  let body : Fin (3 * k) → ZMod 2 := fun i ↦ y (Fin.castAdd 1 i)
  let lastBit : ZMod 2 := y (Fin.natAdd (3 * k) 0)
  let qEnd := endStateOfHeightAndBit (Coding.rdsPrefixSum body (3 * k)) lastBit
  transducerDecodeBody k qEnd body

private lemma rdsPrefixSum_transducerEncodeBody_end (k : ℕ) (x : Fin (2 * k) → ZMod 2) :
    Coding.rdsPrefixSum (transducerEncodeBody k x).2 (3 * k) =
      stateHeight (transducerEncodeBody k x).1 := by
  induction k with
  | zero =>
      simp [transducerEncodeBody]
  | succ k ih =>
      rw [rdsPrefixSum_transducerEncodeBody_succ, transducerEncodeBody_fst_succ]
      have hmul : 3 * (k + 1) = 3 * k + 3 := Nat.mul_succ 3 k
      rw [hmul, Coding.rdsPrefixSum_append_right _ _ 3 (le_refl 3), ih _]
      exact (transducerStep_rds_mem_Icc _ _ 0).2.2

private lemma transducerDecodeBody_transducerEncodeBody (k : ℕ) (x : Fin (2 * k) → ZMod 2) :
    transducerDecodeBody k (transducerEncodeBody k x).1 (transducerEncodeBody k x).2 = x := by
  induction k with
  | zero =>
      ext i
      exact Fin.elim0 i
  | succ k ih =>
      rw [transducerDecodeBody_succ]
      have hnat : (fun j : Fin 3 ↦
          (transducerEncodeBody (k + 1) x).2 (Fin.natAdd (3 * k) j)) =
          (transducerStep (transducerEncodeBody k fun i ↦ x (Fin.castAdd 2 i)).1
            (fun j ↦ x (Fin.natAdd (2 * k) j))).2 := by
        ext j
        simp [transducerEncodeBody]
      have hcast : (fun i : Fin (3 * k) ↦
          (transducerEncodeBody (k + 1) x).2 (Fin.castAdd 3 i)) =
          (transducerEncodeBody k fun i ↦ x (Fin.castAdd 2 i)).2 := by
        ext i
        simp [transducerEncodeBody]
      rw [transducerEncodeBody_fst_succ, hnat, hcast, transducerPrevStep_transducerStep,
        ih (fun i ↦ x (Fin.castAdd 2 i))]
      ext i
      refine Fin.addCases (fun a ↦ by simp) (fun b ↦ by simp) i

/-- Decoding the output of `modifiedDyckEncode k` recovers the original `2k`-bit message. -/
theorem modifiedDyckDecode_modifiedDyckEncode (k : ℕ) (x : Fin (2 * k) → ZMod 2) :
    modifiedDyckDecode k (modifiedDyckEncode k x) = x := by
  dsimp only [modifiedDyckDecode, modifiedDyckEncode]
  have hbody : (fun i : Fin (3 * k) ↦
      Fin.append (transducerEncodeBody k x).2
        ![transducerEndBit (transducerEncodeBody k x).1] (Fin.castAdd 1 i)) =
      (transducerEncodeBody k x).2 := by
    ext i
    simp
  have hlast : Fin.append (transducerEncodeBody k x).2
      ![transducerEndBit (transducerEncodeBody k x).1] (Fin.natAdd (3 * k) 0) =
      transducerEndBit (transducerEncodeBody k x).1 := by
    simp
  rw [hbody, hlast, rdsPrefixSum_transducerEncodeBody_end,
    endStateOfHeightAndBit_stateHeight_transducerEndBit]
  exact transducerDecodeBody_transducerEncodeBody k x

/-- `modifiedDyckEncode k` is injective on `Fin (2 * k) → ZMod 2`. -/
theorem modifiedDyckEncode_injective (k : ℕ) :
    Function.Injective (modifiedDyckEncode k) :=
  Function.LeftInverse.injective (modifiedDyckDecode_modifiedDyckEncode k)

private lemma rdsPrefixSum_transducerEncodeBody_mem_Icc (k : ℕ) (x : Fin (2 * k) → ZMod 2)
    (m : ℕ) (hm : m ≤ 3 * k) :
    -1 ≤ Coding.rdsPrefixSum (transducerEncodeBody k x).2 m ∧
      Coding.rdsPrefixSum (transducerEncodeBody k x).2 m ≤ 2 := by
  induction k generalizing m with
  | zero =>
      have hm0 : m = 0 := by omega
      subst hm0
      simp
  | succ k ih =>
      rw [rdsPrefixSum_transducerEncodeBody_succ]
      by_cases hmk : m ≤ 3 * k
      · rw [Coding.rdsPrefixSum_append_left _ _ m hmk]
        exact ih (fun i ↦ x (Fin.castAdd 2 i)) m hmk
      · have hr_le : m - 3 * k ≤ 3 := by omega
        have hm_eq : m = 3 * k + (m - 3 * k) := by omega
        rw [hm_eq, Coding.rdsPrefixSum_append_right _ _ (m - 3 * k) hr_le,
          rdsPrefixSum_transducerEncodeBody_end]
        have hstep := transducerStep_rds_mem_Icc
          (transducerEncodeBody k fun i ↦ x (Fin.castAdd 2 i)).1
          (fun j ↦ x (Fin.natAdd (2 * k) j))
          ⟨m - 3 * k, by omega⟩
        simpa [Coding.rdsSeq_apply] using ⟨hstep.1, hstep.2.1⟩

/-- Every entry of the running digital sum sequence of `modifiedDyckEncode k x` lies in
`[-1, 2]`. -/
theorem rdsSeq_modifiedDyckEncode_mem_Icc (k : ℕ) (x : Fin (2 * k) → ZMod 2)
    (i : Fin (3 * k + 2)) :
    -1 ≤ Coding.rdsSeq (modifiedDyckEncode k x) i ∧
      Coding.rdsSeq (modifiedDyckEncode k x) i ≤ 2 := by
  rw [Coding.rdsSeq_apply]
  dsimp only [modifiedDyckEncode]
  by_cases hi : i.1 ≤ 3 * k
  · rw [Coding.rdsPrefixSum_append_left _ _ i.1 hi]
    exact rdsPrefixSum_transducerEncodeBody_mem_Icc k x i.1 hi
  · have hi1 : i.1 = 3 * k + 1 := by omega
    rw [hi1, Coding.rdsPrefixSum_append_right _ _ 1 (le_refl 1),
      rdsPrefixSum_transducerEncodeBody_end,
      Coding.rdsPrefixSum_succ _ 0 (by omega), Coding.rdsPrefixSum_zero, zero_add]
    have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
    rw [h0]
    simp only [Fin.isValue, Matrix.cons_val_zero]
    exact transducer_endState_rds_mem_Icc _

/-- For `k = 1` and message `00`, the encoded word `1011` has final running digital sum
`s_4 = 2`, demonstrating that `s_{3k+1}` reaches `2` (so `[-1, 2]`, not `[-2, 1]`, is the
invariant interval). -/
theorem rdsSeq_modifiedDyckEncode_last_eq_two_witness :
    Coding.rdsSeq (modifiedDyckEncode 1 ![0, 0]) ⟨4, by omega⟩ = 2 ∧
      ¬ (Coding.rdsSeq (modifiedDyckEncode 1 ![0, 0]) ⟨4, by omega⟩ ≤ 1) := by
  decide

/-- Every codeword produced by `modifiedDyckEncode k` has running digital sum discrepancy
`dis(y) ≤ 3`. -/
theorem rdsDiscrepancy_modifiedDyckEncode_le (k : ℕ) (x : Fin (2 * k) → ZMod 2) :
    Coding.rdsDiscrepancy (modifiedDyckEncode k x) ≤ 3 := by
  have h := Coding.rdsDiscrepancy_le_of_mem_Icc (modifiedDyckEncode k x)
    (a := -1) (b := 2) (rdsSeq_modifiedDyckEncode_mem_Icc k x)
  omega

/-- Every codeword produced by `modifiedDyckEncode k` is strongly `(4, 1)`-locally balanced,
i.e., belongs to `Σ^{3k+1}(≥ 4, 1)`. -/
theorem modifiedDyckEncode_mem_stronglyLocallyBalancedWords (k : ℕ)
    (x : Fin (2 * k) → ZMod 2) :
    modifiedDyckEncode k x ∈ Coding.stronglyLocallyBalancedWords (3 * k + 1) 4 1 := by
  rw [Coding.mem_stronglyLocallyBalancedWords]
  exact Coding.isStronglyLocallyBalanced_of_rdsDiscrepancy_le
    (le_trans (rdsDiscrepancy_modifiedDyckEncode_le k x) (by omega))

/-- The code rate `2k / (3k + 1)` of the six-state transducer scheme converges to `2 / 3`
as `k → ∞`. -/
theorem modifiedDyckRate_tendsto :
    Filter.Tendsto (fun k : ℕ ↦ ((2 * k : ℝ) / (3 * k + 1 : ℝ)))
      Filter.atTop (nhds (2 / 3)) := by
  have hinv : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hden : Filter.Tendsto (fun k : ℕ ↦ (3 : ℝ) + (k : ℝ)⁻¹) Filter.atTop (nhds 3) := by
    simpa using tendsto_const_nhds.add hinv
  have hdiv : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) / (3 + (k : ℝ)⁻¹))
      Filter.atTop (nhds (2 / 3)) :=
    tendsto_const_nhds.div hden (by norm_num)
  refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  field_simp

end EncoderAndDecoder

section WorkedExample

/-- Worked encoding example: the `8`-bit message `10011101` encodes to the `13`-bit codeword
`0110011001100`. -/
theorem modifiedDyckEncode_example :
    modifiedDyckEncode 4 ![1, 0, 0, 1, 1, 1, 0, 1] =
      ![0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0] := by
  decide

/-- Worked decoding example: the `13`-bit codeword `0110011001100` decodes back to the `8`-bit
message `10011101`. -/
theorem modifiedDyckDecode_example :
    modifiedDyckDecode 4 ![0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0] =
      ![1, 0, 0, 1, 1, 1, 0, 1] := by
  decide

end WorkedExample

end Papers.arxiv_2201_12238
