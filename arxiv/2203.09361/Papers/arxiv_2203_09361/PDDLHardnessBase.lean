module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.PDDLUpper
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Tactic.Linarith

/-!
# ExpTime-Hardness Infrastructure for PDDL Planning (Theorem 3)

This module defines the polynomial-time reduction from an arbitrary deterministic multi-tape Turing
machine (`TMTable`) to a 0-action, 1-stratum positive-Datalog PDDL planning task (`mkTMPDDLTask`)
over the two-element domain `[0, 1]`, and proves:
- LSB-first bit-vector arithmetic lemmas (`natBits`, `bitsVal`, `exists_succ_pattern`,
  `testBit_eq_false_of_lt_two_pow`),
- Polynomial-time computability of the reduction (`poly_mkTMPDDLTask`),
- Well-formedness of every generated task (`mkTMPDDLTask_wellFormed`).
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM Cslib.Complexity

/-! ### LSB-First Bit-Vector Arithmetic -/

/-- LSB-first `B`-bit binary representation of `x` using constants `0` and `1`. -/
@[expose]
def natBits (B x : ℕ) : List ℕ :=
  (List.range B).map fun j => if x.testBit j then 1 else 0

/-- Decode an LSB-first bit list back into a natural number. -/
@[expose]
def bitsVal : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 2 * bitsVal bs

theorem testBit_eq_false_of_lt_two_pow {x j : ℕ} (h : x < 2 ^ j) : x.testBit j = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

theorem natBits_length (B x : ℕ) : (natBits B x).length = B := by
  simp [natBits]

theorem natBits_mem_bin (B x : ℕ) : ∀ b ∈ natBits B x, b = 0 ∨ b = 1 := by
  intro b hb
  rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
  split_ifs <;> simp

theorem bitsVal_append (l₁ l₂ : List ℕ) :
    bitsVal (l₁ ++ l₂) = bitsVal l₁ + 2 ^ l₁.length * bitsVal l₂ := by
  induction l₁ with
  | nil => simp [bitsVal]
  | cons a as ih =>
    simp only [List.cons_append, bitsVal, List.length_cons, ih, pow_succ]
    ring

theorem bitsVal_replicate_zero (k : ℕ) : bitsVal (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bitsVal, ih]

theorem bitsVal_replicate_one (k : ℕ) : bitsVal (List.replicate k 1) + 1 = 2 ^ k := by
  induction k with
  | zero => simp [bitsVal]
  | succ k ih =>
    simp only [List.replicate_succ, bitsVal, pow_succ]
    omega

theorem bitsVal_lt_two_pow {bs : List ℕ} (hbin : ∀ b ∈ bs, b = 0 ∨ b = 1) :
    bitsVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsVal]
  | cons a as ih =>
    have ha := hbin a List.mem_cons_self
    have has := ih fun b hb => hbin b (List.mem_cons_of_mem _ hb)
    simp only [bitsVal, List.length_cons, pow_succ]
    rcases ha with rfl | rfl <;> omega

theorem testBit_bitsVal {bs : List ℕ} (hbin : ∀ b ∈ bs, b = 0 ∨ b = 1) (j : ℕ) :
    (bitsVal bs).testBit j = if h : j < bs.length then bs[j] == 1 else false := by
  induction bs generalizing j with
  | nil => simp [bitsVal]
  | cons a as ih =>
    have ha := hbin a List.mem_cons_self
    have has : ∀ b ∈ as, b = 0 ∨ b = 1 := fun b hb => hbin b (List.mem_cons_of_mem _ hb)
    cases j with
    | zero =>
      simp only [bitsVal, Nat.testBit_zero, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
        List.getElem_cons_zero]
      rcases ha with rfl | rfl <;> simp
    | succ j =>
      simp only [bitsVal, Nat.testBit_succ, List.length_cons, Nat.succ_lt_succ_iff,
        List.getElem_cons_succ]
      have hdiv : (a + 2 * bitsVal as) / 2 = bitsVal as := by
        rcases ha with rfl | rfl <;> omega
      rw [hdiv, ih has j]

theorem natBits_bitsVal {bs : List ℕ} (hbin : ∀ b ∈ bs, b = 0 ∨ b = 1) :
    natBits bs.length (bitsVal bs) = bs := by
  apply List.ext_getElem
  · exact natBits_length _ _
  · intro j hj1 hj2
    simp only [natBits, List.getElem_map, List.getElem_range]
    rw [testBit_bitsVal hbin j]
    simp only [hj2, ↓reduceDIte]
    have hmem : bs[j] = 0 ∨ bs[j] = 1 := hbin _ (List.getElem_mem hj2)
    rcases hmem with h | h <;> simp [h]

theorem bitsVal_natBits (B x : ℕ) (hx : x < 2 ^ B) : bitsVal (natBits B x) = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [testBit_bitsVal (natBits_mem_bin B x), natBits_length]
  by_cases hj : j < B
  · simp only [hj, ↓reduceDIte, natBits, List.getElem_map, List.getElem_range]
    cases x.testBit j <;> simp
  · simp only [hj, ↓reduceDIte]
    exact (testBit_eq_false_of_lt_two_pow (lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

theorem natBits_inj {B x y : ℕ} (hx : x < 2 ^ B) (hy : y < 2 ^ B)
    (h : natBits B x = natBits B y) : x = y := by
  rw [← bitsVal_natBits B x hx, ← bitsVal_natBits B y hy, h]

theorem natBits_zero (B : ℕ) : natBits B 0 = List.replicate B 0 := by
  apply List.ext_getElem
  · simp [natBits]
  · intro j hj1 _; simp [natBits]

theorem natBits_one {B : ℕ} (hB : 1 ≤ B) :
    natBits B 1 = 1 :: List.replicate (B - 1) 0 := by
  apply List.ext_getElem
  · simp [natBits]; omega
  · intro j hj1 _
    rw [natBits_length] at hj1
    simp only [natBits, List.getElem_map, List.getElem_range]
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.getElem_cons_succ, List.getElem_replicate]
      have : (1 : ℕ).testBit (j + 1) = false :=
        testBit_eq_false_of_lt_two_pow
          (by have := Nat.one_le_two_pow (n := j); rw [pow_succ]; omega)
      simp [this]

theorem natBits_two_pow_pred {B : ℕ} (hB : 1 ≤ B) :
    natBits B (2 ^ (B - 1)) = List.replicate (B - 1) 0 ++ [1] := by
  apply List.ext_getElem
  · simp [natBits]; omega
  · intro j hj1 _
    rw [natBits_length] at hj1
    simp only [natBits, List.getElem_map, List.getElem_range, Nat.testBit_two_pow]
    by_cases h : j < B - 1
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      have hne : B - 1 ≠ j := by omega
      simp [hne]
    · have hjEq : j = B - 1 := by omega
      subst hjEq
      rw [List.getElem_append_right (by simp)]
      simp

theorem bitsVal_succ_pattern (j : ℕ) (rest : List ℕ) :
    bitsVal (List.replicate j 1 ++ 0 :: rest) + 1 =
      bitsVal (List.replicate j 0 ++ 1 :: rest) := by
  rw [bitsVal_append, bitsVal_append, List.length_replicate, List.length_replicate,
    bitsVal_replicate_zero]
  simp only [bitsVal, Nat.zero_add]
  have h1 := bitsVal_replicate_one j
  have h2 : 2 ^ j * (1 + 2 * bitsVal rest) = 2 ^ j + 2 ^ j * (2 * bitsVal rest) := by ring
  omega

theorem exists_succ_pattern {bs : List ℕ} (hbin : ∀ b ∈ bs, b = 0 ∨ b = 1)
    (hlt : bitsVal bs + 1 < 2 ^ bs.length) :
    ∃ j rest, j + 1 + rest.length = bs.length ∧
      bs = List.replicate j 1 ++ 0 :: rest ∧
      natBits bs.length (bitsVal bs + 1) = List.replicate j 0 ++ 1 :: rest := by
  induction bs with
  | nil => simp [bitsVal] at hlt
  | cons a as ih =>
    have ha := hbin a List.mem_cons_self
    have has : ∀ b ∈ as, b = 0 ∨ b = 1 := fun b hb => hbin b (List.mem_cons_of_mem _ hb)
    rcases ha with rfl | rfl
    · refine ⟨0, as, by simp; omega, rfl, ?_⟩
      have h1 : bitsVal (1 :: as) = bitsVal (0 :: as) + 1 := by simp [bitsVal]; omega
      rw [← h1]
      exact natBits_bitsVal (fun b hb => by
        rw [List.mem_cons] at hb; rcases hb with rfl | hb'
        · exact Or.inr rfl
        · exact has b hb')
    · have hlt' : bitsVal as + 1 < 2 ^ as.length := by
        simp only [bitsVal, List.length_cons, pow_succ] at hlt; omega
      obtain ⟨j, rest, hlen, heq, hnext⟩ := ih has hlt'
      refine ⟨j + 1, rest, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · simp only [List.replicate_succ, List.cons_append, heq]
      · have hbinR : ∀ b ∈ List.replicate (j + 1) 0 ++ 1 :: rest, b = 0 ∨ b = 1 := by
          intro b hb
          rw [List.mem_append, List.mem_replicate, List.mem_cons] at hb
          rcases hb with ⟨_, rfl⟩ | rfl | hr
          · exact Or.inl rfl
          · exact Or.inr rfl
          · have : b ∈ as := by rw [heq]; simp [hr]
            exact has b this
        have hlenR : (List.replicate (j + 1) 0 ++ 1 :: rest).length = (1 :: as).length := by
          simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        have hval : bitsVal (List.replicate (j + 1) 0 ++ 1 :: rest) = bitsVal (1 :: as) + 1 := by
          have hpat := bitsVal_succ_pattern (j + 1) rest
          have hsrc : List.replicate (j + 1) 1 ++ 0 :: rest = 1 :: as := by
            simp only [List.replicate_succ, List.cons_append, heq]
          rw [hsrc] at hpat
          exact hpat.symm
        rw [← hlenR, ← hval]
        exact natBits_bitsVal hbinR

/-! ### Compiled Multi-Tape TM Description and Datalog Program Construction -/

/-- One ground transition row of a multi-tape TM (compiled into natural-number indices). -/
structure TMTransRow where
  /-- Current control state index (`< numStates`). -/
  q : ℕ
  /-- Output-tape status (`0 = []`, `1 = [true]`, `2 = other`). -/
  out : ℕ
  /-- Input symbol index (`0 = none`, `1 = some false`, `2 = some true`). -/
  inSym : ℕ
  /-- Work-tape symbols read (`length = kT`, each in `{0, 1, 2}`). -/
  wReads : List ℕ
  /-- Next state index (`< numStates` for `some`, `numStates` for `none`). -/
  nextQ : ℕ
  /-- Next output-tape status (`0`, `1`, or `2`). -/
  nextOut : ℕ
  /-- Input head move index (`0 = neg`, `1 = zero`, `2 = pos`). -/
  inMove : ℕ
  /-- Work-tape symbols written (`length = kT`, each in `{0, 1, 2}`). -/
  wWrites : List ℕ
  /-- Work-tape head move indices (`length = kT`, each in `{0, 1, 2}`). -/
  wMoves : List ℕ
  deriving DecidableEq, Repr

/-- Compiled finite description of a deterministic multi-tape TM. -/
structure TMTable where
  /-- Number of work tapes. -/
  kT : ℕ
  /-- Number of non-halting control states. -/
  numStates : ℕ
  /-- Initial control state index (`< numStates`). -/
  q0 : ℕ
  /-- Complete transition table. -/
  rows : List TMTransRow
  deriving DecidableEq, Repr

/-- Encode `Option Bool` as `0` (`none`), `1` (`some false`), or `2` (`some true`). -/
@[expose]
def optBoolIdx : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

/-- Encode `SignType` as `0` (`neg`), `1` (`zero`), or `2` (`pos`). -/
@[expose]
def signIdx : SignType → ℕ
  | .neg => 0
  | .zero => 1
  | .pos => 2

/-- Track whether the append-only output tape is `[]` (`0`), `[true]` (`1`), or other (`2`). -/
@[expose]
def outStatus : List Bool → ℕ
  | [] => 0
  | [true] => 1
  | _ => 2

/-- Update `outStatus` after appending `opt : Option Bool`. -/
@[expose]
def stepOutStatus (out : ℕ) (opt : Option Bool) : ℕ :=
  match opt with
  | none => out
  | some true => if out == 0 then 1 else 2
  | some false => 2

theorem outStatus_append (l : List Bool) (opt : Option Bool) :
    outStatus (l ++ opt.toList) = stepOutStatus (outStatus l) opt := by
  cases opt with
  | none => simp [stepOutStatus]
  | some b =>
    cases l with
    | nil => cases b <;> rfl
    | cons x xs =>
      cases xs with
      | nil => cases x <;> cases b <;> rfl
      | cons y ys => cases b <;> simp [outStatus, stepOutStatus]

/-- Clamped input-head movement as a natural-number function. -/
@[expose]
def movePosNat (n p d : ℕ) : ℕ :=
  if d == 0 then (if p == 0 then 0 else p - 1)
  else if d == 1 then p
  else if p < n + 1 then p + 1 else n + 1

theorem val_moveInputPos_eq_movePosNat {n : ℕ} (p : Fin (n + 2)) (m : SignType) :
    (moveInputPos p m).val = movePosNat n p.val (signIdx m) := by
  have h := val_moveInputPos_eq p m
  have hp := p.isLt
  cases m with
  | neg =>
    have hc : ((SignType.neg : SignType) : ℤ) = -1 := rfl
    rw [hc] at h
    simp only [signIdx, movePosNat, beq_self_eq_true, ↓reduceIte]
    by_cases hp0 : p.val = 0
    · simp only [hp0, beq_self_eq_true, ↓reduceIte] at h ⊢; omega
    · have hne : (p.val == 0) = false := beq_false_of_ne hp0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]; omega
  | zero =>
    have hc : ((SignType.zero : SignType) : ℤ) = 0 := rfl
    rw [hc] at h
    simp only [signIdx, movePosNat, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte]
    omega
  | pos =>
    have hc : ((SignType.pos : SignType) : ℤ) = 1 := rfl
    rw [hc] at h
    simp only [signIdx, movePosNat, beq_iff_eq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
    split_ifs <;> omega

/-- Input-tape symbol index at shifted position `p ∈ {0, ..., w.length + 1}`. -/
@[expose]
def inputSymAt (w : List Bool) (p : ℕ) : ℕ :=
  if p == 0 then 0
  else if p ≤ w.length then (if w.getD (p - 1) false then 2 else 1)
  else 0

theorem optBoolIdx_inputSymbol {k : ℕ} {State : Type*} {w : List Bool}
    (cfg : Cfg k Bool State w) :
    optBoolIdx cfg.inputSymbol = inputSymAt w cfg.inputPos.val := by
  unfold inputSymAt
  by_cases h0 : cfg.inputPos.val = 0
  · rw [inputSymbol_eq_none_of_boundary (Or.inl h0)]; simp [h0, optBoolIdx]
  · by_cases hle : cfg.inputPos.val ≤ w.length
    · have hp : cfg.inputPos.val - 1 < w.length := by omega
      have hsym := inputSymbolInner (cfg := cfg) (cfg.inputPos.val - 1) (by omega) hp
      rw [hsym]
      have h0b : (cfg.inputPos.val == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte, hle, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hp, Option.getD_some]
      cases w[cfg.inputPos.val - 1] <;> rfl
    · have hbd : cfg.inputPos.val = w.length + 1 := by have := cfg.inputPos.isLt; omega
      rw [inputSymbol_eq_none_of_boundary (Or.inr hbd)]
      have h0b : (cfg.inputPos.val == 0) = false := beq_false_of_ne h0
      simp [h0b, hle, optBoolIdx]

/-! ### Predicate Symbols and Rule Builders -/

/-- Base predicate `Bit` (arity `1`). -/
@[expose] def pTMBit : PredSym := ⟨0, 1⟩
/-- Base predicate `InSym_s` (arity `B`). -/
@[expose] def pInSym (B s : ℕ) : PredSym := ⟨1 + s, B⟩
/-- Base predicate `InNext_d` (arity `2 * B`). -/
@[expose] def pInNext (B d : ℕ) : PredSym := ⟨4 + d, 2 * B⟩

/-- Derived predicate `Accept` (arity `0`). -/
@[expose] def pAccept : PredSym := ⟨10, 0⟩
/-- Derived predicate `Succ` (arity `2 * B`). -/
@[expose] def pSucc (B : ℕ) : PredSym := ⟨11, 2 * B⟩
/-- Derived predicate `Neq` (arity `2 * B`). -/
@[expose] def pNeq (B : ℕ) : PredSym := ⟨12, 2 * B⟩
/-- Derived predicate `InHead` (arity `2 * B`). -/
@[expose] def pInHead (B : ℕ) : PredSym := ⟨13, 2 * B⟩
/-- Derived predicate `WHead_i` (arity `2 * B`). -/
@[expose] def pWHead (B i : ℕ) : PredSym := ⟨20 + i, 2 * B⟩
/-- Derived predicate `WTape_{i,s}` (arity `2 * B`). -/
@[expose] def pWTape (B kT i s : ℕ) : PredSym := ⟨20 + kT + 3 * i + s, 2 * B⟩
/-- Derived predicate `State_{q,out}` (arity `B`). -/
@[expose] def pState (B kT q out : ℕ) : PredSym := ⟨20 + 4 * kT + 3 * q + out, B⟩

/-- Vector of `B` variable terms `[var (block * B), ..., var (block * B + B - 1)]`. -/
@[expose]
def varVec (B block : ℕ) : List Term :=
  (List.range B).map fun j => Term.var (block * B + j)

/-- `Bit(t)` positive literal for every term in a list. -/
@[expose]
def bitLits (ts : List Term) : List Literal :=
  ts.map fun t => ⟨true, ⟨pTMBit, [t]⟩⟩

/-- `B` positive rules defining `Succ(X, Y)` on `B`-bit binary numbers. -/
@[expose]
def mkSuccRules (B : ℕ) : DatalogProgram :=
  (List.range B).map fun j =>
    let tailVars := (List.range (B - 1 - j)).map fun t => Term.var (j + 1 + t)
    let xVec := List.replicate j (Term.const 1) ++ Term.const 0 :: tailVars
    let yVec := List.replicate j (Term.const 0) ++ Term.const 1 :: tailVars
    ⟨⟨pSucc B, xVec ++ yVec⟩, bitLits tailVars⟩

/-- `2B` positive rules defining `Neq(X, Y)` on `B`-bit binary numbers. -/
@[expose]
def mkNeqRules (B : ℕ) : DatalogProgram :=
  (List.range B).flatMap fun j =>
    let mkDir (a b : ℕ) : DatalogRule :=
      let xVec := (List.range B).map fun i => if i == j then Term.const a else Term.var i
      let yVec := (List.range B).map fun i => if i == j then Term.const b else Term.var (B + i)
      let xVars := ((List.range B).filter fun i => i != j).map Term.var
      let yVars := ((List.range B).filter fun i => i != j).map fun i => Term.var (B + i)
      ⟨⟨pNeq B, xVec ++ yVec⟩, bitLits (xVars ++ yVars)⟩
    [mkDir 0 1, mkDir 1 0]

/-- Initial-configuration rules at `T = 0`. -/
@[expose]
def mkInitRules (tbl : TMTable) (B : ℕ) : DatalogProgram :=
  let zeroVec := List.replicate B (Term.const 0)
  let oneVec := Term.const 1 :: List.replicate (B - 1) (Term.const 0)
  let offVec := List.replicate (B - 1) (Term.const 0) ++ [Term.const 1]
  let pVec := varVec B 0
  let rState : DatalogRule := ⟨⟨pState B tbl.kT tbl.q0 0, zeroVec⟩, []⟩
  let rInH : DatalogRule := ⟨⟨pInHead B, zeroVec ++ oneVec⟩, []⟩
  let rWHeads : DatalogProgram :=
    (List.range tbl.kT).map fun i => ⟨⟨pWHead B i, zeroVec ++ offVec⟩, []⟩
  let rWTapes : DatalogProgram :=
    (List.range tbl.kT).map fun i => ⟨⟨pWTape B tbl.kT i 0, zeroVec ++ pVec⟩, bitLits pVec⟩
  rState :: rInH :: (rWHeads ++ rWTapes)

/-- Shared rule body for one compiled `TMTransRow`. -/
@[expose]
def mkRowBody (kT B : ℕ) (row : TMTransRow) : List Literal :=
  let tVec := varVec B 0
  let t'Vec := varVec B 1
  let inVec := varVec B 2
  let in'Vec := varVec B 3
  let hVec (i : ℕ) := varVec B (4 + 2 * i)
  let h'Vec (i : ℕ) := varVec B (4 + 2 * i + 1)
  let baseBody : List Literal :=
    [ ⟨true, ⟨pSucc B, tVec ++ t'Vec⟩⟩, ⟨true, ⟨pState B kT row.q row.out, tVec⟩⟩,
      ⟨true, ⟨pInHead B, tVec ++ inVec⟩⟩,
      ⟨true, ⟨pInSym B row.inSym, inVec⟩⟩,
      ⟨true, ⟨pInNext B row.inMove, inVec ++ in'Vec⟩⟩ ]
  let workBody : List Literal :=
    (List.range kT).flatMap fun i =>
      let rSym := row.wReads.getD i 0
      let mv := row.wMoves.getD i 1
      let common :=
        [ ⟨true, ⟨pWHead B i, tVec ++ hVec i⟩⟩, ⟨true, ⟨pWTape B kT i rSym, tVec ++ hVec i⟩⟩ ]
      if mv == 2 then common ++ [⟨true, ⟨pSucc B, hVec i ++ h'Vec i⟩⟩]
      else if mv == 0 then common ++ [⟨true, ⟨pSucc B, h'Vec i ++ hVec i⟩⟩]
      else common
  baseBody ++ workBody

/-- Transition rules for one compiled `TMTransRow`. -/
@[expose]
def mkRowRules (kT B : ℕ) (row : TMTransRow) : DatalogProgram :=
  let t'Vec := varVec B 1
  let in'Vec := varVec B 3
  let hVec (i : ℕ) := varVec B (4 + 2 * i)
  let h'Vec (i : ℕ) := varVec B (4 + 2 * i + 1)
  let newHVec (i : ℕ) :=
    if row.wMoves.getD i 1 == 1 then hVec i else h'Vec i
  let body := mkRowBody kT B row
  let rState : DatalogRule := ⟨⟨pState B kT row.nextQ row.nextOut, t'Vec⟩, body⟩
  let rInH : DatalogRule := ⟨⟨pInHead B, t'Vec ++ in'Vec⟩, body⟩
  let rWHeads : DatalogProgram :=
    (List.range kT).map fun i => ⟨⟨pWHead B i, t'Vec ++ newHVec i⟩, body⟩
  let rWTapes : DatalogProgram :=
    (List.range kT).map fun i =>
      ⟨⟨pWTape B kT i (row.wWrites.getD i 0), t'Vec ++ hVec i⟩, body⟩
  rState :: rInH :: (rWHeads ++ rWTapes)

/-- Work-tape inertia rules: every cell not under the head keeps its symbol. -/
@[expose]
def mkInertiaRules (kT B : ℕ) : DatalogProgram :=
  let tVec := varVec B 0
  let t'Vec := varVec B 1
  let pVec := varVec B 2
  let hVec := varVec B 3
  (List.range kT).flatMap fun i =>
    (List.range 3).map fun s =>
      ⟨⟨pWTape B kT i s, t'Vec ++ pVec⟩,
        [ ⟨true, ⟨pSucc B, tVec ++ t'Vec⟩⟩, ⟨true, ⟨pWHead B i, tVec ++ hVec⟩⟩,
          ⟨true, ⟨pNeq B, pVec ++ hVec⟩⟩,
          ⟨true, ⟨pWTape B kT i s, tVec ++ pVec⟩⟩ ]⟩

/-- Acceptance rule: derive `Accept()` if the TM halts with output `[true]`. -/
@[expose]
def mkAcceptRule (tbl : TMTable) (B : ℕ) : DatalogRule :=
  ⟨⟨pAccept, []⟩, [⟨true, ⟨pState B tbl.kT tbl.numStates 1, varVec B 0⟩⟩]⟩

/-- Full 1-stratum positive Datalog program for `tbl` with bit-width `B`. -/
@[expose]
def mkTMRules (tbl : TMTable) (B : ℕ) : DatalogProgram :=
  mkSuccRules B ++ mkNeqRules B ++ mkInitRules tbl B ++
    tbl.rows.flatMap (mkRowRules tbl.kT B) ++ mkInertiaRules tbl.kT B ++ [mkAcceptRule tbl B]

/-- Initial EDB state encoding `Bit(0), Bit(1)` and the input tape for `w` at bit-width `B`. -/
@[expose]
def mkTMInit (B : ℕ) (w : List Bool) : State :=
  let n := w.length
  let bits : State := [⟨pTMBit, [0]⟩, ⟨pTMBit, [1]⟩]
  let inSyms : State :=
    (List.range (n + 2)).map fun p => ⟨pInSym B (inputSymAt w p), natBits B p⟩
  let inNexts : State :=
    (List.range (n + 2)).flatMap fun p =>
      (List.range 3).map fun d =>
        ⟨pInNext B d, natBits B p ++ natBits B (movePosNat n p d)⟩
  bits ++ inSyms ++ inNexts

/-- List of base predicates (`id < 7`). -/
@[expose]
def tmBasePreds (B : ℕ) : List PredSym :=
  [pTMBit, pInSym B 0, pInSym B 1, pInSym B 2, pInNext B 0, pInNext B 1, pInNext B 2]

/-- List of derived predicates for `tbl` (`id ≥ 10`). -/
@[expose]
def tmDerPreds (tbl : TMTable) (B : ℕ) : List PredSym :=
  [pAccept, pSucc B, pNeq B, pInHead B] ++
    ((List.range tbl.kT).map fun i => pWHead B i) ++
    ((List.range tbl.kT).flatMap fun i => (List.range 3).map fun s => pWTape B tbl.kT i s) ++
    ((List.range (tbl.numStates + 1)).flatMap fun q =>
      (List.range 3).map fun out => pState B tbl.kT q out)

/-- Construct the 0-action PDDL task simulating `tbl` on `w` with bit-width `B`. -/
@[expose]
def mkTMPDDLTask (tbl : TMTable) (B : ℕ) (w : List Bool) : PDDLTask where
  domain :=
    { basePreds := tmBasePreds B
      derPreds := tmDerPreds tbl B
      actions := []
      rules := mkTMRules tbl B
      numStrata := 1
      strataTable := [] }
  objs := [0, 1]
  init := mkTMInit B w
  goal := FOFormula.atom ⟨pAccept, []⟩

/-! ### Polynomial-Time Computability of `mkTMPDDLTask` -/

private theorem poly_predSym_mk :
    ComputableInPolyTime (fun p : ℕ × ℕ => PredSym.mk p.1 p.2)
      (encPair encNat encNat) encPredSym :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem poly_pred1B (id : ℕ) :
    ComputableInPolyTime (fun B : ℕ => PredSym.mk id B) encUnary encPredSym :=
  (poly_predSym_mk.comp
    ((ComputableInPolyTime.const (encOut := encNat) id).prod
      ComputableInPolyTime.unary_to_binary)).of_enc_eq fun _ => rfl

private theorem poly_pred2B (id : ℕ) :
    ComputableInPolyTime (fun B : ℕ => PredSym.mk id (2 * B)) encUnary encPredSym :=
  (poly_predSym_mk.comp
    ((ComputableInPolyTime.const (encOut := encNat) id).prod
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const (encOut := encUnary) 2).prod
            ComputableInPolyTime.id'))))).of_enc_eq fun _ => rfl

private theorem poly_term_var : ComputableInPolyTime Term.var encNat encTerm :=
  (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false)
    (ComputableInPolyTime.of_eq (f := fun n : ℕ => encNat n)
      (encIn := encNat) (encOut := encBits) fun _ => rfl)).of_enc_eq fun _ => rfl

private theorem poly_singleton {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun x : α => [x]) encA (encList encA) :=
  ((ComputableInPolyTime.cons encA).comp
    (ComputableInPolyTime.id'.prod
      (ComputableInPolyTime.const (encOut := encList encA) []))).of_enc_eq fun _ => rfl

private theorem poly_atom_mk :
    ComputableInPolyTime (fun p : PredSym × List Term => Atom.mk p.1 p.2)
      (encPair encPredSym (encList encTerm)) encAtom :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem poly_literal_mk :
    ComputableInPolyTime (fun p : Bool × Atom => Literal.mk p.1 p.2)
      (encPair encBool encAtom) encLiteral :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem poly_rule_mk :
    ComputableInPolyTime (fun p : Atom × List Literal => DatalogRule.mk p.1 p.2)
      (encPair encAtom (encList encLiteral)) encDatalogRule :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem poly_natBits :
    ComputableInPolyTime (fun p : ℕ × ℕ => natBits p.1 p.2)
      (encPair encUnary encUnary) (encList encNat) := by
  let eIn := encPair encUnary encUnary
  let eQ := encPair eIn encUnary
  have hB := ComputableInPolyTime.fst encUnary encUnary
  have hx := (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.fst eIn encUnary)
  have hj := ComputableInPolyTime.snd eIn encUnary
  have hbit : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => if q.1.2.testBit q.2 then 1 else 0) eQ encNat :=
    ComputableInPolyTime.ite (ComputableInPolyTime.unary_testBit' hx hj)
      (ComputableInPolyTime.const (encOut := encNat) 1)
      (ComputableInPolyTime.const (encOut := encNat) 0)
  exact (ComputableInPolyTime.mapWith (encP := eIn) (encA := encUnary) (encB := encNat)
    (f := fun q : (ℕ × ℕ) × ℕ => if q.1.2.testBit q.2 then 1 else 0)
    hbit ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hB)).of_enc_eq fun _ => rfl

private theorem poly_varVec :
    ComputableInPolyTime (fun p : ℕ × ℕ => varVec p.1 p.2)
      (encPair encUnary encUnary) (encList encTerm) := by
  let eIn := encPair encUnary encUnary
  let eQ := encPair eIn encUnary
  have hB := ComputableInPolyTime.fst encUnary encUnary
  have hB' := hB.comp (ComputableInPolyTime.fst eIn encUnary)
  have hbl' := (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.fst eIn encUnary)
  have hj := ComputableInPolyTime.snd eIn encUnary
  have hid := ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp (hbl'.prod hB')).prod hj)
  have hterm : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => Term.var (q.1.2 * q.1.1 + q.2)) eQ encTerm :=
    poly_term_var.comp (ComputableInPolyTime.unary_to_binary.comp hid)
  exact (ComputableInPolyTime.mapWith (encP := eIn) (encA := encUnary) (encB := encTerm)
    (f := fun q : (ℕ × ℕ) × ℕ => Term.var (q.1.2 * q.1.1 + q.2))
    hterm ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hB)).of_enc_eq fun _ => rfl

private theorem poly_bitLits :
    ComputableInPolyTime bitLits (encList encTerm) (encList encLiteral) := by
  have hlit : ComputableInPolyTime (fun t : Term => Literal.mk true ⟨pTMBit, [t]⟩)
      encTerm encLiteral :=
    poly_literal_mk.comp ((ComputableInPolyTime.const true).prod
      (poly_atom_mk.comp ((ComputableInPolyTime.const (encOut := encPredSym) pTMBit).prod
        (poly_singleton encTerm))))
  exact (ComputableInPolyTime.map hlit).of_enc_eq fun _ => rfl

private theorem poly_constList_flatMap {α β : Type} {encB : β ↪ List Bool}
    (l : List α) (f : α → ℕ → List β)
    (hf : ∀ a ∈ l, ComputableInPolyTime (f a) encUnary (encList encB)) :
    ComputableInPolyTime (fun B : ℕ => l.flatMap fun a => f a B) encUnary (encList encB) := by
  induction l with
  | nil =>
    exact (ComputableInPolyTime.const (encOut := encList encB) []).of_enc_eq fun _ => rfl
  | cons a as ih =>
    have h1 := hf a List.mem_cons_self
    have h2 := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
    exact ((ComputableInPolyTime.listAppend encB).comp (h1.prod h2)).of_enc_eq fun _ => rfl

private theorem poly_constList_map {α β : Type} {encB : β ↪ List Bool}
    (l : List α) (f : α → ℕ → β)
    (hf : ∀ a ∈ l, ComputableInPolyTime (f a) encUnary encB) :
    ComputableInPolyTime (fun B : ℕ => l.map fun a => f a B) encUnary (encList encB) := by
  induction l with
  | nil =>
    exact (ComputableInPolyTime.const (encOut := encList encB) []).of_enc_eq fun _ => rfl
  | cons a as ih =>
    have h1 := hf a List.mem_cons_self
    have h2 := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
    exact ((ComputableInPolyTime.cons encB).comp (h1.prod h2)).of_enc_eq fun _ => rfl

private theorem poly_varVec_constBlock (block : ℕ) :
    ComputableInPolyTime (fun B : ℕ => varVec B block) encUnary (encList encTerm) :=
  (poly_varVec.comp
    (ComputableInPolyTime.id'.prod
      (ComputableInPolyTime.const (encOut := encUnary) block))).of_enc_eq fun _ => rfl

private theorem poly_posLit_two (p : ℕ → PredSym) (hp : ComputableInPolyTime p encUnary encPredSym)
    (b₁ b₂ : ℕ) :
    ComputableInPolyTime (fun B : ℕ => Literal.mk true ⟨p B, varVec B b₁ ++ varVec B b₂⟩)
      encUnary encLiteral :=
  (poly_literal_mk.comp ((ComputableInPolyTime.const true).prod
    (poly_atom_mk.comp (hp.prod ((ComputableInPolyTime.listAppend encTerm).comp
      ((poly_varVec_constBlock b₁).prod (poly_varVec_constBlock b₂))))))).of_enc_eq fun _ => rfl

private theorem poly_posLit_one (p : ℕ → PredSym) (hp : ComputableInPolyTime p encUnary encPredSym)
    (b₁ : ℕ) :
    ComputableInPolyTime (fun B : ℕ => Literal.mk true ⟨p B, varVec B b₁⟩)
      encUnary encLiteral :=
  (poly_literal_mk.comp ((ComputableInPolyTime.const true).prod
    (poly_atom_mk.comp (hp.prod (poly_varVec_constBlock b₁))))).of_enc_eq fun _ => rfl

private theorem poly_mkSuccRules :
    ComputableInPolyTime mkSuccRules encUnary encDatalogProgram := by
  let eQ := encPair encUnary encUnary
  have hB := ComputableInPolyTime.fst encUnary encUnary
  have hj := ComputableInPolyTime.snd encUnary encUnary
  have hrem := ComputableInPolyTime.unary_sub.comp
    ((ComputableInPolyTime.unary_sub.comp
      (hB.prod (ComputableInPolyTime.const (encOut := encUnary) 1))).prod hj)
  have htail : ComputableInPolyTime
      (fun q : ℕ × ℕ => (List.range (q.1 - 1 - q.2)).map fun t => Term.var (q.2 + 1 + t))
      eQ (encList encTerm) := by
    have hj' := hj.comp (ComputableInPolyTime.fst eQ encUnary)
    have ht := ComputableInPolyTime.snd eQ encUnary
    have hid := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        (hj'.prod (ComputableInPolyTime.const (encOut := encUnary) 1))).prod ht)
    exact (ComputableInPolyTime.mapWith (encP := eQ) (encA := encUnary) (encB := encTerm)
      (f := fun r : (ℕ × ℕ) × ℕ => Term.var (r.1.2 + 1 + r.2))
      (poly_term_var.comp (ComputableInPolyTime.unary_to_binary.comp hid))
      ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hrem)).of_enc_eq fun _ => rfl
  have hrep1 := ComputableInPolyTime.replicate (encA := encTerm) hj
    (ComputableInPolyTime.const (encOut := encTerm) (Term.const 1))
  have hrep0 := ComputableInPolyTime.replicate (encA := encTerm) hj
    (ComputableInPolyTime.const (encOut := encTerm) (Term.const 0))
  have hx := (ComputableInPolyTime.listAppend encTerm).comp
    (hrep1.prod ((ComputableInPolyTime.cons encTerm).comp
      ((ComputableInPolyTime.const (encOut := encTerm) (Term.const 0)).prod htail)))
  have hy := (ComputableInPolyTime.listAppend encTerm).comp
    (hrep0.prod ((ComputableInPolyTime.cons encTerm).comp
      ((ComputableInPolyTime.const (encOut := encTerm) (Term.const 1)).prod htail)))
  have hpS := (poly_pred2B 11).comp hB
  have hhead := poly_atom_mk.comp
    (hpS.prod ((ComputableInPolyTime.listAppend encTerm).comp (hx.prod hy)))
  have hrule := poly_rule_mk.comp (hhead.prod (poly_bitLits.comp htail))
  exact (ComputableInPolyTime.mapWith (encP := encUnary) (encA := encUnary)
    (encB := encDatalogRule)
    (f := fun q : ℕ × ℕ =>
      let tailVars := (List.range (q.1 - 1 - q.2)).map fun t => Term.var (q.2 + 1 + t)
      let xVec := List.replicate q.2 (Term.const 1) ++ Term.const 0 :: tailVars
      let yVec := List.replicate q.2 (Term.const 0) ++ Term.const 1 :: tailVars
      ⟨⟨pSucc q.1, xVec ++ yVec⟩, bitLits tailVars⟩)
    (hrule.of_enc_eq fun _ => rfl) ComputableInPolyTime.id'
    ComputableInPolyTime.range).of_enc_eq fun _ => rfl

private theorem poly_mkNeqDir (a b : ℕ) :
    ComputableInPolyTime
      (fun q : ℕ × ℕ =>
        let xVec := (List.range q.1).map fun i => if i == q.2 then Term.const a else Term.var i
        let yVec := (List.range q.1).map fun i =>
          if i == q.2 then Term.const b else Term.var (q.1 + i)
        let xVars := ((List.range q.1).filter fun i => i != q.2).map Term.var
        let yVars := ((List.range q.1).filter fun i => i != q.2).map fun i => Term.var (q.1 + i)
        DatalogRule.mk ⟨pNeq q.1, xVec ++ yVec⟩ (bitLits (xVars ++ yVars)))
      (encPair encUnary encUnary) encDatalogRule := by
  let eQ := encPair encUnary encUnary
  have hB := ComputableInPolyTime.fst encUnary encUnary
  have hj := ComputableInPolyTime.snd encUnary encUnary
  have hrange := ComputableInPolyTime.range.comp hB
  have hB' := hB.comp (ComputableInPolyTime.fst eQ encUnary)
  have hj' := hj.comp (ComputableInPolyTime.fst eQ encUnary)
  have hi := ComputableInPolyTime.snd eQ encUnary
  have heq := ComputableInPolyTime.beq hi hj'
  have hne := ComputableInPolyTime.bool_not.comp heq
  have hxi := poly_term_var.comp (ComputableInPolyTime.unary_to_binary.comp hi)
  have hyi := poly_term_var.comp (ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add.comp (hB'.prod hi)))
  have hxVec := ComputableInPolyTime.mapWith (encP := eQ) (encA := encUnary) (encB := encTerm)
    (f := fun r : (ℕ × ℕ) × ℕ => if r.2 == r.1.2 then Term.const a else Term.var r.2)
    (ComputableInPolyTime.ite heq (ComputableInPolyTime.const (encOut := encTerm) (Term.const a))
      hxi)
    ComputableInPolyTime.id' hrange
  have hyVec := ComputableInPolyTime.mapWith (encP := eQ) (encA := encUnary) (encB := encTerm)
    (f := fun r : (ℕ × ℕ) × ℕ => if r.2 == r.1.2 then Term.const b else Term.var (r.1.1 + r.2))
    (ComputableInPolyTime.ite heq (ComputableInPolyTime.const (encOut := encTerm) (Term.const b))
      hyi)
    ComputableInPolyTime.id' hrange
  have hfilt := ComputableInPolyTime.filterWith (encP := eQ) (encA := encUnary)
    (test := fun r : (ℕ × ℕ) × ℕ => r.2 != r.1.2)
    (hne.of_enc_eq fun r => congrArg encBool (by simp [bne]))
    ComputableInPolyTime.id' hrange
  have hxVars := (ComputableInPolyTime.map
    (poly_term_var.comp ComputableInPolyTime.unary_to_binary)).comp hfilt
  have hyVars := ComputableInPolyTime.mapWith (encP := eQ) (encA := encUnary) (encB := encTerm)
    (f := fun r : (ℕ × ℕ) × ℕ => Term.var (r.1.1 + r.2)) hyi ComputableInPolyTime.id' hfilt
  have hpN := (poly_pred2B 12).comp hB
  have hhead := poly_atom_mk.comp
    (hpN.prod ((ComputableInPolyTime.listAppend encTerm).comp (hxVec.prod hyVec)))
  have hbody := poly_bitLits.comp
    ((ComputableInPolyTime.listAppend encTerm).comp (hxVars.prod hyVars))
  exact (poly_rule_mk.comp (hhead.prod hbody)).of_enc_eq fun _ => rfl

private theorem poly_mkNeqRules :
    ComputableInPolyTime mkNeqRules encUnary encDatalogProgram := by
  have hpair : ComputableInPolyTime
      (fun q : ℕ × ℕ =>
        let mkDir (a b : ℕ) : DatalogRule :=
          let xVec := (List.range q.1).map fun i => if i == q.2 then Term.const a else Term.var i
          let yVec := (List.range q.1).map fun i =>
            if i == q.2 then Term.const b else Term.var (q.1 + i)
          let xVars := ((List.range q.1).filter fun i => i != q.2).map Term.var
          let yVars := ((List.range q.1).filter fun i => i != q.2).map fun i => Term.var (q.1 + i)
          ⟨⟨pNeq q.1, xVec ++ yVec⟩, bitLits (xVars ++ yVars)⟩
        [mkDir 0 1, mkDir 1 0])
      (encPair encUnary encUnary) (encList encDatalogRule) :=
    ((ComputableInPolyTime.cons encDatalogRule).comp
      ((poly_mkNeqDir 0 1).prod
        ((poly_singleton encDatalogRule).comp (poly_mkNeqDir 1 0)))).of_enc_eq
      fun _ => rfl
  exact (ComputableInPolyTime.flatMapWith (encP := encUnary) (encA := encUnary)
    (encB := encDatalogRule) hpair ComputableInPolyTime.id'
    ComputableInPolyTime.range).of_enc_eq fun _ => rfl

private theorem poly_mkInitRules (tbl : TMTable) :
    ComputableInPolyTime (mkInitRules tbl) encUnary encDatalogProgram := by
  have hB : ComputableInPolyTime (fun B : ℕ => B) encUnary encUnary := ComputableInPolyTime.id'
  have hB1 := ComputableInPolyTime.unary_sub.comp
    (hB.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hzero := ComputableInPolyTime.replicate (encA := encTerm) hB
    (ComputableInPolyTime.const (encOut := encTerm) (Term.const 0))
  have hrep := ComputableInPolyTime.replicate (encA := encTerm) hB1
    (ComputableInPolyTime.const (encOut := encTerm) (Term.const 0))
  have hone := (ComputableInPolyTime.cons encTerm).comp
    ((ComputableInPolyTime.const (encOut := encTerm) (Term.const 1)).prod hrep)
  have hoff := (ComputableInPolyTime.listAppend encTerm).comp
    (hrep.prod (ComputableInPolyTime.const (encOut := encList encTerm) [Term.const 1]))
  have hpVec := poly_varVec_constBlock 0
  have hrS := poly_rule_mk.comp
    ((poly_atom_mk.comp
      ((poly_pred1B (20 + 4 * tbl.kT + 3 * tbl.q0 + 0)).prod hzero)).prod
      (ComputableInPolyTime.const (encOut := encList encLiteral) []))
  have hrIn := poly_rule_mk.comp
    ((poly_atom_mk.comp
      ((poly_pred2B 13).prod
        ((ComputableInPolyTime.listAppend encTerm).comp (hzero.prod hone)))).prod
      (ComputableInPolyTime.const (encOut := encList encLiteral) []))
  have hrWH := poly_constList_map (List.range tbl.kT)
    (fun i B => DatalogRule.mk ⟨pWHead B i, List.replicate B (Term.const 0) ++
      (List.replicate (B - 1) (Term.const 0) ++ [Term.const 1])⟩ [])
    fun i _ =>
      (poly_rule_mk.comp
        ((poly_atom_mk.comp
          ((poly_pred2B (20 + i)).prod
            ((ComputableInPolyTime.listAppend encTerm).comp (hzero.prod hoff)))).prod
          (ComputableInPolyTime.const (encOut := encList encLiteral) []))).of_enc_eq fun _ => rfl
  have hrWT := poly_constList_map (List.range tbl.kT)
    (fun i B => DatalogRule.mk
      ⟨pWTape B tbl.kT i 0, List.replicate B (Term.const 0) ++ varVec B 0⟩
      (bitLits (varVec B 0)))
    fun i _ =>
      (poly_rule_mk.comp
        ((poly_atom_mk.comp
          ((poly_pred2B (20 + tbl.kT + 3 * i + 0)).prod
            ((ComputableInPolyTime.listAppend encTerm).comp (hzero.prod hpVec)))).prod
          (poly_bitLits.comp hpVec))).of_enc_eq fun _ => rfl
  exact ((ComputableInPolyTime.cons encDatalogRule).comp
    (hrS.prod ((ComputableInPolyTime.cons encDatalogRule).comp
      (hrIn.prod
        ((ComputableInPolyTime.listAppend encDatalogRule).comp (hrWH.prod hrWT)))))).of_enc_eq
    fun _ => rfl

private theorem poly_mkRowRules (kT : ℕ) (row : TMTransRow) :
    ComputableInPolyTime (fun B => mkRowRules kT B row) encUnary encDatalogProgram := by
  have hbase : ComputableInPolyTime
      (fun B : ℕ =>
        [ Literal.mk true ⟨pSucc B, varVec B 0 ++ varVec B 1⟩,
          ⟨true, ⟨pState B kT row.q row.out, varVec B 0⟩⟩,
          ⟨true, ⟨pInHead B, varVec B 0 ++ varVec B 2⟩⟩,
          ⟨true, ⟨pInSym B row.inSym, varVec B 2⟩⟩,
          ⟨true, ⟨pInNext B row.inMove, varVec B 2 ++ varVec B 3⟩⟩ ])
      encUnary (encList encLiteral) := by
    have l1 := poly_posLit_two (pSucc ·) (poly_pred2B 11) 0 1
    have l2 := poly_posLit_one (pState · kT row.q row.out)
      (poly_pred1B (20 + 4 * kT + 3 * row.q + row.out)) 0
    have l3 := poly_posLit_two (pInHead ·) (poly_pred2B 13) 0 2
    have l4 := poly_posLit_one (pInSym · row.inSym) (poly_pred1B (1 + row.inSym)) 2
    have l5 := poly_posLit_two (pInNext · row.inMove) (poly_pred2B (4 + row.inMove)) 2 3
    exact ((ComputableInPolyTime.cons encLiteral).comp (l1.prod
      ((ComputableInPolyTime.cons encLiteral).comp (l2.prod
        ((ComputableInPolyTime.cons encLiteral).comp (l3.prod
          ((ComputableInPolyTime.cons encLiteral).comp (l4.prod
            ((poly_singleton encLiteral).comp l5))))))))).of_enc_eq fun _ => rfl
  have hwork : ComputableInPolyTime
      (fun B : ℕ => (List.range kT).flatMap fun i =>
        let rSym := row.wReads.getD i 0
        let mv := row.wMoves.getD i 1
        let common : List Literal :=
          [ ⟨true, ⟨pWHead B i, varVec B 0 ++ varVec B (4 + 2 * i)⟩⟩,
            ⟨true, ⟨pWTape B kT i rSym, varVec B 0 ++ varVec B (4 + 2 * i)⟩⟩ ]
        if mv == 2 then
          common ++ [⟨true, ⟨pSucc B, varVec B (4 + 2 * i) ++ varVec B (4 + 2 * i + 1)⟩⟩]
        else if mv == 0 then
          common ++ [⟨true, ⟨pSucc B, varVec B (4 + 2 * i + 1) ++ varVec B (4 + 2 * i)⟩⟩]
        else common)
      encUnary (encList encLiteral) := by
    refine poly_constList_flatMap (List.range kT) _ fun i _ => ?_
    have hc : ComputableInPolyTime
        (fun B : ℕ =>
          [ Literal.mk true ⟨pWHead B i, varVec B 0 ++ varVec B (4 + 2 * i)⟩,
            ⟨true, ⟨pWTape B kT i (row.wReads.getD i 0), varVec B 0 ++ varVec B (4 + 2 * i)⟩⟩ ])
        encUnary (encList encLiteral) :=
      ((ComputableInPolyTime.cons encLiteral).comp
        ((poly_posLit_two (pWHead · i) (poly_pred2B (20 + i)) 0 (4 + 2 * i)).prod
          ((poly_singleton encLiteral).comp
            (poly_posLit_two (pWTape · kT i (row.wReads.getD i 0))
              (poly_pred2B (20 + kT + 3 * i + row.wReads.getD i 0)) 0 (4 + 2 * i))))).of_enc_eq
        fun _ => rfl
    by_cases h2 : (row.wMoves.getD i 1 == 2) = true
    · simp only [h2, ↓reduceIte]
      exact ((ComputableInPolyTime.listAppend encLiteral).comp
        (hc.prod ((poly_singleton encLiteral).comp
          (poly_posLit_two (pSucc ·) (poly_pred2B 11) (4 + 2 * i) (4 + 2 * i + 1))))).of_enc_eq
        fun _ => rfl
    · simp only [h2]
      by_cases h0 : (row.wMoves.getD i 1 == 0) = true
      · simp only [h0, ↓reduceIte]
        exact ((ComputableInPolyTime.listAppend encLiteral).comp
          (hc.prod ((poly_singleton encLiteral).comp
            (poly_posLit_two (pSucc ·) (poly_pred2B 11) (4 + 2 * i + 1) (4 + 2 * i))))).of_enc_eq
          fun _ => rfl
      · simp only [h0]; exact hc
  have hbody := (ComputableInPolyTime.listAppend encLiteral).comp (hbase.prod hwork)
  have hrS := poly_rule_mk.comp
    ((poly_atom_mk.comp
      ((poly_pred1B (20 + 4 * kT + 3 * row.nextQ + row.nextOut)).prod
        (poly_varVec_constBlock 1))).prod hbody)
  have hrIn := poly_rule_mk.comp
    ((poly_atom_mk.comp
      ((poly_pred2B 13).prod ((ComputableInPolyTime.listAppend encTerm).comp
        ((poly_varVec_constBlock 1).prod (poly_varVec_constBlock 3))))).prod hbody)
  have hrWH := poly_constList_map (List.range kT)
    (fun i B => DatalogRule.mk
      ⟨pWHead B i, varVec B 1 ++
        (if row.wMoves.getD i 1 == 1 then varVec B (4 + 2 * i) else varVec B (4 + 2 * i + 1))⟩
      _)
    fun i _ => by
      have hvec : ComputableInPolyTime
          (fun B : ℕ =>
            if row.wMoves.getD i 1 == 1 then varVec B (4 + 2 * i) else varVec B (4 + 2 * i + 1))
          encUnary (encList encTerm) := by
        split_ifs
        · exact poly_varVec_constBlock (4 + 2 * i)
        · exact poly_varVec_constBlock (4 + 2 * i + 1)
      exact (poly_rule_mk.comp
        ((poly_atom_mk.comp
          ((poly_pred2B (20 + i)).prod
            ((ComputableInPolyTime.listAppend encTerm).comp
              ((poly_varVec_constBlock 1).prod hvec)))).prod hbody)).of_enc_eq fun _ => rfl
  have hrWT := poly_constList_map (List.range kT)
    (fun i B => DatalogRule.mk
      ⟨pWTape B kT i (row.wWrites.getD i 0), varVec B 1 ++ varVec B (4 + 2 * i)⟩ _)
    fun i _ =>
      (poly_rule_mk.comp
        ((poly_atom_mk.comp
          ((poly_pred2B (20 + kT + 3 * i + row.wWrites.getD i 0)).prod
            ((ComputableInPolyTime.listAppend encTerm).comp
              ((poly_varVec_constBlock 1).prod (poly_varVec_constBlock (4 + 2 * i)))))).prod
          hbody)).of_enc_eq fun _ => rfl
  exact ((ComputableInPolyTime.cons encDatalogRule).comp
    (hrS.prod ((ComputableInPolyTime.cons encDatalogRule).comp
      (hrIn.prod
        ((ComputableInPolyTime.listAppend encDatalogRule).comp (hrWH.prod hrWT)))))).of_enc_eq
    fun _ => rfl

private theorem poly_mkInertiaRules (kT : ℕ) :
    ComputableInPolyTime (mkInertiaRules kT) encUnary encDatalogProgram := by
  refine (poly_constList_flatMap (List.range kT) _ fun i _ =>
    poly_constList_map (List.range 3) _ fun s _ => ?_).of_enc_eq fun _ => rfl
  have hhead := poly_atom_mk.comp
    ((poly_pred2B (20 + kT + 3 * i + s)).prod
      ((ComputableInPolyTime.listAppend encTerm).comp
        ((poly_varVec_constBlock 1).prod (poly_varVec_constBlock 2))))
  have l1 := poly_posLit_two (pSucc ·) (poly_pred2B 11) 0 1
  have l2 := poly_posLit_two (pWHead · i) (poly_pred2B (20 + i)) 0 3
  have l3 := poly_posLit_two (pNeq ·) (poly_pred2B 12) 2 3
  have l4 := poly_posLit_two (pWTape · kT i s) (poly_pred2B (20 + kT + 3 * i + s)) 0 2
  have hbody := (ComputableInPolyTime.cons encLiteral).comp (l1.prod
    ((ComputableInPolyTime.cons encLiteral).comp (l2.prod
      ((ComputableInPolyTime.cons encLiteral).comp (l3.prod
        ((poly_singleton encLiteral).comp l4))))))
  exact (poly_rule_mk.comp (hhead.prod hbody)).of_enc_eq fun _ => rfl

private theorem poly_mkTMRules (tbl : TMTable) :
    ComputableInPolyTime (mkTMRules tbl) encUnary encDatalogProgram := by
  have hrows : ComputableInPolyTime (fun B => tbl.rows.flatMap (mkRowRules tbl.kT B))
      encUnary encDatalogProgram :=
    poly_constList_flatMap tbl.rows (fun row B => mkRowRules tbl.kT B row) fun row _ =>
      poly_mkRowRules tbl.kT row
  have hacc : ComputableInPolyTime (fun B => [mkAcceptRule tbl B])
      encUnary encDatalogProgram :=
    ((poly_singleton encDatalogRule).comp
      (poly_rule_mk.comp
        ((ComputableInPolyTime.const (encOut := encAtom) ⟨pAccept, []⟩).prod
          ((poly_singleton encLiteral).comp
            (poly_posLit_one (pState · tbl.kT tbl.numStates 1)
              (poly_pred1B (20 + 4 * tbl.kT + 3 * tbl.numStates + 1)) 0))))).of_enc_eq
      fun _ => rfl
  have h1 := (ComputableInPolyTime.listAppend encDatalogRule).comp
    (poly_mkSuccRules.prod poly_mkNeqRules)
  have h2 := (ComputableInPolyTime.listAppend encDatalogRule).comp
    (h1.prod (poly_mkInitRules tbl))
  have h3 := (ComputableInPolyTime.listAppend encDatalogRule).comp (h2.prod hrows)
  have h4 := (ComputableInPolyTime.listAppend encDatalogRule).comp
    (h3.prod (poly_mkInertiaRules tbl.kT))
  exact ((ComputableInPolyTime.listAppend encDatalogRule).comp
    (h4.prod hacc)).of_enc_eq fun _ => rfl

private theorem poly_tmBasePreds :
    ComputableInPolyTime tmBasePreds encUnary (encList encPredSym) := by
  have p0 := ComputableInPolyTime.const (encIn := encUnary) (encOut := encPredSym) pTMBit
  have p1 := poly_pred1B 1
  have p2 := poly_pred1B 2
  have p3 := poly_pred1B 3
  have p4 := poly_pred2B 4
  have p5 := poly_pred2B 5
  have p6 := poly_pred2B 6
  exact ((ComputableInPolyTime.cons encPredSym).comp (p0.prod
    ((ComputableInPolyTime.cons encPredSym).comp (p1.prod
      ((ComputableInPolyTime.cons encPredSym).comp (p2.prod
        ((ComputableInPolyTime.cons encPredSym).comp (p3.prod
          ((ComputableInPolyTime.cons encPredSym).comp (p4.prod
            ((ComputableInPolyTime.cons encPredSym).comp (p5.prod
              ((poly_singleton encPredSym).comp p6))))))))))))).of_enc_eq
    fun _ => rfl

private theorem poly_tmDerPreds (tbl : TMTable) :
    ComputableInPolyTime (tmDerPreds tbl) encUnary (encList encPredSym) := by
  have hhead : ComputableInPolyTime (fun B => [pAccept, pSucc B, pNeq B, pInHead B])
      encUnary (encList encPredSym) :=
    ((ComputableInPolyTime.cons encPredSym).comp
      ((ComputableInPolyTime.const (encOut := encPredSym) pAccept).prod
        ((ComputableInPolyTime.cons encPredSym).comp
          ((poly_pred2B 11).prod
            ((ComputableInPolyTime.cons encPredSym).comp
              ((poly_pred2B 12).prod
                ((poly_singleton encPredSym).comp (poly_pred2B 13)))))))).of_enc_eq
      fun _ => rfl
  have hwh := poly_constList_map (List.range tbl.kT) (fun i B => pWHead B i) fun i _ =>
    poly_pred2B (20 + i)
  have hwt := poly_constList_flatMap (List.range tbl.kT)
    (fun i B => (List.range 3).map fun s => pWTape B tbl.kT i s) fun i _ =>
      poly_constList_map (List.range 3) (fun s B => pWTape B tbl.kT i s) fun s _ =>
        poly_pred2B (20 + tbl.kT + 3 * i + s)
  have hst := poly_constList_flatMap (List.range (tbl.numStates + 1))
    (fun q B => (List.range 3).map fun out => pState B tbl.kT q out) fun q _ =>
      poly_constList_map (List.range 3) (fun out B => pState B tbl.kT q out) fun out _ =>
        poly_pred1B (20 + 4 * tbl.kT + 3 * q + out)
  have h1 := (ComputableInPolyTime.listAppend encPredSym).comp (hhead.prod hwh)
  have h2 := (ComputableInPolyTime.listAppend encPredSym).comp (h1.prod hwt)
  exact ((ComputableInPolyTime.listAppend encPredSym).comp (h2.prod hst)).of_enc_eq fun _ => rfl

private theorem poly_mkTMInit :
    ComputableInPolyTime (fun p : ℕ × List Bool => mkTMInit p.1 p.2)
      (encPair encUnary encBits) encState := by
  let eIn := encPair encUnary encBits
  let eQ := encPair eIn encUnary
  have hB := ComputableInPolyTime.fst encUnary encBits
  have hw := ComputableInPolyTime.snd encUnary encBits
  have hn := ComputableInPolyTime.length_bits.comp hw
  have hn2 := ComputableInPolyTime.unary_add.comp
    (hn.prod (ComputableInPolyTime.const (encOut := encUnary) 2))
  have hrange := ComputableInPolyTime.range.comp hn2
  have hinSymAtom : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ => GroundAtom.mk (pInSym q.1.1 (inputSymAt q.1.2 q.2))
        (natBits q.1.1 q.2)) eQ encGroundAtom := by
    have hq1 := ComputableInPolyTime.fst eIn encUnary
    have hp := ComputableInPolyTime.snd eIn encUnary
    have hB' := hB.comp hq1
    have hw' := hw.comp hq1
    have hn' := hn.comp hq1
    have hp0 := ComputableInPolyTime.beq hp (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hple := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.unary_to_binary.comp hn')
        (ComputableInPolyTime.unary_to_binary.comp hp))
    have hp1 := ComputableInPolyTime.unary_sub.comp
      (hp.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
    have hbit := (ComputableInPolyTime.bitsGetD false).comp (hw'.prod hp1)
    have hsym := ComputableInPolyTime.ite hp0
      (ComputableInPolyTime.const (encOut := encUnary) 0)
      (ComputableInPolyTime.ite hple
        (ComputableInPolyTime.ite hbit
          (ComputableInPolyTime.const (encOut := encUnary) 2)
          (ComputableInPolyTime.const (encOut := encUnary) 1))
        (ComputableInPolyTime.const (encOut := encUnary) 0))
    have hid := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.const (encOut := encUnary) 1).prod hsym))
    have hpred := poly_predSym_mk.comp (hid.prod (ComputableInPolyTime.unary_to_binary.comp hB'))
    have hargs := poly_natBits.comp (hB'.prod hp)
    exact (poly_groundAtom_mk.comp (hpred.prod hargs)).of_enc_eq fun q => by
      congr 1; congr 1
      unfold pInSym inputSymAt
      simp only [Function.comp_apply, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  have hinSyms := ComputableInPolyTime.mapWith (encP := eIn) (encA := encUnary)
    (encB := encGroundAtom)
    (f := fun q : (ℕ × List Bool) × ℕ => GroundAtom.mk (pInSym q.1.1 (inputSymAt q.1.2 q.2))
      (natBits q.1.1 q.2))
    hinSymAtom ComputableInPolyTime.id' hrange
  have hinNextDir (d : ℕ) : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ =>
        GroundAtom.mk (pInNext q.1.1 d)
          (natBits q.1.1 q.2 ++ natBits q.1.1 (movePosNat q.1.2.length q.2 d)))
      eQ encGroundAtom := by
    have hq1 := ComputableInPolyTime.fst eIn encUnary
    have hp := ComputableInPolyTime.snd eIn encUnary
    have hB' := hB.comp hq1
    have hn' := hn.comp hq1
    have hn1 := ComputableInPolyTime.unary_add.comp
      (hn'.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
    have hnextP : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × ℕ => movePosNat q.1.2.length q.2 d) eQ encUnary := by
      unfold movePosNat
      by_cases h0 : (d == 0) = true
      · simp only [h0, ↓reduceIte]
        exact (ComputableInPolyTime.ite
          (ComputableInPolyTime.beq hp (ComputableInPolyTime.const (encOut := encUnary) 0))
          (ComputableInPolyTime.const (encOut := encUnary) 0)
          (ComputableInPolyTime.unary_sub.comp
            (hp.prod (ComputableInPolyTime.const (encOut := encUnary) 1)))).of_enc_eq
          fun _ => rfl
      · simp only [h0]
        by_cases h1 : (d == 1) = true
        · simp only [h1, ↓reduceIte]; exact hp
        · simp only [h1]
          have hlt := ComputableInPolyTime.binary_lt'
            (ComputableInPolyTime.unary_to_binary.comp hp)
            (ComputableInPolyTime.unary_to_binary.comp hn1)
          exact (ComputableInPolyTime.ite hlt
            (ComputableInPolyTime.unary_add.comp
              (hp.prod (ComputableInPolyTime.const (encOut := encUnary) 1)))
            hn1).of_enc_eq fun q => by
              congr 1
              simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    have hpred := (poly_pred2B (4 + d)).comp hB'
    have hargs := (ComputableInPolyTime.listAppend encNat).comp
      ((poly_natBits.comp (hB'.prod hp)).prod (poly_natBits.comp (hB'.prod hnextP)))
    exact (poly_groundAtom_mk.comp (hpred.prod hargs)).of_enc_eq fun _ => rfl
  have hinNext3 : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ => (List.range 3).map fun d =>
        GroundAtom.mk (pInNext q.1.1 d)
          (natBits q.1.1 q.2 ++ natBits q.1.1 (movePosNat q.1.2.length q.2 d)))
      eQ encState :=
    ((ComputableInPolyTime.cons encGroundAtom).comp ((hinNextDir 0).prod
      ((ComputableInPolyTime.cons encGroundAtom).comp ((hinNextDir 1).prod
        ((poly_singleton encGroundAtom).comp (hinNextDir 2)))))).of_enc_eq
      fun _ => rfl
  have hinNexts := ComputableInPolyTime.flatMapWith (encP := eIn) (encA := encUnary)
    (encB := encGroundAtom) hinNext3 ComputableInPolyTime.id' hrange
  have hbits := ComputableInPolyTime.const (encIn := eIn) (encOut := encState)
    [⟨pTMBit, [0]⟩, ⟨pTMBit, [1]⟩]
  exact ((ComputableInPolyTime.listAppend encGroundAtom).comp
    (((ComputableInPolyTime.listAppend encGroundAtom).comp (hbits.prod hinSyms)).prod
      hinNexts)).of_enc_eq fun _ => rfl

private theorem poly_unary_pow_const (k : ℕ) :
    ComputableInPolyTime (fun n : ℕ => n ^ k) encUnary encUnary := by
  induction k with
  | zero =>
    exact (ComputableInPolyTime.const (encOut := encUnary) 1).of_enc_eq fun n => by simp
  | succ k ih =>
    exact (ComputableInPolyTime.unary_mul.comp (ih.prod ComputableInPolyTime.id')).of_enc_eq
      fun n => congrArg encUnary (pow_succ n k)

/-- The reduction `w ↦ mkTMPDDLTask tbl (|w|^kExp + |w| + C) w` is polynomial-time computable. -/
theorem poly_mkTMPDDLTask (tbl : TMTable) (kExp C : ℕ) :
    ComputableInPolyTime (fun w : List Bool => mkTMPDDLTask tbl (w.length ^ kExp + w.length + C) w)
      encBits encPDDLTask := by
  have hn := ComputableInPolyTime.length_bits
  have hB := ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_add.comp (((poly_unary_pow_const kExp).comp hn).prod hn)).prod
      (ComputableInPolyTime.const (encOut := encUnary) C))
  have hrules := (poly_mkTMRules tbl).comp hB
  have hdom : ComputableInPolyTime
      (fun w : List Bool => (mkTMPDDLTask tbl (w.length ^ kExp + w.length + C) w).domain)
      encBits encPDDLDomain :=
    ((poly_tmBasePreds.comp hB).prod
      (((poly_tmDerPreds tbl).comp hB).prod
        ((ComputableInPolyTime.const (encOut := encList encPDDLAction) []).prod
          (hrules.prod
            ((ComputableInPolyTime.const (encOut := encNat) 1).prod
              (ComputableInPolyTime.const (encOut := encList (encPair encPredSym encNat)) []))))))
      |>.of_enc_eq fun _ => rfl
  have hinit := poly_mkTMInit.comp (hB.prod ComputableInPolyTime.id')
  exact (hdom.prod
    ((ComputableInPolyTime.const (encOut := encList encNat) [0, 1]).prod
      (hinit.prod
        (ComputableInPolyTime.const (encOut := encFOFormula)
          (FOFormula.atom ⟨pAccept, []⟩))))).of_enc_eq fun _ => rfl

/-! ### Well-Formedness of `mkTMPDDLTask` -/

/-- Every task produced by `mkTMPDDLTask` from a valid `TMTable` is well-formed. -/
theorem mkTMPDDLTask_wellFormed (tbl : TMTable) (B : ℕ) (w : List Bool)
    (hq0 : tbl.q0 < tbl.numStates)
    (hrows : ∀ row ∈ tbl.rows, row.nextQ ≤ tbl.numStates ∧ row.nextOut < 3 ∧
      ∀ i < tbl.kT, row.wWrites.getD i 0 < 3) :
    (mkTMPDDLTask tbl B w).WellFormed := by
  have hdisj : ∀ p ∈ tmBasePreds B, p ∉ tmDerPreds tbl B := by
    intro p hp hder
    have hlt : p.id < 7 := by
      simp only [tmBasePreds, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [pTMBit, pInSym, pInNext]
    have hge : 10 ≤ p.id := by
      simp only [tmDerPreds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_flatMap, List.mem_range] at hder
      rcases hder with (((rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) |
        ⟨_, _, _, _, rfl⟩ <;> simp [pAccept, pSucc, pNeq, pInHead, pWHead, pWTape, pState] <;> omega
    omega
  have hmemDer_state : ∀ q out, q ≤ tbl.numStates → out < 3 →
      pState B tbl.kT q out ∈ tmDerPreds tbl B := fun q out hq ho => by
    simp only [tmDerPreds, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    exact Or.inr ⟨q, by omega, out, ho, rfl⟩
  have hmemDer_wHead : ∀ i, i < tbl.kT → pWHead B i ∈ tmDerPreds tbl B := fun i hi => by
    simp only [tmDerPreds, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))
  have hmemDer_wTape : ∀ i s, i < tbl.kT → s < 3 → pWTape B tbl.kT i s ∈ tmDerPreds tbl B :=
    fun i s hi hs => by
      simp only [tmDerPreds, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨i, hi, s, hs, rfl⟩)
  have htermBin : ∀ t : Term, (∀ c, t = Term.const c → c = 0 ∨ c = 1) →
      ∀ c ∈ t.consts, c ∈ ([0, 1] : List ℕ).toFinset := by
    intro t ht c hc
    cases t with
    | var _ => simp [Term.consts_eq1] at hc
    | const k =>
      simp only [Term.consts_eq2, Finset.mem_singleton] at hc
      subst hc
      rcases ht c rfl with rfl | rfl <;> simp
  have hatomBin : ∀ a : Atom, (∀ t ∈ a.args, ∀ c, t = Term.const c → c = 0 ∨ c = 1) →
      a.consts ⊆ ([0, 1] : List ℕ).toFinset := by
    intro a ha c hc
    simp only [Atom.consts_def] at hc
    have hfold : ∀ (ts : List Term), c ∈ ts.foldr (fun t acc => t.consts ∪ acc) ∅ →
        ∃ t ∈ ts, c ∈ t.consts := by
      intro ts; induction ts with
      | nil => simp
      | cons t ts ih =>
        intro h
        rw [List.foldr_cons, Finset.mem_union] at h
        rcases h with h1 | h2
        · exact ⟨t, List.mem_cons_self, h1⟩
        · obtain ⟨t', ht', hc'⟩ := ih h2; exact ⟨t', List.mem_cons_of_mem _ ht', hc'⟩
    obtain ⟨t, ht, hct⟩ := hfold a.args hc
    exact htermBin t (ha t ht) c hct
  have hvarVec_noConst : ∀ B bl t, t ∈ varVec B bl → ∀ c, t = Term.const c → c = 0 ∨ c = 1 := by
    intro B bl t ht c hc
    rcases List.mem_map.mp ht with ⟨_, _, h⟩; rw [hc] at h; cases h
  have hbitLits_bin : ∀ ts, (∀ t ∈ ts, ∀ c, t = Term.const c → c = 0 ∨ c = 1) →
      ∀ l ∈ bitLits ts, l.atom.consts ⊆ ([0, 1] : List ℕ).toFinset := by
    intro ts hts l hl
    rcases List.mem_map.mp hl with ⟨t, ht, rfl⟩
    exact hatomBin _ fun t' ht' => by
      simp only [List.mem_singleton] at ht'; subst ht'; exact hts t' ht
  have hdomWF : (mkTMPDDLTask tbl B w).domain.WellFormed := by
    refine ⟨hdisj, fun a ha => by simp [mkTMPDDLTask] at ha, ?_, ?_, ?_, ?_⟩
    · intro r hr
      simp only [mkTMPDDLTask, mkTMRules, List.mem_append, List.mem_singleton] at hr
      rcases hr with (((((h1 | h2) | h3) | h4) | h5) | rfl)
      · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; simp [mkTMPDDLTask, tmDerPreds]
      · rcases List.mem_flatMap.mp h2 with ⟨_, _, h2'⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2'
        rcases h2' with rfl | rfl <;> simp [mkTMPDDLTask, tmDerPreds]
      · simp only [mkInitRules, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at h3
        rcases h3 with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · exact hmemDer_state tbl.q0 0 (by omega) (by omega)
        · simp [mkTMPDDLTask, tmDerPreds]
        · exact hmemDer_wHead i hi
        · exact hmemDer_wTape i 0 hi (by omega)
      · rcases List.mem_flatMap.mp h4 with ⟨row, hrow, hr'⟩
        have ⟨hnq, hno, hnw⟩ := hrows row hrow
        simp only [mkRowRules, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hr'
        rcases hr' with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · exact hmemDer_state row.nextQ row.nextOut hnq hno
        · simp [mkTMPDDLTask, tmDerPreds]
        · exact hmemDer_wHead i hi
        · exact hmemDer_wTape i _ hi (hnw i hi)
      · rcases List.mem_flatMap.mp h5 with ⟨i, hi, h5'⟩
        rcases List.mem_map.mp h5' with ⟨s, hs, rfl⟩
        exact hmemDer_wTape i s (List.mem_range.mp hi) (List.mem_range.mp hs)
      · simp [mkTMPDDLTask, mkAcceptRule, tmDerPreds]
    · intro r _; simp [mkTMPDDLTask, PDDLDomain.stratum_def]
    · intro r _ l _ _; simp [mkTMPDDLTask, PDDLDomain.stratum_def]
    · intro r hr l hl hneg
      exfalso
      simp only [mkTMPDDLTask, mkTMRules, List.mem_append, List.mem_singleton] at hr
      rcases hr with (((((h1 | h2) | h3) | h4) | h5) | rfl)
      · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; simp at hneg
      · rcases List.mem_flatMap.mp h2 with ⟨_, _, h2'⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2'
        rcases h2' with rfl | rfl <;> (rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; simp at hneg)
      · simp only [mkInitRules, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at h3
        rcases h3 with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · simp at hl
        · simp at hl
        · simp at hl
        · rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; simp at hneg
      · rcases List.mem_flatMap.mp h4 with ⟨row, _, hr'⟩
        have hbodyPos : ∀ l ∈ mkRowBody tbl.kT B row, l.pos = true := by
          intro l' hl'
          simp only [mkRowBody, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, List.mem_flatMap, List.mem_range] at hl'
          rcases hl' with (rfl | rfl | rfl | rfl | rfl) | ⟨i, _, hwi⟩
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · split_ifs at hwi <;>
              (simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hwi;
               rcases hwi with (rfl | rfl) | rfl <;> rfl)
        simp only [mkRowRules, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hr'
        rcases hr' with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
          exact absurd (hbodyPos l hl) (by rw [hneg]; decide)
      · rcases List.mem_flatMap.mp h5 with ⟨_, _, h5'⟩
        rcases List.mem_map.mp h5' with ⟨_, _, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> simp at hneg
      · simp only [mkAcceptRule, List.mem_singleton] at hl; subst hl; simp at hneg
  refine ⟨hdomWF, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have hfoldR : ∀ (R : DatalogProgram), c ∈ R.consts → ∃ r ∈ R, c ∈ r.consts := by
      intro R; induction R with
      | nil => simp [DatalogProgram.consts_def]
      | cons r rs ih =>
        intro h; simp only [DatalogProgram.consts_def, List.foldr_cons, Finset.mem_union] at h
        rcases h with h1 | h2
        · exact ⟨r, List.mem_cons_self, h1⟩
        · obtain ⟨r', hr', hc'⟩ := ih h2; exact ⟨r', List.mem_cons_of_mem _ hr', hc'⟩
    obtain ⟨r, hr, hcr⟩ := hfoldR _ hc
    have hrSub : ∀ r : DatalogRule,
        r.head.consts ⊆ ([0, 1] : List ℕ).toFinset →
        (∀ l ∈ r.body, l.atom.consts ⊆ ([0, 1] : List ℕ).toFinset) →
        r.consts ⊆ ([0, 1] : List ℕ).toFinset := by
      intro r hh hb x hx
      simp only [DatalogRule.consts_def, Finset.mem_union] at hx
      rcases hx with h1 | h2
      · exact hh h1
      · have hfb : ∀ (ls : List Literal), x ∈ ls.foldr (fun l acc => l.atom.consts ∪ acc) ∅ →
            ∃ l ∈ ls, x ∈ l.atom.consts := by
          intro ls; induction ls with
          | nil => simp
          | cons l ls ih =>
            intro h; rw [List.foldr_cons, Finset.mem_union] at h
            rcases h with h1 | h2
            · exact ⟨l, List.mem_cons_self, h1⟩
            · obtain ⟨l', hl', hx'⟩ := ih h2; exact ⟨l', List.mem_cons_of_mem _ hl', hx'⟩
        obtain ⟨l, hl, hxl⟩ := hfb r.body h2
        exact hb l hl hxl
    suffices hsub : r.consts ⊆ ([0, 1] : List ℕ).toFinset from hsub hcr
    simp only [mkTMPDDLTask, mkTMRules, List.mem_append, List.mem_singleton] at hr
    rcases hr with (((((h1 | h2) | h3) | h4) | h5) | rfl)
    · rcases List.mem_map.mp h1 with ⟨j, _, rfl⟩
      refine hrSub _ (hatomBin _ fun t ht => ?_) (hbitLits_bin _ fun t ht k hk => by
        rcases List.mem_map.mp ht with ⟨_, _, h⟩; rw [hk] at h; cases h)
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.mem_map] at ht
      rcases ht with (⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩) | (⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩) <;>
        intro k hk <;> cases hk <;> simp
    · rcases List.mem_flatMap.mp h2 with ⟨j, _, h2'⟩
      have hdir : ∀ a b : ℕ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
          (let xVec := (List.range B).map fun i => if i == j then Term.const a else Term.var i
           let yVec := (List.range B).map fun i =>
             if i == j then Term.const b else Term.var (B + i)
           let xVars := ((List.range B).filter fun i => i != j).map Term.var
           let yVars := ((List.range B).filter fun i => i != j).map fun i => Term.var (B + i)
           DatalogRule.mk ⟨pNeq B, xVec ++ yVec⟩ (bitLits (xVars ++ yVars))).consts ⊆
            ([0, 1] : List ℕ).toFinset := by
        intro a b ha hb
        refine hrSub _ (hatomBin _ fun t ht => ?_) (hbitLits_bin _ fun t ht k hk => by
          simp only [List.mem_append, List.mem_map] at ht
          rcases ht with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> (rw [hk] at h; cases h))
        simp only [List.mem_append, List.mem_map] at ht
        rcases ht with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;>
          (split_ifs <;> intro k hk <;> cases hk; assumption)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2'
      rcases h2' with rfl | rfl
      · exact hdir 0 1 (Or.inl rfl) (Or.inr rfl)
      · exact hdir 1 0 (Or.inr rfl) (Or.inl rfl)
    · simp only [mkInitRules, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at h3
      rcases h3 with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact hrSub _ (hatomBin _ fun t ht k hk => by
          rcases List.mem_replicate.mp ht with ⟨_, rfl⟩; cases hk; exact Or.inl rfl) (by simp)
      · exact hrSub _ (hatomBin _ fun t ht k hk => by
          simp only [List.mem_append, List.mem_replicate, List.mem_cons] at ht
          rcases ht with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;> cases hk <;> simp) (by simp)
      · exact hrSub _ (hatomBin _ fun t ht k hk => by
          simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at ht
          rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases hk <;> simp) (by simp)
      · exact hrSub _ (hatomBin _ fun t ht k hk => by
          rw [List.mem_append] at ht
          rcases ht with h0 | hv
          · rcases List.mem_replicate.mp h0 with ⟨_, rfl⟩; cases hk; exact Or.inl rfl
          · exact hvarVec_noConst B 0 t hv k hk)
          (hbitLits_bin _ fun t ht => hvarVec_noConst B 0 t ht)
    · rcases List.mem_flatMap.mp h4 with ⟨row, _, hr'⟩
      have hbodyC : ∀ l ∈ mkRowBody tbl.kT B row,
          l.atom.consts ⊆ ([0, 1] : List ℕ).toFinset := by
        intro l hl
        simp only [mkRowBody, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_flatMap, List.mem_range] at hl
        have h2v : ∀ p b₁ b₂,
            Atom.consts ⟨p, varVec B b₁ ++ varVec B b₂⟩ ⊆ ([0, 1] : List ℕ).toFinset :=
          fun p b₁ b₂ => hatomBin _ fun t ht => by
            rw [List.mem_append] at ht
            rcases ht with h | h <;> exact hvarVec_noConst _ _ t h
        have h1v : ∀ p b₁, Atom.consts ⟨p, varVec B b₁⟩ ⊆ ([0, 1] : List ℕ).toFinset :=
          fun p b₁ => hatomBin _ fun t ht => hvarVec_noConst _ _ t ht
        rcases hl with (rfl | rfl | rfl | rfl | rfl) | ⟨i, _, hwi⟩
        · exact h2v _ _ _
        · exact h1v _ _
        · exact h2v _ _ _
        · exact h1v _ _
        · exact h2v _ _ _
        · split_ifs at hwi <;>
            (simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hwi;
             rcases hwi with (rfl | rfl) | rfl <;> exact h2v _ _ _)
      simp only [mkRowRules, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hr'
      rcases hr' with rfl | rfl | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
      · exact hrSub _ (hatomBin _ fun t ht => hvarVec_noConst _ _ t ht) hbodyC
      · exact hrSub _ (hatomBin _ fun t ht => by
          rw [List.mem_append] at ht; rcases ht with h | h <;> exact hvarVec_noConst _ _ t h) hbodyC
      · exact hrSub _ (hatomBin _ fun t ht => by
          rw [List.mem_append] at ht
          rcases ht with h | h
          · exact hvarVec_noConst _ _ t h
          · split_ifs at h <;> exact hvarVec_noConst _ _ t h) hbodyC
      · exact hrSub _ (hatomBin _ fun t ht => by
          rw [List.mem_append] at ht; rcases ht with h | h <;> exact hvarVec_noConst _ _ t h) hbodyC
    · rcases List.mem_flatMap.mp h5 with ⟨i, _, h5'⟩
      rcases List.mem_map.mp h5' with ⟨s, _, rfl⟩
      have h2v : ∀ p b₁ b₂,
          Atom.consts ⟨p, varVec B b₁ ++ varVec B b₂⟩ ⊆ ([0, 1] : List ℕ).toFinset :=
        fun p b₁ b₂ => hatomBin _ fun t ht => by
          rw [List.mem_append] at ht; rcases ht with h | h <;> exact hvarVec_noConst _ _ t h
      refine hrSub _ (h2v _ _ _) fun l hl => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> exact h2v _ _ _
    · refine hrSub _ (by simp [mkAcceptRule, Atom.consts_def]) fun l hl => ?_
      simp only [mkAcceptRule, List.mem_singleton] at hl; subst hl
      exact hatomBin _ fun t ht => hvarVec_noConst _ _ t ht
  · intro c hc
    simp only [State.adom_def, mkTMPDDLTask] at hc
    have had : ∀ (I : State), c ∈ I.adom → ∃ a ∈ I, c ∈ a.args := by
      intro I; induction I with
      | nil => simp [State.adom_def]
      | cons a as ih =>
        intro h; simp only [State.adom_def, List.foldr_cons, Finset.mem_union,
          List.mem_toFinset] at h
        rcases h with h1 | h2
        · exact ⟨a, List.mem_cons_self, h1⟩
        · obtain ⟨a', ha', hc'⟩ := ih h2; exact ⟨a', List.mem_cons_of_mem _ ha', hc'⟩
    obtain ⟨a, ha, hca⟩ := had _ hc
    simp only [mkTMInit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatMap] at ha
    rcases ha with ((rfl | rfl) | ⟨p, _, rfl⟩) | ⟨p, _, d, _, rfl⟩
    · simp only [List.mem_singleton] at hca; subst hca; simp [mkTMPDDLTask]
    · simp only [List.mem_singleton] at hca; subst hca; simp [mkTMPDDLTask]
    · rcases natBits_mem_bin B p c hca with rfl | rfl <;> simp [mkTMPDDLTask]
    · rw [List.mem_append] at hca
      rcases hca with h1 | h2
      · rcases natBits_mem_bin B p c h1 with rfl | rfl <;> simp [mkTMPDDLTask]
      · rcases natBits_mem_bin B _ c h2 with rfl | rfl <;> simp [mkTMPDDLTask]
  · simp [mkTMPDDLTask, FOFormula.consts_eq3, Atom.consts_def]
  · intro a ha
    simp only [mkTMPDDLTask, mkTMInit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatMap, List.mem_range] at ha
    rcases ha with ((rfl | rfl) | ⟨p, _, rfl⟩) | ⟨p, _, d, hd, rfl⟩
    · simp [mkTMPDDLTask, tmBasePreds]
    · simp [mkTMPDDLTask, tmBasePreds]
    · unfold inputSymAt
      split_ifs <;> simp [mkTMPDDLTask, tmBasePreds]
    · interval_cases d <;> simp [mkTMPDDLTask, tmBasePreds]

theorem outStatus_eq3 :
    ∀ (x : List Bool), (x = [] → False) → (x = [true] → False) → outStatus x = 2 :=
  outStatus.eq_3

end Papers.arxiv_2203_09361
