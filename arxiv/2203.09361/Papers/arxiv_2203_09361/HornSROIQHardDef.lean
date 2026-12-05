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

public import Papers.arxiv_2203_09361.HornSROIQDef
public import Papers.arxiv_2203_09361.PDDLComplexity
import Mathlib.Tactic.Linarith

/-!
# Horn-SROIQ 2ExpTime-Hardness Reduction Construction

This module constructs the uniform polynomial-time reduction from an arbitrary space-bounded
alternating Turing machine (`MultiTapeATM`) to 1-step Horn-$\mathcal{SROIQ}$ eKAB planning
(`mkATMSROIQDomain`, `mkATMSROIQTask`), using only a single unary instance query (IQ) precondition
`cAcc(x)` and a strictly acyclic Horn-$\mathcal{SROIQ}$ TBox (no functionality axioms, no nominals,
no bottom). It proves:
- Well-formedness and strict acyclicity of the generated `HornSROIQTBox` (`mkATMSROIQTBox_wf`),
- Polynomial-time computability of the domain, initial state, and full task encodings
  (`poly_mkATMSROIQDomain`, `poly_mkATMSROIQInit`, `poly_mkATMSROIQTask`),
- Polynomial size bound on the uniform domain family `Δ_n` depending only on `n = |w|`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM Cslib.Complexity

/-! ### Compiled ATM Transition Table -/

/-- One row of an alternating Turing machine's transition table (covering both moves `false` and
`true` from `(q, out, inSym, wReads)`). -/
structure ATMRow where
  /-- Unique row index `0 ≤ rowIdx < rows.length`. -/
  rowIdx : ℕ
  /-- Current control state index `< numStates`. -/
  q : ℕ
  /-- Current output-class index (`0 = []`, `1 = [true]`, `2 = other`). -/
  out : ℕ
  /-- Current input symbol index (`0 = none`, `1 = some false`, `2 = some true`). -/
  inSym : ℕ
  /-- Current work-tape read symbol indices (length `kT`, entries `< 3`). -/
  wReads : List ℕ
  /-- Next state index for coin `false` (`numStates` = halted). -/
  nextQ0 : ℕ
  /-- Next output-class index for coin `false`. -/
  nextOut0 : ℕ
  /-- Input head move index for coin `false` (`0 = -1`, `1 = 0`, `2 = +1`). -/
  inMove0 : ℕ
  /-- Work-tape written symbol indices for coin `false`. -/
  wWrites0 : List ℕ
  /-- Work-tape head move indices for coin `false`. -/
  wMoves0 : List ℕ
  /-- Next state index for coin `true` (`numStates` = halted). -/
  nextQ1 : ℕ
  /-- Next output-class index for coin `true`. -/
  nextOut1 : ℕ
  /-- Input head move index for coin `true`. -/
  inMove1 : ℕ
  /-- Work-tape written symbol indices for coin `true`. -/
  wWrites1 : List ℕ
  /-- Work-tape head move indices for coin `true`. -/
  wMoves1 : List ℕ
  deriving DecidableEq, Repr

/-- Next control-state index of transition row `r` on coin branch `b`. -/
@[expose] def ATMRow.nextQ (r : ATMRow) (b : Bool) : ℕ := if b then r.nextQ1 else r.nextQ0
/-- Next output-class index of transition row `r` on coin branch `b`. -/
@[expose] def ATMRow.nextOut (r : ATMRow) (b : Bool) : ℕ := if b then r.nextOut1 else r.nextOut0
/-- Input head move index of transition row `r` on coin branch `b`. -/
@[expose] def ATMRow.inMove (r : ATMRow) (b : Bool) : ℕ := if b then r.inMove1 else r.inMove0
/-- Work-tape written symbol indices of transition row `r` on coin branch `b`. -/
@[expose] def ATMRow.wWrites (r : ATMRow) (b : Bool) : List ℕ :=
  if b then r.wWrites1 else r.wWrites0
/-- Work-tape head move indices of transition row `r` on coin branch `b`. -/
@[expose] def ATMRow.wMoves (r : ATMRow) (b : Bool) : List ℕ :=
  if b then r.wMoves1 else r.wMoves0

/-- Finite compiled description of an alternating multi-tape Turing machine. -/
structure ATMTable where
  /-- Number of work tapes. -/
  kT : ℕ
  /-- Number of control states. -/
  numStates : ℕ
  /-- Initial control state index (`< numStates`). -/
  initQ : ℕ
  /-- Whether each state `q < numStates` is universal. -/
  isUniv : List Bool
  /-- Compiled transition rows. -/
  rows : List ATMRow
  deriving DecidableEq, Repr

/-- Decode a symbol index in `{0, 1, 2}` back to `Option Bool`. -/
@[expose] def idxToOptBool : ℕ → Option Bool
  | 1 => some false
  | 2 => some true
  | _ => none

theorem idxToOptBool_optBoolIdx (o : Option Bool) : idxToOptBool (optBoolIdx o) = o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

theorem idxToOptBool_inputSymAt (w : List Bool) (p : Fin (w.length + 2)) :
    idxToOptBool (inputSymAt w p.val) =
      (if p.val = 0 then none else w[p.val - 1]?) := by
  dsimp only [inputSymAt_def]
  cases h : p.val with
  | zero => simp [idxToOptBool]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hm : m < w.length
    · rw [List.getElem?_eq_getElem hm]
      cases hw : w[m] <;> simp [hm, hw, idxToOptBool]
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hm)]
      simp [hm, idxToOptBool]

/-- All `kT`-tuples of work-tape symbol indices in `{0, 1, 2}`. -/
@[expose] def allWReads : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range 3).flatMap fun s => (allWReads k).map fun rest => s :: rest

/-- Compile a finite-state `MultiTapeATM` into an `ATMTable`. -/
@[expose] noncomputable def compileATM {kT numStates : ℕ} {State : Type}
    (atm : MultiTapeATM kT Bool State) (eS : State ≃ Fin numStates) : ATMTable :=
  let allW := allWReads kT
  let rows : List ATMRow :=
    ((List.finRange numStates).flatMap fun q =>
      (List.range 3).flatMap fun out =>
        (List.range 3).flatMap fun inSym =>
          allW.map fun wReads =>
            let readFn : Fin kT → Option Bool := fun i => idxToOptBool (wReads.getD i.val 0)
            let act0 := atm.action (eS.symm q) (idxToOptBool inSym) readFn false
            let act1 := atm.action (eS.symm q) (idxToOptBool inSym) readFn true
            { rowIdx := 0
              q := q.val, out := out, inSym := inSym, wReads := wReads
              nextQ0 := match act0.state with | some q' => (eS q').val | none => numStates
              nextOut0 := stepOutStatus out act0.output
              inMove0 := signIdx act0.inputTape
              wWrites0 := (List.finRange kT).map fun i =>
                optBoolIdx ((act0.workTapes i).1.getD (readFn i))
              wMoves0 := (List.finRange kT).map fun i => signIdx (act0.workTapes i).2
              nextQ1 := match act1.state with | some q' => (eS q').val | none => numStates
              nextOut1 := stepOutStatus out act1.output
              inMove1 := signIdx act1.inputTape
              wWrites1 := (List.finRange kT).map fun i =>
                optBoolIdx ((act1.workTapes i).1.getD (readFn i))
              wMoves1 := (List.finRange kT).map fun i => signIdx (act1.workTapes i).2 })
  let indexedRows := rows.zipIdx.map fun p => { p.1 with rowIdx := p.2 }
  { kT := kT
    numStates := numStates
    initQ := (eS atm.toPTM.initial).val
    isUniv := (List.finRange numStates).map fun q => atm.universal (eS.symm q)
    rows := indexedRows }

/-! ### Tagged Concept and Role Identifiers -/

/-- Tagged concept identifier (`tag < 64`). -/
@[expose] def cId (tag idx : ℕ) : ℕ := tag + 64 * idx

/-- Tagged forward role identifier (`tag < 16`; always even so `invRole` is odd). -/
@[expose] def rId (tag idx : ℕ) : ℕ := 2 * (tag + 16 * idx)

theorem cId_inj {t₁ t₂ i₁ i₂ : ℕ} (ht₁ : t₁ < 64) (ht₂ : t₂ < 64)
    (h : cId t₁ i₁ = cId t₂ i₂) : t₁ = t₂ ∧ i₁ = i₂ := by
  unfold cId at h; omega

theorem rId_even (tag idx : ℕ) : rId tag idx % 2 = 0 := by
  unfold rId; omega

theorem invRole_rId (tag idx : ℕ) : invRole (rId tag idx) = rId tag idx + 1 := by
  dsimp only [invRole_def, rId]; simp

theorem rId_inj {t₁ t₂ i₁ i₂ : ℕ} (ht₁ : t₁ < 16) (ht₂ : t₂ < 16)
    (h : rId t₁ i₁ = rId t₂ i₂) : t₁ = t₂ ∧ i₁ = i₂ := by
  unfold rId at h; omega

theorem rId_ne_invRole_rId (t₁ t₂ i₁ i₂ : ℕ) : rId t₁ i₁ ≠ invRole (rId t₂ i₂) := by
  rw [invRole_rId]; unfold rId; omega

/-- Forward role ID for left (`0`) tape-tree children. -/
@[expose] def rLeft : ℕ := rId 0 0
/-- Forward role ID for right (`1`) tape-tree children. -/
@[expose] def rRight : ℕ := rId 1 0
/-- Forward role ID for configuration transition branch `b`. -/
@[expose] def rStep (b : Bool) : ℕ := rId 2 (if b then 1 else 0)
/-- Role-chain ID linking depth-`j` tape-tree nodes with equal addresses across branch `b`. -/
@[expose] def rSame (j : ℕ) (b : Bool) : ℕ := rId 3 (2 * j + if b then 1 else 0)
/-- Intermediate role-chain ID descending left at level `j` for branch `b`. -/
@[expose] def rMidL (j : ℕ) (b : Bool) : ℕ := rId 4 (2 * j + if b then 1 else 0)
/-- Intermediate role-chain ID descending right at level `j` for branch `b`. -/
@[expose] def rMidR (j : ℕ) (b : Bool) : ℕ := rId 5 (2 * j + if b then 1 else 0)
/-- Role-chain ID ascending `k` right edges in the tape tree. -/
@[expose] def rGoUpR (k : ℕ) : ℕ := rId 6 k
/-- Role-chain ID descending `k` left edges in the tape tree. -/
@[expose] def rGoDownL (k : ℕ) : ℕ := rId 7 k
/-- First bridge role-chain ID for connecting adjacent leaves at split height `k`. -/
@[expose] def rBridge1 (k : ℕ) : ℕ := rId 8 k
/-- Second bridge role-chain ID for connecting adjacent leaves at split height `k`. -/
@[expose] def rBridge2 (k : ℕ) : ℕ := rId 9 k
/-- Role-chain ID linking each tape-tree leaf to the immediately succeeding leaf. -/
@[expose] def rNext : ℕ := rId 10 0

/-- Rank function proving strict acyclicity of the Horn-$\mathcal{SROIQ}$ RBox. -/
@[expose] def atmRoleRank (B r : ℕ) : ℕ :=
  let half := r / 2
  let tag := half % 16
  let idx := half / 16
  if tag ≤ 2 then 0
  else if tag = 3 then 1 + 2 * (idx / 2)
  else if tag = 4 ∨ tag = 5 then 2 + 2 * (idx / 2)
  else if tag = 6 ∨ tag = 7 then idx
  else if tag = 8 then B + 1
  else if tag = 9 then B + 2
  else B + 3

theorem atmRoleRank_inv (B r : ℕ) : atmRoleRank B (invRole r) = atmRoleRank B r := by
  unfold atmRoleRank; rw [invRole_def]
  split_ifs with h
  · have : (r + 1) / 2 = r / 2 := by omega
    rw [this]
  · have : (r - 1) / 2 = r / 2 := by omega
    rw [this]

/-- Concept ID for the initial root individual holding the input word facts. -/
@[expose] def cInitRoot : ℕ := cId 0 0
/-- Concept ID for the initial ATM configuration node. -/
@[expose] def cInitNode : ℕ := cId 1 0
/-- Concept ID marking an ATM configuration node. -/
@[expose] def cCfg : ℕ := cId 2 0
/-- Concept ID marking a halted ATM configuration. -/
@[expose] def cHalted : ℕ := cId 3 0
/-- Concept ID marking an accepting ATM configuration. -/
@[expose] def cAcc : ℕ := cId 4 0
/-- Concept ID marking that branch `b` of a configuration leads to acceptance. -/
@[expose] def cHasAcc (b : Bool) : ℕ := cId 5 (if b then 1 else 0)
/-- Concept ID marking tape-tree depth `j`. -/
@[expose] def cLevel (j : ℕ) : ℕ := cId 6 j
/-- Concept ID placing initial work-tape heads on the leftmost path at depth `j`. -/
@[expose] def cInitHead (j : ℕ) : ℕ := cId 7 j
/-- Concept ID encoding ATM control state `q`. -/
@[expose] def cState (q : ℕ) : ℕ := cId 8 q
/-- Concept ID marking a universal state `q` after verifying its first branch. -/
@[expose] def cUnivHalf (q : ℕ) : ℕ := cId 9 q
/-- Concept ID encoding ATM halting output status `out`. -/
@[expose] def cOut (out : ℕ) : ℕ := cId 10 out
/-- Concept ID encoding the input-tape symbol `sym` currently under the input head. -/
@[expose] def cCurInSym (sym : ℕ) : ℕ := cId 11 sym
/-- Concept ID encoding input-tape head position `m`. -/
@[expose] def cInPos (m : ℕ) : ℕ := cId 12 m
/-- Concept ID encoding that input tape cell `m` contains symbol `sym`. -/
@[expose] def cInSym (m sym : ℕ) : ℕ := cId 13 (3 * m + sym)
/-- Concept ID staging next input-tape position `m` for branch `b`. -/
@[expose] def cInPosStep (b : Bool) (m : ℕ) : ℕ := cId 14 (2 * m + if b then 1 else 0)
/-- Concept ID marking that work-tape `i`'s head lies at the current leaf cell. -/
@[expose] def cHead (i : ℕ) : ℕ := cId 15 i
/-- Concept ID marking tape-tree leaves strictly before work-tape `i`'s head. -/
@[expose] def cBeforeHead (i : ℕ) : ℕ := cId 16 i
/-- Concept ID marking tape-tree leaves strictly after work-tape `i`'s head. -/
@[expose] def cAfterHead (i : ℕ) : ℕ := cId 17 i
/-- Concept ID marking tape-tree leaves not hosting work-tape `i`'s head. -/
@[expose] def cNoHead (i : ℕ) : ℕ := cId 18 i
/-- Concept ID storing symbol `sym` for work tape `i` at a leaf cell. -/
@[expose] def cCell (i sym : ℕ) : ℕ := cId 19 (3 * i + sym)
/-- Concept ID propagating the symbol `sym` read on work tape `i` up to the root. -/
@[expose] def cReadUp (i sym : ℕ) : ℕ := cId 20 (3 * i + sym)
/-- Concept ID broadcasting symbol `sym` to write on work tape `i` for branch `b`. -/
@[expose] def cWrite (i : ℕ) (b : Bool) (sym : ℕ) : ℕ :=
  cId 21 (6 * i + 3 * (if b then 1 else 0) + sym)
/-- Concept ID broadcasting head move `mv` for work tape `i` on branch `b`. -/
@[expose] def cMove (i : ℕ) (b : Bool) (mv : ℕ) : ℕ :=
  cId 22 (6 * i + 3 * (if b then 1 else 0) + mv)
/-- Concept ID marking a head cell of work tape `i` applying move `mv` on branch `b`. -/
@[expose] def cHeadMove (i : ℕ) (b : Bool) (mv : ℕ) : ℕ :=
  cId 23 (6 * i + 3 * (if b then 1 else 0) + mv)
/-- Concept ID marking the successor head cell of work tape `i` on branch `b`. -/
@[expose] def cNextHead (i : ℕ) (b : Bool) : ℕ := cId 24 (2 * i + if b then 1 else 0)
/-- Concept ID firing transition table row `rowIdx`. -/
@[expose] def cFire (rowIdx : ℕ) : ℕ := cId 25 rowIdx
/-- Concept ID preserving unchanged work-tape `i` cell symbol `sym` across a step. -/
@[expose] def cKeepCell (i sym : ℕ) : ℕ := cId 26 (3 * i + sym)
/-- Concept ID updating work-tape `i` head cell to symbol `sym` on branch `b`. -/
@[expose] def cWriteCell (i : ℕ) (b : Bool) (sym : ℕ) : ℕ :=
  cId 27 (6 * i + 3 * (if b then 1 else 0) + sym)

/-- Zero-ary goal predicate for the 1-step eKAB task (disjoint from all concept/role predicates). -/
@[expose] def atmGoalPred : PredSym := ⟨0, 0⟩

/-! ### Signature and TBox Construction -/

/-- Forward roles of `mkATMSROIQTBox tbl n B`. -/
@[expose] def atmFwdRoles (B : ℕ) : List ℕ :=
  [rLeft, rRight, rStep false, rStep true, rNext] ++
  ((List.range (B + 1)).flatMap fun j => [rSame j false, rSame j true]) ++
  ((List.range B).flatMap fun j => [rMidL j false, rMidL j true, rMidR j false, rMidR j true]) ++
  ((List.range (B - 1)).flatMap fun k =>
    [rGoUpR (k + 1), rGoDownL (k + 1), rBridge1 (k + 1), rBridge2 (k + 1)])

/-- All roles (forward and inverse) of `mkATMSROIQTBox tbl n B`. -/
@[expose] def atmRoles (B : ℕ) : List ℕ :=
  (atmFwdRoles B).flatMap fun r => [r, invRole r]

/-- All concept names of `mkATMSROIQTBox tbl n B`. -/
@[expose] def atmConcepts (tbl : ATMTable) (n B : ℕ) : List ℕ :=
  [cInitRoot, cInitNode, cCfg, cHalted, cAcc, cHasAcc false, cHasAcc true] ++
  ((List.range (B + 1)).map cLevel) ++
  ((List.range B).map fun j => cInitHead (j + 1)) ++
  ((List.range tbl.numStates).flatMap fun q => [cState q, cUnivHalf q]) ++
  ((List.range 3).flatMap fun s => [cOut s, cCurInSym s]) ++
  ((List.range (n + 2)).flatMap fun m =>
    [cInPos m, cInPosStep false m, cInPosStep true m,
     cInSym m 0, cInSym m 1, cInSym m 2]) ++
  ((List.range tbl.kT).flatMap fun i =>
    [cHead i, cBeforeHead i, cAfterHead i, cNoHead i,
     cNextHead i false, cNextHead i true] ++
    ((List.range 3).flatMap fun s =>
      [cCell i s, cReadUp i s, cKeepCell i s,
       cWrite i false s, cWrite i true s,
       cMove i false s, cMove i true s,
       cHeadMove i false s, cHeadMove i true s,
       cWriteCell i false s, cWriteCell i true s])) ++
  ((List.range tbl.rows.length).map cFire)

/-- Helper: universal restriction `C ⊑ ∀ r. D` encoded in normal form as `∃ r⁻. C ⊑ D`. -/
@[expose] def axForall (c r d : ℕ) : HornALCHOIQAxiom :=
  .exL (invRole r) c d

/-- Tree-building, initialization, and head-ordering axioms. -/
@[expose] def atmTreeAxioms (tbl : ATMTable) (B : ℕ) : List HornALCHOIQAxiom :=
  [.conj [cInitRoot] (some cCfg),
   .conj [cInitRoot] (some cInitNode),
   .conj [cInitRoot] (some (cState tbl.initQ)),
   .conj [cInitRoot] (some (cOut 0)),
   .conj [cInitRoot] (some (cInPos 1)),
   .conj [cCfg] (some (cLevel 0)),
   axForall cInitNode rLeft cInitNode,
   axForall cInitNode rRight cInitNode,
   axForall cInitRoot rRight (cInitHead 1)] ++
  ((List.range B).flatMap fun j =>
    [.exR (cLevel j) rLeft (cLevel (j + 1)),
     .exR (cLevel j) rRight (cLevel (j + 1))]) ++
  ((List.range (B - 1)).map fun j =>
    axForall (cInitHead (j + 1)) rLeft (cInitHead (j + 2))) ++
  ((List.range tbl.kT).flatMap fun i =>
    [.conj [cInitNode, cLevel B] (some (cCell i 0)),
     .conj [cInitHead B] (some (cHead i)),
     axForall (cHead i) rNext (cAfterHead i),
     axForall (cAfterHead i) rNext (cAfterHead i),
     axForall (cHead i) (invRole rNext) (cBeforeHead i),
     axForall (cBeforeHead i) (invRole rNext) (cBeforeHead i),
     .conj [cAfterHead i] (some (cNoHead i)),
     .conj [cBeforeHead i] (some (cNoHead i))] ++
    ((List.range 3).flatMap fun s =>
      [.conj [cHead i, cCell i s] (some (cReadUp i s)),
       .exL rLeft (cReadUp i s) (cReadUp i s),
       .exL rRight (cReadUp i s) (cReadUp i s),
       .conj [cNoHead i, cCell i s] (some (cKeepCell i s)),
       axForall (cKeepCell i s) (rSame B false) (cCell i s),
       axForall (cKeepCell i s) (rSame B true) (cCell i s),
       axForall (cWrite i false s) rLeft (cWrite i false s),
       axForall (cWrite i false s) rRight (cWrite i false s),
       axForall (cWrite i true s) rLeft (cWrite i true s),
       axForall (cWrite i true s) rRight (cWrite i true s),
       axForall (cMove i false s) rLeft (cMove i false s),
       axForall (cMove i false s) rRight (cMove i false s),
       axForall (cMove i true s) rLeft (cMove i true s),
       axForall (cMove i true s) rRight (cMove i true s),
       .conj [cHead i, cWrite i false s] (some (cWriteCell i false s)),
       .conj [cHead i, cWrite i true s] (some (cWriteCell i true s)),
       axForall (cWriteCell i false s) (rSame B false) (cCell i s),
       axForall (cWriteCell i true s) (rSame B true) (cCell i s),
       .conj [cHead i, cMove i false s] (some (cHeadMove i false s)),
       .conj [cHead i, cMove i true s] (some (cHeadMove i true s))]) ++
    [axForall (cHeadMove i false 1) (rSame B false) (cHead i),
     axForall (cHeadMove i true 1) (rSame B true) (cHead i),
     axForall (cHeadMove i false 2) rNext (cNextHead i false),
     axForall (cHeadMove i true 2) rNext (cNextHead i true),
     axForall (cHeadMove i false 0) (invRole rNext) (cNextHead i false),
     axForall (cHeadMove i true 0) (invRole rNext) (cNextHead i true),
     axForall (cNextHead i false) (rSame B false) (cHead i),
     axForall (cNextHead i true) (rSame B true) (cHead i)])

/-- Input-tape reading, propagation, and input-head movement axioms (size `O(n)`). -/
@[expose] def atmInputAxioms (n : ℕ) : List HornALCHOIQAxiom :=
  (List.range (n + 2)).flatMap fun m =>
    [axForall (cInPosStep false m) (rStep false) (cInPos m),
     axForall (cInPosStep true m) (rStep true) (cInPos m)] ++
    ((List.range 3).flatMap fun s =>
      [.conj [cInPos m, cInSym m s] (some (cCurInSym s)),
       axForall (cInSym m s) (rStep false) (cInSym m s),
       axForall (cInSym m s) (rStep true) (cInSym m s)])

/-- Transition-firing axioms for a single `ATMRow`. -/
@[expose] def atmRowAxioms (tbl : ATMTable) (n : ℕ) (row : ATMRow) : List HornALCHOIQAxiom :=
  let fire := cFire row.rowIdx
  let lhs := [cState row.q, cOut row.out, cCurInSym row.inSym] ++
    ((List.range tbl.kT).map fun i => cReadUp i (row.wReads.getD i 0))
  let nextStateAx (b : Bool) : HornALCHOIQAxiom :=
    let nq := row.nextQ b
    axForall fire (rStep b) (if nq < tbl.numStates then cState nq else cHalted)
  [.conj lhs (some fire),
   .exR fire (rStep false) cCfg,
   .exR fire (rStep true) cCfg,
   nextStateAx false,
   nextStateAx true,
   axForall fire (rStep false) (cOut (row.nextOut false)),
   axForall fire (rStep true) (cOut (row.nextOut true))] ++
  ((List.range (n + 2)).flatMap fun m =>
    [.conj [fire, cInPos m] (some (cInPosStep false (movePosNat n m (row.inMove false)))),
     .conj [fire, cInPos m] (some (cInPosStep true (movePosNat n m (row.inMove true))))]) ++
  ((List.range tbl.kT).flatMap fun i =>
    [.conj [fire] (some (cWrite i false ((row.wWrites false).getD i 0))),
     .conj [fire] (some (cWrite i true ((row.wWrites true).getD i 0))),
     .conj [fire] (some (cMove i false ((row.wMoves false).getD i 1))),
     .conj [fire] (some (cMove i true ((row.wMoves true).getD i 1)))])

/-- Bottom-up acceptance propagation axioms. -/
@[expose] def atmAcceptAxioms (tbl : ATMTable) : List HornALCHOIQAxiom :=
  [.conj [cHalted, cOut 1] (some cAcc),
   .exL (rStep false) cAcc (cHasAcc false),
   .exL (rStep true) cAcc (cHasAcc true)] ++
  ((List.range tbl.numStates).flatMap fun q =>
    if tbl.isUniv.getD q false then
      [.conj [cState q, cHasAcc false] (some (cUnivHalf q)),
       .conj [cUnivHalf q, cHasAcc true] (some cAcc)]
    else
      [.conj [cState q, cHasAcc false] (some cAcc),
       .conj [cState q, cHasAcc true] (some cAcc)])

/-- Simple role-inclusion axioms of `mkATMSROIQTBox`. -/
@[expose] def atmRoleSubAxioms (B : ℕ) : List HornALCHOIQAxiom :=
  [.roleSub (rStep false) (rSame 0 false),
   .roleSub (rStep true) (rSame 0 true)] ++
  (if 2 ≤ B then [.roleSub (invRole rRight) (rGoUpR 1), .roleSub rLeft (rGoDownL 1)] else [])

/-- Complex role-inclusion axioms `r₁ ∘ r₂ ⊑ s` of `mkATMSROIQTBox`. -/
@[expose] def atmRoleChains (B : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(invRole rLeft, rRight, rNext)] ++
  ((List.range B).flatMap fun j =>
    [(invRole rLeft, rSame j false, rMidL j false),
     (rMidL j false, rLeft, rSame (j + 1) false),
     (invRole rLeft, rSame j true, rMidL j true),
     (rMidL j true, rLeft, rSame (j + 1) true),
     (invRole rRight, rSame j false, rMidR j false),
     (rMidR j false, rRight, rSame (j + 1) false),
     (invRole rRight, rSame j true, rMidR j true),
     (rMidR j true, rRight, rSame (j + 1) true)]) ++
  ((List.range (B - 2)).flatMap fun k =>
    [(invRole rRight, rGoUpR (k + 1), rGoUpR (k + 2)),
     (rGoDownL (k + 1), rLeft, rGoDownL (k + 2))]) ++
  ((List.range (B - 1)).flatMap fun k =>
    [(rGoUpR (k + 1), invRole rLeft, rBridge1 (k + 1)),
     (rBridge1 (k + 1), rRight, rBridge2 (k + 1)),
     (rBridge2 (k + 1), rGoDownL (k + 1), rNext)])

/-- Full normal-form Horn-$\mathcal{SROIQ}$ TBox for `tbl`, input length `n`, and tree depth `B`. -/
@[expose] def mkATMSROIQTBox (tbl : ATMTable) (n B : ℕ) : HornSROIQTBox where
  base :=
    { concepts := atmConcepts tbl n B
      roles := atmRoles B
      inds := []
      axioms := atmTreeAxioms tbl B ++ atmInputAxioms n ++
        tbl.rows.flatMap (atmRowAxioms tbl n) ++ atmAcceptAxioms tbl ++ atmRoleSubAxioms B }
  roleChains := atmRoleChains B

/-- Single eKAB action with unary IQ precondition `cAcc(x)` and unconditional effect `goal()`. -/
@[expose] def atmAcceptAction : EKABAction :=
  { params := [0]
    pre := .ucq (iqQuery cAcc 0) [0]
    effs := [⟨[], .not (.atom ⟨atmGoalPred, []⟩), [⟨atmGoalPred, []⟩], []⟩] }

/-- Predicates of the Horn-$\mathcal{SROIQ}$ eKAB domain. -/
@[expose] def atmDomainPreds (tbl : ATMTable) (n B : ℕ) : List PredSym :=
  atmGoalPred :: (atmConcepts tbl n B).map conceptPred ++ (atmRoles B).map rolePred

/-- Uniform Horn-$\mathcal{SROIQ}$ eKAB domain `Δ_{n, B}` depending only on `n` and `B`. -/
@[expose] def mkATMSROIQDomain (tbl : ATMTable) (n B : ℕ) : EKABDomain :=
  { preds := atmDomainPreds tbl n B
    actions := [atmAcceptAction]
    tbox := (mkATMSROIQTBox tbl n B).toTBox }

/-- Initial state `I_w` encoding the input word `w` on individual `0`. -/
@[expose] def mkATMSROIQInit (w : List Bool) : State :=
  ⟨conceptPred cInitRoot, [0]⟩ ::
    (List.range (w.length + 2)).map fun m => ⟨conceptPred (cInSym m (inputSymAt w m)), [0]⟩

/-- Full 1-step Horn-$\mathcal{SROIQ}$ eKAB task for word `w` and tree depth `B`. -/
@[expose] def mkATMSROIQTask (tbl : ATMTable) (B : ℕ) (w : List Bool) : EKABTask :=
  { domain := mkATMSROIQDomain tbl w.length B
    objs := [0]
    init := mkATMSROIQInit w
    goal := ⟨atmGoalPred, []⟩ }

/-! ### Well-Formedness of `mkATMSROIQTBox` -/

/-- Sanity invariant satisfied by every compiled `ATMTable`. -/
@[expose] def ATMTable.Valid (tbl : ATMTable) : Prop :=
  0 < tbl.numStates ∧
  tbl.initQ < tbl.numStates ∧
  ∀ r ∈ tbl.rows,
    r.rowIdx < tbl.rows.length ∧
    r.q < tbl.numStates ∧ r.out < 3 ∧ r.inSym < 3 ∧
    (∀ i < tbl.kT, r.wReads.getD i 0 < 3) ∧
    ∀ b : Bool,
      r.nextOut b < 3 ∧ r.inMove b < 3 ∧
      (∀ i < tbl.kT, (r.wWrites b).getD i 0 < 3) ∧
      (∀ i < tbl.kT, (r.wMoves b).getD i 1 < 3)

theorem compileATM_valid {kT numStates : ℕ} {State : Type}
    (atm : MultiTapeATM kT Bool State) (eS : State ≃ Fin numStates) :
    (compileATM atm eS).Valid := by
  have hpos : 0 < numStates := Nat.pos_of_ne_zero fun h0 => by
    have := (eS atm.toPTM.initial).isLt; omega
  refine ⟨hpos, (eS atm.toPTM.initial).isLt, fun r hr => ?_⟩
  simp only [compileATM, List.mem_map] at hr
  obtain ⟨⟨r0, idx⟩, hzip, rfl⟩ := hr
  have hget := List.mem_zipIdx_iff_getElem?.mp hzip
  have hidx_lt := (List.getElem?_eq_some_iff.mp hget).1
  have hr0 := List.mem_of_getElem? hget
  simp only [List.mem_flatMap, List.mem_finRange, List.mem_range, List.mem_map, true_and] at hr0
  obtain ⟨q, out, hout, inSym, hinSym, wReads, hwReads, rfl⟩ := hr0
  have hlen_all : ∀ k wr, wr ∈ allWReads k → wr.length = k ∧ ∀ x ∈ wr, x < 3 := by
    intro k
    induction k with
    | zero =>
      intro wr hwr
      simp only [allWReads, List.mem_singleton] at hwr
      subst hwr; exact ⟨rfl, by simp⟩
    | succ k ih =>
      intro wr hwr
      simp only [allWReads, List.mem_flatMap, List.mem_range, List.mem_map] at hwr
      obtain ⟨s, hs, rest, hrest, rfl⟩ := hwr
      obtain ⟨hl, hlt⟩ := ih rest hrest
      refine ⟨by simp [hl], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hs
      · exact hlt x hx'
  have hlen := hlen_all kT wReads hwReads
  have hopt_lt : ∀ o : Option Bool, optBoolIdx o < 3 := fun o => by
    cases o with
    | none => decide
    | some b => cases b <;> decide
  have hsign_lt : ∀ s : SignType, signIdx s < 3 := fun s => by
    cases s <;> decide
  have hstepOut_lt : ∀ o (v : Option Bool), o < 3 → stepOutStatus o v < 3 := fun o v ho => by
    rw [stepOutStatus_unfold]
    cases o with
    | zero => cases v with | none => simp | some b => cases b <;> simp
    | succ m => cases v with | none => simp; omega | some b => cases b <;> simp
  dsimp only [compileATM]
  refine ⟨by simp only [List.length_map, List.length_zipIdx]; exact hidx_lt, q.isLt, hout, hinSym,
    fun i hi => ?_, fun b => ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact hlen.2 _ (List.getElem_mem _)
  · cases b <;> dsimp only [ATMRow.nextOut, ATMRow.inMove, ATMRow.wWrites, ATMRow.wMoves]
    · refine ⟨hstepOut_lt _ _ hout, hsign_lt _, fun i hi => ?_, fun i hi => ?_⟩
      · rw [List.getD_eq_getElem?_getD]
        have hlt : i < (List.finRange kT).length := by simp [hi]
        simp [List.getElem?_eq_getElem hlt, hopt_lt]
      · rw [List.getD_eq_getElem?_getD]
        have hlt : i < (List.finRange kT).length := by simp [hi]
        simp [List.getElem?_eq_getElem hlt, hsign_lt]
    · refine ⟨hstepOut_lt _ _ hout, hsign_lt _, fun i hi => ?_, fun i hi => ?_⟩
      · rw [List.getD_eq_getElem?_getD]
        have hlt : i < (List.finRange kT).length := by simp [hi]
        simp [List.getElem?_eq_getElem hlt, hopt_lt]
      · rw [List.getD_eq_getElem?_getD]
        have hlt : i < (List.finRange kT).length := by simp [hi]
        simp [List.getElem?_eq_getElem hlt, hsign_lt]

private theorem atmFwdRoles_even (B : ℕ) : ∀ r ∈ atmFwdRoles B, r % 2 = 0 := by
  intro r hr
  simp only [atmFwdRoles, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at hr
  rcases hr with (((rfl | rfl | rfl | rfl | rfl) | ⟨j, _, rfl | rfl⟩) |
    ⟨j, _, rfl | rfl | rfl | rfl⟩) | ⟨k, _, rfl | rfl | rfl | rfl⟩ <;>
    exact rId_even _ _

private theorem atmFwdRoles_nodup (B : ℕ) : (atmFwdRoles B).Nodup := by
  have hdisj : ∀ (l₁ l₂ : List ℕ), l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∉ l₂) → (l₁ ++ l₂).Nodup :=
    fun _ _ h1 h2 hd => List.nodup_append.mpr ⟨h1, h2, fun x hx y hy hxy => hd x hx (hxy ▸ hy)⟩
  have h1 : ([rLeft, rRight, rStep false, rStep true, rNext] : List ℕ).Nodup := by
    simp [rLeft, rRight, rStep, rNext, rId]
  have h2 : ((List.range (B + 1)).flatMap fun j => [rSame j false, rSame j true]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => by simp [rSame, rId], ?_⟩
    exact List.nodup_range.imp_of_mem fun {a b} _ _ hab x ha hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with hb | hb <;>
        (simp [rSame, rId] at hb; omega)
  have h3 : ((List.range B).flatMap fun j =>
      [rMidL j false, rMidL j true, rMidR j false, rMidR j true]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => by simp [rMidL, rMidR, rId]; omega, ?_⟩
    exact List.nodup_range.imp_of_mem fun {a b} _ _ hab x ha hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with hb | hb | hb | hb <;>
        (simp [rMidL, rMidR, rId] at hb; omega)
  have h4 : ((List.range (B - 1)).flatMap fun k =>
      [rGoUpR (k + 1), rGoDownL (k + 1), rBridge1 (k + 1), rBridge2 (k + 1)]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun k _ => by simp [rGoUpR, rGoDownL, rBridge1, rBridge2, rId], ?_⟩
    exact List.nodup_range.imp_of_mem fun {a b} _ _ hab x ha hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with hb | hb | hb | hb <;>
        (simp [rGoUpR, rGoDownL, rBridge1, rBridge2, rId] at hb; omega)
  unfold atmFwdRoles
  refine hdisj _ _ (hdisj _ _ (hdisj _ _ h1 h2 ?_) h3 ?_) h4 ?_
  · intro x hx1 hx2
    simp only [List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at hx1 hx2
    obtain ⟨j, _, hj⟩ := hx2
    rcases hx1 with rfl | rfl | rfl | rfl | rfl <;> rcases hj with hj | hj <;>
      simp [rLeft, rRight, rStep, rNext, rSame, rId] at hj
    all_goals omega
  · intro x hx1 hx2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at hx1 hx2
    obtain ⟨j, _, hj⟩ := hx2
    rcases hx1 with (rfl | rfl | rfl | rfl | rfl) | ⟨k, _, rfl | rfl⟩ <;>
      rcases hj with hj | hj | hj | hj <;>
      simp [rLeft, rRight, rStep, rNext, rSame, rMidL, rMidR, rId] at hj
    all_goals omega
  · intro x hx1 hx2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at hx1 hx2
    obtain ⟨k, _, hk⟩ := hx2
    rcases hx1 with ((rfl | rfl | rfl | rfl | rfl) | ⟨j, _, rfl | rfl⟩) |
      ⟨j, _, rfl | rfl | rfl | rfl⟩ <;>
      rcases hk with hk | hk | hk | hk <;>
      simp [rLeft, rRight, rStep, rNext, rSame, rMidL, rMidR, rGoUpR, rGoDownL, rBridge1,
        rBridge2, rId] at hk
    all_goals omega

private theorem atmRoles_nodup (B : ℕ) : (atmRoles B).Nodup := by
  unfold atmRoles
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
    exact ⟨(invRole_ne r).symm, by simp⟩
  · exact (atmFwdRoles_nodup B).imp_of_mem fun {a b} ha hb hab x hxa hxb => by
      have hea := atmFwdRoles_even B a ha
      have heb := atmFwdRoles_even B b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa hxb
      rcases hxa with rfl | rfl <;> rcases hxb with hxb | hxb
      · exact hab hxb
      · dsimp only [invRole_def] at hxb; simp only [heb, ↓reduceIte] at hxb; omega
      · dsimp only [invRole_def] at hxb; simp only [hea, ↓reduceIte] at hxb; omega
      · dsimp only [invRole_def] at hxb; simp only [hea, heb,
          ↓reduceIte] at hxb; exact hab (by omega)

private theorem atmRoles_inv_closed (B : ℕ) : ∀ r ∈ atmRoles B, invRole r ∈ atmRoles B := by
  intro r hr
  simp only [atmRoles, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with ⟨r0, hr0, h | h⟩
  · rw [h]; exact ⟨r0, hr0, Or.inr rfl⟩
  · rw [h]; exact ⟨r0, hr0, Or.inl (invRole_invRole r0)⟩

theorem mem_atmRoles_of_fwd {B r : ℕ} (h : r ∈ atmFwdRoles B) :
    r ∈ atmRoles B ∧ invRole r ∈ atmRoles B := by
  simp only [atmRoles, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨⟨r, h, Or.inl rfl⟩, ⟨r, h, Or.inr rfl⟩⟩

private theorem atmConcepts_nodup (tbl : ATMTable) (n B : ℕ) : (atmConcepts tbl n B).Nodup := by
  have hdisj : ∀ (l₁ l₂ : List ℕ), l₁.Nodup → l₂.Nodup →
      (∀ x ∈ l₁, ∀ y ∈ l₂, x % 64 ≠ y % 64) → (l₁ ++ l₂).Nodup :=
    fun _ _ h1 h2 hmod => List.nodup_append.mpr ⟨h1, h2, fun x hx y hy hxy =>
      hmod x hx y hy (congrArg (· % 64) hxy)⟩
  have htag_eq : ∀ t i, t < 64 → (cId t i) % 64 = t := fun t i ht => by unfold cId; omega
  have h0 : ([cInitRoot, cInitNode, cCfg, cHalted, cAcc, cHasAcc false, cHasAcc true] :
      List ℕ).Nodup := by
    simp [cInitRoot, cInitNode, cCfg, cHalted, cAcc, cHasAcc, cId]
  have h1 : ((List.range (B + 1)).map cLevel).Nodup :=
    List.nodup_range.map fun a b h => (cId_inj (by omega) (by omega) h).2
  have h2 : ((List.range B).map fun j => cInitHead (j + 1)).Nodup :=
    List.nodup_range.map fun a b h => by have := (cId_inj (by omega) (by omega) h).2; omega
  have h3 : ((List.range tbl.numStates).flatMap fun q => [cState q, cUnivHalf q]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun q _ => by simp [cState, cUnivHalf, cId], ?_⟩
    exact List.nodup_range.imp_of_mem fun {a b} _ _ hab x ha hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with hb | hb <;>
        (simp [cState, cUnivHalf, cId] at hb; omega)
  have h4 : ((List.range 3).flatMap fun s => [cOut s, cCurInSym s]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun s _ => by simp [cOut, cCurInSym, cId], ?_⟩
    exact List.nodup_range.imp_of_mem fun {a b} _ _ hab x ha hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with hb | hb <;>
        (simp [cOut, cCurInSym, cId] at hb; omega)
  have h5 : ((List.range (n + 2)).flatMap fun m =>
      [cInPos m, cInPosStep false m, cInPosStep true m,
       cInSym m 0, cInSym m 1, cInSym m 2]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun m _ => by simp [cInPos, cInPosStep, cInSym, cId]; omega, ?_⟩
    exact List.nodup_range.imp_of_mem fun {a b} _ _ hab x ha hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hb with hb | hb | hb | hb | hb | hb <;>
        (simp [cInPos, cInPosStep, cInSym, cId] at hb; omega)
  have h6 : ((List.range tbl.kT).flatMap fun i =>
      [cHead i, cBeforeHead i, cAfterHead i, cNoHead i,
       cNextHead i false, cNextHead i true] ++
      ((List.range 3).flatMap fun s =>
        [cCell i s, cReadUp i s, cKeepCell i s,
         cWrite i false s, cWrite i true s,
         cMove i false s, cMove i true s,
         cHeadMove i false s, cHeadMove i true s,
         cWriteCell i false s, cWriteCell i true s])).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · refine hdisj _ _ (by simp [cHead, cBeforeHead, cAfterHead, cNoHead, cNextHead, cId]; omega)
        ?_ ?_
      · rw [List.nodup_flatMap]
        refine ⟨fun s _ => by
          simp [cCell, cReadUp, cKeepCell, cWrite, cMove, cHeadMove, cWriteCell, cId]; omega, ?_⟩
        exact List.nodup_range.imp_of_mem fun {a b} ha hb hab x hxa hxb => by
          have ha3 : a < 3 := List.mem_range.mp ha
          have hb3 : b < 3 := List.mem_range.mp hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa hxb
          rcases hxa with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases hxb with hxb | hxb | hxb | hxb | hxb | hxb | hxb | hxb | hxb | hxb | hxb <;>
            (simp [cCell, cReadUp, cKeepCell, cWrite, cMove, cHeadMove, cWriteCell, cId] at hxb;
              omega)
      · intro x hx y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_range] at hx hy
        obtain ⟨s, _, hs⟩ := hy
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [cHead, cBeforeHead, cAfterHead, cNoHead, cNextHead, cCell, cReadUp,
            cKeepCell, cWrite, cMove, cHeadMove, cWriteCell, cId]
    · exact List.nodup_range.imp_of_mem fun {a b} _ _ hab x ha hb => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_range] at ha hb
        rcases ha with (rfl | rfl | rfl | rfl | rfl | rfl) |
          ⟨sa, hsa, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
        rcases hb with (hb | hb | hb | hb | hb | hb) |
          ⟨sb, hsb, hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb⟩ <;>
        (simp [cHead, cBeforeHead, cAfterHead, cNoHead, cNextHead, cCell, cReadUp,
          cKeepCell, cWrite, cMove, cHeadMove, cWriteCell, cId] at hb; omega)
  have h7 : ((List.range tbl.rows.length).map cFire).Nodup :=
    List.nodup_range.map fun a b h => (cId_inj (by omega) (by omega) h).2
  have hmod_le : ∀ (l : List ℕ) (lo hi : ℕ), (∀ x ∈ l, lo ≤ x % 64 ∧ x % 64 ≤ hi) →
      ∀ (l' : List ℕ) (lo' hi' : ℕ), (∀ y ∈ l', lo' ≤ y % 64 ∧ y % 64 ≤ hi') →
      hi < lo' → ∀ x ∈ l, ∀ y ∈ l', x % 64 ≠ y % 64 :=
    fun _ _ _ h1 _ _ _ h2 hlt x hx y hy => by
      have := h1 x hx; have := h2 y hy; omega
  have hb0 : ∀ x ∈ ([cInitRoot, cInitNode, cCfg, cHalted, cAcc, cHasAcc false, cHasAcc true] :
      List ℕ), 0 ≤ x % 64 ∧ x % 64 ≤ 5 := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [cInitRoot, cInitNode, cCfg, cHalted, cAcc, cHasAcc, cId]; omega)
  have hb1 : ∀ x ∈ (List.range (B + 1)).map cLevel, 6 ≤ x % 64 ∧ x % 64 ≤ 6 := by
    intro x hx; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; unfold cLevel cId; omega
  have hb2 : ∀ x ∈ (List.range B).map (fun j => cInitHead (j + 1)), 7 ≤ x % 64 ∧ x % 64 ≤ 7 := by
    intro x hx; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; unfold cInitHead cId; omega
  have hb3 : ∀ x ∈ (List.range tbl.numStates).flatMap (fun q => [cState q, cUnivHalf q]),
      8 ≤ x % 64 ∧ x % 64 ≤ 9 := by
    intro x hx
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨q, _, rfl | rfl⟩ := hx <;> (simp only [cState, cUnivHalf, cId]; omega)
  have hb4 : ∀ x ∈ (List.range 3).flatMap (fun s => [cOut s, cCurInSym s]),
      10 ≤ x % 64 ∧ x % 64 ≤ 11 := by
    intro x hx
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨s, _, rfl | rfl⟩ := hx <;> (simp only [cOut, cCurInSym, cId]; omega)
  have hb5 : ∀ x ∈ (List.range (n + 2)).flatMap (fun m =>
      [cInPos m, cInPosStep false m, cInPosStep true m,
       cInSym m 0, cInSym m 1, cInSym m 2]), 12 ≤ x % 64 ∧ x % 64 ≤ 14 := by
    intro x hx
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨m, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ := hx <;>
      (simp only [cInPos, cInPosStep, cInSym, cId]; omega)
  have hb6 : ∀ x ∈ (List.range tbl.kT).flatMap (fun i =>
      [cHead i, cBeforeHead i, cAfterHead i, cNoHead i,
       cNextHead i false, cNextHead i true] ++
      ((List.range 3).flatMap fun s =>
        [cCell i s, cReadUp i s, cKeepCell i s,
         cWrite i false s, cWrite i true s,
         cMove i false s, cMove i true s,
         cHeadMove i false s, cHeadMove i true s,
         cWriteCell i false s, cWriteCell i true s])),
      15 ≤ x % 64 ∧ x % 64 ≤ 27 ∧ x % 64 ≠ 25 := by
    intro x hx
    simp only [List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨i, _, (rfl | rfl | rfl | rfl | rfl | rfl) |
      ⟨s, _, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩⟩ := hx <;>
      (simp only [cHead, cBeforeHead, cAfterHead, cNoHead, cNextHead, cCell, cReadUp,
        cKeepCell, cWrite, cMove, cHeadMove, cWriteCell, cId]; omega)
  have hb7 : ∀ x ∈ (List.range tbl.rows.length).map cFire, x % 64 = 25 := by
    intro x hx; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; unfold cFire cId; omega
  have hcomb : ∀ (l₁ l₂ : List ℕ) (lo₁ hi₁ lo₂ hi₂ : ℕ),
      (∀ x ∈ l₁, lo₁ ≤ x % 64 ∧ x % 64 ≤ hi₁) →
      (∀ x ∈ l₂, lo₂ ≤ x % 64 ∧ x % 64 ≤ hi₂) →
      ∀ x ∈ l₁ ++ l₂, min lo₁ lo₂ ≤ x % 64 ∧ x % 64 ≤ max hi₁ hi₂ := by
    intro _ _ _ _ _ _ h1 h2 x hx
    rcases List.mem_append.mp hx with h | h
    · have := h1 x h; omega
    · have := h2 x h; omega
  unfold atmConcepts
  refine hdisj _ _ (hdisj _ _ (hdisj _ _ (hdisj _ _ (hdisj _ _ (hdisj _ _
    (hdisj _ _ h0 h1 (hmod_le _ 0 5 hb0 _ 6 6 hb1 (by omega)))
    h2 (hmod_le _ 0 6 (hcomb _ _ 0 5 6 6 hb0 hb1) _ 7 7 hb2 (by omega)))
    h3 (hmod_le _ 0 7 (hcomb _ _ 0 6 7 7 (hcomb _ _ 0 5 6 6 hb0 hb1) hb2) _ 8 9 hb3 (by omega)))
    h4 (hmod_le _ 0 9 (hcomb _ _ 0 7 8 9 (hcomb _ _ 0 6 7 7 (hcomb _ _ 0 5 6 6 hb0 hb1) hb2) hb3)
      _ 10 11 hb4 (by omega)))
    h5 (hmod_le _ 0 11 (hcomb _ _ 0 9 10 11
      (hcomb _ _ 0 7 8 9 (hcomb _ _ 0 6 7 7 (hcomb _ _ 0 5 6 6 hb0 hb1) hb2) hb3) hb4)
      _ 12 14 hb5 (by omega)))
    h6 (hmod_le _ 0 14 (hcomb _ _ 0 11 12 14 (hcomb _ _ 0 9 10 11
      (hcomb _ _ 0 7 8 9 (hcomb _ _ 0 6 7 7 (hcomb _ _ 0 5 6 6 hb0 hb1) hb2) hb3) hb4) hb5)
      _ 15 27 (fun x hx => ⟨(hb6 x hx).1, (hb6 x hx).2.1⟩) (by omega)))
    h7 fun x hx y hy => ?_
  have hy25 := hb7 y hy
  simp only [List.mem_append] at hx
  rcases hx with (((((hx | hx) | hx) | hx) | hx) | hx) | hx
  · have := hb0 x hx; omega
  · have := hb1 x hx; omega
  · have := hb2 x hx; omega
  · have := hb3 x hx; omega
  · have := hb4 x hx; omega
  · have := hb5 x hx; omega
  · have := hb6 x hx; omega

/-- The constructed `HornSROIQTBox` is well-formed (and strictly acyclic) whenever `tbl.Valid` and
`2 ≤ B`. -/
theorem mkATMSROIQTBox_wellFormed {tbl : ATMTable} (hval : tbl.Valid) {n B : ℕ} (hB : 2 ≤ B) :
    (mkATMSROIQTBox tbl n B).WellFormed := by
  have hrF : ∀ r ∈ atmFwdRoles B, r ∈ atmRoles B ∧ invRole r ∈ atmRoles B :=
    fun r hr => mem_atmRoles_of_fwd hr
  have hrLeft : rLeft ∈ atmRoles B ∧ invRole rLeft ∈ atmRoles B :=
    hrF _ (by simp [atmFwdRoles])
  have hrRight : rRight ∈ atmRoles B ∧ invRole rRight ∈ atmRoles B :=
    hrF _ (by simp [atmFwdRoles])
  have hrStep : ∀ b, rStep b ∈ atmRoles B ∧ invRole (rStep b) ∈ atmRoles B := fun b =>
    hrF _ (by cases b <;> simp [atmFwdRoles])
  have hrNext : rNext ∈ atmRoles B ∧ invRole rNext ∈ atmRoles B :=
    hrF _ (by simp [atmFwdRoles])
  have hrSame : ∀ j ≤ B, ∀ b, rSame j b ∈ atmRoles B ∧ invRole (rSame j b) ∈ atmRoles B :=
    fun j hj b => hrF _ (by
      simp only [atmFwdRoles, List.mem_append, List.mem_flatMap, List.mem_range]
      refine Or.inl (Or.inl (Or.inr ⟨j, by omega, ?_⟩))
      cases b <;> simp)
  have hrMidL : ∀ j < B, ∀ b, rMidL j b ∈ atmRoles B ∧ invRole (rMidL j b) ∈ atmRoles B :=
    fun j hj b => hrF _ (by
      simp only [atmFwdRoles, List.mem_append, List.mem_flatMap, List.mem_range]
      refine Or.inl (Or.inr ⟨j, hj, ?_⟩)
      cases b <;> simp)
  have hrMidR : ∀ j < B, ∀ b, rMidR j b ∈ atmRoles B ∧ invRole (rMidR j b) ∈ atmRoles B :=
    fun j hj b => hrF _ (by
      simp only [atmFwdRoles, List.mem_append, List.mem_flatMap, List.mem_range]
      refine Or.inl (Or.inr ⟨j, hj, ?_⟩)
      cases b <;> simp)
  have hrUp : ∀ k, 1 ≤ k → k < B → rGoUpR k ∈ atmRoles B ∧ invRole (rGoUpR k) ∈ atmRoles B :=
    fun k hk1 hk2 => hrF _ (by
      simp only [atmFwdRoles, List.mem_append, List.mem_flatMap, List.mem_range]
      refine Or.inr ⟨k - 1, by omega, ?_⟩
      have : k - 1 + 1 = k := by omega
      simp [this])
  have hrDown : ∀ k, 1 ≤ k → k < B → rGoDownL k ∈ atmRoles B ∧ invRole (rGoDownL k) ∈ atmRoles B :=
    fun k hk1 hk2 => hrF _ (by
      simp only [atmFwdRoles, List.mem_append, List.mem_flatMap, List.mem_range]
      refine Or.inr ⟨k - 1, by omega, ?_⟩
      have : k - 1 + 1 = k := by omega
      simp [this])
  have hrB1 : ∀ k, 1 ≤ k → k < B → rBridge1 k ∈ atmRoles B ∧ invRole (rBridge1 k) ∈ atmRoles B :=
    fun k hk1 hk2 => hrF _ (by
      simp only [atmFwdRoles, List.mem_append, List.mem_flatMap, List.mem_range]
      refine Or.inr ⟨k - 1, by omega, ?_⟩
      have : k - 1 + 1 = k := by omega
      simp [this])
  have hrB2 : ∀ k, 1 ≤ k → k < B → rBridge2 k ∈ atmRoles B ∧ invRole (rBridge2 k) ∈ atmRoles B :=
    fun k hk1 hk2 => hrF _ (by
      simp only [atmFwdRoles, List.mem_append, List.mem_flatMap, List.mem_range]
      refine Or.inr ⟨k - 1, by omega, ?_⟩
      have : k - 1 + 1 = k := by omega
      simp [this])
  have hcBasic : cInitRoot ∈ atmConcepts tbl n B ∧ cInitNode ∈ atmConcepts tbl n B ∧
      cCfg ∈ atmConcepts tbl n B ∧ cHalted ∈ atmConcepts tbl n B ∧ cAcc ∈ atmConcepts tbl n B ∧
      cHasAcc false ∈ atmConcepts tbl n B ∧ cHasAcc true ∈ atmConcepts tbl n B := by
    simp [atmConcepts]
  have hcLevel : ∀ j ≤ B, cLevel j ∈ atmConcepts tbl n B := fun j hj => by
    simp only [atmConcepts, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, by omega, rfl⟩))))))
  have hcInitHead : ∀ j, 1 ≤ j → j ≤ B → cInitHead j ∈ atmConcepts tbl n B := fun j h1 h2 => by
    simp only [atmConcepts, List.mem_append, List.mem_map, List.mem_range]
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j - 1, by omega, ?_⟩)))))
    have : j - 1 + 1 = j := by omega
    rw [this]
  have hcState : ∀ q < tbl.numStates, cState q ∈ atmConcepts tbl n B ∧
      cUnivHalf q ∈ atmConcepts tbl n B := fun q hq => by
    simp only [atmConcepts, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false]
    exact ⟨Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨q, hq, Or.inl rfl⟩)))),
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨q, hq, Or.inr rfl⟩))))⟩
  have hcOut : ∀ s < 3, cOut s ∈ atmConcepts tbl n B ∧ cCurInSym s ∈ atmConcepts tbl n B :=
    fun s hs => by
    simp only [atmConcepts, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false]
    exact ⟨Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hs, Or.inl rfl⟩))),
      Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hs, Or.inr rfl⟩)))⟩
  have hcIn : ∀ m ≤ n + 1, cInPos m ∈ atmConcepts tbl n B ∧
      (∀ b, cInPosStep b m ∈ atmConcepts tbl n B) ∧
      (∀ s < 3, cInSym m s ∈ atmConcepts tbl n B) := fun m hm => by
    refine ⟨?_, fun b => ?_, fun s hs => ?_⟩
    · simp only [atmConcepts, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl (Or.inl (Or.inr ⟨m, by omega, by simp⟩))
    · simp only [atmConcepts, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl (Or.inl (Or.inr ⟨m, by omega, by cases b <;> simp⟩))
    · simp only [atmConcepts, List.mem_append, List.mem_flatMap, List.mem_range]
      refine Or.inl (Or.inl (Or.inr ⟨m, by omega, ?_⟩))
      have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
  have hcTape : ∀ i < tbl.kT,
      cHead i ∈ atmConcepts tbl n B ∧ cBeforeHead i ∈ atmConcepts tbl n B ∧
      cAfterHead i ∈ atmConcepts tbl n B ∧ cNoHead i ∈ atmConcepts tbl n B ∧
      (∀ b, cNextHead i b ∈ atmConcepts tbl n B) ∧
      (∀ s < 3, cCell i s ∈ atmConcepts tbl n B ∧ cReadUp i s ∈ atmConcepts tbl n B ∧
        cKeepCell i s ∈ atmConcepts tbl n B ∧
        (∀ b, cWrite i b s ∈ atmConcepts tbl n B) ∧
        (∀ b, cMove i b s ∈ atmConcepts tbl n B) ∧
        (∀ b, cHeadMove i b s ∈ atmConcepts tbl n B) ∧
        (∀ b, cWriteCell i b s ∈ atmConcepts tbl n B)) := fun i hi => by
    have hin : ∀ x, (x ∈ [cHead i, cBeforeHead i, cAfterHead i, cNoHead i,
          cNextHead i false, cNextHead i true] ∨
        ∃ s < 3, x ∈ [cCell i s, cReadUp i s, cKeepCell i s,
          cWrite i false s, cWrite i true s, cMove i false s, cMove i true s,
          cHeadMove i false s, cHeadMove i true s, cWriteCell i false s, cWriteCell i true s]) →
        x ∈ atmConcepts tbl n B := by
      intro x hx
      simp only [atmConcepts, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl (Or.inr ⟨i, hi, hx⟩)
    refine ⟨hin _ (Or.inl (by simp)), hin _ (Or.inl (by simp)),
      hin _ (Or.inl (by simp)), hin _ (Or.inl (by simp)),
      fun b => hin _ (Or.inl (by cases b <;> simp)),
      fun s hs => ⟨hin _ (Or.inr ⟨s, hs, by simp⟩), hin _ (Or.inr ⟨s, hs, by simp⟩),
        hin _ (Or.inr ⟨s, hs, by simp⟩), fun b => hin _ (Or.inr ⟨s, hs, by cases b <;> simp⟩),
        fun b => hin _ (Or.inr ⟨s, hs, by cases b <;> simp⟩),
        fun b => hin _ (Or.inr ⟨s, hs, by cases b <;> simp⟩),
        fun b => hin _ (Or.inr ⟨s, hs, by cases b <;> simp⟩)⟩⟩
  have hcFire : ∀ idx < tbl.rows.length, cFire idx ∈ atmConcepts tbl n B := fun idx hidx => by
    simp only [atmConcepts, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨idx, hidx, rfl⟩
  have hbase : (mkATMSROIQTBox tbl n B).base.WellFormed := by
    have h2c : ∀ {a b}, a ∈ atmConcepts tbl n B → b ∈ atmConcepts tbl n B →
        ∀ c ∈ [a, b], c ∈ atmConcepts tbl n B := by
      intro a b ha hb c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ha
      · exact hb
    refine ⟨atmConcepts_nodup tbl n B, atmRoles_nodup B, atmRoles_inv_closed B, fun ax hax => ?_⟩
    dsimp only [mkATMSROIQTBox] at hax ⊢
    simp only [List.mem_append] at hax
    rcases hax with (((hax | hax) | hax) | hax) | hax
    · -- atmTreeAxioms
      simp only [atmTreeAxioms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_map, List.mem_range] at hax
      rcases hax with (((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
        ⟨j, hj, rfl | rfl⟩) | ⟨j, hj, rfl⟩) | ⟨i, hi, hax⟩
      · exact ⟨by simp [hcBasic], hcBasic.2.2.1⟩
      · exact ⟨by simp [hcBasic], hcBasic.2.1⟩
      · exact ⟨by simp [hcBasic], (hcState tbl.initQ hval.2.1).1⟩
      · exact ⟨by simp [hcBasic], (hcOut 0 (by omega)).1⟩
      · exact ⟨by simp [hcBasic], (hcIn 1 (by omega)).1⟩
      · exact ⟨by simp [hcBasic], hcLevel 0 (by omega)⟩
      · exact ⟨hrLeft.2, hcBasic.2.1, hcBasic.2.1⟩
      · exact ⟨hrRight.2, hcBasic.2.1, hcBasic.2.1⟩
      · exact ⟨hrRight.2, hcBasic.1, hcInitHead 1 (by omega) (by omega)⟩
      · exact ⟨hcLevel j (by omega), hrLeft.1, hcLevel (j + 1) (by omega)⟩
      · exact ⟨hcLevel j (by omega), hrRight.1, hcLevel (j + 1) (by omega)⟩
      · exact ⟨hrLeft.2, hcInitHead (j + 1) (by omega) (by omega),
          hcInitHead (j + 2) (by omega) (by omega)⟩
      · have hti := hcTape i hi
        rcases hax with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨s, hs, hax⟩) |
          (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨h2c hcBasic.2.1 (hcLevel B le_rfl), (hti.2.2.2.2.2 0 (by omega)).1⟩
        · exact ⟨by simp [hcInitHead B (by omega) le_rfl], hti.1⟩
        · exact ⟨hrNext.2, hti.1, hti.2.2.1⟩
        · exact ⟨hrNext.2, hti.2.2.1, hti.2.2.1⟩
        · exact ⟨by rw [invRole_invRole]; exact hrNext.1, hti.1, hti.2.1⟩
        · exact ⟨by rw [invRole_invRole]; exact hrNext.1, hti.2.1, hti.2.1⟩
        · exact ⟨by simp [hti], hti.2.2.2.1⟩
        · exact ⟨by simp [hti], hti.2.2.2.1⟩
        · have hts := hti.2.2.2.2.2 s hs
          rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨h2c hti.1 hts.1, hts.2.1⟩
          · exact ⟨hrLeft.1, hts.2.1, hts.2.1⟩
          · exact ⟨hrRight.1, hts.2.1, hts.2.1⟩
          · exact ⟨h2c hti.2.2.2.1 hts.1, hts.2.2.1⟩
          · exact ⟨(hrSame B le_rfl false).2, hts.2.2.1, hts.1⟩
          · exact ⟨(hrSame B le_rfl true).2, hts.2.2.1, hts.1⟩
          · exact ⟨hrLeft.2, hts.2.2.2.1 false, hts.2.2.2.1 false⟩
          · exact ⟨hrRight.2, hts.2.2.2.1 false, hts.2.2.2.1 false⟩
          · exact ⟨hrLeft.2, hts.2.2.2.1 true, hts.2.2.2.1 true⟩
          · exact ⟨hrRight.2, hts.2.2.2.1 true, hts.2.2.2.1 true⟩
          · exact ⟨hrLeft.2, hts.2.2.2.2.1 false, hts.2.2.2.2.1 false⟩
          · exact ⟨hrRight.2, hts.2.2.2.2.1 false, hts.2.2.2.2.1 false⟩
          · exact ⟨hrLeft.2, hts.2.2.2.2.1 true, hts.2.2.2.2.1 true⟩
          · exact ⟨hrRight.2, hts.2.2.2.2.1 true, hts.2.2.2.2.1 true⟩
          · exact ⟨h2c hti.1 (hts.2.2.2.1 false), hts.2.2.2.2.2.2 false⟩
          · exact ⟨h2c hti.1 (hts.2.2.2.1 true), hts.2.2.2.2.2.2 true⟩
          · exact ⟨(hrSame B le_rfl false).2, hts.2.2.2.2.2.2 false, hts.1⟩
          · exact ⟨(hrSame B le_rfl true).2, hts.2.2.2.2.2.2 true, hts.1⟩
          · exact ⟨h2c hti.1 (hts.2.2.2.2.1 false), hts.2.2.2.2.2.1 false⟩
          · exact ⟨h2c hti.1 (hts.2.2.2.2.1 true), hts.2.2.2.2.2.1 true⟩
        · exact ⟨(hrSame B le_rfl false).2, (hti.2.2.2.2.2 1 (by omega)).2.2.2.2.2.1 false, hti.1⟩
        · exact ⟨(hrSame B le_rfl true).2, (hti.2.2.2.2.2 1 (by omega)).2.2.2.2.2.1 true, hti.1⟩
        · exact ⟨hrNext.2, (hti.2.2.2.2.2 2 (by omega)).2.2.2.2.2.1 false, hti.2.2.2.2.1 false⟩
        · exact ⟨hrNext.2, (hti.2.2.2.2.2 2 (by omega)).2.2.2.2.2.1 true, hti.2.2.2.2.1 true⟩
        · exact ⟨by rw [invRole_invRole]; exact hrNext.1,
            (hti.2.2.2.2.2 0 (by omega)).2.2.2.2.2.1 false, hti.2.2.2.2.1 false⟩
        · exact ⟨by rw [invRole_invRole]; exact hrNext.1,
            (hti.2.2.2.2.2 0 (by omega)).2.2.2.2.2.1 true, hti.2.2.2.2.1 true⟩
        · exact ⟨(hrSame B le_rfl false).2, hti.2.2.2.2.1 false, hti.1⟩
        · exact ⟨(hrSame B le_rfl true).2, hti.2.2.2.2.1 true, hti.1⟩
    · -- atmInputAxioms
      simp only [atmInputAxioms, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hax
      obtain ⟨m, hm, (rfl | rfl) | ⟨s, hs, rfl | rfl | rfl⟩⟩ := hax
      · exact ⟨(hrStep false).2, (hcIn m (by omega)).2.1 false, (hcIn m (by omega)).1⟩
      · exact ⟨(hrStep true).2, (hcIn m (by omega)).2.1 true, (hcIn m (by omega)).1⟩
      · exact ⟨h2c (hcIn m (by omega)).1 ((hcIn m (by omega)).2.2 s hs), (hcOut s hs).2⟩
      · exact ⟨(hrStep false).2, (hcIn m (by omega)).2.2 s hs, (hcIn m (by omega)).2.2 s hs⟩
      · exact ⟨(hrStep true).2, (hcIn m (by omega)).2.2 s hs, (hcIn m (by omega)).2.2 s hs⟩
    · -- atmRowAxioms
      obtain ⟨row, hrow, hax⟩ := List.mem_flatMap.mp hax
      obtain ⟨hrIdx, hrQ, hrOut, hrIn, hrReads, hrBr⟩ := hval.2.2 row hrow
      simp only [atmRowAxioms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_range] at hax
      rcases hax with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨m, hm, rfl | rfl⟩) |
        ⟨i, hi, rfl | rfl | rfl | rfl⟩
      · refine ⟨fun c hc => ?_, hcFire row.rowIdx hrIdx⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range] at hc
        rcases hc with (rfl | rfl | rfl) | ⟨i, hi, rfl⟩
        · exact (hcState row.q hrQ).1
        · exact (hcOut row.out hrOut).1
        · exact (hcOut row.inSym hrIn).2
        · exact ((hcTape i hi).2.2.2.2.2 _ (hrReads i hi)).2.1
      · exact ⟨hcFire row.rowIdx hrIdx, (hrStep false).1, hcBasic.2.2.1⟩
      · exact ⟨hcFire row.rowIdx hrIdx, (hrStep true).1, hcBasic.2.2.1⟩
      · refine ⟨(hrStep false).2, hcFire row.rowIdx hrIdx, ?_⟩
        split_ifs with hlt
        · exact (hcState _ hlt).1
        · exact hcBasic.2.2.2.1
      · refine ⟨(hrStep true).2, hcFire row.rowIdx hrIdx, ?_⟩
        split_ifs with hlt
        · exact (hcState _ hlt).1
        · exact hcBasic.2.2.2.1
      · exact ⟨(hrStep false).2, hcFire row.rowIdx hrIdx, (hcOut _ (hrBr false).1).1⟩
      · exact ⟨(hrStep true).2, hcFire row.rowIdx hrIdx, (hcOut _ (hrBr true).1).1⟩
      · have hm' : movePosNat n m (row.inMove false) ≤ n + 1 := by
          dsimp only [movePosNat_def]; split_ifs <;> omega
        exact ⟨h2c (hcFire row.rowIdx hrIdx) (hcIn m (by omega)).1, (hcIn _ hm').2.1 false⟩
      · have hm' : movePosNat n m (row.inMove true) ≤ n + 1 := by
          dsimp only [movePosNat_def]; split_ifs <;> omega
        exact ⟨h2c (hcFire row.rowIdx hrIdx) (hcIn m (by omega)).1, (hcIn _ hm').2.1 true⟩
      · exact ⟨by simp [hcFire row.rowIdx hrIdx],
          ((hcTape i hi).2.2.2.2.2 _ ((hrBr false).2.2.1 i hi)).2.2.2.1 false⟩
      · exact ⟨by simp [hcFire row.rowIdx hrIdx],
          ((hcTape i hi).2.2.2.2.2 _ ((hrBr true).2.2.1 i hi)).2.2.2.1 true⟩
      · exact ⟨by simp [hcFire row.rowIdx hrIdx],
          ((hcTape i hi).2.2.2.2.2 _ ((hrBr false).2.2.2 i hi)).2.2.2.2.1 false⟩
      · exact ⟨by simp [hcFire row.rowIdx hrIdx],
          ((hcTape i hi).2.2.2.2.2 _ ((hrBr true).2.2.2 i hi)).2.2.2.2.1 true⟩
    · -- atmAcceptAxioms
      simp only [atmAcceptAxioms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_range] at hax
      rcases hax with (rfl | rfl | rfl) | ⟨q, hq, hax⟩
      · exact ⟨h2c hcBasic.2.2.2.1 (hcOut 1 (by omega)).1, hcBasic.2.2.2.2.1⟩
      · exact ⟨(hrStep false).1, hcBasic.2.2.2.2.1, hcBasic.2.2.2.2.2.1⟩
      · exact ⟨(hrStep true).1, hcBasic.2.2.2.2.1, hcBasic.2.2.2.2.2.2⟩
      · split_ifs at hax
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hax
          rcases hax with rfl | rfl
          · exact ⟨h2c (hcState q hq).1 hcBasic.2.2.2.2.2.1, (hcState q hq).2⟩
          · exact ⟨h2c (hcState q hq).2 hcBasic.2.2.2.2.2.2, hcBasic.2.2.2.2.1⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hax
          rcases hax with rfl | rfl
          · exact ⟨h2c (hcState q hq).1 hcBasic.2.2.2.2.2.1, hcBasic.2.2.2.2.1⟩
          · exact ⟨h2c (hcState q hq).1 hcBasic.2.2.2.2.2.2, hcBasic.2.2.2.2.1⟩
    · -- atmRoleSubAxioms
      simp only [atmRoleSubAxioms, hB, ↓reduceIte, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hax
      rcases hax with (rfl | rfl) | (rfl | rfl)
      · exact ⟨(hrStep false).1, (hrSame 0 (by omega) false).1⟩
      · exact ⟨(hrStep true).1, (hrSame 0 (by omega) true).1⟩
      · exact ⟨hrRight.2, (hrUp 1 (by omega) (by omega)).1⟩
      · exact ⟨hrLeft.1, (hrDown 1 (by omega) (by omega)).1⟩
  refine HornSROIQTBox.wellFormed_of_acyclic (mkATMSROIQTBox tbl n B) hbase ?_ ?_
    (atmRoleRank B) (atmRoleRank_inv B) ?_ ?_
  · intro c hc
    simp only [mkATMSROIQTBox, atmRoleChains, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_flatMap, List.mem_range] at hc
    rcases hc with ((rfl | ⟨j, hj, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩) |
      ⟨k, hk, rfl | rfl⟩) | ⟨k, hk, rfl | rfl | rfl⟩
    · exact ⟨hrLeft.2, hrRight.1, hrNext.1⟩
    · exact ⟨hrLeft.2, (hrSame j (by omega) false).1, (hrMidL j hj false).1⟩
    · exact ⟨(hrMidL j hj false).1, hrLeft.1, (hrSame (j + 1) (by omega) false).1⟩
    · exact ⟨hrLeft.2, (hrSame j (by omega) true).1, (hrMidL j hj true).1⟩
    · exact ⟨(hrMidL j hj true).1, hrLeft.1, (hrSame (j + 1) (by omega) true).1⟩
    · exact ⟨hrRight.2, (hrSame j (by omega) false).1, (hrMidR j hj false).1⟩
    · exact ⟨(hrMidR j hj false).1, hrRight.1, (hrSame (j + 1) (by omega) false).1⟩
    · exact ⟨hrRight.2, (hrSame j (by omega) true).1, (hrMidR j hj true).1⟩
    · exact ⟨(hrMidR j hj true).1, hrRight.1, (hrSame (j + 1) (by omega) true).1⟩
    · exact ⟨hrRight.2, (hrUp (k + 1) (by omega) (by omega)).1,
        (hrUp (k + 2) (by omega) (by omega)).1⟩
    · exact ⟨(hrDown (k + 1) (by omega) (by omega)).1, hrLeft.1,
        (hrDown (k + 2) (by omega) (by omega)).1⟩
    · exact ⟨(hrUp (k + 1) (by omega) (by omega)).1, hrLeft.2,
        (hrB1 (k + 1) (by omega) (by omega)).1⟩
    · exact ⟨(hrB1 (k + 1) (by omega) (by omega)).1, hrRight.1,
        (hrB2 (k + 1) (by omega) (by omega)).1⟩
    · exact ⟨(hrB2 (k + 1) (by omega) (by omega)).1,
        (hrDown (k + 1) (by omega) (by omega)).1, hrNext.1⟩
  · intro c r d hmem
    simp only [mkATMSROIQTBox, List.mem_append] at hmem
    rcases hmem with (((h | h) | h) | h) | h
    · simp only [atmTreeAxioms, axForall, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_flatMap, List.mem_map, List.mem_range] at h
      rcases h with (((h | h | h | h | h | h | h | h | h) | ⟨_, _, h | h⟩) | ⟨_, _, h⟩) |
        ⟨_, _, ((h | h | h | h | h | h | h | h) |
          ⟨_, _, h | h | h | h | h | h | h | h | h | h |
            h | h | h | h | h | h | h | h | h | h⟩) |
          (h | h | h | h | h | h | h | h)⟩ <;> cases h
    · simp only [atmInputAxioms, axForall, List.mem_flatMap, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at h
      obtain ⟨_, _, (h | h) | ⟨_, _, h | h | h⟩⟩ := h <;> cases h
    · simp only [List.mem_flatMap, atmRowAxioms, axForall, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at h
      obtain ⟨_, _, ((h | h | h | h | h | h | h) | ⟨_, _, h | h⟩) | ⟨_, _, h | h | h | h⟩⟩ := h <;>
        cases h
    · simp only [atmAcceptAxioms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap] at h
      rcases h with (h | h | h) | ⟨_, _, h⟩
      · cases h
      · cases h
      · cases h
      · split_ifs at h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h <;> cases h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h <;> cases h
    · simp only [atmRoleSubAxioms, hB, ↓reduceIte, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at h
      rcases h with (h | h) | (h | h) <;> cases h
  · intro r s hrs
    simp only [mkATMSROIQTBox, List.mem_append] at hrs
    have hnot : ∀ ax ∈ atmTreeAxioms tbl B ++ atmInputAxioms n ++
        tbl.rows.flatMap (atmRowAxioms tbl n) ++ atmAcceptAxioms tbl,
        ax ≠ HornALCHOIQAxiom.roleSub r s := by
      intro ax hax heq; subst heq
      simp only [List.mem_append] at hax
      rcases hax with ((h | h) | h) | h
      · simp only [atmTreeAxioms, axForall, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_flatMap, List.mem_map, List.mem_range] at h
        rcases h with (((h | h | h | h | h | h | h | h | h) | ⟨_, _, h | h⟩) | ⟨_, _, h⟩) |
          ⟨_, _, ((h | h | h | h | h | h | h | h) |
            ⟨_, _, h | h | h | h | h | h | h | h | h | h |
              h | h | h | h | h | h | h | h | h | h⟩) |
            (h | h | h | h | h | h | h | h)⟩ <;> cases h
      · simp only [atmInputAxioms, axForall, List.mem_flatMap, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at h
        obtain ⟨_, _, (h | h) | ⟨_, _, h | h | h⟩⟩ := h <;> cases h
      · simp only [List.mem_flatMap, atmRowAxioms, axForall, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at h
        obtain ⟨_, _, ((h | h | h | h | h | h | h) | ⟨_, _, h | h⟩) |
          ⟨_, _, h | h | h | h⟩⟩ := h <;> cases h
      · simp only [atmAcceptAxioms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap] at h
        rcases h with (h | h | h) | ⟨_, _, h⟩
        · cases h
        · cases h
        · cases h
        · split_ifs at h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h <;> cases h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h <;> cases h
    rcases hrs with h | h
    · exact absurd rfl (hnot _ (by simp only [List.mem_append]; exact h))
    · simp only [atmRoleSubAxioms, hB, ↓reduceIte, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at h
      left
      rcases h with (h | h) | (h | h) <;>
        (cases h; simp [
          atmRoleRank, rStep, rSame, rRight, rLeft, rGoUpR, rGoDownL, invRole_def, rId])
  · intro r₁ r₂ s hmem
    simp only [mkATMSROIQTBox, atmRoleChains, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_flatMap, List.mem_range] at hmem
    rcases hmem with ((h | ⟨j, hj, h | h | h | h | h | h | h | h⟩) |
      ⟨k, hk, h | h⟩) | ⟨k, hk, h | h | h⟩ <;>
      (cases h;
       simp [atmRoleRank, rLeft, rRight, rSame, rMidL, rMidR,
         rGoUpR, rGoDownL, rBridge1, rBridge2, rNext, rId, invRole_def])
    all_goals omega

end Papers.arxiv_2203_09361
