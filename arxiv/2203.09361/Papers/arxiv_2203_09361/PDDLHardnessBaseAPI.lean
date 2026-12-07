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

public import Papers.arxiv_2203_09361.PDDLHardnessBase

/-!
# Definitional API Lemmas for `PDDLHardnessBase`

Public equation lemmas for exposed definitions in `PDDLHardnessBase` so downstream modules
rewrite with explicit API lemmas rather than unfolding imported definitions directly.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM Cslib.Complexity

theorem inputSymAt_def (w : List Bool) (p : ℕ) :
    inputSymAt w p = (
  if p == 0 then 0
  else if p ≤ w.length then (if w.getD (p - 1) false then 2 else 1)
  else 0
) := rfl

theorem mkAcceptRule_def (tbl : TMTable) (B : ℕ) :
    mkAcceptRule tbl B =
    ⟨⟨pAccept, []⟩, [⟨true, ⟨pState B tbl.kT tbl.numStates 1, varVec B 0⟩⟩]⟩ := rfl

theorem mkInertiaRules_def (kT B : ℕ) :
    mkInertiaRules kT B = (
  let tVec := varVec B 0
  let t'Vec := varVec B 1
  let pVec := varVec B 2
  let hVec := varVec B 3
  (List.range kT).flatMap fun i =>
    (List.range 3).map fun s =>
      ⟨⟨pWTape B kT i s, t'Vec ++ pVec⟩,
        [ ⟨true, ⟨pSucc B, tVec ++ t'Vec⟩⟩,
          ⟨true, ⟨pWHead B i, tVec ++ hVec⟩⟩,
          ⟨true, ⟨pNeq B, pVec ++ hVec⟩⟩,
          ⟨true, ⟨pWTape B kT i s, tVec ++ pVec⟩⟩ ]⟩
) := rfl

theorem mkInitRules_def (tbl : TMTable) (B : ℕ) :
    mkInitRules tbl B = (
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
) := rfl

theorem mkNeqRules_def (B : ℕ) :
    mkNeqRules B = (
  (List.range B).flatMap fun j =>
    let mkDir (a b : ℕ) : DatalogRule :=
      let xVec := (List.range B).map fun i => if i == j then Term.const a else Term.var i
      let yVec := (List.range B).map fun i => if i == j then Term.const b else Term.var (B + i)
      let xVars := ((List.range B).filter fun i => i != j).map Term.var
      let yVars := ((List.range B).filter fun i => i != j).map fun i => Term.var (B + i)
      ⟨⟨pNeq B, xVec ++ yVec⟩, bitLits (xVars ++ yVars)⟩
    [mkDir 0 1, mkDir 1 0]
) := rfl

theorem mkRowBody_def (kT B : ℕ) (row : TMTransRow) :
    mkRowBody kT B row = (
  let tVec := varVec B 0
  let t'Vec := varVec B 1
  let inVec := varVec B 2
  let in'Vec := varVec B 3
  let hVec (i : ℕ) := varVec B (4 + 2 * i)
  let h'Vec (i : ℕ) := varVec B (4 + 2 * i + 1)
  let baseBody : List Literal :=
    [ ⟨true, ⟨pSucc B, tVec ++ t'Vec⟩⟩,
      ⟨true, ⟨pState B kT row.q row.out, tVec⟩⟩,
      ⟨true, ⟨pInHead B, tVec ++ inVec⟩⟩,
      ⟨true, ⟨pInSym B row.inSym, inVec⟩⟩,
      ⟨true, ⟨pInNext B row.inMove, inVec ++ in'Vec⟩⟩ ]
  let workBody : List Literal :=
    (List.range kT).flatMap fun i =>
      let rSym := row.wReads.getD i 0
      let mv := row.wMoves.getD i 1
      let common :=
        [ ⟨true, ⟨pWHead B i, tVec ++ hVec i⟩⟩,
          ⟨true, ⟨pWTape B kT i rSym, tVec ++ hVec i⟩⟩ ]
      if mv == 2 then common ++ [⟨true, ⟨pSucc B, hVec i ++ h'Vec i⟩⟩]
      else if mv == 0 then common ++ [⟨true, ⟨pSucc B, h'Vec i ++ hVec i⟩⟩]
      else common
  baseBody ++ workBody
) := rfl

theorem mkRowRules_def (kT B : ℕ) (row : TMTransRow) :
    mkRowRules kT B row = (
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
) := rfl

theorem mkTMInit_def (B : ℕ) (w : List Bool) :
    mkTMInit B w = (
  let n := w.length
  let bits : State := [⟨pTMBit, [0]⟩, ⟨pTMBit, [1]⟩]
  let inSyms : State :=
    (List.range (n + 2)).map fun p => ⟨pInSym B (inputSymAt w p), natBits B p⟩
  let inNexts : State :=
    (List.range (n + 2)).flatMap fun p =>
      (List.range 3).map fun d =>
        ⟨pInNext B d, natBits B p ++ natBits B (movePosNat n p d)⟩
  bits ++ inSyms ++ inNexts
) := rfl

theorem mkTMPDDLTask_def (tbl : TMTable) (B : ℕ) (w : List Bool) :
    mkTMPDDLTask tbl B w =
      { domain :=
          { basePreds := tmBasePreds B
            derPreds := tmDerPreds tbl B
            actions := []
            rules := mkTMRules tbl B
            numStrata := 1
            strataTable := [] }
        objs := [0, 1]
        init := mkTMInit B w
        goal := FOFormula.atom ⟨pAccept, []⟩ } := rfl

theorem mkTMRules_def (tbl : TMTable) (B : ℕ) :
    mkTMRules tbl B = (
  mkSuccRules B ++ mkNeqRules B ++ mkInitRules tbl B ++
    tbl.rows.flatMap (mkRowRules tbl.kT B) ++ mkInertiaRules tbl.kT B ++ [mkAcceptRule tbl B]
  ) := rfl

theorem movePosNat_def (n p d : ℕ) :
    movePosNat n p d = (
  if d == 0 then (if p == 0 then 0 else p - 1)
  else if d == 1 then p
  else if p < n + 1 then p + 1 else n + 1
) := rfl

theorem natBits_def (B x : ℕ) :
    natBits B x = (
  (List.range B).map fun j => if x.testBit j then 1 else 0
) := rfl

theorem optBoolIdx_eq1 :
    optBoolIdx none = 0 := rfl

theorem optBoolIdx_eq2 :
    optBoolIdx (some false) = 1 := rfl

theorem optBoolIdx_eq3 :
    optBoolIdx (some true) = 2 := rfl

theorem outStatus_eq1 :
    outStatus [] = 0 := rfl

theorem outStatus_eq2 :
    outStatus [true] = 1 := rfl

theorem pAccept_def : pAccept = ⟨10, 0⟩ := rfl

theorem pInHead_def (B : ℕ) : pInHead B = ⟨13, 2 * B⟩ := rfl

theorem pInNext_def (B d : ℕ) : pInNext B d = ⟨4 + d, 2 * B⟩ := rfl

theorem pInSym_def (B s : ℕ) : pInSym B s = ⟨1 + s, B⟩ := rfl

theorem pNeq_def (B : ℕ) : pNeq B = ⟨12, 2 * B⟩ := rfl

theorem pState_def (B kT q out : ℕ) : pState B kT q out = ⟨20 + 4 * kT + 3 * q + out, B⟩ := rfl

theorem pSucc_def (B : ℕ) : pSucc B = ⟨11, 2 * B⟩ := rfl

theorem pTMBit_def : pTMBit = ⟨0, 1⟩ := rfl

theorem pWHead_def (B i : ℕ) : pWHead B i = ⟨20 + i, 2 * B⟩ := rfl

theorem pWTape_def (B kT i s : ℕ) : pWTape B kT i s = ⟨20 + kT + 3 * i + s, 2 * B⟩ := rfl

theorem signIdx_eq1 :
    signIdx SignType.neg = 0 := rfl

theorem signIdx_eq2 :
    signIdx SignType.zero = 1 := rfl

theorem signIdx_eq3 :
    signIdx SignType.pos = 2 := rfl

theorem stepOutStatus_eq1 (out : ℕ) :
    stepOutStatus out none = out := rfl

theorem stepOutStatus_eq2 (out : ℕ) :
    stepOutStatus out (some true) = if (out == 0) = true then 1 else 2 := rfl

theorem stepOutStatus_eq3 (out : ℕ) :
    stepOutStatus out (some false) = 2 := rfl

theorem varVec_def (B block : ℕ) :
    varVec B block = (
  (List.range B).map fun j => Term.var (block * B + j)
) := rfl

theorem outStatus_unfold (l : List Bool) :
    outStatus l = match l with | [] => 0 | [true] => 1 | _ => 2 := rfl

theorem stepOutStatus_unfold (out : ℕ) (opt : Option Bool) :
    stepOutStatus out opt = match opt with
      | none => out
      | some true => if out == 0 then 1 else 2
      | some false => 2 := rfl

end Papers.arxiv_2203_09361
