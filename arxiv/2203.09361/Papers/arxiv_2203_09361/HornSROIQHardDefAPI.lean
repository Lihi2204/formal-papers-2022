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

public import Papers.arxiv_2203_09361.HornSROIQHardDef

/-!
# Definitional API Lemmas for `HornSROIQHardDef`

Public equation lemmas for exposed definitions in `HornSROIQHardDef` so downstream modules
rewrite with explicit API lemmas rather than unfolding imported definitions directly.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM Cslib.Complexity

theorem ATMRow.inMove_def (r : ATMRow) (b : Bool) :
    ATMRow.inMove r b = (
 if b then r.inMove1 else r.inMove0
  ) := rfl

theorem ATMRow.nextOut_def (r : ATMRow) (b : Bool) :
    ATMRow.nextOut r b = (
 if b then r.nextOut1 else r.nextOut0
  ) := rfl

theorem ATMRow.nextQ_def (r : ATMRow) (b : Bool) :
    ATMRow.nextQ r b = (
 if b then r.nextQ1 else r.nextQ0
  ) := rfl

theorem ATMRow.wMoves_def (r : ATMRow) (b : Bool) :
    ATMRow.wMoves r b = (
  if b then r.wMoves1 else r.wMoves0
  ) := rfl

theorem ATMRow.wWrites_def (r : ATMRow) (b : Bool) :
    ATMRow.wWrites r b = (
  if b then r.wWrites1 else r.wWrites0
  ) := rfl

theorem allWReads_eq1 :
    allWReads 0 = [[]] := rfl

theorem allWReads_eq2 (k : ℕ) :
    allWReads k.succ =
        List.flatMap (fun s => List.map (fun rest => s :: rest) (allWReads k))
          (List.range 3) :=
  rfl

theorem atmAcceptAction_def :
    atmAcceptAction = (
  { params := [0]
    pre := .ucq (iqQuery cAcc 0) [0]
    effs := [⟨[], .not (.atom ⟨atmGoalPred, []⟩), [⟨atmGoalPred, []⟩], []⟩] }
) := rfl

theorem atmAcceptAxioms_def (tbl : ATMTable) :
    atmAcceptAxioms tbl = (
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
  ) := rfl

theorem atmConcepts_def (tbl : ATMTable) (n B : ℕ) :
    atmConcepts tbl n B = (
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
  ) := rfl

theorem atmDomainPreds_def (tbl : ATMTable) (n B : ℕ) :
    atmDomainPreds tbl n B =
    atmGoalPred :: (atmConcepts tbl n B).map conceptPred ++ (atmRoles B).map rolePred := rfl

theorem atmFwdRoles_def (B : ℕ) :
    atmFwdRoles B = (
  [rLeft, rRight, rStep false, rStep true, rNext] ++
  ((List.range (B + 1)).flatMap fun j => [rSame j false, rSame j true]) ++
  ((List.range B).flatMap fun j => [rMidL j false, rMidL j true, rMidR j false, rMidR j true]) ++
  ((List.range (B - 1)).flatMap fun k =>
    [rGoUpR (k + 1), rGoDownL (k + 1), rBridge1 (k + 1), rBridge2 (k + 1)])
) := rfl

theorem atmGoalPred_def : atmGoalPred = ⟨0, 0⟩ := rfl

theorem atmInputAxioms_def (n : ℕ) :
    atmInputAxioms n = (
  (List.range (n + 2)).flatMap fun m =>
    [axForall (cInPosStep false m) (rStep false) (cInPos m),
     axForall (cInPosStep true m) (rStep true) (cInPos m)] ++
    ((List.range 3).flatMap fun s =>
      [.conj [cInPos m, cInSym m s] (some (cCurInSym s)),
       axForall (cInSym m s) (rStep false) (cInSym m s),
       axForall (cInSym m s) (rStep true) (cInSym m s)])
) := rfl

theorem atmRoleChains_def (B : ℕ) :
    atmRoleChains B = (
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
) := rfl

theorem atmRoleSubAxioms_def (B : ℕ) :
    atmRoleSubAxioms B = (
  [.roleSub (rStep false) (rSame 0 false),
   .roleSub (rStep true) (rSame 0 true)] ++
  (if 2 ≤ B then [.roleSub (invRole rRight) (rGoUpR 1), .roleSub rLeft (rGoDownL 1)] else [])
) := rfl

theorem atmRowAxioms_def (tbl : ATMTable) (n : ℕ) (row : ATMRow) :
    atmRowAxioms tbl n row = (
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
) := rfl

theorem atmTreeAxioms_def (tbl : ATMTable) (B : ℕ) :
    atmTreeAxioms tbl B = (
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
  ) := rfl

theorem axForall_def (c r d : ℕ) : axForall c r d = .exL (invRole r) c d := rfl

theorem cAcc_def : cAcc = cId 4 0 := rfl

theorem cAfterHead_def (i : ℕ) : cAfterHead i = cId 17 i := rfl

theorem cBeforeHead_def (i : ℕ) : cBeforeHead i = cId 16 i := rfl

theorem cCell_def (i sym : ℕ) : cCell i sym = cId 19 (3 * i + sym) := rfl

theorem cCfg_def : cCfg = cId 2 0 := rfl

theorem cCurInSym_def (sym : ℕ) : cCurInSym sym = cId 11 sym := rfl

theorem cFire_def (rowIdx : ℕ) : cFire rowIdx = cId 25 rowIdx := rfl

theorem cHalted_def : cHalted = cId 3 0 := rfl

theorem cHasAcc_def (b : Bool) :
    cHasAcc b = (
 cId 5 (if b then 1 else 0)
) := rfl

theorem cHead_def (i : ℕ) : cHead i = cId 15 i := rfl

theorem cHeadMove_def (i : ℕ) (b : Bool) (mv : ℕ) :
    cHeadMove i b mv = (
  cId 23 (6 * i + 3 * (if b then 1 else 0) + mv)
) := rfl

theorem cId_def (tag idx : ℕ) : cId tag idx = tag + 64 * idx := rfl

theorem cInPos_def (m : ℕ) : cInPos m = cId 12 m := rfl

theorem cInPosStep_def (b : Bool) (m : ℕ) :
    cInPosStep b m = (
 cId 14 (2 * m + if b then 1 else 0)
) := rfl

theorem cInSym_def (m sym : ℕ) : cInSym m sym = cId 13 (3 * m + sym) := rfl

theorem cInitHead_def (j : ℕ) : cInitHead j = cId 7 j := rfl

theorem cInitNode_def : cInitNode = cId 1 0 := rfl

theorem cInitRoot_def : cInitRoot = cId 0 0 := rfl

theorem cKeepCell_def (i sym : ℕ) : cKeepCell i sym = cId 26 (3 * i + sym) := rfl

theorem cLevel_def (j : ℕ) : cLevel j = cId 6 j := rfl

theorem cMove_def (i : ℕ) (b : Bool) (mv : ℕ) :
    cMove i b mv = (
  cId 22 (6 * i + 3 * (if b then 1 else 0) + mv)
) := rfl

theorem cNextHead_def (i : ℕ) (b : Bool) :
    cNextHead i b = (
 cId 24 (2 * i + if b then 1 else 0)
) := rfl

theorem cNoHead_def (i : ℕ) : cNoHead i = cId 18 i := rfl

theorem cOut_def (out : ℕ) : cOut out = cId 10 out := rfl

theorem cReadUp_def (i sym : ℕ) : cReadUp i sym = cId 20 (3 * i + sym) := rfl

theorem cState_def (q : ℕ) : cState q = cId 8 q := rfl

theorem cUnivHalf_def (q : ℕ) : cUnivHalf q = cId 9 q := rfl

theorem cWrite_def (i : ℕ) (b : Bool) (sym : ℕ) :
    cWrite i b sym = (
  cId 21 (6 * i + 3 * (if b then 1 else 0) + sym)
) := rfl

theorem cWriteCell_def (i : ℕ) (b : Bool) (sym : ℕ) :
    cWriteCell i b sym = (
  cId 27 (6 * i + 3 * (if b then 1 else 0) + sym)
) := rfl

theorem compileATM_def {kT numStates : ℕ} {State : Type} (atm : MultiTapeATM kT Bool State)
    (eS : State ≃ Fin numStates) :
    compileATM atm eS = (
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
) := rfl

theorem mkATMSROIQDomain_def (tbl : ATMTable) (n B : ℕ) :
    mkATMSROIQDomain tbl n B = (
  { preds := atmDomainPreds tbl n B
    actions := [atmAcceptAction]
    tbox := (mkATMSROIQTBox tbl n B).toTBox }
) := rfl

theorem mkATMSROIQInit_def (w : List Bool) :
    mkATMSROIQInit w = (
  ⟨conceptPred cInitRoot, [0]⟩ ::
    (List.range (w.length + 2)).map fun m => ⟨conceptPred (cInSym m (inputSymAt w m)), [0]⟩
) := rfl

theorem mkATMSROIQTBox_def (tbl : ATMTable) (n B : ℕ) :
    mkATMSROIQTBox tbl n B =
      { base :=
          { concepts := atmConcepts tbl n B
            roles := atmRoles B
            inds := []
            axioms := atmTreeAxioms tbl B ++ atmInputAxioms n ++
              tbl.rows.flatMap (atmRowAxioms tbl n) ++ atmAcceptAxioms tbl ++ atmRoleSubAxioms B }
        roleChains := atmRoleChains B } := rfl

theorem mkATMSROIQTask_def (tbl : ATMTable) (B : ℕ) (w : List Bool) :
    mkATMSROIQTask tbl B w = (
  { domain := mkATMSROIQDomain tbl w.length B
    objs := [0]
    init := mkATMSROIQInit w
    goal := ⟨atmGoalPred, []⟩ }
) := rfl

theorem rBridge1_def (k : ℕ) : rBridge1 k = rId 8 k := rfl

theorem rBridge2_def (k : ℕ) : rBridge2 k = rId 9 k := rfl

theorem rGoDownL_def (k : ℕ) : rGoDownL k = rId 7 k := rfl

theorem rGoUpR_def (k : ℕ) : rGoUpR k = rId 6 k := rfl

theorem rId_def (tag idx : ℕ) : rId tag idx = 2 * (tag + 16 * idx) := rfl

theorem rLeft_def : rLeft = rId 0 0 := rfl

theorem rMidL_def (j : ℕ) (b : Bool) :
    rMidL j b = (
 rId 4 (2 * j + if b then 1 else 0)
) := rfl

theorem rMidR_def (j : ℕ) (b : Bool) :
    rMidR j b = (
 rId 5 (2 * j + if b then 1 else 0)
) := rfl

theorem rNext_def : rNext = rId 10 0 := rfl

theorem rRight_def : rRight = rId 1 0 := rfl

theorem rSame_def (j : ℕ) (b : Bool) :
    rSame j b = (
 rId 3 (2 * j + if b then 1 else 0)
) := rfl

theorem rStep_def (b : Bool) :
    rStep b = (
 rId 2 (if b then 1 else 0)
) := rfl

end Papers.arxiv_2203_09361
