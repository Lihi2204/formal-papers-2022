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

public import Papers.arxiv_2203_09361.DLBase

/-!
# Definitional API Lemmas for `DLBase`

Public equation lemmas for exposed definitions in `DLBase` so downstream modules
rewrite with explicit API lemmas rather than unfolding imported definitions directly.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM Cslib.Complexity

theorem ALCITBox.toTBox_def (T : ALCITBox) :
    ALCITBox.toTBox T = T.gcis.map DLGCI.toFO ++ T.roles.map invRoleFO := rfl

theorem DLConcept.astSize_eq1 :
    DLConcept.top.astSize = 1 := rfl

theorem DLConcept.astSize_eq2 :
    DLConcept.bot.astSize = 1 := rfl

theorem DLConcept.astSize_eq3 (c : ℕ) :
    (DLConcept.atom c).astSize = 1 := rfl

theorem DLConcept.astSize_eq4 (C : DLConcept) :
    C.neg.astSize = C.astSize + 1 := rfl

theorem DLConcept.astSize_eq5 (r : ℕ) (C : DLConcept) :
    (DLConcept.existsR r C).astSize = C.astSize + 1 := rfl

theorem DLConcept.astSize_eq6 (r : ℕ) (C : DLConcept) :
    (DLConcept.forallR r C).astSize = C.astSize + 1 := rfl

theorem DLConcept.astSize_eq7 (C D : DLConcept) :
    (C.and D).astSize = C.astSize + D.astSize + 1 := rfl

theorem DLConcept.astSize_eq8 (C D : DLConcept) :
    (C.or D).astSize = C.astSize + D.astSize + 1 := rfl

theorem DLConcept.eval_eq1 {Δ : Type*} (I : Interpretation Δ) (x : Δ) :
    DLConcept.eval I DLConcept.top x = True := rfl

theorem DLConcept.eval_eq2 {Δ : Type*} (I : Interpretation Δ) (x : Δ) :
    DLConcept.eval I DLConcept.bot x = False := rfl

theorem DLConcept.eval_eq3 {Δ : Type*} (I : Interpretation Δ) (x : Δ) (c : ℕ) :
    DLConcept.eval I (DLConcept.atom c) x = I.interp (conceptPred c) [x] := rfl

theorem DLConcept.eval_eq4 {Δ : Type*} (I : Interpretation Δ) (x : Δ) (C : DLConcept) :
    DLConcept.eval I C.neg x = ¬DLConcept.eval I C x := rfl

theorem DLConcept.eval_eq5 {Δ : Type*} (I : Interpretation Δ) (x : Δ) (C D : DLConcept) :
    DLConcept.eval I (C.and D) x = (DLConcept.eval I C x ∧ DLConcept.eval I D x) := rfl

theorem DLConcept.eval_eq6 {Δ : Type*} (I : Interpretation Δ) (x : Δ) (C D : DLConcept) :
    DLConcept.eval I (C.or D) x = (DLConcept.eval I C x ∨ DLConcept.eval I D x) := rfl

theorem DLConcept.eval_eq7 {Δ : Type*} (I : Interpretation Δ) (x : Δ) (r : ℕ) (C : DLConcept) :
    DLConcept.eval I (DLConcept.existsR r C) x =
        ∃ y, I.interp (rolePred r) [x, y] ∧ DLConcept.eval I C y :=
  rfl

theorem DLConcept.eval_eq8 {Δ : Type*} (I : Interpretation Δ) (x : Δ) (r : ℕ) (C : DLConcept) :
    DLConcept.eval I (DLConcept.forallR r C) x =
        ∀ (y : Δ), I.interp (rolePred r) [x, y] → DLConcept.eval I C y :=
  rfl

theorem DLConcept.imp_def (C D : DLConcept) : DLConcept.imp C D = .or (.neg C) D := rfl

theorem DLConcept.maxId_eq1 :
    DLConcept.top.maxId = 0 := rfl

theorem DLConcept.maxId_eq2 :
    DLConcept.bot.maxId = 0 := rfl

theorem DLConcept.maxId_eq3 (c : ℕ) :
    (DLConcept.atom c).maxId = c := rfl

theorem DLConcept.maxId_eq4 (C : DLConcept) :
    C.neg.maxId = C.maxId := rfl

theorem DLConcept.maxId_eq5 (C D : DLConcept) :
    (C.and D).maxId = max C.maxId D.maxId := rfl

theorem DLConcept.maxId_eq6 (C D : DLConcept) :
    (C.or D).maxId = max C.maxId D.maxId := rfl

theorem DLConcept.maxId_eq7 (r : ℕ) (C : DLConcept) :
    (DLConcept.existsR r C).maxId = max r C.maxId := rfl

theorem DLConcept.maxId_eq8 (r : ℕ) (C : DLConcept) :
    (DLConcept.forallR r C).maxId = max r C.maxId := rfl

theorem SHTBox.toTBox_def (T : SHTBox) :
    SHTBox.toTBox T = (
  T.gcis.map DLGCI.toFO ++
  T.roleSubs.map (fun p => (HornALCHOIQAxiom.roleSub p.1 p.2).toFO) ++
  T.transRoles.map (fun r => roleChainFO r r r)
  ) := rfl

theorem atmDLConcepts_def (tbl : ATMTable) (n B : ℕ) :
    atmDLConcepts tbl n B = (
  let D := B + tapeBitsOf tbl.kT + 1
  [cInitRoot, dCfg, dInitNode, dCurBit, dExpBit, dClone, dFresh, dReject,
    dExec false, dExec true] ++
  (List.range (D + 1)).map dLevel ++
  (List.range D).map dAddrBit ++
  (List.range (tbl.numStates + 1)).map dState ++
  (List.range 3).map dOut ++
  (List.range (n + 2)).map dInPos ++
  (List.range 3).map dCurInSym ++
  ((List.range (n + 2)).flatMap fun m => (List.range 3).map fun s => cInSym m s) ++
  ((List.range tbl.kT).flatMap fun i => (List.range B).map fun j => dWorkHead B i j) ++
  ((List.range tbl.kT).flatMap fun i => (List.range B).map fun j => dNextWorkHead B i j) ++
  ((List.range tbl.kT).flatMap fun i => (List.range (B + 1)).map fun j => dCarry B i j) ++
  ((List.range tbl.kT).flatMap fun i => (List.range (B + 1)).map fun j => dBorrow B i j) ++
  ((List.range tbl.kT).flatMap fun i => (List.range (B + 1)).map fun j => dHeadMatch B i j) ++
  ((List.range tbl.kT).flatMap fun i => (List.range 3).map fun s => dReadSym i s) ++
  ((List.range tbl.kT).flatMap fun i => (List.range 3).map fun s => dWriteSym i s) ++
  ((List.range tbl.kT).flatMap fun i => (List.range 3).map fun mv => dMove i mv) ++
  (List.range 3).map dInMove ++
  (List.range tbl.rows.length).map dRow
) := rfl

theorem atmDLGCIs_def (tbl : ATMTable) (n B : ℕ) (mod : DLMod) :
    atmDLGCIs tbl n B mod = (
  atmInitGCIs tbl B ++ atmInputGCIs n mod ++ atmReadGuessGCIs tbl ++
  atmTreeGenGCIs tbl B mod ++ atmHeadMatchGCIs tbl B mod ++ atmLeafGCIs tbl B ++
  atmHeadUpdGCIs tbl B mod ++ atmModeGCIs tbl mod ++ atmRowGCIs tbl mod
  ) := rfl

theorem atmHeadMatchGCIs_def (tbl : ATMTable) (B : ℕ) (mod : DLMod) :
    atmHeadMatchGCIs tbl B mod = (
  let tapeBits := tapeBitsOf tbl.kT
  (List.range tbl.kT).flatMap fun i =>
    [ (.atom dCfg, .atom (dHeadMatch B i 0)) ] ++
    ((List.range B).flatMap fun d =>
      ((List.range B).flatMap fun j =>
        if d < j then
          [ (.and (.atom (dLevel d)) (.atom (dWorkHead B i j)),
              mod.treeAll d (.atom (dWorkHead B i j))),
            (.and (.atom (dLevel d)) (.neg (.atom (dWorkHead B i j))),
              mod.treeAll d (.neg (.atom (dWorkHead B i j)))) ]
        else []) ++
      [ (.and (.atom (dLevel d)) (.and (.atom (dHeadMatch B i d)) (.atom (dWorkHead B i d))),
          mod.treeAll d (.imp (.atom (dAddrBit d)) (.atom (dHeadMatch B i (d + 1))))),
        (.and (.atom (dLevel d))
          (.and (.atom (dHeadMatch B i d)) (.neg (.atom (dWorkHead B i d)))),
          mod.treeAll d (.imp (.neg (.atom (dAddrBit d))) (.atom (dHeadMatch B i (d + 1))))),
        (.and (.atom (dLevel d)) (.neg (.atom (dHeadMatch B i d))),
          mod.treeAll d (.neg (.atom (dHeadMatch B i (d + 1))))),
        (.and (.atom (dLevel d)) (.atom (dWorkHead B i d)),
          mod.treeAll d (.imp (.neg (.atom (dAddrBit d))) (.neg (.atom (dHeadMatch B i (d + 1)))))),
        (.and (.atom (dLevel d)) (.neg (.atom (dWorkHead B i d))),
          mod.treeAll d (.imp (.atom (dAddrBit d)) (.neg (.atom (dHeadMatch B i (d + 1)))))) ]) ++
    ((List.range (tapeBits + 1)).flatMap fun t =>
      [ (.and (.atom (dLevel (B + t))) (.atom (dHeadMatch B i B)),
          mod.treeAll (B + t) (.atom (dHeadMatch B i B))),
        (.and (.atom (dLevel (B + t))) (.neg (.atom (dHeadMatch B i B))),
          mod.treeAll (B + t) (.neg (.atom (dHeadMatch B i B)))) ])
) := rfl

theorem atmHeadUpdGCIs_def (tbl : ATMTable) (B : ℕ) (mod : DLMod) :
    atmHeadUpdGCIs tbl B mod = (
  (List.range tbl.kT).flatMap fun i =>
    [ (.atom dCfg, .atom (dCarry B i B)),
      (.atom dCfg, .atom (dBorrow B i B)) ] ++
    ((List.range B).flatMap fun d =>
      [ (.and (.atom dCfg) (.and (.atom (dWorkHead B i d)) (.atom (dCarry B i (d + 1)))),
          .atom (dCarry B i d)),
        (.and (.atom dCfg) (.neg (.atom (dWorkHead B i d))), .neg (.atom (dCarry B i d))),
        (.and (.atom dCfg) (.neg (.atom (dCarry B i (d + 1)))), .neg (.atom (dCarry B i d))),
        (.and (.atom dCfg) (.and (.neg (.atom (dWorkHead B i d))) (.atom (dBorrow B i (d + 1)))),
          .atom (dBorrow B i d)),
        (.and (.atom dCfg) (.atom (dWorkHead B i d)), .neg (.atom (dBorrow B i d))),
        (.and (.atom dCfg) (.neg (.atom (dBorrow B i (d + 1)))), .neg (.atom (dBorrow B i d))),
        (.and (.atom dCfg) (.and (.atom (dMove i 1)) (.atom (dWorkHead B i d))),
          .atom (dNextWorkHead B i d)),
        (.and (.atom dCfg) (.and (.atom (dMove i 1)) (.neg (.atom (dWorkHead B i d)))),
          .neg (.atom (dNextWorkHead B i d))),
        (.and (.atom dCfg) (.and (.atom (dMove i 2))
          (.and (.atom (dWorkHead B i d)) (.neg (.atom (dCarry B i (d + 1)))))),
          .atom (dNextWorkHead B i d)),
        (.and (.atom dCfg) (.and (.atom (dMove i 2))
          (.and (.neg (.atom (dWorkHead B i d))) (.atom (dCarry B i (d + 1))))),
          .atom (dNextWorkHead B i d)),
        (.and (.atom dCfg) (.and (.atom (dMove i 2))
          (.and (.atom (dWorkHead B i d)) (.atom (dCarry B i (d + 1))))),
          .neg (.atom (dNextWorkHead B i d))),
        (.and (.atom dCfg) (.and (.atom (dMove i 2))
          (.and (.neg (.atom (dWorkHead B i d))) (.neg (.atom (dCarry B i (d + 1)))))),
          .neg (.atom (dNextWorkHead B i d))),
        (.and (.atom dCfg) (.and (.atom (dMove i 0))
          (.and (.atom (dWorkHead B i d)) (.neg (.atom (dBorrow B i (d + 1)))))),
          .atom (dNextWorkHead B i d)),
        (.and (.atom dCfg) (.and (.atom (dMove i 0))
          (.and (.neg (.atom (dWorkHead B i d))) (.atom (dBorrow B i (d + 1))))),
          .atom (dNextWorkHead B i d)),
        (.and (.atom dCfg) (.and (.atom (dMove i 0))
          (.and (.atom (dWorkHead B i d)) (.atom (dBorrow B i (d + 1))))),
          .neg (.atom (dNextWorkHead B i d))),
        (.and (.atom dCfg) (.and (.atom (dMove i 0))
          (.and (.neg (.atom (dWorkHead B i d))) (.neg (.atom (dBorrow B i (d + 1)))))),
          .neg (.atom (dNextWorkHead B i d))),
        (.and (.atom dCfg) (.and (.atom dClone) (.atom (dWorkHead B i d))),
          mod.stepAll (.atom (dWorkHead B i d))),
        (.and (.atom dCfg) (.and (.atom dClone) (.neg (.atom (dWorkHead B i d)))),
          mod.stepAll (.neg (.atom (dWorkHead B i d)))),
        (.and (.atom dCfg) (.and (.or (.atom (dExec false)) (.atom (dExec true)))
          (.atom (dNextWorkHead B i d))),
          mod.stepAll (.atom (dWorkHead B i d))),
        (.and (.atom dCfg) (.and (.or (.atom (dExec false)) (.atom (dExec true)))
          (.neg (.atom (dNextWorkHead B i d)))),
          mod.stepAll (.neg (.atom (dWorkHead B i d)))) ])
  ) := rfl

theorem atmInitGCIs_def (tbl : ATMTable) (B : ℕ) :
    atmInitGCIs tbl B = (
  [ (.and (.atom dCfg) (.atom dInitNode), .atom (dState tbl.initQ)),
    (.and (.atom dCfg) (.atom dInitNode), .atom (dOut 0)),
    (.and (.atom dCfg) (.atom dInitNode), .atom (dInPos 1)),
    (.and (.atom dCfg) (.atom dInitNode), .atom dFresh),
    (.atom dCfg, .atom (dLevel 0)),
    (.and (.atom (dOut 0)) (.atom (dOut 1)), .bot),
    (.and (.atom (dOut 2)) (.atom (dOut 1)), .bot),
    (.and (.atom dCfg) (.and (.atom (dState tbl.numStates)) (.neg (.atom (dOut 1)))),
      .atom dReject) ] ++
  ((List.range tbl.kT).flatMap fun i =>
    (List.range B).map fun j =>
      (.and (.atom dCfg) (.atom dInitNode), dlBitLit (dWorkHead B i j) (decide (j = 0))))
  ) := rfl

theorem atmInputGCIs_def (n : ℕ) (mod : DLMod) :
    atmInputGCIs n mod = (
  ((List.range (n + 2)).flatMap fun m =>
    (List.range 3).flatMap fun s =>
      [ (.and (.atom dCfg) (.atom (cInSym m s)), mod.stepAll (.atom (cInSym m s))),
        (.and (.atom dCfg) (.and (.atom (dInPos m)) (.atom (cInSym m s))),
          .atom (dCurInSym s)) ]) ++
  ((List.range (n + 2)).flatMap fun m =>
    [ (.and (.atom dCfg) (.and (.atom dClone) (.atom (dInPos m))),
        mod.stepAll (.atom (dInPos m))),
      (.and (.atom dCfg) (.and (.atom (dInPos m)) (.atom (dInMove 0))),
        mod.stepAll (.atom (dInPos (if m = 0 then 0 else m - 1)))),
      (.and (.atom dCfg) (.and (.atom (dInPos m)) (.atom (dInMove 1))),
        mod.stepAll (.atom (dInPos m))),
      (.and (.atom dCfg) (.and (.atom (dInPos m)) (.atom (dInMove 2))),
        mod.stepAll (.atom (dInPos (if m + 1 < n + 2 then m + 1 else n + 1)))) ])
  ) := rfl

theorem atmLeafGCIs_def (tbl : ATMTable) (B : ℕ) :
    atmLeafGCIs tbl B = (
  let tapeBits := tapeBitsOf tbl.kT
  let D := B + tapeBits + 1
  [ (.and (.atom (dLevel D)) (.atom dInitNode), .neg (.atom dCurBit)),
    (.and (.atom (dLevel D)) (.and (.atom dClone) (.atom dCurBit)), .atom dExpBit),
    (.and (.atom (dLevel D)) (.and (.atom dClone) (.neg (.atom dCurBit))), .neg (.atom dExpBit)),
    (.and (.atom (dLevel D)) (.and (.or (.atom (dExec false)) (.atom (dExec true)))
      (.and (.neg (dlAnyHeadCell tbl.kT B tapeBits)) (.atom dCurBit))), .atom dExpBit),
    (.and (.atom (dLevel D)) (.and (.or (.atom (dExec false)) (.atom (dExec true)))
      (.and (.neg (dlAnyHeadCell tbl.kT B tapeBits)) (.neg (.atom dCurBit)))),
      .neg (.atom dExpBit)) ] ++
  ((List.range tbl.kT).flatMap fun i =>
    (List.range 3).flatMap fun s =>
      [ (.and (.atom (dLevel D)) (.and (.atom (dHeadMatch B i B))
          (.and (dlTapeMatch B tapeBits i)
            (.and (.atom (dReadSym i s)) (.neg (.atom (dAddrBit (B + tapeBits))))))),
          dlBitLit dCurBit (symBit s false)),
        (.and (.atom (dLevel D)) (.and (.atom (dHeadMatch B i B))
          (.and (dlTapeMatch B tapeBits i)
            (.and (.atom (dReadSym i s)) (.atom (dAddrBit (B + tapeBits)))))),
          dlBitLit dCurBit (symBit s true)),
        (.and (.atom (dLevel D)) (.and (.atom (dHeadMatch B i B))
          (.and (dlTapeMatch B tapeBits i)
            (.and (.atom (dWriteSym i s)) (.neg (.atom (dAddrBit (B + tapeBits))))))),
          dlBitLit dExpBit (symBit s false)),
        (.and (.atom (dLevel D)) (.and (.atom (dHeadMatch B i B))
          (.and (dlTapeMatch B tapeBits i)
            (.and (.atom (dWriteSym i s)) (.atom (dAddrBit (B + tapeBits)))))),
          dlBitLit dExpBit (symBit s true)) ])
) := rfl

theorem atmModeGCIs_def (tbl : ATMTable) (mod : DLMod) :
    atmModeGCIs tbl mod = (
  (List.range tbl.numStates).flatMap fun q =>
    if tbl.isUniv.getD q false then
      [ (.and (.atom dCfg) (.and (.atom dFresh) (.atom (dState q))), .atom dClone),
        (.and (.atom dCfg) (.and (.atom dClone) (.atom (dState q))),
          .and (mod.stepEx (.and (.atom dCfg) (.and (.atom (dState q)) (.atom (dExec false)))))
               (mod.stepEx (.and (.atom dCfg) (.and (.atom (dState q)) (.atom (dExec true)))))) ] ++
      ((List.range 3).map fun o =>
        (.and (.atom dCfg) (.and (.atom dClone) (.atom (dOut o))), mod.stepAll (.atom (dOut o))))
    else
      [ (.and (.atom dCfg) (.and (.atom dFresh) (.atom (dState q))),
          .or (.atom (dExec false)) (.atom (dExec true))) ]
  ) := rfl

theorem atmReadGuessGCIs_def (tbl : ATMTable) :
    atmReadGuessGCIs tbl = (
  (List.range tbl.kT).map fun i =>
    (.atom dCfg, .or (.atom (dReadSym i 0)) (.or (.atom (dReadSym i 1)) (.atom (dReadSym i 2))))
  ) := rfl

theorem atmRowGCIs_def (tbl : ATMTable) (mod : DLMod) :
    atmRowGCIs tbl mod = (
  tbl.rows.flatMap fun row =>
    let cond := DLConcept.bigAnd <|
      [.atom dCfg, .atom (dState row.q), .atom (dOut row.out), .atom (dCurInSym row.inSym)] ++
      (List.range tbl.kT).map fun i => .atom (dReadSym i (row.wReads.getD i 0))
    let fire := (cond, .atom (dRow row.rowIdx))
    let branch (b : Bool) : List DLGCI :=
      [ (.and (.atom (dRow row.rowIdx)) (.atom (dExec b)),
          .and (mod.stepEx (.and (.atom dCfg)
              (.and (.atom (dState (row.nextQ b)))
                (.and (.atom (dOut (row.nextOut b))) (.atom dFresh)))))
            (.atom (dInMove (row.inMove b)))) ] ++
      ((List.range tbl.kT).flatMap fun i =>
        [ (.and (.atom (dRow row.rowIdx)) (.atom (dExec b)),
            .atom (dWriteSym i ((row.wWrites b).getD i 0))),
          (.and (.atom (dRow row.rowIdx)) (.atom (dExec b)),
            .atom (dMove i ((row.wMoves b).getD i 1))) ])
    fire :: branch false ++ branch true
) := rfl

theorem atmTreeGenGCIs_def (tbl : ATMTable) (B : ℕ) (mod : DLMod) :
    atmTreeGenGCIs tbl B mod = (
  let D := B + tapeBitsOf tbl.kT + 1
  (List.range D).flatMap fun d =>
    [ (.atom (dLevel d), mod.treeAll d (.atom (dLevel (d + 1)))),
      (.atom (dLevel d), mod.treeEx d (.neg (.atom (dAddrBit d)))),
      (.atom (dLevel d), mod.treeEx d (.atom (dAddrBit d))),
      (.and (.atom (dLevel d)) (.atom dInitNode), mod.treeAll d (.atom dInitNode)),
      (.and (.atom (dLevel d)) (.atom dClone), mod.treeAll d (.atom dClone)),
      (.and (.atom (dLevel d)) (.atom (dExec false)), mod.treeAll d (.atom (dExec false))),
      (.and (.atom (dLevel d)) (.atom (dExec true)), mod.treeAll d (.atom (dExec true))) ] ++
    ((List.range d).flatMap fun j =>
      [ (.and (.atom (dLevel d)) (.atom (dAddrBit j)), mod.treeAll d (.atom (dAddrBit j))),
        (.and (.atom (dLevel d)) (.neg (.atom (dAddrBit j))),
          mod.treeAll d (.neg (.atom (dAddrBit j)))) ]) ++
    ((List.range tbl.kT).flatMap fun i =>
      ((List.range 3).flatMap fun s =>
        [ (.and (.atom (dLevel d)) (.atom (dReadSym i s)), mod.treeAll d (.atom (dReadSym i s))),
          (.and (.atom (dLevel d)) (.atom (dWriteSym i s)),
            mod.treeAll d (.atom (dWriteSym i s))) ]))
) := rfl

theorem cfgLeafBit_def {kT : ℕ} {QState : Type} {w : List Bool} (c : Cfg kT Bool QState w) (B : ℕ)
    (p : List Bool) :
    cfgLeafBit c B p = (
  let tapeBits := tapeBitsOf kT
  let cell := pathVal (p.take B)
  let tIdx := pathVal ((p.drop B).take tapeBits)
  let slot := p.getD (B + tapeBits) false
  if h : tIdx < kT then
    symBit (optBoolIdx (c.workTapes ⟨tIdx, h⟩ ((cell : ℤ) - (2 ^ (B - 1) : ℕ)))) slot
  else false
) := rfl

theorem dAddrBit_def (d : ℕ) : dAddrBit d = cId 4 d := rfl

theorem dBorrow_def (B i j : ℕ) : dBorrow B i j = cId 17 (i * (B + 1) + j) := rfl

theorem dCarry_def (B i j : ℕ) : dCarry B i j = cId 16 (i * (B + 1) + j) := rfl

theorem dCfg_def : dCfg = cId 1 0 := rfl

theorem dClone_def : dClone = cId 7 0 := rfl

theorem dCurBit_def : dCurBit = cId 5 0 := rfl

theorem dCurInSym_def (s : ℕ) : dCurInSym s = cId 12 s := rfl

theorem dExec_def (b : Bool) :
    dExec b = (
 cId 8 (if b then 1 else 0)
) := rfl

theorem dExpBit_def : dExpBit = cId 6 0 := rfl

theorem dFresh_def : dFresh = cId 24 0 := rfl

theorem dHeadMatch_def (B i j : ℕ) : dHeadMatch B i j = cId 18 (i * (B + 1) + j) := rfl

theorem dInMove_def (mv : ℕ) : dInMove mv = cId 22 mv := rfl

theorem dInPos_def (m : ℕ) : dInPos m = cId 11 m := rfl

theorem dInitNode_def : dInitNode = cId 2 0 := rfl

theorem dLevel_def (d : ℕ) : dLevel d = cId 3 d := rfl

theorem dMove_def (i mv : ℕ) : dMove i mv = cId 21 (3 * i + mv) := rfl

theorem dNextWorkHead_def (B i j : ℕ) : dNextWorkHead B i j = cId 15 (i * B + j) := rfl

theorem dOut_def (o : ℕ) : dOut o = cId 10 o := rfl

theorem dReadSym_def (i s : ℕ) : dReadSym i s = cId 19 (3 * i + s) := rfl

theorem dReject_def : dReject = cId 26 0 := rfl

theorem dRow_def (idx : ℕ) : dRow idx = cId 23 idx := rfl

theorem dState_def (q : ℕ) : dState q = cId 9 q := rfl

theorem dWorkHead_def (B i j : ℕ) : dWorkHead B i j = cId 14 (i * B + j) := rfl

theorem dWriteSym_def (i s : ℕ) : dWriteSym i s = cId 20 (3 * i + s) := rfl

theorem dlAnyHeadCell_def (kT B tapeBits : ℕ) :
    dlAnyHeadCell kT B tapeBits = (
  DLConcept.bigOr <| (List.range kT).map fun i =>
    .and (dlTapeMatch B tapeBits i) (.atom (dHeadMatch B i B))
) := rfl

theorem dlTapeMatch_def (B tapeBits i : ℕ) :
    dlTapeMatch B tapeBits i = (
  DLConcept.bigAnd <| (List.range tapeBits).map fun t =>
    dlBitLit (dAddrBit (B + t)) (msbBit tapeBits i t)
) := rfl

theorem msbBit_def (B p d : ℕ) : msbBit B p d = p.testBit (B - 1 - d) := rfl

theorem symBit_def (sym : ℕ) (slot : Bool) :
    symBit sym slot = (
  if slot then decide (sym = 2) else decide (sym = 1 ∨ sym = 2)
) := rfl

end Papers.arxiv_2203_09361
