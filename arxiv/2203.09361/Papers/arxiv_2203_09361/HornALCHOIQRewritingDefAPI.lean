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

public import Papers.arxiv_2203_09361.HornALCHOIQRewritingDef

/-!
# Definitional API Lemmas for `HornALCHOIQRewritingDef`

Public equation lemmas for exposed definitions in `HornALCHOIQRewritingDef` so downstream modules
rewrite with explicit API lemmas rather than unfolding imported definitions directly.
-/

public section

namespace Papers.arxiv_2203_09361

theorem anonVec_def (xVars : List Term) : anonVec xVars = [.const 0, .const 0] ++ xVars := rfl

theorem ansRules_def (T : HornALCHOIQTBox) (uq : UCQ) (freeVars : List ℕ) (freshId : ℕ) :
    ansRules T uq freeVars freshId = (
  let m := T.concepts.length
  let k := T.roles.length
  let E := coAr m k
  let botAnsRule : DatalogRule :=
    let fvTerms := freeVars.map Term.var
    let fvGuards := freeVars.map fun v => posLit (pNamed freshId m) (indVec (.var v) m)
    ⟨⟨pAns freshId freeVars.length, fvTerms⟩, posLit (pBot freshId) [] :: fvGuards⟩
  let cqAnsRules : DatalogProgram :=
    (List.finRange uq.length).map fun qIdx =>
      let cq := uq.get qIdx
      let L := cq.terms.length
      let freeBase := L * E
      let tup := cqMatchTuple cq m k freeBase
      let fvTerms := freeVars.map fun v => Term.var (freeBase + v)
      let fvGuards := freeVars.map fun v =>
        posLit (pNamed freshId m) (indVec (.var (freeBase + v)) m)
      ⟨⟨pAns freshId freeVars.length, fvTerms⟩,
       [posLit (pMatch freshId m k qIdx.val L) tup,
        negLit (pFiltBad freshId m k qIdx.val L) tup] ++ fvGuards⟩
  botAnsRule :: cqAnsRules
) := rfl

theorem bitGuards_def (freshId : ℕ) (ts : List Term) :
    bitGuards freshId ts = (
  ts.map fun t => posLit (pBit freshId) [t]
) := rfl

theorem cList_def (cs : List ℕ) : cList cs = cs.map Term.const := rfl

theorem catStratum_def (cat : ℕ) :
    catStratum cat = (
  if cat ≤ 10 then 0
  else if cat ≤ 15 then 1
  else if cat ≤ 19 then 2
  else if cat = 20 then 3
  else 4
) := rfl

theorem coAnonVec_def (xVars rVars : List Term) (cTerm : Term) :
    coAnonVec xVars rVars cTerm = [.const 0, .const 0, .const 0] ++ xVars ++ rVars ++ [cTerm] := rfl

theorem coAr_def (m k : ℕ) : coAr m k = m + k + 4 := rfl

theorem coNamedVec_def (u : List Term) (k : ℕ) :
    coNamedVec u k = [.const 1] ++ u ++ List.replicate k (.const 0) ++ [.const 0] := rfl

theorem cqFiltRules_def (T : HornALCHOIQTBox) (freshId qIdx : ℕ) (cq : CQ) :
    cqFiltRules T freshId qIdx cq = (
  let m := T.concepts.length
  let k := T.roles.length
  let E := coAr m k
  let L := cq.terms.length
  let freeBase := L * E
  let slots := cqMatchSlot cq m k freeBase
  let tup := cqMatchTuple cq m k freeBase
  let activeLits : List Literal :=
    (List.finRange L).map fun i => posLit (pCOActive freshId m k) (slots i)
  let atomLits : List Literal :=
    cq.atoms.filterMap fun a =>
      match a with
      | .top _ => none
      | .bot _ => some (posLit (pBot freshId) [])
      | .concept c t =>
        match cq.terms.finIdxOf? t, T.cIdx c with
        | some idx, some ic => some (posLit (pConceptCO freshId m k ic.val) (slots idx))
        | _, _ => none
      | .role r t₁ t₂ =>
        match cq.terms.finIdxOf? t₁, cq.terms.finIdxOf? t₂, T.rIdx r with
        | some i₁, some i₂, some jr =>
          some (posLit (pRoleCO freshId m k jr.val) (slots i₁ ++ slots i₂))
        | _, _, _ => none
  let matchRule : DatalogRule :=
    ⟨⟨pMatch freshId m k qIdx L, tup⟩, activeLits ++ atomLits⟩
  let V := matchAllVars E L
  let Vslot (i : Fin L) := matchSlot E i.val
  let edgeRules : DatalogProgram :=
    cq.atoms.flatMap fun a =>
      match a with
      | .role r t₁ t₂ =>
        match cq.terms.finIdxOf? t₁, cq.terms.finIdxOf? t₂, T.rIdx r with
        | some i₁, some i₂, some jr =>
          [⟨⟨pFiltEdge freshId m k qIdx i₁.val i₂.val L, V⟩,
            [posLit (pMatch freshId m k qIdx L) V,
             posLit (pRoleTr freshId m k jr.val) (Vslot i₁ ++ Vslot i₂),
             negLit (pRoleTr freshId m k (T.invFin jr).val) (Vslot i₂ ++ Vslot i₁)]⟩,
           ⟨⟨pFiltEdge freshId m k qIdx i₂.val i₁.val L, V⟩,
            [posLit (pMatch freshId m k qIdx L) V,
             posLit (pRoleTr freshId m k (T.invFin jr).val) (Vslot i₂ ++ Vslot i₁),
             negLit (pRoleTr freshId m k jr.val) (Vslot i₁ ++ Vslot i₂)]⟩]
        | _, _, _ => []
      | _ => []
  let eqRefl : DatalogProgram :=
    (List.finRange L).map fun i =>
      ⟨⟨pFiltEq freshId m k qIdx i.val i.val L, V⟩, [posLit (pMatch freshId m k qIdx L) V]⟩
  let eqSymm : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).map fun j =>
        ⟨⟨pFiltEq freshId m k qIdx j.val i.val L, V⟩,
         [posLit (pFiltEq freshId m k qIdx i.val j.val L) V]⟩
  let eqTrans : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).flatMap fun j =>
        (List.finRange L).map fun l =>
          ⟨⟨pFiltEq freshId m k qIdx i.val l.val L, V⟩,
           [posLit (pFiltEq freshId m k qIdx i.val j.val L) V,
            posLit (pFiltEq freshId m k qIdx j.val l.val L) V]⟩
  let eqShareChild : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).flatMap fun j =>
        (List.finRange L).map fun l =>
          ⟨⟨pFiltEq freshId m k qIdx i.val l.val L, V⟩,
           [posLit (pFiltEdge freshId m k qIdx i.val j.val L) V,
            posLit (pFiltEdge freshId m k qIdx l.val j.val L) V]⟩
  let eqEqChild : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).flatMap fun j =>
        (List.finRange L).flatMap fun l =>
          (List.finRange L).map fun n =>
            ⟨⟨pFiltEq freshId m k qIdx i.val l.val L, V⟩,
             [posLit (pFiltEdge freshId m k qIdx i.val j.val L) V,
              posLit (pFiltEdge freshId m k qIdx l.val n.val L) V,
              posLit (pFiltEq freshId m k qIdx j.val n.val L) V]⟩
  let reachBase : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).map fun j =>
        ⟨⟨pFiltReach freshId m k qIdx i.val j.val L, V⟩,
         [posLit (pFiltEdge freshId m k qIdx i.val j.val L) V]⟩
  let reachEqR : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).flatMap fun j =>
        (List.finRange L).map fun l =>
          ⟨⟨pFiltReach freshId m k qIdx i.val l.val L, V⟩,
           [posLit (pFiltReach freshId m k qIdx i.val j.val L) V,
            posLit (pFiltEq freshId m k qIdx j.val l.val L) V]⟩
  let reachEqL : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).flatMap fun j =>
        (List.finRange L).map fun l =>
          ⟨⟨pFiltReach freshId m k qIdx l.val j.val L, V⟩,
           [posLit (pFiltReach freshId m k qIdx i.val j.val L) V,
            posLit (pFiltEq freshId m k qIdx i.val l.val L) V]⟩
  let reachStep : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).flatMap fun j =>
        (List.finRange L).map fun l =>
          ⟨⟨pFiltReach freshId m k qIdx i.val l.val L, V⟩,
           [posLit (pFiltReach freshId m k qIdx i.val j.val L) V,
            posLit (pFiltEdge freshId m k qIdx j.val l.val L) V]⟩
  let badCycle : DatalogProgram :=
    (List.finRange L).map fun i =>
      ⟨⟨pFiltBad freshId m k qIdx L, V⟩,
       [posLit (pFiltReach freshId m k qIdx i.val i.val L) V]⟩
  let badIncompat : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).map fun j =>
        ⟨⟨pFiltBad freshId m k qIdx L, V⟩,
         [posLit (pFiltEq freshId m k qIdx i.val j.val L) V,
          negLit (pCOEq freshId m k) (Vslot i ++ Vslot j)]⟩
  let badDiamond : DatalogProgram :=
    (List.finRange L).flatMap fun i =>
      (List.finRange L).flatMap fun j =>
        (List.finRange L).flatMap fun l =>
          (List.finRange L).map fun n =>
            ⟨⟨pFiltBad freshId m k qIdx L, V⟩,
             [posLit (pFiltEdge freshId m k qIdx i.val j.val L) V,
              posLit (pFiltEdge freshId m k qIdx i.val l.val L) V,
              negLit (pFiltEq freshId m k qIdx j.val l.val L) V,
              posLit (pFiltReach freshId m k qIdx j.val n.val L) V,
              posLit (pFiltReach freshId m k qIdx l.val n.val L) V]⟩
  [matchRule] ++ edgeRules ++ eqRefl ++ eqSymm ++ eqTrans ++ eqShareChild ++ eqEqChild ++
    reachBase ++ reachEqR ++ reachEqL ++ reachStep ++ badCycle ++ badIncompat ++ badDiamond
) := rfl

theorem cqMatchSlot_def (cq : CQ) (m k freeBase : ℕ) (i : Fin cq.terms.length) :
    cqMatchSlot cq m k freeBase i = (
  match cq.terms.get i with
  | .const c => coNamedVec (indVec (.const c) m) k
  | .var v =>
    if v ∉ cq.exVars then coNamedVec (indVec (.var (freeBase + v)) m) k
    else matchSlot (coAr m k) i.val
  ) := rfl

theorem cqMatchTuple_def (cq : CQ) (m k freeBase : ℕ) :
    cqMatchTuple cq m k freeBase =
    (List.finRange cq.terms.length).flatMap (cqMatchSlot cq m k freeBase) := rfl

theorem encBool_def (b : Bool) :
    encBool b = (
 if b then 1 else 0
) := rfl

theorem encCSet_def {m : ℕ} (X : Finset (Fin m)) :
    encCSet X = (
  (List.finRange m).map fun i => encBool (decide (i ∈ X))
) := rfl

theorem encNode_eq1 {m : ℕ} (a : ℕ) :
    encNode (SatNode.ind (m := m) a) = [1, a] ++ List.replicate m 0 := rfl

theorem encNode_eq2 {m : ℕ} (X : Finset (Fin m)) :
    encNode (SatNode.anon X) = [0, 0] ++ encCSet X := rfl

theorem encRSet_def {k : ℕ} (R : Finset (Fin k)) :
    encRSet R = (
  (List.finRange k).map fun j => encBool (decide (j ∈ R))
) := rfl

theorem hornALCHOIQProg_def (T : HornALCHOIQTBox) (uq : UCQ) (freeVars : List ℕ)
    (sigList : List PredSym) :
    hornALCHOIQProg T uq freeVars sigList = (
  let freshId := rewFreshId T sigList
  let m := T.concepts.length
  let k := T.roles.length
  let cqAll := (List.finRange uq.length).flatMap fun qIdx =>
    cqFiltRules T freshId qIdx.val (uq.get qIdx)
  primHelperRules freshId m k ++
    indSeedRules T uq sigList freshId ++
    satCoreRules T freshId ++
    satAxiomRules T freshId ++
    stratum1Rules T freshId ++
    cqAll ++
    ansRules T uq freeVars freshId
) := rfl

theorem hornALCHOIQStratumFun_def (freshId : ℕ) (p : PredSym) :
    hornALCHOIQStratumFun freshId p = (
  if p.id < freshId then 0
  else catStratum (Nat.unpair (p.id - freshId)).1
  ) := rfl

theorem indSeedRules_def (T : HornALCHOIQTBox) (uq : UCQ) (sigList : List PredSym) (freshId : ℕ) :
    indSeedRules T uq sigList freshId = (
  let m := T.concepts.length
  let constList : List ℕ :=
    [0, 1, 2] ++ T.nominals.toList ++ uq.consts.toList
  let constRules : DatalogProgram :=
    constList.flatMap fun c =>
      [⟨⟨pActive freshId m, indVec (.const c) m⟩, []⟩,
       ⟨⟨pNamed freshId m, indVec (.const c) m⟩, []⟩]
  let sigRules : DatalogProgram :=
    sigList.flatMap fun p =>
      let args := vBlock 0 p.arity
      (List.range p.arity).flatMap fun pos =>
        [⟨⟨pActive freshId m, indVec (.var pos) m⟩, [posLit p args]⟩,
         ⟨⟨pNamed freshId m, indVec (.var pos) m⟩, [posLit p args]⟩]
  constRules ++ sigRules
) := rfl

theorem indVec_def (t : Term) (m : ℕ) :
    indVec t m = [.const 1, t] ++ List.replicate m (.const 0) := rfl

theorem invRoleVars_def (T : HornALCHOIQTBox) (base : ℕ) :
    invRoleVars T base = (
  (List.finRange T.roles.length).map fun j => Term.var (base + (T.invFin j).val)
  ) := rfl

theorem matchAllVars_def (E L : ℕ) : matchAllVars E L = vBlock 0 (L * E) := rfl

theorem matchSlot_def (E i : ℕ) : matchSlot E i = vBlock (i * E) E := rfl

theorem maxLits_def (freshId : ℕ) (a b c : List Term) :
    maxLits freshId a b c = (
  ((a.zip b).zip c).map fun ⟨⟨x, y⟩, z⟩ => posLit (pMax freshId) [x, y, z]
) := rfl

theorem negLit_def (p : PredSym) (args : List Term) : negLit p args = ⟨false, ⟨p, args⟩⟩ := rfl

theorem nodeAr_def (m : ℕ) : nodeAr m = m + 2 := rfl

theorem pActive_def (freshId m : ℕ) : pActive freshId m = rewPred freshId 4 0 (nodeAr m) := rfl

theorem pAnonLe_def (freshId m k : ℕ) :
    pAnonLe freshId m k = rewPred freshId 3 0 (2 * (k + m)) := rfl

theorem pAns_def (freshId : ℕ) (ar : ℕ) : pAns freshId ar = rewPred freshId 21 0 ar := rfl

theorem pBit_def (freshId : ℕ) : pBit freshId = rewPred freshId 0 0 1 := rfl

theorem pBot_def (freshId : ℕ) : pBot freshId = rewPred freshId 10 0 0 := rfl

theorem pCOActive_def (freshId m k : ℕ) :
    pCOActive freshId m k = rewPred freshId 12 0 (coAr m k) := rfl

theorem pCOEq_def (freshId m k : ℕ) : pCOEq freshId m k = rewPred freshId 15 0 (2 * coAr m k) := rfl

theorem pConcept_def (freshId m : ℕ) (ic : ℕ) :
    pConcept freshId m ic = rewPred freshId 7 ic (nodeAr m) := rfl

theorem pConceptCO_def (freshId m k : ℕ) (ic : ℕ) :
    pConceptCO freshId m k ic = rewPred freshId 13 ic (coAr m k) := rfl

theorem pEq_def (freshId m : ℕ) : pEq freshId m = rewPred freshId 6 0 (2 * nodeAr m) := rfl

theorem pFiltBad_def (freshId m k : ℕ) (qIdx L : ℕ) :
    pFiltBad freshId m k qIdx L = rewPred freshId 20 qIdx (L * coAr m k) := rfl

theorem pFiltEdge_def (freshId m k : ℕ) (qIdx i j L : ℕ) :
    pFiltEdge freshId m k qIdx i j L =
    rewPred freshId 17 (Nat.pair qIdx (Nat.pair i j)) (L * coAr m k) := rfl

theorem pFiltEq_def (freshId m k : ℕ) (qIdx i j L : ℕ) :
    pFiltEq freshId m k qIdx i j L =
    rewPred freshId 18 (Nat.pair qIdx (Nat.pair i j)) (L * coAr m k) := rfl

theorem pFiltReach_def (freshId m k : ℕ) (qIdx i j L : ℕ) :
    pFiltReach freshId m k qIdx i j L =
    rewPred freshId 19 (Nat.pair qIdx (Nat.pair i j)) (L * coAr m k) := rfl

theorem pMatch_def (freshId m k : ℕ) (qIdx L : ℕ) :
    pMatch freshId m k qIdx L = rewPred freshId 16 qIdx (L * coAr m k) := rfl

theorem pMax_def (freshId : ℕ) : pMax freshId = rewPred freshId 1 0 3 := rfl

theorem pNamed_def (freshId m : ℕ) : pNamed freshId m = rewPred freshId 5 0 (nodeAr m) := rfl

theorem pNextCol_def (freshId : ℕ) : pNextCol freshId = rewPred freshId 2 0 2 := rfl

theorem pRole_def (freshId m : ℕ) (jr : ℕ) :
    pRole freshId m jr = rewPred freshId 8 jr (2 * nodeAr m) := rfl

theorem pRoleCO_def (freshId m k : ℕ) (jr : ℕ) :
    pRoleCO freshId m k jr = rewPred freshId 14 jr (2 * coAr m k) := rfl

theorem pRoleTr_def (freshId m k : ℕ) (jr : ℕ) :
    pRoleTr freshId m k jr = rewPred freshId 11 jr (2 * coAr m k) := rfl

theorem pRoles_def (freshId m k : ℕ) :
    pRoles freshId m k = rewPred freshId 9 0 (k + 2 * nodeAr m) := rfl

theorem posLit_def (p : PredSym) (args : List Term) : posLit p args = ⟨true, ⟨p, args⟩⟩ := rfl

theorem primHelperRules_def (freshId m k : ℕ) :
    primHelperRules freshId m k = (
  let len := k + m
  let bitRules : DatalogProgram :=
    [⟨⟨pBit freshId, [.const 0]⟩, []⟩,
     ⟨⟨pBit freshId, [.const 1]⟩, []⟩]
  let maxRules : DatalogProgram :=
    [⟨⟨pMax freshId, [.const 0, .const 0, .const 0]⟩, []⟩,
     ⟨⟨pMax freshId, [.const 0, .const 1, .const 1]⟩, []⟩,
     ⟨⟨pMax freshId, [.const 1, .const 0, .const 1]⟩, []⟩,
     ⟨⟨pMax freshId, [.const 1, .const 1, .const 1]⟩, []⟩]
  let colRules : DatalogProgram :=
    [⟨⟨pNextCol freshId, [.const 0, .const 1]⟩, []⟩,
     ⟨⟨pNextCol freshId, [.const 1, .const 2]⟩, []⟩,
     ⟨⟨pNextCol freshId, [.const 2, .const 0]⟩, []⟩]
  let eqRule : DatalogRule :=
    let vs := vBlock 0 len
    ⟨⟨pAnonLe freshId m k, vs ++ vs⟩, bitGuards freshId vs⟩
  let ltRules : DatalogProgram :=
    (List.range len).map fun pos =>
      let pref := vBlock 0 pos
      let suf1 := vBlock pos (len - pos - 1)
      let suf2 := vBlock (pos + len) (len - pos - 1)
      let lhs := pref ++ [.const 0] ++ suf1
      let rhs := pref ++ [.const 1] ++ suf2
      ⟨⟨pAnonLe freshId m k, lhs ++ rhs⟩,
       bitGuards freshId pref ++ bitGuards freshId suf1 ++ bitGuards freshId suf2⟩
  bitRules ++ maxRules ++ colRules ++ (eqRule :: ltRules)
) := rfl

theorem rewFreshId_def (T : HornALCHOIQTBox) (sigList : List PredSym) :
    rewFreshId T sigList = (
  (sigList.foldr (fun p acc => max p.id acc) 0) +
    (T.concepts.foldr max 0) + (T.roles.foldr max 0) + 10
  ) := rfl

theorem rewPred_def (freshId cat sub arity : ℕ) :
    rewPred freshId cat sub arity = ⟨freshId + Nat.pair cat sub, arity⟩ := rfl

theorem satAxiomRules_def (T : HornALCHOIQTBox) (freshId : ℕ) :
    satAxiomRules T freshId = (
  let m := T.concepts.length
  let k := T.roles.length
  let N := nodeAr m
  T.axioms.flatMap fun ax =>
    match ax with
    | .conj lhs (some d) =>
      match T.cIdx d with
      | none => []
      | some id =>
        let uVars := vBlock 0 N
        let lhsLits := lhs.filterMap fun c =>
          (T.cIdx c).map fun ic => posLit (pConcept freshId m ic.val) uVars
        [⟨⟨pConcept freshId m id.val, uVars⟩, posLit (pActive freshId m) uVars :: lhsLits⟩]
    | .conj lhs none =>
      let uVars := vBlock 0 N
      let lhsLits := lhs.filterMap fun c =>
        (T.cIdx c).map fun ic => posLit (pConcept freshId m ic.val) uVars
      [⟨⟨pBot freshId, []⟩, posLit (pActive freshId m) uVars :: lhsLits⟩]
    | .exR c r d =>
      match T.cIdx c, T.rIdx r, T.cIdx d with
      | some ic, some jr, some id =>
        let uVars := vBlock 0 N
        let rConst := cList (encRSet (T.supClosure jr))
        let yConst := cList (encCSet ({id} : Finset (Fin m)))
        [⟨⟨pRoles freshId m k, rConst ++ uVars ++ anonVec yConst⟩,
          [posLit (pConcept freshId m ic.val) uVars]⟩]
      | _, _, _ => []
    | .exL r c d =>
      match T.rIdx r, T.cIdx c, T.cIdx d with
      | some jr, some ic, some id =>
        let uVars := vBlock 0 N
        let vVars := vBlock N N
        let ruleNamed : DatalogRule :=
          ⟨⟨pConcept freshId m id.val, uVars⟩,
           [posLit (pRole freshId m jr.val) (uVars ++ vVars),
            posLit (pConcept freshId m ic.val) vVars]⟩
        let rVars := (vBlock 0 k).set (T.invFin jr).val (.const 1)
        let u2 := vBlock k N
        let yVars := vBlock (k + N) m
        let ruleAnon : DatalogRule :=
          ⟨⟨pRoles freshId m k, rVars ++ u2 ++ anonVec (yVars.set id.val (.const 1))⟩,
           [posLit (pConcept freshId m ic.val) u2,
            posLit (pRoles freshId m k) (rVars ++ u2 ++ anonVec yVars)]⟩
        [ruleNamed, ruleAnon]
      | _, _, _ => []
    | .func c r d =>
      match T.cIdx c, T.rIdx r, T.cIdx d with
      | some ic, some jr, some id =>
        let xVars := vBlock 0 N
        let yVars := vBlock N N
        let zVars := vBlock (2 * N) N
        let ruleFuncEq : DatalogRule :=
          ⟨⟨pEq freshId m, yVars ++ zVars⟩,
           [posLit (pConcept freshId m id.val) yVars,
            posLit (pRole freshId m (T.invFin jr).val) (yVars ++ xVars),
            posLit (pConcept freshId m ic.val) xVars,
            posLit (pRole freshId m jr.val) (xVars ++ zVars),
            posLit (pConcept freshId m id.val) zVars,
            posLit (pNamed freshId m) zVars]⟩
        let xm := vBlock 0 N
        let rVars := (vBlock N k).set jr.val (.const 1)
        let yBits := vBlock (N + k) m
        let sVars := (vBlock (N + k + m) k).set jr.val (.const 1)
        let zBits := vBlock (N + 2 * k + m) m
        let tVars := vBlock (N + 2 * k + 2 * m) k
        let wBits := vBlock (N + 3 * k + 2 * m) m
        let ruleMerge : DatalogRule :=
          ⟨⟨pRoles freshId m k, tVars ++ xm ++ anonVec wBits⟩,
           [posLit (pConcept freshId m ic.val) xm,
            posLit (pRoles freshId m k) (rVars ++ xm ++ anonVec yBits),
            posLit (pConcept freshId m id.val) (anonVec yBits),
            posLit (pRoles freshId m k) (sVars ++ xm ++ anonVec zBits),
            posLit (pConcept freshId m id.val) (anonVec zBits)] ++
           maxLits freshId rVars sVars tVars ++
           maxLits freshId yBits zBits wBits⟩
        let pullConceptRules : DatalogProgram :=
          (List.finRange m).map fun ie =>
            let xp := vBlock 0 N
            let yp := vBlock N N
            let rp := (vBlock (2 * N) k).set (T.invFin jr).val (.const 1)
            let sp := (vBlock (2 * N + k) k).set jr.val (.const 1)
            let zp := (vBlock (2 * N + 2 * k) m).set ie.val (.const 1)
            ⟨⟨pConcept freshId m ie.val, yp⟩,
             [posLit (pConcept freshId m ic.val) xp,
              posLit (pRoles freshId m k) (rp ++ yp ++ xp),
              posLit (pConcept freshId m id.val) yp,
              posLit (pRoles freshId m k) (sp ++ xp ++ anonVec zp),
              posLit (pConcept freshId m id.val) (anonVec zp)]⟩
        let xp := vBlock 0 N
        let yp := vBlock N N
        let rp := (vBlock (2 * N) k).set (T.invFin jr).val (.const 1)
        let sBase := 2 * N + k
        let sp := (vBlock sBase k).set jr.val (.const 1)
        let spInv : List Term :=
          (List.finRange k).map fun j =>
            if T.invFin j = jr then .const 1 else Term.var (sBase + (T.invFin j).val)
        let zp := vBlock (sBase + k) m
        let tp := vBlock (sBase + k + m) k
        let rulePullRoles : DatalogRule :=
          ⟨⟨pRoles freshId m k, tp ++ yp ++ xp⟩,
           [posLit (pConcept freshId m ic.val) xp,
            posLit (pRoles freshId m k) (rp ++ yp ++ xp),
            posLit (pConcept freshId m id.val) yp,
            posLit (pRoles freshId m k) (sp ++ xp ++ anonVec zp),
            posLit (pConcept freshId m id.val) (anonVec zp)] ++
           maxLits freshId rp spInv tp⟩
        let ruleFuncNamed : DatalogRule :=
          ⟨⟨pNamed freshId m, yVars⟩,
           [posLit (pConcept freshId m id.val) yVars,
            posLit (pRole freshId m (T.invFin jr).val) (yVars ++ xVars),
            posLit (pConcept freshId m ic.val) xVars,
            posLit (pNamed freshId m) xVars]⟩
        let funcNamedRoleRules : DatalogProgram :=
          (List.finRange k).map fun js =>
            let rB := ((vBlock (2 * N) k).set jr.val (.const 1)).set js.val (.const 1)
            let zB := vBlock (2 * N + k) m
            ⟨⟨pRole freshId m js.val, xVars ++ yVars⟩,
             [posLit (pConcept freshId m ic.val) xVars,
              posLit (pRoles freshId m k) (rB ++ xVars ++ anonVec zB),
              posLit (pConcept freshId m id.val) (anonVec zB),
              posLit (pRole freshId m jr.val) (xVars ++ yVars),
              posLit (pConcept freshId m id.val) yVars,
              posLit (pNamed freshId m) yVars]⟩
        let funcNamedConceptRules : DatalogProgram :=
          (List.finRange m).map fun ie =>
            let rB := (vBlock (2 * N) k).set jr.val (.const 1)
            let zB := (vBlock (2 * N + k) m).set ie.val (.const 1)
            ⟨⟨pConcept freshId m ie.val, yVars⟩,
             [posLit (pConcept freshId m ic.val) xVars,
              posLit (pRoles freshId m k) (rB ++ xVars ++ anonVec zB),
              posLit (pConcept freshId m id.val) (anonVec zB),
              posLit (pRole freshId m jr.val) (xVars ++ yVars),
              posLit (pConcept freshId m id.val) yVars,
              posLit (pNamed freshId m) yVars]⟩
        let rPar := (vBlock (3 * N) k).set (T.invFin jr).val (.const 1)
        let ruleFuncParentEq : DatalogRule :=
          ⟨⟨pEq freshId m, yVars ++ zVars⟩,
           [posLit (pRoles freshId m k) (rPar ++ yVars ++ xVars),
            posLit (pConcept freshId m ic.val) xVars,
            posLit (pConcept freshId m id.val) yVars,
            posLit (pRole freshId m jr.val) (xVars ++ zVars),
            posLit (pConcept freshId m id.val) zVars,
            posLit (pNamed freshId m) zVars]⟩
        [ruleFuncEq, ruleMerge, rulePullRoles, ruleFuncNamed, ruleFuncParentEq] ++
          pullConceptRules ++ funcNamedRoleRules ++ funcNamedConceptRules
      | _, _, _ => []
    | .nomR c a =>
      match T.cIdx c with
      | none => []
      | some ic =>
        let uVars := vBlock 0 N
        [⟨⟨pEq freshId m, uVars ++ indVec (.const a) m⟩,
          [posLit (pConcept freshId m ic.val) uVars]⟩]
    | .roleSub _ _ => []
    | .nomL a c =>
      match T.cIdx c with
      | none => []
      | some ic =>
        [⟨⟨pConcept freshId m ic.val, indVec (.const a) m⟩, []⟩]
) := rfl

theorem satCoreRules_def (T : HornALCHOIQTBox) (freshId : ℕ) :
    satCoreRules T freshId = (
  let m := T.concepts.length
  let k := T.roles.length
  let N := nodeAr m
  let aboxConcept : DatalogProgram :=
    (List.finRange m).map fun ic =>
      let c := T.concepts.get ic
      ⟨⟨pConcept freshId m ic.val, indVec (.var 0) m⟩, [posLit (conceptPred c) [.var 0]]⟩
  let aboxRole : DatalogProgram :=
    (List.finRange k).map fun jr =>
      let r := T.roles.get jr
      ⟨⟨pRole freshId m jr.val, indVec (.var 0) m ++ indVec (.var 1) m⟩,
       [posLit (rolePred r) [.var 0, .var 1]]⟩
  let roleOfRoles : DatalogProgram :=
    (List.finRange k).map fun jr =>
      let rVars := (vBlock 0 k).set jr.val (.const 1)
      let uVars := vBlock k N
      let vVars := vBlock (k + N) N
      ⟨⟨pRole freshId m jr.val, uVars ++ vVars⟩,
       [posLit (pRoles freshId m k) (rVars ++ uVars ++ vVars)]⟩
  let rolesOfRole : DatalogProgram :=
    (List.finRange k).map fun jr =>
      let uVars := vBlock 0 N
      let vVars := vBlock N N
      let rConst := cList (encRSet (T.supClosure jr))
      ⟨⟨pRoles freshId m k, rConst ++ uVars ++ vVars⟩,
       [posLit (pRole freshId m jr.val) (uVars ++ vVars)]⟩
  let rolesInvNamed : DatalogRule :=
    let rVars := vBlock 0 k
    let rInv := invRoleVars T 0
    let uVars := vBlock k N
    let vVars := vBlock (k + N) N
    ⟨⟨pRoles freshId m k, rInv ++ vVars ++ uVars⟩,
     [posLit (pRoles freshId m k) (rVars ++ uVars ++ vVars),
      posLit (pNamed freshId m) vVars]⟩
  let rolesActiveR : DatalogRule :=
    let rVars := vBlock 0 k
    let uVars := vBlock k N
    let vVars := vBlock (k + N) N
    ⟨⟨pActive freshId m, vVars⟩,
     [posLit (pRoles freshId m k) (rVars ++ uVars ++ vVars)]⟩
  let anonMemConcept : DatalogProgram :=
    (List.finRange k).flatMap fun jr =>
      (List.finRange m).map fun ic =>
        let uVars := vBlock 0 N
        let yVars := (vBlock N m).set ic.val (.const 1)
        ⟨⟨pConcept freshId m ic.val, anonVec yVars⟩,
         [posLit (pRole freshId m jr.val) (uVars ++ anonVec yVars)]⟩
  let namedEq : DatalogRule :=
    let uVars := vBlock 0 N
    let vVars := vBlock N N
    ⟨⟨pNamed freshId m, vVars⟩,
     [posLit (pNamed freshId m) uVars, posLit (pEq freshId m) (uVars ++ vVars)]⟩
  let eqSymm : DatalogRule :=
    let uVars := vBlock 0 N
    let vVars := vBlock N N
    ⟨⟨pEq freshId m, vVars ++ uVars⟩, [posLit (pEq freshId m) (uVars ++ vVars)]⟩
  let eqTrans : DatalogRule :=
    let uVars := vBlock 0 N
    let vVars := vBlock N N
    let wVars := vBlock (2 * N) N
    ⟨⟨pEq freshId m, uVars ++ wVars⟩,
     [posLit (pEq freshId m) (uVars ++ vVars), posLit (pEq freshId m) (vVars ++ wVars)]⟩
  let conceptEq : DatalogProgram :=
    (List.finRange m).map fun ic =>
      let uVars := vBlock 0 N
      let vVars := vBlock N N
      ⟨⟨pConcept freshId m ic.val, vVars⟩,
       [posLit (pConcept freshId m ic.val) uVars, posLit (pEq freshId m) (uVars ++ vVars)]⟩
  let roleEqL : DatalogProgram :=
    (List.finRange k).map fun jr =>
      let u1 := vBlock 0 N
      let u2 := vBlock N N
      let v := vBlock (2 * N) N
      ⟨⟨pRole freshId m jr.val, u2 ++ v⟩,
       [posLit (pRole freshId m jr.val) (u1 ++ v), posLit (pEq freshId m) (u1 ++ u2)]⟩
  let roleEqR : DatalogProgram :=
    (List.finRange k).map fun jr =>
      let u := vBlock 0 N
      let v1 := vBlock N N
      let v2 := vBlock (2 * N) N
      ⟨⟨pRole freshId m jr.val, u ++ v2⟩,
       [posLit (pRole freshId m jr.val) (u ++ v1), posLit (pEq freshId m) (v1 ++ v2)]⟩
  let rolesEqL : DatalogRule :=
    let rVars := vBlock 0 k
    let u1 := vBlock k N
    let u2 := vBlock (k + N) N
    let v := vBlock (k + 2 * N) N
    ⟨⟨pRoles freshId m k, rVars ++ u2 ++ v⟩,
     [posLit (pRoles freshId m k) (rVars ++ u1 ++ v), posLit (pEq freshId m) (u1 ++ u2)]⟩
  let rolesEqR : DatalogRule :=
    let rVars := vBlock 0 k
    let u := vBlock k N
    let v1 := vBlock (k + N) N
    let v2 := vBlock (k + 2 * N) N
    ⟨⟨pRoles freshId m k, rVars ++ u ++ v2⟩,
     [posLit (pRoles freshId m k) (rVars ++ u ++ v1), posLit (pEq freshId m) (v1 ++ v2)]⟩
  aboxConcept ++ aboxRole ++ roleOfRoles ++ rolesOfRole ++
    [rolesInvNamed, rolesActiveR] ++ anonMemConcept ++
    [namedEq, eqSymm, eqTrans] ++ conceptEq ++ roleEqL ++ roleEqR ++ [rolesEqL, rolesEqR]
) := rfl

theorem stratum1Rules_def (T : HornALCHOIQTBox) (freshId : ℕ) :
    stratum1Rules T freshId = (
  let m := T.concepts.length
  let k := T.roles.length
  let N := nodeAr m
  let E := coAr m k
  let roleTrRules : DatalogProgram :=
    (List.finRange k).flatMap fun jr =>
      let uVars := vBlock 0 N
      let vVars := vBlock N N
      let rNamedNamed : DatalogRule :=
        ⟨⟨pRoleTr freshId m k jr.val, coNamedVec uVars k ++ coNamedVec vVars k⟩,
         [posLit (pNamed freshId m) uVars,
          posLit (pRole freshId m jr.val) (uVars ++ vVars),
          posLit (pNamed freshId m) vVars]⟩
      let rNamedNamedInv : DatalogRule :=
        ⟨⟨pRoleTr freshId m k jr.val, coNamedVec vVars k ++ coNamedVec uVars k⟩,
         [posLit (pNamed freshId m) uVars,
          posLit (pRole freshId m (T.invFin jr).val) (uVars ++ vVars),
          posLit (pNamed freshId m) vVars]⟩
      let rVars := (vBlock 0 k).set jr.val (.const 1)
      let u2 := vBlock k N
      let yBits := vBlock (k + N) m
      let rNamedToAnon : DatalogRule :=
        ⟨⟨pRoleTr freshId m k jr.val,
          coNamedVec u2 k ++ coAnonVec yBits rVars (.const 0)⟩,
         [posLit (pNamed freshId m) u2,
          posLit (pRoles freshId m k) (rVars ++ u2 ++ anonVec yBits),
          negLit (pNamed freshId m) (anonVec yBits)]⟩
      let anonStepRules : DatalogProgram :=
        (List.finRange k).flatMap fun r0 =>
          let zCO := vBlock 0 E
          let xBits := vBlock E m
          let rPrev := vBlock (E + m) k
          let cVar := Term.var (E + m + k)
          let cNext := Term.var (E + m + k + 1)
          let sVars := (vBlock (E + m + k + 2) k).set jr.val (.const 1)
          let yBits2 := vBlock (E + m + 2 * k + 2) m
          let wVars := vBlock (E + m + k + 2) N
          let srcCO := coAnonVec xBits rPrev cVar
          let rInc : DatalogRule :=
            ⟨⟨pRoleTr freshId m k jr.val,
              srcCO ++ coAnonVec yBits2 sVars cNext⟩,
             [posLit (pRoleTr freshId m k r0.val) (zCO ++ srcCO),
              posLit (pRoles freshId m k) (sVars ++ anonVec xBits ++ anonVec yBits2),
              negLit (pNamed freshId m) (anonVec yBits2),
              posLit (pAnonLe freshId m k) (rPrev ++ xBits ++ sVars ++ yBits2),
              posLit (pNextCol freshId) [cVar, cNext]]⟩
          let rSame : DatalogRule :=
            ⟨⟨pRoleTr freshId m k jr.val,
              srcCO ++ coAnonVec yBits2 sVars cVar⟩,
             [posLit (pRoleTr freshId m k r0.val) (zCO ++ srcCO),
              posLit (pRoles freshId m k) (sVars ++ anonVec xBits ++ anonVec yBits2),
              negLit (pNamed freshId m) (anonVec yBits2),
              negLit (pAnonLe freshId m k) (rPrev ++ xBits ++ sVars ++ yBits2)]⟩
          let rToNamed : DatalogRule :=
            ⟨⟨pRoleTr freshId m k jr.val, srcCO ++ coNamedVec wVars k⟩,
             [posLit (pRoleTr freshId m k r0.val) (zCO ++ srcCO),
              posLit (pRole freshId m jr.val) (anonVec xBits ++ wVars),
              posLit (pNamed freshId m) wVars]⟩
          let rToNamedInv : DatalogRule :=
            ⟨⟨pRoleTr freshId m k jr.val, coNamedVec wVars k ++ srcCO⟩,
             [posLit (pRoleTr freshId m k r0.val) (zCO ++ srcCO),
              posLit (pRole freshId m (T.invFin jr).val) (anonVec xBits ++ wVars),
              posLit (pNamed freshId m) wVars]⟩
          [rInc, rSame, rToNamed, rToNamedInv]
      [rNamedNamed, rNamedNamedInv, rNamedToAnon] ++ anonStepRules
  let coActiveNamed : DatalogRule :=
    let uVars := vBlock 0 N
    ⟨⟨pCOActive freshId m k, coNamedVec uVars k⟩, [posLit (pNamed freshId m) uVars]⟩
  let coActiveAnon : DatalogProgram :=
    (List.finRange k).map fun r0 =>
      let yCO := vBlock 0 E
      let xBits := vBlock E m
      let rBits := vBlock (E + m) k
      let cVar := Term.var (E + m + k)
      let xCO := coAnonVec xBits rBits cVar
      ⟨⟨pCOActive freshId m k, xCO⟩, [posLit (pRoleTr freshId m k r0.val) (yCO ++ xCO)]⟩
  let conceptCORules : DatalogProgram :=
    (List.finRange m).flatMap fun ic =>
      let uVars := vBlock 0 N
      let rNamed : DatalogRule :=
        ⟨⟨pConceptCO freshId m k ic.val, coNamedVec uVars k⟩,
         [posLit (pNamed freshId m) uVars, posLit (pConcept freshId m ic.val) uVars]⟩
      let rAnon : DatalogProgram :=
        (List.finRange k).map fun r0 =>
          let yCO := vBlock 0 E
          let xBits := vBlock E m
          let rBits := vBlock (E + m) k
          let cVar := Term.var (E + m + k)
          let xCO := coAnonVec xBits rBits cVar
          ⟨⟨pConceptCO freshId m k ic.val, xCO⟩,
           [posLit (pRoleTr freshId m k r0.val) (yCO ++ xCO),
            posLit (pConcept freshId m ic.val) (anonVec xBits)]⟩
      rNamed :: rAnon
  let roleCORules : DatalogProgram :=
    (List.finRange k).flatMap fun jr =>
      let xCO := vBlock 0 E
      let yCO := vBlock E E
      [⟨⟨pRoleCO freshId m k jr.val, xCO ++ yCO⟩,
        [posLit (pRoleTr freshId m k jr.val) (xCO ++ yCO)]⟩,
       ⟨⟨pRoleCO freshId m k jr.val, xCO ++ yCO⟩,
        [posLit (pRoleTr freshId m k (T.invFin jr).val) (yCO ++ xCO)]⟩]
  let coEqRefl : DatalogRule :=
    let xCO := vBlock 0 E
    ⟨⟨pCOEq freshId m k, xCO ++ xCO⟩, [posLit (pCOActive freshId m k) xCO]⟩
  let coEqNamed : DatalogRule :=
    let uVars := vBlock 0 N
    let vVars := vBlock N N
    ⟨⟨pCOEq freshId m k, coNamedVec uVars k ++ coNamedVec vVars k⟩,
     [posLit (pNamed freshId m) uVars,
      posLit (pNamed freshId m) vVars,
      posLit (pEq freshId m) (uVars ++ vVars)]⟩
  roleTrRules ++ [coActiveNamed] ++ coActiveAnon ++ conceptCORules ++ roleCORules ++
    [coEqRefl, coEqNamed]
) := rfl

theorem vBlock_def (base len : ℕ) :
    vBlock base len = (
  (List.range len).map fun i => Term.var (base + i)
) := rfl

end Papers.arxiv_2203_09361
