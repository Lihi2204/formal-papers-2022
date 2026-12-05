module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.SHierarchyPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum

/-!
# Explicit Stack Machine and Polynomial-Time Step for `lem:fat-compute`

This module defines the explicit continuation stack machine (`FatFrame`, `FatTask`, `FatState`,
`fatInitTask`, `fatInitFind`, `fatInitOpt`, `fatStep`, `fatFinFind`, `fatFinOpt`) simulating
`dfsSolveFat`, `dfsBranchFat`, `dfsFindFatElim`, and `findOptimalFatElim`, and proves
`ComputableInPolyTime` for initialization, single-step transition, and output extraction.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Stack-machine types, encodings, and transition functions -/

public section

/-- Continuation frames for the DFS bounded-search-tree stack machine:
- `Sum.inl (seen, m)`: waiting on `dfsBranchFat` inside `dfsSolveFat (d' + 1)` (`m = min L |S'|`).
- `Sum.inr (Sum.inl (((d', S'), (remDepth, U)), (pendingComps, accTreesRev)))`: component loop.
- `Sum.inr (Sum.inr (((d', S'), (r, U)), (pendingVerts, accObs)))`: obstruction branching loop. -/
abbrev FatFrame : Type :=
  (List (ℕ × ℕ) × ℕ) ⊕
  (((((ℕ × List ℕ) × (ℕ × List ℕ)) × (List (List ℕ) × List FatElimData))) ⊕
   ((((ℕ × List ℕ) × (ℕ × List ℕ)) × (List ℕ × List ℕ))))

/-- Encoding of `FatFrame` (storing `m` in unary since `m ≤ |S'|`). -/
@[expose] def encFatFrame : FatFrame ↪ List Bool :=
  encSum (encPair (encList (encPair encNat encNat)) encUnary)
    (encSum
      (encPair (encPair (encPair encNat (encList encNat)) (encPair encNat (encList encNat)))
        (encPair (encList (encList encNat)) (encList encFatElimData)))
      (encPair (encPair (encPair encNat (encList encNat)) (encPair encNat (encList encNat)))
        (encPair (encList encNat) (encList encNat))))

theorem encFatFrame_eq :
    encFatFrame = (
  encSum (encPair (encList (encPair encNat encNat)) encUnary)
    (encSum
      (encPair (encPair (encPair encNat (encList encNat)) (encPair encNat (encList encNat)))
        (encPair (encList (encList encNat)) (encList encFatElimData)))
      (encPair (encPair (encPair encNat (encList encNat)) (encPair encNat (encList encNat)))
        (encPair (encList encNat) (encList encNat))))
    ) := rfl

/-- Active control task of the DFS stack machine:
- `Sum.inl (d', S)`: call `dfsSolveFat d' G k S`.
- `Sum.inr (Sum.inl ((d', S'), (remDepth, U)))`: call `dfsBranchFat d' G k S' remDepth U`.
- `Sum.inr (Sum.inr res)`: return `res : FatElimData ⊕ List ℕ` to the top continuation frame. -/
abbrev FatTask : Type :=
  (ℕ × List ℕ) ⊕ (((ℕ × List ℕ) × (ℕ × List ℕ)) ⊕ (FatElimData ⊕ List ℕ))

/-- Encoding of `FatTask`. -/
@[expose] def encFatTask : FatTask ↪ List Bool :=
  encSum (encPair encNat (encList encNat))
    (encSum
      (encPair (encPair encNat (encList encNat)) (encPair encNat (encList encNat)))
      (encSum encFatElimData (encList encNat)))

theorem encFatTask_eq :
    encFatTask = (
  encSum (encPair encNat (encList encNat))
    (encSum
      (encPair (encPair encNat (encList encNat)) (encPair encNat (encList encNat)))
      (encSum encFatElimData (encList encNat)))
    ) := rfl

/-- Full machine configuration `(((G, k), (d, autoInc)), (task, stack))`. -/
abbrev FatState : Type :=
  (((Cslib.Complexity.Graph × ℕ) × (ℕ × Bool)) × (FatTask × List FatFrame))

/-- Encoding of `FatState`. -/
@[expose] def encFatState : FatState ↪ List Bool :=
  encPair (encPair (encPair encGraph encNat) (encPair encNat encBool))
    (encPair encFatTask (encList encFatFrame))

theorem encFatState_eq :
    encFatState = (
  encPair (encPair (encPair encGraph encNat) (encPair encNat encBool))
    (encPair encFatTask (encList encFatFrame))
    ) := rfl

/-- Initial task for `dfsFindFatElim d G k`. -/
@[expose] def fatInitTask (d : ℕ) (G : Cslib.Complexity.Graph) (k : ℕ) : FatTask :=
  if d == 0 then
    if G.vertices.isEmpty then Sum.inr (Sum.inr (Sum.inl []))
    else Sum.inr (Sum.inr (Sum.inr []))
  else if d == 1 then
    let U := G.vertices.dedup
    if U.length ≤ k then Sum.inr (Sum.inr (Sum.inl [(0, U)]))
    else Sum.inr (Sum.inr (Sum.inr []))
  else
    let S' := G.vertices.dedup
    if S'.isEmpty then Sum.inr (Sum.inr (Sum.inl []))
    else Sum.inr (Sum.inl ((d - 2, S'), (k, [])))

theorem fatInitTask_eq (d : ℕ) (G : Cslib.Complexity.Graph) (k : ℕ) :
    fatInitTask d G k = (
  if d == 0 then
    if G.vertices.isEmpty then Sum.inr (Sum.inr (Sum.inl []))
    else Sum.inr (Sum.inr (Sum.inr []))
  else if d == 1 then
    let U := G.vertices.dedup
    if U.length ≤ k then Sum.inr (Sum.inr (Sum.inl [(0, U)]))
    else Sum.inr (Sum.inr (Sum.inr []))
  else
    let S' := G.vertices.dedup
    if S'.isEmpty then Sum.inr (Sum.inr (Sum.inl []))
    else Sum.inr (Sum.inl ((d - 2, S'), (k, [])))
    ) := rfl

/-- Initial state for `dfsFindFatElim d G k` (`autoInc = false`). -/
@[expose] def fatInitFind (p : (Cslib.Complexity.Graph × ℕ) × ℕ) : Option FatState :=
  some (((p.1.1, p.1.2), (p.2, false)), (fatInitTask p.2 p.1.1 p.1.2, []))

theorem fatInitFind_eq (p : (Cslib.Complexity.Graph × ℕ) × ℕ) :
    fatInitFind p =
      (some (((p.1.1, p.1.2), (p.2, false)), (fatInitTask p.2 p.1.1 p.1.2, []))) := rfl

/-- Initial state for `findOptimalFatElim d G` (`autoInc = true`, starting from `k = 0`). -/
@[expose] def fatInitOpt (d : ℕ) (G : Cslib.Complexity.Graph) : Option FatState :=
  some (((G, 0), (d, true)), (fatInitTask d G 0, []))

theorem fatInitOpt_eq (d : ℕ) (G : Cslib.Complexity.Graph) :
    fatInitOpt d G = (some (((G, 0), (d, true)), (fatInitTask d G 0, []))) := rfl

/-- Transition branch for `SolveCall (d', S)`. -/
@[expose] def fatStepSolve (s : FatState) (p : ℕ × List ℕ) : Option FatState :=
  let G := s.1.1.1; let k := s.1.1.2; let stack := s.2.2
  let d' := p.1; let S := p.2
  if d' == 0 then
    let U := S.dedup
    let res :=
      if U.length ≤ k then Sum.inl [(0, U)]
      else Sum.inr (growConnected G U (min k U.length))
    some (s.1, (Sum.inr (Sum.inr res), stack))
  else
    let S' := S.dedup
    if S'.isEmpty then
      some (s.1, (Sum.inr (Sum.inr (Sum.inl [])), stack))
    else
      let L := cappedPow2 ((d' + 1) * k) (S'.length + 1)
      let m := min L S'.length
      let bfs := bfsLayers G S' m
      let seen := bfs.1
      let front := bfs.2
      if L ≤ S'.length && !front.isEmpty then
        some (s.1, (Sum.inr (Sum.inr (Sum.inr (bfsPath seen m (front.headD 0)))), stack))
      else
        some (s.1, (Sum.inr (Sum.inl ((d' - 1, S'), (k, []))),
          Sum.inl (seen, m) :: stack))

theorem fatStepSolve_eq (s : FatState) (p : ℕ × List ℕ) :
    fatStepSolve s p = (
  let G := s.1.1.1; let k := s.1.1.2; let stack := s.2.2
  let d' := p.1; let S := p.2
  if d' == 0 then
    let U := S.dedup
    let res :=
      if U.length ≤ k then Sum.inl [(0, U)]
      else Sum.inr (growConnected G U (min k U.length))
    some (s.1, (Sum.inr (Sum.inr res), stack))
  else
    let S' := S.dedup
    if S'.isEmpty then
      some (s.1, (Sum.inr (Sum.inr (Sum.inl [])), stack))
    else
      let L := cappedPow2 ((d' + 1) * k) (S'.length + 1)
      let m := min L S'.length
      let bfs := bfsLayers G S' m
      let seen := bfs.1
      let front := bfs.2
      if L ≤ S'.length && !front.isEmpty then
        some (s.1, (Sum.inr (Sum.inr (Sum.inr (bfsPath seen m (front.headD 0)))), stack))
      else
        some (s.1, (Sum.inr (Sum.inl ((d' - 1, S'), (k, []))),
          Sum.inl (seen, m) :: stack))
    ) := rfl

/-- Transition branch for `BranchCall ((d', S'), (remDepth, U))`. -/
@[expose] def fatStepBranch (s : FatState) (b : (ℕ × List ℕ) × (ℕ × List ℕ)) : Option FatState :=
  let G := s.1.1.1; let stack := s.2.2
  let d' := b.1.1; let S' := b.1.2; let U := b.2.2
  let rem := S'.filter fun v => !(U.any (· == v))
  let comps := componentsOf G rem
  if comps.isEmpty then
    some (s.1, (Sum.inr (Sum.inr (Sum.inl (mergeFat U []))), stack))
  else
    let C := comps.headD []
    let rest := comps.tail
    some (s.1, (Sum.inl (d', C), Sum.inr (Sum.inl (b, (rest, []))) :: stack))

theorem fatStepBranch_eq (s : FatState) (b : (ℕ × List ℕ) × (ℕ × List ℕ)) :
    fatStepBranch s b = (
  let G := s.1.1.1; let stack := s.2.2
  let d' := b.1.1; let S' := b.1.2; let U := b.2.2
  let rem := S'.filter fun v => !(U.any (· == v))
  let comps := componentsOf G rem
  if comps.isEmpty then
    some (s.1, (Sum.inr (Sum.inr (Sum.inl (mergeFat U []))), stack))
  else
    let C := comps.headD []
    let rest := comps.tail
    some (s.1, (Sum.inl (d', C), Sum.inr (Sum.inl (b, (rest, []))) :: stack))
    ) := rfl

/-- Return transition when top frame is `SolveWait (seen, m)`. -/
@[expose] def fatStepRetWait (s : FatState) (res : FatElimData ⊕ List ℕ)
    (wm : List (ℕ × ℕ) × ℕ) : Option FatState :=
  let restStack := s.2.2.tail
  match res with
  | Sum.inl T => some (s.1, (Sum.inr (Sum.inr (Sum.inl T)), restStack))
  | Sum.inr obsVerts =>
    some (s.1, (Sum.inr (Sum.inr (Sum.inr (connectToRoot wm.1 wm.2 obsVerts))), restStack))

theorem fatStepRetWait_eq (s : FatState) (res : FatElimData ⊕ List ℕ) (wm : List (ℕ × ℕ) × ℕ) :
    fatStepRetWait s res wm = (
  let restStack := s.2.2.tail
  match res with
  | Sum.inl T => some (s.1, (Sum.inr (Sum.inr (Sum.inl T)), restStack))
  | Sum.inr obsVerts =>
    some (s.1, (Sum.inr (Sum.inr (Sum.inr (connectToRoot wm.1 wm.2 obsVerts))), restStack))
    ) := rfl

/-- Return transition when top frame is `CompLoop`. -/
@[expose] def fatStepRetComp (s : FatState) (res : FatElimData ⊕ List ℕ)
    (f : ((ℕ × List ℕ) × (ℕ × List ℕ)) × (List (List ℕ) × List FatElimData)) : Option FatState :=
  let d' := f.1.1.1; let S' := f.1.1.2; let remDepth := f.1.2.1; let U := f.1.2.2
  let pendingComps := f.2.1; let accTreesRev := f.2.2
  let restStack := s.2.2.tail
  match res with
  | Sum.inr obs =>
    if remDepth == 0 then
      some (s.1, (Sum.inr (Sum.inr (Sum.inr obs)), restStack))
    else if obs.isEmpty then
      some (s.1, (Sum.inr (Sum.inr (Sum.inr [])), restStack))
    else
      let v := obs.headD 0
      let vs := obs.tail
      some (s.1, (Sum.inr (Sum.inl ((d', S'), (remDepth - 1, v :: U))),
        Sum.inr (Sum.inr (((d', S'), (remDepth - 1, U)), (vs, obs))) :: restStack))
  | Sum.inl T =>
    let accTreesRev' := T :: accTreesRev
    if pendingComps.isEmpty then
      some (s.1, (Sum.inr (Sum.inr (Sum.inl (mergeFat U accTreesRev'.reverse))), restStack))
    else
      let C := pendingComps.headD []
      let restComps := pendingComps.tail
      some (s.1, (Sum.inl (d', C),
        Sum.inr (Sum.inl (f.1, (restComps, accTreesRev'))) :: restStack))

theorem fatStepRetComp_eq (s : FatState) (res : FatElimData ⊕ List ℕ)
    (f : ((ℕ × List ℕ) × (ℕ × List ℕ)) × (List (List ℕ) × List FatElimData)) :
    fatStepRetComp s res f = (
  let d' := f.1.1.1; let S' := f.1.1.2; let remDepth := f.1.2.1; let U := f.1.2.2
  let pendingComps := f.2.1; let accTreesRev := f.2.2
  let restStack := s.2.2.tail
  match res with
  | Sum.inr obs =>
    if remDepth == 0 then
      some (s.1, (Sum.inr (Sum.inr (Sum.inr obs)), restStack))
    else if obs.isEmpty then
      some (s.1, (Sum.inr (Sum.inr (Sum.inr [])), restStack))
    else
      let v := obs.headD 0
      let vs := obs.tail
      some (s.1, (Sum.inr (Sum.inl ((d', S'), (remDepth - 1, v :: U))),
        Sum.inr (Sum.inr (((d', S'), (remDepth - 1, U)), (vs, obs))) :: restStack))
  | Sum.inl T =>
    let accTreesRev' := T :: accTreesRev
    if pendingComps.isEmpty then
      some (s.1, (Sum.inr (Sum.inr (Sum.inl (mergeFat U accTreesRev'.reverse))), restStack))
    else
      let C := pendingComps.headD []
      let restComps := pendingComps.tail
      some (s.1, (Sum.inl (d', C),
        Sum.inr (Sum.inl (f.1, (restComps, accTreesRev'))) :: restStack))
    ) := rfl

/-- Return transition when top frame is `BranchLoop`. -/
@[expose] def fatStepRetBr (s : FatState) (res : FatElimData ⊕ List ℕ)
    (f : ((ℕ × List ℕ) × (ℕ × List ℕ)) × (List ℕ × List ℕ)) : Option FatState :=
  let d' := f.1.1.1; let S' := f.1.1.2; let r := f.1.2.1; let U := f.1.2.2
  let pendingVerts := f.2.1; let accObs := f.2.2
  let restStack := s.2.2.tail
  match res with
  | Sum.inl T => some (s.1, (Sum.inr (Sum.inr (Sum.inl T)), restStack))
  | Sum.inr subObs =>
    let accObs' := (accObs ++ subObs).dedup
    if pendingVerts.isEmpty then
      some (s.1, (Sum.inr (Sum.inr (Sum.inr accObs')), restStack))
    else
      let v := pendingVerts.headD 0
      let vs := pendingVerts.tail
      some (s.1, (Sum.inr (Sum.inl ((d', S'), (r, v :: U))),
        Sum.inr (Sum.inr (f.1, (vs, accObs'))) :: restStack))

theorem fatStepRetBr_eq (s : FatState) (res : FatElimData ⊕ List ℕ)
    (f : ((ℕ × List ℕ) × (ℕ × List ℕ)) × (List ℕ × List ℕ)) :
    fatStepRetBr s res f = (
  let d' := f.1.1.1; let S' := f.1.1.2; let r := f.1.2.1; let U := f.1.2.2
  let pendingVerts := f.2.1; let accObs := f.2.2
  let restStack := s.2.2.tail
  match res with
  | Sum.inl T => some (s.1, (Sum.inr (Sum.inr (Sum.inl T)), restStack))
  | Sum.inr subObs =>
    let accObs' := (accObs ++ subObs).dedup
    if pendingVerts.isEmpty then
      some (s.1, (Sum.inr (Sum.inr (Sum.inr accObs')), restStack))
    else
      let v := pendingVerts.headD 0
      let vs := pendingVerts.tail
      some (s.1, (Sum.inr (Sum.inl ((d', S'), (r, v :: U))),
        Sum.inr (Sum.inr (f.1, (vs, accObs'))) :: restStack))
    ) := rfl

/-- Transition branch for `ReturnVal res`. -/
@[expose] def fatStepReturn (s : FatState) (res : FatElimData ⊕ List ℕ) : Option FatState :=
  let G := s.1.1.1; let k := s.1.1.2; let d := s.1.2.1
  let autoInc := s.1.2.2; let stack := s.2.2
  if stack.isEmpty then
    if autoInc then
      match res with
      | Sum.inl _ => none
      | Sum.inr _ =>
        if k < G.vertices.dedup.length then
          some (((G, k + 1), (d, true)), (fatInitTask d G (k + 1), []))
        else none
    else none
  else
    match stack.headD (Sum.inl ([], 0)) with
    | Sum.inl wm => fatStepRetWait s res wm
    | Sum.inr (Sum.inl f) => fatStepRetComp s res f
    | Sum.inr (Sum.inr f) => fatStepRetBr s res f

theorem fatStepReturn_eq (s : FatState) (res : FatElimData ⊕ List ℕ) :
    fatStepReturn s res = (
  let G := s.1.1.1; let k := s.1.1.2; let d := s.1.2.1
  let autoInc := s.1.2.2; let stack := s.2.2
  if stack.isEmpty then
    if autoInc then
      match res with
      | Sum.inl _ => none
      | Sum.inr _ =>
        if k < G.vertices.dedup.length then
          some (((G, k + 1), (d, true)), (fatInitTask d G (k + 1), []))
        else none
    else none
  else
    match stack.headD (Sum.inl ([], 0)) with
    | Sum.inl wm => fatStepRetWait s res wm
    | Sum.inr (Sum.inl f) => fatStepRetComp s res f
    | Sum.inr (Sum.inr f) => fatStepRetBr s res f
    ) := rfl

/-- Single step of the DFS stack machine; returns `none` upon halting. -/
@[expose] def fatStep : Option FatState → Option FatState
  | none => none
  | some s =>
    match s.2.1 with
    | Sum.inl p => fatStepSolve s p
    | Sum.inr (Sum.inl b) => fatStepBranch s b
    | Sum.inr (Sum.inr res) => fatStepReturn s res

theorem fatStep_none : fatStep none = none := rfl

theorem fatStep_some (s : FatState) :
    fatStep (some s) = (match s.2.1 with
      | Sum.inl p => fatStepSolve s p
      | Sum.inr (Sum.inl b) => fatStepBranch s b
      | Sum.inr (Sum.inr res) => fatStepReturn s res) := rfl

/-- Output extraction for `dfsFindFatElim`. -/
@[expose] def fatFinFind : Option FatState → Option FatElimData
  | none => none
  | some s =>
    match s.2.1 with
    | Sum.inr (Sum.inr (Sum.inl T)) => some T
    | _ => none

theorem fatFinFind_none : fatFinFind none = none := rfl

theorem fatFinFind_some (s : FatState) :
    fatFinFind (some s) = (match s.2.1 with
      | Sum.inr (Sum.inr (Sum.inl T)) => some T
      | _ => none) := rfl

/-- Output extraction for `findOptimalFatElim`. -/
@[expose] def fatFinOpt : Option FatState → ℕ × FatElimData
  | none => (0, [])
  | some s =>
    match s.2.1 with
    | Sum.inr (Sum.inr (Sum.inl T)) => (s.1.1.2, T)
    | _ => (s.1.1.2, [])

theorem fatFinOpt_none : fatFinOpt none = (0, []) := rfl

theorem fatFinOpt_some (s : FatState) :
    fatFinOpt (some s) = (match s.2.1 with
      | Sum.inr (Sum.inr (Sum.inl T)) => (s.1.1.2, T)
      | _ => (s.1.1.2, [])) := rfl

end

/-! ### Polynomial-time certificates for `fatInit*`, `fatStep`, `fatFin*` -/

private abbrev encFatHdr : ((Cslib.Complexity.Graph × ℕ) × (ℕ × Bool)) ↪ List Bool :=
  encPair (encPair encGraph encNat) (encPair encNat encBool)

private abbrev encFatSolv : (ℕ × List ℕ) ↪ List Bool :=
  encPair encNat (encList encNat)

private abbrev encFatBr : ((ℕ × List ℕ) × (ℕ × List ℕ)) ↪ List Bool :=
  encPair encFatSolv encFatSolv

private abbrev encFatRes : (FatElimData ⊕ List ℕ) ↪ List Bool :=
  encSum encFatElimData (encList encNat)

private abbrev encFatWait : (List (ℕ × ℕ) × ℕ) ↪ List Bool :=
  encPair (encList (encPair encNat encNat)) encUnary

private abbrev encFatCompF :
    (((ℕ × List ℕ) × (ℕ × List ℕ)) × (List (List ℕ) × List FatElimData)) ↪ List Bool :=
  encPair encFatBr (encPair (encList (encList encNat)) (encList encFatElimData))

private abbrev encFatBrF :
    (((ℕ × List ℕ) × (ℕ × List ℕ)) × (List ℕ × List ℕ)) ↪ List Bool :=
  encPair encFatBr (encPair (encList encNat) (encList encNat))

private theorem poly_wrapRes :
    ComputableInPolyTime
      (fun r : FatElimData ⊕ List ℕ => (Sum.inr (Sum.inr r) : FatTask)) encFatRes encFatTask :=
  (ComputableInPolyTime.sumInr encFatSolv _).comp (ComputableInPolyTime.sumInr encFatBr encFatRes)

private theorem poly_wrapBr :
    ComputableInPolyTime
      (fun b : (ℕ × List ℕ) × (ℕ × List ℕ) => (Sum.inr (Sum.inl b) : FatTask))
      encFatBr encFatTask :=
  (ComputableInPolyTime.sumInr encFatSolv _).comp (ComputableInPolyTime.sumInl encFatBr encFatRes)

private theorem poly_wrapSolv :
    ComputableInPolyTime
      (fun a : ℕ × List ℕ => (Sum.inl a : FatTask)) encFatSolv encFatTask :=
  ComputableInPolyTime.sumInl encFatSolv _

private theorem poly_graphVertices :
    ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.vertices)
      encGraph (encList encNat) :=
  (ComputableInPolyTime.fst (encList encNat) (encList (encPair encNat encNat))).comp
    ((ComputableInDegree.of_eq (encIn := encGraph)
      (encMid := encPair (encList encNat) (encList (encPair encNat encNat)))
      (f := fun G : Cslib.Complexity.Graph => (G.vertices, G.edges))
      fun _ => rfl).computableInPolyTime)

private theorem computableInPolyTime_fatInitTask :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => fatInitTask p.2 p.1.1 p.1.2)
      (encPair (encPair encGraph encNat) encNat) encFatTask := by
  have hGk := ComputableInPolyTime.fst (encPair encGraph encNat) encNat
  have hd := ComputableInPolyTime.snd (encPair encGraph encNat) encNat
  have hG := (ComputableInPolyTime.fst encGraph encNat).comp hGk
  have hk := (ComputableInPolyTime.snd encGraph encNat).comp hGk
  have hV := poly_graphVertices.comp hG
  have hU := computableInPolyTime_dedup_nat.comp hV
  have hUlen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encNat).comp hU)
  have h0 := ComputableInPolyTime.ite'
    ((ComputableInPolyTime.listIsEmpty' encNat).comp hV)
    (ComputableInPolyTime.const (encOut := encFatTask) (Sum.inr (Sum.inr (Sum.inl []))))
    (ComputableInPolyTime.const (encOut := encFatTask) (Sum.inr (Sum.inr (Sum.inr []))))
  have h1 := ComputableInPolyTime.ite'
    (poly_binary_le hUlen hk)
    (poly_wrapRes.comp ((ComputableInPolyTime.sumInl encFatElimData (encList encNat)).comp
      ((ComputableInPolyTime.cons (encPair encNat (encList encNat))).comp
        (((ComputableInPolyTime.const (encOut := encNat) 0).prod hU).prod
          (ComputableInPolyTime.const (encOut := encFatElimData) [])))))
    (ComputableInPolyTime.const (encOut := encFatTask) (Sum.inr (Sum.inr (Sum.inr []))))
  have hd2 := ComputableInPolyTime.binary_sub' hd (ComputableInPolyTime.const (encOut := encNat) 2)
  have h2 := ComputableInPolyTime.ite'
    ((ComputableInPolyTime.listIsEmpty' encNat).comp hU)
    (ComputableInPolyTime.const (encOut := encFatTask) (Sum.inr (Sum.inr (Sum.inl []))))
    (poly_wrapBr.comp
      ((hd2.prod hU).prod (hk.prod (ComputableInPolyTime.const (encOut := encList encNat) []))))
  exact (ComputableInPolyTime.ite'
    (poly_binary_beq hd (ComputableInPolyTime.const (encOut := encNat) 0)) h0
    (ComputableInPolyTime.ite'
      (poly_binary_beq hd (ComputableInPolyTime.const (encOut := encNat) 1)) h1 h2)).of_enc_eq
    fun p => congrArg encFatTask (by
      dsimp only [fatInitTask, Function.comp_apply]
      simp only [decide_eq_true_eq])

/-- Polynomial-time initialization for `dfsFindFatElim`. -/
public theorem computableInPolyTime_fatInitFind :
    ComputableInPolyTime fatInitFind
      (encPair (encPair encGraph encNat) encNat) (encOption encFatState) := by
  have hGk := ComputableInPolyTime.fst (encPair encGraph encNat) encNat
  have hd := ComputableInPolyTime.snd (encPair encGraph encNat) encNat
  have hhdr := hGk.prod (hd.prod (ComputableInPolyTime.const (encOut := encBool) false))
  have hbody := computableInPolyTime_fatInitTask.prod
    (ComputableInPolyTime.const (encOut := encList encFatFrame) [])
  exact (ComputableInPolyTime.optionSome encFatState).comp (hhdr.prod hbody)

/-- Polynomial-time initialization for `findOptimalFatElim d`. -/
public theorem computableInPolyTime_fatInitOpt (d : ℕ) :
    ComputableInPolyTime (fatInitOpt d) encGraph (encOption encFatState) := by
  have hid : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G) encGraph encGraph :=
    ComputableInPolyTime.id'
  have hGk := hid.prod (ComputableInPolyTime.const (encOut := encNat) 0)
  have hd : ComputableInPolyTime (fun _ : Cslib.Complexity.Graph => d) encGraph encNat :=
    ComputableInPolyTime.const (encOut := encNat) d
  have hhdr := hGk.prod (hd.prod (ComputableInPolyTime.const (encOut := encBool) true))
  have htask := computableInPolyTime_fatInitTask.comp (hGk.prod hd)
  have hbody := htask.prod (ComputableInPolyTime.const (encOut := encList encFatFrame) [])
  exact ((ComputableInPolyTime.optionSome encFatState).comp
    (hhdr.prod hbody)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_fatStepSolve :
    ComputableInPolyTime (fun q : FatState × (ℕ × List ℕ) => fatStepSolve q.1 q.2)
      (encPair encFatState encFatSolv) (encOption encFatState) := by
  have hs := ComputableInPolyTime.fst encFatState encFatSolv
  have hp := ComputableInPolyTime.snd encFatState encFatSolv
  have hhdr :=
    (ComputableInPolyTime.fst encFatHdr (encPair encFatTask (encList encFatFrame))).comp hs
  have hstack := ((ComputableInPolyTime.snd encFatTask (encList encFatFrame)).comp
    (ComputableInPolyTime.snd encFatHdr (encPair encFatTask (encList encFatFrame)))).comp hs
  have hGk :=
    (ComputableInPolyTime.fst (encPair encGraph encNat) (encPair encNat encBool)).comp hhdr
  have hG := (ComputableInPolyTime.fst encGraph encNat).comp hGk
  have hk := (ComputableInPolyTime.snd encGraph encNat).comp hGk
  have hd' := (ComputableInPolyTime.fst encNat (encList encNat)).comp hp
  have hS := (ComputableInPolyTime.snd encNat (encList encNat)).comp hp
  have hU := computableInPolyTime_dedup_nat.comp hS
  have hUlen_u := (ComputableInPolyTime.length_list encNat).comp hU
  have hUlen := ComputableInPolyTime.unary_to_binary.comp hUlen_u
  -- `d' == 0` subbranch
  have hminKU := (ComputableInPolyTime.binary_min_unary' hUlen_u hk).of_enc_eq fun q =>
    congrArg encUnary (Nat.min_comm q.1.1.1.2 q.2.2.dedup.length)
  have hres0 := ComputableInPolyTime.ite' (poly_binary_le hUlen hk)
    ((ComputableInPolyTime.sumInl encFatElimData (encList encNat)).comp
      ((ComputableInPolyTime.cons (encPair encNat (encList encNat))).comp
        (((ComputableInPolyTime.const (encOut := encNat) 0).prod hU).prod
          (ComputableInPolyTime.const (encOut := encFatElimData) []))))
    ((ComputableInPolyTime.sumInr encFatElimData (encList encNat)).comp
      (computableInPolyTime_growConnected.comp ((hG.prod hU).prod hminKU)))
  have hb0 := (ComputableInPolyTime.optionSome encFatState).comp
    (hhdr.prod ((poly_wrapRes.comp hres0).prod hstack))
  -- `d' != 0` subbranch
  have hexp := ComputableInPolyTime.binary_mul.comp
    ((ComputableInPolyTime.binary_add' hd' (ComputableInPolyTime.const (encOut := encNat) 1)).prod
      hk)
  have hcap := ComputableInPolyTime.unary_add' hUlen_u
    (ComputableInPolyTime.const (encOut := encUnary) 1)
  have hL := computableInPolyTime_cappedPow2.comp (hexp.prod hcap)
  have hm := (ComputableInPolyTime.binary_min_unary' hUlen_u hL).of_enc_eq fun q =>
    congrArg encUnary (Nat.min_comm _ q.2.2.dedup.length)
  have hbfs := computableInPolyTime_bfsLayers.comp ((hG.prod hU).prod hm)
  have hseen := (ComputableInPolyTime.fst (encList (encPair encNat encNat)) (encList encNat)).comp
    hbfs
  have hfront := (ComputableInPolyTime.snd (encList (encPair encNat encNat)) (encList encNat)).comp
    hbfs
  have hcond := poly_bool_and (poly_binary_le hL hUlen)
    (poly_bool_not ((ComputableInPolyTime.listIsEmpty' encNat).comp hfront))
  have hpath := computableInPolyTime_bfsPath.comp
    ((hseen.prod hm).prod (ComputableInPolyTime.listHeadDWithInput hfront
      (ComputableInPolyTime.const (encOut := encNat) 0)))
  have hbPath := (ComputableInPolyTime.optionSome encFatState).comp
    (hhdr.prod ((poly_wrapRes.comp
      ((ComputableInPolyTime.sumInr encFatElimData (encList encNat)).comp hpath)).prod hstack))
  have hsub1 := ComputableInPolyTime.binary_sub' hd'
    (ComputableInPolyTime.const (encOut := encNat) 1)
  have hpushWait := (ComputableInPolyTime.cons encFatFrame).comp
    (((ComputableInPolyTime.sumInl encFatWait _).comp (hseen.prod hm)).prod hstack)
  have hbCall := (ComputableInPolyTime.optionSome encFatState).comp
    (hhdr.prod ((poly_wrapBr.comp
      ((hsub1.prod hU).prod
        (hk.prod (ComputableInPolyTime.const (encOut := encList encNat) [])))).prod hpushWait))
  have hbEmp := (ComputableInPolyTime.optionSome encFatState).comp
    (hhdr.prod ((ComputableInPolyTime.const (encOut := encFatTask)
      (Sum.inr (Sum.inr (Sum.inl [])))).prod hstack))
  have hbPos := ComputableInPolyTime.ite' ((ComputableInPolyTime.listIsEmpty' encNat).comp hU)
    hbEmp (ComputableInPolyTime.ite' hcond hbPath hbCall)
  exact (ComputableInPolyTime.ite'
    (poly_binary_beq hd' (ComputableInPolyTime.const (encOut := encNat) 0)) hb0 hbPos).of_enc_eq
    fun q => congrArg (encOption encFatState) (by
      dsimp only [fatStepSolve, Function.comp_apply]
      simp only [decide_eq_true_eq])

private theorem computableInPolyTime_fatStepBranch :
    ComputableInPolyTime
      (fun q : FatState × ((ℕ × List ℕ) × (ℕ × List ℕ)) => fatStepBranch q.1 q.2)
      (encPair encFatState encFatBr) (encOption encFatState) := by
  let encQ := encPair encFatState encFatBr
  have hs := ComputableInPolyTime.fst encFatState encFatBr
  have hb := ComputableInPolyTime.snd encFatState encFatBr
  have hhdr :=
    (ComputableInPolyTime.fst encFatHdr (encPair encFatTask (encList encFatFrame))).comp hs
  have hstack := ((ComputableInPolyTime.snd encFatTask (encList encFatFrame)).comp
    (ComputableInPolyTime.snd encFatHdr (encPair encFatTask (encList encFatFrame)))).comp hs
  have hG := (ComputableInPolyTime.fst encGraph encNat).comp
    ((ComputableInPolyTime.fst (encPair encGraph encNat) (encPair encNat encBool)).comp hhdr)
  have hdS := (ComputableInPolyTime.fst encFatSolv encFatSolv).comp hb
  have hrU := (ComputableInPolyTime.snd encFatSolv encFatSolv).comp hb
  have hd' := (ComputableInPolyTime.fst encNat (encList encNat)).comp hdS
  have hS' := (ComputableInPolyTime.snd encNat (encList encNat)).comp hdS
  have hU := (ComputableInPolyTime.snd encNat (encList encNat)).comp hrU
  have hrem : ComputableInPolyTime
      (fun q : FatState × ((ℕ × List ℕ) × (ℕ × List ℕ)) =>
        q.2.1.2.filter fun v => !(q.2.2.2.any (· == v))) encQ (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hS' ?_
    let encQV := encPair encQ encNat
    have hq := ComputableInPolyTime.fst encQ encNat
    have hv := ComputableInPolyTime.snd encQ encNat
    refine poly_bool_not (ComputableInPolyTime.anyWithInput (hU.comp hq) ?_)
    exact poly_binary_beq (ComputableInPolyTime.snd encQV encNat)
      (hv.comp (ComputableInPolyTime.fst encQV encNat))
  have hcomps := computableInPolyTime_componentsOf.comp (hG.prod hrem)
  have hC := ComputableInPolyTime.listHeadDWithInput hcomps
    (ComputableInPolyTime.const (encOut := encList encNat) [])
  have hrest := (ComputableInPolyTime.listTail (encList encNat)).comp hcomps
  have hmerge0 := computableInPolyTime_mergeFat.comp
    (hU.prod (ComputableInPolyTime.const (encOut := encList encFatElimData) []))
  have hbEmp := (ComputableInPolyTime.optionSome encFatState).comp
    (hhdr.prod ((poly_wrapRes.comp
      ((ComputableInPolyTime.sumInl encFatElimData (encList encNat)).comp hmerge0)).prod hstack))
  have hframe := ((ComputableInPolyTime.sumInr encFatWait _).comp
    (ComputableInPolyTime.sumInl encFatCompF encFatBrF)).comp
    (hb.prod (hrest.prod (ComputableInPolyTime.const (encOut := encList encFatElimData) [])))
  have hbNonEmp := (ComputableInPolyTime.optionSome encFatState).comp
    (hhdr.prod ((poly_wrapSolv.comp (hd'.prod hC)).prod
      ((ComputableInPolyTime.cons encFatFrame).comp (hframe.prod hstack))))
  exact (ComputableInPolyTime.ite'
    ((ComputableInPolyTime.listIsEmpty' (encList encNat)).comp hcomps) hbEmp hbNonEmp).of_enc_eq
    fun q => rfl

private theorem poly_fatState_hdr :
    ComputableInPolyTime (fun s : FatState => s.1) encFatState encFatHdr :=
  ComputableInPolyTime.fst encFatHdr (encPair encFatTask (encList encFatFrame))

private theorem poly_fatState_tail :
    ComputableInPolyTime (fun s : FatState => s.2.2.tail) encFatState (encList encFatFrame) :=
  (ComputableInPolyTime.listTail encFatFrame).comp
    ((ComputableInPolyTime.snd encFatTask (encList encFatFrame)).comp
      (ComputableInPolyTime.snd encFatHdr (encPair encFatTask (encList encFatFrame))))

private theorem computableInPolyTime_fatStepRetWait :
    ComputableInPolyTime
      (fun w : (FatState × (FatElimData ⊕ List ℕ)) × (List (ℕ × ℕ) × ℕ) =>
        fatStepRetWait w.1.1 w.1.2 w.2)
      (encPair (encPair encFatState encFatRes) encFatWait) (encOption encFatState) := by
  let encQ := encPair encFatState encFatRes
  let encW := encPair encQ encFatWait
  have hq := ComputableInPolyTime.fst encQ encFatWait
  have hwm := ComputableInPolyTime.snd encQ encFatWait
  have hs := (ComputableInPolyTime.fst encFatState encFatRes).comp hq
  have hres := (ComputableInPolyTime.snd encFatState encFatRes).comp hq
  have hhdr := poly_fatState_hdr.comp hs
  have hrest := poly_fatState_tail.comp hs
  have hleft : ComputableInPolyTime
      (fun u : ((FatState × (FatElimData ⊕ List ℕ)) × (List (ℕ × ℕ) × ℕ)) × FatElimData =>
        some (u.1.1.1.1, (Sum.inr (Sum.inr (Sum.inl u.2)), u.1.1.1.2.2.tail)))
      (encPair encW encFatElimData) (encOption encFatState) :=
    (ComputableInPolyTime.optionSome encFatState).comp
      ((hhdr.comp (ComputableInPolyTime.fst encW encFatElimData)).prod
        ((poly_wrapRes.comp ((ComputableInPolyTime.sumInl encFatElimData (encList encNat)).comp
          (ComputableInPolyTime.snd encW encFatElimData))).prod
          (hrest.comp (ComputableInPolyTime.fst encW encFatElimData))))
  have hright : ComputableInPolyTime
      (fun u : ((FatState × (FatElimData ⊕ List ℕ)) × (List (ℕ × ℕ) × ℕ)) × List ℕ =>
        some (u.1.1.1.1,
          (Sum.inr (Sum.inr (Sum.inr (connectToRoot u.1.2.1 u.1.2.2 u.2))),
            u.1.1.1.2.2.tail)))
      (encPair encW (encList encNat)) (encOption encFatState) :=
    (ComputableInPolyTime.optionSome encFatState).comp
      ((hhdr.comp (ComputableInPolyTime.fst encW (encList encNat))).prod
        ((poly_wrapRes.comp ((ComputableInPolyTime.sumInr encFatElimData (encList encNat)).comp
          (computableInPolyTime_connectToRoot.comp
            ((hwm.comp (ComputableInPolyTime.fst encW (encList encNat))).prod
              (ComputableInPolyTime.snd encW (encList encNat)))))).prod
          (hrest.comp (ComputableInPolyTime.fst encW (encList encNat)))))
  exact (ComputableInPolyTime.sumElimWithInput
    (left := fun w T => some (w.1.1.1, (Sum.inr (Sum.inr (Sum.inl T)), w.1.1.2.2.tail)))
    (right := fun w obs =>
      some (w.1.1.1, (Sum.inr (Sum.inr (Sum.inr (connectToRoot w.2.1 w.2.2 obs))),
        w.1.1.2.2.tail)))
    hres hleft hright).of_enc_eq fun w => by
      rcases w with ⟨⟨s, r⟩, wm⟩
      dsimp only [fatStepRetWait, Function.comp_apply]
      cases r <;> rfl

private theorem computableInPolyTime_fatStepRetComp :
    ComputableInPolyTime
      (fun w : (FatState × (FatElimData ⊕ List ℕ)) ×
          (((ℕ × List ℕ) × (ℕ × List ℕ)) × (List (List ℕ) × List FatElimData)) =>
        fatStepRetComp w.1.1 w.1.2 w.2)
      (encPair (encPair encFatState encFatRes) encFatCompF) (encOption encFatState) := by
  let encQ := encPair encFatState encFatRes
  let encW := encPair encQ encFatCompF
  have hq := ComputableInPolyTime.fst encQ encFatCompF
  have hf := ComputableInPolyTime.snd encQ encFatCompF
  have hs := (ComputableInPolyTime.fst encFatState encFatRes).comp hq
  have hres := (ComputableInPolyTime.snd encFatState encFatRes).comp hq
  have hhdr := poly_fatState_hdr.comp hs
  have hrest := poly_fatState_tail.comp hs
  have hbr := (ComputableInPolyTime.fst encFatBr
    (encPair (encList (encList encNat)) (encList encFatElimData))).comp hf
  have hpa := (ComputableInPolyTime.snd encFatBr
    (encPair (encList (encList encNat)) (encList encFatElimData))).comp hf
  have hdS := (ComputableInPolyTime.fst encFatSolv encFatSolv).comp hbr
  have hrU := (ComputableInPolyTime.snd encFatSolv encFatSolv).comp hbr
  have hd' := (ComputableInPolyTime.fst encNat (encList encNat)).comp hdS
  have hrem := (ComputableInPolyTime.fst encNat (encList encNat)).comp hrU
  have hU := (ComputableInPolyTime.snd encNat (encList encNat)).comp hrU
  have hpend := (ComputableInPolyTime.fst (encList (encList encNat))
    (encList encFatElimData)).comp hpa
  have hacc := (ComputableInPolyTime.snd (encList (encList encNat))
    (encList encFatElimData)).comp hpa
  have hleft : ComputableInPolyTime
      (fun u : ((FatState × (FatElimData ⊕ List ℕ)) ×
          (((ℕ × List ℕ) × (ℕ × List ℕ)) × (List (List ℕ) × List FatElimData))) × FatElimData =>
        fatStepRetComp u.1.1.1 (Sum.inl u.2) u.1.2)
      (encPair encW encFatElimData) (encOption encFatState) := by
    have hw := ComputableInPolyTime.fst encW encFatElimData
    have hT := ComputableInPolyTime.snd encW encFatElimData
    have hacc' := (ComputableInPolyTime.cons encFatElimData).comp (hT.prod (hacc.comp hw))
    have hpend_u := hpend.comp hw
    have hhdr_u := hhdr.comp hw
    have hrest_u := hrest.comp hw
    have hmerged := computableInPolyTime_mergeFat.comp
      ((hU.comp hw).prod ((ComputableInPolyTime.listReverse encFatElimData).comp hacc'))
    have hbDone := (ComputableInPolyTime.optionSome encFatState).comp
      (hhdr_u.prod ((poly_wrapRes.comp
        ((ComputableInPolyTime.sumInl encFatElimData (encList encNat)).comp hmerged)).prod hrest_u))
    have hC := ComputableInPolyTime.listHeadDWithInput hpend_u
      (ComputableInPolyTime.const (encOut := encList encNat) [])
    have hrc := (ComputableInPolyTime.listTail (encList encNat)).comp hpend_u
    have hnf := ((ComputableInPolyTime.sumInr encFatWait _).comp
      (ComputableInPolyTime.sumInl encFatCompF encFatBrF)).comp
      ((hbr.comp hw).prod (hrc.prod hacc'))
    have hbNext := (ComputableInPolyTime.optionSome encFatState).comp
      (hhdr_u.prod ((poly_wrapSolv.comp ((hd'.comp hw).prod hC)).prod
        ((ComputableInPolyTime.cons encFatFrame).comp (hnf.prod hrest_u))))
    exact (ComputableInPolyTime.ite'
      ((ComputableInPolyTime.listIsEmpty' (encList encNat)).comp hpend_u) hbDone hbNext).of_enc_eq
      fun u => rfl
  have hright : ComputableInPolyTime
      (fun u : ((FatState × (FatElimData ⊕ List ℕ)) ×
          (((ℕ × List ℕ) × (ℕ × List ℕ)) × (List (List ℕ) × List FatElimData))) × List ℕ =>
        fatStepRetComp u.1.1.1 (Sum.inr u.2) u.1.2)
      (encPair encW (encList encNat)) (encOption encFatState) := by
    have hw := ComputableInPolyTime.fst encW (encList encNat)
    have hobs := ComputableInPolyTime.snd encW (encList encNat)
    have hhdr_u := hhdr.comp hw
    have hrest_u := hrest.comp hw
    have hrem_u := hrem.comp hw
    have hb0 := (ComputableInPolyTime.optionSome encFatState).comp
      (hhdr_u.prod ((poly_wrapRes.comp
        ((ComputableInPolyTime.sumInr encFatElimData (encList encNat)).comp hobs)).prod hrest_u))
    have hbEmp := (ComputableInPolyTime.optionSome encFatState).comp
      (hhdr_u.prod ((ComputableInPolyTime.const (encOut := encFatTask)
        (Sum.inr (Sum.inr (Sum.inr [])))).prod hrest_u))
    have hv := ComputableInPolyTime.listHeadDWithInput hobs
      (ComputableInPolyTime.const (encOut := encNat) 0)
    have hvs := (ComputableInPolyTime.listTail encNat).comp hobs
    have hr1 := ComputableInPolyTime.binary_sub' hrem_u
      (ComputableInPolyTime.const (encOut := encNat) 1)
    have hvU := (ComputableInPolyTime.cons encNat).comp (hv.prod (hU.comp hw))
    have hnf := ((ComputableInPolyTime.sumInr encFatWait _).comp
      (ComputableInPolyTime.sumInr encFatCompF encFatBrF)).comp
      (((hdS.comp hw).prod (hr1.prod (hU.comp hw))).prod (hvs.prod hobs))
    have hbGo := (ComputableInPolyTime.optionSome encFatState).comp
      (hhdr_u.prod ((poly_wrapBr.comp ((hdS.comp hw).prod (hr1.prod hvU))).prod
        ((ComputableInPolyTime.cons encFatFrame).comp (hnf.prod hrest_u))))
    exact (ComputableInPolyTime.ite'
      (poly_binary_beq hrem_u (ComputableInPolyTime.const (encOut := encNat) 0)) hb0
      (ComputableInPolyTime.ite'
        ((ComputableInPolyTime.listIsEmpty' encNat).comp hobs) hbEmp hbGo)).of_enc_eq fun u => rfl
  exact (ComputableInPolyTime.sumElimWithInput
    (left := fun w T => fatStepRetComp w.1.1 (Sum.inl T) w.2)
    (right := fun w obs => fatStepRetComp w.1.1 (Sum.inr obs) w.2)
    hres hleft hright).of_enc_eq fun w => by
      rcases w with ⟨⟨s, r⟩, f⟩
      dsimp only [Function.comp_apply]
      cases r <;> rfl

private theorem computableInPolyTime_fatStepRetBr :
    ComputableInPolyTime
      (fun w : (FatState × (FatElimData ⊕ List ℕ)) ×
          (((ℕ × List ℕ) × (ℕ × List ℕ)) × (List ℕ × List ℕ)) =>
        fatStepRetBr w.1.1 w.1.2 w.2)
      (encPair (encPair encFatState encFatRes) encFatBrF) (encOption encFatState) := by
  let encQ := encPair encFatState encFatRes
  let encW := encPair encQ encFatBrF
  have hq := ComputableInPolyTime.fst encQ encFatBrF
  have hf := ComputableInPolyTime.snd encQ encFatBrF
  have hs := (ComputableInPolyTime.fst encFatState encFatRes).comp hq
  have hres := (ComputableInPolyTime.snd encFatState encFatRes).comp hq
  have hhdr := poly_fatState_hdr.comp hs
  have hrest := poly_fatState_tail.comp hs
  have hbr := (ComputableInPolyTime.fst encFatBr
    (encPair (encList encNat) (encList encNat))).comp hf
  have hpa := (ComputableInPolyTime.snd encFatBr
    (encPair (encList encNat) (encList encNat))).comp hf
  have hdS := (ComputableInPolyTime.fst encFatSolv encFatSolv).comp hbr
  have hrU := (ComputableInPolyTime.snd encFatSolv encFatSolv).comp hbr
  have hr := (ComputableInPolyTime.fst encNat (encList encNat)).comp hrU
  have hU := (ComputableInPolyTime.snd encNat (encList encNat)).comp hrU
  have hpend := (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp hpa
  have hacc := (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp hpa
  have hleft : ComputableInPolyTime
      (fun u : ((FatState × (FatElimData ⊕ List ℕ)) ×
          (((ℕ × List ℕ) × (ℕ × List ℕ)) × (List ℕ × List ℕ))) × FatElimData =>
        fatStepRetBr u.1.1.1 (Sum.inl u.2) u.1.2)
      (encPair encW encFatElimData) (encOption encFatState) :=
    (ComputableInPolyTime.optionSome encFatState).comp
      ((hhdr.comp (ComputableInPolyTime.fst encW encFatElimData)).prod
        ((poly_wrapRes.comp ((ComputableInPolyTime.sumInl encFatElimData (encList encNat)).comp
          (ComputableInPolyTime.snd encW encFatElimData))).prod
          (hrest.comp (ComputableInPolyTime.fst encW encFatElimData))))
  have hright : ComputableInPolyTime
      (fun u : ((FatState × (FatElimData ⊕ List ℕ)) ×
          (((ℕ × List ℕ) × (ℕ × List ℕ)) × (List ℕ × List ℕ))) × List ℕ =>
        fatStepRetBr u.1.1.1 (Sum.inr u.2) u.1.2)
      (encPair encW (encList encNat)) (encOption encFatState) := by
    have hw := ComputableInPolyTime.fst encW (encList encNat)
    have hsub := ComputableInPolyTime.snd encW (encList encNat)
    have hhdr_u := hhdr.comp hw
    have hrest_u := hrest.comp hw
    have hacc' := computableInPolyTime_dedup_nat.comp
      ((ComputableInPolyTime.listAppend encNat).comp ((hacc.comp hw).prod hsub))
    have hpend_u := hpend.comp hw
    have hbDone := (ComputableInPolyTime.optionSome encFatState).comp
      (hhdr_u.prod ((poly_wrapRes.comp
        ((ComputableInPolyTime.sumInr encFatElimData (encList encNat)).comp hacc')).prod hrest_u))
    have hv := ComputableInPolyTime.listHeadDWithInput hpend_u
      (ComputableInPolyTime.const (encOut := encNat) 0)
    have hvs := (ComputableInPolyTime.listTail encNat).comp hpend_u
    have hvU := (ComputableInPolyTime.cons encNat).comp (hv.prod (hU.comp hw))
    have hnf := ((ComputableInPolyTime.sumInr encFatWait _).comp
      (ComputableInPolyTime.sumInr encFatCompF encFatBrF)).comp
      ((hbr.comp hw).prod (hvs.prod hacc'))
    have hbGo := (ComputableInPolyTime.optionSome encFatState).comp
      (hhdr_u.prod ((poly_wrapBr.comp ((hdS.comp hw).prod ((hr.comp hw).prod hvU))).prod
        ((ComputableInPolyTime.cons encFatFrame).comp (hnf.prod hrest_u))))
    exact (ComputableInPolyTime.ite'
      ((ComputableInPolyTime.listIsEmpty' encNat).comp hpend_u) hbDone hbGo).of_enc_eq fun u => rfl
  exact (ComputableInPolyTime.sumElimWithInput
    (left := fun w T => fatStepRetBr w.1.1 (Sum.inl T) w.2)
    (right := fun w obs => fatStepRetBr w.1.1 (Sum.inr obs) w.2)
    hres hleft hright).of_enc_eq fun w => by
      rcases w with ⟨⟨s, r⟩, f⟩
      dsimp only [Function.comp_apply]
      cases r <;> rfl

private theorem computableInPolyTime_fatStepReturn :
    ComputableInPolyTime (fun q : FatState × (FatElimData ⊕ List ℕ) => fatStepReturn q.1 q.2)
      (encPair encFatState encFatRes) (encOption encFatState) := by
  let encOpt := encOption encFatState
  let encQ := encPair encFatState encFatRes
  have hs := ComputableInPolyTime.fst encFatState encFatRes
  have hres := ComputableInPolyTime.snd encFatState encFatRes
  have hhdr :=
    (ComputableInPolyTime.fst encFatHdr (encPair encFatTask (encList encFatFrame))).comp hs
  have hstack := ((ComputableInPolyTime.snd encFatTask (encList encFatFrame)).comp
    (ComputableInPolyTime.snd encFatHdr (encPair encFatTask (encList encFatFrame)))).comp hs
  have hGk :=
    (ComputableInPolyTime.fst (encPair encGraph encNat) (encPair encNat encBool)).comp hhdr
  have hda :=
    (ComputableInPolyTime.snd (encPair encGraph encNat) (encPair encNat encBool)).comp hhdr
  have hG := (ComputableInPolyTime.fst encGraph encNat).comp hGk
  have hk := (ComputableInPolyTime.snd encGraph encNat).comp hGk
  have hd := (ComputableInPolyTime.fst encNat encBool).comp hda
  have hauto := (ComputableInPolyTime.snd encNat encBool).comp hda
  -- Empty stack branch
  have hVlen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encNat).comp
      (computableInPolyTime_dedup_nat.comp (poly_graphVertices.comp hG)))
  have hk1 := ComputableInPolyTime.binary_add' hk (ComputableInPolyTime.const (encOut := encNat) 1)
  have hrestart := (ComputableInPolyTime.optionSome encFatState).comp
    (((hG.prod hk1).prod (hd.prod (ComputableInPolyTime.const (encOut := encBool) true))).prod
      ((computableInPolyTime_fatInitTask.comp ((hG.prod hk1).prod hd)).prod
        (ComputableInPolyTime.const (encOut := encList encFatFrame) [])))
  have hEmpAutoR : ComputableInPolyTime
      (fun u : (FatState × (FatElimData ⊕ List ℕ)) × List ℕ =>
        if u.1.1.1.1.2 < u.1.1.1.1.1.vertices.dedup.length then
          some (((u.1.1.1.1.1, u.1.1.1.1.2 + 1), (u.1.1.1.2.1, true)),
            (fatInitTask u.1.1.1.2.1 u.1.1.1.1.1 (u.1.1.1.1.2 + 1), []))
        else none) (encPair encQ (encList encNat)) encOpt :=
    ((ComputableInPolyTime.ite' (ComputableInPolyTime.binary_lt' hk hVlen)
      hrestart (ComputableInPolyTime.const (encOut := encOpt) none)).comp
      (ComputableInPolyTime.fst encQ (encList encNat))).of_enc_eq fun u =>
        congrArg encOpt (by dsimp only [Function.comp_apply]; simp only [decide_eq_true_eq])
  have hEmpAuto := (ComputableInPolyTime.sumElimWithInput
    (left := fun (_ : FatState × (FatElimData ⊕ List ℕ)) (_ : FatElimData) =>
      (none : Option FatState))
    (right := fun q (_ : List ℕ) =>
      if q.1.1.1.2 < q.1.1.1.1.vertices.dedup.length then
        some (((q.1.1.1.1, q.1.1.1.2 + 1), (q.1.1.2.1, true)),
          (fatInitTask q.1.1.2.1 q.1.1.1.1 (q.1.1.1.2 + 1), []))
      else none)
    hres (ComputableInPolyTime.const (encOut := encOpt) none) hEmpAutoR)
  have hbEmp := ComputableInPolyTime.ite' hauto hEmpAuto
    (ComputableInPolyTime.const (encOut := encOpt) none)
  -- Non-empty stack branch
  have htop := ComputableInPolyTime.listHeadDWithInput hstack
    (ComputableInPolyTime.const (encOut := encFatFrame) (Sum.inl ([], 0)))
  let encCF := encSum encFatCompF encFatBrF
  have hTopCompU : ComputableInPolyTime
      (fun u : ((FatState × (FatElimData ⊕ List ℕ)) × _) × _ =>
        fatStepRetComp u.1.1.1 u.1.1.2 u.2)
      (encPair (encPair encQ encCF) encFatCompF) encOpt :=
    (computableInPolyTime_fatStepRetComp.comp
      (((ComputableInPolyTime.fst encQ encCF).comp
        (ComputableInPolyTime.fst (encPair encQ encCF) encFatCompF)).prod
        (ComputableInPolyTime.snd (encPair encQ encCF) encFatCompF))).of_enc_eq fun _ => rfl
  have hTopBrU : ComputableInPolyTime
      (fun u : ((FatState × (FatElimData ⊕ List ℕ)) × _) × _ =>
        fatStepRetBr u.1.1.1 u.1.1.2 u.2)
      (encPair (encPair encQ encCF) encFatBrF) encOpt :=
    (computableInPolyTime_fatStepRetBr.comp
      (((ComputableInPolyTime.fst encQ encCF).comp
        (ComputableInPolyTime.fst (encPair encQ encCF) encFatBrF)).prod
        (ComputableInPolyTime.snd (encPair encQ encCF) encFatBrF))).of_enc_eq fun _ => rfl
  have hTopInr : ComputableInPolyTime
      (fun w : (FatState × (FatElimData ⊕ List ℕ)) × _ =>
        w.2.elim (fatStepRetComp w.1.1 w.1.2) (fatStepRetBr w.1.1 w.1.2))
      (encPair encQ encCF) encOpt :=
    ComputableInPolyTime.sumElimWithInput
      (left := fun w f => fatStepRetComp w.1.1 w.1.2 f)
      (right := fun w f => fatStepRetBr w.1.1 w.1.2 f)
      (ComputableInPolyTime.snd encQ encCF) hTopCompU hTopBrU
  have hbNonEmp := ComputableInPolyTime.sumElimWithInput
    (left := fun q wm => fatStepRetWait q.1 q.2 wm)
    (right := fun q f => f.elim (fatStepRetComp q.1 q.2) (fatStepRetBr q.1 q.2))
    htop computableInPolyTime_fatStepRetWait hTopInr
  exact (ComputableInPolyTime.ite'
    ((ComputableInPolyTime.listIsEmpty' encFatFrame).comp hstack) hbEmp hbNonEmp).of_enc_eq
    fun q => by
      dsimp only [fatStepReturn]
      by_cases hst : q.1.2.2.isEmpty = true
      · simp only [hst, ↓reduceIte, Function.comp_apply]
        by_cases ha : q.1.1.2.2 = true
        · simp only [ha, ↓reduceIte]; cases q.2 <;> rfl
        · simp only [ha, Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [hst, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
        cases q.1.2.2.headD (Sum.inl ([], 0)) with
        | inl _ => rfl
        | inr f => cases f <;> rfl

private theorem computableInPolyTime_fatStepInr :
    ComputableInPolyTime
      (fun w : FatState × (((ℕ × List ℕ) × (ℕ × List ℕ)) ⊕ (FatElimData ⊕ List ℕ)) =>
        w.2.elim (fatStepBranch w.1) (fatStepReturn w.1))
      (encPair encFatState (encSum encFatBr encFatRes)) (encOption encFatState) :=
  ComputableInPolyTime.sumElimSnd computableInPolyTime_fatStepBranch
    computableInPolyTime_fatStepReturn

/-- Polynomial-time single transition `fatStep`. -/
public theorem computableInPolyTime_fatStep :
    ComputableInPolyTime fatStep (encOption encFatState) (encOption encFatState) := by
  let encOpt := encOption encFatState
  have hsomeStep : ComputableInPolyTime (fun s : FatState => fatStep (some s))
      encFatState encOpt := by
    have htask := (ComputableInPolyTime.fst encFatTask (encList encFatFrame)).comp
      (ComputableInPolyTime.snd encFatHdr (encPair encFatTask (encList encFatFrame)))
    exact (ComputableInPolyTime.sumElimWithInput
      (left := fun s p => fatStepSolve s p)
      (right := fun s t => t.elim (fatStepBranch s) (fatStepReturn s))
      htask computableInPolyTime_fatStepSolve computableInPolyTime_fatStepInr).of_enc_eq
      fun s => by
        rcases s with ⟨hdr, task, st⟩
        dsimp only [fatStep, Function.comp_apply]
        cases task with
        | inl _ => rfl
        | inr t => cases t <;> rfl
  have hbody : ComputableInPolyTime (fun p : Option FatState × FatState => fatStep (some p.2))
      (encPair encOpt encFatState) encOpt :=
    (hsomeStep.comp (ComputableInPolyTime.snd encOpt encFatState)).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : Option FatState) (s : FatState) => fatStep (some s))
    ComputableInPolyTime.id'
    (ComputableInPolyTime.const (encOut := encOpt) none) hbody).of_enc_eq fun o => by
      cases o <;> rfl

/-- Polynomial-time output extraction for `dfsFindFatElim`. -/
public theorem computableInPolyTime_fatFinFind :
    ComputableInPolyTime fatFinFind (encOption encFatState) (encOption encFatElimData) := by
  let encOpt := encOption encFatState
  have hsome : ComputableInPolyTime (fun s : FatState => fatFinFind (some s))
      encFatState (encOption encFatElimData) := by
    have htask := (ComputableInPolyTime.fst encFatTask (encList encFatFrame)).comp
      (ComputableInPolyTime.snd encFatHdr (encPair encFatTask (encList encFatFrame)))
    have hgetL : ComputableInPolyTime
        (fun u : (FatState × (((ℕ × List ℕ) × (ℕ × List ℕ)) ⊕ (FatElimData ⊕ List ℕ))) ×
            (FatElimData ⊕ List ℕ) => u.2.getLeft?)
        (encPair (encPair encFatState (encSum encFatBr encFatRes)) encFatRes)
        (encOption encFatElimData) :=
      ComputableInPolyTime.sumGetLeft?
        (ComputableInPolyTime.snd (encPair encFatState (encSum encFatBr encFatRes)) encFatRes)
    have h1 : ComputableInPolyTime
        (fun w : FatState × (((ℕ × List ℕ) × (ℕ × List ℕ)) ⊕ (FatElimData ⊕ List ℕ)) =>
          w.2.elim (fun _ => none) Sum.getLeft?)
        (encPair encFatState (encSum encFatBr encFatRes)) (encOption encFatElimData) :=
      ComputableInPolyTime.sumElimWithInput
        (left := fun _ _ => (none : Option FatElimData))
        (right := fun _ r => r.getLeft?)
        (ComputableInPolyTime.snd encFatState (encSum encFatBr encFatRes))
        (ComputableInPolyTime.const (encOut := encOption encFatElimData) none) hgetL
    exact (ComputableInPolyTime.sumElimWithInput
      (left := fun _ _ => (none : Option FatElimData))
      (right := fun _ t => t.elim (fun _ => none) Sum.getLeft?)
      htask (ComputableInPolyTime.const (encOut := encOption encFatElimData) none) h1).of_enc_eq
      fun s => by
        rcases s with ⟨hdr, task, st⟩
        dsimp only [fatFinFind, Function.comp_apply]
        cases task with
        | inl _ => rfl
        | inr t => cases t with
          | inl _ => rfl
          | inr r => cases r <;> rfl
  have hbody : ComputableInPolyTime (fun p : Option FatState × FatState => fatFinFind (some p.2))
      (encPair encOpt encFatState) (encOption encFatElimData) :=
    (hsome.comp (ComputableInPolyTime.snd encOpt encFatState)).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : Option FatState) (s : FatState) => fatFinFind (some s))
    ComputableInPolyTime.id'
    (ComputableInPolyTime.const (encOut := encOption encFatElimData) none) hbody).of_enc_eq
    fun o => by cases o <;> rfl

/-- Polynomial-time output extraction for `findOptimalFatElim`. -/
public theorem computableInPolyTime_fatFinOpt :
    ComputableInPolyTime fatFinOpt (encOption encFatState) (encPair encNat encFatElimData) := by
  let encOpt := encOption encFatState
  have hsome : ComputableInPolyTime (fun s : FatState => fatFinOpt (some s))
      encFatState (encPair encNat encFatElimData) := by
    have hk : ComputableInPolyTime (fun s : FatState => s.1.1.2) encFatState encNat :=
      ((ComputableInPolyTime.snd encGraph encNat).comp
        ((ComputableInPolyTime.fst (encPair encGraph encNat) (encPair encNat encBool)).comp
          (ComputableInPolyTime.fst encFatHdr
            (encPair encFatTask (encList encFatFrame))))).of_enc_eq fun _ => rfl
    have hT := ComputableInPolyTime.optionGetDWithInput
      (computableInPolyTime_fatFinFind.comp (ComputableInPolyTime.optionSome encFatState))
      (ComputableInPolyTime.const (encOut := encFatElimData) [])
    exact (hk.prod hT).of_enc_eq fun s => congrArg (encPair encNat encFatElimData) (by
      rcases s with ⟨hdr, task, st⟩
      dsimp only [fatFinOpt, fatFinFind, Function.comp_apply]
      cases task with
      | inl _ => rfl
      | inr t => cases t with
        | inl _ => rfl
        | inr r => cases r <;> rfl)
  have hbody : ComputableInPolyTime (fun p : Option FatState × FatState => fatFinOpt (some p.2))
      (encPair encOpt encFatState) (encPair encNat encFatElimData) :=
    (hsome.comp (ComputableInPolyTime.snd encOpt encFatState)).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : Option FatState) (s : FatState) => fatFinOpt (some s))
    ComputableInPolyTime.id'
    (ComputableInPolyTime.const (encOut := encPair encNat encFatElimData) (0, [])) hbody).of_enc_eq
    fun o => by cases o <;> rfl

end Papers.arxiv_2208_12543
