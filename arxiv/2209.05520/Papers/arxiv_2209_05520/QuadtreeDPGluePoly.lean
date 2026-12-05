module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.QuadtreeDPPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup

/-!
# Polynomial-Time Computability of Single-Color Gluing (`glueColorStep`)

Certifies `ComputableInPolyTime` for `glueColorStep` (`QuadtreeDissection.lean`) for any fixed
crossing bound `rSide : ℕ`. Exploits the fact that `rSide` is a constant parameter so both the
shared-wall crossing count `a ≤ rSide` and each permutation `π ∈ permsOfLen a` are fixed
constants, keeping every helper proof small and fast.
-/

public section

namespace Papers.arxiv_2209_05520

open Turing.MultiTapeTM

private abbrev RawSeg := (Option (ℕ ⊕ ℕ) × Option (ℕ ⊕ ℕ)) × List (Option ℕ)

private abbrev encRawOpt : Option (ℕ ⊕ ℕ) ↪ List Bool := encOption (encSum encNat encNat)

private abbrev encRawSeg : RawSeg ↪ List Bool :=
  encPair (encPair encRawOpt encRawOpt) (encList encOptionNat)

/-- Encoding of a single-color DP state paired with its walk list. -/
abbrev encColorPair : (ColorState × List (List (Option ℕ))) ↪ List Bool :=
  encPair encColorState encWalks

private abbrev Tag1Q := List RawSeg × (RawSeg × ℕ)

private abbrev Tag2Q := (ℕ × List RawSeg) × (RawSeg × ℕ)

private abbrev PostQ := ((ℕ × Bool) × ℕ) × List GlueSeg

private abbrev TryPermP := ((ℕ × Bool) × ℕ) × (List RawSeg × List RawSeg)

private abbrev GlueStepP := ((ℕ × ℕ) × Bool) ×
  ((ColorState × List (List (Option ℕ))) × (ColorState × List (List (Option ℕ))))

private theorem computableInPolyTime_optInlList :
    ComputableInPolyTime
      (fun o : Option (ℕ ⊕ ℕ) => match o with | some (Sum.inl w) => [w] | _ => [])
      encRawOpt (encList encNat) := by
  have hsum : ComputableInPolyTime
      (fun s : ℕ ⊕ ℕ => match s with | Sum.inl w => [w] | Sum.inr _ => [])
      (encSum encNat encNat) (encList encNat) := by
    have hL : ComputableInPolyTime (fun w : ℕ => [w]) encNat (encList encNat) :=
      ComputableInPolyTime.cons' ComputableInPolyTime.id' (ComputableInPolyTime.const [])
    have hR : ComputableInPolyTime (fun _ : ℕ => ([] : List ℕ)) encNat (encList encNat) :=
      ComputableInPolyTime.const []
    exact computableInPolyTime_congr (ComputableInPolyTime.sumElim hL hR) fun s => by
      cases s <;> rfl
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : Option (ℕ ⊕ ℕ)) (s : ℕ ⊕ ℕ) =>
      match s with | Sum.inl w => [w] | Sum.inr _ => [])
    ComputableInPolyTime.id'
    (ComputableInPolyTime.const [])
    (computableInPolyTime_congr
      (hsum.comp (ComputableInPolyTime.snd encRawOpt (encSum encNat encNat))) fun _ => rfl)
  exact computableInPolyTime_congr helim fun o => by
    cases o with
    | none => rfl
    | some s => cases s <;> rfl

private theorem computableInPolyTime_extractWalls :
    ComputableInPolyTime
      (fun raw : List RawSeg =>
        raw.flatMap fun e =>
          (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
          (match e.1.2 with | some (Sum.inl w) => [w] | _ => []))
      (encList encRawSeg) (encList encNat) := by
  have he1 : ComputableInPolyTime (fun e : RawSeg => e.1.1) encRawSeg encRawOpt := by fun_prop
  have he2 : ComputableInPolyTime (fun e : RawSeg => e.1.2) encRawSeg encRawOpt := by fun_prop
  have hper := ComputableInPolyTime.listAppend'
    (computableInPolyTime_optInlList.comp he1)
    (computableInPolyTime_optInlList.comp he2)
  exact computableInPolyTime_congr
    ((ComputableInPolyTime.flatten encNat).comp (ComputableInPolyTime.map hper))
    fun raw => by rw [List.flatMap_def]; rfl

private theorem computableInPolyTime_optWallInc :
    ComputableInPolyTime
      (fun o : Option (ℕ ⊕ ℕ) => match o with | some (Sum.inl _) => (1 : ℕ) | _ => 0)
      encRawOpt encNat := by
  have hsum : ComputableInPolyTime
      (fun s : ℕ ⊕ ℕ => match s with | Sum.inl _ => (1 : ℕ) | Sum.inr _ => 0)
      (encSum encNat encNat) encNat :=
    computableInPolyTime_congr
      (ComputableInPolyTime.sumElim
        (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0))
      fun s => by cases s <;> rfl
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : Option (ℕ ⊕ ℕ)) (s : ℕ ⊕ ℕ) =>
      match s with | Sum.inl _ => (1 : ℕ) | Sum.inr _ => 0)
    ComputableInPolyTime.id'
    (ComputableInPolyTime.const 0)
    (computableInPolyTime_congr
      (hsum.comp (ComputableInPolyTime.snd encRawOpt (encSum encNat encNat))) fun _ => rfl)
  exact computableInPolyTime_congr helim fun o => by
    cases o with
    | none => rfl
    | some s => cases s <;> rfl

private theorem computableInPolyTime_mkGlueEnd :
    ComputableInPolyTime
      (fun p : (Option (ℕ ⊕ ℕ) × ℕ) × ℕ =>
        match p.1.1 with
        | some (Sum.inl _) => ((0, p.1.2) : GlueEnd)
        | some (Sum.inr pP) => (p.2, pP)
        | none => (0, 0))
      (encPair (encPair encRawOpt encNat) encNat) encGlueEnd := by
  let encP := encPair (encPair encRawOpt encNat) encNat
  have hL : ComputableInPolyTime
      (fun q : ((Option (ℕ ⊕ ℕ) × ℕ) × ℕ) × ℕ => ((0, q.1.1.2) : GlueEnd))
      (encPair encP encNat) encGlueEnd := by fun_prop
  have hR : ComputableInPolyTime
      (fun q : ((Option (ℕ ⊕ ℕ) × ℕ) × ℕ) × ℕ => ((q.1.2, q.2) : GlueEnd))
      (encPair encP encNat) encGlueEnd := by fun_prop
  have hsum : ComputableInPolyTime
      (fun q : ((Option (ℕ ⊕ ℕ) × ℕ) × ℕ) × (ℕ ⊕ ℕ) =>
        match q.2 with | Sum.inl _ => ((0, q.1.1.2) : GlueEnd) | Sum.inr pP => (q.1.2, pP))
      (encPair encP (encSum encNat encNat)) encGlueEnd :=
    computableInPolyTime_congr
      (ComputableInPolyTime.sumElimSnd
        (left := fun (p : (Option (ℕ ⊕ ℕ) × ℕ) × ℕ) (_ : ℕ) => ((0, p.1.2) : GlueEnd))
        (right := fun (p : (Option (ℕ ⊕ ℕ) × ℕ) × ℕ) (pP : ℕ) => (p.2, pP)) hL hR)
      fun q => by rcases q with ⟨q1, q2⟩; cases q2 <;> rfl
  have ho : ComputableInPolyTime (fun p : (Option (ℕ ⊕ ℕ) × ℕ) × ℕ => p.1.1)
      encP encRawOpt := by fun_prop
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : (Option (ℕ ⊕ ℕ) × ℕ) × ℕ) (s : ℕ ⊕ ℕ) =>
      match s with | Sum.inl _ => ((0, p.1.2) : GlueEnd) | Sum.inr pP => (p.2, pP))
    ho (ComputableInPolyTime.const (0, 0)) hsum
  exact computableInPolyTime_congr helim fun p => by
    cases p.1.1 with
    | none => rfl
    | some s => cases s <;> rfl

private theorem computableInPolyTime_idxOf_const (π : List ℕ) :
    ComputableInPolyTime (fun j : ℕ => π.idxOf j) encNat encNat := by
  induction π with
  | nil =>
    exact computableInPolyTime_congr (ComputableInPolyTime.const 0) fun _ => rfl
  | cons a as ih =>
    have ha : ComputableInPolyTime (fun _ : ℕ => a) encNat encNat := ComputableInPolyTime.const a
    have heq := ComputableInPolyTime.decide_eq' ha ComputableInPolyTime.id'
    have hsucc := ComputableInPolyTime.binary_add' ih (ComputableInPolyTime.const 1)
    refine computableInPolyTime_congr
      (heq.ite (ComputableInPolyTime.const 0) hsucc) fun j => ?_
    rw [List.idxOf_cons]
    by_cases h : a = j
    · subst h; simp
    · simp [h, beq_false_of_ne h]

private theorem computableInPolyTime_wPrevCount :
    ComputableInPolyTime
      (fun p : List RawSeg × ℕ =>
        ((p.1.take p.2).flatMap fun x =>
          (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
          (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length)
      (encPair (encList encRawSeg) encUnary) encNat := by
  have htake := ComputableInPolyTime.listTakeWithInput
    (ComputableInPolyTime.fst (encList encRawSeg) encUnary)
    (ComputableInPolyTime.snd (encList encRawSeg) encUnary)
  have hlen : ComputableInPolyTime
      (fun p : List RawSeg × ℕ =>
        ((p.1.take p.2).flatMap fun x =>
          (match x.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
          (match x.1.2 with | some (Sum.inl w) => [w] | _ => [])).length)
      (encPair (encList encRawSeg) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length encNat).comp (computableInPolyTime_extractWalls.comp htake))
  refine computableInPolyTime_congr hlen fun p => ?_
  have hlen_eq : ∀ L : List RawSeg,
      (L.flatMap fun x =>
        (match x.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
        (match x.1.2 with | some (Sum.inl w) => [w] | _ => [])).length =
      (L.flatMap fun x =>
        (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
        (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length := by
    intro L; induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, ih]
      congr 1; congr 1
      · cases x.1.1 with | none => rfl | some s => cases s <;> rfl
      · cases x.1.2 with | none => rfl | some s => cases s <;> rfl
  exact hlen_eq (p.1.take p.2)

private theorem computableInPolyTime_tagSide1 :
    ComputableInPolyTime
      (fun raw : List RawSeg =>
        raw.zipIdx.map fun pe =>
          let i := pe.2; let e := pe.1
          let wPrev := ((raw.take i).flatMap fun x =>
            (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
            (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
          let e1 : GlueEnd := match e.1.1 with
            | some (Sum.inl _) => (0, 0 + wPrev)
            | some (Sum.inr pP) => (1 + 0 + 2 * i, pP)
            | none => (0, 0)
          let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
          let e2 : GlueEnd := match e.1.2 with
            | some (Sum.inl _) => (0, 0 + wPrev + wInc)
            | some (Sum.inr pP) => (1 + 0 + 2 * i + 1, pP)
            | none => (0, 0)
          ((e1, e2), e.2))
      (encList encRawSeg) (encList encGlueSeg) := by
  let encQ := encPair (encList encRawSeg) (encPair encRawSeg encUnary)
  have hraw : ComputableInPolyTime (fun q : Tag1Q => q.1) encQ (encList encRawSeg) := by fun_prop
  have hiU : ComputableInPolyTime (fun q : Tag1Q => q.2.2) encQ encUnary := by fun_prop
  have hi : ComputableInPolyTime (fun q : Tag1Q => q.2.2) encQ encNat :=
    ComputableInPolyTime.unary_to_binary.comp hiU
  have he1o : ComputableInPolyTime (fun q : Tag1Q => q.2.1.1.1) encQ encRawOpt := by fun_prop
  have he2o : ComputableInPolyTime (fun q : Tag1Q => q.2.1.1.2) encQ encRawOpt := by fun_prop
  have hw : ComputableInPolyTime (fun q : Tag1Q => q.2.1.2) encQ (encList encOptionNat) := by
    fun_prop
  have hwPrev := computableInPolyTime_wPrevCount.comp (hraw.prod hiU)
  have hwInc := computableInPolyTime_optWallInc.comp he1o
  have ho1 := ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hi)
  have ho2 := ComputableInPolyTime.binary_add' ho1 (ComputableInPolyTime.const 1)
  have he1 := computableInPolyTime_mkGlueEnd.comp ((he1o.prod hwPrev).prod ho1)
  have he2 := computableInPolyTime_mkGlueEnd.comp
    ((he2o.prod (ComputableInPolyTime.binary_add' hwPrev hwInc)).prod ho2)
  have hstep : ComputableInPolyTime
      (fun q : Tag1Q =>
        let i := q.2.2; let e := q.2.1
        let wPrev := ((q.1.take i).flatMap fun x =>
          (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
          (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
        let e1 : GlueEnd := match e.1.1 with
          | some (Sum.inl _) => (0, 0 + wPrev)
          | some (Sum.inr pP) => (1 + 0 + 2 * i, pP)
          | none => (0, 0)
        let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
        let e2 : GlueEnd := match e.1.2 with
          | some (Sum.inl _) => (0, 0 + wPrev + wInc)
          | some (Sum.inr pP) => (1 + 0 + 2 * i + 1, pP)
          | none => (0, 0)
        ((e1, e2), e.2))
      encQ encGlueSeg :=
    computableInPolyTime_congr ((he1.prod he2).prod hw) fun q => by
      dsimp only [Function.comp_apply]
      refine congrArg₂ Prod.mk (congrArg₂ Prod.mk ?_ ?_) rfl
      · cases q.2.1.1.1 with | none => rfl | some s => cases s <;> simp
      · cases q.2.1.1.2 with | none => rfl | some s => cases s <;> simp
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.zipIdx encRawSeg) hstep

private theorem computableInPolyTime_tagSide2 (π : List ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List RawSeg =>
        let oOff2 := p.1; let raw2 := p.2
        raw2.zipIdx.map fun pe =>
          let i := pe.2; let e := pe.1
          let wPrev := ((raw2.take i).flatMap fun x =>
            (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
            (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
          let e1 : GlueEnd := match e.1.1 with
            | some (Sum.inl _) => (0, π.idxOf wPrev)
            | some (Sum.inr pP) => (1 + oOff2 + 2 * i, pP)
            | none => (0, 0)
          let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
          let e2 : GlueEnd := match e.1.2 with
            | some (Sum.inl _) => (0, π.idxOf (wPrev + wInc))
            | some (Sum.inr pP) => (1 + oOff2 + 2 * i + 1, pP)
            | none => (0, 0)
          ((e1, e2), e.2))
      (encPair encNat (encList encRawSeg)) (encList encGlueSeg) := by
  let encIn := encPair encNat (encList encRawSeg)
  let encQ := encPair encIn (encPair encRawSeg encUnary)
  have hoff : ComputableInPolyTime (fun q : Tag2Q => q.1.1) encQ encNat := by fun_prop
  have hraw : ComputableInPolyTime (fun q : Tag2Q => q.1.2) encQ (encList encRawSeg) := by fun_prop
  have hiU : ComputableInPolyTime (fun q : Tag2Q => q.2.2) encQ encUnary := by fun_prop
  have hi : ComputableInPolyTime (fun q : Tag2Q => q.2.2) encQ encNat :=
    ComputableInPolyTime.unary_to_binary.comp hiU
  have he1o : ComputableInPolyTime (fun q : Tag2Q => q.2.1.1.1) encQ encRawOpt := by fun_prop
  have he2o : ComputableInPolyTime (fun q : Tag2Q => q.2.1.1.2) encQ encRawOpt := by fun_prop
  have hw : ComputableInPolyTime (fun q : Tag2Q => q.2.1.2) encQ (encList encOptionNat) := by
    fun_prop
  have hwPrev := computableInPolyTime_wPrevCount.comp (hraw.prod hiU)
  have hwInc := computableInPolyTime_optWallInc.comp he1o
  have hinv1 := (computableInPolyTime_idxOf_const π).comp hwPrev
  have hinv2 := (computableInPolyTime_idxOf_const π).comp
    (ComputableInPolyTime.binary_add' hwPrev hwInc)
  have ho1 := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1) hoff)
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hi)
  have ho2 := ComputableInPolyTime.binary_add' ho1 (ComputableInPolyTime.const 1)
  have he1 := computableInPolyTime_mkGlueEnd.comp ((he1o.prod hinv1).prod ho1)
  have he2 := computableInPolyTime_mkGlueEnd.comp ((he2o.prod hinv2).prod ho2)
  have hstep : ComputableInPolyTime
      (fun q : Tag2Q =>
        let oOff2 := q.1.1; let raw2 := q.1.2; let i := q.2.2; let e := q.2.1
        let wPrev := ((raw2.take i).flatMap fun x =>
          (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
          (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
        let e1 : GlueEnd := match e.1.1 with
          | some (Sum.inl _) => (0, π.idxOf wPrev)
          | some (Sum.inr pP) => (1 + oOff2 + 2 * i, pP)
          | none => (0, 0)
        let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
        let e2 : GlueEnd := match e.1.2 with
          | some (Sum.inl _) => (0, π.idxOf (wPrev + wInc))
          | some (Sum.inr pP) => (1 + oOff2 + 2 * i + 1, pP)
          | none => (0, 0)
        ((e1, e2), e.2))
      encQ encGlueSeg :=
    computableInPolyTime_congr ((he1.prod he2).prod hw) fun _ => rfl
  exact ComputableInPolyTime.mapWithInput
    ((ComputableInPolyTime.zipIdx encRawSeg).comp
      (ComputableInPolyTime.snd encNat (encList encRawSeg)))
    hstep

private def postProcessLeft (rSide : ℕ) (cfg : (ℕ × Bool) × ℕ) (finalSegs : List GlueSeg) :
    List (ColorState × List (List (Option ℕ))) :=
  if !(finalSegs.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1)) then []
  else
    let sorted := sortPairSegs (finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2))
    let pairsP := sorted.map Prod.fst
    let walksP := sorted.map Prod.snd
    if validPairs cfg.1.1 rSide pairsP then
      [((((2, cfg.1.2), pairsP), cfg.2), walksP)]
    else []

private def postProcessRight (cfg : (ℕ × Bool) × ℕ) (w : List (Option ℕ)) :
    List (ColorState × List (List (Option ℕ))) :=
  if cfg.1.2 then [((((1, true), []), cfg.2), [w])] else []

private def postProcessBody (rSide : ℕ) (p : ((ℕ × Bool) × ℕ) × Option ContractState)
    (st : ContractState) : List (ColorState × List (List (Option ℕ))) :=
  match st with
  | Sum.inl finalSegs => postProcessLeft rSide p.1 finalSegs
  | Sum.inr w => postProcessRight p.1 w

private theorem computableInPolyTime_postProcess (rSide : ℕ) :
    ComputableInPolyTime
      (fun p : ((ℕ × Bool) × ℕ) × Option ContractState =>
        let m0 := p.1.1.1; let hdP := p.1.1.2; let dP := p.1.2
        match p.2 with
        | none => []
        | some (Sum.inr w) =>
          if hdP then [((((1, true), []), dP), [w])] else []
        | some (Sum.inl finalSegs) =>
          if !(finalSegs.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1)) then []
          else
            let sorted := sortPairSegs (finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2))
            let pairsP := sorted.map Prod.fst
            let walksP := sorted.map Prod.snd
            if validPairs m0 rSide pairsP then
              [((((2, hdP), pairsP), dP), walksP)]
            else [])
      (encPair (encPair (encPair encNat encBool) encNat) (encOption encContractState))
      (encList encColorPair) := by
  let encCfg := encPair (encPair encNat encBool) encNat
  let encIn := encPair encCfg (encOption encContractState)
  let encOut := encList encColorPair
  have hR : ComputableInPolyTime
      (fun q : ((ℕ × Bool) × ℕ) × List (Option ℕ) => postProcessRight q.1 q.2)
      (encPair encCfg (encList encOptionNat)) encOut := by
    let encQ := encPair encCfg (encList encOptionNat)
    have hhd : ComputableInPolyTime (fun q : ((ℕ × Bool) × ℕ) × List (Option ℕ) => q.1.1.2)
        encQ encBool := by fun_prop
    have hd : ComputableInPolyTime (fun q : ((ℕ × Bool) × ℕ) × List (Option ℕ) => q.1.2)
        encQ encNat := by fun_prop
    have hw : ComputableInPolyTime (fun q : ((ℕ × Bool) × ℕ) × List (Option ℕ) => q.2)
        encQ (encList encOptionNat) := by fun_prop
    have hst : ComputableInPolyTime
        (fun q : ((ℕ × Bool) × ℕ) × List (Option ℕ) =>
          ((((1, true), []), q.1.2) : ColorState))
        encQ encColorState :=
      (ComputableInPolyTime.const ((1, true), ([] : List (ℕ × ℕ)))).prod hd
    have hitem := hst.prod (ComputableInPolyTime.cons' hw (ComputableInPolyTime.const []))
    exact computableInPolyTime_congr
      (hhd.ite (ComputableInPolyTime.cons' hitem (ComputableInPolyTime.const []))
        (ComputableInPolyTime.const []))
      fun _ => rfl
  have hL : ComputableInPolyTime (fun q : PostQ => postProcessLeft rSide q.1 q.2)
      (encPair encCfg (encList encGlueSeg)) encOut := by
    let encQ := encPair encCfg (encList encGlueSeg)
    have hm : ComputableInPolyTime (fun q : PostQ => q.1.1.1) encQ encNat := by fun_prop
    have hhd : ComputableInPolyTime (fun q : PostQ => q.1.1.2) encQ encBool := by fun_prop
    have hd : ComputableInPolyTime (fun q : PostQ => q.1.2) encQ encNat := by fun_prop
    have hfs : ComputableInPolyTime (fun q : PostQ => q.2) encQ (encList encGlueSeg) := by fun_prop
    have hpos_seg : ComputableInPolyTime
        (fun r : PostQ × GlueSeg => decide (0 < r.2.1.1.1) && decide (0 < r.2.1.2.1))
        (encPair encQ encGlueSeg) encBool := by
      have ha : ComputableInPolyTime (fun r : PostQ × GlueSeg => r.2.1.1.1)
          (encPair encQ encGlueSeg) encNat := by fun_prop
      have hb : ComputableInPolyTime (fun r : PostQ × GlueSeg => r.2.1.2.1)
          (encPair encQ encGlueSeg) encNat := by fun_prop
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) ha)
        (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hb)
    have hall := ComputableInPolyTime.allWithInput
      (test := fun (_ : PostQ) (s : GlueSeg) => decide (0 < s.1.1.1) && decide (0 < s.1.2.1))
      hfs hpos_seg
    have hproj : ComputableInPolyTime
        (fun s : GlueSeg => ((s.1.1.2, s.1.2.2), s.2))
        encGlueSeg (encPair (encPair encNat encNat) (encList encOptionNat)) := by fun_prop
    have hsorted := computableInPolyTime_sortPairSegs.comp
      ((ComputableInPolyTime.map hproj).comp hfs)
    have hpairs := (ComputableInPolyTime.map
      (ComputableInPolyTime.fst (encPair encNat encNat) (encList encOptionNat))).comp hsorted
    have hwalks := (ComputableInPolyTime.map
      (ComputableInPolyTime.snd (encPair encNat encNat) (encList encOptionNat))).comp hsorted
    have hval := (computableInPolyTime_validPairs rSide).comp (hm.prod hpairs)
    have hst : ComputableInPolyTime
        (fun q : PostQ =>
          let sorted := sortPairSegs (q.2.map fun s => ((s.1.1.2, s.1.2.2), s.2))
          ((((2, q.1.1.2), sorted.map Prod.fst), q.1.2) : ColorState))
        encQ encColorState :=
      ((((ComputableInPolyTime.const 2).prod hhd).prod hpairs).prod hd)
    have hitem := hst.prod hwalks
    have hinner := hval.ite
      (ComputableInPolyTime.cons' hitem (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
    have hres := (ComputableInPolyTime.bool_not.comp hall).ite
      (ComputableInPolyTime.const []) hinner
    refine computableInPolyTime_congr hres fun q => ?_
    unfold postProcessLeft
    dsimp only [Function.comp_apply]
    have hall_eq : (q.2.all fun s => decide (0 < s.1.1.1) && decide (0 < s.1.2.1)) =
        (q.2.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1)) :=
      congrArg (fun f => q.2.all f) (funext fun s => by
        by_cases h1 : 0 < s.1.1.1 <;> by_cases h2 : 0 < s.1.2.1 <;> simp [h1, h2])
    simp only [hall_eq]
  have hsum : ComputableInPolyTime
      (fun q : (((ℕ × Bool) × ℕ) × Option ContractState) × ContractState =>
        postProcessBody rSide q.1 q.2)
      (encPair encIn encContractState) encOut :=
    computableInPolyTime_congr
      ((ComputableInPolyTime.sumElimSnd
        (left := postProcessLeft rSide) (right := postProcessRight) hL hR).comp
        (((ComputableInPolyTime.fst encCfg (encOption encContractState)).comp
          (ComputableInPolyTime.fst encIn encContractState)).prod
          (ComputableInPolyTime.snd encIn encContractState)))
      fun q => by rcases q with ⟨q1, q2⟩; cases q2 <;> rfl
  have helim := ComputableInPolyTime.optionElimWithInput (body := postProcessBody rSide)
    (ComputableInPolyTime.snd encCfg (encOption encContractState))
    (ComputableInPolyTime.const [])
    hsum
  exact computableInPolyTime_congr helim fun p => by
    cases p.2 with
    | none => rfl
    | some st => cases st <;> rfl

private theorem computableInPolyTime_tryPerm (rSide a : ℕ) (π : List ℕ) :
    ComputableInPolyTime
      (fun p : ((ℕ × Bool) × ℕ) × (List RawSeg × List RawSeg) =>
        let m0 := p.1.1.1; let hdP := p.1.1.2; let dP := p.1.2
        let raw1 := p.2.1; let raw2 := p.2.2
        let walls1 := raw1.flatMap fun e =>
          (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
          (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])
        let walls2 := raw2.flatMap fun e =>
          (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
          (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])
        let okWall := (List.range a).all fun k =>
          decide (walls1.getD k 0 = walls2.getD (π.getD k 0) 0)
        if !okWall then []
        else
          let segs1 := raw1.zipIdx.map fun pe =>
            let i := pe.2; let e := pe.1
            let wPrev := ((raw1.take i).flatMap fun x =>
              (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
              (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
            let e1 : GlueEnd := match e.1.1 with
              | some (Sum.inl _) => (0, 0 + wPrev)
              | some (Sum.inr pP) => (1 + 0 + 2 * i, pP)
              | none => (0, 0)
            let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
            let e2 : GlueEnd := match e.1.2 with
              | some (Sum.inl _) => (0, 0 + wPrev + wInc)
              | some (Sum.inr pP) => (1 + 0 + 2 * i + 1, pP)
              | none => (0, 0)
            ((e1, e2), e.2)
          let oOff2 := 2 * raw1.length
          let segs2 := raw2.zipIdx.map fun pe =>
            let i := pe.2; let e := pe.1
            let wPrev := ((raw2.take i).flatMap fun x =>
              (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
              (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
            let e1 : GlueEnd := match e.1.1 with
              | some (Sum.inl _) => (0, π.idxOf wPrev)
              | some (Sum.inr pP) => (1 + oOff2 + 2 * i, pP)
              | none => (0, 0)
            let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
            let e2 : GlueEnd := match e.1.2 with
              | some (Sum.inl _) => (0, π.idxOf (wPrev + wInc))
              | some (Sum.inr pP) => (1 + oOff2 + 2 * i + 1, pP)
              | none => (0, 0)
            ((e1, e2), e.2)
          match contractAll a (segs1 ++ segs2) with
          | none => []
          | some (Sum.inr w) => if hdP then [((((1, true), []), dP), [w])] else []
          | some (Sum.inl finalSegs) =>
            if !(finalSegs.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1)) then []
            else
              let sorted := sortPairSegs (finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2))
              let pairsP := sorted.map Prod.fst
              let walksP := sorted.map Prod.snd
              if validPairs m0 rSide pairsP then
                [((((2, hdP), pairsP), dP), walksP)]
              else [])
      (encPair (encPair (encPair encNat encBool) encNat)
        (encPair (encList encRawSeg) (encList encRawSeg)))
      (encList encColorPair) := by
  let encCfg := encPair (encPair encNat encBool) encNat
  let encIn := encPair encCfg (encPair (encList encRawSeg) (encList encRawSeg))
  have hcfg : ComputableInPolyTime (fun p : TryPermP => p.1) encIn encCfg := by fun_prop
  have hr1 : ComputableInPolyTime (fun p : TryPermP => p.2.1) encIn (encList encRawSeg) := by
    fun_prop
  have hr2 : ComputableInPolyTime (fun p : TryPermP => p.2.2) encIn (encList encRawSeg) := by
    fun_prop
  have hw1 := computableInPolyTime_extractWalls.comp hr1
  have hw2 := computableInPolyTime_extractWalls.comp hr2
  have hok : ComputableInPolyTime
      (fun p : TryPermP =>
        let walls1 := p.2.1.flatMap fun e =>
          (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
          (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])
        let walls2 := p.2.2.flatMap fun e =>
          (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
          (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])
        (List.range a).all fun k =>
          decide (walls1.getD k 0 = walls2.getD (π.getD k 0) 0))
      encIn encBool := by
    refine ComputableInPolyTime.allConst (List.range a) fun k _ => ?_
    have hg1 := ComputableInPolyTime.listGetDWithInput hw1 (ComputableInPolyTime.const k) 0
    have hg2 := ComputableInPolyTime.listGetDWithInput hw2
      (ComputableInPolyTime.const (π.getD k 0)) 0
    exact ComputableInPolyTime.decide_eq' hg1 hg2
  have hs1 := computableInPolyTime_tagSide1.comp hr1
  have hoOff2 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length encRawSeg).comp hr1))
  have hs2 := (computableInPolyTime_tagSide2 π).comp (hoOff2.prod hr2)
  have hct := (computableInPolyTime_contractAll_const a).comp
    (ComputableInPolyTime.listAppend' hs1 hs2)
  have hpost := (computableInPolyTime_postProcess rSide).comp (hcfg.prod hct)
  exact computableInPolyTime_congr
    ((ComputableInPolyTime.bool_not.comp hok).ite (ComputableInPolyTime.const []) hpost)
    fun _ => rfl

private abbrev glueRaw1 (p : GlueStepP) : List RawSeg :=
  (p.2.1.1.1.2.zip p.2.1.2).map fun e =>
    ((liftPortal1 p.1.1.1 p.1.2 e.1.1, liftPortal1 p.1.1.1 p.1.2 e.1.2), e.2)

private abbrev glueRaw2 (p : GlueStepP) : List RawSeg :=
  (p.2.2.1.1.2.zip p.2.2.2).map fun e =>
    ((liftPortal2 p.1.1.1 p.1.2 e.1.1, liftPortal2 p.1.1.1 p.1.2 e.1.2), e.2)

private def glueWallLen1 (p : GlueStepP) : ℕ :=
  ((glueRaw1 p).flatMap fun e =>
    (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
    (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])).length

private def glueRunForA (rSide a : ℕ) (p : GlueStepP) :
    List (ColorState × List (List (Option ℕ))) :=
  (permsOfLen a).flatMap fun π =>
    let raw1 := glueRaw1 p
    let raw2 := glueRaw2 p
    let walls1 := raw1.flatMap fun e =>
      (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
      (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])
    let walls2 := raw2.flatMap fun e =>
      (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
      (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])
    let okWall := (List.range a).all fun idx =>
      decide (walls1.getD idx 0 = walls2.getD (π.getD idx 0) 0)
    if !okWall then []
    else
      let segs1 := raw1.zipIdx.map fun pe =>
        let i := pe.2; let e := pe.1
        let wPrev := ((raw1.take i).flatMap fun x =>
          (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
          (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
        let e1 : GlueEnd := match e.1.1 with
          | some (Sum.inl _) => (0, 0 + wPrev)
          | some (Sum.inr pP) => (1 + 0 + 2 * i, pP)
          | none => (0, 0)
        let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
        let e2 : GlueEnd := match e.1.2 with
          | some (Sum.inl _) => (0, 0 + wPrev + wInc)
          | some (Sum.inr pP) => (1 + 0 + 2 * i + 1, pP)
          | none => (0, 0)
        ((e1, e2), e.2)
      let oOff2 := 2 * raw1.length
      let segs2 := raw2.zipIdx.map fun pe =>
        let i := pe.2; let e := pe.1
        let wPrev := ((raw2.take i).flatMap fun x =>
          (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
          (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
        let e1 : GlueEnd := match e.1.1 with
          | some (Sum.inl _) => (0, π.idxOf wPrev)
          | some (Sum.inr pP) => (1 + oOff2 + 2 * i, pP)
          | none => (0, 0)
        let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
        let e2 : GlueEnd := match e.1.2 with
          | some (Sum.inl _) => (0, π.idxOf (wPrev + wInc))
          | some (Sum.inr pP) => (1 + oOff2 + 2 * i + 1, pP)
          | none => (0, 0)
        ((e1, e2), e.2)
      let m0 := p.1.1.1; let hdP := p.2.1.1.1.1.2 || p.2.2.1.1.1.2
      let dP := p.2.1.1.2 + p.2.2.1.2
      match contractAll a (segs1 ++ segs2) with
      | none => []
      | some (Sum.inr w) => if hdP then [((((1, true), []), dP), [w])] else []
      | some (Sum.inl finalSegs) =>
        if !(finalSegs.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1)) then []
        else
          let sorted := sortPairSegs (finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2))
          let pairsP := sorted.map Prod.fst
          let walksP := sorted.map Prod.snd
          if validPairs m0 rSide pairsP then
            [((((2, hdP), pairsP), dP), walksP)]
          else []

private theorem glueBranch_congr {a : ℕ} (m0 rSide : ℕ) (hdP : Bool) (dP : ℕ)
    (ok1 ok2 : Bool) (es1 es2 : List GlueSeg) (hok : ok1 = ok2) (hes : es1 = es2) :
    (if !ok1 then ([] : List (ColorState × List (List (Option ℕ))))
      else match contractAll a es1 with
        | none => []
        | some (Sum.inr w) => if hdP then [((((1, true), []), dP), [w])] else []
        | some (Sum.inl finalSegs) =>
          if !(finalSegs.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1)) then []
          else
            let sorted := sortPairSegs (finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2))
            if validPairs m0 rSide (sorted.map Prod.fst) then
              [((((2, hdP), sorted.map Prod.fst), dP), sorted.map Prod.snd)]
            else []) =
    (match (if !ok2 then (none : Option (ColorState × List (List (Option ℕ))))
      else match contractAll a es2 with
        | none => none
        | some (Sum.inr w) => if hdP then some ((((1, true), []), dP), [w]) else none
        | some (Sum.inl finalSegs) =>
          if !(finalSegs.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1)) then none
          else
            let sorted := sortPairSegs (finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2))
            if validPairs m0 rSide (sorted.map Prod.fst) then
              some ((((2, hdP), sorted.map Prod.fst), dP), sorted.map Prod.snd)
            else none) with
      | none => []
      | some y => [y]) := by
  subst hok; subst hes
  cases ok1
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases contractAll a es1 with
    | none => rfl
    | some st =>
      cases st with
      | inr w => cases hdP <;> rfl
      | inl segs =>
        by_cases hpos : (segs.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1)) = true
        · simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases validPairs m0 rSide _ <;> rfl
        · have hpf : (segs.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1)) = false :=
            Bool.eq_false_iff.mpr hpos
          simp only [hpf, Bool.not_false, ↓reduceIte]

/-- Polynomial-time computability of single-color gluing `glueColorStep` for any fixed crossing
bound `rSide : ℕ`. -/
theorem computableInPolyTime_glueColorStep (rSide : ℕ) :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × Bool) ×
          ((ColorState × List (List (Option ℕ))) × (ColorState × List (List (Option ℕ))))) =>
        glueColorStep p.1.1.1 rSide p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encNat encNat) encBool) (encPair encColorPair encColorPair))
      (encList encColorPair) := by
  let encCfg := encPair (encPair encNat encNat) encBool
  let encIn := encPair encCfg (encPair encColorPair encColorPair)
  let encOut := encList encColorPair
  have hm0 : ComputableInPolyTime (fun p : GlueStepP => p.1.1.1) encIn encNat := by fun_prop
  have hmaxD : ComputableInPolyTime (fun p : GlueStepP => p.1.1.2) encIn encNat := by fun_prop
  have hiv : ComputableInPolyTime (fun p : GlueStepP => p.1.2) encIn encBool := by fun_prop
  have hm1 : ComputableInPolyTime (fun p : GlueStepP => p.2.1.1.1.1.1) encIn encNat := by fun_prop
  have hhd1 : ComputableInPolyTime (fun p : GlueStepP => p.2.1.1.1.1.2) encIn encBool := by fun_prop
  have hp1 : ComputableInPolyTime (fun p : GlueStepP => p.2.1.1.1.2)
      encIn (encList (encPair encNat encNat)) := by fun_prop
  have hd1 : ComputableInPolyTime (fun p : GlueStepP => p.2.1.1.2) encIn encNat := by fun_prop
  have hw1 : ComputableInPolyTime (fun p : GlueStepP => p.2.1.2) encIn encWalks := by fun_prop
  have hm2 : ComputableInPolyTime (fun p : GlueStepP => p.2.2.1.1.1.1) encIn encNat := by fun_prop
  have hhd2 : ComputableInPolyTime (fun p : GlueStepP => p.2.2.1.1.1.2) encIn encBool := by fun_prop
  have hp2 : ComputableInPolyTime (fun p : GlueStepP => p.2.2.1.1.2)
      encIn (encList (encPair encNat encNat)) := by fun_prop
  have hd2 : ComputableInPolyTime (fun p : GlueStepP => p.2.2.1.2) encIn encNat := by fun_prop
  have hw2 : ComputableInPolyTime (fun p : GlueStepP => p.2.2.2) encIn encWalks := by fun_prop
  have hdP := ComputableInPolyTime.binary_add' hd1 hd2
  have hhdP := ComputableInPolyTime.bool_or' hhd1 hhd2
  have hraw1 : ComputableInPolyTime
      (fun p : GlueStepP => (p.2.1.1.1.2.zip p.2.1.2).map fun e =>
        ((liftPortal1 p.1.1.1 p.1.2 e.1.1, liftPortal1 p.1.1.1 p.1.2 e.1.2), e.2))
      encIn (encList encRawSeg) := by
    let encE := encPair (encPair encNat encNat) (encList encOptionNat)
    let encQ := encPair encIn encE
    have hzip := (ComputableInPolyTime.zip (encPair encNat encNat) (encList encOptionNat)).comp
      (hp1.prod hw1)
    have hmi : ComputableInPolyTime
        (fun q : GlueStepP × ((ℕ × ℕ) × List (Option ℕ)) => (q.1.1.1.1, q.1.1.2))
        encQ (encPair encNat encBool) := by fun_prop
    have ha : ComputableInPolyTime
        (fun q : GlueStepP × ((ℕ × ℕ) × List (Option ℕ)) => q.2.1.1) encQ encNat := by fun_prop
    have hb : ComputableInPolyTime
        (fun q : GlueStepP × ((ℕ × ℕ) × List (Option ℕ)) => q.2.1.2) encQ encNat := by fun_prop
    have hc : ComputableInPolyTime
        (fun q : GlueStepP × ((ℕ × ℕ) × List (Option ℕ)) => q.2.2)
        encQ (encList encOptionNat) := by fun_prop
    have hl1 := computableInPolyTime_liftPortal1.comp (hmi.prod ha)
    have hl2 := computableInPolyTime_liftPortal1.comp (hmi.prod hb)
    exact ComputableInPolyTime.mapWithInput hzip ((hl1.prod hl2).prod hc)
  have hraw2 : ComputableInPolyTime
      (fun p : GlueStepP => (p.2.2.1.1.2.zip p.2.2.2).map fun e =>
        ((liftPortal2 p.1.1.1 p.1.2 e.1.1, liftPortal2 p.1.1.1 p.1.2 e.1.2), e.2))
      encIn (encList encRawSeg) := by
    let encE := encPair (encPair encNat encNat) (encList encOptionNat)
    let encQ := encPair encIn encE
    have hzip := (ComputableInPolyTime.zip (encPair encNat encNat) (encList encOptionNat)).comp
      (hp2.prod hw2)
    have hmi : ComputableInPolyTime
        (fun q : GlueStepP × ((ℕ × ℕ) × List (Option ℕ)) => (q.1.1.1.1, q.1.1.2))
        encQ (encPair encNat encBool) := by fun_prop
    have ha : ComputableInPolyTime
        (fun q : GlueStepP × ((ℕ × ℕ) × List (Option ℕ)) => q.2.1.1) encQ encNat := by fun_prop
    have hb : ComputableInPolyTime
        (fun q : GlueStepP × ((ℕ × ℕ) × List (Option ℕ)) => q.2.1.2) encQ encNat := by fun_prop
    have hc : ComputableInPolyTime
        (fun q : GlueStepP × ((ℕ × ℕ) × List (Option ℕ)) => q.2.2)
        encQ (encList encOptionNat) := by fun_prop
    have hl1 := computableInPolyTime_liftPortal2.comp (hmi.prod ha)
    have hl2 := computableInPolyTime_liftPortal2.comp (hmi.prod hb)
    exact ComputableInPolyTime.mapWithInput hzip ((hl1.prod hl2).prod hc)
  have hisSome :
      ComputableInPolyTime (fun o : Option (ℕ ⊕ ℕ) => o.isSome) encRawOpt encBool := by
    have hF : ComputableInPolyTime (fun _ : Option (ℕ ⊕ ℕ) => false) encRawOpt encBool :=
      ComputableInPolyTime.const false
    have hT : ComputableInPolyTime (fun _ : Option (ℕ ⊕ ℕ) × (ℕ ⊕ ℕ) => true)
        (encPair encRawOpt (encSum encNat encNat)) encBool :=
      ComputableInPolyTime.const true
    have helim := ComputableInPolyTime.optionElimWithInput
      (body := fun (_ : Option (ℕ ⊕ ℕ)) (_ : ℕ ⊕ ℕ) => true)
      ComputableInPolyTime.id' hF hT
    exact computableInPolyTime_congr helim fun o => by cases o <;> rfl
  have hbothSome : ComputableInPolyTime
      (fun e : RawSeg => e.1.1.isSome && e.1.2.isSome) encRawSeg encBool :=
    ComputableInPolyTime.bool_and'
      (hisSome.comp (by fun_prop : ComputableInPolyTime (fun e : RawSeg => e.1.1)
        encRawSeg encRawOpt))
      (hisSome.comp (by fun_prop : ComputableInPolyTime (fun e : RawSeg => e.1.2)
        encRawSeg encRawOpt))
  have hall1 : ComputableInPolyTime
      (fun p : GlueStepP =>
        ((p.2.1.1.1.2.zip p.2.1.2).map fun e =>
          ((liftPortal1 p.1.1.1 p.1.2 e.1.1, liftPortal1 p.1.1.1 p.1.2 e.1.2), e.2)).all
          fun e => e.1.1.isSome && e.1.2.isSome)
      encIn encBool :=
    ComputableInPolyTime.allWithInput
      (test := fun (_ : GlueStepP) (e : RawSeg) => e.1.1.isSome && e.1.2.isSome) hraw1
      (computableInPolyTime_congr
        (hbothSome.comp (ComputableInPolyTime.snd encIn encRawSeg)) fun _ => rfl)
  have hall2 : ComputableInPolyTime
      (fun p : GlueStepP =>
        ((p.2.2.1.1.2.zip p.2.2.2).map fun e =>
          ((liftPortal2 p.1.1.1 p.1.2 e.1.1, liftPortal2 p.1.1.1 p.1.2 e.1.2), e.2)).all
          fun e => e.1.1.isSome && e.1.2.isSome)
      encIn encBool :=
    ComputableInPolyTime.allWithInput
      (test := fun (_ : GlueStepP) (e : RawSeg) => e.1.1.isSome && e.1.2.isSome) hraw2
      (computableInPolyTime_congr
        (hbothSome.comp (ComputableInPolyTime.snd encIn encRawSeg)) fun _ => rfl)
  have ha1 : ComputableInPolyTime glueWallLen1 encIn encUnary :=
    computableInPolyTime_congr
      ((ComputableInPolyTime.length encNat).comp (computableInPolyTime_extractWalls.comp hraw1))
      fun _ => rfl
  have ha2 := (ComputableInPolyTime.length encNat).comp
    (computableInPolyTime_extractWalls.comp hraw2)
  have hperms_le : ∀ k : ℕ,
      ComputableInPolyTime
        (fun p : GlueStepP =>
          if glueWallLen1 p ≤ k then glueRunForA rSide (glueWallLen1 p) p else [])
        encIn encOut := by
    have hpack := ((hm0.prod hhdP).prod hdP).prod (hraw1.prod hraw2)
    have hfor_a : ∀ a : ℕ, ComputableInPolyTime (glueRunForA rSide a) encIn encOut := fun a =>
      ComputableInPolyTime.flatMapConst (permsOfLen a) fun π _ =>
        computableInPolyTime_congr ((computableInPolyTime_tryPerm rSide a π).comp hpack)
          fun _ => rfl
    intro k
    induction k with
    | zero =>
      have h0 := ComputableInPolyTime.decide_eq' ha1 (ComputableInPolyTime.const 0)
      refine computableInPolyTime_congr
        (h0.ite (hfor_a 0) (ComputableInPolyTime.const [])) fun p => ?_
      cases glueWallLen1 p <;> simp
    | succ k ih =>
      have hk := ComputableInPolyTime.decide_eq' ha1 (ComputableInPolyTime.const (k + 1))
      refine computableInPolyTime_congr (hk.ite (hfor_a (k + 1)) ih) fun p => ?_
      by_cases h : glueWallLen1 p = k + 1
      · simp [h]
      · have hiff : (glueWallLen1 p ≤ k + 1) ↔ (glueWallLen1 p ≤ k) := by omega
        simp [h, hiff]
  have hbadWall : ComputableInPolyTime
      (fun p : GlueStepP =>
        let walls1 := (((p.2.1.1.1.2.zip p.2.1.2).map fun e =>
          ((liftPortal1 p.1.1.1 p.1.2 e.1.1, liftPortal1 p.1.1.1 p.1.2 e.1.2), e.2)).flatMap
            fun e =>
            (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
            (match e.1.2 with | some (Sum.inl w) => [w] | _ => []))
        let walls2 := (((p.2.2.1.1.2.zip p.2.2.2).map fun e =>
          ((liftPortal2 p.1.1.1 p.1.2 e.1.1, liftPortal2 p.1.1.1 p.1.2 e.1.2), e.2)).flatMap
            fun e =>
            (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
            (match e.1.2 with | some (Sum.inl w) => [w] | _ => []))
        !decide (walls2.length = walls1.length) || decide (rSide < walls1.length))
      encIn encBool :=
    computableInPolyTime_congr
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' ha2 ha1))
        (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const rSide) ha1))
      fun _ => rfl
  have hbadLift : ComputableInPolyTime
      (fun p : GlueStepP =>
        !(((p.2.1.1.1.2.zip p.2.1.2).map fun e =>
          ((liftPortal1 p.1.1.1 p.1.2 e.1.1, liftPortal1 p.1.1.1 p.1.2 e.1.2), e.2)).all
          fun e => e.1.1.isSome && e.1.2.isSome) ||
        !(((p.2.2.1.1.2.zip p.2.2.2).map fun e =>
          ((liftPortal2 p.1.1.1 p.1.2 e.1.1, liftPortal2 p.1.1.1 p.1.2 e.1.2), e.2)).all
          fun e => e.1.1.isSome && e.1.2.isSome))
      encIn encBool :=
    computableInPolyTime_congr
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_not.comp hall1) (ComputableInPolyTime.bool_not.comp hall2))
      fun _ => rfl
  have hmain := hbadLift.ite (ComputableInPolyTime.const [])
    (hbadWall.ite (ComputableInPolyTime.const []) (hperms_le rSide))
  have hm1_0 := ComputableInPolyTime.decide_eq' hm1 (ComputableInPolyTime.const 0)
  have hm2_0 := ComputableInPolyTime.decide_eq' hm2 (ComputableInPolyTime.const 0)
  have hm1_1 := ComputableInPolyTime.decide_eq' hm1 (ComputableInPolyTime.const 1)
  have hm2_1 := ComputableInPolyTime.decide_eq' hm2 (ComputableInPolyTime.const 1)
  have hbr00 : ComputableInPolyTime
      (fun _ : GlueStepP =>
        ([((((0, false), []), 0), [])] : List (ColorState × List (List (Option ℕ)))))
      encIn encOut :=
    ComputableInPolyTime.const [((((0, false), []), 0), [])]
  have hbr10 : ComputableInPolyTime
      (fun p : GlueStepP =>
        if p.2.1.1.1.1.2 then [((((1, true), []), p.2.1.1.2), p.2.1.2)] else [])
      encIn encOut :=
    hhd1.ite
      (ComputableInPolyTime.cons'
        (((ComputableInPolyTime.const ((1, true), ([] : List (ℕ × ℕ)))).prod hd1).prod hw1)
        (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
  have hbr01 : ComputableInPolyTime
      (fun p : GlueStepP =>
        if p.2.2.1.1.1.2 then [((((1, true), []), p.2.2.1.2), p.2.2.2)] else [])
      encIn encOut :=
    hhd2.ite
      (ComputableInPolyTime.cons'
        (((ComputableInPolyTime.const ((1, true), ([] : List (ℕ × ℕ)))).prod hd2).prod hw2)
        (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
  have htop :=
    (ComputableInPolyTime.binary_lt' hmaxD hdP).ite (ComputableInPolyTime.const [])
      ((ComputableInPolyTime.bool_and' hm1_0 hm2_0).ite hbr00
        ((ComputableInPolyTime.bool_and' hm1_1 hm2_0).ite hbr10
          ((ComputableInPolyTime.bool_and' hm1_0 hm2_1).ite hbr01
            ((ComputableInPolyTime.bool_or' hm1_1 hm2_1).ite
              (ComputableInPolyTime.const []) hmain))))
  refine computableInPolyTime_congr htop fun p => ?_
  rw [glueColorStep_eq]; dsimp only [Function.comp_apply]
  by_cases hdem : p.1.1.2 < p.2.1.1.2 + p.2.2.1.2
  · simp only [hdem, decide_true, ↓reduceIte]
  simp only [hdem, decide_false, Bool.false_eq_true, ↓reduceIte]
  by_cases h00 : p.2.1.1.1.1.1 = 0 ∧ p.2.2.1.1.1.1 = 0
  · simp only [h00.1, h00.2, and_self, decide_true, Bool.and_self, ↓reduceIte]
  have h00b : (decide (p.2.1.1.1.1.1 = 0) && decide (p.2.2.1.1.1.1 = 0)) = false := by
    by_cases a : p.2.1.1.1.1.1 = 0
    · have b : p.2.2.1.1.1.1 ≠ 0 := fun hb => h00 ⟨a, hb⟩
      simp only [a, b, decide_true, decide_false, Bool.and_false]
    · simp only [a, decide_false, Bool.false_and]
  simp only [h00, h00b, Bool.false_eq_true, ↓reduceIte]
  by_cases h10 : p.2.1.1.1.1.1 = 1 ∧ p.2.2.1.1.1.1 = 0
  · simp only [h10.1, h10.2, and_self, decide_true, Bool.and_self, ↓reduceIte]
  have h10b : (decide (p.2.1.1.1.1.1 = 1) && decide (p.2.2.1.1.1.1 = 0)) = false := by
    by_cases a : p.2.1.1.1.1.1 = 1
    · have b : p.2.2.1.1.1.1 ≠ 0 := fun hb => h10 ⟨a, hb⟩
      simp only [a, b, decide_true, decide_false, Bool.and_false]
    · simp only [a, decide_false, Bool.false_and]
  simp only [h10, h10b, Bool.false_eq_true, ↓reduceIte]
  by_cases h01 : p.2.1.1.1.1.1 = 0 ∧ p.2.2.1.1.1.1 = 1
  · simp only [h01.1, h01.2, and_self, decide_true, Bool.and_self, ↓reduceIte]
  have h01b : (decide (p.2.1.1.1.1.1 = 0) && decide (p.2.2.1.1.1.1 = 1)) = false := by
    by_cases a : p.2.1.1.1.1.1 = 0
    · have b : p.2.2.1.1.1.1 ≠ 1 := fun hb => h01 ⟨a, hb⟩
      simp only [a, b, decide_true, decide_false, Bool.and_false]
    · simp only [a, decide_false, Bool.false_and]
  simp only [h01, h01b, Bool.false_eq_true, ↓reduceIte]
  by_cases h1x : p.2.1.1.1.1.1 = 1 ∨ p.2.2.1.1.1.1 = 1
  · have h1xb : (decide (p.2.1.1.1.1.1 = 1) || decide (p.2.2.1.1.1.1 = 1)) = true := by
      rcases h1x with h | h <;> simp only [h, decide_true, Bool.true_or, Bool.or_true]
    simp only [h1x, h1xb, ↓reduceIte]
  have h1xb : (decide (p.2.1.1.1.1.1 = 1) || decide (p.2.2.1.1.1.1 = 1)) = false := by
    have a : p.2.1.1.1.1.1 ≠ 1 := fun ha => h1x (Or.inl ha)
    have b : p.2.2.1.1.1.1 ≠ 1 := fun hb => h1x (Or.inr hb)
    simp only [a, b, decide_false, Bool.false_or]
  simp only [h1x, h1xb, Bool.false_eq_true, ↓reduceIte]
  set raw1 := (p.2.1.1.1.2.zip p.2.1.2).map fun e =>
    ((liftPortal1 p.1.1.1 p.1.2 e.1.1, liftPortal1 p.1.1.1 p.1.2 e.1.2), e.2)
  set raw2 := (p.2.2.1.1.2.zip p.2.2.2).map fun e =>
    ((liftPortal2 p.1.1.1 p.1.2 e.1.1, liftPortal2 p.1.1.1 p.1.2 e.1.2), e.2)
  by_cases hl1 : raw1.all (fun e => e.1.1.isSome && e.1.2.isSome) = true
  · by_cases hl2 : raw2.all (fun e => e.1.1.isSome && e.1.2.isSome) = true
    · simp only [hl1, hl2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      set walls1 := raw1.flatMap fun e =>
        (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
        (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])
      set walls2 := raw2.flatMap fun e =>
        (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
        (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])
      by_cases hbw : walls2.length ≠ walls1.length ∨ rSide < walls1.length
      · have hbwb :
            (!decide (walls2.length = walls1.length) || decide (rSide < walls1.length)) = true := by
          rcases hbw with h | h <;> simp [h]
        simp only [hbwb, ↓reduceIte]
        exact (ite_eq_left_of_eq_true _ _ (eq_true hbw)).symm
      · have hle : walls1.length ≤ rSide := by omega
        have hle_g : glueWallLen1 p ≤ rSide := hle
        have hbwb :
            (!decide (walls2.length = walls1.length) || decide (rSide < walls1.length)) =
              false := by
          have h1 : walls2.length = walls1.length := by omega
          have h2 : ¬ rSide < walls1.length := by omega
          simp [h1, h2]
        simp only [hbwb, hle_g, Bool.false_eq_true, ↓reduceIte]
        erw [ite_eq_right_of_eq_false _ _ (eq_false hbw)]
        have hwl1 : glueWallLen1 p = walls1.length := rfl
        rw [hwl1]
        unfold glueRunForA
        have htab : (permsTable rSide).getD walls1.length [] = permsOfLen walls1.length := by
          rw [permsTable_eq]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (by omega)]
          rfl
        erw [htab]
        have hfm : ∀ (l : List (List ℕ))
            (f : List ℕ → Option (ColorState × List (List (Option ℕ)))),
            l.flatMap (fun x => match f x with | none => [] | some y => [y]) = l.filterMap f := by
          intro l f; induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.flatMap_cons, List.filterMap_cons, ih]
            cases f x <;> simp
        rw [← hfm]
        refine List.flatMap_congr fun π _ =>
          glueBranch_congr p.1.1.1 rSide (p.2.1.1.1.1.2 || p.2.2.1.1.1.2)
            (p.2.1.1.2 + p.2.2.1.2) _ _ _ _ rfl rfl
    · have hl2f : raw2.all (fun e => e.1.1.isSome && e.1.2.isSome) = false :=
        Bool.eq_false_iff.mpr hl2
      simp only [hl1, hl2f, Bool.not_false, Bool.not_true, Bool.or_true, ↓reduceIte]
  · have hl1f : raw1.all (fun e => e.1.1.isSome && e.1.2.isSome) = false :=
      Bool.eq_false_iff.mpr hl1
    simp only [hl1f, Bool.not_false, Bool.true_or, ↓reduceIte]

end Papers.arxiv_2209_05520
