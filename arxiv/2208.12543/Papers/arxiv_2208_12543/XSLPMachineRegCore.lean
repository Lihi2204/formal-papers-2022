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

public import Papers.arxiv_2208_12543.XSLPMachineBlock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regularization AROSM Step Function & Space Certificate (`lem:regularization`, Core)

Defines the 11-mode lockstep universal-block regularization program `regStep` for any finite-state
`M : AROSM k State` and proves its parameterized space bound `regStep_inTimeAndSpace`, together
with `AROSimInv.step_branchTM_of_scfgSpace` (unconditional `scfgSpace` preservation across one
`Universal.step` of `M.branchTM`).
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Turing.MultiTapeTM.ComputableInSpace

public section

/-! ### Unconditional `scfgSpace` preservation across one `Universal.step` -/

theorem AROSimInv.step_branchTM_scfgSpace_eq {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (eS : State ↪ ℕ) {input : List Bool} {S : ℕ} {s : SCfg}
    {c : M.Config input} (hinv : AROSimInv M eS input S s c) (b : Bool) :
    let d := if b then M.desc1 eS else M.desc0 eS
    scfgSpace (Universal.step d (input.map eBit) s).1 = AROSM.cfgSpace ((M.branchTM b).step c) := by
  dsimp only
  set d := if b then M.desc1 eS else M.desc0 eS
  have hd_eq : d = Universal.desc eS eBit (M.branchTM b) := by cases b <;> rfl
  have hstep := toCfg_step (tm := (M.branchTM b).map eS eBit) (d := d) (s := s)
    (out := c.output.map eBit) hinv.wellShaped (fun q hq => by
      rw [hinv.toCfg_eq] at hq ⊢
      obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hq
      rw [Cfg.inputSymbol_map]
      have hw : (c.map eS eBit).workTapeSymbols = Option.map eBit ∘ c.workTapeSymbols := by
        funext i; rfl
      rw [hw, hd_eq]
      exact holds_desc_local eS eBit (M.branchTM b) q' c.inputSymbol c.workTapeSymbols)
  rw [hinv.toCfg_eq, MultiTapeTM.step_map] at hstep
  have hout_eq : c.output.map eBit ++ (Universal.step d (input.map eBit) s).2.toList =
      ((M.branchTM b).step c).output.map eBit := by
    have := congrArg Cfg.output hstep.1
    simpa [SCfg.toCfg] using this
  have htoCfg : (Universal.step d (input.map eBit) s).1.toCfg k (input.map eBit)
      (((M.branchTM b).step c).output.map eBit) = ((M.branchTM b).step c).map eS eBit := by
    rw [← hout_eq]; exact hstep.1
  exact scfgSpace_eq_of_toCfg M eS hstep.2.length_workTapes htoCfg

/-! ### Register layout and 11-mode lockstep regularization program -/

/-- Register payload of the regularization AROSM `M'`:
`((((mode, h), (curK, s)), ((aCnt, stkCnt), (altCnt, lastPol))), ((S_a, N_a), Alt_a))`. -/
abbrev RegPay :=
  (((ℕ × ℕ) × (ℕ × SCfg)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × ℕ)

/-- Register type of the regularization AROSM (`none` = boot state with empty encoding). -/
abbrev RegState := Option RegPay

/-- Binary encoding of `RegPay`. -/
@[expose] def encRegPay : RegPay ↪ List Bool :=
  encPair
    (encPair (encPair (encPair encNat encNat) (encPair encNat eCfg))
      (encPair (encPair encNat encNat) (encPair encNat encNat)))
    (encPair (encPair encNat encNat) encNat)

theorem encRegPay_eq :
    encRegPay = (
  encPair
    (encPair (encPair (encPair encNat encNat) (encPair encNat eCfg))
      (encPair (encPair encNat encNat) (encPair encNat encNat)))
    (encPair (encPair encNat encNat) encNat)
    ) := rfl

/-- Binary encoding of `RegState` (`encRegState none = []`). -/
@[expose] def encRegState : RegState ↪ List Bool := encOption encRegPay

theorem encRegState_eq :
    encRegState = (encOption encRegPay) := rfl

theorem encRegState_none : encRegState none = [] := rfl

/-- Smart constructor for non-boot `RegState`. -/
@[expose] def mkReg (m h curK : ℕ) (s : SCfg) (aCnt stkCnt altCnt lastPol S_a N_a Alt_a : ℕ) :
    RegState :=
  some ((((m, h), (curK, s)), ((aCnt, stkCnt), (altCnt, lastPol))), ((S_a, N_a), Alt_a))

theorem mkReg_eq (m h curK : ℕ) (s : SCfg) (aCnt stkCnt altCnt lastPol S_a N_a Alt_a : ℕ) :
    mkReg m h curK s aCnt stkCnt altCnt lastPol S_a N_a Alt_a = (
  some ((((m, h), (curK, s)), ((aCnt, stkCnt), (altCnt, lastPol))), ((S_a, N_a), Alt_a))
    ) := rfl

/-- Smart constructor for dummy-mode `RegState`. -/
@[expose] noncomputable def dummyReg {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (m h curK S_a N_a Alt_a : ℕ) : RegState :=
  mkReg m h curK (Universal.init (M.desc0 (canonicalStateEmb State))) 0 0 0 0 S_a N_a Alt_a

theorem dummyReg_eq {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (m h curK S_a N_a Alt_a : ℕ) :
    dummyReg M m h curK S_a N_a Alt_a = (
  mkReg m h curK (Universal.init (M.desc0 (canonicalStateEmb State))) 0 0 0 0 S_a N_a Alt_a
    ) := rfl

/-- Pure step function taking pre-fetched `(r, inputBit, fk, L)` where `fk = f (κ a)` and
`L = Nat.log2 |enc a| + 1`. -/
@[expose] noncomputable def regStepCore {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (d : ℕ) :
    RegState × Option Bool × ℕ × ℕ → AROSMCmd RegState
  | (none, _, fk, L) =>
    let eS := canonicalStateEmb State
    let S_a := fk + d * L
    let N_a := fk * L
    .det (some true)
      (mkReg 1 S_a (fk + 4) (Universal.init (M.desc0 eS)) 0 0 0 0 S_a N_a fk)
  | (some ((((mode, h), (curK, s)), ((aCnt, stkCnt), (altCnt, lastPol))), ((S_a, N_a), Alt_a)),
      bit, _, _) =>
    let eS := canonicalStateEmb State
    let s₀ := Universal.init (M.desc0 eS)
    let mk := fun m' h' k' s' a' st' al' lp' => mkReg m' h' k' s' a' st' al' lp' S_a N_a Alt_a
    let dum := fun m' h' k' => mkReg m' h' k' s₀ 0 0 0 0 S_a N_a Alt_a
    let sym := VirtualWord.Native.input s bit
    let r0 := stepWith (M.desc0 eS) s sym
    let r1 := stepWith (M.desc1 eS) s sym
    let p0 := r0.2.map VirtualWord.Native.outputBit
    let p1 := r1.2.map VirtualWord.Native.outputBit
    let stk0 := stkCnt + if p0.isSome then 1 else 0
    let stk1 := stkCnt + if p1.isSome then 1 else 0
    let okBounds := decide (scfgSpace s ≤ S_a) && decide (stkCnt ≤ N_a) &&
      decide (aCnt ≤ N_a) && decide (altCnt ≤ Alt_a)
    let pass :=
      if h = 0 then
        .univ none (mk 5 0 (curK - 1) s aCnt stkCnt altCnt lastPol)
          none (dum 10 0 (curK - 1))
      else
        .univ none (dum 8 (h - 1) curK)
          none (mk 4 (h - 1) curK s aCnt stkCnt altCnt lastPol)
    if mode = 1 then
      .det (some false) (mk 2 h curK s aCnt stkCnt altCnt lastPol)
    else if mode = 2 then
      if !okBounds then .halt 1
      else match s.state with
      | none => pass
      | some st =>
        match M.kindOfNat eS st with
        | .det => .det p0 (mk 2 h curK r0.1 aCnt stk0 altCnt lastPol)
        | .exist => pass
        | .univ =>
          let alt' := altCnt + if lastPol = 2 then 0 else 1
          if h = 0 ∨ alt' > Alt_a then .halt 1
          else .univ p0 (mk 2 (h - 1) curK r0.1 aCnt stk0 alt' 2)
            none (mk 3 (h - 1) curK s aCnt stkCnt altCnt lastPol)
    else if mode = 3 then
      let alt' := altCnt + if lastPol = 2 then 0 else 1
      .univ none (dum 10 (h + 1) (curK - 1))
        p1 (mk 2 h curK r1.1 aCnt stk1 alt' 2)
    else if mode = 4 then
      .univ none (mk 5 (h + 1) (curK - 1) s aCnt stkCnt altCnt lastPol)
        none (dum 8 h curK)
    else if mode = 5 then
      if !okBounds then .halt 1
      else if curK ≤ 1 then
        match s.state with
        | none => .halt (scfgFinalIndex s + 2)
        | some st =>
          match M.kindOfNat eS st with
          | .exist =>
            let alt' := altCnt + if lastPol = 1 then 0 else 1
            if aCnt + 1 > N_a ∨ alt' > Alt_a then .halt 1
            else .exist p0 (mk 6 h 1 r0.1 (aCnt + 1) stk0 alt' 1)
              p1 (mk 6 h 1 r1.1 (aCnt + 1) stk1 alt' 1)
          | .det | .univ => .halt 1
      else
        match s.state with
        | none => .exist none (mk 2 h curK s aCnt stkCnt altCnt lastPol)
            none (mk 2 h curK s aCnt stkCnt altCnt lastPol)
        | some st =>
          match M.kindOfNat eS st with
          | .exist =>
            let alt' := altCnt + if lastPol = 1 then 0 else 1
            if aCnt + 1 > N_a ∨ alt' > Alt_a then .halt 1
            else .exist p0 (mk 7 h curK r0.1 (aCnt + 1) stk0 alt' 1)
              p1 (mk 7 h curK r1.1 (aCnt + 1) stk1 alt' 1)
          | .det | .univ => .halt 1
    else if mode = 6 then
      if !okBounds then .halt 1
      else match s.state with
      | none => .halt (scfgFinalIndex s + 2)
      | some st =>
        match M.kindOfNat eS st with
        | .det => .det p0 (mk 6 h 1 r0.1 aCnt stk0 altCnt lastPol)
        | .exist =>
          let alt' := altCnt + if lastPol = 1 then 0 else 1
          if aCnt + 1 > N_a ∨ alt' > Alt_a then .halt 1
          else .exist p0 (mk 6 h 1 r0.1 (aCnt + 1) stk0 alt' 1)
            p1 (mk 6 h 1 r1.1 (aCnt + 1) stk1 alt' 1)
        | .univ => .halt 1
    else if mode = 7 then
      if !okBounds then .halt 1
      else match s.state with
      | none => .det none (mk 2 h curK s aCnt stkCnt altCnt lastPol)
      | some st =>
        match M.kindOfNat eS st with
        | .det => .det p0 (mk 7 h curK r0.1 aCnt stk0 altCnt lastPol)
        | .exist =>
          let alt' := altCnt + if lastPol = 1 then 0 else 1
          if aCnt + 1 > N_a ∨ alt' > Alt_a then .halt 1
          else .exist p0 (mk 7 h curK r0.1 (aCnt + 1) stk0 alt' 1)
            p1 (mk 7 h curK r1.1 (aCnt + 1) stk1 alt' 1)
        | .univ => .det none (mk 2 h curK s aCnt stkCnt altCnt lastPol)
    else if mode = 8 then
      if h = 0 then .univ none (dum 10 0 (curK - 1)) none (dum 10 0 (curK - 1))
      else .univ none (dum 8 (h - 1) curK) none (dum 9 (h - 1) curK)
    else if mode = 9 then
      .univ none (dum 10 (h + 1) (curK - 1)) none (dum 8 h curK)
    else if mode = 10 then
      if curK ≤ 1 then .halt 0
      else .exist none (dum 8 h curK) none (dum 8 h curK)
    else .halt 1

theorem regStepCore_none {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (d : ℕ) (bit : Option Bool) (fk L : ℕ) :
    regStepCore M d (none, bit, fk, L) =
      (let eS := canonicalStateEmb State
       let S_a := fk + d * L; let N_a := fk * L
       .det (some true)
         (mkReg 1 S_a (fk + 4) (Universal.init (M.desc0 eS)) 0 0 0 0 S_a N_a fk)) := rfl

theorem regStepCore_some {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (d : ℕ) (mode h curK : ℕ) (s : SCfg)
    (aCnt stkCnt altCnt lastPol S_a N_a Alt_a : ℕ) (bit : Option Bool) (fk L : ℕ) :
    regStepCore M d (some ((((mode, h), (curK, s)), ((aCnt, stkCnt), (altCnt, lastPol))),
        ((S_a, N_a), Alt_a)), bit, fk, L) =
      (let eS := canonicalStateEmb State
       let s₀ := Universal.init (M.desc0 eS)
       let mk := fun m' h' k' s' a' st' al' lp' =>
         mkReg m' h' k' s' a' st' al' lp' S_a N_a Alt_a
       let dum := fun m' h' k' => mkReg m' h' k' s₀ 0 0 0 0 S_a N_a Alt_a
       let sym := VirtualWord.Native.input s bit
       let r0 := stepWith (M.desc0 eS) s sym
       let r1 := stepWith (M.desc1 eS) s sym
       let p0 := r0.2.map VirtualWord.Native.outputBit
       let p1 := r1.2.map VirtualWord.Native.outputBit
       let stk0 := stkCnt + if p0.isSome then 1 else 0
       let stk1 := stkCnt + if p1.isSome then 1 else 0
       let okBounds := decide (scfgSpace s ≤ S_a) && decide (stkCnt ≤ N_a) &&
         decide (aCnt ≤ N_a) && decide (altCnt ≤ Alt_a)
       let pass : AROSMCmd RegState :=
         if h = 0 then
           .univ none (mk 5 0 (curK - 1) s aCnt stkCnt altCnt lastPol)
             none (dum 10 0 (curK - 1))
         else
           .univ none (dum 8 (h - 1) curK)
             none (mk 4 (h - 1) curK s aCnt stkCnt altCnt lastPol)
       if mode = 1 then .det (some false) (mk 2 h curK s aCnt stkCnt altCnt lastPol)
       else if mode = 2 then
         if !okBounds then .halt 1
         else match s.state with
         | none => pass
         | some st =>
           match M.kindOfNat eS st with
           | .det => .det p0 (mk 2 h curK r0.1 aCnt stk0 altCnt lastPol)
           | .exist => pass
           | .univ =>
             let alt' := altCnt + if lastPol = 2 then 0 else 1
             if h = 0 ∨ alt' > Alt_a then .halt 1
             else .univ p0 (mk 2 (h - 1) curK r0.1 aCnt stk0 alt' 2)
               none (mk 3 (h - 1) curK s aCnt stkCnt altCnt lastPol)
       else if mode = 3 then
         let alt' := altCnt + if lastPol = 2 then 0 else 1
         .univ none (dum 10 (h + 1) (curK - 1)) p1 (mk 2 h curK r1.1 aCnt stk1 alt' 2)
       else if mode = 4 then
         .univ none (mk 5 (h + 1) (curK - 1) s aCnt stkCnt altCnt lastPol) none (dum 8 h curK)
       else if mode = 5 then
         if !okBounds then .halt 1
         else if curK ≤ 1 then
           match s.state with
           | none => .halt (scfgFinalIndex s + 2)
           | some st =>
             match M.kindOfNat eS st with
             | .exist =>
               let alt' := altCnt + if lastPol = 1 then 0 else 1
               if aCnt + 1 > N_a ∨ alt' > Alt_a then .halt 1
               else .exist p0 (mk 6 h 1 r0.1 (aCnt + 1) stk0 alt' 1)
                 p1 (mk 6 h 1 r1.1 (aCnt + 1) stk1 alt' 1)
             | .det | .univ => .halt 1
         else
           match s.state with
           | none => .exist none (mk 2 h curK s aCnt stkCnt altCnt lastPol)
               none (mk 2 h curK s aCnt stkCnt altCnt lastPol)
           | some st =>
             match M.kindOfNat eS st with
             | .exist =>
               let alt' := altCnt + if lastPol = 1 then 0 else 1
               if aCnt + 1 > N_a ∨ alt' > Alt_a then .halt 1
               else .exist p0 (mk 7 h curK r0.1 (aCnt + 1) stk0 alt' 1)
                 p1 (mk 7 h curK r1.1 (aCnt + 1) stk1 alt' 1)
             | .det | .univ => .halt 1
       else if mode = 6 then
         if !okBounds then .halt 1
         else match s.state with
         | none => .halt (scfgFinalIndex s + 2)
         | some st =>
           match M.kindOfNat eS st with
           | .det => .det p0 (mk 6 h 1 r0.1 aCnt stk0 altCnt lastPol)
           | .exist =>
             let alt' := altCnt + if lastPol = 1 then 0 else 1
             if aCnt + 1 > N_a ∨ alt' > Alt_a then .halt 1
             else .exist p0 (mk 6 h 1 r0.1 (aCnt + 1) stk0 alt' 1)
               p1 (mk 6 h 1 r1.1 (aCnt + 1) stk1 alt' 1)
           | .univ => .halt 1
       else if mode = 7 then
         if !okBounds then .halt 1
         else match s.state with
         | none => .det none (mk 2 h curK s aCnt stkCnt altCnt lastPol)
         | some st =>
           match M.kindOfNat eS st with
           | .det => .det p0 (mk 7 h curK r0.1 aCnt stk0 altCnt lastPol)
           | .exist =>
             let alt' := altCnt + if lastPol = 1 then 0 else 1
             if aCnt + 1 > N_a ∨ alt' > Alt_a then .halt 1
             else .exist p0 (mk 7 h curK r0.1 (aCnt + 1) stk0 alt' 1)
               p1 (mk 7 h curK r1.1 (aCnt + 1) stk1 alt' 1)
           | .univ => .det none (mk 2 h curK s aCnt stkCnt altCnt lastPol)
       else if mode = 8 then
         if h = 0 then .univ none (dum 10 0 (curK - 1)) none (dum 10 0 (curK - 1))
         else .univ none (dum 8 (h - 1) curK) none (dum 9 (h - 1) curK)
       else if mode = 9 then
         .univ none (dum 10 (h + 1) (curK - 1)) none (dum 8 h curK)
       else if mode = 10 then
         if curK ≤ 1 then .halt 0 else .exist none (dum 8 h curK) none (dum 8 h curK)
       else .halt 1) := rfl

/-- Full regularization AROSM register step function on `(r, a)`. -/
@[expose] noncomputable def regStep {k : ℕ} {State α : Type} [Fintype State]
    (M : AROSM k State) (enc : α ↪ List Bool) (κ : α → ℕ) (f : ℕ → ℕ) (d : ℕ)
    (p : RegState × α) : AROSMCmd RegState :=
  let bit := match p.1 with
    | none => none
    | some pay => (enc p.2)[pay.1.1.2.2.inputPos - 1]?
  regStepCore M d (p.1, bit, f (κ p.2), Nat.log2 (enc p.2).length + 1)

theorem regStep_eq {k : ℕ} {State α : Type} [Fintype State] (M : AROSM k State)
    (enc : α ↪ List Bool) (κ : α → ℕ) (f : ℕ → ℕ) (d : ℕ) (p : RegState × α) :
    regStep M enc κ f d p = (
  let bit := match p.1 with
    | none => none
    | some pay => (enc p.2)[pay.1.1.2.2.inputPos - 1]?
  regStepCore M d (p.1, bit, f (κ p.2), Nat.log2 (enc p.2).length + 1)
    ) := rfl

end

/-! ### `ComputableInTimeAndSpace` certificate for `regStep` -/

private theorem regStepCore_inSpace {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (d : ℕ) :
    ComputableInSpace (regStepCore M d)
      (encPair encRegState (encPair (encOption encBool) (encPair encNat encNat)))
      (encAROSMCmd encRegState)
      (fun q => (encPair encRegState
        (encPair (encOption encBool) (encPair encNat encNat)) q).length) := by
  let eS := canonicalStateEmb State
  let s₀ := Universal.init (M.desc0 eS)
  let encQ := encPair encRegState (encPair (encOption encBool) (encPair encNat encNat))
  let hq_r := fst encRegState (encPair (encOption encBool) (encPair encNat encNat))
  let hq_rest := snd encRegState (encPair (encOption encBool) (encPair encNat encNat))
  let hq_bit := fst' hq_rest
  let hq_fk := fst' (snd' hq_rest)
  let hq_L := snd' (snd' hq_rest)
  let defPay : RegPay := ((((0, 0), (0, s₀)), ((0, 0), (0, 0))), ((0, 0), 0))
  let hisSome := budget_optionIsSome hq_r
  let hpay := budget_optionGetD defPay hq_r
  let hleft := fst' hpay
  let hbounds := snd' hpay
  let hSA := fst' (fst' hbounds)
  let hNA := snd' (fst' hbounds)
  let hAltA := snd' hbounds
  let htop := fst' hleft
  let hcnts := snd' hleft
  let hmode := fst' (fst' htop)
  let hh := snd' (fst' htop)
  let hcurK := fst' (snd' htop)
  let hs := snd' (snd' htop)
  let haCnt := fst' (fst' hcnts)
  let hstkCnt := snd' (fst' hcnts)
  let haltCnt := fst' (snd' hcnts)
  let hlastPol := snd' (snd' hcnts)
  let cN (n : ℕ) :=
    budget_const (encIn := encQ) (encB := encNat) (Bs := fun q => (encQ q).length) n
  let cOpt (o : Option Bool) := budget_const (encIn := encQ) (encB := encOption encBool)
    (Bs := fun q => (encQ q).length) o
  let mkB {fm fh fk' fs fa fst fal flp : _}
      (m' : ComputableInSpace fm encQ encNat (fun q => (encQ q).length))
      (h' : ComputableInSpace fh encQ encNat (fun q => (encQ q).length))
      (k' : ComputableInSpace fk' encQ encNat (fun q => (encQ q).length))
      (s' : ComputableInSpace fs encQ eCfg (fun q => (encQ q).length))
      (a' : ComputableInSpace fa encQ encNat (fun q => (encQ q).length))
      (st' : ComputableInSpace fst encQ encNat (fun q => (encQ q).length))
      (al' : ComputableInSpace fal encQ encNat (fun q => (encQ q).length))
      (lp' : ComputableInSpace flp encQ encNat (fun q => (encQ q).length)) :=
    budget_optionSome (budget_prod
      (budget_prod (budget_prod (budget_prod m' h') (budget_prod k' s'))
        (budget_prod (budget_prod a' st') (budget_prod al' lp')))
      hbounds)
  let cS0 := budget_const (encIn := encQ) (encB := eCfg) (Bs := fun q => (encQ q).length) s₀
  let cB (b : Bool) :=
    budget_const (encIn := encQ) (encB := encBool) (Bs := fun q => (encQ q).length) b
  let dumB {fm fh fk' : _}
      (m' : ComputableInSpace fm encQ encNat (fun q => (encQ q).length))
      (h' : ComputableInSpace fh encQ encNat (fun q => (encQ q).length))
      (k' : ComputableInSpace fk' encQ encNat (fun q => (encQ q).length)) :=
    mkB m' h' k' cS0 (cN 0) (cN 0) (cN 0) (cN 0)
  -- Boot command (`r = none`)
  let hSboot := budget_natAdd hq_fk (budget_natMul (cN d) hq_L)
  let hNboot := budget_natMul hq_fk hq_L
  let hKboot := budget_natAdd hq_fk (cN 4)
  let hbootReg := budget_optionSome (budget_prod
    (budget_prod (budget_prod (budget_prod (cN 1) hSboot)
      (budget_prod hKboot cS0))
      (budget_prod (budget_prod (cN 0) (cN 0)) (budget_prod (cN 0) (cN 0))))
    (budget_prod (budget_prod hSboot hNboot) hq_fk))
  let hboot := budget_cmdDet (encR := encRegState) (cOpt (some true)) hbootReg
  -- Universal step components
  obtain ⟨-, hn0, he0, -, -⟩ := VirtualWord.Native.components_inSpace (M.desc0 eS)
  obtain ⟨-, hn1, he1, -, -⟩ := VirtualWord.Native.components_inSpace (M.desc1 eS)
  have hheadOpt : ComputableInSpace (fun l : List Bool => l.head?) encBits (encOption encBool)
      (fun l => l.length) := by
    have hempty : ComputableInSpace (fun l : List Bool => l.isEmpty) encBits encBool
        (fun l => l.length) :=
      of_inO (ComputableInDegree.isEmpty (enc₁ := encBool) (enc := encBits)).inO_one
    have hhd : ComputableInSpace (fun l : List Bool => l.headD false) encBits encBool
        (fun l => l.length) :=
      of_inO (.of_linear (ListEncoding.headD false))
    exact (budget_ite hempty (budget_const none) (budget_optionSome hhd)).of_enc_eq fun l => by
      cases l <;> rfl
  let hsb := budget_prod hs hq_bit
  let hs0 := budget_comp_linear hn0 hsb
  let hs1 := budget_comp_linear hn1 hsb
  let hp0 := budget_comp_linear hheadOpt (budget_comp_linear he0 hsb)
  let hp1 := budget_comp_linear hheadOpt (budget_comp_linear he1 hsb)
  let hstk0 := budget_natAdd hstkCnt (budget_ite (budget_optionIsSome hp0) (cN 1) (cN 0))
  let hstk1 := budget_natAdd hstkCnt (budget_ite (budget_optionIsSome hp1) (cN 1) (cN 0))
  let hst := eCfg_state_budget hs
  let hstSome := budget_optionIsSome hst
  let hstVal := budget_optionGetD 0 hst
  let hkind := budget_comp_linear M.kindCode_inSpace hstVal
  let hfinIdx := budget_natAdd (budget_comp_linear computableInSpace_scfgFinalIndex hs) (cN 2)
  let hsp := budget_comp_linear computableInSpace_scfgSpace hs
  let hband {fx fy : _}
      (x : ComputableInSpace fx encQ encBool (fun q => (encQ q).length))
      (y : ComputableInSpace fy encQ encBool (fun q => (encQ q).length)) :=
    budget_ite x y (cB false)
  let hbor {fx fy : _}
      (x : ComputableInSpace fx encQ encBool (fun q => (encQ q).length))
      (y : ComputableInSpace fy encQ encBool (fun q => (encQ q).length)) :=
    budget_ite x (cB true) y
  let hokBounds := hband (hband (hband (budget_natLe hsp hSA) (budget_natLe hstkCnt hNA))
    (budget_natLe haCnt hNA)) (budget_natLe haltCnt hAltA)
  let hHalt0 := budget_cmdHalt (encR := encRegState) (cN 0)
  let hHalt1 := budget_cmdHalt (encR := encRegState) (cN 1)
  let hHaltFin := budget_cmdHalt (encR := encRegState) hfinIdx
  let hh0 := budget_natIsZero hh
  let hhSub := budget_natPred hh
  let hhAdd := budget_natSucc hh
  let hkSub := budget_natPred hcurK
  let hkLe1 := budget_natLe hcurK (cN 1)
  let haSucc := budget_natSucc haCnt
  let haltU := budget_natAdd haltCnt (budget_ite (budget_natEq hlastPol (cN 2)) (cN 0) (cN 1))
  let haltE := budget_natAdd haltCnt (budget_ite (budget_natEq hlastPol (cN 1)) (cN 0) (cN 1))
  let hpass := budget_ite hh0
    (budget_cmdUniv (encR := encRegState) (cOpt none)
      (mkB (cN 5) (cN 0) hkSub hs haCnt hstkCnt haltCnt hlastPol)
      (cOpt none) (dumB (cN 10) (cN 0) hkSub))
    (budget_cmdUniv (encR := encRegState) (cOpt none)
      (dumB (cN 8) hhSub hcurK)
      (cOpt none) (mkB (cN 4) hhSub hcurK hs haCnt hstkCnt haltCnt hlastPol))
  let hM1 := budget_cmdDet (encR := encRegState) (cOpt (some false))
    (mkB (cN 2) hh hcurK hs haCnt hstkCnt haltCnt hlastPol)
  let hM2Det := budget_cmdDet (encR := encRegState) hp0
    (mkB (cN 2) hh hcurK hs0 haCnt hstk0 haltCnt hlastPol)
  let hM2Univ := budget_ite (hbor hh0 (budget_natLt hAltA haltU)) hHalt1
    (budget_cmdUniv (encR := encRegState) hp0
      (mkB (cN 2) hhSub hcurK hs0 haCnt hstk0 haltU (cN 2))
      (cOpt none) (mkB (cN 3) hhSub hcurK hs haCnt hstkCnt haltCnt hlastPol))
  let hM2Body := budget_ite hstSome
    (budget_ite (budget_natEq hkind (cN 0)) hM2Det
      (budget_ite (budget_natEq hkind (cN 1)) hpass hM2Univ))
    hpass
  let hM2 := budget_ite hokBounds hM2Body hHalt1
  let hM3 := budget_cmdUniv (encR := encRegState) (cOpt none)
    (dumB (cN 10) hhAdd hkSub)
    hp1 (mkB (cN 2) hh hcurK hs1 haCnt hstk1 haltU (cN 2))
  let hM4 := budget_cmdUniv (encR := encRegState) (cOpt none)
    (mkB (cN 5) hhAdd hkSub hs haCnt hstkCnt haltCnt hlastPol)
    (cOpt none) (dumB (cN 8) hh hcurK)
  let hExStep {fm fk' : _}
      (mNext : ComputableInSpace fm encQ encNat (fun q => (encQ q).length))
      (kNext : ComputableInSpace fk' encQ encNat (fun q => (encQ q).length)) :=
    budget_ite (hbor (budget_natLt hNA haSucc) (budget_natLt hAltA haltE)) hHalt1
      (budget_cmdExist (encR := encRegState) hp0
        (mkB mNext hh kNext hs0 haSucc hstk0 haltE (cN 1))
        hp1 (mkB mNext hh kNext hs1 haSucc hstk1 haltE (cN 1)))
  let hM5Leaf := budget_ite hstSome
    (budget_ite (budget_natEq hkind (cN 1)) (hExStep (cN 6) (cN 1)) hHalt1) hHaltFin
  let hM5Int := budget_ite hstSome
    (budget_ite (budget_natEq hkind (cN 1)) (hExStep (cN 7) hcurK) hHalt1)
    (budget_cmdExist (encR := encRegState) (cOpt none)
      (mkB (cN 2) hh hcurK hs haCnt hstkCnt haltCnt hlastPol)
      (cOpt none) (mkB (cN 2) hh hcurK hs haCnt hstkCnt haltCnt hlastPol))
  let hM5 := budget_ite hokBounds (budget_ite hkLe1 hM5Leaf hM5Int) hHalt1
  let hM6Det := budget_cmdDet (encR := encRegState) hp0
    (mkB (cN 6) hh (cN 1) hs0 haCnt hstk0 haltCnt hlastPol)
  let hM6 := budget_ite hokBounds
    (budget_ite hstSome
      (budget_ite (budget_natEq hkind (cN 0)) hM6Det
        (budget_ite (budget_natEq hkind (cN 1)) (hExStep (cN 6) (cN 1)) hHalt1))
      hHaltFin)
    hHalt1
  let hM7Det := budget_cmdDet (encR := encRegState) hp0
    (mkB (cN 7) hh hcurK hs0 haCnt hstk0 haltCnt hlastPol)
  let hM7To2 := budget_cmdDet (encR := encRegState) (cOpt none)
    (mkB (cN 2) hh hcurK hs haCnt hstkCnt haltCnt hlastPol)
  let hM7 := budget_ite hokBounds
    (budget_ite hstSome
      (budget_ite (budget_natEq hkind (cN 0)) hM7Det
        (budget_ite (budget_natEq hkind (cN 1)) (hExStep (cN 7) hcurK) hM7To2))
      hM7To2)
    hHalt1
  let hM8 := budget_ite hh0
    (budget_cmdUniv (encR := encRegState) (cOpt none) (dumB (cN 10) (cN 0) hkSub)
      (cOpt none) (dumB (cN 10) (cN 0) hkSub))
    (budget_cmdUniv (encR := encRegState) (cOpt none) (dumB (cN 8) hhSub hcurK)
      (cOpt none) (dumB (cN 9) hhSub hcurK))
  let hM9 := budget_cmdUniv (encR := encRegState) (cOpt none) (dumB (cN 10) hhAdd hkSub)
    (cOpt none) (dumB (cN 8) hh hcurK)
  let hM10 := budget_ite hkLe1 hHalt0
    (budget_cmdExist (encR := encRegState) (cOpt none) (dumB (cN 8) hh hcurK)
      (cOpt none) (dumB (cN 8) hh hcurK))
  let hSome :=
    budget_ite (budget_natEq hmode (cN 1)) hM1
      (budget_ite (budget_natEq hmode (cN 2)) hM2
        (budget_ite (budget_natEq hmode (cN 3)) hM3
          (budget_ite (budget_natEq hmode (cN 4)) hM4
            (budget_ite (budget_natEq hmode (cN 5)) hM5
              (budget_ite (budget_natEq hmode (cN 6)) hM6
                (budget_ite (budget_natEq hmode (cN 7)) hM7
                  (budget_ite (budget_natEq hmode (cN 8)) hM8
                    (budget_ite (budget_natEq hmode (cN 9)) hM9
                      (budget_ite (budget_natEq hmode (cN 10)) hM10 hHalt1)))))))))
  refine (budget_ite hisSome hSome hboot).of_enc_eq fun q => ?_
  rcases q with ⟨r, bit, fk, L⟩
  cases r with
  | none => rfl
  | some pay =>
    rcases pay with
      ⟨⟨⟨⟨mode, h⟩, ⟨curK, s⟩⟩, ⟨⟨aCnt, stkCnt⟩, ⟨altCnt, lastPol⟩⟩⟩, ⟨⟨S_a, N_a⟩, Alt_a⟩⟩
    have hhead : ∀ o : Option Bool, o.toList.head? = o := fun o => by cases o <;> rfl
    have hkd : ∀ (kd : AROSMStateKind) (a b c : AROSMCmd RegState),
        (match kd with | .det => a | .exist => b | .univ => c) =
          if decide (kindCode kd = 0) = true then a
          else if decide (kindCode kd = 1) = true then b else c := fun kd _ _ _ => by
      cases kd <;> rfl
    have hkd2 : ∀ (kd : AROSMStateKind) (a b : AROSMCmd RegState),
        (match kd with | .exist => a | .det => b | .univ => b) =
          if decide (kindCode kd = 1) = true then a else b := fun kd _ _ => by
      cases kd <;> rfl
    have hbool_and : ∀ b1 b2 : Bool, (if b1 = true then b2 else false) = (b1 && b2) := by
      intro b1 b2; cases b1 <;> rfl
    have hbool_or : ∀ b1 b2 : Bool, (if b1 = true then true else b2) = (b1 || b2) := by
      intro b1 b2; cases b1 <;> rfl
    congr 1
    simp only [regStepCore, mkReg, s₀, eS, Option.isSome_some, Option.getD_some, ↓reduceIte,
      VirtualWord.Native.machine, hhead, hbool_and, hbool_or, Bool.and_assoc]
    have hite_not : ∀ (b : Bool) (x y : AROSMCmd RegState),
        (if (!b) = true then x else y) = (if b = true then y else x) := by
      intro b _ _; cases b <;> rfl
    have hor_dec : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
        (decide P || decide Q) = decide (P ∨ Q) := by
      intro P Q _ _; by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]
    have hlt_gt : ∀ x y : ℕ, (x < y) ↔ (y > x) := fun _ _ => Iff.rfl
    have hnot_eq : ∀ (x y : ℕ) (a b : AROSMCmd RegState),
        (if decide (x = y) = true then a else b) = (if x = y then a else b) := by
      intro x y _ _; by_cases hxy : x = y <;> simp [hxy]
    have hnot_le : ∀ (x y : ℕ) (a b : AROSMCmd RegState),
        (if decide (x ≤ y) = true then a else b) = (if x ≤ y then a else b) := by
      intro x y _ _; by_cases hxy : x ≤ y <;> simp [hxy]
    by_cases hm1 : mode = 1
    · simp [hm1]
    · simp only [hm1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hm2 : mode = 2
      · simp only [hm2, decide_true, ↓reduceIte, hite_not, hor_dec, hlt_gt, hnot_eq]
        rcases s with ⟨st, inpPos, wt⟩
        cases st with
        | none => simp
        | some st =>
          simp only [Option.isSome_some, Option.getD_some, ↓reduceIte, hkd]
          simp
      · simp only [hm2, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hm3 : mode = 3
        · simp [hm3]
        · simp only [hm3, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hm4 : mode = 4
          · simp [hm4]
          · simp only [hm4, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases hm5 : mode = 5
            · simp only [hm5, decide_true, ↓reduceIte, hite_not, hor_dec, hlt_gt, hnot_le]
              rcases s with ⟨st, inpPos, wt⟩
              cases st with
              | none => simp
              | some st =>
                simp only [Option.isSome_some, Option.getD_some, ↓reduceIte, hkd2]
                simp
            · simp only [hm5, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases hm6 : mode = 6
              · simp only [hm6, decide_true, ↓reduceIte, hite_not, hor_dec, hlt_gt]
                rcases s with ⟨st, inpPos, wt⟩
                cases st with
                | none => simp
                | some st =>
                  simp only [Option.isSome_some, Option.getD_some, ↓reduceIte, hkd]
                  simp
              · simp only [hm6, decide_false, Bool.false_eq_true, ↓reduceIte]
                by_cases hm7 : mode = 7
                · simp only [hm7, decide_true, ↓reduceIte, hite_not, hor_dec, hlt_gt]
                  rcases s with ⟨st, inpPos, wt⟩
                  cases st with
                  | none => simp
                  | some st =>
                    simp only [Option.isSome_some, Option.getD_some, ↓reduceIte, hkd]
                    simp
                · simp only [hm7, decide_false, Bool.false_eq_true, ↓reduceIte]
                  by_cases hm8 : mode = 8
                  · simp [hm8]
                  · simp only [hm8, decide_false, Bool.false_eq_true, ↓reduceIte]
                    by_cases hm9 : mode = 9
                    · simp [hm9]
                    · simp only [hm9, decide_false, Bool.false_eq_true, ↓reduceIte]
                      by_cases hm10 : mode = 10
                      · simp [hm10]
                      · simp [hm10]

private theorem log2_two_mul_add_le_reg (a b : ℕ) :
    Nat.log2 (2 * a + 1 + b) ≤ 2 * a + Nat.log2 b + 3 := by
  rcases Nat.eq_zero_or_pos (2 * a + 1 + b) with h0 | hpos
  · omega
  · refine Nat.le_of_lt_succ ((Nat.log2_lt hpos.ne').2 ?_)
    have h1 : 2 * a + 1 < 2 ^ (2 * a + 2) := by
      have := Nat.lt_two_pow_self (n := 2 * a + 1)
      have : 2 ^ (2 * a + 1) ≤ 2 ^ (2 * a + 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h2 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
    have hp1 : 2 ^ (2 * a + 2) ≤ 2 ^ (2 * a + Nat.log2 b + 3) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp2 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ (2 * a + Nat.log2 b + 3) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsum : 2 ^ (2 * a + Nat.log2 b + 3) + 2 ^ (2 * a + Nat.log2 b + 3) =
        2 ^ (2 * a + Nat.log2 b + 3 + 1) := by rw [pow_succ]; ring
    omega

private theorem encNat_succ_len_le_reg (n : ℕ) : (encNat (n + 1)).length ≤ Nat.log2 n + 2 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 : 2 ^ (Nat.log2 n + 1) + 1 ≤ 2 ^ (Nat.log2 n + 2) := by
    rw [show Nat.log2 n + 2 = (Nat.log2 n + 1) + 1 by omega, pow_succ]
    have := Nat.two_pow_pos (Nat.log2 n + 1); omega
  omega

public section

/-- Parameterized space bound for `regStep`: computable in space
`F_step (κ a) + c_step * ((encRegState r).length + Nat.log2 (enc a).length + 1)`
for a computable `F_step : ℕ → ℕ` and constant `c_step`. -/
theorem regStep_inTimeAndSpace {k : ℕ} {State α : Type} [Fintype State]
    (M : AROSM k State) (enc : α ↪ List Bool) (κ : α → ℕ)
    (hκ : ComputableInLogSpace κ enc encNat) {f : ℕ → ℕ} (hf : ComputableNat f) (d : ℕ) :
    ∃ (t : RegState × α → ℕ) (F_step : ℕ → ℕ) (c_step : ℕ),
      ComputableNat F_step ∧
      ComputableInTimeAndSpace (regStep M enc κ f d)
        (encPair encRegState enc) (encAROSMCmd encRegState) t
        (fun p => F_step (κ p.2) +
          c_step * ((encRegState p.1).length + Nat.log2 (enc p.2).length + 1)) := by
  let encP := encPair encRegState enc
  let encQ := encPair encRegState (encPair (encOption encBool) (encPair encNat encNat))
  have hlog_pair : ∀ p : RegState × α,
      Nat.log2 (encP p).length + 1 ≤
        4 * ((encRegState p.1).length + Nat.log2 (enc p.2).length + 1) := by
    intro p
    simp only [encP, length_encPair]
    have := log2_two_mul_add_le_reg (encRegState p.1).length (enc p.2).length
    omega
  -- 1. `frame (encRegState p.1)`
  obtain ⟨t_fr, c_fr, h_fr⟩ := ComputableInLogSpace.frame.comp
    (ComputableInLogSpace.fst encRegState enc)
  have h_fr' : ComputableInTimeAndSpace (fun p : RegState × α => frame (encRegState p.1))
      encP encBits t_fr
      (fun p => (c_fr * 4) * ((encRegState p.1).length + Nat.log2 (enc p.2).length + 1)) :=
    h_fr.mono (fun _ => le_rfl) fun p => by
      rw [mul_assoc]; exact Nat.mul_le_mul_left c_fr (hlog_pair p)
  -- 2. `bit : Option Bool`
  let getIdx : RegState → ℕ := fun r =>
    match r with | none => 0 | some pay => pay.1.1.2.2.inputPos - 1
  have hgetIdx : ComputableInSpace getIdx encRegState encNat (fun r => (encRegState r).length) := by
    let s₀ := Universal.init (M.desc0 (canonicalStateEmb State))
    let defPay : RegPay := ((((0, 0), (0, s₀)), ((0, 0), (0, 0))), ((0, 0), 0))
    have hid := budget_id (enc := encRegState) (.refl _)
    have hpay := budget_optionGetD defPay hid
    have hs := snd' (snd' (fst' (fst' hpay)))
    exact (budget_ite (budget_optionIsSome hid) (budget_natPred (eCfg_inputPos_budget hs))
      (budget_const 0)).of_enc_eq fun r => by cases r <;> rfl
  obtain ⟨t1, c1, h1⟩ :=
    ComputableInLogSpace.frame.comp (ComputableInLogSpace.snd encRegState enc)
  have h1' : ComputableInTimeAndSpace (fun p : RegState × α => frame (enc p.2)) encP encBits t1
      (fun p => (c1 * 4) * ((encRegState p.1).length + Nat.log2 (enc p.2).length + 1)) :=
    h1.mono (fun _ => le_rfl) fun p => by
      rw [mul_assoc]; exact Nat.mul_le_mul_left c1 (hlog_pair p)
  obtain ⟨t2, c2, h2, _⟩ := hgetIdx.comp_logSpace (ComputableInLogSpace.fst encRegState enc)
  have h2' : ComputableInTimeAndSpace (fun p : RegState × α => getIdx p.1) encP encNat t2
      (fun p => (c2 * 5) * ((encRegState p.1).length + Nat.log2 (enc p.2).length + 1)) :=
    h2.mono (fun _ => le_rfl) fun p => by
      have hlp := hlog_pair p; dsimp only [encP] at hlp ⊢
      rw [mul_assoc]; exact Nat.mul_le_mul_left c2 (by omega)
  obtain ⟨tp, cp, hp⟩ := its_append (encOut := encPair encBits encNat) h1' h2'
    (g := fun p : RegState × α => (enc p.2, getIdx p.1)) (fun _ => rfl)
  obtain ⟨tg, cg, hg⟩ := computableInLogSpace_bitsGetElem?
  obtain ⟨cc1, hbit_comp⟩ := hp.comp_space hg
  obtain ⟨t_br, hbit_raw⟩ : ∃ t_br,
      ComputableInTimeAndSpace (fun p : RegState × α => (enc p.2)[getIdx p.1]?)
        encP (encOption encBool) t_br
        (fun p => (cc1 * (cp + 4 * cg + 15)) *
          ((encRegState p.1).length + Nat.log2 (enc p.2).length + 1)) := by
    refine ⟨_, hbit_comp.mono (fun _ => le_rfl) fun p => ?_⟩
    have hidx_len : (encNat (getIdx p.1)).length ≤ (encRegState p.1).length := by
      cases hr : p.1 with
      | none => simp [getIdx]
      | some pay =>
        simp only [getIdx, encRegState, encOption_some, List.length_cons, encRegPay, length_encPair,
          eCfg_apply]
        have hsub : (encNat (pay.1.1.2.2.inputPos - 1)).length ≤
            (encNat pay.1.1.2.2.inputPos).length := by
          simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (Nat.sub_le _ _)
        omega
    have hlog_mid : Nat.log2 (encPair encBits encNat (enc p.2, getIdx p.1)).length + 1 ≤
        4 * ((encRegState p.1).length + Nat.log2 (enc p.2).length + 1) := by
      simp only [length_encPair, encBits_apply]
      set E := (encRegState p.1).length
      set B := (enc p.2).length
      have hle : Nat.log2 (2 * B + 1 + (encNat (getIdx p.1)).length) ≤
          Nat.log2 (2 * B + 1 + E) := by
        rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
      have h3 : Nat.log2 (2 * B + 1 + E) ≤ E + Nat.log2 B + 3 := by
        rcases Nat.eq_zero_or_pos (2 * B + 1 + E) with h0 | hpos
        · omega
        · refine Nat.le_of_lt_succ ((Nat.log2_lt hpos.ne').2 ?_)
          have h1' : B < 2 ^ (Nat.log2 B + 1) := Nat.lt_log2_self
          have h2' : 2 * B + 1 ≤ 2 ^ (Nat.log2 B + 2) := by
            rw [show Nat.log2 B + 2 = (Nat.log2 B + 1) + 1 by omega, pow_succ]; omega
          have h3' : E < 2 ^ E := Nat.lt_two_pow_self
          have hp1 : 2 ^ (Nat.log2 B + 2) ≤ 2 ^ (E + Nat.log2 B + 3) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have hp2 : 2 ^ E ≤ 2 ^ (E + Nat.log2 B + 3) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have hsum : 2 ^ (E + Nat.log2 B + 3) + 2 ^ (E + Nat.log2 B + 3) =
              2 ^ (E + Nat.log2 B + 3 + 1) := by rw [pow_succ]; ring
          omega
      omega
    have hen1 := encNat_succ_len_le_reg (encP p).length
    have hen2 := encNat_succ_len_le_reg (encPair encBits encNat (enc p.2, getIdx p.1)).length
    have hlp := hlog_pair p
    set X := (encRegState p.1).length + Nat.log2 (enc p.2).length + 1
    have hX : 1 ≤ X := by omega
    rw [mul_assoc]
    exact Nat.mul_le_mul_left cc1 (by nlinarith)
  obtain ⟨t_is, c_is, h_is, _⟩ := (budget_optionIsSome
    (budget_id (enc := encRegState) (.refl _))).comp_logSpace
    (ComputableInLogSpace.fst encRegState enc)
  have h_is' : ComputableInTimeAndSpace (fun p : RegState × α => p.1.isSome) encP encBool t_is
      (fun p => (c_is * 5) * ((encRegState p.1).length + Nat.log2 (enc p.2).length + 1)) :=
    h_is.mono (fun _ => le_rfl) fun p => by
      have hlp := hlog_pair p; dsimp only [encP] at hlp ⊢
      rw [mul_assoc]; exact Nat.mul_le_mul_left c_is (by omega)
  obtain ⟨t_cn, c_cn, h_cn, _⟩ := budget_const (encIn := encP) (encB := encOption encBool)
    (Bs := fun p => (encRegState p.1).length + Nat.log2 (enc p.2).length) (none : Option Bool)
  obtain ⟨t_b, c_b, h_b⟩ := its_ite h_is' hbit_raw h_cn
  -- 3. `frame (encOption encBool bit)`
  obtain ⟨tfb, cfb, hfb⟩ := ComputableInLogSpace.frame.comp
    (ComputableInLogSpace.id (encIn := encOption encBool))
  obtain ⟨cc2, hfb_comp⟩ := h_b.comp_space hfb
  obtain ⟨t_bfr, h_bfr⟩ : ∃ t_bfr, ComputableInTimeAndSpace
      (fun p : RegState × α =>
        frame (encOption encBool (if p.1.isSome then (enc p.2)[getIdx p.1]? else none)))
      encP encBits t_bfr
      (fun p => (cc2 * (c_b + 3 * cfb + 12)) *
        ((encRegState p.1).length + Nat.log2 (enc p.2).length + 1)) := by
    refine ⟨_, hfb_comp.mono (fun _ => le_rfl) fun p => ?_⟩
    have hblen :
        (encOption encBool (if p.1.isSome then (enc p.2)[getIdx p.1]? else none)).length ≤ 2 := by
      cases if p.1.isSome then (enc p.2)[getIdx p.1]? else none <;> simp
    have hlog_b : Nat.log2 (encOption encBool
        (if p.1.isSome then (enc p.2)[getIdx p.1]? else none)).length + 1 ≤ 3 := by
      have := Nat.log2_le_self (encOption encBool
        (if p.1.isSome then (enc p.2)[getIdx p.1]? else none)).length
      omega
    have hen1 := encNat_succ_len_le_reg (encP p).length
    have hen2 := encNat_succ_len_le_reg (encOption encBool
      (if p.1.isSome then (enc p.2)[getIdx p.1]? else none)).length
    have hlp := hlog_pair p
    set X := (encRegState p.1).length + Nat.log2 (enc p.2).length + 1
    have hX : 1 ≤ X := by omega
    rw [mul_assoc]
    exact Nat.mul_le_mul_left cc2 (by nlinarith)
  -- 4. `f (κ p.2)` framed and `L = Nat.log2 (enc p.2).length + 1`
  obtain ⟨Ff, hFf, hfk_raw⟩ :=
    hf.comp_logSpace_inSpace (hκ.comp (ComputableInLogSpace.snd encRegState enc))
  have hframe_nat : ComputableInSpace (fun n : ℕ => frame (encNat n)) encNat encBits
      (fun n => (encNat n).length) := by
    obtain ⟨t, c, h⟩ :=
      ComputableInLogSpace.frame.comp (ComputableInLogSpace.id (encIn := encNat))
    refine ⟨t, max c 3, h.mono (fun _ => le_rfl) fun n => ?_, fun n => ?_⟩
    · have h1 := Nat.log2_le_self (encNat n).length
      dsimp only
      exact Nat.mul_le_mul (le_max_left c 3) (by omega)
    · simp only [encBits_apply, length_frame]
      have h3 : 3 ≤ max c 3 := le_max_right c 3
      nlinarith
  have hfk_fr : ComputableInSpace (fun p : RegState × α => frame (encNat (f (κ p.2))))
      encP encBits
      (fun p => Ff (κ p.2) + 4 * ((encRegState p.1).length + Nat.log2 (enc p.2).length + 1)) :=
    (budget_comp_linear hframe_nat hfk_raw).mono_le fun p => by
      have hlp := hlog_pair p; dsimp only [encP, Function.comp] at hlp ⊢; omega
  obtain ⟨tfk, cfk, hfk_tm, hfk_len⟩ := hfk_fr
  have hL_ls : ComputableInLogSpace (fun p : RegState × α => Nat.log2 (enc p.2).length + 1)
      encP encNat := by
    have hlen_u : ComputableInLogSpace (fun p : RegState × α => (enc p.2).length) encP encUnary :=
      ComputableInLogSpace.bitsLength.comp
        ((ComputableInLogSpace.snd encRegState enc).congr (encMid := encBits) fun _ => rfl)
    have hbin : ComputableInLogSpace (fun p : RegState × α => (enc p.2).length) encP encNat :=
      ComputableInLogSpace.unaryToBinary hlen_u
    have hsz :
        ComputableInLogSpace (fun p : RegState × α => Nat.size (enc p.2).length) encP encUnary :=
      (ComputableInLogSpace.bitsLength.comp
        (hbin.congr (encMid := encBits) fun _ => rfl)).congr_fun fun p => by
          change Nat.size (enc p.2).length = (enc p.2).length.bits.length
          exact (Nat.size_eq_bits_len _).symm
    have hzero : ComputableInLogSpace (fun p : RegState × α => decide ((enc p.2).length = 0))
        encP encBool :=
      ComputableInLogSpace.unaryEq hlen_u (ComputableInLogSpace.const 0)
    have hmax1 : ComputableInLogSpace (fun p : RegState × α => max 1 (Nat.size (enc p.2).length))
        encP encUnary :=
      (ComputableInLogSpace.ite hzero (ComputableInLogSpace.const 1) hsz).congr_fun fun p => by
        by_cases h0 : (enc p.2).length = 0
        · simp [h0]
        · have h1 : 1 ≤ Nat.size (enc p.2).length := Nat.size_pos.2 (Nat.pos_of_ne_zero h0)
          simp [h0, Nat.max_eq_right h1]
    refine (ComputableInLogSpace.unaryToBinary hmax1).congr_fun fun p => ?_
    by_cases h0 : (enc p.2).length = 0
    · simp [h0]
    · have hpos : 0 < (enc p.2).length := Nat.pos_of_ne_zero h0
      have h1 : 1 ≤ Nat.size (enc p.2).length := Nat.size_pos.2 hpos
      have h2 : Nat.size (enc p.2).length ≤ Nat.log2 (enc p.2).length + 1 :=
        Nat.size_le.2 Nat.lt_log2_self
      have h3 : Nat.log2 (enc p.2).length < Nat.size (enc p.2).length :=
        (Nat.log2_lt h0).2 (Nat.lt_size_self _)
      omega
  obtain ⟨tL, cL, hL_tm⟩ := hL_ls
  have hL_tm' : ComputableInTimeAndSpace (fun p : RegState × α => Nat.log2 (enc p.2).length + 1)
      encP encNat tL
      (fun p => (cL * 4) * ((encRegState p.1).length + Nat.log2 (enc p.2).length + 1)) :=
    hL_tm.mono (fun _ => le_rfl) fun p => by
      rw [mul_assoc]; exact Nat.mul_le_mul_left cL (hlog_pair p)
  -- Assemble `fetch : RegState × α → RegState × Option Bool × ℕ × ℕ` via `appendTM`
  let fetch : RegState × α → RegState × Option Bool × ℕ × ℕ := fun p =>
    (p.1, (if p.1.isSome then (enc p.2)[getIdx p.1]? else none),
      f (κ p.2), Nat.log2 (enc p.2).length + 1)
  obtain ⟨t_p1, c_p1, h_p1⟩ := its_append (encOut := encBits) h_fr' h_bfr
    (g := fun p => frame (encRegState p.1) ++
      frame (encOption encBool (if p.1.isSome then (enc p.2)[getIdx p.1]? else none)))
    (fun _ => rfl)
  -- Append `(f (κ p.2), L)` with parameterized space
  obtain ⟨d1, _, k1, Q1, hf1, tm1, htm1⟩ := Internal.NormalForm.exactBounds h_p1
  obtain ⟨d2, _, k2, Q2, hf2, tm2, htm2⟩ := Internal.NormalForm.exactBounds hfk_tm
  obtain ⟨d3, _, k3, Q3, hf3, tm3, htm3⟩ := Internal.NormalForm.exactBounds hL_tm'
  let := hf1; let := hf2; let := hf3
  have hfetch : ∃ tf Ff1 cf1, ComputableNat Ff1 ∧
      ComputableInTimeAndSpace fetch encP encQ tf
        (fun p =>
          Ff1 (κ p.2) + cf1 * ((encRegState p.1).length + Nat.log2 (enc p.2).length + 1)) := by
    let Ff1 : ℕ → ℕ := fun x =>
      d2 * cfk * Ff x + (d2 * (cfk + 1) + d1 + d3 + 4 * max (max k1 k2) k3 + 4)
    let cf1 : ℕ := d1 * c_p1 + d2 * cfk * 4 + d3 * (cL * 4)
    have hFf1 : ComputableNat Ff1 :=
      ((ComputableNat.const (d2 * cfk)).mul hFf).add (ComputableNat.const _)
    refine ⟨fun p => d1 * (t_p1 p + 1) + d2 * (tfk p + 1) + d3 * (tL p + 1),
      Ff1, cf1, hFf1, max (max k1 k2) k3, (Q1 ⊕ Q2) ⊕ Q3, inferInstance,
      appendTM (appendTM tm1 tm2) tm3, fun p => ?_⟩
    have happ := (((htm1 p).append (htm2 p)).append (htm3 p)).computesInTimeAndSpace
    have heq : encQ (fetch p) =
        ((frame (encRegState p.1) ++
          frame (encOption encBool (if p.1.isSome then (enc p.2)[getIdx p.1]? else none))) ++
          frame (encNat (f (κ p.2)))) ++ encNat (Nat.log2 (enc p.2).length + 1) := by
      simp only [encQ, fetch, encPair_apply, List.append_assoc]
    rw [heq]
    set X := (encRegState p.1).length + Nat.log2 (enc p.2).length + 1
    have hX : 1 ≤ X := by omega
    have hmk : max k1 k2 ≤ max (max k1 k2) k3 := le_max_left _ _
    have hbound :
        d1 * (c_p1 * X + 1) +
        d2 * (cfk * (Ff (κ p.2) + 4 * X + 1) + 1) + 2 * max k1 k2 +
        d3 * (cL * 4 * X + 1) + 2 * max (max k1 k2) k3 ≤
        Ff1 (κ p.2) + cf1 * X := by
      have h1 : d1 * (c_p1 * X + 1) + d2 * (cfk * (Ff (κ p.2) + 4 * X + 1) + 1) +
          d3 * (cL * 4 * X + 1) =
          (d2 * cfk * Ff (κ p.2) + d2 * (cfk + 1) + d1 + d3) +
          (d1 * c_p1 + d2 * cfk * 4 + d3 * (cL * 4)) * X := by ring
      dsimp only [Ff1, cf1]
      omega
    exact ⟨happ.1, happ.2.1, happ.2.2.mono hbound⟩
  -- 5. Compose `fetch` with `regStepCore_inSpace` via `comp_space`
  obtain ⟨tf, Ff1, cf1, hFf1, hfetch_tm⟩ := hfetch
  obtain ⟨tc, cc, hcore_tm, _⟩ := regStepCore_inSpace M d
  obtain ⟨ccomp, hcomp⟩ := hfetch_tm.comp_space hcore_tm
  have hcomp_eq : regStepCore M d ∘ fetch = regStep M enc κ f d := by
    funext ⟨r, a⟩; cases r <;> rfl
  rw [hcomp_eq] at hcomp
  let F_step : ℕ → ℕ := fun x => ccomp * (Ff1 x + cc * (2 * cfk * (Ff x + 1) + 10) +
    2 * cfk * (Ff x + 1) + 20)
  let c_step : ℕ := ccomp * (cf1 + cc * (3 + 8 * cfk + 6) + 8 * cfk + 16)
  have hF_step : ComputableNat F_step := by
    have h1 : ComputableNat (fun x => 2 * cfk * (Ff x + 1)) :=
      (ComputableNat.const (2 * cfk)).mul (hFf.add (ComputableNat.const 1))
    exact (ComputableNat.const ccomp).mul
      (((hFf1.add ((ComputableNat.const cc).mul (h1.add (ComputableNat.const 10)))).add h1).add
        (ComputableNat.const 20))
  refine ⟨_, F_step, c_step, hF_step, hcomp.mono (fun _ => le_rfl) fun p => ?_⟩
  set X := (encRegState p.1).length + Nat.log2 (enc p.2).length + 1
  have hX : 1 ≤ X := by omega
  have hfk_len_le : (encNat (f (κ p.2))).length ≤ cfk * (Ff (κ p.2) + 4 * X + 1) := by
    have h1 := hfk_len p
    simp only [encBits_apply, length_frame] at h1
    dsimp only [X] at h1 ⊢
    omega
  have hL_len_le : (encNat (Nat.log2 (enc p.2).length + 1)).length ≤ X + 1 := by
    have h1 :
        (encNat (Nat.log2 (enc p.2).length + 1)).length ≤ Nat.log2 (enc p.2).length + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_two_pow_self
    omega
  have hq_len : (encQ (fetch p)).length ≤ 3 * X + 2 * cfk * (Ff (κ p.2) + 4 * X + 1) + 8 := by
    simp only [encQ, fetch, length_encPair]
    have hblen :
        (encOption encBool (if p.1.isSome then (enc p.2)[getIdx p.1]? else none)).length ≤ 2 := by
      cases if p.1.isSome then (enc p.2)[getIdx p.1]? else none <;> simp
    have hre : (encRegState p.1).length ≤ X := by dsimp only [X]; omega
    nlinarith
  have hen1 : (encNat ((encP p).length + 1)).length ≤ 4 * X + 1 := by
    have h1 := encNat_succ_len_le_reg (encP p).length
    have h2 := hlog_pair p
    omega
  have hen2 : (encNat ((encQ (fetch p)).length + 1)).length ≤
      3 * X + 2 * cfk * (Ff (κ p.2) + 4 * X + 1) + 9 := by
    have h1 : (encNat ((encQ (fetch p)).length + 1)).length ≤ (encQ (fetch p)).length + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_two_pow_self
    omega
  have hcc : cc * ((encQ (fetch p)).length + 1) ≤
      cc * (2 * cfk * (Ff (κ p.2) + 1) + 10) + cc * (3 + 8 * cfk + 6) * X := by
    have h1 : (encQ (fetch p)).length + 1 ≤
        (2 * cfk * (Ff (κ p.2) + 1) + 10) + (3 + 8 * cfk + 6) * X := by
      have : 2 * cfk * (Ff (κ p.2) + 4 * X + 1) =
          2 * cfk * (Ff (κ p.2) + 1) + 8 * cfk * X := by ring
      nlinarith
    have hmul := Nat.mul_le_mul_left cc h1
    nlinarith
  have hsum :
      (Ff1 (κ p.2) + cf1 * X) + cc * ((encQ (fetch p)).length + 1) +
        (encNat ((encP p).length + 1)).length +
        (encNat ((encQ (fetch p)).length + 1)).length + 1 ≤
      (Ff1 (κ p.2) + cc * (2 * cfk * (Ff (κ p.2) + 1) + 10) + 2 * cfk * (Ff (κ p.2) + 1) + 20) +
        (cf1 + cc * (3 + 8 * cfk + 6) + 8 * cfk + 16) * X := by
    have h1 : 2 * cfk * (Ff (κ p.2) + 4 * X + 1) =
        2 * cfk * (Ff (κ p.2) + 1) + 8 * cfk * X := by ring
    nlinarith
  have hdist : F_step (κ p.2) + c_step * X =
      ccomp * ((Ff1 (κ p.2) + cc * (2 * cfk * (Ff (κ p.2) + 1) + 10) +
        2 * cfk * (Ff (κ p.2) + 1) + 20) +
        (cf1 + cc * (3 + 8 * cfk + 6) + 8 * cfk + 16) * X) := by
    dsimp only [F_step, c_step]; ring
  rw [hdist]
  exact Nat.mul_le_mul_left ccomp hsum

end

end Papers.arxiv_2208_12543
