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

public import Papers.arxiv_2208_12543.XSLPMachineTyped
public import CslibFrontier.Computability.Machines.ReadMachine.VirtualWord.Native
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
# Universal `SCfg` Simulation of `AROSM`s and `PL`-Pullback of `DecidedByXSLPAROSM`

Represents stackless configurations of any finite-state `M : AROSM k State` via CslibFrontier's
`Universal.SCfg` and two `Universal.Desc`s (`M.desc0`, `M.desc1`):

* `AROSimInv`: exact 1-step simulation invariant preserving `Tape.Covered (Icc (-S) S)` and
  bounding `(eCfg s).length ≤ cfgSpaceBound D |input| k (k * (2 * S + 1))`.
* `scfgFinalIndex` & `computableInSpace_scfgFinalIndex`: extracts `M.finalIndex c` from `s : SCfg`
  in space `O(|eCfg s|)`.
* `decidedByXSLPAROSM_of_plReducible_sound`: pulls an unconditionally sound XSLP-AROSM back along
  any `PLReducible` reduction via `ComputableInTimeAndSpace.comp_space` and
  `exists_compiled_AROSM_typed`.
-/

namespace Papers.arxiv_2208_12543

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Turing.MultiTapeTM.ComputableInSpace

public section

/-! ### Two-`Desc` universal simulation of an arbitrary finite-state `AROSM` -/

/-- Convert an `AROSM k State` into the deterministic `MultiTapeTM k Bool State` taking branch
`b : Bool` at every branching (`.exist` / `.univ`) state. -/
@[expose] def AROSM.branchTM {k : ℕ} {State : Type} (M : AROSM k State) (b : Bool) :
    MultiTapeTM k Bool State :=
  MultiTapeTM.ofTr M.q₀ fun q inp work =>
    match M.kind q with
    | .det => M.trDet q inp work
    | .exist | .univ => M.trBranch q b inp work

theorem AROSM.branchTM_eq {k : ℕ} {State : Type} (M : AROSM k State) (b : Bool) :
    AROSM.branchTM M b = (
  MultiTapeTM.ofTr M.q₀ fun q inp work =>
    match M.kind q with
    | .det => M.trDet q inp work
    | .exist | .univ => M.trBranch q b inp work
    ) := rfl

/-- Universal description of `M.branchTM false`. -/
@[expose] noncomputable def AROSM.desc0 {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (eS : State ↪ ℕ) : Desc :=
  Universal.desc eS eBit (M.branchTM false)

/-- Universal description of `M.branchTM true`. -/
@[expose] noncomputable def AROSM.desc1 {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (eS : State ↪ ℕ) : Desc :=
  Universal.desc eS eBit (M.branchTM true)

/-- Common description-length bound for `M.desc0 eS` and `M.desc1 eS`. -/
@[expose] noncomputable def AROSM.descBound {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (eS : State ↪ ℕ) : ℕ :=
  max (descLen (M.desc0 eS)) (descLen (M.desc1 eS))

/-- Lookup the `AROSMStateKind` of a numbered state `n : ℕ` (defaulting to `.det` outside
`Set.range eS`). -/
@[expose] noncomputable def AROSM.kindOfNat {k : ℕ} {State : Type}
    (M : AROSM k State) (eS : State ↪ ℕ) (n : ℕ) : AROSMStateKind :=
  @dite _ (∃ q : State, eS q = n) (Classical.propDecidable _)
    (fun h => M.kind (Classical.choose h)) (fun _ => .det)

theorem AROSM.kindOfNat_apply {k : ℕ} {State : Type}
    (M : AROSM k State) (eS : State ↪ ℕ) (q : State) :
    M.kindOfNat eS (eS q) = M.kind q := by
  classical
  unfold AROSM.kindOfNat
  have hex : ∃ q' : State, eS q' = eS q := ⟨q, rfl⟩
  simp only [hex, ↓reduceDIte]
  rw [eS.injective (Classical.choose_spec hex)]

/-- Canonical injective encoding `State ↪ ℕ` into `{0, ..., card State - 1}`. -/
@[expose] noncomputable def canonicalStateEmb (State : Type) [Fintype State] : State ↪ ℕ :=
  (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding

theorem canonicalStateEmb_lt (State : Type) [Fintype State] (q : State) :
    canonicalStateEmb State q < Fintype.card State :=
  (Fintype.equivFin State q).isLt

/-- Numeric tag encoding of `AROSMStateKind`: `det ↦ 0`, `exist ↦ 1`, `univ ↦ 2`. -/
@[expose] def kindCode : AROSMStateKind → ℕ
  | .det => 0
  | .exist => 1
  | .univ => 2

theorem AROSM.kindCode_inSpace {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State) :
    ComputableInSpace (fun n => kindCode (M.kindOfNat (canonicalStateEmb State) n))
      encUnary encNat (fun n => (encUnary n).length) := by
  refine computableInSpace_of_eventually_const_unary _ (Fintype.card State) (kindCode .det) ?_
  intro n hn
  classical
  unfold AROSM.kindOfNat
  have hno : ¬ ∃ q : State, canonicalStateEmb State q = n := by
    rintro ⟨q, rfl⟩
    exact absurd (canonicalStateEmb_lt State q) (not_lt.mpr hn)
  simp [hno]

/-- Simulation invariant tying a stackless `Universal.SCfg` `s` to an `AROSM` configuration `c`
whose working-tape heads stay within `[-S, S]`. -/
structure AROSimInv {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (eS : State ↪ ℕ) (input : List Bool) (S : ℕ) (s : SCfg) (c : M.Config input) : Prop where
  wellShaped : s.WellShaped k (input.map eBit)
  toCfg_eq : s.toCfg k (input.map eBit) (c.output.map eBit) = c.map eS eBit
  state_le : s.state.getD 0 ≤ M.descBound eS
  val_le : ∀ t ∈ s.workTapes, ∀ o ∈ t.left ++ t.right, o.getD 0 ≤ M.descBound eS
  covered : ∀ i < k, (s.workTapes.getD i .blank).Covered (Finset.Icc (-(S : ℤ)) (S : ℤ))

theorem AROSimInv.init {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (eS : State ↪ ℕ) (input : List Bool) (S : ℕ) :
    AROSimInv M eS input S (Universal.init (M.desc0 eS)) (M.initCfg input) := by
  have hinit := toCfg_init (k := k) (x := input.map eBit) (d := M.desc0 eS) rfl
  refine ⟨hinit.2, ?_, ?_, ?_, ?_⟩
  · exact hinit.1.trans (by rw [AROSM.initCfg_eq, Cfg.map_init]; rfl)
  · exact (q₀_le (M.desc0 eS)).trans (le_max_left _ _)
  · intro t ht
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp ht
    simp
  · intro i _
    have hblank : (Universal.init (M.desc0 eS)).workTapes.getD i .blank = .blank := by
      rw [Universal.init, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
    rw [hblank]
    exact ⟨fun j hj => by simp [Tape.blank] at hj, fun j hj => by simp [Tape.blank] at hj⟩

theorem holds_desc_local {k : ℕ} {Symbol State : Type} [Fintype State] [Fintype Symbol]
    (eS : State ↪ ℕ) (eY : Symbol ↪ ℕ) (tm : MultiTapeTM k Symbol State)
    (q : State) (inp : Option Symbol) (work : Fin k → Option Symbol) :
    (Universal.desc eS eY tm).Holds (tm.map eS eY) (eS q) (inp.map eY) (Option.map eY ∘ work) := by
  have hmem : (Universal.key (eS q) (inp.map eY) (Option.map eY ∘ work),
      Act.ofAction ((tm.tr q inp work).map eS eY)) ∈ (Universal.desc eS eY tm).table :=
    List.mem_map.mpr ⟨(q, inp, work), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((List.find?_isSome
    (p := fun e => decide (e.1 = Universal.key (eS q) (inp.map eY) (Option.map eY ∘ work)))).mpr
      ⟨_, hmem, by simp⟩)
  obtain ⟨⟨q', inp', work'⟩, -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
  have hk := List.find?_some he
  simp only [decide_eq_true_eq] at hk
  cases Universal.key_injective eS eY (a₁ := (q', inp', work')) (a₂ := (q, inp, work)) hk
  simp [Desc.holds_iff, he, tr_map]

private theorem tape_val_apply {D : ℕ} {t : Tape} (hv : ∀ o ∈ t.left ++ t.right, o.getD 0 ≤ D)
    {a : TapeAct} (ha : (a.1.getD none).getD 0 ≤ D) :
    ∀ o ∈ (t.apply a).left ++ (t.apply a).right, o.getD 0 ≤ D := by
  obtain ⟨w, m⟩ := a
  have hhd : ∀ {l : List (Option ℕ)}, (∀ o ∈ l, o.getD 0 ≤ D) → (l.headD none).getD 0 ≤ D := by
    intro l hl; cases l with | nil => simp | cons x xs => exact hl x List.mem_cons_self
  have hw : ∀ o ∈ (w.elim t t.write).left ++ (w.elim t t.write).right, o.getD 0 ≤ D := by
    rcases w with _ | o'
    · exact hv
    · intro o ho
      simp only [Option.elim, Tape.write, List.mem_append, List.mem_cons] at ho
      rcases ho with ho | rfl | ho
      · exact hv o (List.mem_append_left _ ho)
      · exact ha
      · exact hv o (List.mem_append_right _ (List.mem_of_mem_tail ho))
  set u := w.elim t t.write
  have hvl : ∀ o ∈ u.left, o.getD 0 ≤ D := fun o ho => hw o (List.mem_append_left _ ho)
  have hvr : ∀ o ∈ u.right, o.getD 0 ≤ D := fun o ho => hw o (List.mem_append_right _ ho)
  simp only [Tape.apply]
  rcases m with _ | _ | _
  · exact hw
  · intro o ho
    simp only [Tape.move, List.mem_append, List.mem_cons] at ho
    rcases ho with ho | rfl | ho
    · exact hvl o (List.mem_of_mem_tail ho)
    · exact hhd hvl
    · exact hvr o ho
  · intro o ho
    simp only [Tape.move, Tape.read, List.mem_append, List.mem_cons] at ho
    rcases ho with (rfl | ho) | ho
    · exact hhd hvr
    · exact hvl o ho
    · exact hvr o (List.mem_of_mem_tail ho)

private theorem mem_applyTapes_local {ts : List Tape} {as : List TapeAct} {t' : Tape}
    (h : t' ∈ applyTapes ts as) : ∃ t ∈ ts, t' = t ∨ ∃ a ∈ as, t' = t.apply a := by
  induction ts generalizing as with
  | nil => simp [applyTapes] at h
  | cons t ts ih =>
    cases as with
    | nil =>
      simp only [applyTapes, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨t', List.mem_cons_self, Or.inl rfl⟩
      · exact ⟨t', List.mem_cons_of_mem _ h, Or.inl rfl⟩
    | cons a as =>
      simp only [applyTapes, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨t, List.mem_cons_self, Or.inr ⟨a, List.mem_cons_self, rfl⟩⟩
      · obtain ⟨t0, ht0, h0 | ⟨a0, ha0, h0⟩⟩ := ih h
        · exact ⟨t0, List.mem_cons_of_mem _ ht0, Or.inl h0⟩
        · exact ⟨t0, List.mem_cons_of_mem _ ht0, Or.inr ⟨a0, List.mem_cons_of_mem _ ha0, h0⟩⟩

private theorem step_state_val_le {d : Desc} {D : ℕ} (hD : descLen d ≤ D) {x : List ℕ} {s : SCfg}
    (hval : ∀ t ∈ s.workTapes, ∀ o ∈ t.left ++ t.right, o.getD 0 ≤ D) :
    (Universal.step d x s).1.state.getD 0 ≤ D ∧
    ∀ t ∈ (Universal.step d x s).1.workTapes, ∀ o ∈ t.left ++ t.right, o.getD 0 ≤ D := by
  cases hs : s.state with
  | none =>
    simp only [Universal.step, hs]
    exact ⟨by simp, hval⟩
  | some q =>
    cases hf : d.table.find? (·.1 = s.key x q) with
    | none =>
      simp only [Universal.step, hs, hf]
      exact ⟨by simp, hval⟩
    | some e =>
      simp only [Universal.step, hs, hf, Act.apply]
      have he := List.mem_of_find?_eq_some hf
      refine ⟨(state_le he).trans hD, fun t' ht' => ?_⟩
      obtain ⟨t, ht, rfl | ⟨a, ha, rfl⟩⟩ := mem_applyTapes_local ht'
      · exact hval t' ht
      · exact tape_val_apply (hval t ht) ((write_le he ha).trans hD)

theorem AROSimInv.step_branchTM {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (eS : State ↪ ℕ) {input : List Bool} {S : ℕ} {s : SCfg} {c : M.Config input}
    (hinv : AROSimInv M eS input S s c) (b : Bool)
    (hsp0 : AROSM.cfgSpace c ≤ S) (hsp1 : AROSM.cfgSpace ((M.branchTM b).step c) ≤ S) :
    let d := if b then M.desc1 eS else M.desc0 eS
    let res := Universal.step d (input.map eBit) s
    AROSimInv M eS input S res.1 ((M.branchTM b).step c) ∧
    (∀ q, c.state = some q →
      res.2.map VirtualWord.Native.outputBit =
        ((M.branchTM b).tr q c.inputSymbol c.workTapeSymbols).output) := by
  dsimp only
  set d := if b then M.desc1 eS else M.desc0 eS
  have hd_eq : d = Universal.desc eS eBit (M.branchTM b) := by cases b <;> rfl
  have hD : descLen d ≤ M.descBound eS := by
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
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
  have hstv := step_state_val_le hD (x := input.map eBit) hinv.val_le
  have hcov : ∀ i < k, ((Universal.step d (input.map eBit) s).1.workTapes.getD i .blank).Covered
        (Finset.Icc (-(S : ℤ)) (S : ℤ)) := by
    intro i hi
    obtain ⟨ta, hta⟩ := step_tape d (input.map eBit) s i
    rw [hta]
    have hhd0 : (s.workTapes.getD i .blank).head = c.workTapePos ⟨i, hi⟩ := by
      have := congrArg (fun x => x.workTapePos ⟨i, hi⟩) hinv.toCfg_eq
      simpa [SCfg.toCfg, Cfg.map] using this
    have hhd1 : ((s.workTapes.getD i .blank).apply ta).head =
        ((M.branchTM b).step c).workTapePos ⟨i, hi⟩ := by
      have := congrArg (fun x => x.workTapePos ⟨i, hi⟩) htoCfg
      rw [← hta]
      simpa [SCfg.toCfg, Cfg.map] using this
    have h0_le : (c.workTapePos ⟨i, hi⟩).natAbs ≤ S := AROSM.cfgSpace_le_iff.mp hsp0 ⟨i, hi⟩
    have h1_le : (((M.branchTM b).step c).workTapePos ⟨i, hi⟩).natAbs ≤ S :=
      AROSM.cfgSpace_le_iff.mp hsp1 ⟨i, hi⟩
    refine (hinv.covered i hi).apply ?_ ta ?_
    · rw [Finset.mem_coe, Finset.mem_Icc, hhd0]; omega
    · rw [Finset.mem_coe, Finset.mem_Icc, hhd1]; omega
  refine ⟨⟨hstep.2, htoCfg, hstv.1, hstv.2, hcov⟩, ?_⟩
  intro q hq
  rw [step_of_state hq] at hout_eq
  simp only [Action.apply_output, List.map_append] at hout_eq
  have htoL := List.append_cancel_left hout_eq
  have hopt : (Universal.step d (input.map eBit) s).2 =
      ((M.branchTM b).tr q c.inputSymbol c.workTapeSymbols).output.map eBit := by
    cases h1 : (Universal.step d (input.map eBit) s).2 <;>
      cases h2 : ((M.branchTM b).tr q c.inputSymbol c.workTapeSymbols).output <;>
      simp_all
  rw [hopt, Option.map_map]
  have hid : VirtualWord.Native.outputBit ∘ eBit = id := by
    funext bit; cases bit <;> rfl
  simp [hid]

theorem AROSimInv.stepDet {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (eS : State ↪ ℕ) {input : List Bool} {S : ℕ} {s : SCfg} {c : M.Config input} {q : State}
    (hinv : AROSimInv M eS input S s c) (hq : c.state = some q) (hk : M.kind q = .det)
    (hsp0 : AROSM.cfgSpace c ≤ S) (hsp1 : AROSM.cfgSpace (M.stepDet q c) ≤ S) :
    AROSimInv M eS input S (Universal.step (M.desc0 eS) (input.map eBit) s).1 (M.stepDet q c) ∧
    (Universal.step (M.desc0 eS) (input.map eBit) s).2.map VirtualWord.Native.outputBit =
      (M.trDet q c.inputSymbol c.workTapeSymbols).output := by
  have htr : (M.branchTM false).tr q c.inputSymbol c.workTapeSymbols =
      M.trDet q c.inputSymbol c.workTapeSymbols := by
    simp [AROSM.branchTM, tr_ofTr, hk]
  have heq : (M.branchTM false).step c = M.stepDet q c := by
    rw [step_of_state hq, htr]; rfl
  have h := hinv.step_branchTM M eS false hsp0 (by rwa [heq])
  refine ⟨by simpa [heq] using h.1, ?_⟩
  simpa [htr] using h.2 q hq

theorem AROSimInv.stepBranch {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (eS : State ↪ ℕ) {input : List Bool} {S : ℕ} {s : SCfg} {c : M.Config input} {q : State}
    (hinv : AROSimInv M eS input S s c) (hq : c.state = some q) (hk : M.kind q ≠ .det)
    (b : Bool) (hsp0 : AROSM.cfgSpace c ≤ S) (hsp1 : AROSM.cfgSpace (M.stepBranch q b c) ≤ S) :
    let d := if b then M.desc1 eS else M.desc0 eS
    AROSimInv M eS input S (Universal.step d (input.map eBit) s).1 (M.stepBranch q b c) ∧
    (Universal.step d (input.map eBit) s).2.map VirtualWord.Native.outputBit =
      (M.trBranch q b c.inputSymbol c.workTapeSymbols).output := by
  have htr : (M.branchTM b).tr q c.inputSymbol c.workTapeSymbols =
      M.trBranch q b c.inputSymbol c.workTapeSymbols := by
    cases hkq : M.kind q with
    | det => exact absurd hkq hk
    | exist => simp [AROSM.branchTM, tr_ofTr, hkq]
    | univ => simp [AROSM.branchTM, tr_ofTr, hkq]
  have heq : (M.branchTM b).step c = M.stepBranch q b c := by
    rw [step_of_state hq, htr]; rfl
  have h := hinv.step_branchTM M eS b hsp0 (by rwa [heq])
  refine ⟨by simpa [heq] using h.1, ?_⟩
  simpa [htr] using h.2 q hq

theorem AROSimInv.length_eCfg_le {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (eS : State ↪ ℕ) {input : List Bool} {S : ℕ} {s : SCfg} {c : M.Config input}
    (hinv : AROSimInv M eS input S s c) (hsp : AROSM.cfgSpace c ≤ S) :
    (eCfg s).length ≤ cfgSpaceBound (M.descBound eS) input.length k (k * (2 * S + 1)) := by
  let V : Finset ℤ := Finset.Icc (-(S : ℤ)) (S : ℤ)
  have hVcard : V.card = 2 * S + 1 := by simp only [V, Int.card_Icc]; omega
  have hInv : Inv (M.descBound eS) input.length (S + 1) s := by
    refine ⟨hinv.state_le, ?_, ?_, ?_⟩
    · simpa [List.length_map] using hinv.wellShaped.inputPos_le
    · rw [hinv.wellShaped.length_workTapes]
      change (M.desc0 eS).tapes ≤ M.descBound eS
      exact (tapes_le (M.desc0 eS)).trans (le_max_left _ _)
    · intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have hi' : i < k := by rwa [hinv.wellShaped.length_workTapes] at hi
      have hget : s.workTapes.getD i .blank = s.workTapes[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      have hcov : s.workTapes[i].Covered V := by rw [← hget]; exact hinv.covered i hi'
      have hhd : s.workTapes[i].head = c.workTapePos ⟨i, hi'⟩ := by
        have := congrArg (fun x => x.workTapePos ⟨i, hi'⟩) hinv.toCfg_eq
        simpa [SCfg.toCfg, Cfg.map, ← List.getD_eq_getElem?_getD, hget] using this
      have hhd_le : s.workTapes[i].head.natAbs ≤ S := by
        rw [hhd]; exact AROSM.cfgSpace_le_iff.mp hsp ⟨i, hi'⟩
      have hlen_le : s.workTapes[i].left.length + s.workTapes[i].right.length ≤ V.card := by
        let f : ℕ → ℤ := fun j =>
          if j < s.workTapes[i].left.length then s.workTapes[i].head - 1 - j
          else s.workTapes[i].head + (j - s.workTapes[i].left.length : ℕ)
        have hinj := Finset.card_le_card_of_injOn f
          (s := Finset.range (s.workTapes[i].left.length + s.workTapes[i].right.length)) (t := V)
          (fun j hj => by
            simp only [Finset.coe_range, Set.mem_Iio] at hj
            simp only [Finset.mem_coe, f]
            split_ifs with hlt
            · exact hcov.left j hlt
            · exact hcov.right _ (by omega))
          (fun a ha b hb hab => by
            simp only [Finset.coe_range, Set.mem_Iio, f] at ha hb hab
            split_ifs at hab <;> omega)
        simpa using hinj
      exact ⟨by omega, by rw [hVcard] at hlen_le; omega, hinv.val_le _ ht⟩
  refine length_eCfg_le_of_covered hInv hinv.wellShaped.length_workTapes
    (V := fun _ => V) (fun i hi => hinv.covered i hi) (fun i hi => ?_) ?_
  · have hhd : (s.workTapes.getD i .blank).head = c.workTapePos ⟨i, hi⟩ := by
      have := congrArg (fun x => x.workTapePos ⟨i, hi⟩) hinv.toCfg_eq
      simpa [SCfg.toCfg, Cfg.map] using this
    rw [hhd, hVcard]
    have := AROSM.cfgSpace_le_iff.mp hsp ⟨i, hi⟩
    omega
  · simp [hVcard]

/-! ### `scfgFinalIndex` and its `ComputableInSpace` certificate -/

/-- The nonnegative cell `n` of a zipper `Tape`, computed using unsigned `Nat` arithmetic on
`encIntUnary t.head`. -/
@[expose] def tapeCellNat (t : Tape) (n : ℕ) : Option ℕ :=
  let hbits := encIntUnary t.head
  let mag := hbits.length - 1
  if hbits.headD false then
    t.right.getD (n + mag + 1) none
  else if mag ≤ n then
    t.right.getD (n - mag) none
  else
    t.left.getD (mag - n - 1) none

theorem tapeCellNat_eq (t : Tape) (n : ℕ) :
    tapeCellNat t n = (
  let hbits := encIntUnary t.head
  let mag := hbits.length - 1
  if hbits.headD false then
    t.right.getD (n + mag + 1) none
  else if mag ≤ n then
    t.right.getD (n - mag) none
  else
    t.left.getD (mag - n - 1) none
    ) := rfl

theorem tapeCellNat_eq_cellAt (t : Tape) (n : ℕ) :
    tapeCellNat t n = t.cellAt (n : ℤ) := by
  unfold tapeCellNat Tape.cellAt
  cases h : t.head with
  | ofNat m =>
    have henc : encIntUnary (Int.ofNat m) = false :: List.replicate m true := rfl
    rw [henc]
    simp only [List.length_cons, List.length_replicate, Nat.add_sub_cancel, List.headD_cons,
      Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast, Nat.cast_le]
    split_ifs with hle
    · congr 1
      have : ((n : ℤ) - (m : ℤ)) = ((n - m : ℕ) : ℤ) := by omega
      rw [this, Int.toNat_natCast]
    · congr 1
      have : ((m : ℤ) - (n : ℤ) - 1) = ((m - n - 1 : ℕ) : ℤ) := by omega
      rw [this, Int.toNat_natCast]
  | negSucc m =>
    have henc : encIntUnary (Int.negSucc m) = true :: List.replicate m true := rfl
    have hlt : Int.negSucc m ≤ (n : ℤ) := by omega
    rw [henc]
    simp only [List.length_cons, List.length_replicate, Nat.add_sub_cancel, List.headD_cons,
      ↓reduceIte, hlt]
    have hsub : ((n : ℤ) - Int.negSucc m) = ((n + m + 1 : ℕ) : ℤ) := by omega
    rw [hsub, Int.toNat_natCast]

/-- First nonnegative blank cell on `t : Tape`, bounded by `(encIntUnary t.head).length +
t.right.length`. -/
@[expose] def tapeFirstBlank (t : Tape) : ℕ :=
  let bound := (encIntUnary t.head).length + t.right.length + 1
  (List.range bound).find? (fun n => (tapeCellNat t n).isNone) |>.getD bound

theorem tapeCellNat_none_of_ge (t : Tape) {n : ℕ}
    (hn : (encIntUnary t.head).length + t.right.length ≤ n) :
    tapeCellNat t n = none := by
  rw [tapeCellNat_eq_cellAt, Tape.cellAt]
  have habs : t.head.natAbs ≤ (encIntUnary t.head).length := by
    cases t.head <;> simp
  have hle : t.head ≤ (n : ℤ) := by omega
  simp only [hle, ↓reduceIte]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

theorem tapeFirstBlank_spec (t : Tape) :
    tapeCellNat t (tapeFirstBlank t) = none ∧
    (∀ j < tapeFirstBlank t, (tapeCellNat t j).isSome) ∧
    tapeFirstBlank t ≤ (encIntUnary t.head).length + t.right.length := by
  set bound := (encIntUnary t.head).length + t.right.length + 1
  have hex : ∃ n ∈ List.range bound, (tapeCellNat t n).isNone = true := by
    refine ⟨bound - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [tapeCellNat_none_of_ge t (by omega)]; rfl
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hfb : tapeFirstBlank t = m := by simp [tapeFirstBlank, bound, hm]
  rw [hfb]
  have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hm)
  have hnone : tapeCellNat t m = none := by
    have := List.find?_some hm
    cases h : tapeCellNat t m <;> simp_all
  have hlt : ∀ j < m, (tapeCellNat t j).isSome := by
    intro j hj
    obtain ⟨_, pref, suf, heq, hnot⟩ := List.find?_eq_some_iff_append.mp hm
    have hlt_b : pref.length < bound := by
      have := congrArg List.length heq; simp at this; omega
    have hlen : pref.length = m := by
      have h1 := congrArg (fun l => l[pref.length]?) heq
      rw [List.getElem?_range hlt_b, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero] at h1
      exact Option.some.inj h1
    have hpref_eq : pref = List.range pref.length := by
      have htake := congrArg (List.take pref.length) heq
      rw [List.take_left] at htake
      have htake_r : (List.range bound).take pref.length = List.range pref.length :=
        List.ext_getElem (by simp; omega) fun i h1 h2 => by simp
      rw [htake_r] at htake
      exact htake.symm
    have hj_mem : j ∈ pref := by rw [hpref_eq, List.mem_range]; omega
    have hn := hnot j hj_mem
    cases h : tapeCellNat t j with
    | none => rw [h] at hn; simp at hn
    | some _ => rfl
  refine ⟨hnone, hlt, by omega⟩

/-- Little-endian binary natural decoded from a zipper `Tape`. -/
@[expose] def tapeFinalIndex (t : Tape) : ℕ :=
  AROSM.bitsToNat ((List.range (tapeFirstBlank t)).map fun i =>
    VirtualWord.Native.outputBit ((tapeCellNat t i).getD 0))

theorem tapeFinalIndex_eq (t : Tape) :
    tapeFinalIndex t = (
  AROSM.bitsToNat ((List.range (tapeFirstBlank t)).map fun i =>
    VirtualWord.Native.outputBit ((tapeCellNat t i).getD 0))
    ) := rfl

/-- Little-endian binary natural decoded from work tape `0` of `s : SCfg`. -/
@[expose] def scfgFinalIndex (s : SCfg) : ℕ :=
  tapeFinalIndex (s.workTapes.getD 0 .blank)

theorem scfgFinalIndex_eq (s : SCfg) :
    scfgFinalIndex s = (tapeFinalIndex (s.workTapes.getD 0 .blank)) := rfl

theorem scfgFinalIndex_eq_of_toCfg {k : ℕ} {State : Type} (M : AROSM k State)
    (eS : State ↪ ℕ) {input : List Bool} {s : SCfg} {c : M.Config input}
    (hto : s.toCfg k (input.map eBit) (c.output.map eBit) = c.map eS eBit) :
    scfgFinalIndex s = M.finalIndex c := by
  unfold scfgFinalIndex tapeFinalIndex; simp only [AROSM.finalIndex_unfold_eq]
  congr 1
  set t := s.workTapes.getD 0 .blank
  obtain ⟨hnone, hsome, _⟩ := tapeFirstBlank_spec t
  have hcell : ∀ z : ℤ, t.cellAt z = (c.workTapes ⟨0, M.tapesPos⟩ z).map eBit := by
    intro z
    have h0 := congrArg (fun x => x.workTapes ⟨0, M.tapesPos⟩ z) hto
    simpa [SCfg.toCfg, Cfg.map, t] using h0
  symm
  refine AROSM.tapePrefixBits_eq_of_cells ?_ ?_
  · intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    have hs := hsome i hi
    rw [tapeCellNat_eq_cellAt, hcell (i : ℤ)] at hs ⊢
    cases hc : c.workTapes ⟨0, M.tapesPos⟩ (i : ℤ) with
    | none => simp [hc] at hs
    | some b => cases b <;> rfl
  · simp only [List.length_map, List.length_range]
    rw [tapeCellNat_eq_cellAt, hcell (tapeFirstBlank t : ℤ)] at hnone
    cases hc : c.workTapes ⟨0, M.tapesPos⟩ (tapeFirstBlank t : ℤ) with
    | none => rfl
    | some b => simp [hc] at hnone

theorem AROSimInv.finalIndex_eq {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (eS : State ↪ ℕ) {input : List Bool} {S : ℕ} {s : SCfg} {c : M.Config input}
    (hinv : AROSimInv M eS input S s c) :
    scfgFinalIndex s = M.finalIndex c :=
  scfgFinalIndex_eq_of_toCfg M eS hinv.toCfg_eq

private theorem tapeCellNat_inSpace :
    ComputableInSpace (fun p : Tape × ℕ => tapeCellNat p.1 p.2)
      (encPair eTape encNat) eSym (fun p => (encPair eTape encNat p).length) := by
  have ht := fst eTape encNat
  have hn := snd eTape encNat
  have hheadBits : ComputableInSpace (fun p : Tape × ℕ => encIntUnary p.1.head)
      (encPair eTape encNat) encBits (fun p => (encPair eTape encNat p).length) :=
    (eTape_head_budget ht).of_enc_eq fun _ => rfl
  have hisNeg : ComputableInSpace (fun p : Tape × ℕ => (encIntUnary p.1.head).headD false)
      (encPair eTape encNat) encBool (fun p => (encPair eTape encNat p).length) :=
    budget_comp_linear (of_inO (.of_linear (ListEncoding.headD false))) hheadBits
  have hmag : ComputableInSpace (fun p : Tape × ℕ => (encIntUnary p.1.head).length - 1)
      (encPair eTape encNat) encNat (fun p => (encPair eTape encNat p).length) :=
    budget_natPred (budget_comp_linear (of_inO ComputableInO.lengthNat) hheadBits)
  have hr := eTape_right_budget ht
  have hl := eTape_left_budget ht
  have hget := listGetD_inSpace eSym none
  have hc1 := budget_comp_linear hget
    (budget_prod hr (budget_natSucc (budget_natAdd hn hmag)))
  have hc2 := budget_comp_linear hget (budget_prod hr (budget_natSub hn hmag))
  have hc3 := budget_comp_linear hget (budget_prod hl (budget_natPred (budget_natSub hmag hn)))
  exact (budget_ite hisNeg hc1 (budget_ite (budget_natLe hmag hn) hc2 hc3)).of_enc_eq fun p => by
    unfold tapeCellNat
    by_cases h1 : (encIntUnary p.1.head).headD false = true
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : (encIntUnary p.1.head).length - 1 ≤ p.2 <;>
        simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem tapeFirstBlank_inSpace :
    ComputableInSpace tapeFirstBlank eTape encNat (fun t => (eTape t).length) := by
  let encP := encPair encNat eTape
  let init : Tape → ℕ := fun _ => 0
  let step : ℕ × Tape → Option ℕ := fun p =>
    if (tapeCellNat p.2 p.1).isSome then some (p.1 + 1) else none
  have hinit : ComputableInSpace init eTape encNat (fun _ => 0) := budget_const 0
  have hstep : ComputableInSpace step encP (encOption encNat) (fun p => (encP p).length) := by
    have hn := fst encNat eTape
    have ht := snd encNat eTape
    have hcell := budget_comp_linear tapeCellNat_inSpace (budget_prod ht hn)
    have hsome := budget_optionIsSome hcell
    exact (budget_ite hsome (budget_optionSome (budget_natSucc hn))
      (budget_const none)).of_enc_eq fun _ => rfl
  let Inv (t : Tape) (m r : ℕ) : Prop :=
    r ≤ tapeFirstBlank t ∧ m = tapeFirstBlank t - r
  let B (t : Tape) : ℕ := 4 * (eTape t).length + 4
  have hbound (t : Tape) : tapeFirstBlank t ≤ (eTape t).length := by
    have h3 := (tapeFirstBlank_spec t).2.2
    have hlen_r : t.right.length ≤ (encList eSym t.right).length :=
      length_le_length_encList eSym t.right
    simp only [eTape_apply, length_encPair]
    omega
  have hloop := ComputableInSpace.loopWith_of_invariant (f := tapeFirstBlank) Inv hinit hstep
    (fun t => ⟨tapeFirstBlank t, Nat.zero_le _, by simp [init]⟩)
    (fun t m r r' ⟨hr1, hr2⟩ hst => by
      dsimp only [step] at hst
      split_ifs at hst with hs
      injection hst with hr'
      subst hr'
      have hne : r ≠ tapeFirstBlank t := by
        intro heq; subst heq
        rw [(tapeFirstBlank_spec t).1] at hs; simp at hs
      exact ⟨tapeFirstBlank t - (r + 1), by omega, by omega, rfl⟩)
    (fun t m r ⟨hr1, _⟩ hst => by
      dsimp only [step] at hst
      split_ifs at hst with hs
      by_contra hne
      have hlt : r < tapeFirstBlank t := by omega
      exact hs ((tapeFirstBlank_spec t).2.1 r hlt))
    (B := B)
    (fun t m r ⟨hr1, _⟩ => by
      dsimp only [encP, B]
      simp only [length_encPair]
      have h1 : (encNat r).length ≤ r := by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_two_pow_self
      have h2 := hbound t
      omega)
  refine hloop.weaken (.of_le_linear 5 4 fun t => ?_)
  dsimp only [B]
  have hlg : Nat.log2 (eTape t).length ≤ (eTape t).length := by
    rcases Nat.eq_zero_or_pos (eTape t).length with h0 | hp
    · rw [h0]; simp
    · exact le_of_lt ((Nat.log2_lt hp.ne').2 Nat.lt_two_pow_self)
  omega

private theorem bitsToNat_append_singleton (bs : List Bool) (b : Bool) :
    AROSM.bitsToNat (bs ++ [b]) =
      AROSM.bitsToNat bs + 2 ^ bs.length * (if b then 1 else 0) := by
  induction bs with
  | nil => simp [AROSM.bitsToNat_nil, AROSM.bitsToNat_cons]
  | cons a as ih =>
    simp only [List.cons_append, AROSM.bitsToNat_cons, List.length_cons, ih, pow_succ]
    ring

private theorem tapeFinalIndex_inSpace :
    ComputableInSpace tapeFinalIndex eTape encNat (fun t => (eTape t).length) := by
  let encR := encPair encNat encNat
  let encP := encPair encR eTape
  let init : Tape → ℕ × ℕ := fun t => (tapeFirstBlank t, 0)
  let step : (ℕ × ℕ) × Tape → Option (ℕ × ℕ) := fun p =>
    if p.1.1 = 0 then none
    else
      let i' := p.1.1 - 1
      let b := VirtualWord.Native.outputBit ((tapeCellNat p.2 i').getD 0)
      some (i', p.1.2 + p.1.2 + if b then 1 else 0)
  have hinit : ComputableInSpace init eTape encR (fun t => (eTape t).length) :=
    budget_prod tapeFirstBlank_inSpace (budget_const 0)
  have hstep : ComputableInSpace step encP (encOption encR) (fun p => (encP p).length) := by
    have hr := fst encR eTape
    have hi := fst' hr
    have hacc := snd' hr
    have ht := snd encR eTape
    have hzero := budget_natIsZero hi
    have hi' := budget_natPred hi
    have hcell := budget_comp_linear tapeCellNat_inSpace (budget_prod ht hi')
    have hval := budget_optionGetD 0 hcell
    have hunary : ComputableInSpace (fun n : ℕ => encUnary n) encUnary encBits
        (fun n => (encUnary n).length) :=
      of_inO (.of_eq fun _ => rfl)
    have hbit : ComputableInSpace VirtualWord.Native.outputBit encUnary encBool
        (fun n => (encUnary n).length) := by
      have hempty := budget_comp_linear
        (of_inO (ComputableInDegree.isEmpty (enc₁ := encBool) (enc := encBits)).inO_one) hunary
      refine (budget_finite (encC := encBool) Bool.not hempty).of_enc_eq fun n => ?_
      cases n <;> simp [VirtualWord.Native.outputBit, encUnary_apply]
    have hb := budget_comp_linear hbit hval
    have hadd1 := budget_ite hb (budget_const (encB := encNat) (1 : ℕ))
      (budget_const (encB := encNat) (0 : ℕ))
    have hacc' := budget_natAdd (budget_natAdd hacc hacc) hadd1
    exact (budget_ite hzero (budget_const none)
      (budget_optionSome (budget_prod hi' hacc'))).of_enc_eq fun p => by
      dsimp only [step]
      by_cases h : p.1.1 = 0 <;> simp [h, encR]
  let bitOf (t : Tape) (j : ℕ) : Bool :=
    VirtualWord.Native.outputBit ((tapeCellNat t j).getD 0)
  let Inv (t : Tape) (m : ℕ) (r : ℕ × ℕ) : Prop :=
    r.1 ≤ tapeFirstBlank t ∧ m = r.1 ∧
    r.2 < 2 ^ (tapeFirstBlank t - r.1) ∧
    AROSM.bitsToNat ((List.range r.1).map (bitOf t)) + 2 ^ r.1 * r.2 = tapeFinalIndex t
  let B (t : Tape) : ℕ := 7 * (eTape t).length + 10
  have hfb_le (t : Tape) : tapeFirstBlank t ≤ (eTape t).length := by
    have h3 := (tapeFirstBlank_spec t).2.2
    have hlen_r : t.right.length ≤ (encList eSym t.right).length :=
      length_le_length_encList eSym t.right
    simp only [eTape_apply, length_encPair]
    omega
  have hloop := ComputableInSpace.loopWith_of_invariant
    (f := fun t => (0, tapeFinalIndex t)) Inv hinit hstep
    (fun t => ⟨tapeFirstBlank t, le_rfl, rfl, by simp [init],
      by simp [init, tapeFinalIndex, bitOf]⟩)
    (fun t m r r' ⟨h1, h2, h3, h4⟩ hst => by
      dsimp only [step] at hst
      by_cases h0 : r.1 = 0
      · simp [h0] at hst
      · simp only [h0, ↓reduceIte, Option.some.injEq] at hst
        subst hst
        refine ⟨r.1 - 1, by omega, by omega, rfl, ?_, ?_⟩
        · dsimp only
          have hexp : tapeFirstBlank t - (r.1 - 1) = (tapeFirstBlank t - r.1) + 1 := by omega
          rw [hexp, pow_succ]
          split_ifs <;> omega
        · dsimp only
          have hsucc : r.1 = (r.1 - 1) + 1 := by omega
          rw [← h4]
          conv_rhs => rw [hsucc, List.range_succ, List.map_append, List.map_singleton,
            bitsToNat_append_singleton, List.length_map, List.length_range, pow_succ]
          dsimp only [bitOf]
          split_ifs <;> ring)
    (fun t m r ⟨h1, _, _, h4⟩ hst => by
      dsimp only [step] at hst
      by_cases h0 : r.1 = 0
      · ext
        · exact h0
        · simp only [h0, List.range_zero, List.map_nil, AROSM.bitsToNat_nil, pow_zero, one_mul,
            zero_add] at h4
          exact h4
      · simp [h0] at hst)
    (B := B)
    (fun t m r ⟨h1, _, h3, _⟩ => by
      dsimp only [encP, encR, B]
      simp only [length_encPair]
      have hfb := hfb_le t
      have hr1 : (encNat r.1).length ≤ (eTape t).length := by
        have : (encNat r.1).length ≤ r.1 := by
          rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_two_pow_self
        omega
      have hr2 : (encNat r.2).length ≤ (eTape t).length := by
        have hlt : r.2 < 2 ^ (eTape t).length :=
          lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
        exact hlt
      omega)
  refine (snd' hloop).weaken (.of_le_linear 10 10 fun t => ?_)
  dsimp only [B]
  have hlg : Nat.log2 (eTape t).length ≤ (eTape t).length := by
    rcases Nat.eq_zero_or_pos (eTape t).length with h0 | hp
    · rw [h0]; simp
    · exact le_of_lt ((Nat.log2_lt hp.ne').2 Nat.lt_two_pow_self)
  omega

theorem computableInSpace_scfgFinalIndex :
    ComputableInSpace scfgFinalIndex eCfg encNat (fun s => (eCfg s).length) := by
  have hid := budget_id (enc := eCfg) (.refl _)
  have ht0 := budget_comp_linear (listGetD_inSpace eTape .blank)
    (budget_prod (eCfg_workTapes_budget hid) (budget_const (0 : ℕ)))
  exact (budget_comp_linear tapeFinalIndex_inSpace ht0).of_enc_eq fun _ => rfl


end

end Papers.arxiv_2208_12543
