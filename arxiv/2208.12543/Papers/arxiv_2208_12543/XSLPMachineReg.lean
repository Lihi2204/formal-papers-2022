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

public import Papers.arxiv_2208_12543.XSLPMachineRegCompl
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regularization Lemma (Lemma 9, `lem:regularization`)

Proves unconditional soundness of the 11-mode lockstep regularization program, register-length
bounds, and **`exists_regular_AROSM`** (Lemma 9).
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

section RegProof

variable {k : ℕ} {State α : Type} [Fintype State]
variable (M : AROSM k State) (enc : α ↪ List Bool) (κ : α → ℕ) (f : ℕ → ℕ) (d : ℕ)

/-! ### Unconditional Soundness of `regStep` -/

private theorem reg_sound_aux (a : α) :
    let eS := canonicalStateEmb State
    let S_a := f (κ a) + d * (Nat.log2 (enc a).length + 1)
    let N_a := f (κ a) * (Nat.log2 (enc a).length + 1)
    let Alt_a := f (κ a)
    ∀ {r : RegState} {stk : List Bool} (P : TypedProgTree (regStepOf M enc κ f d a) r stk),
      P.Accepting →
      ∀ {mode h curK aCnt stkCnt altCnt lastPol : ℕ} {s : SCfg} {c : M.Config (enc a)},
        r = mkReg mode h curK s aCnt stkCnt altCnt lastPol S_a N_a Alt_a →
        mode ∈ ({2, 3, 4, 5, 6, 7} : Finset ℕ) →
        stk = [true, false] ++ c.output →
        stkCnt = c.output.length →
        AROSimInv M eS (enc a) S_a s c →
        AROSM.cfgSpace c ≤ S_a →
        c.output.length ≤ N_a →
        aCnt ≤ N_a →
        altCnt ≤ Alt_a →
        (mode ≠ 3 →
          ∃ T : ForallCompTree M (enc a) c, T.Accepting ∧
            T.workingSpace ≤ S_a ∧
            T.stackSize ≤ N_a ∧
            aCnt + T.nondeterminism ≤ N_a ∧
            T.conondeterminism ≤ (if mode = 4 then h + 1 else h) ∧
            altCnt + T.alternationAux (polOfNat lastPol) ≤ Alt_a) ∧
        (mode = 3 → ∀ {q : State}, c.state = some q → M.kind q = .univ →
          altCnt + (if lastPol = 2 then 0 else 1) ≤ Alt_a →
          ∃ Tr : ForallCompTree M (enc a) (M.stepBranch q true c), Tr.Accepting ∧
            Tr.workingSpace ≤ S_a ∧
            Tr.stackSize ≤ N_a ∧
            aCnt + Tr.nondeterminism ≤ N_a ∧
            Tr.conondeterminism ≤ h ∧
            (altCnt + if lastPol = 2 then 0 else 1) + Tr.alternationAux (some true) ≤ Alt_a) := by
  dsimp only
  set eS := canonicalStateEmb State
  set S_a := f (κ a) + d * (Nat.log2 (enc a).length + 1)
  set N_a := f (κ a) * (Nat.log2 (enc a).length + 1)
  set Alt_a := f (κ a)
  intro r stk P
  induction P with
  | @halt r stk idx hcmd =>
    intro hacc mode h curK aCnt stkCnt altCnt lastPol s c hr hmode hstk hstkc hinv hsp hst ha halt
    subst hr hstk hstkc
    have hidx_ne1 : idx ≠ 1 := by
      intro h1; subst h1; simp [TypedProgTree.Accepting_halt] at hacc
    have hscfg : scfgSpace s ≤ S_a := by rw [hinv.scfgSpace_eq M eS]; exact hsp
    have hne3 : mode ≠ 3 := by
      intro h3; subst h3; simp [regStep_eq, regStepCore_some, mkReg_eq] at hcmd
    refine ⟨fun _ => ?_, fun h3 => absurd h3 hne3⟩
    have hfin : c.state = none ∧ idx = scfgFinalIndex s + 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmode
      rcases hmode with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst, ha, halt, decide_true,
          Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_one] at hcmd
        cases hs_st : s.state with
        | none => simp [hs_st] at hcmd; split_ifs at hcmd
        | some st =>
          simp only [hs_st] at hcmd
          cases hk : M.kindOfNat (canonicalStateEmb State) st with
          | det => simp [hk] at hcmd
          | exist => simp [hk] at hcmd; split_ifs at hcmd
          | univ =>
            simp only [hk] at hcmd
            split_ifs at hcmd <;> (injection hcmd with hi; exact absurd hi.symm hidx_ne1)
      · exact absurd rfl hne3
      · simp [regStep_eq, regStepCore_some, mkReg_eq] at hcmd
      · simp only [regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst, ha, halt, decide_true,
          Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_one,
          Nat.reduceEqDiff] at hcmd
        by_cases hk1 : curK ≤ 1
        · simp only [hk1, ↓reduceIte] at hcmd
          cases hs_st : s.state with
          | none =>
            simp only [hs_st] at hcmd; injection hcmd with hi
            have hc0 : c.state = none := by
              have h1 := congrArg Cfg.state hinv.toCfg_eq
              simp only [SCfg.toCfg, Cfg.map, hs_st] at h1
              cases hc : c.state with | none => rfl | some _ => rw [hc] at h1; simp at h1
            exact ⟨hc0, hi.symm⟩
          | some st =>
            simp only [hs_st] at hcmd
            cases hk : M.kindOfNat (canonicalStateEmb State) st with
            | det => simp [hk] at hcmd; exact absurd hcmd.symm hidx_ne1
            | univ => simp [hk] at hcmd; exact absurd hcmd.symm hidx_ne1
            | exist =>
              simp only [hk] at hcmd
              split_ifs at hcmd <;> (injection hcmd with hi; exact absurd hi.symm hidx_ne1)
        · simp only [hk1, ↓reduceIte] at hcmd
          cases hs_st : s.state with
          | none => simp [hs_st] at hcmd
          | some st =>
            simp only [hs_st] at hcmd
            cases hk : M.kindOfNat (canonicalStateEmb State) st with
            | det => simp [hk] at hcmd; exact absurd hcmd.symm hidx_ne1
            | univ => simp [hk] at hcmd; exact absurd hcmd.symm hidx_ne1
            | exist =>
              simp only [hk] at hcmd
              split_ifs at hcmd <;> (injection hcmd with hi; exact absurd hi.symm hidx_ne1)
      · simp only [regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst, ha, halt, decide_true,
          Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_one,
          Nat.reduceEqDiff] at hcmd
        cases hs_st : s.state with
        | none =>
          simp only [hs_st] at hcmd; injection hcmd with hi
          have hc0 : c.state = none := by
            have h1 := congrArg Cfg.state hinv.toCfg_eq
            simp only [SCfg.toCfg, Cfg.map, hs_st] at h1
            cases hc : c.state with | none => rfl | some _ => rw [hc] at h1; simp at h1
          exact ⟨hc0, hi.symm⟩
        | some st =>
          simp only [hs_st] at hcmd
          cases hk : M.kindOfNat (canonicalStateEmb State) st with
          | det => simp [hk] at hcmd
          | univ => simp [hk] at hcmd; exact absurd hcmd.symm hidx_ne1
          | exist =>
            simp only [hk] at hcmd
            split_ifs at hcmd <;> (injection hcmd with hi; exact absurd hi.symm hidx_ne1)
      · simp only [regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst, ha, halt, decide_true,
          Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_one,
          Nat.reduceEqDiff] at hcmd
        cases hs_st : s.state with
        | none => simp [hs_st] at hcmd
        | some st =>
          simp only [hs_st] at hcmd
          cases hk : M.kindOfNat (canonicalStateEmb State) st with
          | det => simp [hk] at hcmd
          | univ => simp [hk] at hcmd
          | exist =>
            simp only [hk] at hcmd
            split_ifs at hcmd <;> (injection hcmd with hi; exact absurd hi.symm hidx_ne1)
    obtain ⟨hc0, rfl⟩ := hfin
    refine ⟨.leaf hc0, ⟨hc0, ?_⟩, hsp, hst, by simp [ForallCompTree.nondeterminism_leaf, ha],
      by simp [ForallCompTree.conondeterminism_leaf
        ], by simp [ForallCompTree.alternationAux_leaf, halt]⟩
    simp only [TypedProgTree.Accepting_halt] at hacc
    rw [hinv.finalIndex_eq M eS] at hacc
    have h2 : ([true, false] ++ c.output).getD (M.finalIndex c + 2) false =
        c.output.getD (M.finalIndex c) false := by
      simp [List.getD_eq_getElem?_getD]
    exact h2 ▸ hacc
  | @det r stk p next hcmd ch ih =>
    intro hacc mode h curK aCnt stkCnt altCnt lastPol s c hr hmode hstk hstkc hinv hsp hst ha halt
    subst hr hstk hstkc
    have hscfg : scfgSpace s ≤ S_a := by rw [hinv.scfgSpace_eq M eS]; exact hsp
    have hsym : VirtualWord.Native.input s ((enc a)[s.inputPos - 1]?) =
        inputSymbol ((enc a).map eBit) s.inputPos := by
      simpa [VirtualWord.Native.machine, QueryMachine.read, List.head?_drop] using
        VirtualWord.Native.input_read (M.desc0 eS) (enc a) s
    have hne3 : mode ≠ 3 := by
      intro h3; subst h3; simp [regStep_eq, regStepCore_some, mkReg_eq] at hcmd
    refine ⟨fun _ => ?_, fun h3 => absurd h3 hne3⟩
    -- Common helper for deterministic step in modes 2, 6, 7
    have hDetCommon : ∀ {q : State} (hc : c.state = some q) (hkq : M.kind q = .det)
        (mNext kNext : ℕ), mNext ∈ ({2, 6, 7} : Finset ℕ) →
        p = (Universal.step (M.desc0 eS) ((enc a).map eBit) s).2.map VirtualWord.Native.outputBit →
        next = mkReg mNext h kNext (Universal.step (M.desc0 eS) ((enc a).map eBit) s).1 aCnt
          (c.output.length + if p.isSome then 1 else 0) altCnt lastPol S_a N_a Alt_a →
        ∃ T : ForallCompTree M (enc a) c, T.Accepting ∧ T.workingSpace ≤ S_a ∧ T.stackSize ≤ N_a ∧
          aCnt + T.nondeterminism ≤ N_a ∧ T.conondeterminism ≤ h ∧
          altCnt + T.alternationAux (polOfNat lastPol) ≤ Alt_a := by
      intro q hc hkq mNext kNext hmNext hp hnx
      set res := Universal.step (M.desc0 eS) ((enc a).map eBit) s
      have htr : (M.branchTM false).step c = M.stepDet q c := by
        rw [step_of_state hc]; simp [AROSM.branchTM_eq, tr_ofTr, hkq]; rfl
      have hsp1_eq : scfgSpace res.1 = AROSM.cfgSpace (M.stepDet q c) := by
        rw [← htr]; exact hinv.step_branchTM_scfgSpace_eq M eS false
      have hok_next : scfgSpace res.1 ≤ S_a ∧
          c.output.length + (if p.isSome then 1 else 0) ≤ N_a := by
        by_contra hbad
        have hfail : regStepOf M enc κ f d a next = .halt 1 := by
          rw [hnx]
          have hdec : (decide (scfgSpace res.1 ≤ S_a) &&
              decide (c.output.length + (if p.isSome then 1 else 0) ≤ N_a) &&
              decide (aCnt ≤ N_a) && decide (altCnt ≤ Alt_a)) = false := by
            by_cases h1 : scfgSpace res.1 ≤ S_a <;>
            by_cases h2 : c.output.length + (if p.isSome then 1 else 0) ≤ N_a <;>
              simp [h1, h2] at hbad ⊢
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmNext
          rcases hmNext with rfl | rfl | rfl
          · simp only [regStep_eq, regStepCore_some, mkReg_eq, hdec, Bool.not_false, ↓reduceIte,
              OfNat.ofNat_ne_one]
          · simp only [regStep_eq, regStepCore_some, mkReg_eq, hdec, Bool.not_false, ↓reduceIte,
              OfNat.ofNat_ne_one, Nat.reduceEqDiff]
          · simp only [regStep_eq, regStepCore_some, mkReg_eq, hdec, Bool.not_false, ↓reduceIte,
              OfNat.ofNat_ne_one, Nat.reduceEqDiff]
        cases ch with
        | halt h' =>
          rw [hfail] at h'; injection h' with hi; subst hi
          simp [TypedProgTree.Accepting_halt, TypedProgTree.Accepting_det] at hacc
        | det h' _ | exist h' _ _ | univ h' _ _ => rw [hfail] at h'; cases h'
      have hsp1 : AROSM.cfgSpace (M.stepDet q c) ≤ S_a := by rw [← hsp1_eq]; exact hok_next.1
      obtain ⟨hinv', hout'⟩ := hinv.stepDet M eS hc hkq hsp hsp1
      have hcout : c.output ++ p.toList = (M.stepDet q c).output := by rw [hp, hout']; rfl
      have hstkc' : c.output.length + (if p.isSome then 1 else 0) =
        (M.stepDet q c).output.length := by
        rw [← hcout, List.length_append]; cases p <;> simp
      have hm_mem : mNext ∈ ({2, 3, 4, 5, 6, 7} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmNext ⊢; tauto
      have hm_ne3 : mNext ≠ 3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmNext; omega
      have hm_ne4 : mNext ≠ 4 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmNext; omega
      obtain ⟨Tch, t1, t2, t3, t4, t5, t6⟩ := (ih hacc (hnx.trans (by rw [hstkc'])) hm_mem
        (by rw [← hcout, List.append_assoc]) rfl hinv' hsp1
        (by rw [← hstkc']; exact hok_next.2) ha halt).1 hm_ne3
      simp only [hm_ne4, ↓reduceIte] at t5
      exact ⟨.det hc hkq Tch, t1, max_le hsp t2, max_le hst t3, t4, t5, t6⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmode
    rcases hmode with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst, ha, halt, decide_true,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_one] at hcmd
      cases hc : c.state with
      | none =>
        have hs0 : s.state = none := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hc, Option.map_none] at this; exact this
        simp only [hs0] at hcmd; split_ifs at hcmd
      | some q =>
        have hst' : s.state = some (eS q) := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hc, Option.map_some] at this; exact this
        simp only [hst', eS, AROSM.kindOfNat_apply] at hcmd
        cases hkq : M.kind q with
        | exist => simp [hkq] at hcmd; split_ifs at hcmd
        | univ => simp [hkq] at hcmd; split_ifs at hcmd
        | det =>
          simp only [hkq, hsym, ← step_eq_stepWith] at hcmd
          injection hcmd with hp hnx
          exact hDetCommon hc hkq 2 curK (by simp) hp.symm
            (hnx.symm.trans (by simp only [mkReg_eq, eS, hp]))
    · exact absurd rfl hne3
    · simp [regStep_eq, regStepCore_some, mkReg_eq] at hcmd
    · simp only [regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst, ha, halt, decide_true,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_one,
        Nat.reduceEqDiff] at hcmd
      by_cases hk1 : curK ≤ 1
      · simp only [hk1, ↓reduceIte] at hcmd
        cases hs_st : s.state with
        | none => simp [hs_st] at hcmd
        | some st =>
          simp only [hs_st] at hcmd
          cases hk : M.kindOfNat (canonicalStateEmb State) st <;> simp [hk] at hcmd
          split_ifs at hcmd
      · simp only [hk1, ↓reduceIte] at hcmd
        cases hs_st : s.state with
        | none => simp [hs_st] at hcmd
        | some st =>
          simp only [hs_st] at hcmd
          cases hk : M.kindOfNat (canonicalStateEmb State) st <;> simp [hk] at hcmd
          split_ifs at hcmd
    · simp only [regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst, ha, halt, decide_true,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_one,
        Nat.reduceEqDiff] at hcmd
      cases hc : c.state with
      | none =>
        have hs0 : s.state = none := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hc, Option.map_none] at this; exact this
        simp [hs0] at hcmd
      | some q =>
        have hst' : s.state = some (eS q) := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hc, Option.map_some] at this; exact this
        simp only [hst', eS, AROSM.kindOfNat_apply] at hcmd
        cases hkq : M.kind q with
        | exist => simp [hkq] at hcmd; split_ifs at hcmd
        | univ => simp [hkq] at hcmd
        | det =>
          simp only [hkq, hsym, ← step_eq_stepWith] at hcmd
          injection hcmd with hp hnx
          exact hDetCommon hc hkq 6 1 (by simp) hp.symm
            (hnx.symm.trans (by simp only [mkReg_eq, eS, hp]))
    · simp only [regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst, ha, halt, decide_true,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_one,
        Nat.reduceEqDiff] at hcmd
      cases hc : c.state with
      | none =>
        have hs0 : s.state = none := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hc, Option.map_none] at this; exact this
        simp only [hs0] at hcmd; injection hcmd with hp hnx; subst hp
        exact (ih hacc hnx.symm (by simp) (by simp) rfl hinv hsp hst ha halt).1 (by omega)
      | some q =>
        have hst' : s.state = some (eS q) := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hc, Option.map_some] at this; exact this
        simp only [hst', eS, AROSM.kindOfNat_apply] at hcmd
        cases hkq : M.kind q with
        | exist => simp [hkq] at hcmd; split_ifs at hcmd
        | univ =>
          simp only [hkq] at hcmd; injection hcmd with hp hnx; subst hp
          exact (ih hacc hnx.symm (by simp) (by simp) rfl hinv hsp hst ha halt).1 (by omega)
        | det =>
          simp only [hkq, hsym, ← step_eq_stepWith] at hcmd
          injection hcmd with hp hnx
          exact hDetCommon hc hkq 7 curK (by simp) hp.symm
            (hnx.symm.trans (by simp only [mkReg_eq, eS, hp]))
  | @exist r stk p0 p1 r0 r1 hcmd b ch ih =>
    intro hacc mode h curK aCnt stkCnt altCnt lastPol s c hr hmode hstk hstkc hinv hsp hst ha halt
    subst hr hstk hstkc
    have hscfg : scfgSpace s ≤ S_a := by rw [hinv.scfgSpace_eq M eS]; exact hsp
    have hsym : VirtualWord.Native.input s ((enc a)[s.inputPos - 1]?) =
        inputSymbol ((enc a).map eBit) s.inputPos := by
      simpa [VirtualWord.Native.machine, QueryMachine.read, List.head?_drop] using
        VirtualWord.Native.input_read (M.desc0 eS) (enc a) s
    have hne3 : mode ≠ 3 := by
      intro h3; subst h3; simp [regStep_eq, regStepCore_some, mkReg_eq] at hcmd
    refine ⟨fun _ => ?_, fun h3 => absurd h3 hne3⟩
    have hExCommon : ∀ {q : State} (hc : c.state = some q) (hkq : M.kind q = .exist)
        (mNext kNext : ℕ), mNext ∈ ({6, 7} : Finset ℕ) →
        aCnt + 1 ≤ N_a →
        altCnt + (if lastPol = 1 then 0 else 1) ≤ Alt_a →
        p0 = (Universal.step (M.desc0 eS) ((enc a).map eBit) s).2.map VirtualWord.Native.outputBit →
        p1 = (Universal.step (M.desc1 eS) ((enc a).map eBit) s).2.map VirtualWord.Native.outputBit →
        r0 = mkReg mNext h kNext (Universal.step (M.desc0 eS) ((enc a).map eBit) s).1 (aCnt + 1)
          (c.output.length + if p0.isSome then 1 else 0)
          (altCnt + if lastPol = 1 then 0 else 1) 1 S_a N_a Alt_a →
        r1 = mkReg mNext h kNext (Universal.step (M.desc1 eS) ((enc a).map eBit) s).1 (aCnt + 1)
          (c.output.length + if p1.isSome then 1 else 0)
          (altCnt + if lastPol = 1 then 0 else 1) 1 S_a N_a Alt_a →
        ∃ T : ForallCompTree M (enc a) c, T.Accepting ∧ T.workingSpace ≤ S_a ∧ T.stackSize ≤ N_a ∧
          aCnt + T.nondeterminism ≤ N_a ∧ T.conondeterminism ≤ h ∧
          altCnt + T.alternationAux (polOfNat lastPol) ≤ Alt_a := by
      intro q hc hkq mNext kNext hmNext ha1 halt' hp0 hp1 hr0 hr1
      let rb := if b then r1 else r0
      let pb := if b then p1 else p0
      set stepb := Universal.step (if b then M.desc1 eS else M.desc0 eS) ((enc a).map eBit) s
      set alt' := altCnt + if lastPol = 1 then 0 else 1
      have hpb_eq : pb = stepb.2.map VirtualWord.Native.outputBit := by
        cases b <;> simp [pb, stepb, hp0, hp1]
      have hrb_eq : rb = mkReg mNext h kNext stepb.1 (aCnt + 1)
          (c.output.length + if pb.isSome then 1 else 0) alt' 1 S_a N_a Alt_a := by
        cases b <;> simp [rb, pb, stepb, alt', hr0, hr1]
      have htr : (M.branchTM b).step c = M.stepBranch q b c := by
        rw [step_of_state hc]; simp [AROSM.branchTM_eq, tr_ofTr, hkq]; rfl
      have hsp1_eq : scfgSpace stepb.1 = AROSM.cfgSpace (M.stepBranch q b c) := by
        rw [← htr]; exact hinv.step_branchTM_scfgSpace_eq M eS b
      have hok_next : scfgSpace stepb.1 ≤ S_a ∧
        c.output.length + (if pb.isSome then 1 else 0) ≤ N_a := by
        by_contra hbad
        have hfail : regStepOf M enc κ f d a rb = .halt 1 := by
          rw [hrb_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmNext
          have hdec : (decide (scfgSpace stepb.1 ≤ S_a) &&
              decide (c.output.length + (if pb.isSome then 1 else 0) ≤ N_a) &&
              decide (aCnt + 1 ≤ N_a) && decide (alt' ≤ Alt_a)) = false := by
            by_cases h1 : scfgSpace stepb.1 ≤ S_a <;>
            by_cases h2 : c.output.length + (if pb.isSome then 1 else 0) ≤ N_a <;>
              simp [h1, h2] at hbad ⊢
          rcases hmNext with rfl | rfl <;>
            simp only [regStep_eq, regStepCore_some, mkReg_eq, hdec, Bool.not_false, ↓reduceIte,
              OfNat.ofNat_ne_one, Nat.reduceEqDiff]
        cases ch with
        | halt h' =>
          rw [hfail] at h'; injection h' with hi; subst hi
          simp [TypedProgTree.Accepting_halt, TypedProgTree.Accepting_exist, List.getD] at hacc
        | det h' _ | exist h' _ _ | univ h' _ _ => rw [hfail] at h'; cases h'
      have hsp1 : AROSM.cfgSpace (M.stepBranch q b c) ≤ S_a := by rw [← hsp1_eq]; exact hok_next.1
      obtain ⟨hinv', hout'⟩ := hinv.stepBranch M eS hc (by rw [hkq]; simp) b hsp hsp1
      have hcout : c.output ++ pb.toList = (M.stepBranch q b c).output := by
        rw [hpb_eq, hout']; rfl
      have hstkc' : c.output.length + (if pb.isSome then 1 else 0) =
        (M.stepBranch q b c).output.length := by
        rw [← hcout, List.length_append]; cases pb <;> simp
      have hm_mem : mNext ∈ ({2, 3, 4, 5, 6, 7} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmNext ⊢; tauto
      have hm_ne3 : mNext ≠ 3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmNext; omega
      have hm_ne4 : mNext ≠ 4 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmNext; omega
      obtain ⟨Tch, t1, t2, t3, t4, t5, t6⟩ := (ih hacc (hrb_eq.trans (by rw [hstkc'])) hm_mem
        (by rw [← hcout, List.append_assoc]) rfl hinv' hsp1 (by rw [← hstkc']; exact hok_next.2)
        ha1 halt').1 hm_ne3
      simp only [hm_ne4, ↓reduceIte] at t5
      refine ⟨.exist hc hkq b Tch, t1, max_le hsp t2, max_le hst t3,
        by simp [ForallCompTree.nondeterminism_exist]; omega, t5, ?_⟩
      simp only [ForallCompTree.alternationAux_exist, ← polOfNat_alt_exist]
      dsimp only [alt'] at t6; simp only [polOfNat_one] at t6
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmode
    rcases hmode with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst, ha, halt, decide_true,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_one] at hcmd
      cases hs_st : s.state with
      | none => simp [hs_st] at hcmd; split_ifs at hcmd
      | some st =>
        simp only [hs_st] at hcmd
        cases hk : M.kindOfNat (canonicalStateEmb State) st <;> simp only [hk] at hcmd
        · cases hcmd
        · split_ifs at hcmd
        · split_ifs at hcmd
    · exact absurd rfl hne3
    · simp [regStep_eq, regStepCore_some, mkReg_eq] at hcmd
    · simp only [regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst, ha, halt, decide_true,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_one,
        Nat.reduceEqDiff] at hcmd
      cases hc : c.state with
      | none =>
        have hs0 : s.state = none := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hc, Option.map_none] at this; exact this
        simp only [hs0] at hcmd
        by_cases hk1 : curK ≤ 1
        · simp only [hk1, ↓reduceIte] at hcmd; cases hcmd
        · simp only [hk1, ↓reduceIte] at hcmd
          injection hcmd with hp0 hr0 hp1 hr1
          have hrb : (if b then r1 else r0) =
              mkReg 2 h curK s aCnt c.output.length altCnt lastPol S_a N_a Alt_a := by
            cases b
            · exact hr0.symm
            · exact hr1.symm
          have hpb : (if b then p1 else p0) = none := by
            cases b
            · exact hp0.symm
            · exact hp1.symm
          exact (ih hacc hrb (by simp) (by simp [hpb]) rfl hinv hsp hst ha halt).1 (by omega)
      | some q =>
        have hst' : s.state = some (eS q) := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hc, Option.map_some] at this; exact this
        simp only [hst', eS, AROSM.kindOfNat_apply] at hcmd
        cases hkq : M.kind q with
        | det => by_cases hk1 : curK ≤ 1 <;> simp [hk1, hkq] at hcmd
        | univ => by_cases hk1 : curK ≤ 1 <;> simp [hk1, hkq] at hcmd
        | exist =>
          simp only [hkq, hsym, ← step_eq_stepWith] at hcmd
          by_cases hk1 : curK ≤ 1
          · simp only [hk1, ↓reduceIte] at hcmd
            by_cases hfail : aCnt + 1 > N_a ∨ altCnt + (if lastPol = 1 then 0 else 1) > Alt_a
            · simp only [hfail, ↓reduceIte] at hcmd; cases hcmd
            · simp only [hfail, ↓reduceIte] at hcmd
              injection hcmd with hp0 hr0 hp1 hr1
              exact hExCommon hc hkq 6 1 (by simp) (by omega) (by omega) hp0.symm hp1.symm
                (hr0.symm.trans (by simp only [mkReg_eq, eS, hp0]))
                (hr1.symm.trans (by simp only [mkReg_eq, eS, hp1]))
          · simp only [hk1, ↓reduceIte] at hcmd
            by_cases hfail : aCnt + 1 > N_a ∨ altCnt + (if lastPol = 1 then 0 else 1) > Alt_a
            · simp only [hfail, ↓reduceIte] at hcmd; cases hcmd
            · simp only [hfail, ↓reduceIte] at hcmd
              injection hcmd with hp0 hr0 hp1 hr1
              exact hExCommon hc hkq 7 curK (by simp) (by omega) (by omega) hp0.symm hp1.symm
                (hr0.symm.trans (by simp only [mkReg_eq, eS, hp0]))
                (hr1.symm.trans (by simp only [mkReg_eq, eS, hp1]))
    · simp only [regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst, ha, halt, decide_true,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_one,
        Nat.reduceEqDiff] at hcmd
      cases hc : c.state with
      | none =>
        have hs0 : s.state = none := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hc, Option.map_none] at this; exact this
        simp [hs0] at hcmd
      | some q =>
        have hst' : s.state = some (eS q) := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hc, Option.map_some] at this; exact this
        simp only [hst', eS, AROSM.kindOfNat_apply] at hcmd
        cases hkq : M.kind q with
        | det => simp [hkq] at hcmd
        | univ => simp [hkq] at hcmd
        | exist =>
          simp only [hkq, hsym, ← step_eq_stepWith] at hcmd
          by_cases hfail : aCnt + 1 > N_a ∨ altCnt + (if lastPol = 1 then 0 else 1) > Alt_a
          · simp only [hfail, ↓reduceIte] at hcmd; cases hcmd
          · simp only [hfail, ↓reduceIte] at hcmd
            injection hcmd with hp0 hr0 hp1 hr1
            exact hExCommon hc hkq 6 1 (by simp) (by omega) (by omega) hp0.symm hp1.symm
              (hr0.symm.trans (by simp only [mkReg_eq, eS, hp0]))
              (hr1.symm.trans (by simp only [mkReg_eq, eS, hp1]))
    · simp only [regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst, ha, halt, decide_true,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_one,
        Nat.reduceEqDiff] at hcmd
      cases hc : c.state with
      | none =>
        have hs0 : s.state = none := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hc, Option.map_none] at this; exact this
        simp [hs0] at hcmd
      | some q =>
        have hst' : s.state = some (eS q) := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hc, Option.map_some] at this; exact this
        simp only [hst', eS, AROSM.kindOfNat_apply] at hcmd
        cases hkq : M.kind q with
        | det => simp [hkq] at hcmd
        | univ => simp [hkq] at hcmd
        | exist =>
          simp only [hkq, hsym, ← step_eq_stepWith] at hcmd
          by_cases hfail : aCnt + 1 > N_a ∨ altCnt + (if lastPol = 1 then 0 else 1) > Alt_a
          · simp only [hfail, ↓reduceIte] at hcmd; cases hcmd
          · simp only [hfail, ↓reduceIte] at hcmd
            injection hcmd with hp0 hr0 hp1 hr1
            exact hExCommon hc hkq 7 curK (by simp) (by omega) (by omega) hp0.symm hp1.symm
              (hr0.symm.trans (by simp only [mkReg_eq, eS, hp0]))
              (hr1.symm.trans (by simp only [mkReg_eq, eS, hp1]))
  | @univ r stk p0 p1 r0 r1 hcmd Pl Pr ihl ihr =>
    intro hacc mode h curK aCnt stkCnt altCnt lastPol s c hr hmode hstk hstkc hinv hsp hst ha halt
    subst hr hstk hstkc
    have hscfg : scfgSpace s ≤ S_a := by rw [hinv.scfgSpace_eq M eS]; exact hsp
    have hsym : VirtualWord.Native.input s ((enc a)[s.inputPos - 1]?) =
        inputSymbol ((enc a).map eBit) s.inputPos := by
      simpa [VirtualWord.Native.machine, QueryMachine.read, List.head?_drop] using
        VirtualWord.Native.input_read (M.desc0 eS) (enc a) s
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmode
    rcases hmode with rfl | rfl | rfl | rfl | rfl | rfl
    · -- mode 2
      refine ⟨fun _ => ?_, fun h3 => by omega⟩
      simp only [regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst, ha, halt, decide_true,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_one] at hcmd
      cases hc : c.state with
      | none =>
        have hs0 : s.state = none := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hc, Option.map_none] at this; exact this
        simp only [hs0] at hcmd
        split_ifs at hcmd with hh0
        · injection hcmd with hp0 hr0 _ _; subst hp0
          obtain ⟨T, t1, t2, t3, t4, t5, t6⟩ := (ihl hacc.1 hr0.symm (by simp) (by simp) rfl hinv
            hsp hst ha halt).1 (by omega)
          exact ⟨T, t1, t2, t3, t4, by simp at t5 ⊢; omega, t6⟩
        · injection hcmd with _ _ hp1 hr1; subst hp1
          obtain ⟨T, t1, t2, t3, t4, t5, t6⟩ := (ihr hacc.2 hr1.symm (by simp) (by simp) rfl hinv
            hsp hst ha halt).1 (by omega)
          simp only [↓reduceIte] at t5
          exact ⟨T, t1, t2, t3, t4, by simp; omega, t6⟩
      | some q =>
        have hst' : s.state = some (eS q) := by
          have := congrArg Cfg.state hinv.toCfg_eq
          simp only [SCfg.toCfg, Cfg.map, hc, Option.map_some] at this; exact this
        simp only [hst', eS, AROSM.kindOfNat_apply] at hcmd
        cases hkq : M.kind q with
        | det => simp [hkq] at hcmd
        | exist =>
          simp only [hkq] at hcmd
          split_ifs at hcmd with hh0
          · injection hcmd with hp0 hr0 _ _; subst hp0
            obtain ⟨T, t1, t2, t3, t4, t5, t6⟩ := (ihl hacc.1 hr0.symm (by simp) (by simp) rfl hinv
              hsp hst ha halt).1 (by omega)
            exact ⟨T, t1, t2, t3, t4, by simp at t5 ⊢; omega, t6⟩
          · injection hcmd with _ _ hp1 hr1; subst hp1
            obtain ⟨T, t1, t2, t3, t4, t5, t6⟩ := (ihr hacc.2 hr1.symm (by simp) (by simp) rfl hinv
              hsp hst ha halt).1 (by omega)
            simp only [↓reduceIte] at t5
            exact ⟨T, t1, t2, t3, t4, by simp; omega, t6⟩
        | univ =>
          simp only [hkq, hsym, ← step_eq_stepWith] at hcmd
          by_cases hfail : h = 0 ∨ altCnt + (if lastPol = 2 then 0 else 1) > Alt_a
          · simp only [hfail, ↓reduceIte] at hcmd; cases hcmd
          · simp only [hfail, ↓reduceIte] at hcmd
            injection hcmd with hp0 hr0 hp1 hr1; subst hp1
            have hh_pos : 1 ≤ h := by omega
            set alt' := altCnt + if lastPol = 2 then 0 else 1
            have halt'_le : alt' ≤ Alt_a := by dsimp only [alt']; omega
            set res0 := Universal.step (M.desc0 eS) ((enc a).map eBit) s
            have htr0 : (M.branchTM false).step c = M.stepBranch q false c := by
              rw [step_of_state hc]; simp [AROSM.branchTM_eq, tr_ofTr, hkq]; rfl
            have hsp0_eq : scfgSpace res0.1 = AROSM.cfgSpace (M.stepBranch q false c) := by
              rw [← htr0]; exact hinv.step_branchTM_scfgSpace_eq M eS false
            have hok0 : scfgSpace res0.1 ≤ S_a ∧
                c.output.length + (if p0.isSome then 1 else 0) ≤ N_a := by
              by_contra hbad
              have hfail0 : regStepOf M enc κ f d a r0 = .halt 1 := by
                have hr0' : r0 = mkReg 2 (h - 1) curK res0.1 aCnt
                    (c.output.length + if p0.isSome then 1 else 0) alt' 2 S_a N_a Alt_a :=
                  hr0.symm.trans (by simp only [mkReg_eq, eS, hp0, res0, alt'])
                rw [hr0']
                have hdec : (decide (scfgSpace res0.1 ≤ S_a) &&
                    decide (c.output.length + (if p0.isSome then 1 else 0) ≤ N_a) &&
                    decide (aCnt ≤ N_a) && decide (alt' ≤ Alt_a)) = false := by
                  by_cases h1 : scfgSpace res0.1 ≤ S_a <;>
                  by_cases h2 : c.output.length + (if p0.isSome then 1 else 0) ≤ N_a <;>
                    simp [h1, h2] at hbad ⊢
                simp only [regStep_eq, regStepCore_some, mkReg_eq, hdec,
                  Bool.not_false, ↓reduceIte, OfNat.ofNat_ne_one]
              cases Pl with
              | halt h' =>
                rw [hfail0] at h'; injection h' with hi; subst hi
                simp [TypedProgTree.Accepting_halt, TypedProgTree.Accepting_univ, List.getD] at hacc
              | det h' _ | exist h' _ _ | univ h' _ _ => rw [hfail0] at h'; cases h'
            have hsp0' : AROSM.cfgSpace (M.stepBranch q false c) ≤ S_a := by
              rw [← hsp0_eq]; exact hok0.1
            obtain ⟨hinv0, hout0⟩ := hinv.stepBranch M eS hc (by rw [hkq]; simp) false hsp hsp0'
            simp only [Bool.false_eq_true, ↓reduceIte] at hinv0 hout0
            have hcout0 : c.output ++ p0.toList = (M.stepBranch q false c).output := by
              have hp0' : p0 = res0.2.map VirtualWord.Native.outputBit := hp0.symm
              dsimp only [res0] at hp0'; rw [hp0', hout0]; rfl
            have hstkc0 : c.output.length + (if p0.isSome then 1 else 0) =
                (M.stepBranch q false c).output.length := by
              rw [← hcout0, List.length_append]; cases p0 <;> simp
            have hr0_eq : r0 = mkReg 2 (h - 1) curK
                (Universal.step (M.desc0 eS) ((enc a).map eBit) s).1 aCnt
                (M.stepBranch q false c).output.length alt' 2 S_a N_a Alt_a :=
              hr0.symm.trans (by simp only [mkReg_eq, eS, res0, hp0, hstkc0])
            obtain ⟨Tl, l1, l2, l3, l4, l5, l6⟩ := (ihl hacc.1 hr0_eq (by simp)
              (by rw [← hcout0, List.append_assoc]) rfl hinv0 hsp0'
              (by rw [← hstkc0]; exact hok0.2) ha halt'_le).1 (by omega)
            obtain ⟨Tr, r1', r2, r3, r4, r5, r6⟩ := (ihr hacc.2 hr1.symm (by simp) (by simp) rfl
              hinv hsp hst ha halt).2 rfl hc hkq halt'_le
            simp only [Nat.reduceEqDiff, ↓reduceIte] at l5 ⊢
            refine ⟨.univ hc hkq Tl Tr, ⟨l1, r1'⟩, max_le hsp (max_le l2 r2),
              max_le hst (max_le l3 r3), by simp [ForallCompTree.nondeterminism_univ]; omega,
              by simp [ForallCompTree.conondeterminism_univ]; omega, ?_⟩
            simp only [ForallCompTree.alternationAux_univ, ← polOfNat_alt_univ]
            dsimp only [alt'] at l6 r6; simp only [polOfNat_two] at l6 r6
            omega
    · -- mode 3: extract `Tr` on `M.stepBranch q true c` from `ihr` (mode 2)!
      refine ⟨fun hne => absurd rfl hne, fun _ q hc hkq halt' => ?_⟩
      simp only [regStep_eq, regStepCore_some, mkReg_eq, hsym, ← step_eq_stepWith,
        OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte] at hcmd
      injection hcmd with _ _ hp1 hr1
      set alt' := altCnt + if lastPol = 2 then 0 else 1
      set res1 := Universal.step (M.desc1 eS) ((enc a).map eBit) s
      have htr1 : (M.branchTM true).step c = M.stepBranch q true c := by
        rw [step_of_state hc]; simp [AROSM.branchTM_eq, tr_ofTr, hkq]; rfl
      have hsp1_eq : scfgSpace res1.1 = AROSM.cfgSpace (M.stepBranch q true c) := by
        rw [← htr1]; exact hinv.step_branchTM_scfgSpace_eq M eS true
      have hok1 : scfgSpace res1.1 ≤ S_a ∧
          c.output.length + (if p1.isSome then 1 else 0) ≤ N_a := by
        by_contra hbad
        have hfail1 : regStepOf M enc κ f d a r1 = .halt 1 := by
          have hr1' : r1 = mkReg 2 h curK res1.1 aCnt
              (c.output.length + if p1.isSome then 1 else 0) alt' 2 S_a N_a Alt_a :=
            hr1.symm.trans (by simp only [mkReg_eq, eS, hp1, res1, alt'])
          rw [hr1']
          have hdec : (decide (scfgSpace res1.1 ≤ S_a) &&
              decide (c.output.length + (if p1.isSome then 1 else 0) ≤ N_a) &&
              decide (aCnt ≤ N_a) && decide (alt' ≤ Alt_a)) = false := by
            by_cases h1 : scfgSpace res1.1 ≤ S_a <;>
            by_cases h2 : c.output.length + (if p1.isSome then 1 else 0) ≤ N_a <;>
              simp [h1, h2] at hbad ⊢
          simp only [regStep_eq, regStepCore_some, mkReg_eq, hdec,
            Bool.not_false, ↓reduceIte, OfNat.ofNat_ne_one]
        cases Pr with
        | halt h' =>
          rw [hfail1] at h'; injection h' with hi; subst hi
          simp [TypedProgTree.Accepting_halt, TypedProgTree.Accepting_univ, List.getD] at hacc
        | det h' _ | exist h' _ _ | univ h' _ _ => rw [hfail1] at h'; cases h'
      have hsp1' : AROSM.cfgSpace (M.stepBranch q true c) ≤ S_a := by rw [← hsp1_eq]; exact hok1.1
      obtain ⟨hinv1, hout1⟩ := hinv.stepBranch M eS hc (by rw [hkq]; simp) true hsp hsp1'
      simp only [↓reduceIte] at hinv1 hout1
      have hcout1 : c.output ++ p1.toList = (M.stepBranch q true c).output := by
        have hp1' : p1 = res1.2.map VirtualWord.Native.outputBit := hp1.symm
        dsimp only [res1] at hp1'; rw [hp1', hout1]; rfl
      have hstkc1 : c.output.length + (if p1.isSome then 1 else 0) =
          (M.stepBranch q true c).output.length := by
        rw [← hcout1, List.length_append]; cases p1 <;> simp
      have hr1_eq : r1 = mkReg 2 h curK
          (Universal.step (M.desc1 eS) ((enc a).map eBit) s).1 aCnt
          (M.stepBranch q true c).output.length alt' 2 S_a N_a Alt_a :=
        hr1.symm.trans (by simp only [mkReg_eq, eS, res1, hp1, hstkc1])
      obtain ⟨Tr, t1, t2, t3, t4, t5, t6⟩ := (ihr hacc.2 hr1_eq (by simp)
        (by rw [← hcout1, List.append_assoc]) rfl hinv1 hsp1'
        (by rw [← hstkc1]; exact hok1.2) ha halt').1 (by omega)
      simp only [Nat.reduceEqDiff, ↓reduceIte] at t5
      simp only [polOfNat_two] at t6
      exact ⟨Tr, t1, t2, t3, t4, t5, t6⟩
    · -- mode 4: left child is mode 5 at `h + 1`
      refine ⟨fun _ => ?_, fun h3 => by omega⟩
      simp only [regStep_eq, regStepCore_some, mkReg_eq,
        OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte] at hcmd
      injection hcmd with hp0 hr0 _ _; subst hp0
      obtain ⟨T, t1, t2, t3, t4, t5, t6⟩ := (ihl hacc.1 hr0.symm (by simp) (by simp) rfl hinv
        hsp hst ha halt).1 (by omega)
      exact ⟨T, t1, t2, t3, t4, by simpa using t5, t6⟩
    · -- modes 5, 6, 7: never `.univ`
      refine ⟨fun _ => ?_, fun h3 => by omega⟩
      simp only [regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst, ha, halt, decide_true,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_one,
        Nat.reduceEqDiff] at hcmd
      by_cases hk1 : curK ≤ 1
      · simp only [hk1, ↓reduceIte] at hcmd
        cases hs_st : s.state with
        | none => simp [hs_st] at hcmd
        | some st =>
          simp only [hs_st] at hcmd
          cases hk : M.kindOfNat (canonicalStateEmb State) st <;> simp [hk] at hcmd
          split_ifs at hcmd
      · simp only [hk1, ↓reduceIte] at hcmd
        cases hs_st : s.state with
        | none => simp [hs_st] at hcmd
        | some st =>
          simp only [hs_st] at hcmd
          cases hk : M.kindOfNat (canonicalStateEmb State) st <;> simp [hk] at hcmd
          split_ifs at hcmd
    · refine ⟨fun _ => ?_, fun h3 => by omega⟩
      simp only [regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst, ha, halt, decide_true,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_one,
        Nat.reduceEqDiff] at hcmd
      cases hs_st : s.state with
      | none => simp [hs_st] at hcmd
      | some st =>
        simp only [hs_st] at hcmd
        cases hk : M.kindOfNat (canonicalStateEmb State) st <;> simp [hk] at hcmd
        split_ifs at hcmd
    · refine ⟨fun _ => ?_, fun h3 => by omega⟩
      simp only [regStep_eq, regStepCore_some, mkReg_eq, hscfg, hst, ha, halt, decide_true,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_one,
        Nat.reduceEqDiff] at hcmd
      cases hs_st : s.state with
      | none => simp [hs_st] at hcmd
      | some st =>
        simp only [hs_st] at hcmd
        cases hk : M.kindOfNat (canonicalStateEmb State) st <;> simp [hk] at hcmd
        split_ifs at hcmd

/-! ### Register and command length bounds under `regInv` -/

private theorem encNat_len_le_reg (n : ℕ) : (encNat n).length ≤ n := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_two_pow_self

private theorem encNat_mul_len_le (x y : ℕ) : (encNat (x * y)).length ≤ x + y + 2 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  have hx : x < 2 ^ x := Nat.lt_two_pow_self
  have hy : y < 2 ^ y := Nat.lt_two_pow_self
  calc x * y < 2 ^ x * 2 ^ y := Nat.mul_lt_mul'' hx hy
    _ = 2 ^ (x + y) := (pow_add ..).symm
    _ ≤ 2 ^ (x + y + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem eCfg_length_le_K_cfg (a : α) {S : ℕ} {s : SCfg} {c : M.Config (enc a)}
    (hinv : AROSimInv M (canonicalStateEmb State) (enc a) S s c)
    (hsp_c : AROSM.cfgSpace c ≤ S) :
    let eS := canonicalStateEmb State
    let D := M.descBound eS
    let K_cfg := (2 * D + 3 + 1 + k + 10) + 12 * (2 * D + 5) * k
    let L := Nat.log2 (enc a).length + 1
    (eCfg s).length ≤ K_cfg * (S + L + 1) := by
  dsimp only
  set eS := canonicalStateEmb State
  set D := M.descBound eS
  set K_cfg := (2 * D + 3 + 1 + k + 10) + 12 * (2 * D + 5) * k
  set L := Nat.log2 (enc a).length + 1
  have hlen := hinv.length_eCfg_le M eS hsp_c
  have hen : (encNat ((enc a).length + 1)).length ≤ L + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
    have h1 : (enc a).length < 2 ^ L := Nat.lt_log2_self
    have h2 : 2 ^ L + 1 ≤ 2 ^ (L + 1) := by
      rw [pow_succ (a := 2) (n := L), mul_two]; have := Nat.two_pow_pos L; omega
    omega
  have ht1 : 3 * (2 * D + 5) * 2 * (k * (2 * S + 1)) ≤
      12 * (2 * D + 5) * k * (S + L + 1) := by
    have h1 : 3 * (2 * D + 5) * 2 * (k * (2 * S + 1)) =
        6 * (2 * D + 5) * k * (2 * S + 1) := by ring
    have h2 : 12 * (2 * D + 5) * k * (S + L + 1) =
        6 * (2 * D + 5) * k * (2 * (S + L + 1)) := by ring
    rw [h1, h2]; exact Nat.mul_le_mul_left _ (by omega)
  have ht2 : 2 * D + 3 + 2 * (encNat ((enc a).length + 1)).length + 1 + k ≤
      (2 * D + 3 + 1 + k + 10) * (S + L + 1) := by
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hmul : 4 * L ≤ (2 * D + 3 + 1 + k + 10) * (S + L) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hdist : (2 * D + 3 + 1 + k + 10) * (S + L + 1) =
        (2 * D + 3 + 1 + k + 10) * (S + L) + (2 * D + 3 + 1 + k + 10) := by ring
    omega
  have hKdist : K_cfg * (S + L + 1) =
      (2 * D + 3 + 1 + k + 10) * (S + L + 1) + 12 * (2 * D + 5) * k * (S + L + 1) := by
    dsimp only [K_cfg]; ring
  unfold cfgSpaceBound at hlen
  dsimp only [D] at hlen ht1 ht2 hKdist ⊢
  omega

private theorem mkReg_length_le_B (a : α) (mode h curK : ℕ) (s : SCfg)
    (aCnt stkCnt altCnt lastPol : ℕ) :
    let eS := canonicalStateEmb State
    let D := M.descBound eS
    let K_cfg := (2 * D + 3 + 1 + k + 10) + 12 * (2 * D + 5) * k
    let L := Nat.log2 (enc a).length + 1
    let S_a := f (κ a) + d * L
    mode ≤ 10 → h ≤ S_a → curK ≤ f (κ a) + 4 →
    aCnt ≤ f (κ a) * L → stkCnt ≤ f (κ a) * L + 1 → altCnt ≤ f (κ a) → lastPol ≤ 2 →
    (eCfg s).length ≤ K_cfg * (f (κ a) + (d + 1) * L + 10) →
    (encRegState (mkReg mode h curK s aCnt stkCnt altCnt lastPol
      S_a (f (κ a) * L) (f (κ a)))).length ≤
      64 * (K_cfg + 10) * (f (κ a) + (d + 1) * L + 10) := by
  dsimp only
  set eS := canonicalStateEmb State
  set D := M.descBound eS
  set K_cfg := (2 * D + 3 + 1 + k + 10) + 12 * (2 * D + 5) * k
  set L := Nat.log2 (enc a).length + 1
  set S_a := f (κ a) + d * L
  set W := f (κ a) + (d + 1) * L + 10
  intro hm hh hk ha hst halt hlp hcfg
  have hZ : f (κ a) + (d + 1) * L = S_a + L := by dsimp only [S_a]; ring
  have hL_le : L ≤ (d + 1) * L := Nat.le_mul_of_pos_left L (Nat.succ_pos d)
  have hhm : (encNat mode).length ≤ 10 := (encNat_len_le_reg mode).trans hm
  have hhh : (encNat h).length ≤ W := (encNat_len_le_reg h).trans (by omega)
  have hhk : (encNat curK).length ≤ W := (encNat_len_le_reg curK).trans (by omega)
  have hha : (encNat aCnt).length ≤ W := by
    have h1 : (encNat aCnt).length ≤ (encNat (f (κ a) * L)).length := by
      simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size ha
    exact h1.trans ((encNat_mul_len_le _ _).trans (by omega))
  have hhst : (encNat stkCnt).length ≤ W := by
    have h1 : (encNat stkCnt).length ≤ (encNat (f (κ a) * L + 1)).length := by
      simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hst
    have h2 : (encNat (f (κ a) * L + 1)).length ≤ f (κ a) + L + 4 := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      have hx : f (κ a) < 2 ^ f (κ a) := Nat.lt_two_pow_self
      have hy : L < 2 ^ L := Nat.lt_two_pow_self
      have hmul : f (κ a) * L < 2 ^ (f (κ a) + L) := by
        rw [pow_add]; exact Nat.mul_lt_mul'' hx hy
      have hpow : 2 ^ (f (κ a) + L) + 1 ≤ 2 ^ (f (κ a) + L + 4) := by
        have hle := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2)
          (show f (κ a) + L + 1 ≤ f (κ a) + L + 4 by omega)
        rw [pow_succ, mul_two] at hle
        have := Nat.two_pow_pos (f (κ a) + L)
        omega
      omega
    exact h1.trans (h2.trans (by omega))
  have hhalt : (encNat altCnt).length ≤ W := (encNat_len_le_reg altCnt).trans (by omega)
  have hhlp : (encNat lastPol).length ≤ 2 := (encNat_len_le_reg lastPol).trans hlp
  have hhS : (encNat S_a).length ≤ W := (encNat_len_le_reg S_a).trans (by omega)
  have hhN : (encNat (f (κ a) * L)).length ≤ W := (encNat_mul_len_le _ _).trans (by omega)
  have hhAlt : (encNat (f (κ a))).length ≤ W := (encNat_len_le_reg _).trans (by omega)
  simp only [mkReg_eq, encRegState_eq, encRegPay_eq, encOption_some, List.length_cons,
    length_encPair]
  have hW : 10 ≤ W := by dsimp only [W]; omega
  nlinarith

private theorem encRegState_length_le_of_inv (a : α) :
    let eS := canonicalStateEmb State
    let D := M.descBound eS
    let K_cfg := (2 * D + 3 + 1 + k + 10) + 12 * (2 * D + 5) * k
    let L := Nat.log2 (enc a).length + 1
    ∀ r : RegState, regInv M enc κ f d a r →
      (encRegState r).length ≤ 64 * (K_cfg + 10) * (f (κ a) + (d + 1) * L + 10) := by
  dsimp only
  intro r hr
  cases r with
  | none => simp [encRegState_none]
  | some pay =>
    rcases pay with
      ⟨⟨⟨⟨mode, h⟩, ⟨curK, s⟩⟩, ⟨⟨aCnt, stkCnt⟩, ⟨altCnt, lastPol⟩⟩⟩, ⟨⟨S', N'⟩, Alt'⟩⟩
    obtain ⟨hm, hh, hk, ha, hst, halt, hlp, rfl, rfl, rfl, c, hinv, hsp_c⟩ := hr
    have hcfg := eCfg_length_le_K_cfg M enc a hinv hsp_c
    have hZ : f (κ a) + (d + 1) * (Nat.log2 (enc a).length + 1) =
        (f (κ a) + d * (Nat.log2 (enc a).length + 1)) + (Nat.log2 (enc a).length + 1) := by ring
    exact mkReg_length_le_B M enc κ f d a mode h curK s aCnt stkCnt altCnt lastPol
      hm hh hk ha (by omega) halt hlp (hcfg.trans (Nat.mul_le_mul_left _ (by omega)))

private theorem encCmdBits_regStep_length_le_of_tree (a : α) :
    let eS := canonicalStateEmb State
    let D := M.descBound eS
    let K_cfg := (2 * D + 3 + 1 + k + 10) + 12 * (2 * D + 5) * k
    let L := Nat.log2 (enc a).length + 1
    let B := 64 * (K_cfg + 10) * (f (κ a) + (d + 1) * L + 10)
    ∀ {r : RegState} {stk : List Bool} (P : TypedProgTree (regStepOf M enc κ f d a) r stk),
      P.AllRegs (regInv M enc κ f d a) →
      P.AllRegs fun x =>
        (encRegState x).length ≤ B ∧
          (encCmdBits encRegState (regStepOf M enc κ f d a x)).length ≤ 5 * B + 20 := by
  dsimp only
  set eS := canonicalStateEmb State
  set D := M.descBound eS
  set K_cfg := (2 * D + 3 + 1 + k + 10) + 12 * (2 * D + 5) * k
  set L := Nat.log2 (enc a).length + 1
  set B := 64 * (K_cfg + 10) * (f (κ a) + (d + 1) * L + 10)
  have hpl : ∀ o : Option Bool, (encPush o).length = 2 := by
    intro o; cases o with | none => rfl | some x => cases x <;> rfl
  have hregB : ∀ x, regInv M enc κ f d a x → (encRegState x).length ≤ B :=
    encRegState_length_le_of_inv M enc κ f d a
  have hcmd_halt : ∀ x idx, regInv M enc κ f d a x → regStepOf M enc κ f d a x = .halt idx →
      (encCmdBits encRegState (.halt idx)).length ≤ 5 * B + 20 := by
    intro x idx hx hcmd
    have hidx_le : (encNat idx).length ≤ B := by
      cases x with
      | none => simp [regStep_eq, regStepCore_none] at hcmd
      | some pay =>
        rcases pay with ⟨⟨⟨⟨mode, h⟩, ⟨curK, s⟩⟩, ⟨⟨aCnt, stkCnt⟩, ⟨altCnt, lastPol⟩⟩⟩,
          ⟨⟨S', N'⟩, Alt'⟩⟩
        have hlen_pay : (eCfg s).length + 4 ≤ B := by
          have h1 := hregB _ hx
          simp only [encRegState_eq, encRegPay_eq, encOption_some, List.length_cons,
            length_encPair] at h1
          omega
        obtain ⟨hm, hh, hk, ha, hst, halt, hlp, rfl, rfl, rfl, c, hinv, hsp_c⟩ := hx
        have hfin_le : (encNat (scfgFinalIndex s + 2)).length ≤ (eCfg s).length + 4 := by
          set t := s.workTapes.getD 0 .blank
          have hfb_le : tapeFirstBlank t ≤ (eCfg s).length := by
            cases hwt : s.workTapes with
            | nil =>
              have ht0 : t = .blank := by simp [t, hwt]
              have h0 : tapeFirstBlank t = 0 := by
                by_contra hne
                have hpos : 0 < tapeFirstBlank t := Nat.pos_of_ne_zero hne
                have hs := (tapeFirstBlank_spec t).2.1 0 hpos
                simp [ht0, Tape.blank, tapeCellNat_eq] at hs
              omega
            | cons t0 ts =>
              have ht0 : t = t0 := by simp [t, hwt]
              have h3 := (tapeFirstBlank_spec t).2.2
              have hhd : t.head.natAbs ≤ (encIntUnary t.head).length := by
                cases t.head <;> simp
              have hlen_r : t.right.length ≤ (encList eSym t.right).length :=
                length_le_length_encList eSym t.right
              have hfb : tapeFirstBlank t ≤ (eTape t).length := by
                simp only [eTape_apply, length_encPair]; omega
              have ht_le : (eTape t).length ≤ (eCfg s).length := by
                rw [ht0]
                simp only [eCfg_apply, hwt, length_encPair, encList_cons, List.length_append,
                  length_frame]
                omega
              omega
          have hbits_lt : ∀ bs : List Bool, AROSM.bitsToNat bs < 2 ^ bs.length := by
            intro bs
            induction bs with
            | nil => simp [AROSM.bitsToNat_nil]
            | cons b bs ih =>
              simp only [AROSM.bitsToNat_cons, List.length_cons, pow_succ, mul_two]
              cases b <;> simp <;> omega
          have hlt : scfgFinalIndex s < 2 ^ tapeFirstBlank t := by
            simp only [scfgFinalIndex_eq, tapeFinalIndex_eq]
            have h1 := hbits_lt ((List.range (tapeFirstBlank t)).map fun i =>
              VirtualWord.Native.outputBit ((tapeCellNat t i).getD 0))
            simpa [t, List.length_map, List.length_range] using h1
          rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
          have h2 : 2 ^ tapeFirstBlank t + 2 ≤ 2 ^ ((eCfg s).length + 4) := by
            have hp : 2 ^ tapeFirstBlank t ≤ 2 ^ ((eCfg s).length + 2) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            have h4 : 2 ^ ((eCfg s).length + 4) = 4 * 2 ^ ((eCfg s).length + 2) := by
              rw [show (eCfg s).length + 4 = ((eCfg s).length + 2) + 2 by omega, pow_add]; ring
            have hpos := Nat.two_pow_pos ((eCfg s).length + 2)
            omega
          omega
        have hscfg : scfgSpace s ≤ f (κ a) + d * ((enc a).length.log2 + 1) := by
          rw [hinv.scfgSpace_eq M eS]; exact hsp_c
        have hor : idx = 0 ∨ idx = 1 ∨ idx = scfgFinalIndex s + 2 := by
          simp only [regStep_eq, regStepCore_some] at hcmd
          match mode with
          | 0 => simp at hcmd; exact Or.inr (Or.inl hcmd.symm)
          | 1 => simp at hcmd
          | 2 =>
            simp only [OfNat.ofNat_ne_one, hscfg, hst, ha, halt, decide_true,
              Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcmd
            cases hs : s.state with
            | none => simp only [hs] at hcmd; split_ifs at hcmd
            | some st =>
              simp only [hs] at hcmd
              cases hkd : M.kindOfNat (canonicalStateEmb State) st with
              | det => simp [hkd] at hcmd
              | exist => simp only [hkd] at hcmd; split_ifs at hcmd
              | univ =>
                simp only [hkd] at hcmd
                split_ifs at hcmd <;> (injection hcmd with hi; exact Or.inr (Or.inl hi.symm))
          | 3 => simp at hcmd
          | 4 => simp at hcmd
          | 5 =>
            simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, hscfg, hst, ha, halt, decide_true,
              Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcmd
            by_cases hk1 : curK ≤ 1
            · simp only [hk1, ↓reduceIte] at hcmd
              cases hs : s.state with
              | none => simp [hs] at hcmd; exact Or.inr (Or.inr hcmd.symm)
              | some st =>
                simp only [hs] at hcmd
                cases hkd : M.kindOfNat (canonicalStateEmb State) st with
                | det => simp [hkd] at hcmd; exact Or.inr (Or.inl hcmd.symm)
                | univ => simp [hkd] at hcmd; exact Or.inr (Or.inl hcmd.symm)
                | exist =>
                  simp only [hkd] at hcmd
                  split_ifs at hcmd <;> (injection hcmd with hi; exact Or.inr (Or.inl hi.symm))
            · simp only [hk1, ↓reduceIte] at hcmd
              cases hs : s.state with
              | none => simp [hs] at hcmd
              | some st =>
                simp only [hs] at hcmd
                cases hkd : M.kindOfNat (canonicalStateEmb State) st with
                | det => simp [hkd] at hcmd; exact Or.inr (Or.inl hcmd.symm)
                | univ => simp [hkd] at hcmd; exact Or.inr (Or.inl hcmd.symm)
                | exist =>
                  simp only [hkd] at hcmd
                  split_ifs at hcmd <;> (injection hcmd with hi; exact Or.inr (Or.inl hi.symm))
          | 6 =>
            simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, hscfg, hst, ha, halt, decide_true,
              Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcmd
            cases hs : s.state with
            | none => simp [hs] at hcmd; exact Or.inr (Or.inr hcmd.symm)
            | some st =>
              simp only [hs] at hcmd
              cases hkd : M.kindOfNat (canonicalStateEmb State) st with
              | det => simp [hkd] at hcmd
              | univ => simp [hkd] at hcmd; exact Or.inr (Or.inl hcmd.symm)
              | exist =>
                simp only [hkd] at hcmd
                split_ifs at hcmd <;> (injection hcmd with hi; exact Or.inr (Or.inl hi.symm))
          | 7 =>
            simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, hscfg, hst, ha, halt, decide_true,
              Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcmd
            cases hs : s.state with
            | none => simp [hs] at hcmd
            | some st =>
              simp only [hs] at hcmd
              cases hkd : M.kindOfNat (canonicalStateEmb State) st with
              | det => simp [hkd] at hcmd
              | univ => simp [hkd] at hcmd
              | exist =>
                simp only [hkd] at hcmd
                split_ifs at hcmd <;> (injection hcmd with hi; exact Or.inr (Or.inl hi.symm))
          | 8 =>
            simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte] at hcmd
            split_ifs at hcmd
          | 9 => simp at hcmd
          | 10 =>
            simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte] at hcmd
            split_ifs at hcmd
            injection hcmd with hi; exact Or.inl hi.symm
          | _ + 11 => omega
        have hB1 : 1 ≤ B := by dsimp only [B]; omega
        rcases hor with rfl | rfl | rfl
        · simp [encNat_apply]
        · simp [encNat_apply]; omega
        · omega
    simp only [encCmdBits_halt, List.length_append, List.length_cons, List.length_nil]
    omega
  have hstep_branch_eCfg : ∀ (b' : Bool) (s : SCfg) (c : M.Config (enc a)),
      AROSimInv M eS (enc a) (f (κ a) + d * L) s c →
      AROSM.cfgSpace c ≤ f (κ a) + d * L →
      (eCfg (stepWith (if b' then M.desc1 eS else M.desc0 eS) s
          (VirtualWord.Native.input s (enc a)[s.inputPos - 1]?)).1).length ≤
        K_cfg * (f (κ a) + (d + 1) * L + 10) := by
    intro b' s c hinv hsp_c
    set S_a := f (κ a) + d * L
    have hinv' : AROSimInv M eS (enc a) (S_a + 1) s c :=
      ⟨hinv.wellShaped, hinv.toCfg_eq, hinv.state_le, hinv.val_le, fun i hi => by
        obtain ⟨hl, hr⟩ := hinv.covered i hi
        exact ⟨fun j hj => Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by
          have := Finset.mem_Icc.mp (Finset.mem_coe.mp (hl j hj)); omega)),
          fun j hj => Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by
          have := Finset.mem_Icc.mp (Finset.mem_coe.mp (hr j hj)); omega))⟩⟩
    have hsp1 : AROSM.cfgSpace ((M.branchTM b').step c) ≤ S_a + 1 := by
      rw [AROSM.cfgSpace_le_iff]
      intro i
      have hi := AROSM.cfgSpace_le_iff.mp hsp_c i
      cases hst : c.state with
      | none =>
        have hstep : (M.branchTM b').step c = c := MultiTapeTM.step_of_halt hst
        rw [hstep]; omega
      | some q =>
        rw [MultiTapeTM.step_of_state hst]
        simp only [Action.apply_workTapePos]
        cases (((M.branchTM b').tr q c.inputSymbol c.workTapeSymbols).workTapes i).2 <;>
          simp <;> omega
    have hstep_inv := (hinv'.step_branchTM M eS b' (by omega) hsp1).1
    have hsym : VirtualWord.Native.input s (enc a)[s.inputPos - 1]? =
        inputSymbol ((enc a).map eBit) s.inputPos := by
      simpa [VirtualWord.Native.machine, QueryMachine.read, List.head?_drop] using
        VirtualWord.Native.input_read (M.desc0 eS) (enc a) s
    rw [hsym]
    have hlen := eCfg_length_le_K_cfg M enc a hstep_inv hsp1
    have hZ : f (κ a) + (d + 1) * L = S_a + L := by dsimp only [S_a]; ring
    exact hlen.trans (Nat.mul_le_mul_left K_cfg (by omega))
  have hcmd_exist : ∀ x p0 p1 r0 r1, regInv M enc κ f d a x →
      regStepOf M enc κ f d a x = .exist p0 r0 p1 r1 →
      (encRegState r0).length ≤ B ∧ (encRegState r1).length ≤ B := by
    intro x p0 p1 r0 r1 hx hcmd
    cases x with
    | none => simp [regStep_eq, regStepCore_none] at hcmd
    | some pay =>
      rcases pay with
        ⟨⟨⟨⟨mode, h⟩, ⟨curK, s⟩⟩, ⟨⟨aCnt, stkCnt⟩, ⟨altCnt, lastPol⟩⟩⟩, ⟨⟨S', N'⟩, Alt'⟩⟩
      obtain ⟨hm, hh, hk, ha, hst, halt, hlp, rfl, rfl, rfl, c, hinv, hsp_c⟩ := hx
      have hscfg : scfgSpace s ≤ f (κ a) + d * ((enc a).length.log2 + 1) := by
        rw [hinv.scfgSpace_eq M eS]; exact hsp_c
      have hreg_cur : regInv M enc κ f d a
          (mkReg 2 h curK s aCnt stkCnt altCnt lastPol
            (f (κ a) + d * L) (f (κ a) * L) (f (κ a))) :=
        ⟨by omega, hh, hk, ha, hst, halt, hlp, rfl, rfl, rfl, c, hinv, hsp_c⟩
      have hreg_dum : regInv M enc κ f d a
          (mkReg 8 h curK (Universal.init (M.desc0 eS)) 0 0 0 0
            (f (κ a) + d * L) (f (κ a) * L) (f (κ a))) :=
        regInv_dummy M enc κ f d (by omega) hh hk
      have hs0 := hstep_branch_eCfg false s c hinv hsp_c
      have hs1 := hstep_branch_eCfg true s c hinv hsp_c
      simp only [regStep_eq, regStepCore_some] at hcmd
      have hExCase : ∀ (mN kN : ℕ), mN ≤ 10 → kN ≤ f (κ a) + 4 →
          (if aCnt + 1 > f (κ a) * L ∨ altCnt + (if lastPol = 1 then 0 else 1) > f (κ a) then
            AROSMCmd.halt 1
          else
            let sym := VirtualWord.Native.input s (enc a)[s.inputPos - 1]?
            let st0 := stepWith (M.desc0 eS) s sym
            let st1 := stepWith (M.desc1 eS) s sym
            let q0 := st0.2.map VirtualWord.Native.outputBit
            let q1 := st1.2.map VirtualWord.Native.outputBit
            AROSMCmd.exist q0
              (mkReg mN h kN st0.1 (aCnt + 1) (stkCnt + if q0.isSome then 1 else 0)
                (altCnt + if lastPol = 1 then 0 else 1) 1
                (f (κ a) + d * L) (f (κ a) * L) (f (κ a)))
              q1
              (mkReg mN h kN st1.1 (aCnt + 1) (stkCnt + if q1.isSome then 1 else 0)
                (altCnt + if lastPol = 1 then 0 else 1) 1
                (f (κ a) + d * L) (f (κ a) * L) (f (κ a))))
          = .exist p0 r0 p1 r1 →
          (encRegState r0).length ≤ B ∧ (encRegState r1).length ≤ B := by
        intro mN kN hmN hkN hif
        by_cases hbad :
            aCnt + 1 > f (κ a) * L ∨ altCnt + (if lastPol = 1 then 0 else 1) > f (κ a)
        · simp only [hbad, ↓reduceIte] at hif; cases hif
        · simp only [hbad, ↓reduceIte] at hif
          injection hif with _ hr0 _ hr1
          subst hr0 hr1
          have hh_L : h ≤ f (κ a) + d * L := hh
          have hst_L : stkCnt ≤ f (κ a) * L := hst
          have ha_next : aCnt + 1 ≤ f (κ a) * L := by omega
          have halt_next : altCnt + (if lastPol = 1 then 0 else 1) ≤ f (κ a) := by omega
          exact ⟨mkReg_length_le_B M enc κ f d a mN h kN _ _ _ _ 1 hmN hh_L hkN ha_next
              (by split_ifs <;> omega) halt_next (by omega) (by simpa using hs0),
            mkReg_length_le_B M enc κ f d a mN h kN _ _ _ _ 1 hmN hh_L hkN ha_next
              (by split_ifs <;> omega) halt_next (by omega) (by simpa using hs1)⟩
      match mode with
      | 0 | 1 | 3 | 4 | 9 => simp at hcmd
      | 2 =>
        simp only [OfNat.ofNat_ne_one, hscfg, hst, ha, halt, decide_true,
          Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcmd
        cases hs : s.state with
        | none => simp only [hs] at hcmd; split_ifs at hcmd
        | some st =>
          simp only [hs] at hcmd
          cases hkd : M.kindOfNat (canonicalStateEmb State) st <;> simp only [hkd] at hcmd
          · cases hcmd
          · split_ifs at hcmd
          · split_ifs at hcmd
      | 5 =>
        simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, hscfg, hst, ha, halt, decide_true,
          Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcmd
        by_cases hk1 : curK ≤ 1
        · simp only [hk1, ↓reduceIte] at hcmd
          cases hs : s.state with
          | none => simp [hs] at hcmd
          | some st =>
            simp only [hs] at hcmd
            cases hkd : M.kindOfNat (canonicalStateEmb State) st with
            | det | univ => simp [hkd] at hcmd
            | exist => simp only [hkd] at hcmd; exact hExCase 6 1 (by omega) (by omega) hcmd
        · simp only [hk1, ↓reduceIte] at hcmd
          cases hs : s.state with
          | none =>
            simp only [hs] at hcmd; injection hcmd with _ hr0 _ hr1
            subst hr0 hr1; exact ⟨hregB _ hreg_cur, hregB _ hreg_cur⟩
          | some st =>
            simp only [hs] at hcmd
            cases hkd : M.kindOfNat (canonicalStateEmb State) st with
            | det | univ => simp [hkd] at hcmd
            | exist => simp only [hkd] at hcmd; exact hExCase 7 curK (by omega) hk hcmd
      | 6 =>
        simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, hscfg, hst, ha, halt, decide_true,
          Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcmd
        cases hs : s.state with
        | none => simp [hs] at hcmd
        | some st =>
          simp only [hs] at hcmd
          cases hkd : M.kindOfNat (canonicalStateEmb State) st with
          | det | univ => simp [hkd] at hcmd
          | exist => simp only [hkd] at hcmd; exact hExCase 6 1 (by omega) (by omega) hcmd
      | 7 =>
        simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, hscfg, hst, ha, halt, decide_true,
          Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcmd
        cases hs : s.state with
        | none => simp [hs] at hcmd
        | some st =>
          simp only [hs] at hcmd
          cases hkd : M.kindOfNat (canonicalStateEmb State) st with
          | det | univ => simp [hkd] at hcmd
          | exist => simp only [hkd] at hcmd; exact hExCase 7 curK (by omega) hk hcmd
      | 8 =>
        simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte] at hcmd
        split_ifs at hcmd
      | 10 =>
        simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte] at hcmd
        by_cases hk1 : curK ≤ 1
        · simp only [hk1, ↓reduceIte] at hcmd; cases hcmd
        · simp only [hk1, ↓reduceIte] at hcmd; injection hcmd with _ hr0 _ hr1
          subst hr0 hr1; exact ⟨hregB _ hreg_dum, hregB _ hreg_dum⟩
      | _ + 11 => omega
  intro r stk P
  induction P with
  | @halt x _ idx hcmd =>
    intro hx
    refine ⟨hregB x hx, ?_⟩
    rw [hcmd]
    exact hcmd_halt x idx hx hcmd
  | @det x _ p nx hcmd ch ih =>
    rintro ⟨hx, hch⟩
    have hnx : regInv M enc κ f d a nx := by
      cases ch with
      | halt _ => exact hch
      | det _ _ => exact hch.1
      | exist _ _ _ => exact hch.1
      | univ _ _ _ => exact hch.1
    refine ⟨⟨hregB x hx, ?_⟩, ih hch⟩
    rw [hcmd]
    have h1 := hregB nx hnx
    simp only [encCmdBits_det,
      List.length_cons, List.length_append, List.length_nil, length_frame, hpl]
    omega
  | @exist x _ p0 p1 r0 r1 hcmd b ch ih =>
    rintro ⟨hx, hch⟩
    refine ⟨⟨hregB x hx, ?_⟩, ih hch⟩
    rw [hcmd]
    obtain ⟨h1, h2⟩ := hcmd_exist x p0 p1 r0 r1 hx hcmd
    simp only [encCmdBits_exist,
      List.length_cons, List.length_append, List.length_nil, length_frame, hpl]
    omega
  | @univ x _ p0 p1 r0 r1 hcmd l r' ihl ihr =>
    rintro ⟨hx, hl, hr'⟩
    have hr0 : regInv M enc κ f d a r0 := by
      cases l with
      | halt _ => exact hl
      | det _ _ => exact hl.1
      | exist _ _ _ => exact hl.1
      | univ _ _ _ => exact hl.1
    have hr1 : regInv M enc κ f d a r1 := by
      cases r' with
      | halt _ => exact hr'
      | det _ _ => exact hr'.1
      | exist _ _ _ => exact hr'.1
      | univ _ _ _ => exact hr'.1
    refine ⟨⟨hregB x hx, ?_⟩, ihl hl, ihr hr'⟩
    rw [hcmd]
    have h1 := hregB r0 hr0
    have h2 := hregB r1 hr1
    simp only [encCmdBits_univ,
      List.length_cons, List.length_append, List.length_nil, length_frame, hpl]
    omega

end RegProof

public section

/-- **Lemma 9 (`lem:regularization`, `arXiv:2208.12543` lines 530–646)**:
Every finite-state AROSM deciding `(A, κ)` within the XSLP resource bounds (with `κ` computable in
logarithmic space) can be transformed into an equivalent finite-state **regular** AROSM `M'`
deciding `(A, κ)` within the XSLP resource bounds. -/
theorem exists_regular_AROSM {k : ℕ} {State α : Type} [Finite State]
    (M : AROSM k State) {enc : α ↪ List Bool} {κ : α → ℕ} {A : Set α}
    (hκ : ComputableInLogSpace κ enc encNat)
    (hM : AROSMDecidesInXSLPBounds M enc κ A) :
    ∃ (k' : ℕ) (State' : Type) (_ : Finite State') (M' : AROSM k' State'),
      IsRegularAROSM M' enc κ A := by
  let : Fintype State := Fintype.ofFinite State
  obtain ⟨f, d, hf, hdec⟩ := hM
  obtain ⟨t_step, F_step, c_step, hF_step, hstep_tm⟩ :=
    regStep_inTimeAndSpace M enc κ hκ hf d
  obtain ⟨k', State', hfin', M', cC, hq0, hfwd, hbwd⟩ :=
    exists_compiled_AROSM_typed (r₀ := (none : RegState)) encRegState_none hstep_tm
  let eS := canonicalStateEmb State
  let D := M.descBound eS
  let K_cfg := (2 * D + 3 + 1 + k + 10) + 12 * (2 * D + 5) * k
  -- Final XSLP parameters `(f', d')` dominating all 5 resource bounds AND `regTree_depth`!
  let f' : ℕ → ℕ := fun p =>
    cC * F_step p + (64 * (K_cfg + 10) * (cC * c_step + 12) + 10) * (f p + 10) +
      (cC * (c_step + 1) + 50)
  let d' : ℕ :=
    64 * (K_cfg + 10) * (cC * c_step + 12) * (d + 1) + cC * c_step + 2 * d + 20
  have hf' : ComputableNat f' :=
    (((ComputableNat.const cC).mul hF_step).add
      ((ComputableNat.const _).mul (hf.add (ComputableNat.const 10)))).add
      (ComputableNat.const _)
  have hf_ge : ∀ p, 10 * (f p + 10) ≤ f' p := fun p => by
    dsimp only [f']
    have : 10 ≤ 64 * (K_cfg + 10) * (cC * c_step + 12) + 10 := by omega
    nlinarith
  have hd_ge : 2 * d + 20 ≤ d' := by dsimp only [d']; omega
  have hCompl : ∀ a : α, a ∈ A →
      ∃ U : ForallCompTree M' (enc a) (M'.initCfg (enc a)), U.Accepting ∧
        U.contraction = regTree f d ((enc a).length, κ a) ∧
        U.workingSpace ≤ f' (κ a) + d' * (Nat.log2 (enc a).length + 1) ∧
        U.stackSize ≤ f' (κ a) * (Nat.log2 (enc a).length + 1) ∧
        U.nondeterminism ≤ f' (κ a) * (Nat.log2 (enc a).length + 1) ∧
        U.conondeterminism ≤ f' (κ a) + d' * (Nat.log2 (enc a).length + 1) ∧
        U.alternation ≤ f' (κ a) := by
    intro a ha
    obtain ⟨T, hacc, hsp, hst, hnd, hco, halt⟩ := (hdec a).mp ha
    dsimp only at hsp hst hnd hco halt
    set L := Nat.log2 (enc a).length + 1
    set S_a := f (κ a) + d * L
    set N_a := f (κ a) * L
    set Alt_a := f (κ a)
    change T.workingSpace ≤ S_a at hsp
    change T.stackSize ≤ N_a at hst
    change T.nondeterminism ≤ N_a at hnd
    change T.conondeterminism ≤ S_a at hco
    have htk : T.alternationAux (some true) ≤ (Alt_a + 4) - 1 := by
      have h1 := ForallCompTree.alternationAux_le_of_none (some true) T
      change T.alternationAux none ≤ Alt_a at halt
      omega
    obtain ⟨P2, p1, p2, p3, p4, p5, p6u, _, p7⟩ :=
      (real_tree_build M enc κ f d a (Alt_a + 4) (by omega) le_rfl).2 (by omega) T hacc hsp hst
        S_a (Universal.init (M.desc0 eS)) 0 0 0 le_rfl hco (by dsimp only [N_a, L] at hnd; omega)
        (by simpa [polOfNat_zero, polOfNat_one, polOfNat_two, polOfNat_add3,
          ForallCompTree.alternation_eq] using halt)
        htk (by omega) (AROSimInv.init M eS (enc a) S_a)
    have hcmd0 : regStepOf M enc κ f d a none =
        .det (some true) (mkReg 1 S_a (Alt_a + 4)
          (Universal.init (M.desc0 eS)) 0 0 0 0 S_a N_a Alt_a) := by
      simp [regStep_eq, regStepCore_none, mkReg_eq, S_a, N_a, Alt_a, L, eS]
    have hcmd1 : regStepOf M enc κ f d a
        (mkReg 1 S_a (Alt_a + 4) (Universal.init (M.desc0 eS)) 0 0 0 0 S_a N_a Alt_a) =
        .det (some false) (mkReg 2 S_a (Alt_a + 4)
          (Universal.init (M.desc0 eS)) 0 0 0 0 S_a N_a Alt_a) := by
      simp [regStep_eq, regStepCore_some, mkReg_eq]
    have hreg_boot :
        mkReg 2 S_a (Alt_a + 4) (Universal.init (M.desc0 eS)) 0 (M.initCfg (enc a)).output.length
          0 0 (f (κ a) + d * ((enc a).length.log2 + 1))
          (f (κ a) * ((enc a).length.log2 + 1)) (f (κ a)) =
        mkReg 2 S_a (Alt_a + 4) (Universal.init (M.desc0 eS)) 0 0 0 0 S_a N_a Alt_a := rfl
    have hstk_boot : [true, false] ++ (M.initCfg (enc a)).output =
        (([] ++ (some true).toList) ++ (some false).toList) := rfl
    have hp2 := regCast_props M enc κ f d hreg_boot hstk_boot P2
    set P2' := regCast M enc κ f d hreg_boot hstk_boot P2
    let P : TypedProgTree (regStepOf M enc κ f d a) none [] := .det hcmd0 (.det hcmd1 P2')
    have hall : P.AllRegs (regInv M enc κ f d a) :=
      ⟨trivial, ⟨by omega, le_rfl, le_rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        by omega, rfl, rfl, rfl, M.initCfg (enc a), AROSimInv.init M eS (enc a) S_a,
        by rw [AROSM.cfgSpace_le_iff]; intro i; simp [AROSM.initCfg_eq]⟩,
        hp2.2.2.2.2.2.2.2 _ |>.mpr p7⟩
    have hlen_regs := encCmdBits_regStep_length_le_of_tree M enc κ f d a P hall
    set S_out := f' (κ a) + d' * L
    set B := 64 * (K_cfg + 10) * (f (κ a) + (d + 1) * L + 10)
    have hB_to_S : ∀ x, (encRegState x).length ≤ B ∧
          (encCmdBits encRegState (regStepOf M enc κ f d a x)).length ≤ 5 * B + 20 →
        cC * (F_step (κ a) + c_step * ((encRegState x).length + Nat.log2 (enc a).length + 1) + 1) ≤
          S_out ∧
        2 * (encRegState x).length + 2 ≤ S_out ∧
        (encCmdBits encRegState (regStepOf M enc κ f d a x)).length + 2 ≤ S_out := by
      rintro x ⟨h1, h2⟩
      have hB_exp : (cC * c_step + 12) * B =
          64 * (K_cfg + 10) * (cC * c_step + 12) * (f (κ a) + 10) +
          64 * (K_cfg + 10) * (cC * c_step + 12) * (d + 1) * L := by
        dsimp only [B]; ring
      have hS_ge : cC * F_step (κ a) + (cC * c_step + 12) * B + cC * c_step * L + (cC + 40) ≤
          S_out := by
        have hdiff : S_out =
            (cC * F_step (κ a) + (cC * c_step + 12) * B + cC * c_step * L + (cC + 40)) +
            (10 * (f (κ a) + 10) + cC * c_step + 10 + (2 * d + 20) * L) := by
          dsimp only [S_out, f', d']; linarith [hB_exp]
        omega
      have hB_split : (cC * c_step + 12) * B = cC * c_step * B + 12 * B := by ring
      have hle : F_step (κ a) + c_step * ((encRegState x).length + Nat.log2 (enc a).length + 1) +
            1 ≤ F_step (κ a) + c_step * (B + L) + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_left c_step (by dsimp only [L]; omega)) _) 1
      have hmul := Nat.mul_le_mul_left cC hle
      have hdist : cC * (F_step (κ a) + c_step * (B + L) + 1) =
          cC * F_step (κ a) + cC * c_step * B + cC * c_step * L + cC := by ring
      refine ⟨by omega, by omega, by omega⟩
    have hT_regs : P.AllRegs fun x =>
        cC * (F_step (κ a) + c_step * ((encRegState x).length + Nat.log2 (enc a).length + 1) + 1) ≤
          S_out ∧
        2 * (encRegState x).length + 2 ≤ S_out ∧
        (encCmdBits encRegState (regStepOf M enc κ f d a x)).length + 2 ≤ S_out := by
      have hmono : ∀ {r sk} (V : TypedProgTree (regStepOf M enc κ f d a) r sk),
          V.AllRegs (fun x => (encRegState x).length ≤ B ∧
            (encCmdBits encRegState (regStepOf M enc κ f d a x)).length ≤ 5 * B + 20) →
          V.AllRegs (fun x =>
            cC * (F_step (κ a) + c_step * ((encRegState x).length + Nat.log2 (enc a).length + 1) +
              1) ≤ S_out ∧
            2 * (encRegState x).length + 2 ≤ S_out ∧
            (encCmdBits encRegState (regStepOf M enc κ f d a x)).length + 2 ≤ S_out) := by
        intro r sk V
        induction V with
        | halt _ => exact hB_to_S _
        | det _ ch ih => intro ⟨h1, h2⟩; exact ⟨hB_to_S _ h1, ih h2⟩
        | exist _ b ch ih => intro ⟨h1, h2⟩; cases b <;> exact ⟨hB_to_S _ h1, ih h2⟩
        | univ _ l r' ihl ihr => intro ⟨h1, h2, h3⟩; exact ⟨hB_to_S _ h1, ihl h2, ihr h3⟩
      exact hmono P hlen_regs
    have hS_pos : 2 ≤ S_out := by have := hf_ge (κ a); dsimp only [S_out]; omega
    obtain ⟨U, u1, u2, u3, u4, u5, u6, u7⟩ := hfwd a S_out P hT_regs hS_pos
    have hfk := hf_ge (κ a)
    refine ⟨U, u1.mpr (hp2.1.mpr p1), ?_, u2, ?_, ?_, ?_, ?_⟩
    · rw [u7]
      change OrderedTree.node (TypedProgTree.collectFromUnivBlock P) =
        regTree f d ((enc a).length, κ a)
      dsimp only [P, TypedProgTree.collectFromUnivBlock_halt,
        TypedProgTree.collectFromUnivBlock_det, TypedProgTree.collectFromUnivBlock_exist,
        TypedProgTree.collectFromUnivBlock_univ]
      rw [show P2'.collectFromUnivBlock = P2.collectFromUnivBlock from hp2.2.2.2.2.2.1, p6u]
      rfl
    · rw [u3]
      change max ([] : List Bool).length
        (max ([] ++ (some true).toList).length P2'.stackSize) ≤ f' (κ a) * L
      rw [hp2.2.1]
      simp only [List.length_nil, Option.toList_some, List.nil_append, List.length_singleton]
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hmul : (f (κ a) + 2) * L ≤ f' (κ a) * L := Nat.mul_le_mul_right L (by omega)
      have hdist : (f (κ a) + 2) * L = f (κ a) * L + 2 * L := by ring
      dsimp only [N_a] at hst; omega
    · rw [u4]
      simp only [P, TypedProgTree.nondeterminism_det]
      rw [show P2'.nondeterminism = P2.nondeterminism from hp2.2.2.1]
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hmul : (2 * f (κ a) + 4) * L ≤ f' (κ a) * L := Nat.mul_le_mul_right L (by omega)
      have hdist : (2 * f (κ a) + 4) * L = f (κ a) * L + f (κ a) * L + 4 * L := by ring
      have hfl : f (κ a) ≤ f (κ a) * L := Nat.le_mul_of_pos_right _ hL1
      dsimp only [N_a, Alt_a] at hnd p3; omega
    · rw [u5]
      simp only [P, TypedProgTree.conondeterminism_det]
      rw [show P2'.conondeterminism = P2.conondeterminism from hp2.2.2.2.1]
      dsimp only [S_a, Alt_a] at p4 ⊢
      have hd2 : 2 * d * L ≤ d' * L := Nat.mul_le_mul_right L (by omega)
      have : 2 * (f (κ a) + d * L) + 2 * (f (κ a) + 4) = 4 * f (κ a) + 2 * d * L + 8 := by ring
      omega
    · rw [u6]
      change TypedProgTree.alternationAux none P ≤ f' (κ a)
      have hsw : P2.alternationAux none ≤ 1 + P2.alternationAux (some true) :=
        typed_altAux_switch_le true P2
      simp only [P, TypedProgTree.alternationAux_det]
      rw [show P2'.alternationAux none = P2.alternationAux none from hp2.2.2.2.2.1 none]
      dsimp only [Alt_a] at p5 ⊢; omega
  refine ⟨k', State', hfin', M', hq0, regTree f d, f', d', hf',
    computableInPL_regTree hf d, ?_, ?_, hCompl⟩
  · intro n k0
    rw [regTree_depth]
    have := hf_ge k0
    omega
  · intro a
    constructor
    · intro ha
      obtain ⟨U, u1, _, u2, u3, u4, u5, u6⟩ := hCompl a ha
      exact ⟨U, u1, u2, u3, u4, u5, u6⟩
    · rintro ⟨U, haccU, _, _, _, _, _⟩
      obtain ⟨P, haccP, _, _, _, _, _⟩ := hbwd a U
      have haccP' : P.Accepting := haccP.mpr haccU
      set L := Nat.log2 (enc a).length + 1
      set S_a := f (κ a) + d * L
      set N_a := f (κ a) * L
      set Alt_a := f (κ a)
      cases P with
      | halt h0 | exist h0 _ _ | univ h0 _ _ =>
        simp [regStep_eq, regStepCore_none] at h0
      | det h0 P1 =>
        simp only [regStep_eq, regStepCore_none, mkReg_eq] at h0
        injection h0 with hp0 hr1; subst hp0
        cases P1 with
        | halt h1 | exist h1 _ _ | univ h1 _ _ =>
          rw [← hr1] at h1; simp [regStep_eq, regStepCore_some, mkReg_eq] at h1
        | det h1 P2 =>
          rw [← hr1] at h1
          simp only [regStep_eq, regStepCore_some, mkReg_eq] at h1
          injection h1 with hp1 hr2; subst hp1
          obtain ⟨T, t1, t2, t3, t4, t5, t6⟩ := (reg_sound_aux M enc κ f d a P2 haccP' hr2.symm
            (by simp) rfl rfl (AROSimInv.init M eS (enc a) S_a)
            (by rw [AROSM.cfgSpace_le_iff]; intro i; simp [AROSM.initCfg_eq])
            (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).1 (by omega)
          exact (hdec a).mpr ⟨T, t1, t2, t3, by simpa using t4, by simpa using t5,
            by simpa [polOfNat_zero, polOfNat_one, polOfNat_two, polOfNat_add3,
              ForallCompTree.alternation_eq] using t6⟩

end

end Papers.arxiv_2208_12543
