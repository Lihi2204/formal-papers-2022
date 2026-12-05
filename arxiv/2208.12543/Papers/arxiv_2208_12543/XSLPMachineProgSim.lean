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


public import Papers.arxiv_2208_12543.XSLPMachineProgCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Virtual-Prefix TM Simulation for `compileAROSM`

Simulates a tidy `MultiTapeTM k Bool Q` running on virtual input `frame reg ++ input` inside
`compileAROSM tm` using `DetSteps`.
-/

namespace Papers.arxiv_2208_12543

open Turing Turing.MultiTapeTM

public section

/-! ### Virtual-prefix simulation of a tidy `MultiTapeTM` -/

/-- Maps a configuration `c` of `tm` on virtual input `frame reg ++ input` to its corresponding
configuration in `compileAROSM tm`. -/
def simCfg {k : ℕ} {Q : Type} (reg input stk : List Bool)
    (c : Cfg k Bool Q (frame reg ++ input)) : Cfg (k + 3) Bool (ProgState Q) input where
  state := match c.state with
    | none => some .rewOutStart
    | some q =>
      if c.inputPos.val = 0 then some (.simLeft q)
      else if c.inputPos.val ≤ (frame reg).length then some (.simPre q)
      else some (.simReal q)
  inputPos :=
    if h : c.inputPos.val ≤ (frame reg).length then ⟨1, by omega⟩
    else ⟨c.inputPos.val - (frame reg).length, by
      have hlt := c.inputPos.isLt; simp only [List.length_append] at hlt; omega⟩
  workTapes i := match h : i.1 with
    | 0 => fun _ => none
    | 1 => tapeAt 1 (frame reg)
    | 2 => tapeAt 0 c.output
    | j + 3 => c.workTapes ⟨j, by omega⟩
  workTapePos i := match h : i.1 with
    | 0 => 0
    | 1 => if c.inputPos.val ≤ (frame reg).length then (c.inputPos.val : ℤ)
           else ((frame reg).length + 1 : ℤ)
    | 2 => (c.output.length : ℤ)
    | j + 3 => c.workTapePos ⟨j, by omega⟩
  output := stk

theorem simCfg_space_le {k : ℕ} {Q : Type} {reg input stk : List Bool}
    {c : Cfg k Bool Q (frame reg ++ input)} {S : ℕ}
    (hreg : (frame reg).length + 1 ≤ S)
    (hout : c.output.length ≤ S)
    (hwork : ∀ i : Fin k, (c.workTapePos i).natAbs ≤ S) :
    AROSM.cfgSpace (simCfg reg input stk c) ≤ S := by
  rw [AROSM.cfgSpace_le_iff]
  intro i
  simp only [simCfg]
  split
  · simp
  · split_ifs <;> omega
  · omega
  · next j hj => exact hwork ⟨j, by omega⟩

theorem simCfg_inputSymbol_inPre {k : ℕ} {Q : Type} {reg input stk : List Bool}
    {c : Cfg k Bool Q (frame reg ++ input)}
    (hpos : 1 ≤ c.inputPos.val) (hle : c.inputPos.val ≤ (frame reg).length) :
    c.inputSymbol = (simCfg reg input stk c).workTapeSymbols ⟨1, by omega⟩ := by
  have hidx : c.inputPos.val - 1 < (frame reg).length := by omega
  have h1 : c.inputSymbol = some (frame reg)[c.inputPos.val - 1] := by
    have hlt : c.inputPos.val - 1 < (frame reg ++ input).length := by
      simp only [List.length_append]; omega
    have hin := Turing.inputSymbolInner (cfg := c) (c.inputPos.val - 1) (by omega) hlt
    rw [hin, List.getElem_append_left hidx]
  have h2 : (simCfg reg input stk c).workTapeSymbols ⟨1, by omega⟩ =
      some (frame reg)[c.inputPos.val - 1] := by
    simp only [cfg_workTapeSymbols_eq, simCfg, hle, ↓reduceIte]
    have heq : (c.inputPos.val : ℤ) = 1 + ((c.inputPos.val - 1 : ℕ) : ℤ) := by omega
    rw [heq, tapeAt_get 1 (frame reg) hidx]
  rw [h1, h2]

theorem simCfg_inputSymbol_inReal {k : ℕ} {Q : Type} {reg input stk : List Bool}
    {c : Cfg k Bool Q (frame reg ++ input)}
    (hgt : (frame reg).length < c.inputPos.val) :
    c.inputSymbol = (simCfg reg input stk c).inputSymbol := by
  have hnot : ¬ c.inputPos.val ≤ (frame reg).length := by omega
  have hlt_all := c.inputPos.isLt
  simp only [List.length_append] at hlt_all
  by_cases hright : c.inputPos.val = (frame reg).length + input.length + 1
  · have h1 : c.inputSymbol = none :=
      Turing.inputSymbol_eq_none_of_boundary (Or.inr (by
        simp only [List.length_append]; exact hright))
    have h2 : (simCfg reg input stk c).inputSymbol = none := by
      refine Turing.inputSymbol_eq_none_of_boundary (Or.inr ?_)
      simp only [simCfg, hnot, ↓reduceDIte]
      omega
    rw [h1, h2]
  · set p := c.inputPos.val - (frame reg).length - 1
    have hp : p < input.length := by omega
    have h1 : c.inputSymbol = some input[p] := by
      have hin := Turing.inputSymbolInner (cfg := c) ((frame reg).length + p)
        (by omega) (by simp only [List.length_append]; omega)
      rw [hin, List.getElem_append_right (Nat.le_add_right _ _)]
      simp
    have h2 : (simCfg reg input stk c).inputSymbol = some input[p] := by
      refine Turing.inputSymbolInner (cfg := simCfg reg input stk c) p ?_ hp
      simp only [simCfg, hnot, ↓reduceDIte]
      omega
    rw [h1, h2]

theorem simCfg_subWorkSyms {k : ℕ} {Q : Type} (reg input stk : List Bool)
    (c : Cfg k Bool Q (frame reg ++ input)) :
    subWorkSyms (simCfg reg input stk c).workTapeSymbols = c.workTapeSymbols := by
  funext i
  simp [subWorkSyms_eq, cfg_workTapeSymbols_eq, simCfg]

/-- Helper bounding head excursion on any tape along a `RunPath` by `p.space`. -/
theorem runPath_head_natAbs_le_space {k : ℕ} {Q : Type} {w : List Bool}
    {tm : MultiTapeTM k Bool Q} (p : tm.RunPath w)
    (hhead : ∀ i, p.head.workTapePos i = 0)
    (j : Fin (p.length + 1)) (i : Fin k) :
    ((p j).workTapePos i).natAbs ≤ p.space := by
  suffices h : ((p j).workTapePos i).natAbs ≤ p.spaceUsedByTape i by
    exact h.trans (Finset.single_le_sum (f := fun t => p.spaceUsedByTape t)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  set z := (p j).workTapePos i
  have hsub : (if 0 ≤ z then Finset.Icc (0 : ℤ) z else Finset.Icc z 0) ⊆
      p.visitedByTapeHead i := by
    intro x hx
    have hreach : ∀ (m : ℕ) (hm : m < p.length + 1),
        ∀ y : ℤ, (0 ≤ y ∧ y ≤ (p ⟨m, hm⟩).workTapePos i) ∨
                 ((p ⟨m, hm⟩).workTapePos i ≤ y ∧ y ≤ 0) →
          ∃ r : Fin (p.length + 1), (p r).workTapePos i = y := by
      intro m
      induction m with
      | zero =>
        intro hm y hy
        have h0 : (p ⟨0, hm⟩).workTapePos i = 0 := hhead i
        have hy0 : y = 0 := by omega
        exact ⟨⟨0, hm⟩, by rw [h0, hy0]⟩
      | succ m ih =>
        intro hm y hy
        have hstep := p.step ⟨m, by omega⟩
        change (match (p ⟨m, by omega⟩).state with
          | none => p ⟨m + 1, hm⟩ = p ⟨m, by omega⟩
          | some q => ∃ a, tm.toMultiTapeNTM.Tr q (p ⟨m, by omega⟩).inputSymbol
              (p ⟨m, by omega⟩).workTapeSymbols a ∧ p ⟨m + 1, hm⟩ = a.apply (p ⟨m, by omega⟩))
          at hstep
        cases hq : (p ⟨m, by omega⟩).state with
        | none =>
          rw [hq] at hstep
          have hpos_eq : (p ⟨m + 1, hm⟩).workTapePos i = (p ⟨m, by omega⟩).workTapePos i :=
            congrArg (fun cfg => cfg.workTapePos i) hstep
          rw [hpos_eq] at hy
          exact ih (by omega) y hy
        | some q =>
          rw [hq] at hstep
          obtain ⟨act, _, hnext⟩ := hstep
          have hdiff : |(p ⟨m + 1, hm⟩).workTapePos i - (p ⟨m, by omega⟩).workTapePos i| ≤ 1 := by
            rw [hnext]; exact workTapePos_apply_le act (p ⟨m, by omega⟩) i
          by_cases heq : y = (p ⟨m + 1, hm⟩).workTapePos i
          · exact ⟨⟨m + 1, hm⟩, heq.symm⟩
          · apply ih (by omega) y
            rw [abs_le] at hdiff
            omega
    rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
    have hcond : (0 ≤ x ∧ x ≤ z) ∨ (z ≤ x ∧ x ≤ 0) := by
      split_ifs at hx with hz0
      · left; exact Finset.mem_Icc.mp hx
      · right; exact Finset.mem_Icc.mp hx
    obtain ⟨r, hr⟩ := hreach j.1 j.2 x hcond
    exact ⟨p r, ⟨r, rfl⟩, hr⟩
  have hcard := Finset.card_le_card hsub
  change _ ≤ p.spaceUsedByTape i at hcard
  split_ifs at hcard with hz0
  · rw [Int.card_Icc] at hcard; omega
  · rw [Int.card_Icc] at hcard; omega

/-- One step of `tm` on virtual input `frame reg ++ input` corresponds to `1` or `2` deterministic
zero-push steps of `compileAROSM tm` between `simCfg` configurations. -/
noncomputable def detSteps_simOneStep {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q)
    (reg input stk : List Bool) {S : ℕ}
    {c c' : Cfg k Bool Q (frame reg ++ input)}
    (hstep : tm.Step c c')
    (hreg : (frame reg).length + 1 ≤ S)
    (hout : c.output.length ≤ S) (hout' : c'.output.length ≤ S)
    (hwork : ∀ i, (c.workTapePos i).natAbs ≤ S)
    (hwork' : ∀ i, (c'.workTapePos i).natAbs ≤ S) :
    DetSteps (compileAROSM tm) input S (simCfg reg input stk c) (simCfg reg input stk c') := by
  change (match c.state with
    | none => c' = c
    | some q => ∃ a, tm.toMultiTapeNTM.Tr q c.inputSymbol c.workTapeSymbols a ∧ c' = a.apply c)
    at hstep
  by_cases hnone : c.state = none
  · rw [hnone] at hstep
    subst hstep
    exact DetSteps.refl (simCfg_space_le hreg hout hwork)
  let q : Q := c.state.get (Option.isSome_iff_ne_none.mpr hnone)
  have hq : c.state = some q := (Option.some_get _).symm
  let act : Action k Bool Q := tm.tr q c.inputSymbol c.workTapeSymbols
  have hact : tm.tr q c.inputSymbol c.workTapeSymbols = act := rfl
  have hc' : c' = act.apply c := by
    rw [hq] at hstep
    obtain ⟨a, htr, hca⟩ := hstep
    rw [← MultiTapeTM.tr_iff.mp htr] at hca
    exact hca
  have hsp_c : AROSM.cfgSpace (simCfg reg input stk c) ≤ S :=
    simCfg_space_le hreg hout hwork
  have hsp_c' : AROSM.cfgSpace (simCfg reg input stk c') ≤ S :=
    simCfg_space_le hreg hout' hwork'
  have hsw := simCfg_subWorkSyms reg input stk c
  have hframe_pos : 1 ≤ (frame reg).length := by simp [length_frame]
  have hlt_c := c.inputPos.isLt
  simp only [List.length_append] at hlt_c
  -- Helper showing tape 2 and tapes 3..k+2 match after `liftSimAct`
  have hlift_tapes : ∀ (inpM m1 : SignType) (stN : Option (ProgState Q)) (i : Fin (k + 3)),
      ((liftSimAct act inpM m1 stN).apply (simCfg reg input stk c)).workTapes i =
      (simCfg reg input stk c').workTapes i := by
    intro inpM m1 stN i
    rcases i with ⟨iv, hiv⟩
    rcases iv with _ | _ | _ | j
    · rfl
    · rfl
    · subst hc'
      cases ho : act.output with
      | none =>
        simp only [Action.apply_state, Action.apply_inputPos, Action.apply_workTapes,
          Action.apply_workTapePos, Action.apply_output, liftSimAct_workTapes, simCfg, ho,
          Option.toList_none, List.append_nil]
      | some b =>
        simp only [Action.apply_state, Action.apply_inputPos, Action.apply_workTapes,
          Action.apply_workTapePos, Action.apply_output,
          liftSimAct_workTapes, simCfg, ho, Option.toList_some]
        simpa using tapeAt_update_append 0 c.output b
    · subst hc'
      simp only [Action.apply_state, Action.apply_inputPos, Action.apply_workTapes,
        Action.apply_workTapePos, Action.apply_output, liftSimAct_workTapes, simCfg]
  have hlift_pos_other : ∀ (inpM m1 : SignType) (stN : Option (ProgState Q)) (i : Fin (k + 3)),
      i.1 ≠ 1 →
      ((liftSimAct act inpM m1 stN).apply (simCfg reg input stk c)).workTapePos i =
      (simCfg reg input stk c').workTapePos i := by
    intro inpM m1 stN i hne
    rcases i with ⟨iv, hiv⟩
    rcases iv with _ | _ | _ | j
    · simp only [Action.apply_workTapePos, liftSimAct_workTapes,
      simCfg, SignType.coe_zero, add_zero]
    · exact absurd rfl hne
    · subst hc'
      cases ho : act.output <;>
        simp [Action.apply_state, Action.apply_inputPos, Action.apply_workTapes,
          Action.apply_workTapePos, Action.apply_output, liftSimAct_workTapes, simCfg, ho]
    · subst hc'
      rfl
  have hcfg_ext : ∀ (a b : Cfg (k + 3) Bool (ProgState Q) input),
      a.state = b.state → a.inputPos = b.inputPos →
      (∀ i, a.workTapes i = b.workTapes i) →
      (∀ i, a.workTapePos i = b.workTapePos i) →
      a.output = b.output → a = b := by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ h1 h2 h3 h4 h5
    simp only at h1 h2 h3 h4 h5
    subst h1 h2 h5
    congr 1
    · funext i; exact h3 i
    · funext i; exact h4 i
  -- Helper proving `liftSimAct` produces `simCfg` whenever state, inputPos, and tape-1 pos match
  have hlift_eq : ∀ (inpM m1 : SignType) (stN : Option (ProgState Q)),
      stN = (simCfg reg input stk c').state →
      moveInputPos (simCfg reg input stk c).inputPos inpM = (simCfg reg input stk c').inputPos →
      (simCfg reg input stk c).workTapePos ⟨1, by omega⟩ + (m1 : ℤ) =
        (simCfg reg input stk c').workTapePos ⟨1, by omega⟩ →
      (liftSimAct act inpM m1 stN).apply (simCfg reg input stk c) = simCfg reg input stk c' := by
    intro inpM m1 stN hst' hinp' hp1'
    refine hcfg_ext _ _ hst' hinp' (hlift_tapes inpM m1 stN) (fun i => ?_)
      (by simp [Action.apply_output, liftSimAct_output, simCfg])
    by_cases hi1 : i.1 = 1
    · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
      rw [hi_eq]; exact hp1'
    · exact hlift_pos_other inpM m1 stN i hi1
  -- Helper proving `mkAct inpM1 (none, 0) (none, 0) (none, 0) none stN` after a `liftSimAct`
  have hmk0_eq : ∀ (inpM0 m10 inpM1 : SignType) (stM stN : Option (ProgState Q)),
      let mid := (liftSimAct act inpM0 m10 stM).apply (simCfg reg input stk c)
      stN = (simCfg reg input stk c').state →
      moveInputPos mid.inputPos inpM1 = (simCfg reg input stk c').inputPos →
      mid.workTapePos ⟨1, by omega⟩ = (simCfg reg input stk c').workTapePos ⟨1, by omega⟩ →
      (mkAct inpM1 (none, 0) (none, 0) (none, 0) none stN).apply mid =
        simCfg reg input stk c' := by
    intro inpM0 m10 inpM1 stM stN mid hst' hinp' hp1'
    refine hcfg_ext _ _ hst' hinp' (fun i => ?_) (fun i => ?_)
      (by simp [mid, Action.apply_output, mkAct_output, liftSimAct_output, simCfg])
    · have htp := hlift_tapes inpM0 m10 stM i
      rcases i with ⟨iv, hiv⟩
      rcases iv with _ | _ | _ | j <;> exact htp
    · by_cases hi1 : i.1 = 1
      · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hi_eq]; simpa [Action.apply_state, Action.apply_inputPos, Action.apply_workTapes,
          Action.apply_workTapePos, Action.apply_output, mkAct_inputTape, mkAct_workTapes,
          mkAct_output, mkAct_state] using hp1'
      · have hpeq := hlift_pos_other inpM0 m10 stM i hi1
        rcases i with ⟨iv, hiv⟩
        rcases iv with _ | _ | _ | j
        · simpa [mid, Action.apply_state, Action.apply_inputPos, Action.apply_workTapes,
          Action.apply_workTapePos, Action.apply_output, mkAct_inputTape, mkAct_workTapes,
          mkAct_output, mkAct_state] using hpeq
        · exact absurd rfl hi1
        · simpa [mid, Action.apply_state, Action.apply_inputPos, Action.apply_workTapes,
          Action.apply_workTapePos, Action.apply_output, mkAct_inputTape, mkAct_workTapes,
          mkAct_output, mkAct_state] using hpeq
        · simpa [mid, Action.apply_state, Action.apply_inputPos, Action.apply_workTapes,
          Action.apply_workTapePos, Action.apply_output, mkAct_inputTape, mkAct_workTapes,
          mkAct_output, mkAct_state] using hpeq
  have hc'_st : c'.state = act.state := by subst hc'; rfl
  have hmv : c'.inputPos = moveInputPos c.inputPos act.inputTape := by subst hc'; rfl
  by_cases h0 : c.inputPos.val = 0
  · -- Case 1: `simLeft q` (`c.inputPos = 0`)
    have hst : (simCfg reg input stk c).state = some (.simLeft q) := by
      simp only [simCfg, hq, h0, ↓reduceIte]
    have hinp0 : c.inputSymbol = none := Turing.inputSymbol_eq_none_of_boundary (Or.inl h0)
    have hact' : tm.tr q none (subWorkSyms (simCfg reg input stk c).workTapeSymbols) = act := by
      rw [hsw, ← hinp0]
    refine DetSteps.step hst rfl hsp_c (by
      dsimp only [compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
        compileAROSM_trDet]; rw [hact']; cases act.inputTape <;> rfl) ?_
    have hpos0 : c.inputPos = 0 := Fin.ext h0
    have heq : (compileAROSM tm).stepDet (.simLeft q) (simCfg reg input stk c) =
        simCfg reg input stk c' := by
      dsimp only [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
        compileAROSM_trDet]; rw [hact']
      cases hm : act.inputTape with
      | neg =>
        have hpos' : c'.inputPos.val = 0 := by rw [hmv, hm, hpos0]; simp
        have hle0 : (0 : ℕ) ≤ (frame reg).length := Nat.zero_le _
        apply hlift_eq
        · simp only [simCfg, hc'_st, hpos', ↓reduceIte]; cases act.state <;> rfl
        · simp only [simCfg, h0, hpos', hle0, ↓reduceDIte, moveInputPos_zero]
        · simp only [simCfg, h0, hpos', hle0, ↓reduceIte, SignType.coe_zero, add_zero]
      | zero =>
        have hpos' : c'.inputPos.val = 0 := by rw [hmv, hm, hpos0]; simp
        have hle0 : (0 : ℕ) ≤ (frame reg).length := Nat.zero_le _
        apply hlift_eq
        · simp only [simCfg, hc'_st, hpos', ↓reduceIte]; cases act.state <;> rfl
        · simp only [simCfg, h0, hpos', hle0, ↓reduceDIte, moveInputPos_zero]
        · simp only [simCfg, h0, hpos', hle0, ↓reduceIte, SignType.coe_zero, add_zero]
      | pos =>
        have hpos' : c'.inputPos.val = 1 := by
          rw [hmv, hm, hpos0]
          exact congrArg Fin.val (moveInputPos_pos_of_ne_right (n := (frame reg ++ input).length)
            (0 : Fin ((frame reg ++ input).length + 2)) (by simp))
        have hle0 : (0 : ℕ) ≤ (frame reg).length := Nat.zero_le _
        apply hlift_eq
        · simp only [simCfg, hc'_st, hpos', Nat.one_ne_zero, ↓reduceIte, hframe_pos]
          cases act.state <;> rfl
        · simp only [simCfg, h0, hpos', hle0, hframe_pos, ↓reduceDIte, moveInputPos_zero]
        · simp only [simCfg, h0, hpos', hle0, hframe_pos, ↓reduceIte, SignType.coe_one,
            Nat.cast_zero, zero_add, Nat.cast_one]
    rw [heq]; exact DetSteps.refl hsp_c'
  · by_cases hle : c.inputPos.val ≤ (frame reg).length
    · -- Case 2: `simPre q` (`1 ≤ c.inputPos ≤ L`)
      have hst : (simCfg reg input stk c).state = some (.simPre q) := by
        simp only [simCfg, hq, h0, hle, ↓reduceIte]
      have hinp_eq := simCfg_inputSymbol_inPre (stk := stk) (c := c) (by omega) hle
      have hact' : tm.tr q ((simCfg reg input stk c).workTapeSymbols ⟨1, by omega⟩)
          (subWorkSyms (simCfg reg input stk c).workTapeSymbols) = act := by
        rw [hsw, ← hinp_eq]
      refine DetSteps.step hst rfl hsp_c (by
        dsimp only [compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
          compileAROSM_trDet]; rw [hact']; cases act.inputTape <;> rfl) ?_
      cases hm : act.inputTape with
      | zero =>
        have hpos' : c'.inputPos.val = c.inputPos.val := by rw [hmv, hm]; simp
        have heq : (compileAROSM tm).stepDet (.simPre q) (simCfg reg input stk c) =
            simCfg reg input stk c' := by
          dsimp only [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
            compileAROSM_trDet]; rw [hact', hm]
          apply hlift_eq
          · simp only [simCfg, hc'_st, hpos', h0, hle, ↓reduceIte]; cases act.state <;> rfl
          · simp only [simCfg, hpos', hle, ↓reduceDIte, moveInputPos_zero]
          · simp only [simCfg, hpos', hle, ↓reduceIte, SignType.coe_zero, add_zero]
        rw [heq]; exact DetSteps.refl hsp_c'
      | neg =>
        have hpos' : c'.inputPos.val = c.inputPos.val - 1 := by
          rw [hmv, hm, moveInputPos_neg_of_ne_left c.inputPos (fun hz => h0 (congrArg Fin.val hz))]
        have hmid_eq : (compileAROSM tm).stepDet (.simPre q) (simCfg reg input stk c) =
            (liftSimAct act 0 (-1) (some (.simChkL act.state))).apply (simCfg reg input stk c) := by
          dsimp only [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
            compileAROSM_trDet]; rw [hact', hm]
        rw [hmid_eq]
        set mid := (liftSimAct act 0 (-1) (some (.simChkL act.state))).apply
          (simCfg reg input stk c)
        have hmid_sp : AROSM.cfgSpace mid ≤ S := by
          rw [AROSM.cfgSpace_le_iff]; intro i
          by_cases hi1 : i.1 = 1
          · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
            rw [hi_eq]
            simp only [mid, Action.apply_workTapePos, liftSimAct_workTapes, simCfg, hle, ↓reduceIte,
              SignType.coe_neg, SignType.coe_one]
            omega
          · rw [hlift_pos_other 0 (-1) (some (.simChkL act.state)) i hi1]
            exact AROSM.cfgSpace_le_iff.mp hsp_c' i
        refine DetSteps.step rfl rfl hmid_sp (by
          dsimp only [compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
            compileAROSM_trDet]; cases mid.workTapeSymbols ⟨1, by omega⟩ <;> rfl) ?_
        have hmid_w1 : mid.workTapeSymbols ⟨1, by omega⟩ =
            tapeAt 1 (frame reg) (c.inputPos.val - 1 : ℤ) := by
          simp only [mid, cfg_workTapeSymbols_eq, Action.apply_workTapes, Action.apply_workTapePos,
            liftSimAct_workTapes, simCfg, hle, ↓reduceIte, SignType.coe_neg, SignType.coe_one]
          congr 1
        have hmid_fin : (compileAROSM tm).stepDet (.simChkL act.state) mid =
            simCfg reg input stk c' := by
          by_cases h1 : c.inputPos.val = 1
          · have hw1_none : mid.workTapeSymbols ⟨1, by omega⟩ = none := by
              rw [hmid_w1, h1]; simpa using tapeAt_before 1 (frame reg)
            have hpos0' : c'.inputPos.val = 0 := by omega
            have hle0' : c'.inputPos.val ≤ (frame reg).length := by omega
            dsimp only [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind,
              compileAROSM_trBranch, compileAROSM_trDet]; rw [hw1_none]
            apply hmk0_eq 0 (-1) 0 (some (.simChkL act.state))
            · simp only [simCfg, hc'_st, hpos0', ↓reduceIte]; cases act.state <;> rfl
            · simp only [Action.apply_inputPos, liftSimAct_inputTape, simCfg, hle, hle0',
              ↓reduceDIte, moveInputPos_zero]
            · simp only [Action.apply_workTapePos, liftSimAct_workTapes, simCfg, hle, hle0',
              ↓reduceIte, SignType.coe_neg, SignType.coe_one]
              omega
          · have hw1_some : mid.workTapeSymbols ⟨1, by omega⟩ =
                some ((frame reg)[c.inputPos.val - 2]'(by omega)) := by
              rw [hmid_w1]
              have heq : (c.inputPos.val : ℤ) - 1 = 1 + ((c.inputPos.val - 2 : ℕ) : ℤ) := by omega
              rw [heq]; exact tapeAt_get 1 (frame reg) (by omega)
            have hpne : c'.inputPos.val ≠ 0 := by omega
            have hple : c'.inputPos.val ≤ (frame reg).length := by omega
            dsimp only [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind,
              compileAROSM_trBranch, compileAROSM_trDet]; rw [hw1_some]
            apply hmk0_eq 0 (-1) 0 (some (.simChkL act.state))
            · simp only [simCfg, hc'_st, hpne, hple, ↓reduceIte]; cases act.state <;> rfl
            · simp only [Action.apply_inputPos, liftSimAct_inputTape, simCfg, hle, hple,
              ↓reduceDIte, moveInputPos_zero]
            · simp only [Action.apply_workTapePos, liftSimAct_workTapes, simCfg, hle, hple,
              ↓reduceIte, SignType.coe_neg, SignType.coe_one]
              omega
        rw [hmid_fin]; exact DetSteps.refl hsp_c'
      | pos =>
        have hpos' : c'.inputPos.val = c.inputPos.val + 1 := by
          rw [hmv, hm, moveInputPos_pos_of_ne_right c.inputPos
            (by simp only [List.length_append]; omega)]
        have hmid_eq : (compileAROSM tm).stepDet (.simPre q) (simCfg reg input stk c) =
            (liftSimAct act 0 1 (some (.simChkR act.state))).apply (simCfg reg input stk c) := by
          dsimp only [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
            compileAROSM_trDet]; rw [hact', hm]
        rw [hmid_eq]
        set mid := (liftSimAct act 0 1 (some (.simChkR act.state))).apply (simCfg reg input stk c)
        have hmid_sp : AROSM.cfgSpace mid ≤ S := by
          rw [AROSM.cfgSpace_le_iff]; intro i
          by_cases hi1 : i.1 = 1
          · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
            rw [hi_eq]
            simp only [mid, Action.apply_workTapePos, liftSimAct_workTapes, simCfg, hle, ↓reduceIte,
              SignType.coe_one]
            omega
          · rw [hlift_pos_other 0 1 (some (.simChkR act.state)) i hi1]
            exact AROSM.cfgSpace_le_iff.mp hsp_c' i
        refine DetSteps.step rfl rfl hmid_sp (by
          dsimp only [compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
            compileAROSM_trDet]; cases mid.workTapeSymbols ⟨1, by omega⟩ <;> rfl) ?_
        have hmid_w1 : mid.workTapeSymbols ⟨1, by omega⟩ =
            tapeAt 1 (frame reg) (c.inputPos.val + 1 : ℤ) := by
          simp only [mid, cfg_workTapeSymbols_eq, Action.apply_workTapes, Action.apply_workTapePos,
            liftSimAct_workTapes, simCfg, hle, ↓reduceIte, SignType.coe_one]
        have hmid_fin : (compileAROSM tm).stepDet (.simChkR act.state) mid =
            simCfg reg input stk c' := by
          by_cases hL : c.inputPos.val = (frame reg).length
          · have hw1_none : mid.workTapeSymbols ⟨1, by omega⟩ = none := by
              rw [hmid_w1, hL]; simpa [add_comm] using tapeAt_after 1 (frame reg)
            have hpne : c'.inputPos.val ≠ 0 := by omega
            have hpnot : ¬ c'.inputPos.val ≤ (frame reg).length := by omega
            dsimp only [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind,
              compileAROSM_trBranch, compileAROSM_trDet]; rw [hw1_none]
            apply hmk0_eq 0 1 0 (some (.simChkR act.state))
            · simp only [simCfg, hc'_st, hpne, hpnot, ↓reduceIte]; cases act.state <;> rfl
            · simp only [Action.apply_inputPos, liftSimAct_inputTape, simCfg, hle, hpnot,
              ↓reduceDIte, moveInputPos_zero]
              apply Fin.ext; simp [hpos', hL]
            · simp only [Action.apply_workTapePos, liftSimAct_workTapes, simCfg, hle, hpnot,
              ↓reduceIte, SignType.coe_one]
              omega
          · have hw1_some : mid.workTapeSymbols ⟨1, by omega⟩ =
                some ((frame reg)[c.inputPos.val]'(by omega)) := by
              rw [hmid_w1]
              have heq : (c.inputPos.val : ℤ) + 1 = 1 + (c.inputPos.val : ℤ) := by omega
              rw [heq]; exact tapeAt_get 1 (frame reg) (by omega)
            have hpne : c'.inputPos.val ≠ 0 := by omega
            have hple : c'.inputPos.val ≤ (frame reg).length := by omega
            dsimp only [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind,
              compileAROSM_trBranch, compileAROSM_trDet]; rw [hw1_some]
            apply hmk0_eq 0 1 0 (some (.simChkR act.state))
            · simp only [simCfg, hc'_st, hpne, hple, ↓reduceIte]; cases act.state <;> rfl
            · simp only [Action.apply_inputPos, liftSimAct_inputTape, simCfg, hle, hple,
              ↓reduceDIte, moveInputPos_zero]
            · simp only [Action.apply_workTapePos, liftSimAct_workTapes, simCfg, hle, hple,
              ↓reduceIte, SignType.coe_one]
              omega
        rw [hmid_fin]; exact DetSteps.refl hsp_c'
    · -- Case 3: `simReal q` (`c.inputPos > L`)
      have hgt : (frame reg).length < c.inputPos.val := by omega
      have hst : (simCfg reg input stk c).state = some (.simReal q) := by
        simp only [simCfg, hq, h0, hle, ↓reduceIte]
      have hinp_eq := simCfg_inputSymbol_inReal (stk := stk) (c := c) hgt
      have hact' : tm.tr q (simCfg reg input stk c).inputSymbol
          (subWorkSyms (simCfg reg input stk c).workTapeSymbols) = act := by
        rw [hsw, ← hinp_eq]
      refine DetSteps.step hst rfl hsp_c (by
        dsimp only [compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
          compileAROSM_trDet]; rw [hact']; cases act.inputTape <;> rfl) ?_
      cases hm : act.inputTape with
      | zero =>
        have hpos' : c'.inputPos.val = c.inputPos.val := by rw [hmv, hm]; simp
        have heq : (compileAROSM tm).stepDet (.simReal q) (simCfg reg input stk c) =
            simCfg reg input stk c' := by
          dsimp only [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
            compileAROSM_trDet]; rw [hact', hm]
          apply hlift_eq
          · simp only [simCfg, hc'_st, hpos', h0, hle, ↓reduceIte]; cases act.state <;> rfl
          · change moveInputPos _ 0 = _
            rw [moveInputPos_zero]; simp only [simCfg, hpos', hle, ↓reduceDIte]
          · simp only [simCfg, hpos', hle, ↓reduceIte, SignType.coe_zero, add_zero]
        rw [heq]; exact DetSteps.refl hsp_c'
      | pos =>
        have hpos1 : (SignType.pos : ℤ) = 1 := rfl
        have hpos' : c'.inputPos.val = min ((frame reg).length + input.length + 1)
            (c.inputPos.val + 1) := by
          have hv := val_moveInputPos_eq c.inputPos .pos
          rw [hmv, hm]; simp only [List.length_append, hpos1] at hv; omega
        have hpnot : ¬ c'.inputPos.val ≤ (frame reg).length := by omega
        have hpne : c'.inputPos.val ≠ 0 := by omega
        have heq : (compileAROSM tm).stepDet (.simReal q) (simCfg reg input stk c) =
            simCfg reg input stk c' := by
          dsimp only [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
            compileAROSM_trDet]; rw [hact', hm]
          apply hlift_eq
          · simp only [simCfg, hc'_st, hpne, hpnot, ↓reduceIte]; cases act.state <;> rfl
          · simp only [simCfg, hle, hpnot, ↓reduceDIte]
            apply Fin.ext
            have hv := val_moveInputPos_eq
              (⟨c.inputPos.val - (frame reg).length, by omega⟩ : Fin (input.length + 2)) .pos
            simp only [hpos1] at hv
            change (moveInputPos _ .pos).val = _
            dsimp only at hv ⊢
            omega
          · simp only [simCfg, hle, hpnot, ↓reduceIte, SignType.coe_zero, add_zero]
        rw [heq]; exact DetSteps.refl hsp_c'
      | neg =>
        have hpos' : c'.inputPos.val = c.inputPos.val - 1 := by
          rw [hmv, hm, moveInputPos_neg_of_ne_left c.inputPos (fun hz => h0 (congrArg Fin.val hz))]
        have hmid_eq : (compileAROSM tm).stepDet (.simReal q) (simCfg reg input stk c) =
            (liftSimAct act (-1) 0 (some (.simChkRL act.state))).apply
              (simCfg reg input stk c) := by
          dsimp only [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
            compileAROSM_trDet]; rw [hact', hm]
        rw [hmid_eq]
        set mid := (liftSimAct act (-1) 0 (some (.simChkRL act.state))).apply
          (simCfg reg input stk c)
        have hmid_sp : AROSM.cfgSpace mid ≤ S := by
          rw [AROSM.cfgSpace_le_iff]; intro i
          by_cases hi1 : i.1 = 1
          · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
            rw [hi_eq]
            simp only [mid, Action.apply_workTapePos, liftSimAct_workTapes, simCfg, hle, ↓reduceIte,
              SignType.coe_zero, add_zero]
            omega
          · rw [hlift_pos_other (-1) 0 (some (.simChkRL act.state)) i hi1]
            exact AROSM.cfgSpace_le_iff.mp hsp_c' i
        refine DetSteps.step rfl rfl hmid_sp (by
          dsimp only [compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
            compileAROSM_trDet]; cases mid.inputSymbol <;> rfl) ?_
        have hmid_ipos : mid.inputPos.val = c.inputPos.val - (frame reg).length - 1 := by
          simp only [mid, Action.apply_inputPos, liftSimAct_inputTape, simCfg, hle, ↓reduceDIte]
          have hneg1 : ((-1 : SignType) : ℤ) = -1 := rfl
          have hv := val_moveInputPos_eq
            (⟨c.inputPos.val - (frame reg).length, by omega⟩ : Fin (input.length + 2)) (-1)
          simp only [hneg1] at hv
          omega
        have hmid_fin : (compileAROSM tm).stepDet (.simChkRL act.state) mid =
            simCfg reg input stk c' := by
          by_cases hbd : c.inputPos.val = (frame reg).length + 1
          · have hinp_none : mid.inputSymbol = none :=
              Turing.inputSymbol_eq_none_of_boundary (Or.inl (by omega))
            have hple : c'.inputPos.val ≤ (frame reg).length := by omega
            have hpne : c'.inputPos.val ≠ 0 := by omega
            dsimp only [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind,
              compileAROSM_trBranch, compileAROSM_trDet]; rw [hinp_none]
            refine hcfg_ext _ _ ?_ ?_ (fun i => ?_) (fun i => ?_)
              (by simp [mid, Action.apply_output, mkAct_output, liftSimAct_output, simCfg])
            · simp only [Action.apply_state, mkAct_state, simCfg, hc'_st, hpne, hple, ↓reduceIte]
              cases act.state <;> rfl
            · simp only [Action.apply_inputPos, mkAct_inputTape, simCfg, hple, ↓reduceDIte]
              apply Fin.ext
              have hpos1 : (SignType.pos : ℤ) = 1 := rfl
              have hv := val_moveInputPos_eq mid.inputPos .pos
              simp only [hpos1] at hv
              change (moveInputPos mid.inputPos .pos).val = 1
              omega
            · have htp := hlift_tapes (-1) 0 (some (.simChkRL act.state)) i
              rcases i with ⟨iv, hiv⟩
              rcases iv with _ | _ | _ | j <;> exact htp
            · by_cases hi1 : i.1 = 1
              · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
                rw [hi_eq]
                simp only [mid, Action.apply_workTapePos, mkAct_workTapes, liftSimAct_workTapes,
                  simCfg, hle, hple, ↓reduceIte,
                  SignType.coe_zero, SignType.coe_neg, SignType.coe_one, add_zero]
                omega
              · have hpeq := hlift_pos_other (-1) 0 (some (.simChkRL act.state)) i hi1
                rcases i with ⟨iv, hiv⟩
                rcases iv with _ | _ | _ | j
                · simpa [mid, Action.apply_state, Action.apply_inputPos, Action.apply_workTapes,
                  Action.apply_workTapePos, Action.apply_output, mkAct_inputTape, mkAct_workTapes,
                  mkAct_output, mkAct_state] using hpeq
                · exact absurd rfl hi1
                · simpa [mid, Action.apply_state, Action.apply_inputPos, Action.apply_workTapes,
                  Action.apply_workTapePos, Action.apply_output, mkAct_inputTape, mkAct_workTapes,
                  mkAct_output, mkAct_state] using hpeq
                · simpa [mid, Action.apply_state, Action.apply_inputPos, Action.apply_workTapes,
                  Action.apply_workTapePos, Action.apply_output, mkAct_inputTape, mkAct_workTapes,
                  mkAct_output, mkAct_state] using hpeq
          · set idx := c.inputPos.val - (frame reg).length - 2
            have hidx : idx < input.length := by omega
            have hinp_some : mid.inputSymbol = some input[idx] :=
              Turing.inputSymbolInner (cfg := mid) idx (by omega) hidx
            have hpnot : ¬ c'.inputPos.val ≤ (frame reg).length := by omega
            have hpne : c'.inputPos.val ≠ 0 := by omega
            dsimp only [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind,
              compileAROSM_trBranch, compileAROSM_trDet]; rw [hinp_some]
            apply hmk0_eq (-1) 0 0 (some (.simChkRL act.state))
            · simp only [simCfg, hc'_st, hpne, hpnot, ↓reduceIte]; cases act.state <;> rfl
            · rw [moveInputPos_zero]
              apply Fin.ext
              change mid.inputPos.val = (simCfg reg input stk c').inputPos.val
              rw [hmid_ipos]
              simp only [simCfg, hpnot, ↓reduceDIte]
              omega
            · simp only [Action.apply_workTapePos, liftSimAct_workTapes, simCfg, hle, hpnot,
              ↓reduceIte, SignType.coe_zero, add_zero]
        rw [hmid_fin]; exact DetSteps.refl hsp_c'

/-- Simulating a full tidy run of `tm` on `frame reg ++ input` producing `out`. -/
noncomputable def detSteps_simRun {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q)
    (reg input out stk : List Bool) {t s S : ℕ}
    (htidy : tm.ComputesTidilyInTimeAndSpace (frame reg ++ input) out t s)
    (hS1 : (frame reg).length + 1 ≤ S)
    (hS2 : out.length ≤ S)
    (hS3 : s ≤ S) :
    DetSteps (compileAROSM tm) input S (loopCfg tm input reg stk)
      (stdCfg input (some .rewOutStart) (fun _ => none) (tapeAt 1 (frame reg)) (tapeAt 0 out)
        0 1 (out.length : ℤ) stk) := by
  have hp_ex := (MultiTapeTM.computesTidily_iff.mp htidy)
  let p : tm.RunPath (frame reg ++ input) := Classical.choose hp_ex
  have hp_spec := Classical.choose_spec hp_ex
  obtain ⟨hhead, hlast, _, hspace⟩ := hp_spec
  have hhead_pos : ∀ i, p.head.workTapePos i = 0 := by
    intro i; rw [hhead]; simp [wordsCfg]
  have hout_le : ∀ j : Fin (p.length + 1), (p j).output.length ≤ out.length := by
    intro j
    have hmono : ∀ (a b : ℕ) (ha : a ≤ b) (hb : b < p.length + 1),
        (p ⟨a, by omega⟩).output.length ≤ (p ⟨b, hb⟩).output.length := by
      intro a b ha hb
      induction b with
      | zero =>
        rcases Nat.le_zero.mp ha with rfl
        exact le_rfl
      | succ b ih =>
        by_cases hab : a ≤ b
        · refine (ih hab (by omega)).trans ?_
          have hstep := p.step ⟨b, by omega⟩
          change (match (p ⟨b, by omega⟩).state with
            | none => p ⟨b + 1, hb⟩ = p ⟨b, by omega⟩
            | some q => ∃ act, tm.Tr q (p ⟨b, by omega⟩).inputSymbol
                (p ⟨b, by omega⟩).workTapeSymbols act ∧
                p ⟨b + 1, hb⟩ = act.apply (p ⟨b, by omega⟩)) at hstep
          cases hq : (p ⟨b, by omega⟩).state with
          | none =>
            rw [hq] at hstep
            exact le_of_eq (congrArg (fun cfg => cfg.output.length) hstep.symm)
          | some q =>
            rw [hq] at hstep
            obtain ⟨act, _, hnx⟩ := hstep
            rw [hnx]; simp [Action.apply_output]
        · have hab_eq : a = b + 1 := by omega
          subst hab_eq
          exact le_rfl
    have hfin := hmono j.1 p.length (Nat.le_of_lt_succ j.2) (Nat.lt_succ_self _)
    have hlast' : (p ⟨p.length, Nat.lt_succ_self _⟩).output = out := by
      change p.last.output = out; rw [hlast]; simp [wordsCfg]
    simpa [hlast'] using hfin
  have hsim_all : ∀ (m : ℕ) (hm : m < p.length + 1),
      DetSteps (compileAROSM tm) input S (simCfg reg input stk p.head)
        (simCfg reg input stk (p ⟨m, hm⟩)) := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact DetSteps.refl (simCfg_space_le hS1 ((hout_le ⟨0, hm⟩).trans hS2)
        (fun i => (runPath_head_natAbs_le_space p hhead_pos ⟨0, hm⟩ i).trans (hspace.trans hS3)))
    | succ m ih =>
      intro hm
      refine (ih (by omega)).trans ?_
      exact detSteps_simOneStep tm reg input stk (p.step ⟨m, by omega⟩) hS1
        ((hout_le ⟨m, by omega⟩).trans hS2) ((hout_le ⟨m + 1, hm⟩).trans hS2)
        (fun i => (runPath_head_natAbs_le_space p hhead_pos ⟨m, by omega⟩ i).trans
          (hspace.trans hS3))
        (fun i => (runPath_head_natAbs_le_space p hhead_pos ⟨m + 1, hm⟩ i).trans
          (hspace.trans hS3))
  have hrun := hsim_all p.length (Nat.lt_succ_self _)
  have hcfg_ext : ∀ (a b : Cfg (k + 3) Bool (ProgState Q) input),
      a.state = b.state → a.inputPos = b.inputPos →
      (∀ i, a.workTapes i = b.workTapes i) →
      (∀ i, a.workTapePos i = b.workTapePos i) →
      a.output = b.output → a = b := by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ h1 h2 h3 h4 h5
    simp only at h1 h2 h3 h4 h5
    subst h1 h2 h5
    congr 1
    · funext i; exact h3 i
    · funext i; exact h4 i
  have hstart : simCfg reg input stk p.head = loopCfg tm input reg stk := by
    rw [hhead]
    have hfp : 1 ≤ (frame reg).length := by simp [length_frame]
    refine hcfg_ext _ _ ?_ ?_ (fun i => ?_) (fun i => ?_) rfl
    · simp only [simCfg, loopCfg_eq, stdCfg_state,
      wordsCfg, Fin.val_one, Nat.one_ne_zero, hfp, ↓reduceIte]
    · simp only [simCfg, loopCfg_eq, stdCfg_inputPos, wordsCfg, Fin.val_one, hfp, ↓reduceDIte]
      exact Fin.ext rfl
    · rcases i with ⟨iv, hiv⟩
      rcases iv with _ | _ | _ | j
      · rfl
      · rfl
      · simp only [simCfg, loopCfg_eq, stdCfg_workTapes, wordsCfg, tapeAt_nil]
      · funext z; simp [simCfg, loopCfg_eq, stdCfg_workTapes, wordsCfg]
    · rcases i with ⟨iv, hiv⟩
      rcases iv with _ | _ | _ | j
      · rfl
      · simp only [simCfg, loopCfg_eq,
        stdCfg_workTapePos, wordsCfg, Fin.val_one, hfp, ↓reduceIte, Nat.cast_one]
      · simp only [simCfg, loopCfg_eq, stdCfg_workTapePos, wordsCfg, List.length_nil, Nat.cast_zero]
      · rfl
  have hend : simCfg reg input stk (p ⟨p.length, Nat.lt_succ_self _⟩) =
      stdCfg input (some .rewOutStart) (fun _ => none) (tapeAt 1 (frame reg)) (tapeAt 0 out)
        0 1 (out.length : ℤ) stk := by
    change simCfg reg input stk p.last = _
    rw [hlast]
    have hfp : 1 ≤ (frame reg).length := by simp [length_frame]
    refine hcfg_ext _ _ ?_ ?_ (fun i => ?_) (fun i => ?_) rfl
    · simp only [simCfg, stdCfg_state, wordsCfg]
    · simp only [simCfg, stdCfg_inputPos, wordsCfg, Fin.val_one, hfp, ↓reduceDIte]
      exact Fin.ext rfl
    · rcases i with ⟨iv, hiv⟩
      rcases iv with _ | _ | _ | j
      · rfl
      · rfl
      · rfl
      · funext z; simp [simCfg, stdCfg_workTapes, wordsCfg]
    · rcases i with ⟨iv, hiv⟩
      rcases iv with _ | _ | _ | j
      · rfl
      · simp only [simCfg, stdCfg_workTapePos, wordsCfg, Fin.val_one, hfp, ↓reduceIte, Nat.cast_one]
      · rfl
      · rfl
  rw [hstart, hend] at hrun
  exact hrun


end

end Papers.arxiv_2208_12543
