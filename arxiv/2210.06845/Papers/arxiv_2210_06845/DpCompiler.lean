/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ganian, Thekla Hamm, Viktoriia
   Korchemna, Karolina Okrasa, Kirill Simonov, "The Fine-Grained Complexity of Graph
   Homomorphism Parameterized by Clique-Width", arXiv:2210.06845,
   https://arxiv.org/abs/2210.06845, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.66. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06845.DpTransitions

import Mathlib.Tactic.Linarith

/-!
# Two-Pass Live-Label RPN Compiler and Stack Invariant (`arXiv:2210.06845`, Section 3)

Defines `compileGridCmds` via forward presence tracking (`pass1Step`) and backward demand
propagation (`pass2Step`), proving both `SafeMacro` and exact equivalence to `HomGivenCw H`.
-/

public section

open Cslib.Complexity Function PaperLib PaperLib.Computability PaperLib.SimpleGraph Set

namespace Papers.arxiv_2210_06845

/-! ### 2. Two-Pass Polynomial-Time RPN Compiler (`compileGridCmds`) -/

/-- Forward pass log entry `(op, (valid, (P₁, P₂)))`. -/
abbrev LogEntry := (ℕ × (ℕ × ℕ)) × (Bool × (List Bool × List Bool))

/-- Single forward-pass step recording active-label presence bit-vectors along RPN instructions. -/
@[expose]
def pass1Step (par : ℕ × List ℕ) (st : List (List Bool) × List LogEntry)
    (op : ℕ × (ℕ × ℕ)) : List (List Bool) × List LogEntry :=
  let k := par.1
  let act := par.2
  let m := act.length
  let pStk := st.1
  let revLog := st.2
  let tag := op.1
  let a := op.2.1
  let b := op.2.2
  if tag == 0 then
    let P₀ := if a < k then singleBitVec m (act.idxOf a) else List.replicate m false
    (P₀ :: pStk, (op, (true, ([], []))) :: revLog)
  else if tag == 1 then
    if !pStk.isEmpty && !pStk.tail.isEmpty then
      let P₂ := pStk.headD []
      let P₁ := pStk.tail.headD []
      (List.zipWith (· || ·) P₁ P₂ :: pStk.tail.tail, (op, (true, (P₁, P₂))) :: revLog)
    else (pStk, (op, (false, ([], []))) :: revLog)
  else if tag == 2 then
    if !pStk.isEmpty && decide (a < k) && decide (b < k) && !(a == b) then
      let P' := pStk.headD []
      (P' :: pStk.tail, (op, (true, (P', []))) :: revLog)
    else (pStk, (op, (false, ([], []))) :: revLog)
  else if tag == 3 then
    if !pStk.isEmpty && decide (a < k) && decide (b < k) && !(a == b) then
      let P' := pStk.headD []
      let ia := act.idxOf a
      let ib := act.idxOf b
      let P_new :=
        if P'.getD ia false then setBitAt m ib true (setBitAt m ia false P') else P'
      (P_new :: pStk.tail, (op, (true, (P', []))) :: revLog)
    else (pStk, (op, (false, ([], []))) :: revLog)
  else (pStk, (op, (false, ([], []))) :: revLog)

/-- Single backward-pass step propagating join demands and emitting `GridVM` bytecode commands. -/
@[expose]
def pass2Step (B : ℕ) (par : ℕ × List ℕ)
    (st : List (Bool × List Bool) × List ℕ) (ent : LogEntry) :
    List (Bool × List Bool) × List ℕ :=
  let k := par.1
  let act := par.2
  let m := act.length
  let dStk := st.1
  let cmdsAcc := st.2
  let op := ent.1
  let valid := ent.2.1
  let P₁ := ent.2.2.1
  let P₂ := ent.2.2.2
  let tag := op.1
  let a := op.2.1
  let b := op.2.2
  let dTop := dStk.headD (false, [])
  let dRest := dStk.tail
  if !valid then (dStk, cmdsAcc)
  else if tag == 0 then
    if !dTop.1 then (dRest, cmdsAcc)
    else
      let ia := act.idxOf a
      let c := if decide (a < k) && dTop.2.getD ia false then
                 pushScalarTrueCmds m ++ onCoordCmds m ia 0
               else pushScalarTrueCmds m
      (dRest, c ++ cmdsAcc)
  else if tag == 1 then
    if !dTop.1 then ((false, []) :: (false, []) :: dRest, cmdsAcc)
    else
      let N := dTop.2
      ((true, N) :: (true, N) :: dRest, unionLiftCmds m P₁ P₂ N ++ cmdsAcc)
  else if tag == 2 then
    if !dTop.1 then ((false, []) :: dRest, cmdsAcc)
    else
      let N := dTop.2
      let ia := act.idxOf a
      let ib := act.idxOf b
      if P₁.getD ia false && P₁.getD ib false then
        let N' := setBitAt m ib true (setBitAt m ia true N)
        let c := joinStepCmds B m ia ib (N.getD ia false) (N.getD ib false)
        ((true, N') :: dRest, c ++ cmdsAcc)
      else ((true, N) :: dRest, cmdsAcc)
  else
    if !dTop.1 then ((false, []) :: dRest, cmdsAcc)
    else
      let N := dTop.2
      let ia := act.idxOf a
      let ib := act.idxOf b
      let N' := setBitAt m ia (N.getD ib false) N
      let c := relabelStepCmds B m ia ib (P₁.getD ia false) (P₁.getD ib false) (N.getD ib false)
      ((true, N') :: dRest, c ++ cmdsAcc)

/-- Compile `inp : CwInput` into its complete GridVM instruction stream for base `B`. -/
@[expose]
def compileGridCmds (B : ℕ) (inp : CwInput) : List ℕ :=
  let act := activeLabels inp
  let m := act.length
  let p1 := inp.ops.foldl (pass1Step (inp.width, act)) ([], [])
  if p1.1.isEmpty then
    pushScalarTrueCmds m
  else
    let dInit : List (Bool × List Bool) :=
      (true, List.replicate m false) :: List.replicate (p1.1.length - 1) (false, [])
    (p1.2.foldl (pass2Step B (inp.width, act)) (dInit, [])).2

theorem pass1Step_fold_inv (inp : CwInput) (pref : List (ℕ × (ℕ × ℕ)))
    (hsub : ∀ op ∈ pref, op ∈ inp.ops) :
    let st := pref.foldl (pass1Step (inp.width, activeLabels inp)) ([], [])
    st.1.length ≤ pref.length ∧ st.2.length = pref.length ∧
    (∀ P ∈ st.1, P.length ≤ (activeLabels inp).length) ∧
    (∀ ent ∈ st.2, ent.1 ∈ inp.ops ∧ ent.2.2.1.length ≤ (activeLabels inp).length ∧
      ent.2.2.2.length ≤ (activeLabels inp).length) := by
  induction pref using List.reverseRecOn with
  | nil => simp
  | append_singleton pref op ih =>
      obtain ⟨hl1, hl2, hP, hent⟩ := ih fun o ho ↦ hsub o (List.mem_append_left _ ho)
      have hop_mem : op ∈ inp.ops :=
        hsub op (List.mem_append_right _ (List.mem_singleton_self op))
      let m := (activeLabels inp).length
      let st := pref.foldl (pass1Step (inp.width, activeLabels inp)) ([], [])
      change st.1.length ≤ pref.length at hl1
      change st.2.length = pref.length at hl2
      change ∀ P ∈ st.1, P.length ≤ m at hP
      change ∀ ent ∈ st.2, ent.1 ∈ inp.ops ∧ ent.2.2.1.length ≤ m ∧ ent.2.2.2.length ≤ m at hent
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hheadP : (st.1.headD []).length ≤ m := by
        rcases h : st.1 with _ | ⟨hd, _⟩
        · simp
        · exact hP hd (h ▸ List.mem_cons_self)
      have hheadP2 : (st.1.tail.headD []).length ≤ m := by
        rcases h : st.1 with _ | ⟨_, _ | ⟨hd2, _⟩⟩
        · simp
        · simp
        · exact hP hd2 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have htail_mem : ∀ {x} {s : List (List Bool)}, x ∈ s.tail → x ∈ s := by
        intro x s hx; cases s <;> [cases hx; exact List.mem_cons_of_mem _ hx]
      have hl1_c1 : ∀ x, (x :: st.1).length ≤ (pref ++ [op]).length := by
        intro x; simp only [List.length_cons, List.length_append, List.length_nil]; omega
      have hl1_t2 : ∀ x, (x :: st.1.tail.tail).length ≤ (pref ++ [op]).length := by
        intro x; rcases h : st.1 with _ | ⟨_, _ | _⟩ <;>
          simp only [h, List.tail_nil, List.tail_cons, List.length_cons, List.length_nil,
            List.length_append] at hl1 ⊢ <;> omega
      have hl1_t1 : ∀ x, (x :: st.1.tail).length ≤ (pref ++ [op]).length := by
        intro x; rcases h : st.1 with _ | ⟨_, _⟩ <;>
          simp only [h, List.tail_nil, List.tail_cons, List.length_cons, List.length_nil,
            List.length_append] at hl1 ⊢ <;> omega
      have hl1_id : st.1.length ≤ (pref ++ [op]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hl2_step : ∀ e : LogEntry, (e :: st.2).length = (pref ++ [op]).length := by
        intro e; simp [hl2]
      change (let st' := pass1Step (inp.width, activeLabels inp) st op
        st'.1.length ≤ (pref ++ [op]).length ∧ st'.2.length = (pref ++ [op]).length ∧
        (∀ P ∈ st'.1, P.length ≤ m) ∧
        (∀ ent ∈ st'.2, ent.1 ∈ inp.ops ∧ ent.2.2.1.length ≤ m ∧ ent.2.2.2.length ≤ m))
      unfold pass1Step
      rcases op with ⟨tag, a, b⟩
      dsimp only
      split_ifs <;> dsimp only <;> refine ⟨?_, hl2_step _, ?_, ?_⟩
      all_goals first
        | exact hl1_c1 _
        | exact hl1_t2 _
        | exact hl1_t1 _
        | exact hl1_id
        | exact hP
        | (intro x hx; rcases List.mem_cons.mp hx with rfl | hxr
           · first
             | (simp only [length_singleBitVec, length_setBitAt,
               List.length_replicate]; exact le_rfl)
             | (rw [List.length_zipWith]; exact (Nat.min_le_left _ _).trans hheadP2)
             | exact hheadP
             | exact ⟨hop_mem, Nat.zero_le _, Nat.zero_le _⟩
             | exact ⟨hop_mem, hheadP2, hheadP⟩
             | exact ⟨hop_mem, hheadP, Nat.zero_le _⟩
           · first
             | exact hP x hxr
             | exact hP x (htail_mem hxr)
             | exact hP x (htail_mem (htail_mem hxr))
             | exact hent x hxr)

theorem pass2Step_growth (B k : ℕ) (act : List ℕ) (st : List (Bool × List Bool) × List ℕ)
    (ent : LogEntry)
    (hd_in : ∀ d ∈ st.1, d.2.length ≤ act.length)
    (hc_in : ∀ c ∈ st.2, c ≤ 14 + 4 * B) :
    let m := act.length
    let st' := pass2Step B (k, act) st ent
    st'.1.length ≤ st.1.length + 2 ∧
    st'.2.length ≤ st.2.length + (3 * B + m + 8) * (m + 8) ∧
    (∀ d ∈ st'.1, d.2.length ≤ m) ∧
    (∀ c ∈ st'.2, c ≤ 14 + 4 * B) := by
  let m := act.length
  have htop_len : (st.1.headD (false, [])).2.length ≤ m := by
    rcases h : st.1 with _ | ⟨hd, _⟩
    · simp
    · exact hd_in hd (h ▸ List.mem_cons_self)
  have htail_mem : ∀ {d} {s : List (Bool × List Bool)}, d ∈ s.tail → d ∈ s := by
    intro d s hd; cases s <;> [cases hd; exact List.mem_cons_of_mem _ hd]
  have hia_le_m : act.idxOf ent.1.2.1 ≤ m := List.idxOf_le_length
  have hib_le_m : act.idxOf ent.1.2.2 ≤ m := List.idxOf_le_length
  have hlen_tail_1 : st.1.tail.length ≤ st.1.length + 2 := by cases st.1 <;> simp; omega
  have hlen_tail_c1 : ∀ x, (x :: st.1.tail).length ≤ st.1.length + 2 := by
    intro x; cases st.1 <;> simp
  have hlen_tail_c2 : ∀ x y, (x :: y :: st.1.tail).length ≤ st.1.length + 2 := by
    intro x y; cases st.1 <;> simp
  unfold pass2Step
  dsimp only
  split_ifs <;> dsimp only
  · exact ⟨by omega, by omega, hd_in, hc_in⟩
  · exact ⟨hlen_tail_1, by omega, fun d hd ↦ hd_in d (htail_mem hd), hc_in⟩
  · refine ⟨hlen_tail_1, ?_, fun d hd ↦ hd_in d (htail_mem hd), fun c hc ↦ ?_⟩
    · have hp := length_pushScalarTrueCmds m
      have ho := length_onCoordCmds_le 0 hia_le_m
      simp only [List.length_append]
      dsimp only [m] at *
      nlinarith
    · rcases List.mem_append.mp hc with h1 | h2
      · rcases List.mem_append.mp h1 with hp | ho
        · have := le_of_mem_pushScalarTrueCmds hp; omega
        · have := le_of_mem_onCoordCmds ho; omega
      · exact hc_in c h2
  · refine ⟨hlen_tail_1, ?_, fun d hd ↦ hd_in d (htail_mem hd), fun c hc ↦ ?_⟩
    · simp only [List.length_append, length_pushScalarTrueCmds]
      dsimp only [m] at *
      nlinarith
    · rcases List.mem_append.mp hc with hp | h2
      · have := le_of_mem_pushScalarTrueCmds hp; omega
      · exact hc_in c h2
  · refine ⟨hlen_tail_c2 _ _, by omega, fun d hd ↦ ?_, hc_in⟩
    rcases List.mem_cons.mp hd with rfl | hd1
    · simp
    · rcases List.mem_cons.mp hd1 with rfl | hd2
      · simp
      · exact hd_in d (htail_mem hd2)
  · obtain ⟨hul, hum⟩ := unionLiftCmds_bounds B m ent.2.2.1 ent.2.2.2 (st.1.headD (false, [])).2
    refine ⟨hlen_tail_c2 _ _, ?_, fun d hd ↦ ?_,
      fun c hc ↦ (List.mem_append.mp hc).elim (hum c) (hc_in c)⟩
    · simp only [List.length_append]; dsimp only [m] at *; nlinarith
    · rcases List.mem_cons.mp hd with rfl | hd1
      · exact htop_len
      · rcases List.mem_cons.mp hd1 with rfl | hd2
        · exact htop_len
        · exact hd_in d (htail_mem hd2)
  · refine ⟨hlen_tail_c1 _, by omega, fun d hd ↦ ?_, hc_in⟩
    rcases List.mem_cons.mp hd with rfl | hd1
    · simp
    · exact hd_in d (htail_mem hd1)
  · obtain ⟨hjl, hjm⟩ := joinStepCmds_bounds (B := B)
      ((st.1.headD (false, [])).2.getD (act.idxOf ent.1.2.1) false)
      ((st.1.headD (false, [])).2.getD (act.idxOf ent.1.2.2) false) hia_le_m hib_le_m
    refine ⟨hlen_tail_c1 _, ?_, fun d hd ↦ ?_,
      fun c hc ↦ (List.mem_append.mp hc).elim (hjm c) (hc_in c)⟩
    · simp only [List.length_append]; dsimp only [m] at *; omega
    · rcases List.mem_cons.mp hd with rfl | hd1
      · simp [length_setBitAt]
      · exact hd_in d (htail_mem hd1)
  · refine ⟨hlen_tail_c1 _, by omega, fun d hd ↦ ?_, hc_in⟩
    rcases List.mem_cons.mp hd with rfl | hd1
    · exact htop_len
    · exact hd_in d (htail_mem hd1)
  · refine ⟨hlen_tail_c1 _, by omega, fun d hd ↦ ?_, hc_in⟩
    rcases List.mem_cons.mp hd with rfl | hd1
    · simp
    · exact hd_in d (htail_mem hd1)
  · obtain ⟨hrl, hrm⟩ := relabelStepCmds_bounds (B := B)
      (ent.2.2.1.getD (act.idxOf ent.1.2.1) false)
      (ent.2.2.1.getD (act.idxOf ent.1.2.2) false)
      ((st.1.headD (false, [])).2.getD (act.idxOf ent.1.2.2) false) hia_le_m hib_le_m
    refine ⟨hlen_tail_c1 _, ?_, fun d hd ↦ ?_,
      fun c hc ↦ (List.mem_append.mp hc).elim (hrm c) (hc_in c)⟩
    · simp only [List.length_append]; dsimp only [m] at *; omega
    · rcases List.mem_cons.mp hd with rfl | hd1
      · simp [length_setBitAt]
      · exact hd_in d (htail_mem hd1)

private noncomputable def projectStack {W : Type} [Fintype W] {H : _root_.SimpleGraph W} {B k : ℕ}
    (sigEquiv : Fin B ≃ SignatureSets H) (act : List ℕ) :
    List (_root_.SimpleGraph.CwExpr k) → List (Bool × List Bool) → List (List Bool)
  | e :: es, (true, N) :: ds =>
      encodeGrid B act.length (dpGridPred sigEquiv act e N) :: projectStack sigEquiv act es ds
  | _ :: es, (false, _) :: ds => projectStack sigEquiv act es ds
  | _, _ => []

theorem compileGridCmds_correct_and_safe {W : Type} [Fintype W]
    {H : _root_.SimpleGraph W} {B : ℕ} (hB : 2 ≤ B)
    (sigEquiv : Fin B ≃ SignatureSets H) (hneW : Nonempty W) (inp : CwInput) :
    let m := (activeLabels inp).length
    let cmds := compileGridCmds B inp
    SafeMacro hB sigEquiv m cmds ∧
      ((execGridOps hB sigEquiv cmds []).headD []).headD false =
        @decide (Nonempty (inp.toCwExpr.graph →g H)) (Classical.propDecidable _) := by
  classical
  dsimp only [compileGridCmds]
  obtain ⟨hnd, _, hmem_act⟩ := activeLabels_props inp
  set act := activeLabels inp
  -- Simultaneous induction on `pref` relating `evalCwOps`, `pass1Step`, and `pass2Step`
  have hmain : ∀ (pref : List (ℕ × (ℕ × ℕ))),
      (∀ op ∈ pref, op ∈ inp.ops) →
      let eStk := evalCwOps inp.width pref []
      let p1 := pref.foldl (pass1Step (inp.width, act)) ([], [])
      p1.1.length = eStk.length ∧
      (∀ (t : ℕ) (ht : t < eStk.length),
        let e := eStk[t]
        let P := p1.1.getD t []
        P.length = act.length ∧
        (∀ j : Fin act.length, P.getD j.1 false = true ↔ hasActLabel act e j)) ∧
      (∀ (dAfter : List (Bool × List Bool)) (cmdsAcc : List ℕ),
        dAfter.length = eStk.length →
        SafeMacro hB sigEquiv act.length cmdsAcc →
        let res := p1.2.foldl (pass2Step B (inp.width, act)) (dAfter, cmdsAcc)
        SafeMacro hB sigEquiv act.length res.2 ∧
          ∀ gAfter : List (List Bool),
            execGridOps hB sigEquiv cmdsAcc (projectStack sigEquiv act eStk dAfter) = gAfter →
            execGridOps hB sigEquiv res.2 [] = gAfter) := by
    intro pref
    induction pref using List.reverseRecOn with
    | nil =>
        intro _
        refine ⟨rfl, fun _ ht ↦ by simp at ht, fun dAfter cmdsAcc hd hs ↦ ⟨hs, ?_⟩⟩
        have hdnil : dAfter = [] := List.eq_nil_of_length_eq_zero hd
        subst hdnil
        intro gAfter hg; exact hg
    | append_singleton pref op ih =>
        intro hsub
        have ih' := ih fun o ho ↦ hsub o (List.mem_append_left _ ho)
        dsimp only at ih' ⊢
        set eStk := evalCwOps inp.width pref []
        set p1 := pref.foldl (pass1Step (inp.width, act)) ([], [])
        obtain ⟨hlen, hp_inv, hback⟩ := ih'
        have hop_mem : op ∈ inp.ops :=
          hsub op (List.mem_append_right _ (List.mem_singleton_self op))
        have ha_raw : op.2.1 ∈ rawLabels inp.ops :=
          List.mem_flatMap.mpr ⟨op, hop_mem, List.mem_cons_self⟩
        have hb_raw : op.2.2 ∈ rawLabels inp.ops :=
          List.mem_flatMap.mpr ⟨op, hop_mem, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
        have heval_snoc : evalCwOps inp.width (pref ++ [op]) [] = evalCwOp inp.width eStk op := by
          simp [eStk]
        have hp1_snoc : (pref ++ [op]).foldl (pass1Step (inp.width, act)) ([], []) =
            pass1Step (inp.width, act) p1 op := by
          simp [p1]
        rw [heval_snoc, hp1_snoc]
        have hsafe_union := safeMacro_unionLiftCmds hB sigEquiv act.length
        have hsafe_join := safeMacro_joinStepCmds hB sigEquiv act.length
        have hsafe_rel := safeMacro_relabelStepCmds hB sigEquiv act.length
        rcases op with ⟨tag, a, b⟩
        by_cases h0 : tag = 0
        · subst h0
          by_cases hak : a < inp.width
          · have ha_in : a ∈ act := hmem_act a ha_raw hak
            have hia_lt : act.idxOf a < act.length := List.idxOf_lt_length_iff.mpr ha_in
            have hact_ia : act[act.idxOf a]'hia_lt = a := List.getElem_idxOf hia_lt
            simp only [pass1Step, evalCwOp_zero_lt hak, hak, beq_self_eq_true, ↓reduceIte,
              List.length_cons, hlen, true_and, List.foldl_cons]
            refine ⟨fun t ht ↦ ?_, fun dAfter cmdsAcc hd hs ↦ ?_⟩
            · cases t with
              | zero =>
                  simp only [List.getElem_cons_zero, List.getD_cons_zero, length_singleBitVec]
                  refine ⟨trivial, fun j ↦ ?_⟩
                  rw [getD_singleBitVec act.length (act.idxOf a) j.1 j.isLt, decide_eq_true_eq,
                    hasActLabel_iff]
                  refine ⟨fun h ↦ ⟨(), ?_⟩, fun ⟨⟨⟩, hj⟩ ↦
                    ((List.Nodup.getElem_inj_iff hnd).mp (hact_ia.trans hj)).symm⟩
                  have hj_eq : act[j.1] = act[act.idxOf a] := by simp [h]
                  exact (hj_eq.trans hact_ia).symm
              | succ t' =>
                  simp only [List.getElem_cons_succ, List.getD_cons_succ]
                  exact hp_inv t' (Nat.lt_of_succ_lt_succ ht)
            · rcases dAfter with _ | ⟨⟨actFlag, N⟩, dRest⟩
              · simp at hd
              · have hd' : dRest.length = eStk.length := by simpa using hd
                cases actFlag with
                | false =>
                    simp only [pass2Step, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      beq_self_eq_true, List.headD_cons, List.tail_cons, Bool.not_false]
                    exact hback dRest cmdsAcc hd' hs
                | true =>
                    simp only [pass2Step, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      beq_self_eq_true, List.headD_cons, List.tail_cons, hak, decide_true,
                      Bool.true_and]
                    have hsc : SafeMacro hB sigEquiv act.length
                        (if N.getD (act.idxOf a) false then
                          pushScalarTrueCmds act.length ++ onCoordCmds act.length (act.idxOf a) 0
                         else pushScalarTrueCmds act.length) := by
                      split_ifs
                      · exact (safeMacro_pushScalarTrueCmds hB sigEquiv act.length).append
                          (safeMacro_onCoordCmds hB sigEquiv act.length _ 0)
                      · exact safeMacro_pushScalarTrueCmds hB sigEquiv act.length
                    obtain ⟨hs_res, hexec⟩ := hback dRest _ hd' (hsc.append hs)
                    refine ⟨hs_res, fun gAfter hg ↦ hexec gAfter ?_⟩
                    rw [execGridOps_append, dp_vertex_sound hneW hB sigEquiv hnd hak ha_in N]
                    exact hg
          · simp only [pass1Step, evalCwOp_zero_not_lt hak, hak, beq_self_eq_true, ↓reduceIte,
              List.length_cons, hlen, true_and, List.foldl_cons]
            refine ⟨fun t ht ↦ ?_, fun dAfter cmdsAcc hd hs ↦ ?_⟩
            · cases t with
              | zero =>
                  simp only [List.getElem_cons_zero, List.getD_cons_zero, List.length_replicate]
                  refine ⟨trivial, fun j ↦ ?_⟩
                  simp [List.getD_eq_getElem?_getD, j.isLt, hasActLabel_iff]
              | succ t' =>
                  simp only [List.getElem_cons_succ, List.getD_cons_succ]
                  exact hp_inv t' (Nat.lt_of_succ_lt_succ ht)
            · rcases dAfter with _ | ⟨⟨actFlag, N⟩, dRest⟩
              · simp at hd
              · have hd' : dRest.length = eStk.length := by simpa using hd
                cases actFlag with
                | false =>
                    simp only [pass2Step, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      beq_self_eq_true, List.headD_cons, List.tail_cons, Bool.not_false]
                    exact hback dRest cmdsAcc hd' hs
                | true =>
                    simp only [pass2Step, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      beq_self_eq_true, List.headD_cons, List.tail_cons, hak, decide_false,
                      Bool.false_and]
                    obtain ⟨hs_res, hexec⟩ := hback dRest _ hd'
                      ((safeMacro_pushScalarTrueCmds hB sigEquiv act.length).append hs)
                    refine ⟨hs_res, fun gAfter hg ↦ hexec gAfter ?_⟩
                    rw [execGridOps_append, dp_empty_sound hB sigEquiv act N]
                    exact hg
        · by_cases h1 : tag = 1
          · subst h1
            rcases heStk : eStk with _ | ⟨e₂, _ | ⟨e₁, restE⟩⟩
            · have hp_nil : p1.1 = [] :=
                List.eq_nil_of_length_eq_zero (by simpa [heStk] using hlen)
              simp only [pass1Step, evalCwOp_one_nil, hp_nil, beq_iff_eq, Nat.reduceEqDiff,
                ↓reduceIte, List.isEmpty_nil, Bool.not_true, Bool.false_and,
                List.length_nil]
              refine ⟨rfl, fun _ ht ↦ by simp at ht, fun dAfter cmdsAcc hd hs ↦ ?_⟩
              rw [← heStk]
              exact hback dAfter cmdsAcc (by simpa [heStk] using hd) hs
            · rcases hpStk : p1.1 with _ | ⟨P₂, _ | _⟩
              · simp [heStk, hpStk] at hlen
              · simp only [pass1Step, evalCwOp_one_singleton, hpStk, beq_iff_eq, Nat.reduceEqDiff,
                  ↓reduceIte, List.isEmpty_cons, Bool.not_false, List.tail_cons,
                  List.isEmpty_nil, Bool.not_true, Bool.and_false]
                refine ⟨rfl,
                  fun t ht ↦ by
                    have h := hp_inv t (by simpa [heStk] using ht)
                    simpa [heStk, hpStk] using h,
                  fun dAfter cmdsAcc hd hs ↦ ?_⟩
                rw [← heStk]
                exact hback dAfter cmdsAcc (by simpa [heStk] using hd) hs
              · simp [heStk, hpStk] at hlen
            · rcases hpStk : p1.1 with _ | ⟨P₂, _ | ⟨P₁, restP⟩⟩
              · simp [heStk, hpStk] at hlen
              · simp [heStk, hpStk] at hlen
              · have hp0 := hp_inv 0 (by simp [heStk])
                have hp1 := hp_inv 1 (by simp [heStk])
                simp only [heStk, hpStk, List.getElem_cons_zero, List.getElem_cons_succ,
                  List.getD_cons_zero, List.getD_cons_succ] at hp0 hp1
                simp only [pass1Step, evalCwOp_one_cons_cons, hpStk, beq_iff_eq, Nat.reduceEqDiff,
                  ↓reduceIte, List.isEmpty_cons, Bool.not_false, List.tail_cons,
                  Bool.and_self, List.headD_cons, List.length_cons, List.foldl_cons]
                refine ⟨by simp [heStk, hpStk] at hlen; omega, fun t ht ↦ ?_,
                  fun dAfter cmdsAcc hd hs ↦ ?_⟩
                · cases t with
                  | zero =>
                      simp only [List.getElem_cons_zero, List.getD_cons_zero]
                      have hzl : (List.zipWith (· || ·) P₁ P₂).length = act.length := by
                        simp [hp0.1, hp1.1]
                      refine ⟨hzl, fun j ↦ ?_⟩
                      have hj1 : j.1 < P₁.length := by have := hp1.1; omega
                      have hj2 : j.1 < P₂.length := by have := hp0.1; omega
                      have hget : (List.zipWith (· || ·) P₁ P₂).getD j.1 false =
                          (P₁.getD j.1 false || P₂.getD j.1 false) := by
                        simp [List.getD_eq_getElem?_getD, hzl, j.isLt, hj1, hj2]
                      rw [hget, Bool.or_eq_true, hp1.2 j, hp0.2 j, hasActLabel_iff,
                        hasActLabel_iff, hasActLabel_iff]
                      exact ⟨fun h ↦ h.elim (fun ⟨x, hx⟩ ↦ ⟨.inl x, hx⟩)
                          (fun ⟨y, hy⟩ ↦ ⟨.inr y, hy⟩),
                        fun ⟨z, hz⟩ ↦ match z with
                          | .inl x => Or.inl ⟨x, hz⟩
                          | .inr y => Or.inr ⟨y, hz⟩⟩
                  | succ t' =>
                      have h := hp_inv (t' + 2) (by simp [heStk] at ht ⊢; omega)
                      simpa [heStk, hpStk] using h
                · rcases dAfter with _ | ⟨⟨actFlag, N⟩, dRest⟩
                  · simp at hd
                  · have hd' : dRest.length = restE.length := by simpa using hd
                    cases actFlag with
                    | false =>
                        simp only [pass2Step, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                          beq_iff_eq, Nat.reduceEqDiff, List.headD_cons, List.tail_cons,
                          Bool.not_false]
                        obtain ⟨hs_res, hexec⟩ := hback ((false, []) :: (false, []) :: dRest)
                          cmdsAcc (by simp [heStk, hd']) hs
                        exact ⟨hs_res, fun gAfter hg ↦ hexec gAfter (by simpa [heStk,
                          projectStack] using hg)⟩
                    | true =>
                        simp only [pass2Step, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                          beq_iff_eq, Nat.reduceEqDiff, List.headD_cons, List.tail_cons]
                        obtain ⟨hs_res, hexec⟩ := hback ((true, N) :: (true, N) :: dRest)
                          (unionLiftCmds act.length P₁ P₂ N ++ cmdsAcc) (by simp [heStk, hd'])
                          ((hsafe_union P₁ P₂ N).append hs)
                        refine ⟨hs_res, fun gAfter hg ↦ hexec gAfter ?_⟩
                        simp only [heStk, projectStack, execGridOps_append]
                        rw [dp_union_sound hB sigEquiv act hp1.2 hp0.2 N]
                        exact hg
          · by_cases h2 : tag = 2
            · subst h2
              rcases heStk : eStk with _ | ⟨e, restE⟩
              · have hp_nil : p1.1 = [] :=
                  List.eq_nil_of_length_eq_zero (by simpa [heStk] using hlen)
                simp only [pass1Step, evalCwOp_two_nil, hp_nil, beq_iff_eq, Nat.reduceEqDiff,
                  ↓reduceIte, List.isEmpty_nil, Bool.not_true, Bool.false_and,
                  List.length_nil]
                refine ⟨rfl, fun _ ht ↦ by simp at ht, fun dAfter cmdsAcc hd hs ↦ ?_⟩
                rw [← heStk]
                exact hback dAfter cmdsAcc (by simpa [heStk] using hd) hs
              · rcases hpStk : p1.1 with _ | ⟨P', restP⟩
                · simp [heStk, hpStk] at hlen
                · by_cases hcond : a < inp.width ∧ b < inp.width ∧ a ≠ b
                  · obtain ⟨hak, hbk, hne_ab⟩ := hcond
                    have hne_fin : (⟨a, hak⟩ : Fin inp.width) ≠ ⟨b, hbk⟩ :=
                      fun h ↦ hne_ab (congrArg Fin.val h)
                    have ha_in : a ∈ act := hmem_act a ha_raw hak
                    have hb_in : b ∈ act := hmem_act b hb_raw hbk
                    have hp0 := hp_inv 0 (by simp [heStk])
                    simp only [heStk, hpStk, List.getElem_cons_zero, List.getD_cons_zero] at hp0
                    have hc_bool : (!p1.1.isEmpty && decide (a < inp.width) &&
                        decide (b < inp.width) && !(a == b)) = true := by
                      simp [hpStk, hak, hbk, hne_ab]
                    have heval_ok : evalCwOp inp.width (e :: restE) (2, (a, b)) =
                        (.join ⟨a, hak⟩ ⟨b, hbk⟩ hne_fin e) :: restE :=
                      evalCwOp_two_cons_of_valid hak hbk hne_fin e restE
                    simp only [pass1Step, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
                    rw [hc_bool, heval_ok]
                    simp only [↓reduceIte, hpStk, List.headD_cons, List.tail_cons,
                      List.length_cons]
                    refine ⟨by simp [heStk, hpStk] at hlen; omega, fun t ht ↦ ?_,
                      fun dAfter cmdsAcc hd hs ↦ ?_⟩
                    · cases t with
                      | zero =>
                          simp only [List.getElem_cons_zero, List.getD_cons_zero]
                          exact hp0
                      | succ t' =>
                          have h := hp_inv (t' + 1) (by simp [heStk] at ht ⊢; omega)
                          simpa [heStk, hpStk] using h
                    · rcases dAfter with _ | ⟨⟨actFlag, N⟩, dRest⟩
                      · simp at hd
                      · have hd' : dRest.length = restE.length := by simpa using hd
                        cases actFlag with
                        | false =>
                            simp only [List.foldl_cons, pass2Step, Bool.not_true,
                              Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Nat.reduceEqDiff,
                              List.headD_cons, List.tail_cons, Bool.not_false]
                            obtain ⟨hs_res, hexec⟩ := hback ((false, []) :: dRest) cmdsAcc
                              (by simp [heStk, hd']) hs
                            exact ⟨hs_res, fun gAfter hg ↦ hexec gAfter (by simpa [heStk,
                              projectStack] using hg)⟩
                        | true =>
                            simp only [List.foldl_cons, pass2Step, Bool.not_true,
                              Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Nat.reduceEqDiff,
                              List.headD_cons, List.tail_cons]
                            have hstepJ := dp_join_sound hB sigEquiv hnd hak hbk hne_fin ha_in hb_in
                              hp0.2 N (projectStack sigEquiv act restE dRest)
                            dsimp only at hstepJ
                            by_cases hboth : (P'.getD (act.idxOf a) false &&
                                P'.getD (act.idxOf b) false) = true
                            · simp only [hboth, ↓reduceIte] at hstepJ ⊢
                              obtain ⟨hs_res, hexec⟩ := hback
                                ((true, setBitAt act.length (act.idxOf b) true
                                  (setBitAt act.length (act.idxOf a) true N)) :: dRest)
                                (joinStepCmds B act.length (act.idxOf a) (act.idxOf b)
                                  (N.getD (act.idxOf a) false) (N.getD (act.idxOf b) false) ++
                                  cmdsAcc)
                                (by simp [heStk, hd']) ((hsafe_join _ _ _ _).append hs)
                              refine ⟨hs_res, fun gAfter hg ↦ hexec gAfter ?_⟩
                              simp only [heStk, projectStack, execGridOps_append]
                              rw [hstepJ]; exact hg
                            · simp only [hboth, Bool.false_eq_true, ↓reduceIte] at hstepJ ⊢
                              obtain ⟨hs_res, hexec⟩ := hback ((true, N) :: dRest) cmdsAcc
                                (by simp [heStk, hd']) hs
                              refine ⟨hs_res, fun gAfter hg ↦ hexec gAfter ?_⟩
                              simp only [heStk, projectStack]
                              rw [execGridOps_nil] at hstepJ
                              rw [hstepJ]; exact hg
                  · have hc_false : (!p1.1.isEmpty && decide (a < inp.width) &&
                        decide (b < inp.width) && !(a == b)) = false := by
                      by_cases hak : a < inp.width
                      · by_cases hbk : b < inp.width
                        · have hab : a = b := by tauto
                          simp [hab]
                        · simp [hbk]
                      · simp [hak]
                    have heval_eq : evalCwOp inp.width (e :: restE) (2, (a, b)) = e :: restE :=
                      evalCwOp_two_cons_of_invalid hcond e restE
                    simp only [pass1Step, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
                    rw [hc_false, heval_eq]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    refine ⟨by simpa [heStk] using hlen,
                      fun t ht ↦ by
                        have h := hp_inv t (by simpa [heStk] using ht)
                        simpa [heStk] using h,
                      fun dAfter cmdsAcc hd hs ↦ ?_⟩
                    rw [← heStk]
                    exact hback dAfter cmdsAcc (by simpa [heStk] using hd) hs
            · by_cases h3 : tag = 3
              · subst h3
                rcases heStk : eStk with _ | ⟨e, restE⟩
                · have hp_nil : p1.1 = [] :=
                    List.eq_nil_of_length_eq_zero (by simpa [heStk] using hlen)
                  simp only [pass1Step, evalCwOp_three_nil, hp_nil, beq_iff_eq, Nat.reduceEqDiff,
                    ↓reduceIte, List.isEmpty_nil, Bool.not_true, Bool.false_and,
                    List.length_nil]
                  refine ⟨rfl, fun _ ht ↦ by simp at ht, fun dAfter cmdsAcc hd hs ↦ ?_⟩
                  rw [← heStk]
                  exact hback dAfter cmdsAcc (by simpa [heStk] using hd) hs
                · rcases hpStk : p1.1 with _ | ⟨P', restP⟩
                  · simp [heStk, hpStk] at hlen
                  · by_cases hcond : a < inp.width ∧ b < inp.width ∧ a ≠ b
                    · obtain ⟨hak, hbk, hne_ab⟩ := hcond
                      have hne_fin : (⟨a, hak⟩ : Fin inp.width) ≠ ⟨b, hbk⟩ :=
                        fun h ↦ hne_ab (congrArg Fin.val h)
                      have ha_in : a ∈ act := hmem_act a ha_raw hak
                      have hb_in : b ∈ act := hmem_act b hb_raw hbk
                      have hia_lt : act.idxOf a < act.length := List.idxOf_lt_length_iff.mpr ha_in
                      have hib_lt : act.idxOf b < act.length := List.idxOf_lt_length_iff.mpr hb_in
                      have hact_ia : act[act.idxOf a]'hia_lt = a := List.getElem_idxOf hia_lt
                      have hact_ib : act[act.idxOf b]'hib_lt = b := List.getElem_idxOf hib_lt
                      have hp0 := hp_inv 0 (by simp [heStk])
                      simp only [heStk, hpStk, List.getElem_cons_zero, List.getD_cons_zero] at hp0
                      have hc_bool : (!p1.1.isEmpty && decide (a < inp.width) &&
                          decide (b < inp.width) && !(a == b)) = true := by
                        simp [hpStk, hak, hbk, hne_ab]
                      have heval_ok : evalCwOp inp.width (e :: restE) (3, (a, b)) =
                          (.relabel ⟨a, hak⟩ ⟨b, hbk⟩ hne_fin e) :: restE :=
                        evalCwOp_three_cons_of_valid hak hbk hne_fin e restE
                      simp only [pass1Step, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
                      rw [hc_bool, heval_ok]
                      simp only [↓reduceIte, hpStk, List.headD_cons, List.tail_cons,
                        List.length_cons]
                      refine ⟨by simp [heStk, hpStk] at hlen; omega, fun t ht ↦ ?_,
                        fun dAfter cmdsAcc hd hs ↦ ?_⟩
                      · cases t with
                        | zero =>
                            simp only [List.getElem_cons_zero, List.getD_cons_zero]
                            refine ⟨by split_ifs <;> simp [length_setBitAt, hp0.1], fun j ↦ ?_⟩
                            by_cases hp_ia : P'.getD (act.idxOf a) false = true
                            · simp only [hp_ia, ↓reduceIte]
                              rw [getD_setBitAt act.length (act.idxOf b) true _ j.1 j.isLt,
                                getD_setBitAt act.length (act.idxOf a) false _ j.1 j.isLt]
                              obtain ⟨x₀, hx₀⟩ := (hp0.2 ⟨act.idxOf a, hia_lt⟩).mp hp_ia
                              by_cases hj_ib : j.1 = act.idxOf b
                              · simp only [hj_ib, ↓reduceIte, hasActLabel_iff]
                                refine ⟨fun _ ↦ ⟨x₀, ?_⟩, fun _ ↦ trivial⟩
                                simp [_root_.SimpleGraph.CwExpr.label_relabel,
                                  show e.label x₀ = ⟨a, hak⟩ from Fin.ext (hx₀.trans hact_ia),
                                  hact_ib]
                              · simp only [hj_ib, ↓reduceIte]
                                by_cases hj_ia : j.1 = act.idxOf a
                                · simp only [hj_ia, ↓reduceIte, hasActLabel_iff]
                                  refine ⟨fun h ↦ Bool.noConfusion h, fun ⟨x, hx⟩ ↦ False.elim ?_⟩
                                  simp only [_root_.SimpleGraph.CwExpr.label_relabel] at hx
                                  split_ifs at hx with hxa
                                  · exact hne_ab (hact_ia.symm.trans hx.symm)
                                  · exact hxa (Fin.ext (hx.trans hact_ia))
                                · simp only [hj_ia, ↓reduceIte, hp0.2 j, hasActLabel_iff]
                                  have hne_ja : act[j.1] ≠ a := fun h ↦ hj_ia
                                    ((List.Nodup.getElem_inj_iff hnd).mp (h.trans hact_ia.symm))
                                  have hne_jb : act[j.1] ≠ b := fun h ↦ hj_ib
                                    ((List.Nodup.getElem_inj_iff hnd).mp (h.trans hact_ib.symm))
                                  constructor
                                  · rintro ⟨x, hx⟩
                                    have hxa : e.label x ≠ ⟨a, hak⟩ :=
                                      fun h ↦ hne_ja (hx.symm.trans (congrArg Fin.val h))
                                    exact ⟨x, by simpa [hxa] using hx⟩
                                  · rintro ⟨x, hx⟩
                                    simp only [_root_.SimpleGraph.CwExpr.label_relabel] at hx
                                    split_ifs at hx with hxa
                                    · exact absurd hx.symm hne_jb
                                    · exact ⟨x, hx⟩
                            · simp only [hp_ia, Bool.false_eq_true, ↓reduceIte, hp0.2 j,
                                hasActLabel_iff]
                              have hno_a : ∀ x : e.Vertex, e.label x ≠ ⟨a, hak⟩ := fun x hxa ↦
                                hp_ia ((hp0.2 ⟨act.idxOf a, hia_lt⟩).mpr
                                  ⟨x, (congrArg Fin.val hxa).trans hact_ia.symm⟩)
                              exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by simpa [hno_a x] using hx⟩,
                                fun ⟨x, hx⟩ ↦ ⟨x, by simpa [hno_a x] using hx⟩⟩
                        | succ t' =>
                            have h := hp_inv (t' + 1) (by simp [heStk] at ht ⊢; omega)
                            simpa [heStk, hpStk] using h
                      · rcases dAfter with _ | ⟨⟨actFlag, N⟩, dRest⟩
                        · simp at hd
                        · have hd' : dRest.length = restE.length := by simpa using hd
                          cases actFlag with
                          | false =>
                              simp only [List.foldl_cons, pass2Step, Bool.not_true,
                                Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Nat.reduceEqDiff,
                                List.headD_cons, List.tail_cons, Bool.not_false]
                              obtain ⟨hs_res, hexec⟩ := hback ((false, []) :: dRest) cmdsAcc
                                (by simp [heStk, hd']) hs
                              exact ⟨hs_res, fun gAfter hg ↦ hexec gAfter (by simpa [heStk,
                                projectStack] using hg)⟩
                          | true =>
                              simp only [List.foldl_cons, pass2Step, Bool.not_true,
                                Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Nat.reduceEqDiff,
                                List.headD_cons, List.tail_cons]
                              obtain ⟨hs_res, hexec⟩ := hback
                                ((true, setBitAt act.length (act.idxOf a)
                                  (N.getD (act.idxOf b) false) N) :: dRest)
                                (relabelStepCmds B act.length (act.idxOf a) (act.idxOf b)
                                  (P'.getD (act.idxOf a) false) (P'.getD (act.idxOf b) false)
                                  (N.getD (act.idxOf b) false) ++ cmdsAcc)
                                (by simp [heStk, hd']) ((hsafe_rel _ _ _ _ _).append hs)
                              refine ⟨hs_res, fun gAfter hg ↦ hexec gAfter ?_⟩
                              simp only [heStk, projectStack, execGridOps_append]
                              rw [dp_relabel_sound hB sigEquiv hnd hak hbk hne_fin ha_in hb_in
                                hp0.2 N]
                              exact hg
                    · have hc_false : (!p1.1.isEmpty && decide (a < inp.width) &&
                          decide (b < inp.width) && !(a == b)) = false := by
                        by_cases hak : a < inp.width
                        · by_cases hbk : b < inp.width
                          · have hab : a = b := by tauto
                            simp [hab]
                          · simp [hbk]
                        · simp [hak]
                      have heval_eq : evalCwOp inp.width (e :: restE) (3, (a, b)) = e :: restE :=
                        evalCwOp_three_cons_of_invalid hcond e restE
                      simp only [pass1Step, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
                      rw [hc_false, heval_eq]
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      refine ⟨by simpa [heStk] using hlen,
                        fun t ht ↦ by
                          have h := hp_inv t (by simpa [heStk] using ht)
                          simpa [heStk] using h,
                        fun dAfter cmdsAcc hd hs ↦ ?_⟩
                      rw [← heStk]
                      exact hback dAfter cmdsAcc (by simpa [heStk] using hd) hs
              · have heval_eq : evalCwOp inp.width eStk (tag, (a, b)) = eStk :=
                  evalCwOp_of_ne h0 h1 h2 h3 eStk (a, b)
                simp only [pass1Step, beq_iff_eq, h0, h1, h2, h3, ↓reduceIte, heval_eq]
                refine ⟨hlen, hp_inv, fun dAfter cmdsAcc hd hs ↦ ?_⟩
                exact hback dAfter cmdsAcc hd hs
  -- Instantiate at `pref = inp.ops`
  have hmain_all := hmain inp.ops fun _ h ↦ h
  dsimp only at hmain_all
  set eStk := evalCwOps inp.width inp.ops []
  set p1 := inp.ops.foldl (pass1Step (inp.width, act)) ([], [])
  obtain ⟨hlen, _, hback⟩ := hmain_all
  rcases he : eStk with _ | ⟨e₀, restE⟩
  · have hp_nil : p1.1 = [] := List.eq_nil_of_length_eq_zero (by simpa [he] using hlen)
    simp only [hp_nil, List.isEmpty_nil, ↓reduceIte]
    have hto : inp.toCwExpr = .empty := by
      change (evalCwOps inp.width inp.ops []).headD .empty = .empty
      rw [show evalCwOps inp.width inp.ops [] = eStk from rfl, he]
      rfl
    refine ⟨safeMacro_pushScalarTrueCmds hB sigEquiv act.length, ?_⟩
    rw [hto, dp_empty_sound hB sigEquiv act (List.replicate act.length false)
      ([] : List (List Bool)), List.headD_cons, dpGridPred_root hB sigEquiv act .empty]
  · have hp_ne : p1.1.isEmpty = false := by
      rcases hp : p1.1 with _ | _
      · simp [he, hp] at hlen
      · rfl
    simp only [hp_ne, Bool.false_eq_true, ↓reduceIte]
    have hto : inp.toCwExpr = e₀ := by
      change (evalCwOps inp.width inp.ops []).headD .empty = e₀
      rw [show evalCwOps inp.width inp.ops [] = eStk from rfl, he]
      rfl
    let dInit : List (Bool × List Bool) :=
      (true, List.replicate act.length false) :: List.replicate (p1.1.length - 1) (false, [])
    have hd_len : dInit.length = (e₀ :: restE).length := by
      simp [dInit, show p1.1.length = restE.length + 1 by simpa [he] using hlen]
    obtain ⟨hsafe, hexec⟩ := hback dInit [] (he ▸ hd_len) (SafeMacro.nil hB sigEquiv act.length)
    have hproj_dead : ∀ (es : List (_root_.SimpleGraph.CwExpr inp.width)) (k : ℕ),
        projectStack sigEquiv act es (List.replicate k (false, [])) = [] := by
      intro es; induction es with
      | nil => intro k; cases k <;> rfl
      | cons _ tl ih =>
          intro k; cases k with
          | zero => rfl
          | succ k' => exact ih k'
    have hproj : projectStack sigEquiv act eStk dInit =
        [encodeGrid B act.length (dpGridPred sigEquiv act e₀ (List.replicate act.length false))] :=
      by simp [he, dInit, projectStack, hproj_dead]
    refine ⟨hsafe, ?_⟩
    rw [hto, hexec _ (by rw [execGridOps_nil, hproj]), List.headD_cons,
      dpGridPred_root hB sigEquiv act e₀]

end Papers.arxiv_2210_06845
