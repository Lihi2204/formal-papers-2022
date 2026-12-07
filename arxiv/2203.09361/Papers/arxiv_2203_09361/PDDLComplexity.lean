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

public import Papers.arxiv_2203_09361.PDDLHardnessBase
public import Papers.arxiv_2203_09361.PDDLHardnessBaseAPI
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# ExpTime-Completeness of Polynomial-Step and 1-Step PDDL Planning (Theorem 3)

This module proves **Theorem 3** of Borgwardt et al. (`arXiv:2203.09361`, Section 4):
- `polyStepPDDL_hard_EXP`: for every step-bound function `p : ℕ → ℕ`, `polyStepPDDLPlan p` is
  `EXP`-hard under polynomial-time many-one reductions.
- `polyStepPDDL_exptime_complete`: `PolyTimeComplete @EXP encPDDLTask (polyStepPDDLPlan p)` for
  every polynomial-time computable unary step bound `p`.
- `oneStepPDDL_exptime_complete`: `PolyTimeComplete @EXP encPDDLTask oneStepPDDLPlan`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM Cslib.Complexity

/-! ### Compiling Any `MultiTapeTM` to a `TMTable` and Soundness / Completeness -/

/-- Enumerate all `kT`-tuples of work-tape symbol indices in `{0, 1, 2}`. -/
@[expose]
def allWorkReads : (kT : ℕ) → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (allWorkReads k).flatMap fun rest => [0 :: rest, 1 :: rest, 2 :: rest]

theorem mem_allWorkReads_iff (kT : ℕ) (l : List ℕ) :
    l ∈ allWorkReads kT ↔ l.length = kT ∧ ∀ x ∈ l, x < 3 := by
  induction kT generalizing l with
  | zero =>
    simp only [allWorkReads, List.mem_singleton]; constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ k ih =>
    simp only [allWorkReads, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨rest, hrest, rfl | rfl | rfl⟩
      · obtain ⟨hl, hb⟩ := (ih rest).mp hrest
        refine ⟨by simp [hl], fun x hx => ?_⟩
        rw [List.mem_cons] at hx; rcases hx with rfl | hx'
        · omega
        · exact hb x hx'
      · obtain ⟨hl, hb⟩ := (ih rest).mp hrest
        refine ⟨by simp [hl], fun x hx => ?_⟩
        rw [List.mem_cons] at hx; rcases hx with rfl | hx'
        · omega
        · exact hb x hx'
      · obtain ⟨hl, hb⟩ := (ih rest).mp hrest
        refine ⟨by simp [hl], fun x hx => ?_⟩
        rw [List.mem_cons] at hx; rcases hx with rfl | hx'
        · omega
        · exact hb x hx'
    · rintro ⟨hlen, hb⟩
      cases l with
      | nil => simp at hlen
      | cons a rest =>
        have ha : a < 3 := hb a List.mem_cons_self
        have hrest : rest ∈ allWorkReads k :=
          (ih rest).mpr ⟨by simp at hlen; omega, fun x hx => hb x (List.mem_cons_of_mem _ hx)⟩
        refine ⟨rest, hrest, ?_⟩
        interval_cases a <;> simp
/-- Decode a tape-symbol index `{0, 1, 2}` back into `Option Bool`. -/
@[expose]
def tmIdxToOptBool : ℕ → Option Bool
  | 0 => none | 1 => some false | _ => some true

private theorem tmIdxToOptBool_optBoolIdx (o : Option Bool) :
    tmIdxToOptBool (optBoolIdx o) = o := by
  cases o with | none => rfl | some b => cases b <;> rfl

/-- Compile a `MultiTapeTM` into an explicit transition table `TMTable`. -/
@[expose]
noncomputable def compileTM {kT numStates : ℕ} {State : Type*}
    (tm : MultiTapeTM kT Bool State) (eS : State ≃ Fin numStates) : TMTable :=
  let optStateIdx : Option State → ℕ | some q => (eS q).val | none => numStates
  let rows : List TMTransRow :=
    (List.finRange numStates).flatMap fun q => (List.range 3).flatMap fun out =>
      (List.range 3).flatMap fun inSym => (allWorkReads kT).map fun wReads =>
        let readFn : Fin kT → Option Bool := fun i => tmIdxToOptBool (wReads.getD i.val 0)
        let act := tm.tr (eS.symm q) (tmIdxToOptBool inSym) readFn
        { q := q.val, out := out, inSym := inSym, wReads := wReads,
          nextQ := optStateIdx act.state, nextOut := stepOutStatus out act.output,
          inMove := signIdx act.inputTape,
          wWrites := (List.finRange kT).map fun i =>
            optBoolIdx ((act.workTapes i).1.getD (readFn i)),
          wMoves := (List.finRange kT).map fun i => signIdx (act.workTapes i).2 }
  { kT := kT, numStates := numStates, q0 := (eS tm.q₀).val, rows := rows }

private theorem stepOutStatus_lt_three (out : ℕ) (opt : Option Bool) (hout : out < 3) :
    stepOutStatus out opt < 3 := by
  cases opt with
  | none => exact hout
  | some b => cases b with
    | false => simp [stepOutStatus_eq3]
    | true => simp only [stepOutStatus_eq2]; split_ifs <;> decide

private theorem optBoolIdx_lt_three (o : Option Bool) : optBoolIdx o < 3 := by
  cases o with | none => decide | some b => cases b <;> decide

theorem compileTM_rows_ok {kT numStates : ℕ} {State : Type*}
    (tm : MultiTapeTM kT Bool State) (eS : State ≃ Fin numStates) :
    (compileTM tm eS).q0 < (compileTM tm eS).numStates ∧
    ∀ row ∈ (compileTM tm eS).rows,
      row.nextQ ≤ (compileTM tm eS).numStates ∧ row.nextOut < 3 ∧
      ∀ i < (compileTM tm eS).kT, row.wWrites.getD i 0 < 3 := by
  refine ⟨(eS tm.q₀).isLt, ?_⟩
  intro row hrow
  simp only [compileTM, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_finRange,
    true_and] at hrow
  rcases hrow with ⟨q, out, hout, inSym, hinSym, wReads, _, rfl⟩
  refine ⟨?_, stepOutStatus_lt_three out _ hout, ?_⟩
  · cases (tm.tr (eS.symm q) (tmIdxToOptBool inSym) fun i =>
        tmIdxToOptBool (wReads.getD i.val 0)).state with
    | none => exact le_rfl | some q' => exact Nat.le_of_lt (eS q').isLt
  · intro i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem
        (by simp only [List.length_finRange]; exact hi : i < (List.finRange kT).length),
      Option.map_some, Option.getD_some]
    exact optBoolIdx_lt_three _

theorem compileTM_row_bounds {kT numStates : ℕ} {State : Type*}
    (tm : MultiTapeTM kT Bool State) (eS : State ≃ Fin numStates) :
    ∀ row ∈ (compileTM tm eS).rows,
      row.q < (compileTM tm eS).numStates ∧ row.out < 3 ∧ row.inSym < 3 ∧ row.inMove < 3 ∧
      ∀ i < (compileTM tm eS).kT, row.wReads.getD i 0 < 3 := by
  rintro row hrow
  simp only [compileTM, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_finRange,
    true_and] at hrow
  rcases hrow with ⟨q, out, hout, inSym, hinSym, wReads, hwReads, rfl⟩
  have hwr := (mem_allWorkReads_iff kT wReads).mp hwReads
  have hsign : ∀ s, signIdx s < 3 := by rintro (_ | _ | _) <;> decide
  refine ⟨q.isLt, hout, hinSym, hsign _, fun i hi => ?_⟩
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [hwr.1]; exact hi : i < wReads.length), Option.getD_some]
  exact hwr.2 _ (List.getElem_mem _)
private theorem ground_varVec_bin {B bl : ℕ} {θ : ℕ → ℕ}
    (hθ : ∀ j < B, θ (bl * B + j) ∈ ([0, 1] : List ℕ).toFinset) :
    ∃ x < 2 ^ B, (varVec B bl).map (Term.eval θ) = natBits B x := by
  let bs := (varVec B bl).map (Term.eval θ)
  have hlen : bs.length = B := by simp [bs, varVec_def]
  have hbin : ∀ b ∈ bs, b = 0 ∨ b = 1 := by
    intro b hb; rcases List.mem_map.mp hb with ⟨t, ht, rfl⟩
    rcases List.mem_map.mp ht with ⟨j, hj, rfl⟩
    have hmem := hθ j (List.mem_range.mp hj)
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hmem
    exact hmem
  refine ⟨bitsVal bs, hlen ▸ bitsVal_lt_two_pow hbin, (hlen ▸ natBits_bitsVal hbin).symm⟩
private theorem workTapePos_runFrom_abs_le {kT : ℕ} {State : Type*} {w : List Bool}
    (tm : MultiTapeTM kT Bool State) (t : ℕ) (i : Fin kT) :
    |(tm.runFrom (tm.initCfg w) t).workTapePos i| ≤ t := by
  induction t with
  | zero => simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg]
  | succ t ih =>
    rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom]
    by_cases hq : (tm.runFrom (tm.initCfg w) t).state = none
    · rw [MultiTapeTM.step_of_halt hq]; omega
    · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hq
      have hdiff : |(tm.step (tm.runFrom (tm.initCfg w) t)).workTapePos i -
          (tm.runFrom (tm.initCfg w) t).workTapePos i| ≤ 1 := by
        rw [MultiTapeTM.step_of_state hq]; exact workTapePos_apply_le _ _ i
      have htri := abs_add_le
        ((tm.step (tm.runFrom (tm.initCfg w) t)).workTapePos i -
          (tm.runFrom (tm.initCfg w) t).workTapePos i)
        ((tm.runFrom (tm.initCfg w) t).workTapePos i)
      simp only [sub_add_cancel] at htri; omega
private theorem evalStrata_one_pos_eq_lfp (R : DatalogProgram) (O : Finset ℕ)
    (base : Set GroundAtom) :
    R.evalStrata (fun _ => 0) O base 1 = OrderHom.lfp (stratumStep R (fun _ => 0) 0 O base) := rfl
private theorem mem_lfp_of_rule {R : DatalogProgram} {O : Finset ℕ} {base : Set GroundAtom}
    {r : DatalogRule} (hr : r ∈ R) {θ : ℕ → ℕ}
    (hθ : ∀ v ∈ r.vars, θ v ∈ O)
    (hbody : ∀ l ∈ r.body, l.pos = true ∧ l.atom.ground θ ∈
      OrderHom.lfp (stratumStep R (fun _ => 0) 0 O base)) :
    r.head.ground θ ∈ OrderHom.lfp (stratumStep R (fun _ => 0) 0 O base) := by
  rw [← OrderHom.map_lfp]; refine Or.inr ⟨r, hr, rfl, θ, hθ, ?_, rfl⟩
  intro l hl; obtain ⟨hpos, hmem⟩ := hbody l hl
  simp only [Literal.holdsAt_def, hpos, ↓reduceIte]; exact hmem
private theorem pred_id_eq {p₁ p₂ : PredSym} {a₁ a₂ : List ℕ}
    (h : GroundAtom.mk p₁ a₁ = GroundAtom.mk p₂ a₂) : p₁.id = p₂.id :=
  congrArg (fun g => g.pred.id) h

/-- **Exact simulation theorem**: for `tm` halting within `T_bound < 2 ^ (B - 2)` steps on `w`
with `w.length + 1 < 2 ^ B`, `mkTMPDDLTask (compileTM tm eS) B w` has a plan iff `tm` halts with
output `[true]`. -/
theorem mkTMPDDLTask_plan_iff {kT numStates : ℕ} {State : Type*}
    (tm : MultiTapeTM kT Bool State) (eS : State ≃ Fin numStates)
    (w : List Bool) (B T_bound : ℕ)
    (hB2 : 2 ≤ B) (hTlt : T_bound < 2 ^ (B - 2)) (hnlt : w.length + 1 < 2 ^ B)
    (hhaltT : (tm.runFrom (tm.initCfg w) T_bound).Halted) :
    ((mkTMPDDLTask (compileTM tm eS) B w).IsPlan []) ↔
      (tm.runFrom (tm.initCfg w) T_bound).output = [true] := by
  set tbl := compileTM tm eS
  set task := mkTMPDDLTask tbl B w
  set O : Finset ℕ := ([0, 1] : List ℕ).toFinset
  set base : Set GroundAtom := { a | a ∈ mkTMInit B w }
  set M : Set GroundAtom := OrderHom.lfp (stratumStep (mkTMRules tbl B) (fun _ => 0) 0 O base)
  have hO0 : (0 : ℕ) ∈ O := by simp [O]
  have hOiff : ∀ x, x ∈ O ↔ x = 0 ∨ x = 1 := by intro x; simp [O]
  have hderived : task.derivedModel base = M := by
    dsimp only [PDDLTask.derivedModel_def]
    have hstr : task.domain.stratum = fun _ => 0 := by funext p; rfl
    rw [hstr]; exact evalStrata_one_pos_eq_lfp _ O base
  have hplanIff : task.IsPlan [] ↔ ⟨pAccept, []⟩ ∈ M := by
    dsimp only [PDDLTask.IsPlan_def, PDDLTask.Executes_eq1, PDDLTask.Executes_eq2]
    simp only [exists_eq_left]
    change FOFormula.evalCW O (task.derivedModel base) (fun _ => 0) (FOFormula.atom ⟨pAccept, []⟩) ↔
      ⟨pAccept, []⟩ ∈ M
    simp only [FOFormula.evalCW_eq3, Atom.ground_def, List.map_nil, hderived]
  rw [hplanIff]
  have hexHalt : ∃ t, (tm.runFrom (tm.initCfg w) t).Halted := ⟨T_bound, hhaltT⟩
  classical
  let t_halt : ℕ := Nat.find hexHalt
  have htHalt : (tm.runFrom (tm.initCfg w) t_halt).Halted := Nat.find_spec hexHalt
  have htHalt_le : t_halt ≤ T_bound := Nat.find_min' hexHalt hhaltT
  have htHalt_min : ∀ t < t_halt, (tm.runFrom (tm.initCfg w) t).state ≠ none := fun t ht =>
    Nat.find_min hexHalt ht
  have houtEq : (tm.runFrom (tm.initCfg w) t_halt).output =
      (tm.runFrom (tm.initCfg w) T_bound).output :=
    congrArg Cfg.output (MultiTapeTM.runFrom_eq_of_halt tm _ htHalt_le htHalt).symm
  let offset : ℕ := 2 ^ (B - 1)
  have hpowB : 2 ^ B = 4 * 2 ^ (B - 2) := by
    have : B = (B - 2) + 2 := by omega
    conv_lhs => rw [this]
    rw [pow_add]; ring
  have hoff2 : offset = 2 * 2 ^ (B - 2) := by
    have : B - 1 = (B - 2) + 1 := by omega
    dsimp only [offset]; rw [this, pow_add]; ring
  let hcfg (t : ℕ) := tm.runFrom (tm.initCfg w) t
  let hoptIdx (o : Option State) : ℕ := match o with | some q => (eS q).val | none => numStates
  have hheadInBounds : ∀ t ≤ t_halt, ∀ i : Fin kT,
      0 < (hcfg t).workTapePos i + (offset : ℤ) ∧
      (hcfg t).workTapePos i + (offset : ℤ) < (2 ^ B : ℤ) := by
    intro t ht i
    have habs := workTapePos_runFrom_abs_le (w := w) tm t i
    have h1 : -(t : ℤ) ≤ (hcfg t).workTapePos i := (abs_le.mp habs).1
    have h2 : (hcfg t).workTapePos i ≤ (t : ℤ) := (abs_le.mp habs).2
    have htlt : t < 2 ^ (B - 2) := lt_of_le_of_lt (le_trans ht htHalt_le) hTlt
    have hpowB_Z : (2 ^ B : ℤ) = 4 * (2 ^ (B - 2) : ℤ) := by exact_mod_cast hpowB
    have hoff2_Z : (offset : ℤ) = 2 * (2 ^ (B - 2) : ℤ) := by exact_mod_cast hoff2
    omega
  let Intended : Set GroundAtom := { a : GroundAtom |
    (a = ⟨pTMBit, [0]⟩ ∨ a = ⟨pTMBit, [1]⟩) ∨
    (∃ p ≤ w.length + 1, a = ⟨pInSym B (inputSymAt w p), natBits B p⟩) ∨
    (∃ p ≤ w.length + 1, ∃ d < 3,
      a = ⟨pInNext B d, natBits B p ++ natBits B (movePosNat w.length p d)⟩) ∨
    (∃ x, x + 1 < 2 ^ B ∧ a = ⟨pSucc B, natBits B x ++ natBits B (x + 1)⟩) ∨
    (∃ x y, x < 2 ^ B ∧ y < 2 ^ B ∧ x ≠ y ∧ a = ⟨pNeq B, natBits B x ++ natBits B y⟩) ∨
    (∃ t ≤ t_halt, a = ⟨pState B kT (hoptIdx (hcfg t).state) (outStatus (hcfg t).output),
      natBits B t⟩) ∨
    (∃ t ≤ t_halt, a = ⟨pInHead B, natBits B t ++ natBits B (hcfg t).inputPos.val⟩) ∨
    (∃ t ≤ t_halt, ∃ i : Fin kT,
      a = ⟨pWHead B i.val, natBits B t ++ natBits B ((hcfg t).workTapePos i + offset).toNat⟩) ∨
    (∃ t p, ∃ i : Fin kT, ∃ s < 3, p < 2 ^ B ∧
      a = ⟨pWTape B kT i.val s, natBits B t ++ natBits B p⟩ ∧
      ((t ≤ t_halt ∧ optBoolIdx ((hcfg t).workTapes i ((p : ℤ) - offset)) = s) ∨
        t = t_halt + 1)) ∨
    (a = ⟨pAccept, []⟩ ∧ (hcfg t_halt).output = [true]) }
  have hinSymLt3 : ∀ p, inputSymAt w p < 3 := fun p => by
    dsimp only [inputSymAt_def]; split_ifs <;> omega
  have hInt_pBit : ∀ x, ⟨pTMBit, [x]⟩ ∈ Intended → x = 0 ∨ x = 1 := by
    intro x hx
    rcases hx with (h | h) | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h, _⟩ | ⟨h, _⟩
    · cases h; exact Or.inl rfl
    · cases h; exact Or.inr rfl
    all_goals (exfalso; have hid := pred_id_eq h; simp only [
      pTMBit_def, pInSym_def, pInNext_def, pSucc_def, pNeq_def,
      pState_def, pInHead_def, pWHead_def, pWTape_def, pAccept_def] at hid; omega)
  have hInt_pInSym : ∀ s args, ⟨pInSym B s, args⟩ ∈ Intended → s < 3 →
      ∃ p ≤ w.length + 1, inputSymAt w p = s ∧ args = natBits B p := by
    intro s args hx hs
    rcases hx with (h | h) | ⟨p, hp, h⟩ | ⟨_, _, d, hd, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h, _⟩ | ⟨h, _⟩
    · exfalso; have hid := pred_id_eq h; simp only [pTMBit_def, pInSym_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pTMBit_def, pInSym_def] at hid; omega
    · have hid := pred_id_eq h; simp only [pInSym_def] at hid
      exact ⟨p, hp, by omega, congrArg GroundAtom.args h⟩
    all_goals (exfalso; have hid := pred_id_eq h; simp only [
      pInSym_def, pInNext_def, pSucc_def, pNeq_def, pState_def,
      pInHead_def, pWHead_def, pWTape_def, pAccept_def] at hid; omega)
  have hInt_pInNext : ∀ d args, ⟨pInNext B d, args⟩ ∈ Intended → d < 3 →
      ∃ p ≤ w.length + 1, args = natBits B p ++ natBits B (movePosNat w.length p d) := by
    intro d args hx hd
    rcases hx with (h | h) | ⟨p, _, h⟩ | ⟨p, hp, d', hd', h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h, _⟩ | ⟨h, _⟩
    · exfalso; have hid := pred_id_eq h; simp only [pTMBit_def, pInNext_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pTMBit_def, pInNext_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pInSym_def, pInNext_def] at hid
      have := hinSymLt3 p; omega
    · have hid := pred_id_eq h; simp only [pInNext_def] at hid
      have : d = d' := by omega
      subst this; exact ⟨p, hp, congrArg GroundAtom.args h⟩
    all_goals (exfalso; have hid := pred_id_eq h; simp only [
      pInNext_def, pSucc_def, pNeq_def, pState_def, pInHead_def,
      pWHead_def, pWTape_def, pAccept_def] at hid; omega)
  have hInt_pSucc : ∀ args, ⟨pSucc B, args⟩ ∈ Intended →
      ∃ x, x + 1 < 2 ^ B ∧ args = natBits B x ++ natBits B (x + 1) := by
    intro args hx
    rcases hx with (h | h) | ⟨p, _, h⟩ | ⟨_, _, d, hd, h⟩ | ⟨x, hxlt, h⟩ | ⟨_, _, _, _, _, h⟩ |
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h, _⟩ | ⟨h, _⟩
    · exfalso; have hid := pred_id_eq h; simp only [pTMBit_def, pSucc_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pTMBit_def, pSucc_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pInSym_def, pSucc_def] at hid
      have := hinSymLt3 p; omega
    · exfalso; have hid := pred_id_eq h; simp only [pInNext_def, pSucc_def] at hid; omega
    · exact ⟨x, hxlt, congrArg GroundAtom.args h⟩
    all_goals (exfalso; have hid := pred_id_eq h; simp only [
      pSucc_def, pNeq_def, pState_def, pInHead_def,
      pWHead_def, pWTape_def, pAccept_def] at hid; omega)
  have hInt_pNeq : ∀ args, ⟨pNeq B, args⟩ ∈ Intended →
      ∃ x y, x < 2 ^ B ∧ y < 2 ^ B ∧ x ≠ y ∧ args = natBits B x ++ natBits B y := by
    intro args hx
    rcases hx with (h | h) | ⟨p, _, h⟩ | ⟨_, _, d, hd, h⟩ | ⟨_, _, h⟩ | ⟨x, y, hx1, hy1, hne, h⟩ |
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h, _⟩ | ⟨h, _⟩
    · exfalso; have hid := pred_id_eq h; simp only [pTMBit_def, pNeq_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pTMBit_def, pNeq_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pInSym_def, pNeq_def] at hid
      have := hinSymLt3 p; omega
    · exfalso; have hid := pred_id_eq h; simp only [pInNext_def, pNeq_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pSucc_def, pNeq_def] at hid; omega
    · exact ⟨x, y, hx1, hy1, hne, congrArg GroundAtom.args h⟩
    all_goals (exfalso; have hid := pred_id_eq h; simp only [
      pNeq_def, pState_def, pInHead_def, pWHead_def, pWTape_def,
      pAccept_def] at hid; omega)
  have hInt_pState : ∀ q out args, ⟨pState B kT q out, args⟩ ∈ Intended → out < 3 →
      ∃ t ≤ t_halt, hoptIdx (hcfg t).state = q ∧ outStatus (hcfg t).output = out ∧
        args = natBits B t := by
    intro q out args hx hout
    rcases hx with (h | h) | ⟨p, _, h⟩ | ⟨_, _, d, hd, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
      ⟨t, ht, h⟩ | ⟨_, _, h⟩ | ⟨_, _, i, h⟩ | ⟨_, _, i, s, hs, _, h, _⟩ | ⟨h, _⟩
    · exfalso; have hid := pred_id_eq h; simp only [pTMBit_def, pState_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pTMBit_def, pState_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pInSym_def, pState_def] at hid
      have := hinSymLt3 p; omega
    · exfalso; have hid := pred_id_eq h; simp only [pInNext_def, pState_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pSucc_def, pState_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pNeq_def, pState_def] at hid; omega
    · have hid := pred_id_eq h; simp only [pState_def] at hid
      have ho2 : outStatus (hcfg t).output < 3 := by rw [outStatus_unfold]; split <;> decide
      exact ⟨t, ht, by omega, by omega, congrArg GroundAtom.args h⟩
    · exfalso; have hid := pred_id_eq h; simp only [pInHead_def, pState_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pWHead_def,
        pState_def] at hid; have := i.isLt; omega
    · exfalso; have hid := pred_id_eq h; simp only [pWTape_def,
        pState_def] at hid; have := i.isLt; omega
    · exfalso; have hid := pred_id_eq h; simp only [pAccept_def, pState_def] at hid; omega
  have hInt_pInHead : ∀ args, ⟨pInHead B, args⟩ ∈ Intended →
      ∃ t ≤ t_halt, args = natBits B t ++ natBits B (hcfg t).inputPos.val := by
    intro args hx
    rcases hx with (h | h) | ⟨p, _, h⟩ | ⟨_, _, d, hd, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
      ⟨_, _, h⟩ | ⟨t, ht, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h, _⟩ | ⟨h, _⟩
    · exfalso; have hid := pred_id_eq h; simp only [pTMBit_def, pInHead_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pTMBit_def, pInHead_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pInSym_def, pInHead_def] at hid
      have := hinSymLt3 p; omega
    · exfalso; have hid := pred_id_eq h; simp only [pInNext_def, pInHead_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pSucc_def, pInHead_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pNeq_def, pInHead_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pState_def, pInHead_def] at hid; omega
    · exact ⟨t, ht, congrArg GroundAtom.args h⟩
    · exfalso; have hid := pred_id_eq h; simp only [pWHead_def, pInHead_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pWTape_def, pInHead_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pAccept_def, pInHead_def] at hid; omega
  have hInt_pWHead : ∀ i : Fin kT, ∀ args, ⟨pWHead B i.val, args⟩ ∈ Intended →
      ∃ t ≤ t_halt,
        args = natBits B t ++ natBits B ((hcfg t).workTapePos i + offset).toNat := by
    intro i args hx
    rcases hx with (h | h) | ⟨p, _, h⟩ | ⟨_, _, d, hd, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨t, ht, i', h⟩ | ⟨_, _, j, s, hs, _, h, _⟩ | ⟨h, _⟩
    · exfalso; have hid := pred_id_eq h; simp only [pTMBit_def, pWHead_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pTMBit_def, pWHead_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pInSym_def, pWHead_def] at hid
      have := hinSymLt3 p; omega
    · exfalso; have hid := pred_id_eq h; simp only [pInNext_def, pWHead_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pSucc_def, pWHead_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pNeq_def, pWHead_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pState_def,
        pWHead_def] at hid; have := i.isLt; omega
    · exfalso; have hid := pred_id_eq h; simp only [pInHead_def, pWHead_def] at hid; omega
    · have hid := pred_id_eq h; simp only [pWHead_def] at hid
      have hi : i = i' := Fin.ext (by omega)
      subst hi; exact ⟨t, ht, congrArg GroundAtom.args h⟩
    · exfalso; have hid := pred_id_eq h; simp only [pWTape_def,
        pWHead_def] at hid; have := i.isLt; omega
    · exfalso; have hid := pred_id_eq h; simp only [pAccept_def, pWHead_def] at hid; omega
  have hInt_pWTape : ∀ i : Fin kT, ∀ s < 3, ∀ args, ⟨pWTape B kT i.val s, args⟩ ∈ Intended →
      ∃ t p, p < 2 ^ B ∧ args = natBits B t ++ natBits B p ∧
        ((t ≤ t_halt ∧ optBoolIdx ((hcfg t).workTapes i ((p : ℤ) - offset)) = s) ∨
          t = t_halt + 1) := by
    intro i s hs args hx
    rcases hx with (h | h) | ⟨p, _, h⟩ | ⟨_, _, d, hd, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, j, h⟩ | ⟨t, p, i', s', hs', hp, h, hor⟩ | ⟨h, _⟩
    · exfalso; have hid := pred_id_eq h; simp only [pTMBit_def, pWTape_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pTMBit_def, pWTape_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pInSym_def, pWTape_def] at hid
      have := hinSymLt3 p; omega
    · exfalso; have hid := pred_id_eq h; simp only [pInNext_def, pWTape_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pSucc_def, pWTape_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pNeq_def, pWTape_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pState_def,
        pWTape_def] at hid; have := i.isLt; omega
    · exfalso; have hid := pred_id_eq h; simp only [pInHead_def, pWTape_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pWHead_def,
        pWTape_def] at hid; have := j.isLt; omega
    · have hid := pred_id_eq h; simp only [pWTape_def] at hid
      have hi : i = i' := Fin.ext (by omega)
      have hss : s = s' := by omega
      subst hi; subst hss; exact ⟨t, p, hp, congrArg GroundAtom.args h, hor⟩
    · exfalso; have hid := pred_id_eq h; simp only [pAccept_def, pWTape_def] at hid; omega
  -- Soundness: `M ⊆ Intended`.
  have hSound : M ⊆ Intended := by
    apply OrderHom.lfp_le; intro a ha
    rcases ha with hbase | ⟨r, hr, _, θ, hθ, hbody, rfl⟩
    · simp only [base, Set.mem_ofPred_eq, mkTMInit_def, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map, List.mem_flatMap, List.mem_range] at hbase
      rcases hbase with ((rfl | rfl) | ⟨p, hp, rfl⟩) | ⟨p, hp, d, hd, rfl⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl ⟨p, by omega, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨p, by omega, d, hd, rfl⟩))
    · have hbodyP : ∀ l ∈ r.body, l.pos = true → l.atom.ground θ ∈ Intended := fun l hl hp => by
        have h := hbody l hl; simp only [Literal.holdsAt_def, hp, ↓reduceIte] at h; exact h
      simp only [mkTMRules_def, List.mem_append, List.mem_singleton] at hr
      rcases hr with (((((h1 | h2) | h3) | h4) | h5) | rfl)
      · -- `Succ` rules
        rcases List.mem_map.mp h1 with ⟨j, hj, rfl⟩
        have hjlt : j < B := List.mem_range.mp hj
        let rest := ((List.range (B - 1 - j)).map fun t => Term.var (j + 1 + t)).map (Term.eval θ)
        have hrestBin : ∀ b ∈ rest, b = 0 ∨ b = 1 := by
          intro b hb; rcases List.mem_map.mp hb with ⟨t, ht, rfl⟩
          have hl : Literal.mk true ⟨pTMBit, [t]⟩ ∈
              bitLits ((List.range (B - 1 - j)).map fun k => Term.var (j + 1 + k)) :=
            List.mem_map.mpr ⟨t, ht, rfl⟩
          exact hInt_pBit (t.eval θ) (hbodyP _ hl rfl)
        let xBs := List.replicate j 1 ++ 0 :: rest
        let yBs := List.replicate j 0 ++ 1 :: rest
        have hxLen : xBs.length = B := by simp [xBs, rest]; omega
        have hyLen : yBs.length = B := by simp [yBs, rest]; omega
        have hxBin : ∀ b ∈ xBs, b = 0 ∨ b = 1 := fun b hb => by
          simp only [xBs, List.mem_append, List.mem_replicate, List.mem_cons] at hb
          rcases hb with ⟨_, rfl⟩ | rfl | hr
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact hrestBin b hr
        have hyBin : ∀ b ∈ yBs, b = 0 ∨ b = 1 := fun b hb => by
          simp only [yBs, List.mem_append, List.mem_replicate, List.mem_cons] at hb
          rcases hb with ⟨_, rfl⟩ | rfl | hr
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact hrestBin b hr
        have hsuccVal : bitsVal xBs + 1 = bitsVal yBs := bitsVal_succ_pattern j rest
        have hylt : bitsVal yBs < 2 ^ B := hyLen ▸ bitsVal_lt_two_pow hyBin
        have hxEq : natBits B (bitsVal xBs) = xBs := hxLen ▸ natBits_bitsVal hxBin
        have hyEq : natBits B (bitsVal xBs + 1) = yBs := by
          rw [hsuccVal]; exact hyLen ▸ natBits_bitsVal hyBin
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨bitsVal xBs, by omega, ?_⟩)))
        simp only [Atom.ground_def, List.map_append, List.map_replicate, List.map_cons,
          Term.eval_eq2]
        rw [hxEq, hyEq]
      · -- `Neq` rules
        rcases List.mem_flatMap.mp h2 with ⟨j, hj, h2'⟩
        have hjlt : j < B := List.mem_range.mp hj
        have hdir : ∀ a b : ℕ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → a ≠ b →
            r = (let xVec := (List.range B).map fun i => if i == j then Term.const a else Term.var i
                 let yVec := (List.range B).map fun i =>
                   if i == j then Term.const b else Term.var (B + i)
                 let xVars := ((List.range B).filter fun i => i != j).map Term.var
                 let yVars := ((List.range B).filter fun i => i != j).map fun i => Term.var (B + i)
                 ⟨⟨pNeq B, xVec ++ yVec⟩, bitLits (xVars ++ yVars)⟩) →
            r.head.ground θ ∈ Intended := by
          intro a b ha hb hab hrEq; subst hrEq
          let xBs := ((List.range B).map fun i =>
            if i == j then Term.const a else Term.var i).map (Term.eval θ)
          let yBs := ((List.range B).map fun i =>
            if i == j then Term.const b else Term.var (B + i)).map (Term.eval θ)
          have hxLen : xBs.length = B := by simp [xBs]
          have hyLen : yBs.length = B := by simp [yBs]
          let bList := ((List.range B).filter fun i => i != j).map Term.var ++
            ((List.range B).filter fun i => i != j).map fun i => Term.var (B + i)
          have hxBin : ∀ c ∈ xBs, c = 0 ∨ c = 1 := fun c hc => by
            rcases List.mem_map.mp hc with ⟨t, ht, rfl⟩
            rcases List.mem_map.mp ht with ⟨i, hi, rfl⟩
            by_cases hij : i = j
            · subst hij; simp [Term.eval_eq2, ha]
            · have hne : (i == j) = false := beq_false_of_ne hij
              simp only [hne, Bool.false_eq_true, ↓reduceIte, Term.eval_eq1]
              have hmemV : Term.var i ∈ ((List.range B).filter fun i => i != j).map Term.var :=
                List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hi, by simp [hij]⟩, rfl⟩
              exact hInt_pBit (θ i) (hbodyP _
                (List.mem_map.mpr ⟨Term.var i, List.mem_append_left _ hmemV, rfl⟩ :
                  Literal.mk true ⟨pTMBit, [Term.var i]⟩ ∈ bitLits bList) rfl)
          have hyBin : ∀ c ∈ yBs, c = 0 ∨ c = 1 := fun c hc => by
            rcases List.mem_map.mp hc with ⟨t, ht, rfl⟩
            rcases List.mem_map.mp ht with ⟨i, hi, rfl⟩
            by_cases hij : i = j
            · subst hij; simp [Term.eval_eq2, hb]
            · have hne : (i == j) = false := beq_false_of_ne hij
              simp only [hne, Bool.false_eq_true, ↓reduceIte, Term.eval_eq1]
              have hmemV : Term.var (B + i) ∈
                  ((List.range B).filter fun i => i != j).map fun i => Term.var (B + i) :=
                List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hi, by simp [hij]⟩, rfl⟩
              exact hInt_pBit (θ (B + i)) (hbodyP _
                (List.mem_map.mpr ⟨Term.var (B + i), List.mem_append_right _ hmemV, rfl⟩ :
                  Literal.mk true ⟨pTMBit, [Term.var (B + i)]⟩ ∈ bitLits bList) rfl)
          have hneBs : xBs ≠ yBs := by
            intro heq
            have hget : xBs.getD j 0 = yBs.getD j 0 := congrArg (fun l => l.getD j 0) heq
            have hxj : xBs.getD j 0 = a := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < xBs.length),
                Option.getD_some]; simp [xBs, Term.eval_eq2]
            have hyj : yBs.getD j 0 = b := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < yBs.length),
                Option.getD_some]; simp [yBs, Term.eval_eq2]
            rw [hxj, hyj] at hget; exact hab hget
          have hxNat : natBits B (bitsVal xBs) = xBs := by
            simpa only [hxLen] using natBits_bitsVal hxBin
          have hyNat : natBits B (bitsVal yBs) = yBs := by
            simpa only [hyLen] using natBits_bitsVal hyBin
          have hneVal : bitsVal xBs ≠ bitsVal yBs := fun heq =>
            hneBs (by rw [← hxNat, ← hyNat, heq])
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨bitsVal xBs, bitsVal yBs,
            hxLen ▸ bitsVal_lt_two_pow hxBin, hyLen ▸ bitsVal_lt_two_pow hyBin, hneVal, ?_⟩))))
          simp only [Atom.ground_def, List.map_append]; rw [hxNat, hyNat]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2'; rcases h2' with h | h
        · exact hdir 0 1 (Or.inl rfl) (Or.inr rfl) (by decide) h
        · exact hdir 1 0 (Or.inr rfl) (Or.inl rfl) (by decide) h
      · -- Initial rules at `T = 0`
        simp only [mkInitRules_def, List.mem_cons, List.mem_append, List.mem_map,
          List.mem_range] at h3
        rcases h3 with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, Nat.zero_le _, ?_⟩)))))
          simp only [Atom.ground_def, List.map_replicate, Term.eval_eq2, hcfg, MultiTapeTM.runFrom,
            Function.iterate_zero_apply, MultiTapeNTM.initCfg, Cfg.init, hoptIdx, outStatus_eq1,
            tbl, compileTM, natBits_zero]
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, Nat.zero_le _, ?_⟩))))))
          have h1 : (1 : Fin (w.length + 2)).val = 1 := by
            simp [Nat.mod_eq_of_lt (by omega : 1 < w.length + 2)]
          simp only [Atom.ground_def, List.map_append, List.map_replicate, List.map_cons,
            Term.eval_eq2,
            hcfg, MultiTapeTM.runFrom, Function.iterate_zero_apply, MultiTapeNTM.initCfg, Cfg.init,
            h1, natBits_zero, natBits_one (by omega : 1 ≤ B)]
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨0, Nat.zero_le _, ⟨i, hi⟩, ?_⟩)))))))
          simp only [Atom.ground_def, List.map_append, List.map_replicate, List.map_singleton,
            Term.eval_eq2, hcfg, MultiTapeTM.runFrom, Function.iterate_zero_apply,
            MultiTapeNTM.initCfg, Cfg.init, Int.zero_add, Int.toNat_natCast, natBits_zero,
            natBits_two_pow_pred (by omega : 1 ≤ B), offset]
        · have hbin : ∀ j < B, θ (0 * B + j) ∈ O := fun j hj => by
            have hl : Literal.mk true ⟨pTMBit, [Term.var (0 * B + j)]⟩ ∈ bitLits (varVec B 0) :=
              List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, rfl⟩
            exact (hOiff _).mpr (hInt_pBit _ (hbodyP _ hl rfl))
          obtain ⟨p, hplt, hpEq⟩ := ground_varVec_bin hbin
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨0, p, ⟨i, hi⟩, 0, by decide, hplt, ?_, Or.inl ⟨Nat.zero_le _, ?_⟩⟩))))))))
          · simp only [Atom.ground_def, List.map_append, List.map_replicate,
              Term.eval_eq2, natBits_zero,
              hpEq, tbl, compileTM]
          · simp [hcfg, MultiTapeTM.runFrom, MultiTapeNTM.initCfg, optBoolIdx_eq1]
      · -- Transition rules
        rcases List.mem_flatMap.mp h4 with ⟨row, hrow, hr'⟩
        have hmemBody : ∀ l ∈ mkRowBody kT B row, l.atom.ground θ ∈ Intended := by
          intro l hl
          have hbe : r.body = mkRowBody kT B row := by
            simp only [mkRowRules_def, List.mem_cons, List.mem_append, List.mem_map,
              List.mem_range] at hr'
            rcases hr' with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
          have hpos : l.pos = true := by
            simp only [mkRowBody_def, List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hl
            rcases hl with (rfl | rfl | rfl | rfl | rfl) | ⟨i, _, hwi⟩
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · split_ifs at hwi <;>
                (simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hwi;
                 rcases hwi with (rfl | rfl) | rfl <;> rfl)
          exact hbodyP l (hbe ▸ hl) hpos
        simp only [tbl, compileTM, List.mem_flatMap, List.mem_map, List.mem_range,
          List.mem_finRange, true_and] at hrow
        rcases hrow with ⟨q, out, hout, inSym, hinSym, wReads, hwReads, rfl⟩
        let act0 := tm.tr (eS.symm q) (tmIdxToOptBool inSym)
          (fun i => tmIdxToOptBool (wReads.getD i.val 0))
        let row0 : TMTransRow :=
          { q := q.val, out := out, inSym := inSym, wReads := wReads,
            nextQ := match act0.state with | some q => (eS q).val | none => numStates,
            nextOut := stepOutStatus out act0.output, inMove := signIdx act0.inputTape,
            wWrites := (List.finRange kT).map fun i => optBoolIdx
              ((act0.workTapes i).1.getD (tmIdxToOptBool (wReads.getD i.val 0))),
            wMoves := (List.finRange kT).map fun i => signIdx (act0.workTapes i).2 }
        have hSuccT := hInt_pSucc _ (hmemBody ⟨true, ⟨pSucc B, varVec B 0 ++ varVec B 1⟩⟩
          (by simp [mkRowBody_def]))
        have hStateT := hInt_pState q.val out _
          (hmemBody ⟨true, ⟨pState B kT q.val out, varVec B 0⟩⟩
          (by simp [mkRowBody_def])) hout
        have hInHeadT := hInt_pInHead _ (hmemBody ⟨true, ⟨pInHead B, varVec B 0 ++ varVec B 2⟩⟩
          (by simp [mkRowBody_def]))
        have hInSymT := hInt_pInSym inSym _ (hmemBody ⟨true, ⟨pInSym B inSym, varVec B 2⟩⟩
          (by simp [mkRowBody_def])) hinSym
        have hInNextT := hInt_pInNext _ _
          (hmemBody ⟨true, ⟨pInNext B (signIdx (tm.tr (eS.symm q) (tmIdxToOptBool inSym)
            (fun i => tmIdxToOptBool (wReads.getD i.val 0))).inputTape),
            varVec B 2 ++ varVec B 3⟩⟩ (by simp [mkRowBody_def]))
          (by cases (tm.tr (eS.symm q) _ _).inputTape <;> decide)
        rcases hStateT with ⟨t, htle, hstEq, houtEqT, htVec⟩
        have htltB : t < 2 ^ B := by
          have := lt_of_le_of_lt (le_trans htle htHalt_le) hTlt; omega
        have htLtHalt : t < t_halt := by
          by_contra hge
          have hteq : t = t_halt := by omega
          subst hteq
          have : hoptIdx (hcfg t_halt).state = numStates := by dsimp only [hcfg]; rw [htHalt]
          have := q.isLt; omega
        have hcfgState : (hcfg t).state = some (eS.symm q) := by
          cases hcs : (hcfg t).state with
          | none => exact absurd hcs (htHalt_min t htLtHalt)
          | some q' =>
            simp only [hcs, hoptIdx] at hstEq
            have : eS q' = q := Fin.ext hstEq
            rw [← this, eS.symm_apply_apply]
        rcases hSuccT with ⟨t1, ht1lt, htSucc⟩
        simp only [List.map_append] at htSucc
        have htsplit := List.append_inj htSucc (by simp [varVec_def, natBits_length])
        rcases natBits_inj htltB (by omega) (htVec.symm.trans htsplit.1) with rfl
        have ht'Vec : (varVec B 1).map (Term.eval θ) = natBits B (t + 1) := htsplit.2
        rcases hInHeadT with ⟨t2, ht2le, hinH⟩
        simp only [List.map_append] at hinH
        have hinHsplit := List.append_inj hinH (by simp [varVec_def, natBits_length])
        have ht2ltB : t2 < 2 ^ B := by
          have := lt_of_le_of_lt (le_trans ht2le htHalt_le) hTlt; omega
        rcases natBits_inj htltB ht2ltB (htVec.symm.trans hinHsplit.1) with rfl
        have hinVec : (varVec B 2).map (Term.eval θ) = natBits B (hcfg t).inputPos.val :=
          hinHsplit.2
        rcases hInSymT with ⟨pIn, hpInle, hsymAt, hpInVec⟩
        have hpInEq : pIn = (hcfg t).inputPos.val :=
          natBits_inj (by omega) (by have := (hcfg t).inputPos.isLt; omega)
            (hpInVec.symm.trans hinVec)
        subst hpInEq
        have hinSymEq : tmIdxToOptBool inSym = (hcfg t).inputSymbol := by
          rw [← hsymAt, ← optBoolIdx_inputSymbol, tmIdxToOptBool_optBoolIdx]
        rcases hInNextT with ⟨pIn2, hpIn2le, hinNextEq⟩
        simp only [List.map_append] at hinNextEq
        have hinNextSplit := List.append_inj hinNextEq (by simp [varVec_def, natBits_length])
        have hpIn2Eq : pIn2 = (hcfg t).inputPos.val :=
          natBits_inj (by omega) (by have := (hcfg t).inputPos.isLt; omega)
            (hinNextSplit.1.symm.trans hinVec)
        subst hpIn2Eq
        have hin'Vec : (varVec B 3).map (Term.eval θ) =
            natBits B (movePosNat w.length (hcfg t).inputPos.val
              (signIdx (tm.tr (eS.symm q) _ _).inputTape)) := hinNextSplit.2
        have ⟨hwLen, hwLt⟩ := (mem_allWorkReads_iff kT wReads).mp hwReads
        have hWork : ∀ i : Fin kT,
            (varVec B (4 + 2 * i.val)).map (Term.eval θ) =
              natBits B ((hcfg t).workTapePos i + offset).toNat ∧
            tmIdxToOptBool (wReads.getD i.val 0) = (hcfg t).workTapeSymbols i := by
          intro i
          have hriLt : wReads.getD i.val 0 < 3 := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : i.val < wReads.length), Option.getD_some]
            exact hwLt _ (List.getElem_mem _)
          have hmemWH : Literal.mk true
              ⟨pWHead B i.val, varVec B 0 ++ varVec B (4 + 2 * i.val)⟩ ∈
              mkRowBody kT B row0 := by
            simp only [mkRowBody_def, List.mem_append, List.mem_flatMap, List.mem_range]
            refine Or.inr ⟨i.val, i.isLt, ?_⟩
            split_ifs <;> simp
          have hmemWT : Literal.mk true
              ⟨pWTape B kT i.val (wReads.getD i.val 0),
                varVec B 0 ++ varVec B (4 + 2 * i.val)⟩ ∈
              mkRowBody kT B row0 := by
            simp only [mkRowBody_def, List.mem_append, List.mem_flatMap, List.mem_range]
            refine Or.inr ⟨i.val, i.isLt, ?_⟩
            split_ifs <;> simp [row0]
          rcases hInt_pWHead i _ (hmemBody _ hmemWH) with ⟨tw, htwle, hwhEq⟩
          simp only [List.map_append] at hwhEq
          have hwhSplit := List.append_inj hwhEq (by simp [varVec_def, natBits_length])
          have htwltB : tw < 2 ^ B := by
            have := lt_of_le_of_lt (le_trans htwle htHalt_le) hTlt; omega
          rcases natBits_inj htltB htwltB (htVec.symm.trans hwhSplit.1) with rfl
          have hhVec : (varVec B (4 + 2 * i.val)).map (Term.eval θ) =
              natBits B ((hcfg t).workTapePos i + offset).toNat := hwhSplit.2
          rcases hInt_pWTape i _ hriLt _ (hmemBody _ hmemWT) with ⟨tw2, p2, hp2lt, hwtEq, hor⟩
          simp only [List.map_append] at hwtEq
          have hwtSplit := List.append_inj hwtEq (by simp [varVec_def, natBits_length])
          have htw2ltB : tw2 < 2 ^ B := by
            rcases hor with ⟨hle, _⟩ | rfl
            · have := lt_of_le_of_lt (le_trans hle htHalt_le) hTlt; omega
            · have := lt_of_le_of_lt htHalt_le hTlt; omega
          rcases natBits_inj htltB htw2ltB (htVec.symm.trans hwtSplit.1) with rfl
          have hbnd := hheadInBounds t htle i
          have hbndNat : ((hcfg t).workTapePos i + offset).toNat < 2 ^ B :=
            (Int.toNat_lt (by omega)).mpr (by exact_mod_cast hbnd.2)
          have hp2Eq : p2 = ((hcfg t).workTapePos i + offset).toNat :=
            natBits_inj hp2lt hbndNat (hwtSplit.2.symm.trans hhVec)
          subst hp2Eq; rcases hor with ⟨_, hsym⟩ | heq
          · have hsub : (((hcfg t).workTapePos i + (offset : ℤ)).toNat : ℤ) - offset =
                (hcfg t).workTapePos i := by omega
            rw [hsub] at hsym; exact ⟨hhVec, by rw [← hsym, tmIdxToOptBool_optBoolIdx]; rfl⟩
          · omega
        have hreadFnEq : (fun i : Fin kT => tmIdxToOptBool (wReads.getD i.val 0)) =
            (hcfg t).workTapeSymbols := funext fun i => (hWork i).2
        set act := tm.tr (eS.symm q) (tmIdxToOptBool inSym)
          (fun i : Fin kT => tmIdxToOptBool (wReads.getD i.val 0))
        have hactEq : act0 = act := rfl
        have hstepCfg : hcfg (t + 1) = act.apply (hcfg t) := by
          dsimp only [hcfg]
          rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom,
            MultiTapeTM.step_of_state hcfgState]
          simp only [act, hinSymEq, hreadFnEq]; rfl
        simp only [mkRowRules_def, List.mem_cons, List.mem_append, List.mem_map,
          List.mem_range] at hr'
        rcases hr' with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t + 1, by omega, ?_⟩)))))
          simp only [Atom.ground_def, ht'Vec, hstepCfg, Action.apply_state, Action.apply_output,
            outStatus_append, houtEqT, tbl, compileTM, hoptIdx]
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t + 1, by omega, ?_⟩))))))
          simp only [Atom.ground_def, List.map_append, ht'Vec, hin'Vec, hstepCfg,
            Action.apply_inputPos,
            val_moveInputPos_eq_movePosNat]
        · let fi : Fin kT := ⟨i, hi⟩
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨t + 1, by omega, fi, ?_⟩)))))))
          simp only [Atom.ground_def, List.map_append, ht'Vec]; congr 2
          have hmvEq : ((List.finRange kT).map fun j => signIdx (act.workTapes j).2).getD i 1 =
              signIdx (act.workTapes fi).2 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem
                (by simp only [List.length_finRange]; exact hi : i < (List.finRange kT).length),
              Option.map_some, Option.getD_some, List.getElem_finRange]; rfl
          have hposEq : (hcfg (t + 1)).workTapePos fi =
              (hcfg t).workTapePos fi + (act.workTapes fi).2 := by rw [hstepCfg]; rfl
          have hbnd := hheadInBounds t htle fi
          have hbndNat : ((hcfg t).workTapePos fi + offset).toNat < 2 ^ B :=
            (Int.toNat_lt (by omega)).mpr (by exact_mod_cast hbnd.2)
          have hwhi := (hWork fi).1
          rw [hmvEq, hposEq]
          cases hmv : (act.workTapes fi).2 with
          | zero =>
            have hz : ((SignType.zero : SignType) : ℤ) = 0 := rfl
            rw [hz, add_zero]; simp only [signIdx_eq2, beq_self_eq_true, ↓reduceIte]; exact hwhi
          | pos =>
            have hp : ((SignType.pos : SignType) : ℤ) = 1 := rfl
            rw [hp]; simp only [signIdx_eq3, beq_iff_eq, OfNat.ofNat_ne_one, ↓reduceIte]
            have hmemS : Literal.mk true
                ⟨pSucc B, varVec B (4 + 2 * i) ++ varVec B (4 + 2 * i + 1)⟩ ∈
                mkRowBody kT B row0 := by
              simp only [mkRowBody_def, row0, List.mem_append, List.mem_flatMap, List.mem_range]
              refine Or.inr ⟨i, hi, ?_⟩
              rw [hactEq, hmvEq, hmv, signIdx_eq3]; simp
            rcases hInt_pSucc _ (hmemBody _ hmemS) with ⟨x, hxlt, hsEq⟩
            simp only [List.map_append] at hsEq
            have hsp := List.append_inj hsEq (by simp [varVec_def, natBits_length])
            have hxEq : x = ((hcfg t).workTapePos fi + offset).toNat :=
              natBits_inj (by omega) hbndNat (hsp.1.symm.trans hwhi)
            rw [hsp.2, hxEq]; congr 1; omega
          | neg =>
            have hn : ((SignType.neg : SignType) : ℤ) = -1 := rfl
            rw [hn]; simp only [signIdx_eq1, beq_iff_eq, Nat.zero_ne_one, ↓reduceIte]
            have hmemS : Literal.mk true
                ⟨pSucc B, varVec B (4 + 2 * i + 1) ++ varVec B (4 + 2 * i)⟩ ∈
                mkRowBody kT B row0 := by
              simp only [mkRowBody_def, row0, List.mem_append, List.mem_flatMap, List.mem_range]
              refine Or.inr ⟨i, hi, ?_⟩
              rw [hactEq, hmvEq, hmv, signIdx_eq1]; simp
            rcases hInt_pSucc _ (hmemBody _ hmemS) with ⟨x, hxlt, hsEq⟩
            simp only [List.map_append] at hsEq
            have hsp := List.append_inj hsEq (by simp [varVec_def, natBits_length])
            have hxEq : x + 1 = ((hcfg t).workTapePos fi + offset).toNat :=
              natBits_inj hxlt hbndNat (hsp.2.symm.trans hwhi)
            rw [hsp.1]; congr 1; omega
        · let fi : Fin kT := ⟨i, hi⟩
          have hbnd := hheadInBounds t htle fi
          have hbndNat : ((hcfg t).workTapePos fi + offset).toNat < 2 ^ B :=
            (Int.toNat_lt (by omega)).mpr (by exact_mod_cast hbnd.2)
          have hwrEq : ((List.finRange kT).map fun j => optBoolIdx
              ((act.workTapes j).1.getD (tmIdxToOptBool (wReads.getD j.val 0)))).getD i 0 =
              optBoolIdx ((act.workTapes fi).1.getD ((hcfg t).workTapeSymbols fi)) := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem
                (by simp only [List.length_finRange]; exact hi : i < (List.finRange kT).length),
              Option.map_some, Option.getD_some, List.getElem_finRange]
            exact congrArg (fun x => optBoolIdx ((act.workTapes fi).1.getD x)) (hWork fi).2
          let symW := ((List.finRange kT).map fun j =>
            optBoolIdx ((act.workTapes j).1.getD (tmIdxToOptBool (wReads.getD j.val 0)))).getD i 0
          change Atom.ground θ ⟨pWTape B kT i symW, varVec B 1 ++ varVec B (4 + 2 * i)⟩ ∈ Intended
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨t + 1, ((hcfg t).workTapePos fi + offset).toNat, fi, symW, ?_, hbndNat, ?_,
              Or.inl ⟨by omega, ?_⟩⟩))))))))
          · dsimp only [symW]; rw [hwrEq]; exact optBoolIdx_lt_three _
          · simp only [Atom.ground_def, List.map_append, ht'Vec, show i = fi.val from rfl,
              (hWork fi).1]
          · dsimp only [symW]; rw [hwrEq, hstepCfg]
            have hsub : (((hcfg t).workTapePos fi + (offset : ℤ)).toNat : ℤ) - offset =
                (hcfg t).workTapePos fi := by omega
            rw [hsub]; simp only [Action.apply]
            cases (act.workTapes fi).1 with
            | none => rfl
            | some sym => simp [Function.update_self]
      · -- Inertia rules
        rcases List.mem_flatMap.mp h5 with ⟨i, hi, h5'⟩
        rcases List.mem_map.mp h5' with ⟨s, hs, rfl⟩
        have hilt : i < kT := List.mem_range.mp hi
        have hslt : s < 3 := List.mem_range.mp hs
        let fi : Fin kT := ⟨i, hilt⟩
        rcases hInt_pSucc _ (hbodyP ⟨true, ⟨pSucc B, varVec B 0 ++ varVec B 1⟩⟩ (by simp) rfl) with
          ⟨t, ht1lt, hstEq⟩
        rcases hInt_pWHead fi _
          (hbodyP ⟨true, ⟨pWHead B i, varVec B 0 ++ varVec B 3⟩⟩ (by simp) rfl) with
          ⟨tw, htwle, hwhEq⟩
        rcases hInt_pNeq _ (hbodyP ⟨true, ⟨pNeq B, varVec B 2 ++ varVec B 3⟩⟩ (by simp) rfl) with
          ⟨p, hpos, hplt, hposlt, hpne, hneqEq⟩
        rcases hInt_pWTape fi s hslt _
          (hbodyP ⟨true, ⟨pWTape B kT i s, varVec B 0 ++ varVec B 2⟩⟩
            (by simp [tbl, compileTM]) rfl) with
          ⟨tw2, p2, hp2lt, hwtEq, hor⟩
        simp only [List.map_append] at hstEq hwhEq hneqEq hwtEq
        have hstSp := List.append_inj hstEq (by simp [varVec_def, natBits_length])
        have hwhSp := List.append_inj hwhEq (by simp [varVec_def, natBits_length])
        have hneqSp := List.append_inj hneqEq (by simp [varVec_def, natBits_length])
        have hwtSp := List.append_inj hwtEq (by simp [varVec_def, natBits_length])
        have htwltB : tw < 2 ^ B := by
          have := lt_of_le_of_lt (le_trans htwle htHalt_le) hTlt; omega
        rcases natBits_inj (by omega) htwltB (hstSp.1.symm.trans hwhSp.1) with rfl
        have htw2ltB : tw2 < 2 ^ B := by
          rcases hor with ⟨hle, _⟩ | rfl
          · have := lt_of_le_of_lt (le_trans hle htHalt_le) hTlt; omega
          · have := lt_of_le_of_lt htHalt_le hTlt; omega
        rcases natBits_inj (by omega) htw2ltB (hstSp.1.symm.trans hwtSp.1) with rfl
        rcases natBits_inj hplt hp2lt (hneqSp.1.symm.trans hwtSp.2) with rfl
        have hbnd := hheadInBounds t htwle fi
        have hbndNat : ((hcfg t).workTapePos fi + offset).toNat < 2 ^ B :=
          (Int.toNat_lt (by omega)).mpr (by exact_mod_cast hbnd.2)
        rcases natBits_inj hbndNat hposlt (hwhSp.2.symm.trans hneqSp.2) with rfl
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨t + 1, p, fi, s, hslt, hplt, ?_, ?_⟩))))))))
        · simp only [Atom.ground_def, List.map_append, hstSp.2, hneqSp.1, tbl, compileTM]; rfl
        · by_cases htH : t = t_halt
          · exact Or.inr (by omega)
          · have htltH : t < t_halt := by omega
            rcases hor with ⟨_, hsym⟩ | heq
            · refine Or.inl ⟨by omega, ?_⟩
              obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (htHalt_min t htltH)
              have hstepC : hcfg (t + 1) =
                  (tm.tr q (hcfg t).inputSymbol (hcfg t).workTapeSymbols).apply (hcfg t) := by
                dsimp only [hcfg]
                rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom,
                  MultiTapeTM.step_of_state hq]
              rw [hstepC]; simp only [Action.apply]
              cases ((tm.tr q (hcfg t).inputSymbol (hcfg t).workTapeSymbols).workTapes fi).1 with
              | none => exact hsym
              | some sym =>
                dsimp only
                rw [Function.update_of_ne (by omega : ((p : ℤ) - offset) ≠ (hcfg t).workTapePos fi)]
                exact hsym
            · omega
      · -- Accept rule
        rcases hInt_pState numStates 1 _
          (hbodyP ⟨true, ⟨pState B kT numStates 1, varVec B 0⟩⟩
            (by simp [mkAcceptRule_def, tbl, compileTM]) rfl) (by decide) with
          ⟨t, htle, hqEq, hout1, _⟩
        have hteq : t = t_halt := by
          by_contra hne
          have htlt : t < t_halt := by omega
          obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (htHalt_min t htlt)
          dsimp only [hcfg] at hqEq; rw [hq] at hqEq; dsimp only [hoptIdx] at hqEq
          have := (eS q).isLt; omega
        subst hteq
        have houtTrue : (hcfg t_halt).output = [true] := by
          cases ho : (hcfg t_halt).output with
          | nil => simp [ho, outStatus_eq1] at hout1
          | cons x xs =>
            cases xs with
            | nil => cases x <;> simp [ho, outStatus_eq2, outStatus_eq3] at hout1 ⊢
            | cons y ys => simp [ho, outStatus_eq3] at hout1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨by simp [mkAcceptRule_def, Atom.ground_def], houtTrue⟩))))))))
  -- Base facts in `M`.
  have hBaseInM : ∀ a ∈ mkTMInit B w, a ∈ M := fun a ha => by
    dsimp only [M]; rw [← OrderHom.map_lfp]; exact Or.inl ha
  have hBitM : ∀ b, b = 0 ∨ b = 1 → ⟨pTMBit, [b]⟩ ∈ M := fun b hb =>
    hBaseInM _ (by rcases hb with rfl | rfl <;> simp [mkTMInit_def])
  have hInSymM : ∀ p ≤ w.length + 1, ⟨pInSym B (inputSymAt w p), natBits B p⟩ ∈ M := fun p hp =>
    hBaseInM _ (by
      simp only [mkTMInit_def, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨p, by omega, rfl⟩))
  have hInNextM : ∀ p ≤ w.length + 1, ∀ d < 3,
      ⟨pInNext B d, natBits B p ++ natBits B (movePosNat w.length p d)⟩ ∈ M := fun p hp d hd =>
    hBaseInM _ (by
      simp only [mkTMInit_def, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inr ⟨p, by omega, d, hd, rfl⟩)
  -- `Succ` completeness in `M`.
  have hSuccM : ∀ x, x + 1 < 2 ^ B → ⟨pSucc B, natBits B x ++ natBits B (x + 1)⟩ ∈ M := by
    intro x hx
    have hbin := natBits_mem_bin B x
    have hval := bitsVal_natBits B x (by omega)
    obtain ⟨j, rest, hlen, heq, hnext⟩ :=
      exists_succ_pattern hbin (by rw [natBits_length, hval]; exact hx)
    rw [natBits_length] at hlen hnext; rw [hval] at hnext
    have hjlt : j < B := by omega
    have hruleMem : (let tailVars := (List.range (B - 1 - j)).map fun t => Term.var (j + 1 + t)
        let xVec := List.replicate j (Term.const 1) ++ Term.const 0 :: tailVars
        let yVec := List.replicate j (Term.const 0) ++ Term.const 1 :: tailVars
        DatalogRule.mk ⟨pSucc B, xVec ++ yVec⟩ (bitLits tailVars)) ∈ mkTMRules tbl B := by
      simp only [mkTMRules_def, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (List.mem_map.mpr ⟨j, List.mem_range.mpr hjlt, rfl⟩)))))
    let θ : ℕ → ℕ := fun v => if j + 1 ≤ v then rest.getD (v - (j + 1)) 0 else 0
    have hrestBin : ∀ b ∈ rest, b = 0 ∨ b = 1 := fun b hb => by
      have : b ∈ natBits B x := by rw [heq]; simp [hb]
      exact hbin b this
    have hθO : ∀ v, θ v ∈ O := fun v => by
      dsimp only [θ]; split_ifs
      · by_cases hlt : v - (j + 1) < rest.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact (hOiff _).mpr (hrestBin _ (List.getElem_mem hlt))
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          exact hO0
      · exact hO0
    have htailEq :
        ((List.range (B - 1 - j)).map fun t => Term.var (j + 1 + t)).map (Term.eval θ) = rest := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range, Term.eval_eq1, θ,
          Nat.le_add_right, ↓reduceIte,
          Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
          Option.getD_some]
    have hfire := mem_lfp_of_rule hruleMem (θ := θ) (fun v _ => hθO v) fun l hl => by
      rcases List.mem_map.mp hl with ⟨t, ht, rfl⟩
      rcases List.mem_map.mp ht with ⟨k, _, rfl⟩
      exact ⟨rfl, hBitM _ ((hOiff _).mp (hθO _))⟩
    simpa only [Atom.ground_def, List.map_append, List.map_replicate, List.map_cons, Term.eval_eq1,
      Term.eval_eq2,
      htailEq, ← heq, ← hnext] using hfire
  -- `Neq` completeness in `M`.
  have hNeqM : ∀ x y, x < 2 ^ B → y < 2 ^ B → x ≠ y →
      ⟨pNeq B, natBits B x ++ natBits B y⟩ ∈ M := by
    intro x y hx hy hne
    have hdiff : ∃ j < B, x.testBit j ≠ y.testBit j := by
      by_contra hall
      push Not at hall
      apply hne; apply natBits_inj hx hy; apply List.ext_getElem (by simp [natBits_length])
      intro j hj _; rw [natBits_length] at hj
      simp only [natBits_def, List.getElem_map, List.getElem_range, hall j hj]
    obtain ⟨j, hjlt, hbitNe⟩ := hdiff
    let θ : ℕ → ℕ := fun v =>
      if v < B then (if x.testBit v then 1 else 0)
      else if v < 2 * B then (if y.testBit (v - B) then 1 else 0)
      else 0
    have hθO : ∀ v, θ v ∈ O := fun v => by dsimp only [θ]; split_ifs <;> simp [O]
    have hfireDir : ∀ a b : ℕ, (a = (if x.testBit j then 1 else 0)) →
        (b = (if y.testBit j then 1 else 0)) →
        (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) →
        ⟨pNeq B, natBits B x ++ natBits B y⟩ ∈ M := by
      intro a b ha hb hab
      have hruleMem :
          (let xVec := (List.range B).map fun i => if i == j then Term.const a else Term.var i
           let yVec := (List.range B).map fun i =>
             if i == j then Term.const b else Term.var (B + i)
           let xVars := ((List.range B).filter fun i => i != j).map Term.var
           let yVars := ((List.range B).filter fun i => i != j).map fun i => Term.var (B + i)
           DatalogRule.mk ⟨pNeq B, xVec ++ yVec⟩ (bitLits (xVars ++ yVars))) ∈ mkTMRules tbl B := by
        simp only [mkTMRules_def, mkNeqRules_def, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false]
        refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hjlt, ?_⟩))))
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hfire := mem_lfp_of_rule hruleMem (θ := θ) (fun v _ => hθO v) fun l hl => by
        rcases List.mem_map.mp hl with ⟨t, ht, rfl⟩
        simp only [List.mem_append, List.mem_map] at ht
        rcases ht with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> exact ⟨rfl, hBitM _ ((hOiff _).mp (hθO _))⟩
      have hxEq : ((List.range B).map fun i => if i == j then Term.const a else Term.var i).map
          (Term.eval θ) = natBits B x := by
        apply List.ext_getElem (by simp [natBits_length]); intro i hi _
        simp only [List.getElem_map, List.getElem_range, natBits_def]
        rw [List.length_map, List.length_map, List.length_range] at hi
        by_cases hij : i = j
        · subst hij; simp [Term.eval_eq2, ha]
        · have hne' : (i == j) = false := beq_false_of_ne hij
          simp [hne', Term.eval_eq1, θ, hi]
      have hyEq : ((List.range B).map fun i =>
          if i == j then Term.const b else Term.var (B + i)).map (Term.eval θ) = natBits B y := by
        apply List.ext_getElem (by simp [natBits_length]); intro i hi _
        simp only [List.getElem_map, List.getElem_range, natBits_def]
        rw [List.length_map, List.length_map, List.length_range] at hi
        by_cases hij : i = j
        · subst hij; simp [Term.eval_eq2, hb]
        · have hne' : (i == j) = false := beq_false_of_ne hij
          have hnotlt : ¬(B + i < B) := by omega
          have hlt2 : B + i < 2 * B := by omega
          simp [hne', Term.eval_eq1, θ, hnotlt, hlt2]
      simpa only [Atom.ground_def, List.map_append, hxEq, hyEq] using hfire
    cases hbx : x.testBit j <;> cases hby : y.testBit j
    · exact absurd (hbx.trans hby.symm) hbitNe
    · exact hfireDir 0 1 (by simp [hbx]) (by simp [hby]) (Or.inl ⟨rfl, rfl⟩)
    · exact hfireDir 1 0 (by simp [hbx]) (by simp [hby]) (Or.inr ⟨rfl, rfl⟩)
    · exact absurd (hbx.trans hby.symm) hbitNe
  -- Completeness: by induction on `t ≤ t_halt`, all facts for `hcfg t` are in `M`.
  have hComplete : ∀ t ≤ t_halt,
      ⟨pState B kT (hoptIdx (hcfg t).state) (outStatus (hcfg t).output), natBits B t⟩ ∈ M ∧
      ⟨pInHead B, natBits B t ++ natBits B (hcfg t).inputPos.val⟩ ∈ M ∧
      (∀ i : Fin kT,
        ⟨pWHead B i.val, natBits B t ++ natBits B ((hcfg t).workTapePos i + offset).toNat⟩ ∈ M) ∧
      (∀ i : Fin kT, ∀ p : ℕ, p < 2 ^ B →
        ⟨pWTape B kT i.val (optBoolIdx ((hcfg t).workTapes i ((p : ℤ) - offset))),
          natBits B t ++ natBits B p⟩ ∈ M) := by
    intro t
    induction t with
    | zero =>
      intro _; refine ⟨?_, ?_, ?_, ?_⟩
      · have hrm : DatalogRule.mk ⟨pState B kT tbl.q0 0, List.replicate B (Term.const 0)⟩ [] ∈
            mkTMRules tbl B := by
          simp [mkTMRules_def, mkInitRules_def, tbl, compileTM]
        have hfire := @mem_lfp_of_rule _ _ base _ hrm (fun _ => 0) (fun _ _ => hO0) (by simp)
        have hq0 : tbl.q0 = (eS tm.q₀).val := rfl
        simpa [Atom.ground_def, List.map_replicate, Term.eval_eq1, Term.eval_eq2, natBits_zero,
          hcfg,
          MultiTapeTM.runFrom, MultiTapeNTM.initCfg, hoptIdx, outStatus_eq1, outStatus_eq2,
            outStatus_eq3, hq0] using hfire
      · have hrm : DatalogRule.mk ⟨pInHead B, List.replicate B (Term.const 0) ++
            (Term.const 1 :: List.replicate (B - 1) (Term.const 0))⟩
            [] ∈ mkTMRules tbl B := by
          simp [mkTMRules_def, mkInitRules_def]
        have hfire := @mem_lfp_of_rule _ _ base _ hrm (fun _ => 0) (fun _ _ => hO0) (by simp)
        have h1 : (1 : Fin (w.length + 2)).val = 1 := by
          simp [Nat.mod_eq_of_lt (by omega : 1 < w.length + 2)]
        simpa [Atom.ground_def, List.map_append, List.map_replicate, List.map_cons, Term.eval_eq1,
          Term.eval_eq2,
          natBits_zero, natBits_one (by omega : 1 ≤ B), hcfg, MultiTapeTM.runFrom,
          MultiTapeNTM.initCfg, h1] using hfire
      · intro i
        have hrm : DatalogRule.mk ⟨pWHead B i.val,
            List.replicate B (Term.const 0) ++
              (List.replicate (B - 1) (Term.const 0) ++ [Term.const 1])⟩ [] ∈ mkTMRules tbl B := by
          simp only [mkTMRules_def, mkInitRules_def, List.mem_append, List.mem_cons, List.mem_map,
            List.mem_range]
          exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨i.val, i.isLt, rfl⟩))))))
        have hfire := @mem_lfp_of_rule _ _ base _ hrm (fun _ => 0) (fun _ _ => hO0) (by simp)
        have hnb : natBits B offset = List.replicate (B - 1) 0 ++ [1] :=
          natBits_two_pow_pred (by omega)
        simpa [Atom.ground_def, List.map_append, List.map_replicate, List.map_singleton,
          Term.eval_eq1, Term.eval_eq2,
          natBits_zero, hnb, hcfg, MultiTapeTM.runFrom, MultiTapeNTM.initCfg] using hfire
      · intro i p hplt
        have hrm : DatalogRule.mk ⟨pWTape B kT i.val 0,
            List.replicate B (Term.const 0) ++ varVec B 0⟩ (bitLits (varVec B 0)) ∈
            mkTMRules tbl B := by
          simp only [mkTMRules_def, mkInitRules_def, List.mem_append, List.mem_cons, List.mem_map,
            List.mem_range]
          exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨i.val, i.isLt, rfl⟩))))))
        let θ : ℕ → ℕ := fun v => if v < B then (if p.testBit v then 1 else 0) else 0
        have hθO : ∀ v, θ v ∈ O := fun v => by dsimp only [θ]; split_ifs <;> simp [O]
        have hfire := mem_lfp_of_rule hrm (θ := θ) (fun v _ => hθO v) fun l hl => by
          rcases List.mem_map.mp hl with ⟨t, ht, rfl⟩
          rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
          exact ⟨rfl, hBitM _ ((hOiff _).mp (hθO _))⟩
        have hpEq : (varVec B 0).map (Term.eval θ) = natBits B p := by
          apply List.ext_getElem (by simp [varVec_def, natBits_length]); intro j hj _
          simp only [List.length_map, varVec_def, List.length_range] at hj
          simp [varVec_def, natBits_def, Term.eval_eq1, θ, hj]
        simpa [Atom.ground_def, List.map_append, List.map_replicate, Term.eval_eq1, Term.eval_eq2,
          natBits_zero, hpEq,
          hcfg, MultiTapeTM.runFrom, MultiTapeNTM.initCfg, optBoolIdx_eq1, optBoolIdx_eq2,
            optBoolIdx_eq3] using hfire
    | succ t ih =>
      intro hsuccLe
      have htltH : t < t_halt := by omega
      obtain ⟨ihSt, ihIn, ihWH, ihWT⟩ := ih (by omega)
      obtain ⟨qS, hqS⟩ := Option.ne_none_iff_exists'.mp (htHalt_min t htltH)
      let q : Fin numStates := eS qS
      let out : ℕ := outStatus (hcfg t).output
      let inSym : ℕ := optBoolIdx (hcfg t).inputSymbol
      let wReads : List ℕ :=
        (List.finRange kT).map fun i => optBoolIdx ((hcfg t).workTapeSymbols i)
      let act := tm.tr qS (hcfg t).inputSymbol (hcfg t).workTapeSymbols
      have hstepCfg : hcfg (t + 1) = act.apply (hcfg t) := by
        dsimp only [hcfg]
        rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom,
          MultiTapeTM.step_of_state hqS]
      have hwReadsMem : wReads ∈ allWorkReads kT :=
        (mem_allWorkReads_iff kT wReads).mpr ⟨by simp [wReads], fun x hx => by
          rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact optBoolIdx_lt_three _⟩
      have hreadFnEq' : ∀ i : Fin kT,
          tmIdxToOptBool (wReads.getD i.val 0) = (hcfg t).workTapeSymbols i := fun i => by
        simp only [wReads, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem
            (by simp only [List.length_finRange]; exact i.isLt : i.val < (List.finRange kT).length),
          Option.map_some, Option.getD_some, List.getElem_finRange, tmIdxToOptBool_optBoolIdx]
        rfl
      have hreadFnEq : (fun i : Fin kT => tmIdxToOptBool (wReads.getD i.val 0)) =
          (hcfg t).workTapeSymbols := funext hreadFnEq'
      have houtLt : out < 3 := by dsimp only [out]; rw [outStatus_unfold]; split <;> decide
      have hinSymLt : inSym < 3 := optBoolIdx_lt_three _
      let row : TMTransRow :=
        { q := q.val
          out := out
          inSym := inSym
          wReads := wReads
          nextQ := hoptIdx act.state
          nextOut := stepOutStatus out act.output
          inMove := signIdx act.inputTape
          wWrites := (List.finRange kT).map fun i =>
            optBoolIdx ((act.workTapes i).1.getD ((hcfg t).workTapeSymbols i))
          wMoves := (List.finRange kT).map fun i => signIdx (act.workTapes i).2 }
      have hrowMem : row ∈ tbl.rows := by
        simp only [tbl, compileTM, List.mem_flatMap, List.mem_map, List.mem_range,
          List.mem_finRange, true_and]
        refine ⟨q, out, houtLt, inSym, hinSymLt, wReads, hwReadsMem, ?_⟩
        have hqEq : eS.symm q = qS := eS.symm_apply_apply qS
        have hinEq : tmIdxToOptBool inSym = (hcfg t).inputSymbol := tmIdxToOptBool_optBoolIdx _
        simp only [row, hqEq, hinEq, hreadFnEq', hoptIdx, act]
      let blockVal (bl : ℕ) : ℕ :=
        if bl = 0 then t
        else if bl = 1 then t + 1
        else if bl = 2 then (hcfg t).inputPos.val
        else if bl = 3 then (hcfg (t + 1)).inputPos.val
        else
          let idx := (bl - 4) / 2
          if h : idx < kT then
            let fi : Fin kT := ⟨idx, h⟩
            if (bl - 4) % 2 = 0 then ((hcfg t).workTapePos fi + offset).toNat
            else ((hcfg (t + 1)).workTapePos fi + offset).toNat
          else 0
      let θ : ℕ → ℕ := fun v => if (blockVal (v / B)).testBit (v % B) then 1 else 0
      have hθO : ∀ v, θ v ∈ O := fun v => by dsimp only [θ]; split_ifs <;> simp [O]
      have hBpos : 0 < B := by omega
      have hvarVecEq : ∀ bl, (varVec B bl).map (Term.eval θ) = natBits B (blockVal bl) := by
        intro bl; apply List.ext_getElem (by simp [varVec_def, natBits_length])
        intro j hj _
        simp only [List.length_map, varVec_def, List.length_range] at hj
        simp only [varVec_def, natBits_def, List.getElem_map, List.getElem_range, Term.eval_eq1, θ]
        have hdiv : (bl * B + j) / B = bl := by
          rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hj, Nat.add_zero]
        have hmod : (bl * B + j) % B = j := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        rw [hdiv, hmod]
      have hbv0 : blockVal 0 = t := rfl; have hbv1 : blockVal 1 = t + 1 := rfl
      have hbv2 : blockVal 2 = (hcfg t).inputPos.val := rfl
      have hbv3 : blockVal 3 = (hcfg (t + 1)).inputPos.val := rfl
      have hbvH : ∀ i : Fin kT, blockVal (4 + 2 * i.val) =
          ((hcfg t).workTapePos i + offset).toNat := fun i => by
        dsimp only [blockVal]
        have ⟨h1, h2, h3, h4, hd, hm⟩ :
            4 + 2 * i.val ≠ 0 ∧ 4 + 2 * i.val ≠ 1 ∧ 4 + 2 * i.val ≠ 2 ∧ 4 + 2 * i.val ≠ 3 ∧
              (4 + 2 * i.val - 4) / 2 = i.val ∧ (4 + 2 * i.val - 4) % 2 = 0 := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte, hd, i.isLt, ↓reduceDIte, hm, Fin.eta]
      have hbvH' : ∀ i : Fin kT, blockVal (4 + 2 * i.val + 1) =
          ((hcfg (t + 1)).workTapePos i + offset).toNat := fun i => by
        dsimp only [blockVal]
        have ⟨h1, h2, h3, h4, hd, hm⟩ :
            4 + 2 * i.val + 1 ≠ 0 ∧ 4 + 2 * i.val + 1 ≠ 1 ∧ 4 + 2 * i.val + 1 ≠ 2 ∧
              4 + 2 * i.val + 1 ≠ 3 ∧ (4 + 2 * i.val + 1 - 4) / 2 = i.val ∧
              (4 + 2 * i.val + 1 - 4) % 2 ≠ 0 := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte, hd, i.isLt, ↓reduceDIte, hm, Fin.eta]
      have hbodySat : ∀ l ∈ mkRowBody kT B row,
          l.pos = true ∧ l.atom.ground θ ∈ M := by
        intro l hl
        simp only [mkRowBody_def, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_flatMap, List.mem_range] at hl
        rcases hl with (rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, hwi⟩
        · refine ⟨rfl, ?_⟩
          simp only [Atom.ground_def, List.map_append, hvarVecEq, hbv0, hbv1]
          exact hSuccM t (by have := lt_of_le_of_lt (le_trans hsuccLe htHalt_le) hTlt; omega)
        · refine ⟨rfl, ?_⟩
          simp only [Atom.ground_def, hvarVecEq, hbv0, row]
          have hqS' : (hcfg t).state = some qS := hqS
          simpa only [hqS', hoptIdx, q, out] using ihSt
        · refine ⟨rfl, ?_⟩
          simp only [Atom.ground_def, List.map_append, hvarVecEq, hbv0, hbv2]; exact ihIn
        · refine ⟨rfl, ?_⟩
          simp only [Atom.ground_def, hvarVecEq, hbv2, row, inSym, optBoolIdx_inputSymbol]
          exact hInSymM _ (by have := (hcfg t).inputPos.isLt; omega)
        · refine ⟨rfl, ?_⟩
          simp only [Atom.ground_def, List.map_append, hvarVecEq, hbv2, hbv3, row, hstepCfg,
            Action.apply_inputPos, val_moveInputPos_eq_movePosNat]
          exact hInNextM _ (by have := (hcfg t).inputPos.isLt; omega) _
            (by cases act.inputTape <;> decide)
        · let fi : Fin kT := ⟨i, hi⟩
          have hmvEq : row.wMoves.getD i 1 = signIdx (act.workTapes fi).2 := by
            simp only [row, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem
                (by simp only [List.length_finRange]; exact hi : i < (List.finRange kT).length),
              Option.map_some, Option.getD_some, List.getElem_finRange]; rfl
          have hrEq : row.wReads.getD i 0 = optBoolIdx ((hcfg t).workTapeSymbols fi) := by
            simp only [row, wReads, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem
                (by simp only [List.length_finRange]; exact hi : i < (List.finRange kT).length),
              Option.map_some, Option.getD_some, List.getElem_finRange]; rfl
          have hbvHi : blockVal (4 + 2 * i) = ((hcfg t).workTapePos fi + offset).toNat :=
            hbvH fi
          have hbvH'i : blockVal (4 + 2 * i + 1) =
              ((hcfg (t + 1)).workTapePos fi + offset).toNat := hbvH' fi
          have hcommon : ∀ l' ∈ [Literal.mk true ⟨pWHead B i, varVec B 0 ++ varVec B (4 + 2 * i)⟩,
              ⟨true, ⟨pWTape B kT i (row.wReads.getD i 0), varVec B 0 ++ varVec B (4 + 2 * i)⟩⟩],
              l'.pos = true ∧ l'.atom.ground θ ∈ M := by
            intro l' hl'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
            rcases hl' with rfl | rfl
            · refine ⟨rfl, ?_⟩
              simp only [Atom.ground_def, List.map_append, hvarVecEq, hbv0, hbvHi]; exact ihWH fi
            · refine ⟨rfl, ?_⟩
              have hbnd := hheadInBounds t (by omega) fi
              have hbndNat : ((hcfg t).workTapePos fi + offset).toNat < 2 ^ B :=
                (Int.toNat_lt (by omega)).mpr (by exact_mod_cast hbnd.2)
              have hsub : (((hcfg t).workTapePos fi + (offset : ℤ)).toNat : ℤ) - offset =
                  (hcfg t).workTapePos fi := by omega
              simp only [Atom.ground_def, List.map_append, hvarVecEq, hbv0, hbvHi, hrEq]
              simpa only [hsub, Cfg.workTapeSymbols] using
                ihWT fi ((hcfg t).workTapePos fi + offset).toNat hbndNat
          split_ifs at hwi with h2 h0
          · rw [List.mem_append, List.mem_singleton] at hwi
            rcases hwi with hc | rfl
            · exact hcommon l hc
            · refine ⟨rfl, ?_⟩
              simp only [Atom.ground_def, List.map_append, hvarVecEq, hbvHi, hbvH'i]
              have hmvP : (act.workTapes fi).2 = .pos := by
                rw [hmvEq] at h2
                cases h : (act.workTapes fi).2 with
                | neg => rw [h, signIdx_eq1] at h2; simp at h2
                | zero => rw [h, signIdx_eq2] at h2; simp at h2
                | pos => rfl
              have hbnd := hheadInBounds t (by omega) fi
              have hbnd' := hheadInBounds (t + 1) hsuccLe fi
              have heq1 : ((hcfg (t + 1)).workTapePos fi + offset).toNat =
                  ((hcfg t).workTapePos fi + offset).toNat + 1 := by
                have : (hcfg (t + 1)).workTapePos fi = (hcfg t).workTapePos fi + 1 := by
                  rw [hstepCfg]; simp [Action.apply, hmvP]
                omega
              have hlt' : ((hcfg t).workTapePos fi + offset).toNat + 1 < 2 ^ B := by
                rw [← heq1]; exact (Int.toNat_lt (by omega)).mpr (by exact_mod_cast hbnd'.2)
              rw [heq1]; exact hSuccM _ hlt'
          · rw [List.mem_append, List.mem_singleton] at hwi
            rcases hwi with hc | rfl
            · exact hcommon l hc
            · refine ⟨rfl, ?_⟩
              simp only [Atom.ground_def, List.map_append, hvarVecEq, hbvHi, hbvH'i]
              have hmvN : (act.workTapes fi).2 = .neg := by
                rw [hmvEq] at h0
                cases h : (act.workTapes fi).2 with
                | neg => rfl
                | zero => rw [h, signIdx_eq2] at h0; simp at h0
                | pos => rw [h, signIdx_eq3] at h0; simp at h0
              have hbnd := hheadInBounds t (by omega) fi
              have hbnd' := hheadInBounds (t + 1) hsuccLe fi
              have heq1 : ((hcfg t).workTapePos fi + offset).toNat =
                  ((hcfg (t + 1)).workTapePos fi + offset).toNat + 1 := by
                have : (hcfg (t + 1)).workTapePos fi = (hcfg t).workTapePos fi + -1 := by
                  rw [hstepCfg]; simp [Action.apply, hmvN]
                omega
              have hlt' : ((hcfg (t + 1)).workTapePos fi + offset).toNat + 1 < 2 ^ B := by
                rw [← heq1]; exact (Int.toNat_lt (by omega)).mpr (by exact_mod_cast hbnd.2)
              rw [heq1]; exact hSuccM _ hlt'
          · exact hcommon l hwi
      have hfireRow : ∀ r ∈ mkRowRules kT B row, r.head.ground θ ∈ M := fun r hr => by
        have hrm : r ∈ mkTMRules tbl B := by
          simp only [mkTMRules_def, List.mem_append]
          exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨row, hrowMem, hr⟩)))
        have hbe : r.body = mkRowBody kT B row := by
          simp only [mkRowRules_def, List.mem_cons, List.mem_append, List.mem_map,
            List.mem_range] at hr
          rcases hr with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
        exact mem_lfp_of_rule hrm (fun v _ => hθO v) (fun l hl => hbodySat l (hbe ▸ hl))
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := hfireRow
            ⟨⟨pState B kT row.nextQ row.nextOut, varVec B 1⟩, mkRowBody kT B row⟩
            (by simp [mkRowRules_def])
        simpa [Atom.ground_def, hvarVecEq, hbv1, row, hstepCfg, outStatus_append, out] using h
      · have h := hfireRow
            ⟨⟨pInHead B, varVec B 1 ++ varVec B 3⟩, mkRowBody kT B row⟩
            (by simp [mkRowRules_def])
        simpa [Atom.ground_def, List.map_append, hvarVecEq, hbv1, hbv3] using h
      · intro i
        have h := hfireRow _ (by
          simp only [mkRowRules_def, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr (Or.inr (Or.inl ⟨i.val, i.isLt, rfl⟩)))
        have hmvEq : row.wMoves.getD i.val 1 = signIdx (act.workTapes i).2 := by
          simp only [row, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem
              (by rw [List.length_finRange]; exact i.isLt : i.val < (List.finRange kT).length),
            Option.map_some, Option.getD_some, List.getElem_finRange]
          rfl
        simp only [Atom.ground_def, List.map_append, hvarVecEq, hbv1, hmvEq] at h
        cases hmv : (act.workTapes i).2 with
        | zero =>
          simp only [hmv, signIdx_eq2, beq_self_eq_true, ↓reduceIte, hvarVecEq, hbvH i] at h
          have heq : (hcfg (t + 1)).workTapePos i = (hcfg t).workTapePos i := by
            rw [hstepCfg]; simp [Action.apply, hmv]
          simpa [heq] using h
        | pos =>
          rw [hmv, signIdx_eq3] at h; simpa [hvarVecEq, hbvH' i] using h
        | neg =>
          rw [hmv, signIdx_eq1] at h; simpa [hvarVecEq, hbvH' i] using h
      · intro i p hplt
        have hbnd := hheadInBounds t (by omega) i
        by_cases hpHead : p = ((hcfg t).workTapePos i + offset).toNat
        · subst hpHead
          have h := hfireRow _ (by
            simp only [mkRowRules_def, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
            exact Or.inr (Or.inr (Or.inr ⟨i.val, i.isLt, rfl⟩)))
          have hwrEq : row.wWrites.getD i.val 0 =
              optBoolIdx ((act.workTapes i).1.getD ((hcfg t).workTapeSymbols i)) := by
            simp only [row, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem
                (by rw [List.length_finRange]; exact i.isLt : i.val < (List.finRange kT).length),
              Option.map_some, Option.getD_some, List.getElem_finRange]
            rfl
          have hsub : (((hcfg t).workTapePos i + (offset : ℤ)).toNat : ℤ) - offset =
              (hcfg t).workTapePos i := by omega
          have hsymEq : (hcfg (t + 1)).workTapes i ((hcfg t).workTapePos i) =
              (act.workTapes i).1.getD ((hcfg t).workTapeSymbols i) := by
            rw [hstepCfg]; simp only [Action.apply]
            cases (act.workTapes i).1 <;> simp [Cfg.workTapeSymbols]
          simpa only [Atom.ground_def, List.map_append, hvarVecEq, hbv1, hbvH i, hwrEq, hsub,
            hsymEq]
            using h
        · let s := optBoolIdx ((hcfg t).workTapes i ((p : ℤ) - offset))
          have hslt : s < 3 := optBoolIdx_lt_three _
          have hsymEq : (hcfg (t + 1)).workTapes i ((p : ℤ) - offset) =
              (hcfg t).workTapes i ((p : ℤ) - offset) := by
            rw [hstepCfg]; simp only [Action.apply]
            cases (act.workTapes i).1 with
            | none => rfl
            | some sym => exact Function.update_of_ne (by omega) _ _
          have hrm : DatalogRule.mk ⟨pWTape B kT i.val s, varVec B 1 ++ varVec B 2⟩
              [ ⟨true, ⟨pSucc B, varVec B 0 ++ varVec B 1⟩⟩,
                ⟨true, ⟨pWHead B i.val, varVec B 0 ++ varVec B 3⟩⟩,
                ⟨true, ⟨pNeq B, varVec B 2 ++ varVec B 3⟩⟩,
                ⟨true, ⟨pWTape B kT i.val s, varVec B 0 ++ varVec B 2⟩⟩ ] ∈ mkTMRules tbl B := by
            simp only [mkTMRules_def, mkInertiaRules_def, List.mem_append, List.mem_flatMap,
              List.mem_map,
              List.mem_range]
            exact Or.inl (Or.inr ⟨i.val, i.isLt, s, hslt, rfl⟩)
          let bIn (bl : ℕ) : ℕ :=
            if bl = 0 then t else if bl = 1 then t + 1 else if bl = 2 then p
            else ((hcfg t).workTapePos i + offset).toNat
          have hbIn0 : bIn 0 = t := rfl; have hbIn1 : bIn 1 = t + 1 := rfl
          have hbIn2 : bIn 2 = p := rfl
          have hbIn3 : bIn 3 = ((hcfg t).workTapePos i + offset).toNat := rfl
          let θi : ℕ → ℕ := fun v => if (bIn (v / B)).testBit (v % B) then 1 else 0
          have hθiO : ∀ v, θi v ∈ O := fun v => by dsimp only [θi]; split_ifs <;> simp [O]
          have hvEq : ∀ bl, (varVec B bl).map (Term.eval θi) = natBits B (bIn bl) := fun bl => by
            apply List.ext_getElem (by simp [varVec_def, natBits_length])
            intro j hj _
            simp only [List.length_map, varVec_def, List.length_range] at hj
            simp only [varVec_def, natBits_def, List.getElem_map, List.getElem_range, Term.eval_eq1,
              θi]
            have hdiv : (bl * B + j) / B = bl := by
              rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hj, Nat.add_zero]
            have hmod : (bl * B + j) % B = j := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
            rw [hdiv, hmod]
          have hbndNat : ((hcfg t).workTapePos i + offset).toNat < 2 ^ B :=
            (Int.toNat_lt (by omega)).mpr (by exact_mod_cast hbnd.2)
          have hfire := mem_lfp_of_rule hrm (θ := θi) (fun v _ => hθiO v) fun l hl => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl | rfl
            · refine ⟨rfl, ?_⟩
              simp only [Atom.ground_def, List.map_append, hvEq, hbIn0, hbIn1]
              exact hSuccM t (by have := lt_of_le_of_lt (le_trans hsuccLe htHalt_le) hTlt; omega)
            · refine ⟨rfl, ?_⟩
              simp only [Atom.ground_def, List.map_append, hvEq, hbIn0, hbIn3]; exact ihWH i
            · refine ⟨rfl, ?_⟩
              simp only [Atom.ground_def, List.map_append, hvEq, hbIn2, hbIn3]
              exact hNeqM p _ hplt hbndNat hpHead
            · refine ⟨rfl, ?_⟩
              simp only [Atom.ground_def, List.map_append, hvEq, hbIn0, hbIn2]; exact ihWT i p hplt
          simpa only [Atom.ground_def, List.map_append, hvEq, hbIn1, hbIn2, hsymEq, s] using hfire
  constructor
  · intro hacc
    have hI := hSound hacc
    rcases hI with (h | h) | ⟨p, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h, _⟩ | ⟨_, hout⟩
    · exfalso; have hid := pred_id_eq h; simp only [pAccept_def, pTMBit_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pAccept_def, pTMBit_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pAccept_def, pInSym_def] at hid
      have := hinSymLt3 p; omega
    · exfalso; have hid := pred_id_eq h; simp only [pAccept_def, pInNext_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pAccept_def, pSucc_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pAccept_def, pNeq_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pAccept_def, pState_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pAccept_def, pInHead_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pAccept_def, pWHead_def] at hid; omega
    · exfalso; have hid := pred_id_eq h; simp only [pAccept_def, pWTape_def] at hid; omega
    · exact houtEq.symm.trans hout
  · intro hout
    have houtH : (hcfg t_halt).output = [true] := houtEq.trans hout
    have hstH := (hComplete t_halt le_rfl).1
    have htHalt' : (hcfg t_halt).state = none := htHalt
    rw [htHalt', houtH] at hstH; dsimp only [hoptIdx, outStatus_eq1, outStatus_eq2] at hstH
    have hrm : mkAcceptRule tbl B ∈ mkTMRules tbl B := by simp [mkTMRules_def]
    let θ : ℕ → ℕ := fun v => if t_halt.testBit v then 1 else 0
    have hθO : ∀ v, θ v ∈ O := fun v => by dsimp only [θ]; split_ifs <;> simp [O]
    have hv0 : (varVec B 0).map (Term.eval θ) = natBits B t_halt := by
      apply List.ext_getElem (by simp [varVec_def, natBits_length])
      intro j hj _
      simp [varVec_def, natBits_def, Term.eval_eq1, θ]
    have hfire := mem_lfp_of_rule hrm (θ := θ) (fun v _ => hθO v) fun l hl => by
      simp only [mkAcceptRule_def, List.mem_singleton] at hl; subst hl
      refine ⟨rfl, ?_⟩
      simp only [Atom.ground_def, hv0]; exact hstH
    simpa [mkAcceptRule_def, Atom.ground_def] using hfire

/-! ### Theorem 3: ExpTime-Completeness of Polynomial-Step and 1-Step PDDL Planning -/

/-- **Theorem 3 (Hardness)** (`no-compilation.tex:15`):
For every step-bound function `p : ℕ → ℕ`, the `p`-step PDDL planning problem is `EXP`-hard under
polynomial-time many-one reductions. -/
theorem polyStepPDDL_hard_EXP (p : ℕ → ℕ) :
    PolyTimeHard @EXP encPDDLTask (polyStepPDDLPlan p) := by
  intro α encA A hA
  obtain ⟨kExp, hk⟩ := mem_EXP_iff.mp hA
  obtain ⟨c₁, c₂, s, kT, State, hFin, tm, hdec⟩ := hk
  have : Finite State := hFin
  obtain ⟨numStates, ⟨eS⟩⟩ := Finite.exists_equiv_fin State
  let tbl := compileTM tm eS
  let C : ℕ := c₁ + c₂ + 6
  let f : α → PDDLTask := fun a =>
    let w := encA a
    mkTMPDDLTask tbl (w.length ^ kExp + w.length + C) w
  refine ⟨f, ?_, ?_⟩
  · have henc : ComputableInPolyTime (fun a : α => encA a) encA encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact ((poly_mkTMPDDLTask tbl kExp C).comp henc).of_enc_eq fun _ => rfl
  · intro a
    set w := encA a
    set B := w.length ^ kExp + w.length + C
    have hwf : (f a).WellFormed :=
      mkTMPDDLTask_wellFormed tbl B w (compileTM_rows_ok tm eS).1 (compileTM_rows_ok tm eS).2
    have hcomp := hdec a
    set T_bound := c₁ * 2 ^ w.length ^ kExp + c₂
    have hhaltT : (tm.runFrom (tm.initCfg w) T_bound).Halted :=
      hcomp.2.1 (MultiTapeNTM.ComputationPath.ofDeterministic tm w T_bound) le_rfl
    have houtT : (tm.runFrom (tm.initCfg w) T_bound).output =
        [MultiTapeTM.indicator A a] := by
      obtain ⟨u, hu, hou⟩ := hcomp.1
      have heq : tm.runFrom (tm.initCfg w) u = tm.runFrom (tm.initCfg w) T_bound := by
        rcases le_total u T_bound with hle | hle
        · exact (MultiTapeTM.runFrom_eq_of_halt tm _ hle hu).symm
        · exact MultiTapeTM.runFrom_eq_of_halt tm _ hle hhaltT
      rw [← heq, hou]; rfl
    have hTlt : T_bound < 2 ^ (B - 2) := by
      have h1 : c₁ ≤ 2 ^ c₁ := Nat.lt_two_pow_self.le
      have h2 : c₁ * 2 ^ w.length ^ kExp ≤ 2 ^ (c₁ + w.length ^ kExp) := by
        rw [pow_add]; exact Nat.mul_le_mul_right _ h1
      have h3 : c₂ ≤ 2 ^ c₂ := Nat.lt_two_pow_self.le
      have h4 : 2 ^ (c₁ + w.length ^ kExp) + 2 ^ c₂ ≤
          2 ^ (w.length ^ kExp + c₁ + c₂ + 1) := by
        have ha : 2 ^ (c₁ + w.length ^ kExp) ≤ 2 ^ (w.length ^ kExp + c₁ + c₂) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have hb : 2 ^ c₂ ≤ 2 ^ (w.length ^ kExp + c₁ + c₂) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ]; omega
      have hltB : w.length ^ kExp + c₁ + c₂ + 1 < B - 2 := by dsimp only [B, C]; omega
      have := Nat.pow_lt_pow_right (a := 2) (by norm_num) hltB
      omega
    have hnlt : w.length + 1 < 2 ^ B := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by norm_num) (by dsimp only [B, C]; omega))
    have hB2 : 2 ≤ B := by dsimp only [B, C]; omega
    have hiff := mkTMPDDLTask_plan_iff tm eS w B T_bound hB2 hTlt hnlt hhaltT
    have hplan0 : (f a ∈ polyStepPDDLPlan p) ↔ (f a).IsPlan [] := by
      dsimp only [polyStepPDDLPlan_def]; simp only [Set.mem_ofPred_eq, hwf, true_and]
      refine ⟨fun ⟨π, hπ, _⟩ => ?_, fun h0 => ⟨[], h0, Nat.zero_le _⟩⟩
      cases π with
      | nil => exact hπ
      | cons g _ =>
        rcases hπ with ⟨_, ⟨happG, _⟩, _⟩; simp [PDDLTask.Applicable_def, f,
          mkTMPDDLTask_def] at happG
    rw [hplan0, hiff, houtT]; simp only [List.cons.injEq, and_true, MultiTapeTM.indicator]
    by_cases haA : a ∈ A <;> simp [haA]

/-- **Theorem 3** (`no-compilation.tex:15`):
For every polynomial-time computable unary step bound `p : ℕ → ℕ`, the polynomial-step PDDL
planning problem `polyStepPDDLPlan p` is `EXP`-complete. -/
theorem polyStepPDDL_exptime_complete (p : ℕ → ℕ)
    (hpComp : ComputableInPolyTime p encUnary encUnary) :
    PolyTimeComplete @EXP encPDDLTask (polyStepPDDLPlan p) :=
  ⟨polyStepPDDL_mem_EXP hpComp, polyStepPDDL_hard_EXP p⟩

/-- **Theorem 3 (1-Step Specialization)** (`no-compilation.tex:15`):
The 1-step PDDL planning problem `oneStepPDDLPlan` is `EXP`-complete. -/
theorem oneStepPDDL_exptime_complete :
    PolyTimeComplete @EXP encPDDLTask oneStepPDDLPlan :=
  ⟨constStepPDDL_mem_EXP 1, polyStepPDDL_hard_EXP (fun _ => 1)⟩

end Papers.arxiv_2203_09361
