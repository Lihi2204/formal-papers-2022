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

public import Papers.arxiv_2203_09361.DLATMModelDef
import Mathlib.Tactic.Linarith

/-!
# Shared Faithful ATM Model Satisfaction Proof (`atmModel_satisfies_atmDLGCIs`)

This module proves that any interpretation `I` satisfying `ATMModelSpec` satisfies all 9 GCI blocks
of `atmDLGCIs (compileATM atm eS) w.length B mod`. Used by both `SH.lean` and `ALCI.lean` for
**Theorem 6**.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM

private theorem cId_mod64 (t i : ℕ) (ht : t < 64) : cId t i % 64 = t := by
  dsimp only [cId_def]; omega

private theorem cId_div64 (t i : ℕ) (ht : t < 64) : cId t i / 64 = i := by
  dsimp only [cId_def]; omega

private theorem div_mul_add_eq {a b c : ℕ} (hb : 0 < b) (hc : c < b) :
    (a * b + c) / b = a ∧ (a * b + c) % b = c := by
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hc, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

private theorem div_three_mul_add_eq {a c : ℕ} (hc : c < 3) :
    (3 * a + c) / 3 = a ∧ (3 * a + c) % 3 = c := by omega

private theorem pos_bound_atm {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) {B S : ℕ} (hB : 2 ≤ B)
    (hS : atm.toPTM.toNTM.RunsInSpace w S) (hSB : S + 2 ≤ 2 ^ (B - 1))
    (coins : List Bool) (i : Fin kT) :
    0 < ((atmCfgOf atm w coins).workTapePos i + ((2 ^ (B - 1) : ℕ) : ℤ)).toNat ∧
    ((atmCfgOf atm w coins).workTapePos i + ((2 ^ (B - 1) : ℕ) : ℤ)).toNat + 1 < 2 ^ B ∧
    ((((atmCfgOf atm w coins).workTapePos i + ((2 ^ (B - 1) : ℕ) : ℤ)).toNat : ℤ) -
      ((2 ^ (B - 1) : ℕ) : ℤ)) = (atmCfgOf atm w coins).workTapePos i := by
  have h2B : 2 ^ B = 2 * 2 ^ (B - 1) := by
    have : B = (B - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have habs : ((atmCfgOf atm w coins).workTapePos i).natAbs ≤ S :=
    (space_bound_stepCoins atm hS coins i).1
  have h2BZ : (2 ^ B : ℤ) = 2 * ((2 ^ (B - 1) : ℕ) : ℤ) := by exact_mod_cast h2B
  have hSBZ : (S : ℤ) + 2 ≤ ((2 ^ (B - 1) : ℕ) : ℤ) := by exact_mod_cast hSB
  have hlo : -(S : ℤ) ≤ (atmCfgOf atm w coins).workTapePos i := by omega
  have hhi : (atmCfgOf atm w coins).workTapePos i ≤ (S : ℤ) := by omega
  omega
private theorem cloning_not_exec {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) {k : ATMCfgKey} {b : Bool}
    (hex : atmExecBranch atm w k = some b) : atmIsCloning atm w k = false := by
  rcases k with ⟨coins, mode⟩
  dsimp only [atmIsCloning_def]; dsimp only [atmExecBranch_def] at hex
  cases hst : (atmCfgOf atm w coins).state with
  | none => simp only [hst] at hex; cases hex
  | some qS =>
    rw [hst] at hex
    cases mode with
    | none =>
      dsimp only at hex ⊢
      cases hu : atm.universal qS <;> simp [hu] at hex ⊢
    | some _ => rfl

private theorem atmCfgOf_append_singleton {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w coins : List Bool) (b : Bool) {qS : QState}
    (hst : (atmCfgOf atm w coins).state = some qS) :
    atmCfgOf atm w (coins ++ [b]) =
      (atm.action qS (atmCfgOf atm w coins).inputSymbol
        (atmCfgOf atm w coins).workTapeSymbols b).apply (atmCfgOf atm w coins) := by
  dsimp only [atmCfgOf_def] at hst ⊢
  rw [stepCoins_append_singleton, MultiTapeATM.next_of_state atm hst]

private theorem next_coins_of_cloning {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) {k k' : ATMCfgKey}
    (hcl : atmIsCloning atm w k = true) (hnext : ATMNext atm w k k') : k'.1 = k.1 := by
  rcases hnext with ⟨_, rfl | rfl⟩ | ⟨b, hex, rfl⟩
  · rfl
  · rfl
  · have h := cloning_not_exec atm w hex; rw [h] at hcl; cases hcl

private theorem next_eq_of_exec {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) {k k' : ATMCfgKey} {b : Bool}
    (hex : atmExecBranch atm w k = some b) (hnext : ATMNext atm w k k') :
    k' = (k.1 ++ [b], none) := by
  rcases hnext with ⟨hcl, _⟩ | ⟨b', hex', rfl⟩
  · have h := cloning_not_exec atm w hex; rw [h] at hcl; cases hcl
  · rw [hex] at hex'; cases hex'; rfl

private theorem state_some_of_exec {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) {k : ATMCfgKey} {b : Bool}
    (hex : atmExecBranch atm w k = some b) : ∃ qS, (atmCfgOf atm w k.1).state = some qS := by
  dsimp only [atmExecBranch_def] at hex
  cases hst : (atmCfgOf atm w k.1).state with
  | none => rw [hst] at hex; simp at hex
  | some qS => exact ⟨qS, rfl⟩

section Accessors

variable {kT numStates : ℕ} {QState : Type}
  {atm : MultiTapeATM kT Bool QState} {eS : QState ≃ Fin numStates}
  {w : List Bool} {B : ℕ} {Δ : Type*} {I : Interpretation Δ} {mod : DLMod}
  {CfgStep : Δ → Δ → Prop} {TreeStep : ℕ → Δ → Δ → Prop}
  {asTree : Δ → Option (ATMCfgKey × List Bool)}

private theorem acc_cfg (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p} (hx : asTree x = some (k, p)) :
    I.interp (conceptPred dCfg) [x] ↔ p = [] := by
  rw [hm.tree_concept x k p hx dCfg (by simp [atmDLConcepts_def]) (by decide)]
  simp [atmNodeConcept_def, dCfg_def, cId_def]

private theorem acc_init (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p} (hx : asTree x = some (k, p)) :
    I.interp (conceptPred dInitNode) [x] ↔ k = ([], none) := by
  rw [hm.tree_concept x k p hx dInitNode (by simp [atmDLConcepts_def]) (by decide)]
  simp [atmNodeConcept_def, dInitNode_def, cId_def]

private theorem acc_fresh (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p} (hx : asTree x = some (k, p)) :
    I.interp (conceptPred dFresh) [x] ↔ p = [] ∧ k.2 = none := by
  rw [hm.tree_concept x k p hx dFresh (by simp [atmDLConcepts_def]) (by decide)]
  simp [atmNodeConcept_def, dFresh_def, cId_def]

private theorem acc_clone (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p} (hx : asTree x = some (k, p)) :
    I.interp (conceptPred dClone) [x] ↔ atmIsCloning atm w k = true := by
  rw [hm.tree_concept x k p hx dClone (by simp [atmDLConcepts_def]) (by decide)]
  simp [atmNodeConcept_def, dClone_def, cId_def]

private theorem acc_rej (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p} (hx : asTree x = some (k, p)) :
    I.interp (conceptPred dReject) [x] ↔
      p = [] ∧ (atmCfgOf atm w k.1).state = none ∧ outStatus (atmCfgOf atm w k.1).output ≠ 1 := by
  rw [hm.tree_concept x k p hx dReject (by simp [atmDLConcepts_def]) (by decide)]
  simp [atmNodeConcept_def, dReject_def, cId_def]

private theorem acc_exec (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p b} (hx : asTree x = some (k, p)) :
    I.interp (conceptPred (dExec b)) [x] ↔ atmExecBranch atm w k = some b := by
  have hmem : dExec b ∈ atmDLConcepts (compileATM atm eS) w.length B := by
    cases b <;> simp [atmDLConcepts_def]
  rw [hm.tree_concept x k p hx _ hmem (by cases b <;> decide)]
  cases b <;> simp [atmNodeConcept_def, dExec_def, cId_def]

private theorem acc_cur (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p} (hx : asTree x = some (k, p)) :
    I.interp (conceptPred dCurBit) [x] ↔
      p.length = B + tapeBitsOf kT + 1 ∧ cfgLeafBit (atmCfgOf atm w k.1) B p = true := by
  rw [hm.tree_concept x k p hx dCurBit (by simp [atmDLConcepts_def]) (by decide)]
  simp [atmNodeConcept_def, dCurBit_def, cId_def]

private theorem acc_exp (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p} (hx : asTree x = some (k, p)) :
    I.interp (conceptPred dExpBit) [x] ↔
      p.length = B + tapeBitsOf kT + 1 ∧ atmExpBit atm w B k p = true := by
  rw [hm.tree_concept x k p hx dExpBit (by simp [atmDLConcepts_def]) (by decide)]
  simp [atmNodeConcept_def, dExpBit_def, cId_def]

private theorem acc_lev (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p d} (hd : d ≤ B + tapeBitsOf kT + 1) (hx : asTree x = some (k, p)) :
    I.interp (conceptPred (dLevel d)) [x] ↔ p.length = d := by
  have hmem : dLevel d ∈ atmDLConcepts (compileATM atm eS) w.length B := by
    simp only [atmDLConcepts_def, compileATM_def, List.mem_append, List.mem_map, List.mem_range]
    left; left; left; left; left; left; left; left; left; left; left; left; left; left; left;
    left; right; exact ⟨d, by omega, rfl⟩
  rw [hm.tree_concept x k p hx _ hmem (by dsimp only [dLevel_def, cInitRoot_def, cId_def]; omega)]
  simp [atmNodeConcept_def, dLevel_def, cId_mod64 3 d (by omega), cId_div64 3 d (by omega), hd]

private theorem acc_addr (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p d} (hd : d < B + tapeBitsOf kT + 1) (hx : asTree x = some (k, p)) :
    I.interp (conceptPred (dAddrBit d)) [x] ↔ d < p.length ∧ p.getD d false = true := by
  have hmem : dAddrBit d ∈ atmDLConcepts (compileATM atm eS) w.length B := by
    simp only [atmDLConcepts_def, compileATM_def, List.mem_append, List.mem_map, List.mem_range]
    left; left; left; left; left; left; left; left; left; left; left; left; left; left; left;
    right; exact ⟨d, hd, rfl⟩
  rw [hm.tree_concept x k p hx _ hmem (by dsimp only [dAddrBit_def, cInitRoot_def, cId_def]; omega)]
  simp [atmNodeConcept_def, dAddrBit_def, cId_mod64 4 d (by omega), cId_div64 4 d (by omega)]

private theorem acc_state (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p q} (hq : q ≤ numStates) (hx : asTree x = some (k, p)) :
    I.interp (conceptPred (dState q)) [x] ↔
      p = [] ∧ q = match (atmCfgOf atm w k.1).state with
        | some qS => (eS qS).val | none => numStates := by
  have hmem : dState q ∈ atmDLConcepts (compileATM atm eS) w.length B := by
    simp only [atmDLConcepts_def, compileATM_def, List.mem_append, List.mem_map, List.mem_range]
    left; left; left; left; left; left; left; left; left; left; left; left; left; left; right
    exact ⟨q, by omega, rfl⟩
  rw [hm.tree_concept x k p hx _ hmem (by dsimp only [dState_def, cInitRoot_def, cId_def]; omega)]
  dsimp only [atmNodeConcept_def]
  rw [dState_def, cId_mod64 9 q (by omega), cId_div64 9 q (by omega)]; exact Iff.rfl

private theorem acc_out (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p o} (ho : o < 3) (hx : asTree x = some (k, p)) :
    I.interp (conceptPred (dOut o)) [x] ↔ p = [] ∧ o = outStatus (atmCfgOf atm w k.1).output := by
  have hmem : dOut o ∈ atmDLConcepts (compileATM atm eS) w.length B := by
    simp only [atmDLConcepts_def, List.mem_append, List.mem_map, List.mem_range]
    left; left; left; left; left; left; left; left; left; left; left; left; left; right
    exact ⟨o, ho, rfl⟩
  rw [hm.tree_concept x k p hx _ hmem (by dsimp only [dOut_def, cInitRoot_def, cId_def]; omega)]
  simp [atmNodeConcept_def, dOut_def, cId_mod64 10 o (by omega), cId_div64 10 o (by omega)]

private theorem acc_inPos (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p m} (hm' : m < w.length + 2) (hx : asTree x = some (k, p)) :
    I.interp (conceptPred (dInPos m)) [x] ↔ p = [] ∧ m = (atmCfgOf atm w k.1).inputPos.val := by
  have hmem : dInPos m ∈ atmDLConcepts (compileATM atm eS) w.length B := by
    simp only [atmDLConcepts_def, List.mem_append, List.mem_map, List.mem_range]
    left; left; left; left; left; left; left; left; left; left; left; left; right
    exact ⟨m, hm', rfl⟩
  rw [hm.tree_concept x k p hx _ hmem (by dsimp only [dInPos_def, cInitRoot_def, cId_def]; omega)]
  simp [atmNodeConcept_def, dInPos_def, cId_mod64 11 m (by omega), cId_div64 11 m (by omega)]

private theorem acc_curIn (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p s} (hs : s < 3) (hx : asTree x = some (k, p)) :
    I.interp (conceptPred (dCurInSym s)) [x] ↔
      p = [] ∧ s = inputSymAt w (atmCfgOf atm w k.1).inputPos.val := by
  have hmem : dCurInSym s ∈ atmDLConcepts (compileATM atm eS) w.length B := by
    simp only [atmDLConcepts_def, List.mem_append, List.mem_map, List.mem_range]
    left; left; left; left; left; left; left; left; left; left; left; right; exact ⟨s, hs, rfl⟩
  rw [
    hm.tree_concept x k p hx _ hmem (by dsimp only [dCurInSym_def, cInitRoot_def, cId_def]; omega)]
  simp [atmNodeConcept_def, dCurInSym_def, cId_mod64 12 s (by omega), cId_div64 12 s (by omega)]

private theorem acc_inSym (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p m s} (hm' : m < w.length + 2) (hs : s < 3) (hx : asTree x = some (k, p)) :
    I.interp (conceptPred (cInSym m s)) [x] ↔ p = [] ∧ s = inputSymAt w m := by
  have hmem : cInSym m s ∈ atmDLConcepts (compileATM atm eS) w.length B := by
    simp only [atmDLConcepts_def, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    left; left; left; left; left; left; left; left; left; left; right; exact ⟨m, hm', s, hs, rfl⟩
  rw [hm.tree_concept x k p hx _ hmem (by dsimp only [cInSym_def, cInitRoot_def, cId_def]; omega)]
  simp [atmNodeConcept_def, cInSym_def, cId_mod64 13 _ (by omega), cId_div64 13 _ (by omega),
    (div_three_mul_add_eq hs).1, (div_three_mul_add_eq hs).2, hm']

private theorem acc_wh (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p i j} (hB : 0 < B) (hi : i < kT) (hj : j < B) (hx : asTree x = some (k, p)) :
    I.interp (conceptPred (dWorkHead B i j)) [x] ↔
      msbBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
        ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) j = true := by
  have hmem : dWorkHead B i j ∈ atmDLConcepts (compileATM atm eS) w.length B := by
    simp only [atmDLConcepts_def, compileATM_def, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range]
    left; left; left; left; left; left; left; left; left; right; exact ⟨i, hi, j, hj, rfl⟩
  rw [
    hm.tree_concept x k p hx _ hmem (by dsimp only [dWorkHead_def, cInitRoot_def, cId_def]; omega)]
  have hdm := div_mul_add_eq (a := i) (b := B) (c := j) hB hj
  simp [atmNodeConcept_def, dWorkHead_def, cId_mod64 14 _ (by omega), cId_div64 14 _ (by omega),
    hdm.1, hdm.2, hi, hj]

private theorem acc_nwh (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p i j} (hB : 0 < B) (hi : i < kT) (hj : j < B) (hx : asTree x = some (k, p)) :
    I.interp (conceptPred (dNextWorkHead B i j)) [x] ↔
      p = [] ∧ ∃ b qS, atmExecBranch atm w k = some b ∧ (atmCfgOf atm w k.1).state = some qS ∧
        msbBit B (((atmCfgOf atm w (k.1 ++ [b])).workTapePos ⟨i, hi⟩ +
          ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) j = true := by
  have hmem : dNextWorkHead B i j ∈ atmDLConcepts (compileATM atm eS) w.length B := by
    simp only [atmDLConcepts_def, compileATM_def, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range]
    left; left; left; left; left; left; left; left; right; exact ⟨i, hi, j, hj, rfl⟩
  rw [hm.tree_concept x k p hx _ hmem (by dsimp only [
    dNextWorkHead_def, cInitRoot_def, cId_def]; omega)]
  have hdm := div_mul_add_eq (a := i) (b := B) (c := j) hB hj
  simp [atmNodeConcept_def, dNextWorkHead_def, cId_mod64 15 _ (by omega), cId_div64 15 _ (by omega),
    hdm.1, hdm.2, hi, hj]

private theorem acc_carry (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p i j} (hi : i < kT) (hj : j ≤ B) (hx : asTree x = some (k, p)) :
    I.interp (conceptPred (dCarry B i j)) [x] ↔
      p = [] ∧ natCarryBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
        ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) j = true := by
  have hmem : dCarry B i j ∈ atmDLConcepts (compileATM atm eS) w.length B := by
    simp only [atmDLConcepts_def, compileATM_def, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range]
    left; left; left; left; left; left; left; right; exact ⟨i, hi, j, by omega, rfl⟩
  rw [hm.tree_concept x k p hx _ hmem (by dsimp only [dCarry_def, cInitRoot_def, cId_def]; omega)]
  have hdm := div_mul_add_eq (a := i) (b := B + 1) (c := j) (by omega) (by omega)
  simp [atmNodeConcept_def, dCarry_def, cId_mod64 16 _ (by omega), cId_div64 16 _ (by omega),
    hdm.1, hdm.2, hi, hj]

private theorem acc_borrow (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p i j} (hi : i < kT) (hj : j ≤ B) (hx : asTree x = some (k, p)) :
    I.interp (conceptPred (dBorrow B i j)) [x] ↔
      p = [] ∧ natBorrowBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
        ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) j = true := by
  have hmem : dBorrow B i j ∈ atmDLConcepts (compileATM atm eS) w.length B := by
    simp only [atmDLConcepts_def, compileATM_def, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range]
    left; left; left; left; left; left; right; exact ⟨i, hi, j, by omega, rfl⟩
  rw [hm.tree_concept x k p hx _ hmem (by dsimp only [dBorrow_def, cInitRoot_def, cId_def]; omega)]
  have hdm := div_mul_add_eq (a := i) (b := B + 1) (c := j) (by omega) (by omega)
  simp [atmNodeConcept_def, dBorrow_def, cId_mod64 17 _ (by omega), cId_div64 17 _ (by omega),
    hdm.1, hdm.2, hi, hj]

private theorem acc_hm (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p i j} (hi : i < kT) (hj : j ≤ B) (hx : asTree x = some (k, p)) :
    I.interp (conceptPred (dHeadMatch B i j)) [x] ↔
      j ≤ p.length ∧ ∀ d < j, p.getD d false =
        msbBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
          ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) d := by
  have hmem : dHeadMatch B i j ∈ atmDLConcepts (compileATM atm eS) w.length B := by
    simp only [atmDLConcepts_def, compileATM_def, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range]
    left; left; left; left; left; right; exact ⟨i, hi, j, by omega, rfl⟩
  rw [
    hm.tree_concept x k p hx _ hmem (by dsimp only [dHeadMatch_def, cInitRoot_def, cId_def]; omega)]
  have hdm := div_mul_add_eq (a := i) (b := B + 1) (c := j) (by omega) (by omega)
  simp [atmNodeConcept_def, dHeadMatch_def, cId_mod64 18 _ (by omega), cId_div64 18 _ (by omega),
    hdm.1, hdm.2, hi, hj]

private theorem acc_read (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p i s} (hi : i < kT) (hs : s < 3) (hx : asTree x = some (k, p)) :
    I.interp (conceptPred (dReadSym i s)) [x] ↔
      s = optBoolIdx ((atmCfgOf atm w k.1).workTapes ⟨i, hi⟩
        ((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩)) := by
  have hmem : dReadSym i s ∈ atmDLConcepts (compileATM atm eS) w.length B := by
    simp only [atmDLConcepts_def, compileATM_def, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range]
    left; left; left; left; right; exact ⟨i, hi, s, hs, rfl⟩
  rw [hm.tree_concept x k p hx _ hmem (by dsimp only [dReadSym_def, cInitRoot_def, cId_def]; omega)]
  simp [atmNodeConcept_def, dReadSym_def, cId_mod64 19 _ (by omega), cId_div64 19 _ (by omega),
    (div_three_mul_add_eq hs).1, (div_three_mul_add_eq hs).2, hi]

private theorem acc_write (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p i s} (hi : i < kT) (hs : s < 3) (hx : asTree x = some (k, p)) :
    I.interp (conceptPred (dWriteSym i s)) [x] ↔
      ∃ b qS, atmExecBranch atm w k = some b ∧ (atmCfgOf atm w k.1).state = some qS ∧
        s = optBoolIdx (((atm.action qS (atmCfgOf atm w k.1).inputSymbol
          (atmCfgOf atm w k.1).workTapeSymbols b).workTapes ⟨i, hi⟩).1.getD
          ((atmCfgOf atm w k.1).workTapes ⟨i, hi⟩
            ((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩))) := by
  have hmem : dWriteSym i s ∈ atmDLConcepts (compileATM atm eS) w.length B := by
    simp only [atmDLConcepts_def, compileATM_def, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range]
    left; left; left; right; exact ⟨i, hi, s, hs, rfl⟩
  rw [
    hm.tree_concept x k p hx _ hmem (by dsimp only [dWriteSym_def, cInitRoot_def, cId_def]; omega)]
  simp [atmNodeConcept_def, dWriteSym_def, cId_mod64 20 _ (by omega), cId_div64 20 _ (by omega),
    (div_three_mul_add_eq hs).1, (div_three_mul_add_eq hs).2, hi]

private theorem acc_move (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p i mv} (hi : i < kT) (hmv : mv < 3) (hx : asTree x = some (k, p)) :
    I.interp (conceptPred (dMove i mv)) [x] ↔
      p = [] ∧ ∃ b qS, atmExecBranch atm w k = some b ∧ (atmCfgOf atm w k.1).state = some qS ∧
        mv = signIdx ((atm.action qS (atmCfgOf atm w k.1).inputSymbol
          (atmCfgOf atm w k.1).workTapeSymbols b).workTapes ⟨i, hi⟩).2 := by
  have hmem : dMove i mv ∈ atmDLConcepts (compileATM atm eS) w.length B := by
    simp only [atmDLConcepts_def, compileATM_def, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range]
    left; left; right; exact ⟨i, hi, mv, hmv, rfl⟩
  rw [hm.tree_concept x k p hx _ hmem (by dsimp only [dMove_def, cInitRoot_def, cId_def]; omega)]
  simp [atmNodeConcept_def, dMove_def, cId_mod64 21 _ (by omega), cId_div64 21 _ (by omega),
    (div_three_mul_add_eq hmv).1, (div_three_mul_add_eq hmv).2, hi]

private theorem acc_inMove (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p mv} (hmv : mv < 3) (hx : asTree x = some (k, p)) :
    I.interp (conceptPred (dInMove mv)) [x] ↔
      p = [] ∧ ∃ b qS, atmExecBranch atm w k = some b ∧ (atmCfgOf atm w k.1).state = some qS ∧
        mv = signIdx (atm.action qS (atmCfgOf atm w k.1).inputSymbol
          (atmCfgOf atm w k.1).workTapeSymbols b).inputTape := by
  have hmem : dInMove mv ∈ atmDLConcepts (compileATM atm eS) w.length B := by
    simp only [atmDLConcepts_def, List.mem_append, List.mem_map, List.mem_range]
    left; right; exact ⟨mv, hmv, rfl⟩
  rw [hm.tree_concept x k p hx _ hmem (by dsimp only [dInMove_def, cInitRoot_def, cId_def]; omega)]
  simp [atmNodeConcept_def, dInMove_def, cId_mod64 22 mv (by omega), cId_div64 22 mv (by omega)]

private theorem acc_row (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p idx} (hidx : idx < (compileATM atm eS).rows.length) (hx : asTree x = some (k, p)) :
    I.interp (conceptPred (dRow idx)) [x] ↔
      p = [] ∧ ∃ r ∈ (compileATM atm eS).rows, r.rowIdx = idx ∧
        r.q = (match (atmCfgOf atm w k.1).state with
          | some qS => (eS qS).val | none => numStates) ∧
        r.out = outStatus (atmCfgOf atm w k.1).output ∧
        r.inSym = inputSymAt w (atmCfgOf atm w k.1).inputPos.val ∧
        ∀ i (hi : i < kT), r.wReads.getD i 0 =
          optBoolIdx ((atmCfgOf atm w k.1).workTapes ⟨i, hi⟩
            ((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩)) := by
  have hmem : dRow idx ∈ atmDLConcepts (compileATM atm eS) w.length B := by
    simp only [atmDLConcepts_def, List.mem_append, List.mem_map, List.mem_range]
    right; exact ⟨idx, hidx, rfl⟩
  rw [hm.tree_concept x k p hx _ hmem (by dsimp only [dRow_def, cInitRoot_def, cId_def]; omega)]
  dsimp only [atmNodeConcept_def]
  rw [dRow_def, cId_mod64 23 idx (by omega), cId_div64 23 idx (by omega)]; exact Iff.rfl

private theorem of_cfg (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x} (h : I.interp (conceptPred dCfg) [x]) : ∃ k, asTree x = some (k, []) := by
  cases hx : asTree x with
  | none => exact absurd h (hm.nontree_false x hx).1
  | some kp => rcases kp with ⟨k, p⟩; have hp := (acc_cfg hm hx).mp h; subst hp; exact ⟨k, rfl⟩

private theorem of_lev (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x d} (hd : d ≤ B + tapeBitsOf kT + 1) (h : I.interp (conceptPred (dLevel d)) [x]) :
    ∃ k p, asTree x = some (k, p) ∧ p.length = d := by
  cases hx : asTree x with
  | none => exact absurd h ((hm.nontree_false x hx).2.1 d)
  | some kp => rcases kp with ⟨k, p⟩; exact ⟨k, p, rfl, (acc_lev hm hd hx).mp h⟩

private theorem leaf_tapeMatch_iff (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {x k p i} (hi : i < kT) (hx : asTree x = some (k, p))
    (hlen : p.length = B + tapeBitsOf kT + 1) :
    (dlTapeMatch B (tapeBitsOf kT) i).eval I x ↔ pathVal ((p.drop B).take (tapeBitsOf kT)) = i := by
  set tapeBits := tapeBitsOf kT
  simp only [dlTapeMatch_def, DLConcept.eval_bigAnd, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have hlt_pow : i < 2 ^ tapeBits := hi.trans (lt_two_pow_tapeBitsOf kT)
  have hsub_len : ((p.drop B).take tapeBits).length = tapeBits := by simp [hlen, tapeBits]; omega
  constructor
  · intro h
    have hbits : ∀ t < tapeBits,
        ((p.drop B).take tapeBits).getD t false = msbBit tapeBits i t := by
      intro t ht
      have h1 := (dlBitLit_eval I _ _ x).mp (h t ht)
      rw [acc_addr hm (by omega) hx] at h1
      have hget : ((p.drop B).take tapeBits).getD t false = p.getD (B + t) false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt ht, List.getElem?_drop]
      rw [hget]; apply Bool.eq_iff_iff.mpr; rw [← h1]
      have hlt : B + t < p.length := by omega
      simp [hlt]
    have hnat : (p.drop B).take tapeBits = natPath tapeBits i := by
      apply List.ext_getElem (by rw [hsub_len, natPath_length]); intro t ht1 ht2
      have ht : t < tapeBits := by rw [hsub_len] at ht1; exact ht1
      have h2 : ((p.drop B).take tapeBits).getD t false = ((p.drop B).take tapeBits)[t]'ht1 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1]
      rw [← h2, hbits t ht]; exact (natPath_getElem ht).symm
    rw [hnat]; exact pathVal_natPath hlt_pow
  · intro heq t ht
    rw [dlBitLit_eval, acc_addr hm (by omega) hx]
    have hlt : B + t < p.length := by omega
    have hget : p.getD (B + t) false =
        ((p.drop B).take tapeBits)[t]'(by rw [hsub_len]; exact ht) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
        List.getElem_take, List.getElem_drop]
    have hnat : (p.drop B).take tapeBits = natPath tapeBits i := by
      have h1 := (natPath_pathVal ((p.drop B).take tapeBits)).symm
      rw [hsub_len, heq] at h1; exact h1
    have hbit : p.getD (B + t) false = msbBit tapeBits i t := by
      rw [hget]; simp only [hnat]; exact natPath_getElem ht
    simp only [hlt, hbit, true_and]

private theorem leaf_headMatch_iff (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {S : ℕ} (hB : 2 ≤ B) (hS : atm.toPTM.toNTM.RunsInSpace w S) (hSB : S + 2 ≤ 2 ^ (B - 1))
    {x k p i} (hi : i < kT) (hx : asTree x = some (k, p))
    (hlen : p.length = B + tapeBitsOf kT + 1) :
    I.interp (conceptPred (dHeadMatch B i B)) [x] ↔
      pathVal (p.take B) = ((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
        ((2 ^ (B - 1) : ℕ) : ℤ)).toNat := by
  rw [acc_hm hm hi le_rfl hx]
  have hlt_pow : ((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
      ((2 ^ (B - 1) : ℕ) : ℤ)).toNat < 2 ^ B := by
    have := (pos_bound_atm atm w hB hS hSB k.1 ⟨i, hi⟩).2.1; omega
  have htlen : (p.take B).length = B := by simp [hlen]; omega
  constructor
  · rintro ⟨_, hbits⟩
    have hnat : p.take B = natPath B
        (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ + ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) := by
      apply List.ext_getElem (by rw [htlen, natPath_length]); intro d hd1 hd2
      have hd : d < B := by rw [htlen] at hd1; exact hd1
      have h2 : p.getD d false = (p.take B)[d]'hd1 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : d < p.length),
          List.getElem_take]
      rw [← h2, hbits d hd]; exact (natPath_getElem hd).symm
    rw [hnat]; exact pathVal_natPath hlt_pow
  · intro heq
    refine ⟨by omega, fun d hd => ?_⟩
    have hnat : p.take B = natPath B
        (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ + ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) := by
      have h1 := (natPath_pathVal (p.take B)).symm
      rw [htlen, heq] at h1; exact h1
    have hget : p.getD d false = (p.take B)[d]'(by rw [htlen]; exact hd) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : d < p.length),
        List.getElem_take]
    rw [hget]; simp only [hnat]; exact natPath_getElem hd

/-! ### Block-by-Block Satisfaction Lemmas -/

private theorem sat_init_input_read (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    (hB : 2 ≤ B) :
    (∀ g ∈ atmInitGCIs (compileATM atm eS) B, ∀ x, g.1.eval I x → g.2.eval I x) ∧
    (∀ g ∈ atmInputGCIs w.length mod, ∀ x, g.1.eval I x → g.2.eval I x) ∧
    (∀ g ∈ atmReadGuessGCIs (compileATM atm eS), ∀ x, g.1.eval I x → g.2.eval I x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg x hlhs
    simp only [atmInitGCIs_def, compileATM_def, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_flatMap, List.mem_map, List.mem_range] at hg
    rcases hg with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, j, hj, rfl⟩ <;>
      dsimp only [DLConcept.eval_eq1, DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4,
        DLConcept.eval_eq5, DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8] at hlhs ⊢
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      have hk := (acc_init hm hx).mp hlhs.2; subst hk
      exact (acc_state hm (le_of_lt (eS atm.toPTM.initial).isLt) hx).mpr ⟨rfl, rfl⟩
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      have hk := (acc_init hm hx).mp hlhs.2; subst hk
      exact (acc_out hm (by omega) hx).mpr ⟨rfl, rfl⟩
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      have hk := (acc_init hm hx).mp hlhs.2; subst hk
      rw [acc_inPos hm (by omega) hx]; refine ⟨rfl, ?_⟩
      simp [atmCfgOf_def, MultiTapePTM.stepCoins, MultiTapeNTM.initCfg, Cfg.init,
        Nat.mod_eq_of_lt (by omega : 1 < w.length + 2)]
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      have hk := (acc_init hm hx).mp hlhs.2; subst hk
      exact (acc_fresh hm hx).mpr ⟨rfl, rfl⟩
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs
      exact (acc_lev hm (Nat.zero_le _) hx).mpr rfl
    · cases hx : asTree x with
      | none => exact absurd hlhs.1 ((hm.nontree_false x hx).2.2.1 0)
      | some kp =>
        rcases kp with ⟨k, p⟩
        have h0 := (acc_out hm (by omega) hx).mp hlhs.1
        have h1 := (acc_out hm (by omega) hx).mp hlhs.2
        omega
    · cases hx : asTree x with
      | none => exact absurd hlhs.1 ((hm.nontree_false x hx).2.2.1 2)
      | some kp =>
        rcases kp with ⟨k, p⟩
        have h0 := (acc_out hm (by omega) hx).mp hlhs.1
        have h1 := (acc_out hm (by omega) hx).mp hlhs.2
        omega
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      have hst := (acc_state hm le_rfl hx).mp hlhs.2.1
      have hnone : (atmCfgOf atm w k.1).state = none := by
        cases hs : (atmCfgOf atm w k.1).state with
        | none => rfl
        | some qS => rw [hs] at hst; dsimp only at hst; have := (eS qS).isLt; omega
      have hno1 : outStatus (atmCfgOf atm w k.1).output ≠ 1 := fun heq =>
        hlhs.2.2 ((acc_out hm (by omega) hx).mpr ⟨rfl, heq.symm⟩)
      exact (acc_rej hm hx).mpr ⟨rfl, hnone, hno1⟩
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      have hk := (acc_init hm hx).mp hlhs.2; subst hk
      rw [dlBitLit_eval, acc_wh hm (by omega) hi hj hx]
      have hpos0 : ((atmCfgOf atm w []).workTapePos ⟨i, hi⟩ +
          ((2 ^ (B - 1) : ℕ) : ℤ)).toNat = 2 ^ (B - 1) := by
        have : (atmCfgOf atm w []).workTapePos ⟨i, hi⟩ = 0 := rfl
        rw [this, zero_add, Int.toNat_natCast]
      rw [hpos0]; dsimp only [msbBit_def]; rw [Nat.testBit_two_pow]
      simp only [decide_eq_true_eq]; omega
  · intro g hg x hlhs
    simp only [atmInputGCIs_def, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with ⟨m, hm', s, hs, rfl | rfl⟩ | ⟨m, hm', rfl | rfl | rfl | rfl⟩ <;>
      dsimp only [DLConcept.eval_eq1, DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4,
        DLConcept.eval_eq5, DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8] at hlhs ⊢
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      have hsm := (acc_inSym hm hm' hs hx).mp hlhs.2
      rw [hm.modSpec.stepAll_iff _ x hlhs.1]; intro v hstep; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨k', _, hv⟩ := hm.cfgStep_all x k hx v hstep
      exact (acc_inSym hm hm' hs hv).mpr ⟨rfl, hsm.2⟩
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      have hmp := (acc_inPos hm hm' hx).mp hlhs.2.1
      have hsm := (acc_inSym hm hm' hs hx).mp hlhs.2.2
      exact (acc_curIn hm hs hx).mpr ⟨rfl, by rw [← hmp.2]; exact hsm.2⟩
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      have hcl := (acc_clone hm hx).mp hlhs.2.1
      have hmp := (acc_inPos hm hm' hx).mp hlhs.2.2
      rw [hm.modSpec.stepAll_iff _ x hlhs.1]; intro v hstep; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨k', hnext, hv⟩ := hm.cfgStep_all x k hx v hstep
      rw [acc_inPos hm hm' hv, next_coins_of_cloning atm w hcl hnext]; exact ⟨rfl, hmp.2⟩
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      have hmp := (acc_inPos hm hm' hx).mp hlhs.2.1
      obtain ⟨_, b, qS, hex, hst, hmv⟩ := (acc_inMove hm (by omega) hx).mp hlhs.2.2
      rw [hm.modSpec.stepAll_iff _ x hlhs.1]; intro v hstep; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨k', hnext, hv⟩ := hm.cfgStep_all x k hx v hstep
      have hk' := next_eq_of_exec atm w hex hnext; subst hk'
      rw [acc_inPos hm (by split_ifs <;> omega) hv]; refine ⟨rfl, ?_⟩
      have hact : (atmCfgOf atm w (k.1 ++ [b])).inputPos =
          moveInputPos (atmCfgOf atm w k.1).inputPos
            (atm.action qS (atmCfgOf atm w k.1).inputSymbol
              (atmCfgOf atm w k.1).workTapeSymbols b).inputTape := by
        rw [atmCfgOf_append_singleton atm w k.1 b hst]; rfl
      rw [hact, val_moveInputPos_eq_movePosNat, ← hmv, ← hmp.2]; simp [movePosNat_def]
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      have hmp := (acc_inPos hm hm' hx).mp hlhs.2.1
      obtain ⟨_, b, qS, hex, hst, hmv⟩ := (acc_inMove hm (by omega) hx).mp hlhs.2.2
      rw [hm.modSpec.stepAll_iff _ x hlhs.1]; intro v hstep; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨k', hnext, hv⟩ := hm.cfgStep_all x k hx v hstep
      have hk' := next_eq_of_exec atm w hex hnext; subst hk'
      rw [acc_inPos hm hm' hv]; refine ⟨rfl, ?_⟩
      have hact : (atmCfgOf atm w (k.1 ++ [b])).inputPos =
          moveInputPos (atmCfgOf atm w k.1).inputPos
            (atm.action qS (atmCfgOf atm w k.1).inputSymbol
              (atmCfgOf atm w k.1).workTapeSymbols b).inputTape := by
        rw [atmCfgOf_append_singleton atm w k.1 b hst]; rfl
      rw [hact, val_moveInputPos_eq_movePosNat, ← hmv, ← hmp.2]; simp [movePosNat_def]
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      have hmp := (acc_inPos hm hm' hx).mp hlhs.2.1
      obtain ⟨_, b, qS, hex, hst, hmv⟩ := (acc_inMove hm (by omega) hx).mp hlhs.2.2
      rw [hm.modSpec.stepAll_iff _ x hlhs.1]; intro v hstep; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨k', hnext, hv⟩ := hm.cfgStep_all x k hx v hstep
      have hk' := next_eq_of_exec atm w hex hnext; subst hk'
      rw [acc_inPos hm (by split_ifs <;> omega) hv]; refine ⟨rfl, ?_⟩
      have hact : (atmCfgOf atm w (k.1 ++ [b])).inputPos =
          moveInputPos (atmCfgOf atm w k.1).inputPos
            (atm.action qS (atmCfgOf atm w k.1).inputSymbol
              (atmCfgOf atm w k.1).workTapeSymbols b).inputTape := by
        rw [atmCfgOf_append_singleton atm w k.1 b hst]; rfl
      rw [hact, val_moveInputPos_eq_movePosNat, ← hmv, ← hmp.2]
      simp only [movePosNat_def, beq_iff_eq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      split_ifs <;> omega
  · intro g hg x hlhs
    simp only [atmReadGuessGCIs_def, compileATM_def, List.mem_map, List.mem_range] at hg
    obtain ⟨i, hi, rfl⟩ := hg
    dsimp only [DLConcept.eval_eq1, DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4,
      DLConcept.eval_eq5, DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8] at hlhs ⊢
    obtain ⟨k, hx⟩ := of_cfg hm hlhs
    have hlt : optBoolIdx ((atmCfgOf atm w k.1).workTapes ⟨i, hi⟩
        ((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩)) < 3 := by
      cases ((atmCfgOf atm w k.1).workTapes ⟨i, hi⟩
        ((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩)) with
      | none => decide
      | some b => cases b <;> decide
    rw [acc_read hm hi (by omega) hx, acc_read hm hi (by omega) hx,
      acc_read hm hi (by omega) hx]; omega

private theorem sat_tree_headMatch (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    (hB : 2 ≤ B) :
    (∀ g ∈ atmTreeGenGCIs (compileATM atm eS) B mod, ∀ x, g.1.eval I x → g.2.eval I x) ∧
    (∀ g ∈ atmHeadMatchGCIs (compileATM atm eS) B mod, ∀ x, g.1.eval I x → g.2.eval I x) := by
  constructor
  · intro g hg x hlhs
    simp only [atmTreeGenGCIs_def, compileATM_def, List.mem_flatMap, List.mem_range,
      List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain ⟨d, hd, ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl | rfl⟩) |
      ⟨i, hi, s, hs, rfl | rfl⟩⟩ := hg <;> dsimp only [DLConcept.eval_eq1, DLConcept.eval_eq2,
        DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5, DLConcept.eval_eq6,
        DLConcept.eval_eq7, DLConcept.eval_eq8] at hlhs ⊢
    · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs
      rw [hm.modSpec.treeAll_iff]; intro y hst; subst hlen; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨b, hy⟩ := hm.treeStep_all x k p hx hd y hst
      rw [acc_lev hm (by omega) hy]; simp
    · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs
      rw [hm.modSpec.treeEx_iff]; subst hlen
      obtain ⟨y, hst, hy⟩ := hm.treeStep_ex x k p hx hd false
      refine ⟨y, hst, ?_⟩
      simp only [DLConcept.eval_eq3, DLConcept.eval_eq4, acc_addr hm hd hy]
      simp [List.getD_eq_getElem?_getD]
    · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs
      rw [hm.modSpec.treeEx_iff]; subst hlen; obtain ⟨y, hst, hy⟩ := hm.treeStep_ex x k p hx hd true
      refine ⟨y, hst, ?_⟩
      simp only [DLConcept.eval_eq3, acc_addr hm hd hy]
      simp [List.getD_eq_getElem?_getD]
    · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs.1
      have h1 := (acc_init hm hx).mp hlhs.2
      rw [hm.modSpec.treeAll_iff]; intro y hst; subst hlen; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨b, hy⟩ := hm.treeStep_all x k p hx hd y hst
      exact (acc_init hm hy).mpr h1
    · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs.1
      have h1 := (acc_clone hm hx).mp hlhs.2
      rw [hm.modSpec.treeAll_iff]; intro y hst; subst hlen; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨b, hy⟩ := hm.treeStep_all x k p hx hd y hst
      exact (acc_clone hm hy).mpr h1
    · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs.1
      have h1 := (acc_exec hm hx).mp hlhs.2
      rw [hm.modSpec.treeAll_iff]; intro y hst; subst hlen; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨b, hy⟩ := hm.treeStep_all x k p hx hd y hst
      exact (acc_exec hm hy).mpr h1
    · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs.1
      have h1 := (acc_exec hm hx).mp hlhs.2
      rw [hm.modSpec.treeAll_iff]; intro y hst; subst hlen; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨b, hy⟩ := hm.treeStep_all x k p hx hd y hst
      exact (acc_exec hm hy).mpr h1
    · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs.1
      have h1 := (acc_addr hm (by omega) hx).mp hlhs.2
      rw [hm.modSpec.treeAll_iff]; intro y hst; subst hlen; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨b, hy⟩ := hm.treeStep_all x k p hx hd y hst
      rw [acc_addr hm (by omega) hy]; refine ⟨by simp; omega, ?_⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hj] using h1.2
    · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs.1
      have h1 := mt (acc_addr hm (by omega) hx).mpr hlhs.2
      rw [hm.modSpec.treeAll_iff]; intro y hst; subst hlen; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨b, hy⟩ := hm.treeStep_all x k p hx hd y hst
      rw [acc_addr hm (by omega) hy]
      rintro ⟨_, h2⟩; apply h1 ⟨hj, ?_⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hj] using h2
    · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs.1
      have h1 := (acc_read hm hi hs hx).mp hlhs.2
      rw [hm.modSpec.treeAll_iff]; intro y hst; subst hlen; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨b, hy⟩ := hm.treeStep_all x k p hx hd y hst
      exact (acc_read hm hi hs hy).mpr h1
    · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs.1
      have h1 := (acc_write hm hi hs hx).mp hlhs.2
      rw [hm.modSpec.treeAll_iff]; intro y hst; subst hlen; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨b, hy⟩ := hm.treeStep_all x k p hx hd y hst
      exact (acc_write hm hi hs hy).mpr h1
  · intro g hg x hlhs
    simp only [atmHeadMatchGCIs_def, compileATM_def, List.mem_flatMap, List.mem_range,
      List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain ⟨i, hi, (rfl | ⟨d, hd, ⟨j, hj, hif⟩ | (rfl | rfl | rfl | rfl | rfl)⟩) |
      ⟨t, ht, rfl | rfl⟩⟩ := hg <;> try dsimp only [DLConcept.eval_eq1, DLConcept.eval_eq2,
        DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5, DLConcept.eval_eq6,
        DLConcept.eval_eq7, DLConcept.eval_eq8] at hlhs ⊢
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs
      exact (acc_hm hm hi (Nat.zero_le B) hx).mpr ⟨Nat.zero_le _, fun d hd => by omega⟩
    · split_ifs at hif with hdj
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hif
        rcases hif with rfl | rfl <;> dsimp only [DLConcept.eval_eq1, DLConcept.eval_eq2,
          DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5, DLConcept.eval_eq6,
          DLConcept.eval_eq7, DLConcept.eval_eq8] at hlhs ⊢
        · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs.1
          have h1 := (acc_wh hm (by omega) hi hj hx).mp hlhs.2
          rw [hm.modSpec.treeAll_iff]; intro y hst; subst hlen; dsimp only [DLConcept.eval_eq1,
            DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
            DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
          obtain ⟨b, hy⟩ := hm.treeStep_all x k p hx (by omega) y hst
          exact (acc_wh hm (by omega) hi hj hy).mpr h1
        · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs.1
          have h1 := mt (acc_wh hm (by omega) hi hj hx).mpr hlhs.2
          rw [hm.modSpec.treeAll_iff]; intro y hst; subst hlen; dsimp only [DLConcept.eval_eq1,
            DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
            DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
          obtain ⟨b, hy⟩ := hm.treeStep_all x k p hx (by omega) y hst
          rw [acc_wh hm (by omega) hi hj hy]; exact h1
      · simp at hif
    · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs.1
      have hhm := (acc_hm hm hi (by omega) hx).mp hlhs.2.1
      have hwh := (acc_wh hm (by omega) hi hd hx).mp hlhs.2.2
      rw [hm.modSpec.treeAll_iff]; intro y hst; subst hlen
      obtain ⟨b, hy⟩ := hm.treeStep_all x k p hx (by omega) y hst
      rw [DLConcept.eval_imp]; intro haddr; dsimp only [DLConcept.eval_eq1, DLConcept.eval_eq2,
        DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5, DLConcept.eval_eq6,
        DLConcept.eval_eq7, DLConcept.eval_eq8] at haddr ⊢
      have hb : b = true := by
        have := (acc_addr hm (by omega) hy).mp haddr
        simpa [List.getD_eq_getElem?_getD] using this.2
      rw [acc_hm hm hi (by omega) hy]; refine ⟨by simp, fun d' hd' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd' with hlt | rfl
      · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using hhm.2 d' hlt
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some, hb, hwh]
    · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs.1
      have hhm := (acc_hm hm hi (by omega) hx).mp hlhs.2.1
      have hwh : msbBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
          ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) d = false := by
        cases h : msbBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
            ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) d
        · rfl
        · exact absurd ((acc_wh hm (by omega) hi hd hx).mpr h) hlhs.2.2
      rw [hm.modSpec.treeAll_iff]; intro y hst; subst hlen
      obtain ⟨b, hy⟩ := hm.treeStep_all x k p hx (by omega) y hst
      rw [DLConcept.eval_imp]; intro haddr; dsimp only [DLConcept.eval_eq1, DLConcept.eval_eq2,
        DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5, DLConcept.eval_eq6,
        DLConcept.eval_eq7, DLConcept.eval_eq8] at haddr ⊢
      have hb : b = false := by
        cases b with
        | false => rfl
        | true =>
          exfalso; apply haddr; rw [acc_addr hm (by omega) hy]
          simp [List.getD_eq_getElem?_getD]
      rw [acc_hm hm hi (by omega) hy]; refine ⟨by simp, fun d' hd' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd' with hlt | rfl
      · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using hhm.2 d' hlt
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some, hb, hwh]
    · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs.1
      have hnhm := mt (acc_hm hm hi (by omega) hx).mpr hlhs.2
      rw [hm.modSpec.treeAll_iff]; intro y hst; subst hlen; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨b, hy⟩ := hm.treeStep_all x k p hx (by omega) y hst
      rw [acc_hm hm hi (by omega) hy]
      rintro ⟨_, hall⟩; apply hnhm ⟨le_rfl, fun d' hd' => ?_⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hd'] using
        hall d' (Nat.lt_succ_of_lt hd')
    · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs.1
      have hwh := (acc_wh hm (by omega) hi hd hx).mp hlhs.2
      rw [hm.modSpec.treeAll_iff]; intro y hst; subst hlen
      obtain ⟨b, hy⟩ := hm.treeStep_all x k p hx (by omega) y hst
      rw [DLConcept.eval_imp]; intro hnaddr hhm'; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8] at hnaddr hhm'
      have hb : b = false := by
        cases b with
        | false => rfl
        | true =>
          exfalso; apply hnaddr; rw [acc_addr hm (by omega) hy]
          simp [List.getD_eq_getElem?_getD]
      have hbit := ((acc_hm hm hi (by omega) hy).mp hhm').2 p.length (Nat.lt_succ_self _)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some, hb, hwh] at hbit
      cases hbit
    · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs.1
      have hwh : msbBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
          ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) d = false := by
        cases h : msbBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
            ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) d
        · rfl
        · exact absurd ((acc_wh hm (by omega) hi hd hx).mpr h) hlhs.2
      rw [hm.modSpec.treeAll_iff]; intro y hst; subst hlen
      obtain ⟨b, hy⟩ := hm.treeStep_all x k p hx (by omega) y hst
      rw [DLConcept.eval_imp]; intro haddr hhm'; dsimp only [DLConcept.eval_eq1, DLConcept.eval_eq2,
        DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5, DLConcept.eval_eq6,
        DLConcept.eval_eq7, DLConcept.eval_eq8] at haddr hhm'
      have hb : b = true := by
        have := (acc_addr hm (by omega) hy).mp haddr
        simpa [List.getD_eq_getElem?_getD] using this.2
      have hbit := ((acc_hm hm hi (by omega) hy).mp hhm').2 p.length (Nat.lt_succ_self _)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some, hb, hwh] at hbit
      cases hbit
    · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs.1
      have hhm := (acc_hm hm hi le_rfl hx).mp hlhs.2
      rw [hm.modSpec.treeAll_iff]; intro y hst; rw [← hlen] at hst; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨b, hy⟩ := hm.treeStep_all x k p hx (by omega) y hst
      rw [acc_hm hm hi le_rfl hy]; refine ⟨by simp; omega, fun d' hd' => ?_⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : d' < p.length)]
        using hhm.2 d' hd'
    · obtain ⟨k, p, hx, hlen⟩ := of_lev hm (by omega) hlhs.1
      have hnhm := mt (acc_hm hm hi le_rfl hx).mpr hlhs.2
      rw [hm.modSpec.treeAll_iff]; intro y hst; rw [← hlen] at hst; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨b, hy⟩ := hm.treeStep_all x k p hx (by omega) y hst
      rw [acc_hm hm hi le_rfl hy]
      rintro ⟨_, hall⟩; apply hnhm ⟨by omega, fun d' hd' => ?_⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : d' < p.length)]
        using hall d' hd'

private theorem sat_leaf (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {S : ℕ} (hB : 2 ≤ B) (hS : atm.toPTM.toNTM.RunsInSpace w S) (hSB : S + 2 ≤ 2 ^ (B - 1)) :
    ∀ g ∈ atmLeafGCIs (compileATM atm eS) B, ∀ x, g.1.eval I x → g.2.eval I x := by
  intro g hg x hlhs
  simp only [atmLeafGCIs_def, compileATM_def, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false,
    List.mem_flatMap, List.mem_range] at hg
  rcases hg with (rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, s, hs, rfl | rfl | rfl | rfl⟩ <;>
    dsimp only [DLConcept.eval_eq1, DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4,
      DLConcept.eval_eq5, DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8] at hlhs ⊢
  · obtain ⟨k, p, hx, hlen⟩ := of_lev hm le_rfl hlhs.1
    have hk := (acc_init hm hx).mp hlhs.2; subst hk
    simp only [acc_cur hm hx]
    rintro ⟨_, hcb⟩
    dsimp only [cfgLeafBit_def] at hcb
    split_ifs at hcb with hti
    have h0 : ∀ z : ℤ, (atmCfgOf atm w []).workTapes ⟨_, hti⟩ z = none := fun _ => rfl
    rw [h0] at hcb; cases p.getD (B + tapeBitsOf kT) false <;> simp [optBoolIdx_eq1,
      symBit_def] at hcb
  · obtain ⟨k, p, hx, hlen⟩ := of_lev hm le_rfl hlhs.1
    have hcl := (acc_clone hm hx).mp hlhs.2.1
    have hcur := (acc_cur hm hx).mp hlhs.2.2
    exact (acc_exp hm hx).mpr ⟨hlen, by simp [atmExpBit_def, hcl, hcur.2]⟩
  · obtain ⟨k, p, hx, hlen⟩ := of_lev hm le_rfl hlhs.1
    have hcl := (acc_clone hm hx).mp hlhs.2.1
    have hncur := mt (acc_cur hm hx).mpr hlhs.2.2
    simp only [acc_exp hm hx, atmExpBit_def, hcl, ↓reduceIte]; exact hncur
  · obtain ⟨k, p, hx, hlen⟩ := of_lev hm le_rfl hlhs.1
    have ⟨b, hex⟩ : ∃ b, atmExecBranch atm w k = some b := by
      rcases hlhs.2.1 with h | h
      · exact ⟨false, (acc_exec hm hx).mp h⟩
      · exact ⟨true, (acc_exec hm hx).mp h⟩
    have hcur := (acc_cur hm hx).mp hlhs.2.2.2
    have hnc := cloning_not_exec atm w hex
    obtain ⟨qS, hst⟩ := state_some_of_exec atm w hex
    rw [acc_exp hm hx]; refine ⟨hlen, ?_⟩
    simp only [atmExpBit_def, hnc, Bool.false_eq_true, ↓reduceIte, hex]; rw [← hcur.2]
    have hcfg1 := atmCfgOf_append_singleton atm w k.1 b hst
    rw [hcfg1]; dsimp only [cfgLeafBit_def, Action.apply]
    split_ifs with hti
    · have hne : ((pathVal (p.take B) : ℤ) - (2 ^ (B - 1) : ℕ)) ≠
          (atmCfgOf atm w k.1).workTapePos ⟨pathVal ((p.drop B).take (tapeBitsOf kT)), hti⟩ := by
        intro heq; apply hlhs.2.2.1
        simp only [dlAnyHeadCell_def, DLConcept.eval_bigOr, List.mem_map, List.mem_range]
        refine ⟨_, ⟨pathVal ((p.drop B).take (tapeBitsOf kT)), hti, rfl⟩,
          (leaf_tapeMatch_iff hm hti hx hlen).mpr rfl,
          (leaf_headMatch_iff hm hB hS hSB hti hx hlen).mpr ?_⟩
        have h1 := (pos_bound_atm atm w hB hS hSB k.1
          ⟨pathVal ((p.drop B).take (tapeBitsOf kT)), hti⟩).2.2
        omega
      cases ((atm.action qS (atmCfgOf atm w k.1).inputSymbol
          (atmCfgOf atm w k.1).workTapeSymbols b).workTapes
          ⟨pathVal ((p.drop B).take (tapeBitsOf kT)), hti⟩).1 with
      | none => rfl
      | some sym =>
        exact congrArg (fun z => symBit (optBoolIdx z) _) (Function.update_of_ne hne _ _)
    · rfl
  · obtain ⟨k, p, hx, hlen⟩ := of_lev hm le_rfl hlhs.1
    have ⟨b, hex⟩ : ∃ b, atmExecBranch atm w k = some b := by
      rcases hlhs.2.1 with h | h
      · exact ⟨false, (acc_exec hm hx).mp h⟩
      · exact ⟨true, (acc_exec hm hx).mp h⟩
    have hncur := mt (acc_cur hm hx).mpr hlhs.2.2.2
    have hnc := cloning_not_exec atm w hex
    obtain ⟨qS, hst⟩ := state_some_of_exec atm w hex
    simp only [acc_exp hm hx, atmExpBit_def, hnc, Bool.false_eq_true, ↓reduceIte, hex]
    rintro ⟨_, hcb⟩; apply hncur ⟨hlen, ?_⟩
    have hcfg1 := atmCfgOf_append_singleton atm w k.1 b hst
    rw [hcfg1] at hcb; dsimp only [cfgLeafBit_def, Action.apply] at hcb ⊢
    split_ifs at hcb ⊢ with hti
    have hne : ((pathVal (p.take B) : ℤ) - (2 ^ (B - 1) : ℕ)) ≠
        (atmCfgOf atm w k.1).workTapePos ⟨pathVal ((p.drop B).take (tapeBitsOf kT)), hti⟩ := by
      intro heq; apply hlhs.2.2.1
      simp only [dlAnyHeadCell_def, DLConcept.eval_bigOr, List.mem_map, List.mem_range]
      refine ⟨_, ⟨pathVal ((p.drop B).take (tapeBitsOf kT)), hti, rfl⟩,
        (leaf_tapeMatch_iff hm hti hx hlen).mpr rfl,
        (leaf_headMatch_iff hm hB hS hSB hti hx hlen).mpr ?_⟩
      have h1 := (pos_bound_atm atm w hB hS hSB k.1
        ⟨pathVal ((p.drop B).take (tapeBitsOf kT)), hti⟩).2.2
      omega
    cases hw : ((atm.action qS (atmCfgOf atm w k.1).inputSymbol
        (atmCfgOf atm w k.1).workTapeSymbols b).workTapes
        ⟨pathVal ((p.drop B).take (tapeBitsOf kT)), hti⟩).1 with
    | none => rw [hw] at hcb; exact hcb
    | some sym => rw [hw] at hcb; dsimp only at hcb; rwa [Function.update_of_ne hne] at hcb
  · obtain ⟨k, p, hx, hlen⟩ := of_lev hm le_rfl hlhs.1
    have hhm := (leaf_headMatch_iff hm hB hS hSB hi hx hlen).mp hlhs.2.1
    have htm := (leaf_tapeMatch_iff hm hi hx hlen).mp hlhs.2.2.1
    have hrs := (acc_read hm hi hs hx).mp hlhs.2.2.2.1
    have hslot : p.getD (B + tapeBitsOf kT) false = false := by
      cases h : p.getD (B + tapeBitsOf kT) false
      · rfl
      · exact absurd ((acc_addr hm (by omega) hx).mpr ⟨by omega, h⟩) hlhs.2.2.2.2
    rw [dlBitLit_eval, acc_cur hm hx]
    have hcb : cfgLeafBit (atmCfgOf atm w k.1) B p = symBit s false := by
      dsimp only [cfgLeafBit_def]; simp only [htm, hi, ↓reduceDIte]
      have hcell : ((pathVal (p.take B) : ℤ) - (2 ^ (B - 1) : ℕ)) =
          (atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ := by
        rw [hhm]; exact (pos_bound_atm atm w hB hS hSB k.1 ⟨i, hi⟩).2.2
      rw [hcell, ← hrs, hslot]
    simp [hlen, hcb]
  · obtain ⟨k, p, hx, hlen⟩ := of_lev hm le_rfl hlhs.1
    have hhm := (leaf_headMatch_iff hm hB hS hSB hi hx hlen).mp hlhs.2.1
    have htm := (leaf_tapeMatch_iff hm hi hx hlen).mp hlhs.2.2.1
    have hrs := (acc_read hm hi hs hx).mp hlhs.2.2.2.1
    have hslot : p.getD (B + tapeBitsOf kT) false = true :=
      ((acc_addr hm (by omega) hx).mp hlhs.2.2.2.2).2
    rw [dlBitLit_eval, acc_cur hm hx]
    have hcb : cfgLeafBit (atmCfgOf atm w k.1) B p = symBit s true := by
      dsimp only [cfgLeafBit_def]; simp only [htm, hi, ↓reduceDIte]
      have hcell : ((pathVal (p.take B) : ℤ) - (2 ^ (B - 1) : ℕ)) =
          (atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ := by
        rw [hhm]; exact (pos_bound_atm atm w hB hS hSB k.1 ⟨i, hi⟩).2.2
      rw [hcell, ← hrs, hslot]
    simp [hlen, hcb]
  · obtain ⟨k, p, hx, hlen⟩ := of_lev hm le_rfl hlhs.1
    have hhm := (leaf_headMatch_iff hm hB hS hSB hi hx hlen).mp hlhs.2.1
    have htm := (leaf_tapeMatch_iff hm hi hx hlen).mp hlhs.2.2.1
    obtain ⟨b, qS, hex, hst, hws⟩ := (acc_write hm hi hs hx).mp hlhs.2.2.2.1
    have hslot : p.getD (B + tapeBitsOf kT) false = false := by
      cases h : p.getD (B + tapeBitsOf kT) false
      · rfl
      · exact absurd ((acc_addr hm (by omega) hx).mpr ⟨by omega, h⟩) hlhs.2.2.2.2
    have hnc := cloning_not_exec atm w hex
    rw [dlBitLit_eval, acc_exp hm hx]
    have hcb : atmExpBit atm w B k p = symBit s false := by
      simp only [atmExpBit_def, hnc, Bool.false_eq_true, ↓reduceIte, hex]
      have hcfg1 := atmCfgOf_append_singleton atm w k.1 b hst
      rw [hcfg1]; dsimp only [cfgLeafBit_def, Action.apply]; simp only [htm, hi, ↓reduceDIte]
      have hcell : ((pathVal (p.take B) : ℤ) - (2 ^ (B - 1) : ℕ)) =
          (atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ := by
        rw [hhm]; exact (pos_bound_atm atm w hB hS hSB k.1 ⟨i, hi⟩).2.2
      rw [hcell, hslot]
      cases hw : ((atm.action qS (atmCfgOf atm w k.1).inputSymbol
          (atmCfgOf atm w k.1).workTapeSymbols b).workTapes ⟨i, hi⟩).1 with
      | none => rw [hw] at hws; simp only [Option.getD_none] at hws; rw [← hws]
      | some sym =>
        rw [hw] at hws; simp only [Option.getD_some] at hws
        dsimp only; rw [Function.update_self, ← hws]
    simp [hlen, hcb]
  · obtain ⟨k, p, hx, hlen⟩ := of_lev hm le_rfl hlhs.1
    have hhm := (leaf_headMatch_iff hm hB hS hSB hi hx hlen).mp hlhs.2.1
    have htm := (leaf_tapeMatch_iff hm hi hx hlen).mp hlhs.2.2.1
    obtain ⟨b, qS, hex, hst, hws⟩ := (acc_write hm hi hs hx).mp hlhs.2.2.2.1
    have hslot : p.getD (B + tapeBitsOf kT) false = true :=
      ((acc_addr hm (by omega) hx).mp hlhs.2.2.2.2).2
    have hnc := cloning_not_exec atm w hex
    rw [dlBitLit_eval, acc_exp hm hx]
    have hcb : atmExpBit atm w B k p = symBit s true := by
      simp only [atmExpBit_def, hnc, Bool.false_eq_true, ↓reduceIte, hex]
      have hcfg1 := atmCfgOf_append_singleton atm w k.1 b hst
      rw [hcfg1]; dsimp only [cfgLeafBit_def, Action.apply]; simp only [htm, hi, ↓reduceDIte]
      have hcell : ((pathVal (p.take B) : ℤ) - (2 ^ (B - 1) : ℕ)) =
          (atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ := by
        rw [hhm]; exact (pos_bound_atm atm w hB hS hSB k.1 ⟨i, hi⟩).2.2
      rw [hcell, hslot]
      cases hw : ((atm.action qS (atmCfgOf atm w k.1).inputSymbol
          (atmCfgOf atm w k.1).workTapeSymbols b).workTapes ⟨i, hi⟩).1 with
      | none => rw [hw] at hws; simp only [Option.getD_none] at hws; rw [← hws]
      | some sym =>
        rw [hw] at hws; simp only [Option.getD_some] at hws
        dsimp only; rw [Function.update_self, ← hws]
    simp [hlen, hcb]

private theorem sat_headUpd (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree)
    {S : ℕ} (hB : 2 ≤ B) (hS : atm.toPTM.toNTM.RunsInSpace w S) (hSB : S + 2 ≤ 2 ^ (B - 1)) :
    ∀ g ∈ atmHeadUpdGCIs (compileATM atm eS) B mod, ∀ x, g.1.eval I x → g.2.eval I x := by
  intro g hg x hlhs
  simp only [atmHeadUpdGCIs_def, compileATM_def, List.mem_flatMap, List.mem_range, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  obtain ⟨i, hi, (rfl | rfl) | ⟨d, hd, hlist⟩⟩ := hg <;> try dsimp only [DLConcept.eval_eq1,
    DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
    DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8] at hlhs ⊢
  · obtain ⟨k, hx⟩ := of_cfg hm hlhs
    exact (acc_carry hm hi le_rfl hx).mpr ⟨rfl, natCarryBit_B _ _⟩
  · obtain ⟨k, hx⟩ := of_cfg hm hlhs
    exact (acc_borrow hm hi le_rfl hx).mpr ⟨rfl, natBorrowBit_B _ _⟩
  · have hNextPos : ∀ {k : ATMCfgKey} {b qS mv}, (atmCfgOf atm w k.1).state = some qS →
        mv = signIdx ((atm.action qS (atmCfgOf atm w k.1).inputSymbol
          (atmCfgOf atm w k.1).workTapeSymbols b).workTapes ⟨i, hi⟩).2 →
        ((atmCfgOf atm w (k.1 ++ [b])).workTapePos ⟨i, hi⟩ + ((2 ^ (B - 1) : ℕ) : ℤ)).toNat =
          (match mv with
            | 0 => ((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
                ((2 ^ (B - 1) : ℕ) : ℤ)).toNat - 1
            | 1 => ((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
                ((2 ^ (B - 1) : ℕ) : ℤ)).toNat
            | _ => ((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
                ((2 ^ (B - 1) : ℕ) : ℤ)).toNat + 1) := by
      intro k b qS mv hst hmv
      have hwp : (atmCfgOf atm w (k.1 ++ [b])).workTapePos ⟨i, hi⟩ =
          (atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
            ((atm.action qS (atmCfgOf atm w k.1).inputSymbol
              (atmCfgOf atm w k.1).workTapeSymbols b).workTapes ⟨i, hi⟩).2 := by
        rw [atmCfgOf_append_singleton atm w k.1 b hst]; rfl
      have hbnd := pos_bound_atm atm w hB hS hSB k.1 ⟨i, hi⟩
      rw [hwp]
      cases hdir : ((atm.action qS (atmCfgOf atm w k.1).inputSymbol
        (atmCfgOf atm w k.1).workTapeSymbols b).workTapes ⟨i, hi⟩).2 with
      | neg =>
        rw [hdir] at hmv; dsimp only [signIdx_eq1, signIdx_eq2, signIdx_eq3] at hmv; subst hmv
        have hneg : ((SignType.neg : SignType) : ℤ) = -1 := rfl
        rw [hneg]; simp only; omega
      | zero => rw [hdir] at hmv; dsimp only [signIdx_eq1, signIdx_eq2,
        signIdx_eq3] at hmv; subst hmv; simp
      | pos =>
        rw [hdir] at hmv; dsimp only [signIdx_eq1, signIdx_eq2, signIdx_eq3] at hmv; subst hmv
        have hpos : ((SignType.pos : SignType) : ℤ) = 1 := rfl
        rw [hpos]; simp only; omega
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8] at hlhs ⊢
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      rw [acc_carry hm hi (by omega) hx, natCarryBit_step hd]
      exact ⟨rfl, by
        rw [(acc_wh hm (by omega) hi hd hx).mp hlhs.2.1,
          ((acc_carry hm hi (by omega) hx).mp hlhs.2.2).2]; rfl⟩
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      rw [acc_carry hm hi (by omega) hx, natCarryBit_step hd, Bool.and_eq_true]
      rintro ⟨_, h1, _⟩; exact hlhs.2 ((acc_wh hm (by omega) hi hd hx).mpr h1)
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      rw [acc_carry hm hi (by omega) hx, natCarryBit_step hd, Bool.and_eq_true]
      rintro ⟨_, _, h2⟩; exact hlhs.2 ((acc_carry hm hi (by omega) hx).mpr ⟨rfl, h2⟩)
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      have hwh : msbBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
          ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) d = false := by
        cases h : msbBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
            ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) d
        · rfl
        · exact absurd ((acc_wh hm (by omega) hi hd hx).mpr h) hlhs.2.1
      rw [acc_borrow hm hi (by omega) hx, natBorrowBit_step hd]
      exact ⟨rfl, by rw [hwh, ((acc_borrow hm hi (by omega) hx).mp hlhs.2.2).2]; rfl⟩
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      rw [acc_borrow hm hi (by omega) hx, natBorrowBit_step hd, Bool.and_eq_true, Bool.not_eq_true']
      rintro ⟨_, h1, _⟩
      have h2 := (acc_wh hm (by omega) hi hd hx).mp hlhs.2; rw [h1] at h2; cases h2
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      rw [acc_borrow hm hi (by omega) hx, natBorrowBit_step hd, Bool.and_eq_true]
      rintro ⟨_, _, h2⟩; exact hlhs.2 ((acc_borrow hm hi (by omega) hx).mpr ⟨rfl, h2⟩)
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      obtain ⟨_, b, qS, hex, hst, hmv⟩ := (acc_move hm hi (by omega) hx).mp hlhs.2.1
      have hwh := (acc_wh hm (by omega) hi hd hx).mp hlhs.2.2
      rw [acc_nwh hm (by omega) hi hd hx]
      exact ⟨rfl, b, qS, hex, hst, by rw [hNextPos hst hmv]; exact hwh⟩
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      obtain ⟨_, b, qS, hex, hst, hmv⟩ := (acc_move hm hi (by omega) hx).mp hlhs.2.1
      simp only [acc_nwh hm (by omega) hi hd hx]
      rintro ⟨_, b', qS', hex', hst', hbit⟩
      rw [hex] at hex'; cases hex'; rw [hst] at hst'; cases hst'; rw [hNextPos hst hmv] at hbit
      exact hlhs.2.2 ((acc_wh hm (by omega) hi hd hx).mpr hbit)
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      obtain ⟨_, b, qS, hex, hst, hmv⟩ := (acc_move hm hi (by omega) hx).mp hlhs.2.1
      have hwh := (acc_wh hm (by omega) hi hd hx).mp hlhs.2.2.1
      have hnc : natCarryBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
          ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) (d + 1) = false := by
        cases hc : natCarryBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
            ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) (d + 1)
        · rfl
        · exact absurd ((acc_carry hm hi (by omega) hx).mpr ⟨rfl, hc⟩) hlhs.2.2.2
      rw [acc_nwh hm (by omega) hi hd hx]; refine ⟨rfl, b, qS, hex, hst, ?_⟩
      rw [hNextPos hst hmv]; simp only; rw [msbBit_succ_iff hd, hwh, hnc]; rfl
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      obtain ⟨_, b, qS, hex, hst, hmv⟩ := (acc_move hm hi (by omega) hx).mp hlhs.2.1
      have hwh : msbBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
          ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) d = false := by
        cases h : msbBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
            ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) d
        · rfl
        · exact absurd ((acc_wh hm (by omega) hi hd hx).mpr h) hlhs.2.2.1
      have hc := ((acc_carry hm hi (by omega) hx).mp hlhs.2.2.2).2
      rw [acc_nwh hm (by omega) hi hd hx]; refine ⟨rfl, b, qS, hex, hst, ?_⟩
      rw [hNextPos hst hmv]; simp only; rw [msbBit_succ_iff hd, hwh, hc]; rfl
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      obtain ⟨_, b, qS, hex, hst, hmv⟩ := (acc_move hm hi (by omega) hx).mp hlhs.2.1
      have hwh := (acc_wh hm (by omega) hi hd hx).mp hlhs.2.2.1
      have hc := ((acc_carry hm hi (by omega) hx).mp hlhs.2.2.2).2
      simp only [acc_nwh hm (by omega) hi hd hx]
      rintro ⟨_, b', qS', hex', hst', hbit⟩
      rw [hex] at hex'; cases hex'; rw [hst] at hst'; cases hst'
      rw [hNextPos hst hmv] at hbit; simp only at hbit
      rw [msbBit_succ_iff hd, hwh, hc] at hbit; cases hbit
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      obtain ⟨_, b, qS, hex, hst, hmv⟩ := (acc_move hm hi (by omega) hx).mp hlhs.2.1
      have hwh : msbBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
          ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) d = false := by
        cases h : msbBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
            ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) d
        · rfl
        · exact absurd ((acc_wh hm (by omega) hi hd hx).mpr h) hlhs.2.2.1
      have hnc : natCarryBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
          ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) (d + 1) = false := by
        cases hc : natCarryBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
            ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) (d + 1)
        · rfl
        · exact absurd ((acc_carry hm hi (by omega) hx).mpr ⟨rfl, hc⟩) hlhs.2.2.2
      simp only [acc_nwh hm (by omega) hi hd hx]
      rintro ⟨_, b', qS', hex', hst', hbit⟩
      rw [hex] at hex'; cases hex'; rw [hst] at hst'; cases hst'
      rw [hNextPos hst hmv] at hbit; simp only at hbit
      rw [msbBit_succ_iff hd, hwh, hnc] at hbit; cases hbit
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      obtain ⟨_, b, qS, hex, hst, hmv⟩ := (acc_move hm hi (by omega) hx).mp hlhs.2.1
      have hwh := (acc_wh hm (by omega) hi hd hx).mp hlhs.2.2.1
      have hnb : natBorrowBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
          ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) (d + 1) = false := by
        cases hb : natBorrowBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
            ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) (d + 1)
        · rfl
        · exact absurd ((acc_borrow hm hi (by omega) hx).mpr ⟨rfl, hb⟩) hlhs.2.2.2
      rw [acc_nwh hm (by omega) hi hd hx]; refine ⟨rfl, b, qS, hex, hst, ?_⟩
      rw [hNextPos hst hmv]; simp only
      rw [msbBit_pred_iff (pos_bound_atm atm w hB hS hSB k.1 ⟨i, hi⟩).1 hd, hwh, hnb]; rfl
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      obtain ⟨_, b, qS, hex, hst, hmv⟩ := (acc_move hm hi (by omega) hx).mp hlhs.2.1
      have hwh : msbBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
          ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) d = false := by
        cases h : msbBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
            ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) d
        · rfl
        · exact absurd ((acc_wh hm (by omega) hi hd hx).mpr h) hlhs.2.2.1
      have hb := ((acc_borrow hm hi (by omega) hx).mp hlhs.2.2.2).2
      rw [acc_nwh hm (by omega) hi hd hx]; refine ⟨rfl, b, qS, hex, hst, ?_⟩
      rw [hNextPos hst hmv]; simp only
      rw [msbBit_pred_iff (pos_bound_atm atm w hB hS hSB k.1 ⟨i, hi⟩).1 hd, hwh, hb]; rfl
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      obtain ⟨_, b, qS, hex, hst, hmv⟩ := (acc_move hm hi (by omega) hx).mp hlhs.2.1
      have hwh := (acc_wh hm (by omega) hi hd hx).mp hlhs.2.2.1
      have hb := ((acc_borrow hm hi (by omega) hx).mp hlhs.2.2.2).2
      simp only [acc_nwh hm (by omega) hi hd hx]
      rintro ⟨_, b', qS', hex', hst', hbit⟩
      rw [hex] at hex'; cases hex'; rw [hst] at hst'; cases hst'
      rw [hNextPos hst hmv] at hbit; simp only at hbit
      rw [msbBit_pred_iff (pos_bound_atm atm w hB hS hSB k.1 ⟨i, hi⟩).1 hd, hwh, hb] at hbit
      cases hbit
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      obtain ⟨_, b, qS, hex, hst, hmv⟩ := (acc_move hm hi (by omega) hx).mp hlhs.2.1
      have hwh : msbBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
          ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) d = false := by
        cases h : msbBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
            ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) d
        · rfl
        · exact absurd ((acc_wh hm (by omega) hi hd hx).mpr h) hlhs.2.2.1
      have hnb : natBorrowBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
          ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) (d + 1) = false := by
        cases hb : natBorrowBit B (((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩ +
            ((2 ^ (B - 1) : ℕ) : ℤ)).toNat) (d + 1)
        · rfl
        · exact absurd ((acc_borrow hm hi (by omega) hx).mpr ⟨rfl, hb⟩) hlhs.2.2.2
      simp only [acc_nwh hm (by omega) hi hd hx]
      rintro ⟨_, b', qS', hex', hst', hbit⟩
      rw [hex] at hex'; cases hex'; rw [hst] at hst'; cases hst'
      rw [hNextPos hst hmv] at hbit; simp only at hbit
      rw [msbBit_pred_iff (pos_bound_atm atm w hB hS hSB k.1 ⟨i, hi⟩).1 hd, hwh, hnb] at hbit
      cases hbit
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      have hcl := (acc_clone hm hx).mp hlhs.2.1
      have hwh := (acc_wh hm (by omega) hi hd hx).mp hlhs.2.2
      rw [hm.modSpec.stepAll_iff _ x hlhs.1]; intro v hstep; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨k', hnext, hv⟩ := hm.cfgStep_all x k hx v hstep
      rw [acc_wh hm (by omega) hi hd hv, next_coins_of_cloning atm w hcl hnext]; exact hwh
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      have hcl := (acc_clone hm hx).mp hlhs.2.1
      have hnwh := mt (acc_wh hm (by omega) hi hd hx).mpr hlhs.2.2
      rw [hm.modSpec.stepAll_iff _ x hlhs.1]; intro v hstep; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨k', hnext, hv⟩ := hm.cfgStep_all x k hx v hstep
      rw [acc_wh hm (by omega) hi hd hv, next_coins_of_cloning atm w hcl hnext]; exact hnwh
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      obtain ⟨_, b, qS, hex, hst, hbit⟩ := (acc_nwh hm (by omega) hi hd hx).mp hlhs.2.2
      rw [hm.modSpec.stepAll_iff _ x hlhs.1]; intro v hstep; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨k', hnext, hv⟩ := hm.cfgStep_all x k hx v hstep
      have hk' := next_eq_of_exec atm w hex hnext; subst hk'
      exact (acc_wh hm (by omega) hi hd hv).mpr hbit
    · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      have ⟨b, hex⟩ : ∃ b, atmExecBranch atm w k = some b := by
        rcases hlhs.2.1 with h | h
        · exact ⟨false, (acc_exec hm hx).mp h⟩
        · exact ⟨true, (acc_exec hm hx).mp h⟩
      obtain ⟨qS, hst⟩ := state_some_of_exec atm w hex
      rw [hm.modSpec.stepAll_iff _ x hlhs.1]; intro v hstep; dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
      obtain ⟨k', hnext, hv⟩ := hm.cfgStep_all x k hx v hstep
      have hk' := next_eq_of_exec atm w hex hnext; subst hk'
      rw [acc_wh hm (by omega) hi hd hv]
      intro hbit; exact hlhs.2.2 ((acc_nwh hm (by omega) hi hd hx).mpr ⟨rfl, b, qS, hex, hst, hbit⟩)

private theorem sat_mode_row (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree) :
    (∀ g ∈ atmModeGCIs (compileATM atm eS) mod, ∀ x, g.1.eval I x → g.2.eval I x) ∧
    (∀ g ∈ atmRowGCIs (compileATM atm eS) mod, ∀ x, g.1.eval I x → g.2.eval I x) := by
  constructor
  · intro g hg x hlhs
    simp only [atmModeGCIs_def, List.mem_flatMap, List.mem_range] at hg; obtain ⟨q, hq, hif⟩ := hg
    change q < numStates at hq
    have huEq : (compileATM atm eS).isUniv.getD q false = atm.universal (eS.symm ⟨q, hq⟩) := by
      simp [compileATM_def, List.getD_eq_getElem?_getD, hq]
    split_ifs at hif with hu
    · rw [huEq] at hu
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hif
      rcases hif with (rfl | rfl) | ⟨o, ho, rfl⟩ <;> dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8] at hlhs ⊢
      · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
        have hfr := (acc_fresh hm hx).mp hlhs.2.1
        have hst := (acc_state hm (le_of_lt hq) hx).mp hlhs.2.2
        have hst_eq : (atmCfgOf atm w k.1).state = some (eS.symm ⟨q, hq⟩) := by
          cases hs0 : (atmCfgOf atm w k.1).state with
          | none => rw [hs0] at hst; dsimp only at hst; omega
          | some qS =>
            rw [hs0] at hst; dsimp only at hst
            have : eS qS = ⟨q, hq⟩ := Fin.ext hst.2.symm
            rw [← this]; simp
        rw [acc_clone hm hx]; dsimp only [atmIsCloning_def]; rw [hst_eq, hfr.2]; exact hu
      · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
        have hcl := (acc_clone hm hx).mp hlhs.2.1
        have hst := (acc_state hm (le_of_lt hq) hx).mp hlhs.2.2
        have hst_eq : (atmCfgOf atm w k.1).state = some (eS.symm ⟨q, hq⟩) := by
          cases hs0 : (atmCfgOf atm w k.1).state with
          | none => rw [hs0] at hst; dsimp only at hst; omega
          | some qS =>
            rw [hs0] at hst; dsimp only at hst
            have : eS qS = ⟨q, hq⟩ := Fin.ext hst.2.symm
            rw [← this]; simp
        constructor
        · rw [hm.modSpec.stepEx_iff _ x hlhs.1]
          obtain ⟨v, hstep, hv⟩ := hm.cfgStep_ex x k hx (k.1, some false) (Or.inl ⟨hcl, Or.inl rfl⟩)
          refine ⟨v, hstep, (acc_cfg hm hv).mpr rfl, (acc_state hm (le_of_lt hq) hv).mpr hst,
            (acc_exec hm hv).mpr ?_⟩
          dsimp only [atmExecBranch_def]; rw [hst_eq]; simp [hu]
        · rw [hm.modSpec.stepEx_iff _ x hlhs.1]
          obtain ⟨v, hstep, hv⟩ := hm.cfgStep_ex x k hx (k.1, some true) (Or.inl ⟨hcl, Or.inr rfl⟩)
          refine ⟨v, hstep, (acc_cfg hm hv).mpr rfl, (acc_state hm (le_of_lt hq) hv).mpr hst,
            (acc_exec hm hv).mpr ?_⟩
          dsimp only [atmExecBranch_def]; rw [hst_eq]; simp [hu]
      · obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
        have hcl := (acc_clone hm hx).mp hlhs.2.1
        have hout := (acc_out hm ho hx).mp hlhs.2.2
        rw [hm.modSpec.stepAll_iff _ x hlhs.1]; intro v hstep; dsimp only [DLConcept.eval_eq1,
          DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
          DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8]
        obtain ⟨k', hnext, hv⟩ := hm.cfgStep_all x k hx v hstep
        rw [acc_out hm ho hv, next_coins_of_cloning atm w hcl hnext]; exact hout
    · rw [huEq] at hu
      have huf : atm.universal (eS.symm ⟨q, hq⟩) = false := by
        cases h : atm.universal (eS.symm ⟨q, hq⟩)
        · rfl
        · exact absurd h hu
      simp only [List.mem_singleton] at hif; subst hif
      dsimp only [DLConcept.eval_eq1, DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4,
        DLConcept.eval_eq5, DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8] at hlhs ⊢
      obtain ⟨k, hx⟩ := of_cfg hm hlhs.1
      have hfr := (acc_fresh hm hx).mp hlhs.2.1
      have hst := (acc_state hm (le_of_lt hq) hx).mp hlhs.2.2
      have hst_eq : (atmCfgOf atm w k.1).state = some (eS.symm ⟨q, hq⟩) := by
        cases hs0 : (atmCfgOf atm w k.1).state with
        | none => rw [hs0] at hst; dsimp only at hst; omega
        | some qS =>
          rw [hs0] at hst; dsimp only at hst
          have : eS qS = ⟨q, hq⟩ := Fin.ext hst.2.symm
          rw [← this]; simp
      have hex : atmExecBranch atm w k = some (atmExistBranch atm (atmCfgOf atm w k.1)) := by
        dsimp only [atmExecBranch_def]; rw [hst_eq, hfr.2]; simp [huf]
      simp only [acc_exec hm hx, hex]
      cases atmExistBranch atm (atmCfgOf atm w k.1) <;> simp
  · intro g hg x hlhs
    simp only [atmRowGCIs_def, List.mem_flatMap] at hg; obtain ⟨row, hrow_mem, hmem⟩ := hg
    obtain ⟨qS, hrow_q, hrow_out, hrow_in, _, hrow_br⟩ := atm_row_spec atm eS row hrow_mem
    have hrow_idx_lt : row.rowIdx < (compileATM atm eS).rows.length :=
      ((compileATM_valid atm eS).2.2 row hrow_mem).1
    have hmem_branch :
        g = (DLConcept.bigAnd ([.atom dCfg, .atom (dState row.q), .atom (dOut row.out),
              .atom (dCurInSym row.inSym)] ++
              (List.range kT).map fun i => .atom (dReadSym i (row.wReads.getD i 0))),
            .atom (dRow row.rowIdx)) ∨
        ∃ b : Bool,
          g = (.and (.atom (dRow row.rowIdx)) (.atom (dExec b)),
                .and (mod.stepEx (.and (.atom dCfg) (.and (.atom (dState (row.nextQ b)))
                  (.and (.atom (dOut (row.nextOut b))) (.atom dFresh)))))
                (.atom (dInMove (row.inMove b)))) ∨
          ∃ i < kT,
            g = (.and (.atom (dRow row.rowIdx)) (.atom (dExec b)),
                  .atom (dWriteSym i ((row.wWrites b).getD i 0))) ∨
            g = (.and (.atom (dRow row.rowIdx)) (.atom (dExec b)),
                  .atom (dMove i ((row.wMoves b).getD i 1))) := by
      simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with (rfl | rfl | ⟨i, hi, rfl | rfl⟩) | (rfl | ⟨i, hi, rfl | rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨false, Or.inl rfl⟩
      · exact Or.inr ⟨false, Or.inr ⟨i, hi, Or.inl rfl⟩⟩
      · exact Or.inr ⟨false, Or.inr ⟨i, hi, Or.inr rfl⟩⟩
      · exact Or.inr ⟨true, Or.inl rfl⟩
      · exact Or.inr ⟨true, Or.inr ⟨i, hi, Or.inl rfl⟩⟩
      · exact Or.inr ⟨true, Or.inr ⟨i, hi, Or.inr rfl⟩⟩
    rcases hmem_branch with rfl | ⟨b, hb_case⟩
    · dsimp only [DLConcept.eval_eq1, DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4,
        DLConcept.eval_eq5, DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8] at hlhs ⊢
      simp only [DLConcept.eval_bigAnd, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_map, List.mem_range] at hlhs
      have hcfg : I.interp (conceptPred dCfg) [x] := hlhs _ (Or.inl (Or.inl rfl))
      obtain ⟨k, hx⟩ := of_cfg hm hcfg
      have hst := (acc_state hm (by rw [hrow_q]; exact le_of_lt (eS qS).isLt) hx).mp
        (hlhs _ (Or.inl (Or.inr (Or.inl rfl))))
      have hout := (acc_out hm hrow_out hx).mp (hlhs _ (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
      have hin := (acc_curIn hm hrow_in hx).mp (hlhs _ (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
      rw [acc_row hm hrow_idx_lt hx]
      refine ⟨rfl, row, hrow_mem, rfl, hst.2, hout.2, hin.2, fun i hi => ?_⟩
      have hri_lt : row.wReads.getD i 0 < 3 :=
        ((compileATM_valid atm eS).2.2 row hrow_mem).2.2.2.2.1 i hi
      exact (acc_read hm hi hri_lt hx).mp (hlhs _ (Or.inr ⟨i, hi, rfl⟩))
    · have hRowExec : ∀ {y}, I.interp (conceptPred (dRow row.rowIdx)) [y] →
          I.interp (conceptPred (dExec b)) [y] →
          ∃ k, asTree y = some (k, []) ∧ atmExecBranch atm w k = some b ∧
            (atmCfgOf atm w k.1).state = some qS ∧
            row.out = outStatus (atmCfgOf atm w k.1).output ∧
            (atmCfgOf atm w k.1).inputSymbol = idxToOptBool row.inSym ∧
            (atmCfgOf atm w k.1).workTapeSymbols =
              fun i => idxToOptBool (row.wReads.getD i.val 0) := by
        intro y hr hex_y
        cases hy : asTree y with
        | none => exact absurd hr ((hm.nontree_false y hy).2.2.2 row.rowIdx)
        | some kp =>
          rcases kp with ⟨k, p⟩
          obtain ⟨rfl, r, hr_mem, hr_idx, hr_q, hr_out, hr_in, hr_w⟩ :=
            (acc_row hm hrow_idx_lt hy).mp hr
          have hreq := compileATM_row_eq_of_rowIdx atm eS hrow_mem hr_mem hr_idx.symm; subst hreq
          have hex_k := (acc_exec hm hy).mp hex_y
          have hst_k : (atmCfgOf atm w k.1).state = some qS := by
            cases hs0 : (atmCfgOf atm w k.1).state with
            | none =>
              rw [hs0] at hr_q; dsimp only at hr_q; rw [hrow_q] at hr_q
              have := (eS qS).isLt; omega
            | some qS' =>
              rw [hs0] at hr_q; dsimp only at hr_q; rw [hrow_q] at hr_q
              exact congrArg some (eS.injective (Fin.ext hr_q)).symm
          have hin_sym : (atmCfgOf atm w k.1).inputSymbol = idxToOptBool row.inSym := by
            rw [hr_in, ← optBoolIdx_inputSymbol, idxToOptBool_optBoolIdx]
          have hw_sym : (atmCfgOf atm w k.1).workTapeSymbols =
              fun i => idxToOptBool (row.wReads.getD i.val 0) := by
            funext i; dsimp only [Cfg.workTapeSymbols]
            rw [hr_w i.val i.isLt, idxToOptBool_optBoolIdx]
          exact ⟨k, rfl, hex_k, hst_k, hr_out, hin_sym, hw_sym⟩
      rcases hb_case with rfl | ⟨i, hi, rfl | rfl⟩ <;> dsimp only [DLConcept.eval_eq1,
        DLConcept.eval_eq2, DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5,
        DLConcept.eval_eq6, DLConcept.eval_eq7, DLConcept.eval_eq8] at hlhs ⊢
      · obtain ⟨k, hx, hex_k, hst_k, hr_out, hin_sym, hw_sym⟩ := hRowExec hlhs.1 hlhs.2
        have hbr := hrow_br b; rw [← hin_sym, ← hw_sym] at hbr
        have hval_br := ((compileATM_valid atm eS).2.2 row hrow_mem).2.2.2.2.2 b
        have hcfg_x : I.interp (conceptPred dCfg) [x] := (acc_cfg hm hx).mpr rfl
        have hstep_cfg := atmCfgOf_append_singleton atm w k.1 b hst_k
        constructor
        · rw [hm.modSpec.stepEx_iff _ x hcfg_x]
          obtain ⟨v, hstep, hv⟩ := hm.cfgStep_ex x k hx (k.1 ++ [b], none) (Or.inr ⟨b, hex_k, rfl⟩)
          refine ⟨v, hstep, (acc_cfg hm hv).mpr rfl, ?_, ?_, (acc_fresh hm hv).mpr ⟨rfl, rfl⟩⟩
          · dsimp only [DLConcept.eval_eq1, DLConcept.eval_eq2, DLConcept.eval_eq3,
              DLConcept.eval_eq4, DLConcept.eval_eq5, DLConcept.eval_eq6, DLConcept.eval_eq7,
              DLConcept.eval_eq8]
            rw [acc_state hm (compileATM_nextQ_le atm eS row hrow_mem b) hv]
            exact ⟨rfl, by rw [hstep_cfg]; exact hbr.1⟩
          · dsimp only [DLConcept.eval_eq1, DLConcept.eval_eq2, DLConcept.eval_eq3,
              DLConcept.eval_eq4, DLConcept.eval_eq5, DLConcept.eval_eq6, DLConcept.eval_eq7,
              DLConcept.eval_eq8]
            rw [acc_out hm hval_br.1 hv]
            exact ⟨rfl, by
              rw [hstep_cfg, hbr.2.1, hr_out]; exact (outStatus_append _ _).symm⟩
        · exact (acc_inMove hm hval_br.2.1 hx).mpr ⟨rfl, b, qS, hex_k, hst_k, hbr.2.2.1⟩
      · obtain ⟨k, hx, hex_k, hst_k, _, hin_sym, hw_sym⟩ := hRowExec hlhs.1 hlhs.2
        have hbr := hrow_br b; rw [← hin_sym, ← hw_sym] at hbr
        have hval_br := ((compileATM_valid atm eS).2.2 row hrow_mem).2.2.2.2.2 b
        rw [acc_write hm hi (hval_br.2.2.1 i hi) hx]; refine ⟨b, qS, hex_k, hst_k, ?_⟩
        have h1 := hbr.2.2.2.1 ⟨i, hi⟩
        have h2 : idxToOptBool (row.wReads.getD i 0) =
            (atmCfgOf atm w k.1).workTapes ⟨i, hi⟩ ((atmCfgOf atm w k.1).workTapePos ⟨i, hi⟩) :=
          (congrFun hw_sym ⟨i, hi⟩).symm
        rwa [h2] at h1
      · obtain ⟨k, hx, hex_k, hst_k, _, hin_sym, hw_sym⟩ := hRowExec hlhs.1 hlhs.2
        have hbr := hrow_br b; rw [← hin_sym, ← hw_sym] at hbr
        have hval_br := ((compileATM_valid atm eS).2.2 row hrow_mem).2.2.2.2.2 b
        exact (acc_move hm hi (hval_br.2.2.2 i hi) hx).mpr
          ⟨rfl, b, qS, hex_k, hst_k, hbr.2.2.2.2 ⟨i, hi⟩⟩

end Accessors

/-- **Shared Faithful ATM Model Satisfaction Theorem**:
Any interpretation `I` satisfying `ATMModelSpec` satisfies all 9 GCI blocks of
`atmDLGCIs (compileATM atm eS) w.length B mod`. -/
theorem atmModel_satisfies_atmDLGCIs {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) {B S : ℕ} (hB : 2 ≤ B)
    (hS : atm.toPTM.toNTM.RunsInSpace w S) (hSB : S + 2 ≤ 2 ^ (B - 1))
    {Δ : Type*} (I : Interpretation Δ) (mod : DLMod)
    (CfgStep : Δ → Δ → Prop) (TreeStep : ℕ → Δ → Δ → Prop)
    (asTree : Δ → Option (ATMCfgKey × List Bool))
    (hm : ATMModelSpec atm eS w B I mod CfgStep TreeStep asTree) :
    ∀ g ∈ atmDLGCIs (compileATM atm eS) w.length B mod,
      ∀ x : Δ, g.1.eval I x → g.2.eval I x := by
  have h123 := sat_init_input_read hm hB
  have h45 := sat_tree_headMatch hm hB
  have h6 := sat_leaf hm hB hS hSB
  have h7 := sat_headUpd hm hB hS hSB
  have h89 := sat_mode_row hm
  intro g hg
  have hmem : g ∈ atmDLGCIs (compileATM atm eS) w.length B mod := hg
  simp only [atmDLGCIs_def, List.mem_append] at hmem
  rcases hmem with (((((((hg | hg) | hg) | hg) | hg) | hg) | hg) | hg) | hg
  · exact (h123.1 g hg : ∀ x : Δ, g.1.eval I x → g.2.eval I x)
  · exact h123.2.1 g hg
  · exact h123.2.2 g hg
  · exact h45.1 g hg
  · exact h45.2 g hg
  · exact h6 g hg
  · exact h7 g hg
  · exact h89.1 g hg
  · exact h89.2 g hg

end Papers.arxiv_2203_09361
