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

public import Papers.arxiv_2203_09361.SHDef
import Mathlib.Tactic.Linarith

/-!
# Faithful $\mathcal{SH}$ Tree Model for ATM Reduction

This module proves completeness of the $\mathcal{SH}$ ATM reduction via a faithful tree model
(`SHNode`, `shModel`), proves polynomial encoding size of the resulting $\mathcal{SH}$ eKAB
domains (`sh_domain_enc_poly`), and establishes unconditionally that no polynomial compilation
scheme from $\mathcal{SH}$ eKABs to PDDL with derived predicates preserves plan size polynomially
(`sh_no_poly_compilation`, Theorem 6 of `arXiv:2203.09361` for $\mathcal{SH}$).
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM

/-! ### Faithful $\mathcal{SH}$ Tree Model (Completeness + Always-Consistency) -/

/-- Domain elements of the faithful $\mathcal{SH}$ tree model. -/
inductive SHNode where
  | root
  | tree (k : ATMCfgKey) (p : List Bool)
  | bridge (k k' : ATMCfgKey)
  | tail1 (k : ATMCfgKey) (p : List Bool)
  | tail2 (k : ATMCfgKey) (p : List Bool)
  deriving DecidableEq

instance : Nonempty SHNode := ⟨.root⟩

private noncomputable def shDepth {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (D : ℕ) : SHNode → ℕ
  | .root => 0
  | .tree k p => 1 + 2 * atmStepDepth atm w k + p.length
  | .bridge k _ => 2 + 2 * atmStepDepth atm w k
  | .tail1 k _ => 1 + 2 * atmStepDepth atm w k + D + 1
  | .tail2 k _ => 1 + 2 * atmStepDepth atm w k + D + 2

private def shREdge {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (D : ℕ) : SHNode → SHNode → Prop
  | .root, .tree ([], none) [] => True
  | .tree k p, .tree k' p' =>
      DLATMReach atm w k ∧ k' = k ∧ p.length < D ∧ ∃ b : Bool, p' = p ++ [b]
  | .tree k [], .bridge k1 k2 => DLATMReach atm w k ∧ k1 = k ∧ ATMNext atm w k k2
  | .bridge k1 k2, .tree k' [] => DLATMReach atm w k1 ∧ ATMNext atm w k1 k2 ∧ k' = k2
  | .tree k p, .tail1 k' p' => DLATMReach atm w k ∧ k' = k ∧ p' = p ∧ p.length = D
  | .tail1 k p, .tail2 k' p' => DLATMReach atm w k ∧ k' = k ∧ p' = p ∧ p.length = D
  | _, _ => False

private theorem cId_mod64 (t i : ℕ) (ht : t < 64) : cId t i % 64 = t := by
  dsimp only [cId_def]; omega

private theorem cId_div64 (t i : ℕ) (ht : t < 64) : cId t i / 64 = i := by
  dsimp only [cId_def]; omega

private theorem transGen_head {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) : r a b ∨ ∃ c, r a c ∧ Relation.TransGen r c b := by
  induction h with
  | single h1 => exact Or.inl h1
  | @tail b c _ hbc ih =>
    rcases ih with h1 | ⟨m, ham, hmb⟩
    · exact Or.inr ⟨b, h1, .single hbc⟩
    · exact Or.inr ⟨m, ham, hmb.tail hbc⟩

private theorem shREdge_depth {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (D : ℕ) {a b : SHNode}
    (h : shREdge atm w D a b) :
    shDepth atm w D b = shDepth atm w D a + 1 := by
  cases a with
  | root =>
    cases b with
    | tree k p =>
      cases k with
      | mk cs md =>
        cases cs with
        | nil =>
          cases md with
          | none => cases p with
            | nil => simp [shDepth, atmStepDepth_def, atmUnivCountAux_eq1]
            | cons _ _ => exact False.elim h
          | some _ => exact False.elim h
        | cons _ _ => exact False.elim h
    | _ => exact False.elim h
  | tree k p =>
    cases b with
    | tree k' p' => obtain ⟨_, rfl, _, b0, rfl⟩ := h; simp [shDepth]; omega
    | bridge k1 k2 =>
      cases p with
      | nil => obtain ⟨_, rfl, _⟩ := h; simp [shDepth]; omega
      | cons _ _ => exact False.elim h
    | tail1 k' p' => obtain ⟨_, rfl, rfl, hlen⟩ := h; simp [shDepth, hlen]
    | _ => exact False.elim h
  | bridge k1 k2 =>
    cases b with
    | tree k' p' =>
      cases p' with
      | nil =>
        obtain ⟨_, hnext, rfl⟩ := h
        have hsd := atmStepDepth_next atm w hnext
        simp only [shDepth, List.length_nil]; omega
      | cons _ _ => exact False.elim h
    | _ => exact False.elim h
  | tail1 k p =>
    cases b with
    | tail2 k' p' => obtain ⟨_, rfl, rfl, _⟩ := h; simp [shDepth]
    | _ => exact False.elim h
  | tail2 k p => exact False.elim h

private theorem shREdge_transGen_leaf {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) {D : ℕ} (hD : 0 < D)
    {k : ATMCfgKey} {p : List Bool} (hlen : p.length = D) {z : SHNode}
    (h : Relation.TransGen (shREdge atm w D) (.tree k p) z) :
    z = .tail1 k p ∨ z = .tail2 k p := by
  cases transGen_head h with
  | inl h1 =>
    cases z with
    | tail1 k' p' => obtain ⟨_, rfl, rfl, _⟩ := h1; exact Or.inl rfl
    | tree k' p' => obtain ⟨_, _, hlt, _⟩ := h1; omega
    | bridge k1 k2 =>
      cases p with
      | nil => simp at hlen; omega
      | cons _ _ => exact False.elim h1
    | _ => exact False.elim h1
  | inr h1 =>
    obtain ⟨m, hm1, hm2⟩ := h1
    have hm_eq : m = .tail1 k p := by
      cases m with
      | tail1 k' p' => obtain ⟨_, rfl, rfl, _⟩ := hm1; rfl
      | tree k' p' => obtain ⟨_, _, hlt, _⟩ := hm1; omega
      | bridge k1 k2 =>
        cases p with
        | nil => simp at hlen; omega
        | cons _ _ => exact False.elim hm1
      | _ => exact False.elim hm1
    subst hm_eq
    cases transGen_head hm2 with
    | inl h2 =>
      cases z with
      | tail2 k' p' => obtain ⟨_, rfl, rfl, _⟩ := h2; exact Or.inr rfl
      | _ => exact False.elim h2
    | inr h2 =>
      obtain ⟨m2, hm2a, hm2b⟩ := h2
      have hm2_eq : m2 = .tail2 k p := by
        cases m2 with
        | tail2 k' p' => obtain ⟨_, rfl, rfl, _⟩ := hm2a; rfl
        | _ => exact False.elim hm2a
      subst hm2_eq
      cases transGen_head hm2b with
      | inl h3 => exact False.elim h3
      | inr h3 => obtain ⟨_, h3a, _⟩ := h3; exact False.elim h3a

/-- Canonical $\mathcal{SH}$ tree countermodel witnessing non-acceptance of an ATM on input `w`. -/
noncomputable def shModel {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (goalVal : Prop) : Interpretation SHNode :=
  let D := B + tapeBitsOf kT + 1
  { const := fun _ => .root
    interp := fun pred args =>
      if pred = atmGoalPred then args = [] ∧ goalVal
      else if pred.arity = 1 then
        match args with
        | [x] =>
          if pred.id = cInitRoot then x = .root
          else if pred.id = shCfg0 then
            ∃ k1 k2, x = .bridge k1 k2 ∧ DLATMReach atm w k1 ∧ ATMNext atm w k1 k2
          else if pred.id = shTail1 then
            ∃ k p, x = .tail1 k p ∧ DLATMReach atm w k ∧ p.length = D
          else if pred.id = shTail2 then
            ∃ k p, x = .tail2 k p ∧ DLATMReach atm w k ∧ p.length = D
          else if pred.id = shNotCurBit then
            ∃ k p, x = .tree k p ∧ DLATMReach atm w k ∧ p.length = D ∧
              cfgLeafBit (atmCfgOf atm w k.1) B p = false
          else if pred.id = shNotExpBit then
            ∃ k p, x = .tree k p ∧ DLATMReach atm w k ∧ p.length = D ∧
              atmExpBit atm w B k p = false
          else if pred.id % 64 = 29 then
            let d := pred.id / 64
            ∃ k p, DLATMReach atm w k ∧ p.length = D ∧
              ((x = .tail1 k p ∧ p.getD d false = true) ∨
               (x = .tail2 k p ∧ p.getD d false = false))
          else if pred.id % 64 = 30 then
            let d := pred.id / 64
            ∃ k p, DLATMReach atm w k ∧ p.length = D ∧
              ((x = .tail1 k p ∧ p.getD d false = true) ∨
               (x = .tail2 k p ∧ p.getD d false = false))
          else
            match x with
            | .root =>
              pred.id % 64 = 13 ∧
              let m := (pred.id / 64) / 3
              let s := (pred.id / 64) % 3
              m < w.length + 2 ∧ s = inputSymAt w m
            | .tree k p =>
              DLATMReach atm w k ∧ p.length ≤ D ∧ atmNodeConcept atm eS w B k p pred.id
            | _ => False
        | _ => False
      else if pred.arity = 2 then
        match args with
        | [x, y] =>
          if pred.id = shR then shREdge atm w D x y
          else if pred.id = shT then Relation.TransGen (shREdge atm w D) x y
          else False
        | _ => False
      else False }

/-! ### Helper Evaluation Lemmas for `shModel` -/

private theorem shModel_role_shR {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (goalVal : Prop) (x y : SHNode) :
    (shModel atm eS w B goalVal).interp (rolePred shR) [x, y] ↔
      shREdge atm w (B + tapeBitsOf kT + 1) x y := by
  simp [shModel, rolePred_def, atmGoalPred_def]

private theorem shModel_role_shT {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (goalVal : Prop) (x y : SHNode) :
    (shModel atm eS w B goalVal).interp (rolePred shT) [x, y] ↔
      Relation.TransGen (shREdge atm w (B + tapeBitsOf kT + 1)) x y := by
  simp [shModel, rolePred_def, atmGoalPred_def, shR_def, shT_def]

private theorem shModel_cId_tree_iff {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (goalVal : Prop) {c : ℕ}
    (h0 : c ≠ cInitRoot) (h25 : c % 64 ≠ 25) (h27 : c % 64 ≠ 27) (h28 : c % 64 ≠ 28)
    (h29 : c % 64 ≠ 29) (h30 : c % 64 ≠ 30) (h31 : c % 64 ≠ 31) (h32 : c % 64 ≠ 32)
    (k : ATMCfgKey) (p : List Bool) :
    (shModel atm eS w B goalVal).interp (conceptPred c) [.tree k p] ↔
      DLATMReach atm w k ∧ p.length ≤ B + tapeBitsOf kT + 1 ∧
        atmNodeConcept atm eS w B k p c := by
  have hne25 : c ≠ shCfg0 := fun h => h25 (by rw [h]; decide)
  have hne27 : c ≠ shTail1 := fun h => h27 (by rw [h]; decide)
  have hne28 : c ≠ shTail2 := fun h => h28 (by rw [h]; decide)
  have hne31 : c ≠ shNotCurBit := fun h => h31 (by rw [h]; decide)
  have hne32 : c ≠ shNotExpBit := fun h => h32 (by rw [h]; decide)
  simp [shModel, conceptPred_def, atmGoalPred_def, h0, hne25, hne27, hne28, hne31, hne32, h29, h30]

private theorem shModel_dLevel_iff {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (goalVal : Prop) (d : ℕ) (x : SHNode) :
    (shModel atm eS w B goalVal).interp (conceptPred (dLevel d)) [x] ↔
      ∃ k p, x = .tree k p ∧ DLATMReach atm w k ∧ p.length ≤ B + tapeBitsOf kT + 1 ∧
        p.length = d := by
  have hmod : dLevel d % 64 = 3 := cId_mod64 3 d (by omega)
  have hdiv : dLevel d / 64 = d := cId_div64 3 d (by omega)
  have h0 : dLevel d ≠ cInitRoot := fun h => by rw [h] at hmod; cases hmod
  have h25 : dLevel d ≠ shCfg0 := fun h => by rw [h] at hmod; cases hmod
  have h27 : dLevel d ≠ shTail1 := fun h => by rw [h] at hmod; cases hmod
  have h28 : dLevel d ≠ shTail2 := fun h => by rw [h] at hmod; cases hmod
  have h31 : dLevel d ≠ shNotCurBit := fun h => by rw [h] at hmod; cases hmod
  have h32 : dLevel d ≠ shNotExpBit := fun h => by rw [h] at hmod; cases hmod
  cases x with
  | tree k p =>
    simp only [shModel, conceptPred_def, atmGoalPred_def, PredSym.mk.injEq, Nat.one_ne_zero,
      and_false,
      ↓reduceIte, h0, h25, h27, h28, h31, h32, atmNodeConcept_def, hmod, hdiv]
    constructor
    · rintro ⟨hr, hle, heq, _⟩; exact ⟨k, p, rfl, hr, hle, heq⟩
    · rintro ⟨_, _, h, hr, hle, heq⟩; cases h; exact ⟨hr, hle, heq, by omega⟩
  | _ =>
    simp [shModel, conceptPred_def, atmGoalPred_def, h0, h25, h27, h28, h31, h32, hmod]

private theorem shModel_dAddrBit_tree_iff {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (goalVal : Prop) (d : ℕ) (k : ATMCfgKey) (p : List Bool) :
    (shModel atm eS w B goalVal).interp (conceptPred (dAddrBit d)) [.tree k p] ↔
      DLATMReach atm w k ∧ p.length ≤ B + tapeBitsOf kT + 1 ∧
        d < p.length ∧ p.getD d false = true := by
  have hmod : dAddrBit d % 64 = 4 := cId_mod64 4 d (by omega)
  have hdiv : dAddrBit d / 64 = d := cId_div64 4 d (by omega)
  rw [shModel_cId_tree_iff atm eS w B goalVal (fun h => by rw [h] at hmod; cases hmod)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp [atmNodeConcept_def, hmod, hdiv]

private theorem shModel_shP_iff {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (goalVal : Prop) (d : ℕ) (x : SHNode) :
    (shModel atm eS w B goalVal).interp (conceptPred (shP d)) [x] ↔
      ∃ k p, DLATMReach atm w k ∧ p.length = B + tapeBitsOf kT + 1 ∧
        ((x = .tail1 k p ∧ p.getD d false = true) ∨
         (x = .tail2 k p ∧ p.getD d false = false)) := by
  have hmod : shP d % 64 = 29 := cId_mod64 29 d (by omega)
  have hdiv : shP d / 64 = d := cId_div64 29 d (by omega)
  have h0 : shP d ≠ cInitRoot := fun h => by rw [h] at hmod; cases hmod
  have h25 : shP d ≠ shCfg0 := fun h => by rw [h] at hmod; cases hmod
  have h27 : shP d ≠ shTail1 := fun h => by rw [h] at hmod; cases hmod
  have h28 : shP d ≠ shTail2 := fun h => by rw [h] at hmod; cases hmod
  have h31 : shP d ≠ shNotCurBit := fun h => by rw [h] at hmod; cases hmod
  have h32 : shP d ≠ shNotExpBit := fun h => by rw [h] at hmod; cases hmod
  simp [shModel, conceptPred_def, atmGoalPred_def, h0, h25, h27, h28, h31, h32, hmod, hdiv]

private theorem shModel_shQ_iff {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (goalVal : Prop) (d : ℕ) (x : SHNode) :
    (shModel atm eS w B goalVal).interp (conceptPred (shQ d)) [x] ↔
      ∃ k p, DLATMReach atm w k ∧ p.length = B + tapeBitsOf kT + 1 ∧
        ((x = .tail1 k p ∧ p.getD d false = true) ∨
         (x = .tail2 k p ∧ p.getD d false = false)) := by
  have hmod : shQ d % 64 = 30 := cId_mod64 30 d (by omega)
  have hdiv : shQ d / 64 = d := cId_div64 30 d (by omega)
  have h0 : shQ d ≠ cInitRoot := fun h => by rw [h] at hmod; cases hmod
  have h25 : shQ d ≠ shCfg0 := fun h => by rw [h] at hmod; cases hmod
  have h27 : shQ d ≠ shTail1 := fun h => by rw [h] at hmod; cases hmod
  have h28 : shQ d ≠ shTail2 := fun h => by rw [h] at hmod; cases hmod
  have h31 : shQ d ≠ shNotCurBit := fun h => by rw [h] at hmod; cases hmod
  have h32 : shQ d ≠ shNotExpBit := fun h => by rw [h] at hmod; cases hmod
  simp [shModel, conceptPred_def, atmGoalPred_def, h0, h25, h27, h28, h31, h32, hmod, hdiv]

theorem shModel_satisfies_state_and_tbox {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) {B S : ℕ} (hB : 2 ≤ B)
    (hS : atm.toPTM.toNTM.RunsInSpace w S) (hSB : S + 2 ≤ 2 ^ (B - 1))
    (goalVal : Prop) :
    let I := shModel atm eS w B goalVal
    I.satisfiesState (mkATMSROIQInit w) ∧
    I.satisfiesTBox (mkSHATMTBox (compileATM atm eS) w.length B).toTBox := by
  set D := B + tapeBitsOf kT + 1
  set I := shModel atm eS w B goalVal
  have hModC : ∀ c ∈ atmDLConcepts (compileATM atm eS) w.length B,
      c % 64 ≠ 25 ∧ c % 64 ≠ 27 ∧ c % 64 ≠ 28 ∧ c % 64 ≠ 29 ∧
      c % 64 ≠ 30 ∧ c % 64 ≠ 31 ∧ c % 64 ≠ 32 := by
    intro c hc
    have htag : c % 64 ≤ 24 ∨ c % 64 = 26 := by
      simp only [atmDLConcepts_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_flatMap, List.mem_range] at hc
      rcases hc with (((((((((((((((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
        ⟨d, _, rfl⟩) | ⟨d, _, rfl⟩) | ⟨q, _, rfl⟩) | ⟨o, _, rfl⟩) | ⟨m, _, rfl⟩) |
        ⟨s, _, rfl⟩) | ⟨m, _, s, _, rfl⟩) | ⟨i, _, j, _, rfl⟩) | ⟨i, _, j, _, rfl⟩) |
        ⟨i, _, j, _, rfl⟩) | ⟨i, _, j, _, rfl⟩) | ⟨i, _, j, _, rfl⟩) | ⟨i, _, s, _, rfl⟩) |
        ⟨i, _, s, _, rfl⟩) | ⟨i, _, mv, _, rfl⟩) | ⟨mv, _, rfl⟩) | ⟨idx, _, rfl⟩
      all_goals
        first
        | (left; simp only [
          cInitRoot_def, dCfg_def, dInitNode_def, dCurBit_def, dExpBit_def, dClone_def, dFresh_def,
          dExec_def,
            dLevel_def, dAddrBit_def, dState_def, dOut_def, dInPos_def, dCurInSym_def, cInSym_def,
              dInMove_def, dReadSym_def,
            dWriteSym_def, dMove_def, dWorkHead_def, dNextWorkHead_def, dCarry_def, dBorrow_def,
              dHeadMatch_def, dRow_def,
            cId_def]; omega)
        | (right; simp only [dReject_def, cId_def])
    omega
  let asTree : SHNode → Option (ATMCfgKey × List Bool) := fun x =>
    match x with
    | .tree k p =>
        by classical exact if DLATMReach atm w k ∧ p.length ≤ D then some (k, p) else none
    | _ => none
  have hSpec : ATMModelSpec atm eS w B I shMod (shCfgStep I) (shTreeStep I) asTree := by
    refine ⟨shModSpec I, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x k p hx
      cases x with
      | tree k0 p0 =>
        dsimp only [asTree] at hx
        split_ifs at hx with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx; exact hv
      | _ => simp [asTree] at hx
    · intro x k p hx c hc hne
      cases x with
      | tree k0 p0 =>
        dsimp only [asTree] at hx
        split_ifs at hx with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        obtain ⟨h25, h27, h28, h29, h30, h31, h32⟩ := hModC c hc
        rw [shModel_cId_tree_iff atm eS w B goalVal hne h25 h27 h28 h29 h30 h31 h32]
        exact ⟨fun h => h.2.2, fun h => ⟨hv.1, hv.2, h⟩⟩
      | _ => simp [asTree] at hx
    · intro x hx
      have hnot : ∀ c tag arg, c = cId tag arg → tag ≤ 24 → tag ≠ 13 → tag ≠ 0 →
          ¬ I.interp (conceptPred c) [x] := by
        intro c tag arg hc hle h13 h0
        have hmod : c % 64 = tag := by rw [hc]; exact cId_mod64 tag arg (by omega)
        have hne0 : c ≠ cInitRoot := fun h => h0 (by rw [← hmod, h]; decide)
        have hne25 : c ≠ shCfg0 := fun h => by
          have : c % 64 = 25 := by rw [h]; decide
          omega
        have hne27 : c ≠ shTail1 := fun h => by
          have : c % 64 = 27 := by rw [h]; decide
          omega
        have hne28 : c ≠ shTail2 := fun h => by
          have : c % 64 = 28 := by rw [h]; decide
          omega
        have hne31 : c ≠ shNotCurBit := fun h => by
          have : c % 64 = 31 := by rw [h]; decide
          omega
        have hne32 : c ≠ shNotExpBit := fun h => by
          have : c % 64 = 32 := by rw [h]; decide
          omega
        have hne29 : c % 64 ≠ 29 := by omega
        have hne30 : c % 64 ≠ 30 := by omega
        cases x with
        | root =>
          simp [I, shModel, atmGoalPred_def, conceptPred_def, hne0, hne25, hne27, hne28,
            hne31, hne32, hmod, h13]
        | tree k p =>
          dsimp only [asTree] at hx
          split_ifs at hx with hv
          rw [shModel_cId_tree_iff atm eS w B goalVal hne0 (by omega) (by omega) (by omega)
            hne29 hne30 (by omega) (by omega)]
          rintro ⟨hr, hlen, _⟩; exact hv ⟨hr, hlen⟩
        | bridge _ _ =>
          simp [I, shModel, atmGoalPred_def, conceptPred_def, hne0, hne25, hne27, hne28,
            hne31, hne32, hne29, hne30]
        | tail1 _ _ =>
          simp [I, shModel, atmGoalPred_def, conceptPred_def, hne0, hne25, hne27, hne28,
            hne31, hne32, hne29, hne30]
        | tail2 _ _ =>
          simp [I, shModel, atmGoalPred_def, conceptPred_def, hne0, hne25, hne27, hne28,
            hne31, hne32, hne29, hne30]
      exact ⟨hnot dCfg 1 0 rfl (by omega) (by omega) (by omega),
        fun d => hnot (dLevel d) 3 d rfl (by omega) (by omega) (by omega),
        fun o => hnot (dOut o) 10 o rfl (by omega) (by omega) (by omega),
        fun idx => hnot (dRow idx) 23 idx rfl (by omega) (by omega) (by omega)⟩
    · intro x k p hx hlt b
      cases x with
      | tree k0 p0 =>
        dsimp only [asTree] at hx
        split_ifs at hx with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := And.intro hx.1.symm hx.2.symm
        have hlt' : p.length < D := hlt
        refine ⟨.tree k (p ++ [b]), ⟨?_, ?_⟩, by simp [asTree, hv.1, hlt']⟩
        · rw [shModel_role_shR]; exact ⟨hv.1, rfl, hlt, b, rfl⟩
        · rw [shModel_dLevel_iff]; exact ⟨k, p ++ [b], rfl, hv.1, by simp; omega, by simp⟩
      | _ => simp [asTree] at hx
    · intro x k p hx hlt y hst
      cases x with
      | tree k0 p0 =>
        dsimp only [asTree] at hx
        split_ifs at hx with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := And.intro hx.1.symm hx.2.symm
        have hre : shREdge atm w D (.tree k p) y :=
          (shModel_role_shR atm eS w B goalVal _ _).mp hst.1
        cases y with
        | tree k' p' =>
          obtain ⟨_, rfl, _, b, rfl⟩ := hre
          have hlt' : p.length < D := hlt
          exact ⟨b, by simp [asTree, hv.1, hlt']⟩
        | bridge _ _ =>
          obtain ⟨_, _, h, _, _, _⟩ := (shModel_dLevel_iff atm eS w B goalVal _ _).mp hst.2
          cases h
        | tail1 _ _ => obtain ⟨_, _, _, heq⟩ := hre; omega
        | _ => exact False.elim hre
      | _ => simp [asTree] at hx
    · intro u k hu k' hnext
      cases u with
      | tree k0 p0 =>
        dsimp only [asTree] at hu
        split_ifs at hu with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := And.intro hu.1.symm hu.2.symm
        have hr' : DLATMReach atm w k' := DLATMReach.step hv.1 hnext
        refine ⟨.tree k' [], ⟨.bridge k k', ?_, ?_, ?_, ?_⟩, by simp [asTree, hr']⟩
        · rw [shModel_role_shR]; exact ⟨hv.1, rfl, hnext⟩
        · simp only [I, shModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
            Nat.one_ne_zero,
            and_false, ↓reduceIte, show shCfg0 ≠ cInitRoot by decide]
          exact ⟨k, k', rfl, hv.1, hnext⟩
        · rw [shModel_role_shR]; exact ⟨hv.1, hnext, rfl⟩
        · rw [shModel_cId_tree_iff atm eS w B goalVal (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact ⟨hr', Nat.zero_le _, by simp [atmNodeConcept_def, dCfg_def, cId_def]⟩
      | _ => simp [asTree] at hu
    · intro u k hu v ⟨br, h1, h2, h3, _⟩
      cases u with
      | tree k0 p0 =>
        dsimp only [asTree] at hu
        split_ifs at hu with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := And.intro hu.1.symm hu.2.symm
        have hbr_eq : ∃ k1 k2, br = .bridge k1 k2 ∧
            DLATMReach atm w k1 ∧ ATMNext atm w k1 k2 := by
          simpa [I, shModel, atmGoalPred_def, conceptPred_def, shCfg0_def, cInitRoot_def,
            cId_def] using h2
        obtain ⟨k1, k2, rfl, _, hnext⟩ := hbr_eq
        have h1' : shREdge atm w D (.tree k []) (.bridge k1 k2) :=
          (shModel_role_shR atm eS w B goalVal _ _).mp h1
        obtain ⟨_, hk1, _⟩ := h1'
        rw [hk1] at h3 hnext
        have h3' : shREdge atm w D (.bridge k k2) v :=
          (shModel_role_shR atm eS w B goalVal _ _).mp h3
        cases v with
        | tree k' p' =>
          cases p' with
          | nil =>
            obtain ⟨_, _, hk'⟩ := h3'
            rw [hk']
            have hr2 : DLATMReach atm w k2 := DLATMReach.step hv.1 hnext
            exact ⟨k2, hnext, by simp [asTree, hr2]⟩
          | cons _ _ => exact False.elim h3'
        | _ => exact False.elim h3'
      | _ => simp [asTree] at hu
  constructor
  · intro a ha
    simp only [mkATMSROIQInit_def, List.mem_cons, List.mem_map, List.mem_range] at ha
    rcases ha with rfl | ⟨m, hm, rfl⟩
    · simp [I, shModel, atmGoalPred_def, conceptPred_def, cInitRoot_def]
    · have hlt3 : inputSymAt w m < 3 := by
        dsimp only [inputSymAt_def]; split_ifs <;> omega
      have hmod : cInSym m (inputSymAt w m) % 64 = 13 := cId_mod64 13 _ (by omega)
      have hdiv : cInSym m (inputSymAt w m) / 64 = 3 * m + inputSymAt w m :=
        cId_div64 13 _ (by omega)
      have hne0 : cInSym m (inputSymAt w m) ≠ cInitRoot := fun h => by rw [h] at hmod; cases hmod
      have hne25 : cInSym m (inputSymAt w m) ≠ shCfg0 := fun h => by rw [h] at hmod; cases hmod
      have hne27 : cInSym m (inputSymAt w m) ≠ shTail1 := fun h => by rw [h] at hmod; cases hmod
      have hne28 : cInSym m (inputSymAt w m) ≠ shTail2 := fun h => by rw [h] at hmod; cases hmod
      have hne31 : cInSym m (inputSymAt w m) ≠ shNotCurBit := fun h => by
        rw [h] at hmod; cases hmod
      have hne32 : cInSym m (inputSymAt w m) ≠ shNotExpBit := fun h => by
        rw [h] at hmod; cases hmod
      have hq3 : (3 * m + inputSymAt w m) / 3 = m := by omega
      have hr3 : (3 * m + inputSymAt w m) % 3 = inputSymAt w m := by omega
      simp only [I, shModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq, Nat.one_ne_zero,
        and_false,
        ↓reduceIte, List.map_cons, List.map_nil, hne0, hne25, hne27, hne28, hne31, hne32,
        hmod, hdiv, hq3, hr3]
      exact ⟨trivial, hm, trivial⟩
  · rw [SHTBox.satisfiesTBox_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro g hg x hlhs
      simp only [mkSHATMTBox_def, List.mem_append] at hg
      rcases hg with hg | hg
      · exact atmModel_satisfies_atmDLGCIs atm eS w hB hS hSB I shMod
          (shCfgStep I) (shTreeStep I) asTree hSpec g hg x hlhs
      · simp only [shExtraGCIs_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_map, List.mem_range] at hg
        rcases hg with ((rfl | rfl | rfl | rfl) | ⟨m, hm, s, hs, rfl⟩) |
          ⟨d, hd, rfl | rfl | rfl | rfl⟩ <;> dsimp only [DLConcept.eval_eq1, DLConcept.eval_eq2,
            DLConcept.eval_eq3, DLConcept.eval_eq4, DLConcept.eval_eq5, DLConcept.eval_eq6,
            DLConcept.eval_eq7, DLConcept.eval_eq8] at hlhs ⊢
        · have hx : x = .root := by
            simpa [I, shModel, atmGoalPred_def, conceptPred_def] using hlhs
          subst hx
          refine ⟨.tree ([], none) [],
            (shModel_role_shR atm eS w B goalVal _ _).mpr trivial, ?_, ?_⟩
          · rw [shModel_cId_tree_iff atm eS w B goalVal (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)]
            exact ⟨DLATMReach.init, Nat.zero_le _, by simp [atmNodeConcept_def, dCfg_def, cId_def]⟩
          · rw [shModel_cId_tree_iff atm eS w B goalVal (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)]
            exact ⟨DLATMReach.init, Nat.zero_le _, by simp [atmNodeConcept_def, dInitNode_def,
              cId_def]⟩
        · obtain ⟨k, p, rfl, hr, _, hlen⟩ := (shModel_dLevel_iff atm eS w B goalVal D x).mp hlhs
          refine ⟨.tail1 k p, (shModel_role_shR atm eS w B goalVal _ _).mpr ⟨hr, rfl, rfl, hlen⟩,
            ?_, .tail2 k p, (shModel_role_shR atm eS w B goalVal _ _).mpr ⟨hr, rfl, rfl, hlen⟩, ?_⟩
          · simp only [I, shModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
              Nat.one_ne_zero,
              and_false, ↓reduceIte, show shTail1 ≠ cInitRoot by decide,
              show shTail1 ≠ shCfg0 by decide]
            exact ⟨k, p, rfl, hr, hlen⟩
          · simp only [I, shModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
              Nat.one_ne_zero,
              and_false, ↓reduceIte, show shTail2 ≠ cInitRoot by decide,
              show shTail2 ≠ shCfg0 by decide, show shTail2 ≠ shTail1 by decide]
            exact ⟨k, p, rfl, hr, hlen⟩
        · obtain ⟨k, p, rfl, hr, hle, hlen⟩ := (shModel_dLevel_iff atm eS w B goalVal D x).mp hlhs.1
          have hcb : cfgLeafBit (atmCfgOf atm w k.1) B p = false := by
            cases hb : cfgLeafBit (atmCfgOf atm w k.1) B p
            · rfl
            · exfalso; apply hlhs.2
              rw [shModel_cId_tree_iff atm eS w B goalVal (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide)]
              exact ⟨hr, hle, by simp [atmNodeConcept_def, dCurBit_def, cId_def, hlen, hb, D]⟩
          simp only [I, shModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
            Nat.one_ne_zero,
            and_false, ↓reduceIte, show shNotCurBit ≠ cInitRoot by decide,
            show shNotCurBit ≠ shCfg0 by decide, show shNotCurBit ≠ shTail1 by decide,
            show shNotCurBit ≠ shTail2 by decide]
          exact ⟨k, p, rfl, hr, hlen, hcb⟩
        · obtain ⟨k, p, rfl, hr, hle, hlen⟩ := (shModel_dLevel_iff atm eS w B goalVal D x).mp hlhs.1
          have heb : atmExpBit atm w B k p = false := by
            cases hb : atmExpBit atm w B k p
            · rfl
            · exfalso; apply hlhs.2
              rw [shModel_cId_tree_iff atm eS w B goalVal (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide)]
              exact ⟨hr, hle, by simp [atmNodeConcept_def, dExpBit_def, cId_def, hlen, hb, D]⟩
          simp only [I, shModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
            Nat.one_ne_zero,
            and_false, ↓reduceIte, show shNotExpBit ≠ cInitRoot by decide,
            show shNotExpBit ≠ shCfg0 by decide, show shNotExpBit ≠ shTail1 by decide,
            show shNotExpBit ≠ shTail2 by decide, show shNotExpBit ≠ shNotCurBit by decide]
          exact ⟨k, p, rfl, hr, hlen, heb⟩
        · have hx : x = .root := by
            simpa [I, shModel, atmGoalPred_def, conceptPred_def] using hlhs.1
          subst hx
          have hmodI : cInSym m s % 64 = 13 := cId_mod64 13 _ (by omega)
          have hdivI : cInSym m s / 64 = 3 * m + s := cId_div64 13 _ (by omega)
          have hq3 : (3 * m + s) / 3 = m := by omega
          have hr3 : (3 * m + s) % 3 = s := by omega
          have hne0 : cInSym m s ≠ cInitRoot := fun h => by rw [h] at hmodI; cases hmodI
          have hne25 : cInSym m s ≠ shCfg0 := fun h => by rw [h] at hmodI; cases hmodI
          have hne27 : cInSym m s ≠ shTail1 := fun h => by rw [h] at hmodI; cases hmodI
          have hne28 : cInSym m s ≠ shTail2 := fun h => by rw [h] at hmodI; cases hmodI
          have hne31 : cInSym m s ≠ shNotCurBit := fun h => by rw [h] at hmodI; cases hmodI
          have hne32 : cInSym m s ≠ shNotExpBit := fun h => by rw [h] at hmodI; cases hmodI
          have hsym : s = inputSymAt w m := by
            have h2 := hlhs.2
            simp only [I, shModel, atmGoalPred_def, conceptPred_def, PredSym.mk.injEq,
              Nat.one_ne_zero,
              and_false, ↓reduceIte, hne0, hne25, hne27, hne28, hne31, hne32,
              hmodI, hdivI, hq3, hr3] at h2
            exact h2.2.2
          intro y hy; rw [DLConcept.eval_imp]; intro _
          have hy' := (shModel_role_shR atm eS w B goalVal _ _).mp hy
          cases y with
          | tree k p =>
            cases k with
            | mk cs md =>
              cases cs with
              | nil =>
                cases md with
                | none =>
                  cases p with
                  | nil =>
                    dsimp only [DLConcept.eval_eq1, DLConcept.eval_eq2, DLConcept.eval_eq3,
                      DLConcept.eval_eq4, DLConcept.eval_eq5, DLConcept.eval_eq6,
                      DLConcept.eval_eq7, DLConcept.eval_eq8]
                    rw [shModel_cId_tree_iff atm eS w B goalVal hne0
                      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
                    refine ⟨DLATMReach.init, Nat.zero_le _, ?_⟩
                    simp only [atmNodeConcept_def, hmodI, hdivI, hq3, hr3]
                    exact ⟨trivial, hm, hsym⟩
                  | cons _ _ => exact False.elim hy'
                | some _ => exact False.elim hy'
              | cons _ _ => exact False.elim hy'
          | _ => exact False.elim hy'
        · obtain ⟨k, p, rfl, hr, _, hlen⟩ := (shModel_dLevel_iff atm eS w B goalVal D x).mp hlhs.1
          have haddr := (shModel_dAddrBit_tree_iff atm eS w B goalVal d k p).mp hlhs.2
          intro y hy; rw [DLConcept.eval_imp]; intro ht1
          have hy' := (shModel_role_shR atm eS w B goalVal _ _).mp hy
          cases y with
          | tail1 k' p' =>
            obtain ⟨_, hk', hp', _⟩ := hy'
            rw [hk', hp']
            exact (shModel_shP_iff atm eS w B goalVal d _).mpr
              ⟨k, p, hr, hlen, Or.inl ⟨rfl, haddr.2.2.2⟩⟩
          | _ =>
            simp [DLConcept.eval_eq3, I,
              shModel, atmGoalPred_def, conceptPred_def, shTail1_def, cInitRoot_def,
              shCfg0_def, cId_def] at ht1
        · obtain ⟨k, p, rfl, hr, hle, hlen⟩ := (shModel_dLevel_iff atm eS w B goalVal D x).mp hlhs.1
          have hdD : d < D := by simp only [compileATM_def] at hd; exact hd
          have hpf : p.getD d false = false := by
            cases hb : p.getD d false
            · rfl
            · exfalso; apply hlhs.2
              exact (shModel_dAddrBit_tree_iff atm eS w B goalVal d k p).mpr
                ⟨hr, hle, by omega, hb⟩
          intro y hy; rw [DLConcept.eval_imp]; intro ht1 z hz; rw [DLConcept.eval_imp]; intro ht2
          have hy' := (shModel_role_shR atm eS w B goalVal _ _).mp hy
          cases y with
          | tail1 k' p' =>
            obtain ⟨_, hk', hp', _⟩ := hy'
            rw [hk', hp'] at hz
            have hz' := (shModel_role_shR atm eS w B goalVal _ _).mp hz
            cases z with
            | tail2 k'' p'' =>
              obtain ⟨_, hk'', hp'', _⟩ := hz'
              rw [hk'', hp'']
              exact (shModel_shP_iff atm eS w B goalVal d _).mpr
                ⟨k, p, hr, hlen, Or.inr ⟨rfl, hpf⟩⟩
            | _ => exact False.elim hz'
          | _ =>
            simp [DLConcept.eval_eq3, I,
              shModel, atmGoalPred_def, conceptPred_def, shTail1_def, cInitRoot_def,
              shCfg0_def, cId_def] at ht1
        · obtain ⟨k, p, rfl, hr, _, hlen⟩ := (shModel_dLevel_iff atm eS w B goalVal D x).mp hlhs.1
          have haddr := (shModel_dAddrBit_tree_iff atm eS w B goalVal d k p).mp hlhs.2
          intro y hy; rw [DLConcept.eval_imp]; intro ht1
          have hy' := (shModel_role_shR atm eS w B goalVal _ _).mp hy
          cases y with
          | tail1 k' p' =>
            obtain ⟨_, hk', hp', _⟩ := hy'
            rw [hk', hp']
            exact (shModel_shQ_iff atm eS w B goalVal d _).mpr
              ⟨k, p, hr, hlen, Or.inl ⟨rfl, haddr.2.2.2⟩⟩
          | _ =>
            simp [DLConcept.eval_eq3, I,
              shModel, atmGoalPred_def, conceptPred_def, shTail1_def, cInitRoot_def,
              shCfg0_def, cId_def] at ht1
        · obtain ⟨k, p, rfl, hr, hle, hlen⟩ := (shModel_dLevel_iff atm eS w B goalVal D x).mp hlhs.1
          have hdD : d < D := by simp only [compileATM_def] at hd; exact hd
          have hpf : p.getD d false = false := by
            cases hb : p.getD d false
            · rfl
            · exfalso; apply hlhs.2
              exact (shModel_dAddrBit_tree_iff atm eS w B goalVal d k p).mpr
                ⟨hr, hle, by omega, hb⟩
          intro y hy; rw [DLConcept.eval_imp]; intro ht1 z hz; rw [DLConcept.eval_imp]; intro ht2
          have hy' := (shModel_role_shR atm eS w B goalVal _ _).mp hy
          cases y with
          | tail1 k' p' =>
            obtain ⟨_, hk', hp', _⟩ := hy'
            rw [hk', hp'] at hz
            have hz' := (shModel_role_shR atm eS w B goalVal _ _).mp hz
            cases z with
            | tail2 k'' p'' =>
              obtain ⟨_, hk'', hp'', _⟩ := hz'
              rw [hk'', hp'']
              exact (shModel_shQ_iff atm eS w B goalVal d _).mpr
                ⟨k, p, hr, hlen, Or.inr ⟨rfl, hpf⟩⟩
            | _ => exact False.elim hz'
          | _ =>
            simp [DLConcept.eval_eq3, I,
              shModel, atmGoalPred_def, conceptPred_def, shTail1_def, cInitRoot_def,
              shCfg0_def, cId_def] at ht1
    · intro p hp x y hxy
      simp only [mkSHATMTBox_def, List.mem_singleton] at hp; subst hp
      exact (shModel_role_shT atm eS w B goalVal x y).mpr
        (Relation.TransGen.single ((shModel_role_shR atm eS w B goalVal x y).mp hxy))
    · intro r hr x y z hxy hyz
      simp only [mkSHATMTBox_def, List.mem_singleton] at hr; subst hr
      exact (shModel_role_shT atm eS w B goalVal x z).mpr
        (Relation.TransGen.trans ((shModel_role_shT atm eS w B goalVal x y).mp hxy)
          ((shModel_role_shT atm eS w B goalVal y z).mp hyz))

private theorem shModel_not_mismatch {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) {B : ℕ} (hB : 2 ≤ B) (goalVal : Prop) (flip : Bool) :
    ¬ (shMismatchCQ (B + tapeBitsOf kT + 1) flip).evalOW
        (shModel atm eS w B goalVal) (fun _ => 0) := by
  set D := B + tapeBitsOf kT + 1
  set I := shModel atm eS w B goalVal
  have hDpos : 0 < D := by omega
  rintro ⟨σ, -, ha⟩
  have hBridge1 := ha (.role shR (.var 0) (.var 1)) (by simp [shMismatchCQ_def])
  have hBridge2 := ha (.concept shCfg0 (.var 1)) (by simp [shMismatchCQ_def])
  have hBridge3 := ha (.role shR (.var 1) (.var 2)) (by simp [shMismatchCQ_def])
  have hk_eq : ∃ k k', σ 0 = .tree k [] ∧ σ 2 = .tree k' [] ∧
      DLATMReach atm w k ∧ ATMNext atm w k k' := by
    have hbr : ∃ k1 k2, σ 1 = .bridge k1 k2 ∧ DLATMReach atm w k1 ∧ ATMNext atm w k1 k2 := by
      simpa [I, shModel, CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
        Term.evalOW_eq1, Term.evalOW_eq2, atmGoalPred_def, conceptPred_def,
        shCfg0_def, cInitRoot_def, cId_def] using hBridge2
    obtain ⟨k1, k2, hσ1, hr1, hnext⟩ := hbr
    have he1 : shREdge atm w D (σ 0) (.bridge k1 k2) := by
      rw [← hσ1]; exact (shModel_role_shR atm eS w B goalVal _ _).mp hBridge1
    have he3 : shREdge atm w D (.bridge k1 k2) (σ 2) := by
      rw [← hσ1]; exact (shModel_role_shR atm eS w B goalVal _ _).mp hBridge3
    cases h0 : σ 0 with
    | tree k p =>
      rw [h0] at he1; cases p with
      | nil =>
        obtain ⟨_, rfl, _⟩ := he1
        cases h2 : σ 2 with
        | tree k' p' =>
          rw [h2] at he3; cases p' with
          | nil => obtain ⟨_, _, rfl⟩ := he3; exact ⟨k1, k', rfl, rfl, hr1, hnext⟩
          | cons _ _ => exact False.elim he3
        | _ => rw [h2] at he3; exact False.elim he3
      | cons _ _ => exact False.elim he1
    | _ => rw [h0] at he1; exact False.elim he1
  obtain ⟨k, k', hσ0, hσ2, hrk, hnext⟩ := hk_eq
  have hChain : ∀ (vFn : ℕ → ℕ) (k0 : ATMCfgKey),
      σ (vFn 0) = .tree k0 [] →
      (∀ j < D, shREdge atm w D (σ (vFn j)) (σ (vFn (j + 1))) ∧
        I.interp (conceptPred (dLevel (j + 1))) [σ (vFn (j + 1))]) →
      ∀ j ≤ D, ∃ p : List Bool, p.length = j ∧ σ (vFn j) = .tree k0 p := by
    intro vFn k0 hv0 hstep j hj
    induction j with
    | zero => exact ⟨[], rfl, hv0⟩
    | succ j ih =>
      obtain ⟨p, hlen, hpj⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨he, hlv⟩ := hstep j hj
      rw [hpj] at he
      cases hy : σ (vFn (j + 1)) with
      | tree k1 p1 =>
        rw [hy] at he; obtain ⟨_, rfl, _, b, rfl⟩ := he
        exact ⟨p ++ [b], by simp [hlen], rfl⟩
      | bridge _ _ =>
        rw [hy] at hlv
        obtain ⟨_, _, h, _, _, _⟩ := (shModel_dLevel_iff atm eS w B goalVal _ _).mp hlv
        cases h
      | tail1 _ _ => rw [hy] at he; obtain ⟨_, _, _, heq⟩ := he; omega
      | _ => rw [hy] at he; exact False.elim he
  obtain ⟨p1, hp1len, hσx⟩ := hChain shVarX k (by simpa [shVarX_def] using hσ0) (fun j hj => by
    have h1 := ha (.role shR (.var (shVarX j)) (.var (shVarX (j + 1)))) (by
      simp only [shMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
      left; left; left; right; exact ⟨j, hj, by simp⟩)
    have h2 := ha (.concept (dLevel (j + 1)) (.var (shVarX (j + 1)))) (by
      simp only [shMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
      left; left; left; right; exact ⟨j, hj, by simp⟩)
    exact ⟨(shModel_role_shR atm eS w B goalVal _ _).mp h1, h2⟩) D le_rfl
  obtain ⟨p2, hp2len, hσy⟩ := hChain (shVarY D) k' (by simpa [shVarY_def] using hσ2) (fun j hj => by
    have h1 := ha (.role shR (.var (shVarY D j)) (.var (shVarY D (j + 1)))) (by
      simp only [shMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
      left; left; right; exact ⟨j, hj, by simp⟩)
    have h2 := ha (.concept (dLevel (j + 1)) (.var (shVarY D (j + 1)))) (by
      simp only [shMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
      left; left; right; exact ⟨j, hj, by simp⟩)
    exact ⟨(shModel_role_shR atm eS w B goalVal _ _).mp h1, h2⟩) D le_rfl
  have hLegDepth : ∀ (f : ℕ → ℕ) (L : ℕ),
      (∀ j < L, shREdge atm w D (σ (f j)) (σ (f (j + 1)))) →
      shDepth atm w D (σ (f L)) = shDepth atm w D (σ (f 0)) + L := by
    intro f L hst
    induction L with
    | zero => simp
    | succ L ih =>
      rw [shREdge_depth atm w D (hst L (Nat.lt_succ_self L)),
        ih fun j hj => hst j (Nat.lt_succ_of_lt hj)]; omega
  have hpeq : p1 = p2 := by
    apply List.ext_getElem (by omega)
    intro d hd1 hd2
    have hd : d < D := by omega
    have hTx : Relation.TransGen (shREdge atm w D) (.tree k p1) (σ (shVarL D d (D + 2))) := by
      have h := ha (.role shT (.var (shVarX D)) (.var (shVarL D d (D + 2)))) (by
        simp only [shMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        right; exact ⟨d, hd, by simp⟩)
      rw [← hσx]; exact (shModel_role_shT atm eS w B goalVal _ _).mp h
    have hTy : Relation.TransGen (shREdge atm w D) (.tree k' p2) (σ (shVarR D d (D + 4))) := by
      have h := ha (.role shT (.var (shVarY D D)) (.var (shVarR D d (D + 4)))) (by
        simp only [shMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        right; exact ⟨d, hd, by simp⟩)
      rw [← hσy]; exact (shModel_role_shT atm eS w B goalVal _ _).mp h
    have hPx := (shModel_shP_iff atm eS w B goalVal d _).mp
      (ha (.concept (shP d) (.var (shVarL D d (D + 2)))) (by
        simp only [shMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        right; exact ⟨d, hd, by simp⟩))
    have hQy := (shModel_shQ_iff atm eS w B goalVal d _).mp
      (ha (.concept (shQ d) (.var (shVarR D d (D + 4)))) (by
        simp only [shMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_range]
        right; exact ⟨d, hd, by simp⟩))
    have hDL : shDepth atm w D (σ (shVarL D d (D + 2))) =
        shDepth atm w D (σ (shBitBlk D d)) + (D + 2) := by
      simpa [shVarL_def] using hLegDepth (shVarL D d) (D + 2) fun j hj => by
        have h := ha (.role shR (.var (shVarL D d j)) (.var (shVarL D d (j + 1)))) (by
          simp only [shMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_map,
            List.mem_range]
          right; exact ⟨d, hd, Or.inl (Or.inr ⟨j, hj, rfl⟩)⟩)
        exact (shModel_role_shR atm eS w B goalVal _ _).mp h
    have hDR : shDepth atm w D (σ (shVarR D d (D + 4))) =
        shDepth atm w D (σ (shBitBlk D d)) + (D + 4) := by
      simpa [shVarR_def] using hLegDepth (shVarR D d) (D + 4) fun j hj => by
        have h := ha (.role shR (.var (shVarR D d j)) (.var (shVarR D d (j + 1)))) (by
          simp only [shMismatchCQ_def, List.mem_append, List.mem_flatMap, List.mem_map,
            List.mem_range]
          right; exact ⟨d, hd, Or.inr ⟨j, hj, rfl⟩⟩)
        exact (shModel_role_shR atm eS w B goalVal _ _).mp h
    have hsd := atmStepDepth_next atm w hnext
    have hW1 := shREdge_transGen_leaf atm w hDpos hp1len hTx
    have hW2 := shREdge_transGen_leaf atm w hDpos hp2len hTy
    obtain ⟨kx, px, _, _, hpx_or⟩ := hPx
    obtain ⟨ky, py, _, _, hpy_or⟩ := hQy
    dsimp only [CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
      Term.evalOW_eq1, Term.evalOW_eq2] at hpx_or hpy_or
    have hget1 : p1.getD d false = p1[d]'hd1 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd1]
    have hget2 : p2.getD d false = p2[d]'hd2 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd2]
    rw [← hget1, ← hget2]
    rcases hW1 with h1 | h1 <;> rcases hW2 with h2 | h2
    · rw [h1] at hpx_or; rw [h2] at hpy_or
      rcases hpx_or with ⟨h1e, hb1⟩ | ⟨h1e, _⟩
      · cases h1e
        rcases hpy_or with ⟨h2e, hb2⟩ | ⟨h2e, _⟩
        · cases h2e; rw [hb1, hb2]
        · cases h2e
      · cases h1e
    · rw [h1] at hDL; rw [h2] at hDR; simp only [shDepth] at hDL hDR; omega
    · rw [h1] at hDL; rw [h2] at hDR; simp only [shDepth] at hDL hDR; omega
    · rw [h1] at hpx_or; rw [h2] at hpy_or
      rcases hpx_or with ⟨h1e, _⟩ | ⟨h1e, hb1⟩
      · cases h1e
      · cases h1e
        rcases hpy_or with ⟨h2e, _⟩ | ⟨h2e, hb2⟩
        · cases h2e
        · cases h2e; rw [hb1, hb2]
  subst hpeq
  have heq := atmExpBit_eq_next_curBit atm w B hnext p1
  cases flip with
  | false =>
    have hExp := ha (.concept dExpBit (.var (shVarX D))) (by simp [shMismatchCQ_def])
    have hNCur := ha (.concept shNotCurBit (.var (shVarY D D))) (by simp [shMismatchCQ_def])
    have hExp' : atmExpBit atm w B k p1 = true := by
      have h1 : DLATMReach atm w k ∧ p1.length ≤ D ∧ atmNodeConcept atm eS w B k p1 dExpBit := by
        simpa [I, shModel, CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3,
          CQAtom.evalOW_eq4, Term.evalOW_eq1, Term.evalOW_eq2, atmGoalPred_def, conceptPred_def,
          hσx, dExpBit_def, cInitRoot_def, shCfg0_def, shTail1_def, shTail2_def, shNotCurBit_def,
            shNotExpBit_def, cId_def]
          using hExp
      simpa [atmNodeConcept_def, dExpBit_def, cId_def] using h1.2.2.2
    have hNCur' : cfgLeafBit (atmCfgOf atm w k'.1) B p1 = false := by
      simp only [I, shModel, CQAtom.evalOW_eq3, Term.evalOW_eq1, atmGoalPred_def, conceptPred_def,
        PredSym.mk.injEq,
        Nat.one_ne_zero, and_false, ↓reduceIte, hσy, show shNotCurBit ≠ cInitRoot by decide,
        show shNotCurBit ≠ shCfg0 by decide, show shNotCurBit ≠ shTail1 by decide,
        show shNotCurBit ≠ shTail2 by decide] at hNCur
      obtain ⟨_, _, h, _, _, hcb⟩ := hNCur; cases h; exact hcb
    rw [hExp', hNCur'] at heq; cases heq
  | true =>
    have hNExp := ha (.concept shNotExpBit (.var (shVarX D))) (by simp [shMismatchCQ_def])
    have hCur := ha (.concept dCurBit (.var (shVarY D D))) (by simp [shMismatchCQ_def])
    have hNExp' : atmExpBit atm w B k p1 = false := by
      simp only [I, shModel, CQAtom.evalOW_eq3, Term.evalOW_eq1, atmGoalPred_def, conceptPred_def,
        PredSym.mk.injEq,
        Nat.one_ne_zero, and_false, ↓reduceIte, hσx, show shNotExpBit ≠ cInitRoot by decide,
        show shNotExpBit ≠ shCfg0 by decide, show shNotExpBit ≠ shTail1 by decide,
        show shNotExpBit ≠ shTail2 by decide, show shNotExpBit ≠ shNotCurBit by decide] at hNExp
      obtain ⟨_, _, h, _, _, hcb⟩ := hNExp; cases h; exact hcb
    have hCur' : cfgLeafBit (atmCfgOf atm w k'.1) B p1 = true := by
      have h1 : DLATMReach atm w k' ∧ p1.length ≤ D ∧ atmNodeConcept atm eS w B k' p1 dCurBit := by
        simpa [I, shModel, CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3,
          CQAtom.evalOW_eq4, Term.evalOW_eq1, Term.evalOW_eq2, atmGoalPred_def, conceptPred_def,
          hσy, dCurBit_def, cInitRoot_def, shCfg0_def, shTail1_def, shTail2_def, shNotCurBit_def,
            shNotExpBit_def, cId_def]
          using hCur
      simpa [atmNodeConcept_def, dCurBit_def, cId_def] using h1.2.2.2
    rw [hNExp', hCur'] at heq; cases heq

theorem shModel_not_bad {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) {B : ℕ} (hB : 2 ≤ B) (hacc : atm.Accepts w) (goalVal : Prop) :
    ¬ (shBadUCQ (B + tapeBitsOf kT + 1)).evalOW (shModel atm eS w B goalVal) (fun _ => 0) := by
  set D := B + tapeBitsOf kT + 1
  rintro ⟨q, hq, hsat⟩
  simp only [shBadUCQ_def, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact shModel_not_mismatch atm eS w hB goalVal false hsat
  · exact shModel_not_mismatch atm eS w hB goalVal true hsat
  · obtain ⟨σ, -, ha⟩ := hsat
    have hRej := ha (.concept dReject (.var 0)) (by simp [dlRejectCQ_def])
    cases h0 : σ 0 with
    | tree k p =>
      have h1 : DLATMReach atm w k ∧ p.length ≤ D ∧ atmNodeConcept atm eS w B k p dReject := by
        simpa [shModel, CQAtom.evalOW_eq1, CQAtom.evalOW_eq2, CQAtom.evalOW_eq3, CQAtom.evalOW_eq4,
          Term.evalOW_eq1, Term.evalOW_eq2, atmGoalPred_def, conceptPred_def, h0,
          dReject_def, cInitRoot_def, shCfg0_def, shTail1_def, shTail2_def, shNotCurBit_def,
            shNotExpBit_def, cId_def] using hRej
      have ⟨_, hnone, hno1⟩ : p = [] ∧ (atmCfgOf atm w k.1).state = none ∧
          outStatus (atmCfgOf atm w k.1).output ≠ 1 := by
        simpa [atmNodeConcept_def, dReject_def, cId_def] using h1.2.2
      exact hno1 (atmReach_halted_output atm w hacc h1.1 hnone)
    | _ =>
      simp [shModel, CQAtom.evalOW_eq3, Term.evalOW_eq1, atmGoalPred_def, conceptPred_def, h0,
        dReject_def, cInitRoot_def, shCfg0_def, shTail1_def, shTail2_def, shNotCurBit_def,
          shNotExpBit_def, cId_def] at hRej


theorem shModel_interp_goal {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (goalVal : Prop) :
    (shModel atm eS w B goalVal).interp atmGoalPred [] ↔ goalVal := by
  simp [shModel]

end Papers.arxiv_2203_09361
