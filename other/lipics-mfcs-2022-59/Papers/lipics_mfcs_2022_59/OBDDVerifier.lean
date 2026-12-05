module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Artur Riazanov,
   "Automating OBDD proofs is NP-hard", lipics-mfcs-2022-59, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.59. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_59.RawOBDD
public import CslibFrontier.Logics.Propositional.CNF.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Verifier for `OBDD(∧, weakening)` Proofs

This module defines `verifyOBDDProof`, proves its soundness (`verifyOBDDProof_sound`), and
certifies its polynomial-time computability (`computableInPolyTime_verifyOBDDProof`).
-/

public section

namespace Papers.lipics_mfcs_2022_59

open Cslib.Logic.PL Cslib.BranchingPrograms Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem list_getD_eq_getElem {α : Type} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Part 1: Clause-Equivalence Checker & Proof Verifier -/

/-- Constant `RawBP` computing `b`. -/
@[expose] def rawConstBP (b : Bool) : RawBP := ([.inl b], 0)

theorem rawConstBP_eq (b : Bool) : rawConstBP b = ([.inl b], 0) := rfl

/-- Single-literal `RawBP` computing `(order[r], pol)`. -/
@[expose] def rawLitBP (r : ℕ) (pol : Bool) : RawBP :=
  ([.inl false, .inl true, .inr (r, if pol then 0 else 1, if pol then 1 else 0)], 2)

/-- Test whether a clause `c` is a syntactic tautology. -/
@[expose] def rawClauseIsTaut (c : Clause ℕ) : Bool :=
  c.any fun l => c.any fun l' => l.1 == l'.1 && l.2 != l'.2

/-- One step of the DP checking whether `D` can output `true` under an assignment falsifying
every literal of a non-tautological clause `c`. -/
@[expose] def rawClauseFalseReachStep (order : List ℕ) (c : Clause ℕ) (D : RawBP)
    (dp : List Bool) : List Bool :=
  let u := dp.length
  let st := D.1.getD u (.inl false)
  let bit := st.elim (fun b => b) fun t =>
    let v := order.getD t.1 0
    let hasPos := c.any fun l => l.1 == v && l.2
    let hasNeg := c.any fun l => l.1 == v && !l.2
    if hasPos then dp.getD t.2.1 false
    else if hasNeg then dp.getD t.2.2 false
    else dp.getD t.2.1 false || dp.getD t.2.2 false
  dp ++ [bit]

/-- Check whether `∃ α, c.eval α = false ∧ D.eval α = true` (when `c` is non-tautological). -/
@[expose] def rawClauseFalseReach (order : List ℕ) (c : Clause ℕ) (D : RawBP) : Bool :=
  let dp := (rawClauseFalseReachStep order c D)^[D.1.length] []
  dp.getD D.2 false

/-- Check whether a valid `order`-OBDD `D` computes the clause `c`. -/
@[expose] def rawCheckAxiomClause (order : List ℕ) (c : Clause ℕ) (D : RawBP) : Bool :=
  if rawClauseIsTaut c then
    !(rawPairBad (fun a _ => !a) D (rawConstBP false))
  else
    c.all (fun l => decide (order.idxOf l.1 < order.length)) &&
    c.all (fun l => !(rawPairBad (fun a b => a && !b) (rawLitBP (order.idxOf l.1) l.2) D)) &&
    !(rawClauseFalseReach order c D)

theorem rawCheckAxiomClause_eq (order : List ℕ) (c : Clause ℕ) (D : RawBP) :
    rawCheckAxiomClause order c D =
      if rawClauseIsTaut c then
        !(rawPairBad (fun a _ => !a) D (rawConstBP false))
      else
        c.all (fun l => decide (order.idxOf l.1 < order.length)) &&
        c.all (fun l => !(rawPairBad (fun a b => a && !b) (rawLitBP (order.idxOf l.1) l.2) D)) &&
        !(rawClauseFalseReach order c D) := rfl

/-- Verify a complete `OBDD(∧, weakening)` proof `(order, steps)` for `φ`. -/
@[expose] def verifyOBDDProof (φ : CNF ℕ) (pf : RawProof) : Bool :=
  let order := pf.1
  let steps := pf.2
  rawOrderDistinct order &&
  decide (0 < steps.length) &&
  steps.zipIdx.all (fun entry =>
    let bp := entry.1.1
    let rule := entry.1.2
    let idx := entry.2
    rawBPValid order.length bp &&
    rule.elim
      (fun k => decide (k < φ.length) && rawCheckAxiomClause order (φ.getD k []) bp)
      (fun r2 => r2.elim
        (fun jk =>
          decide (jk.1 < idx) && decide (jk.2 < idx) &&
          !(rawPairBad (fun a b => a != b) bp
            (rawProdBP (steps.getD jk.1 (rawConstBP false, .inl 0)).1
                       (steps.getD jk.2 (rawConstBP false, .inl 0)).1)))
        (fun j =>
          decide (j < idx) &&
          !(rawPairBad (fun a b => a && !b)
            (steps.getD j (rawConstBP false, .inl 0)).1 bp)))) &&
  !(rawPairBad (fun a _ => a)
    (steps.getD (steps.length - 1) (rawConstBP false, .inl 0)).1 (rawConstBP false))

theorem verifyOBDDProof_eq (φ : CNF ℕ) (pf : RawProof) :
    verifyOBDDProof φ pf =
      (rawOrderDistinct pf.1 &&
      decide (0 < pf.2.length) &&
      pf.2.zipIdx.all (fun entry =>
        let bp := entry.1.1
        let rule := entry.1.2
        let idx := entry.2
        rawBPValid pf.1.length bp &&
        rule.elim
          (fun k => decide (k < φ.length) && rawCheckAxiomClause pf.1 (φ.getD k []) bp)
          (fun r2 => r2.elim
            (fun jk =>
              decide (jk.1 < idx) && decide (jk.2 < idx) &&
              !(rawPairBad (fun a b => a != b) bp
                (rawProdBP (pf.2.getD jk.1 (rawConstBP false, .inl 0)).1
                           (pf.2.getD jk.2 (rawConstBP false, .inl 0)).1)))
            (fun j =>
              decide (j < idx) &&
              !(rawPairBad (fun a b => a && !b)
                (pf.2.getD j (rawConstBP false, .inl 0)).1 bp)))) &&
      !(rawPairBad (fun a _ => a)
        (pf.2.getD (pf.2.length - 1) (rawConstBP false, .inl 0)).1 (rawConstBP false))) := rfl

private theorem clause_eval_eq_of_agree_local {c : Clause ℕ} {α β : ℕ → Bool}
    (h : ∀ l ∈ c, α l.1 = β l.1) : c.eval α = c.eval β := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
    simp only [Clause.eval_cons, Literal.eval, h l List.mem_cons_self,
      ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')]

theorem rawBPValid_rawConstBP (numVars : ℕ) (b : Bool) :
    rawBPValid numVars (rawConstBP b) = true := by
  simp [rawBPValid_eq, rawConstBP]

theorem eval_rawConstBP (order : List ℕ) (b : Bool) (α : ℕ → Bool) :
    (rawBPToBP order (rawConstBP b)).eval α = b := by
  rw [BranchingProgram.eval, rawBPToBP_of_lt (by simp [rawConstBP])]
  rfl

theorem rawBPValid_rawLitBP {numVars r : ℕ} (hr : r < numVars) (pol : Bool) :
    rawBPValid numVars (rawLitBP r pol) = true := by
  cases pol <;>
    simp [rawBPValid_eq, rawLitBP, hr, List.zipIdx]

theorem eval_rawLitBP {order : List ℕ} {r : ℕ} (hr : r < order.length) (pol : Bool)
    (α : ℕ → Bool) :
    (rawBPToBP order (rawLitBP r pol)).eval α = (α (order[r]'hr) == pol) := by
  have h23 : (rawLitBP r pol).2 < (rawLitBP r pol).1.length := by simp [rawLitBP]
  rw [BranchingProgram.eval, rawBPToBP_of_lt h23]
  rw [eval_rawBPToNodes_step]
  have h0 : (rawBPToNodes order (rawLitBP r pol).1 3).eval α ⟨0, by omega⟩ = false := by
    rw [eval_rawBPToNodes_step]; simp [rawLitBP]
  have h1 : (rawBPToNodes order (rawLitBP r pol).1 3).eval α ⟨1, by omega⟩ = true := by
    rw [eval_rawBPToNodes_step]; simp [rawLitBP]
  cases pol with
  | false =>
    simp only [rawLitBP, List.getD_cons_succ, List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte,
      rawStepToStep_inr, list_getD_eq_getElem _ _ hr]
    rw [dite_eq_left_of_eq_true (eq_true (by omega : 1 < 2 ∧ 0 < 2))]
    cases hα : α (order[r]'hr) with
    | false => simpa [hα, rawLitBP] using h1
    | true => simpa [hα, rawLitBP] using h0
  | true =>
    simp only [rawLitBP, List.getD_cons_succ, List.getD_cons_zero, ↓reduceIte,
      rawStepToStep_inr, list_getD_eq_getElem _ _ hr]
    rw [dite_eq_left_of_eq_true (eq_true (by omega : 0 < 2 ∧ 1 < 2))]
    cases hα : α (order[r]'hr) with
    | false => simpa [hα, rawLitBP] using h0
    | true => simpa [hα, rawLitBP] using h1

private theorem length_iterate_rawClauseFalseReachStep (order : List ℕ) (c : Clause ℕ) (D : RawBP)
    (n : ℕ) : ((rawClauseFalseReachStep order c D)^[n] []).length = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', rawClauseFalseReachStep]
    simp [ih]

private theorem getD_iterate_rawClauseFalseReachStep_lt (order : List ℕ) (c : Clause ℕ)
    (D : RawBP) : ∀ (k n : ℕ), k < n →
      ((rawClauseFalseReachStep order c D)^[n] []).getD k false =
        ((rawClauseFalseReachStep order c D)^[k + 1] []).getD k false := by
  intro k n hkn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hkn)
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', rawClauseFalseReachStep]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [length_iterate_rawClauseFalseReachStep]; omega)]
    simpa only [List.getD_eq_getElem?_getD] using ih (by omega)

theorem rawClauseIsTaut_eq_true_iff (c : Clause ℕ) :
    rawClauseIsTaut c = true ↔ ClauseIsTaut c := by
  simp only [rawClauseIsTaut, clauseIsTaut_iff, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne]
  constructor
  · rintro ⟨⟨v, b⟩, h1, ⟨v', b'⟩, h2, hv, hb⟩
    subst hv
    cases b <;> cases b' <;> simp at hb
    · exact ⟨v, h2, h1⟩
    · exact ⟨v, h1, h2⟩
  · rintro ⟨v, h1, h2⟩
    exact ⟨(v, true), h1, (v, false), h2, rfl, by simp⟩

theorem rawClauseFalseReach_eq_true_iff {order : List ℕ} (hnd : order.Nodup)
    {c : Clause ℕ} (hnt : ¬ ClauseIsTaut c) {D : RawBP}
    (hD : rawBPValid order.length D = true) :
    rawClauseFalseReach order c D = true ↔
      ∃ α : ℕ → Bool, c.eval α = false ∧ (rawBPToBP order D).eval α = true := by
  obtain ⟨hD_st, hD_nd⟩ := rawBPValid_node_info hD
  set m := D.1.length
  set ND := rawBPToNodes order D.1 m
  have hne_ord : ∀ (a b : ℕ) (ha : a < order.length) (hb : b < order.length),
      a ≠ b → order[a]'ha ≠ order[b]'hb := fun a b ha hb hne heq => by
    have hinj := List.nodup_iff_injective_getElem.1 hnd (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq
    exact hne (congrArg Fin.val hinj)
  let falsify (α : ℕ → Bool) : ℕ → Bool := fun v =>
    if (v, true) ∈ c then false
    else if (v, false) ∈ c then true
    else α v
  have hfalsify_c : ∀ α, c.eval (falsify α) = false := by
    intro α
    by_contra h
    have ht : c.eval (falsify α) = true := by cases hc : c.eval (falsify α) <;> simp_all
    obtain ⟨⟨v, b⟩, hmem, hev⟩ := (Clause.eval_eq_true_iff _ _).1 ht
    simp only [falsify] at hev
    cases b with
    | true => simp [hmem] at hev
    | false =>
      have hno : (v, true) ∉ c := fun h1 => hnt ⟨v, h1, hmem⟩
      simp [hno, hmem] at hev
  have hdp : ∀ (k : ℕ) (hk : k < m),
      (((rawClauseFalseReachStep order c D)^[m] []).getD k false = true ↔
        ∃ α : ℕ → Bool, c.eval α = false ∧ ND.eval α ⟨k, hk⟩ = true) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rw [getD_iterate_rawClauseFalseReachStep_lt order c D k m hk,
        Function.iterate_succ_apply', rawClauseFalseReachStep]
      have hlen_k := length_iterate_rawClauseFalseReachStep order c D k
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_k]), hlen_k,
        Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      have hget : ∀ j < k, ((rawClauseFalseReachStep order c D)^[k] []).getD j false =
          ((rawClauseFalseReachStep order c D)^[m] []).getD j false := fun j hj => by
        rw [getD_iterate_rawClauseFalseReachStep_lt order c D j k hj,
          getD_iterate_rawClauseFalseReachStep_lt order c D j m (by omega)]
      have hinf := hD_nd k hk
      cases hst : D.1.getD k (.inl false) with
      | inl b =>
        simp only [Sum.elim_inl]
        have hev : ∀ α, ND.eval α ⟨k, hk⟩ = b := fun α => by
          rw [eval_rawBPToNodes_step, hst]; rfl
        simp only [hev]
        constructor
        · intro hb; exact ⟨falsify (fun _ => false), hfalsify_c _, hb⟩
        · rintro ⟨_, _, hb⟩; exact hb
      | inr t =>
        rcases t with ⟨r, lo, hi⟩
        rw [hst] at hinf
        simp only [Sum.elim_inr]
        set v := order.getD r 0
        have hv_eq : v = order[r]'hinf.1 := list_getD_eq_getElem _ _ hinf.1
        have hpos_iff : (c.any fun l => l.1 == v && l.2) = true ↔ (v, true) ∈ c := by
          simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
          constructor
          · rintro ⟨⟨x, b⟩, hmem, rfl, rfl⟩; exact hmem
          · intro hmem; exact ⟨(v, true), hmem, rfl, rfl⟩
        have hneg_iff : (c.any fun l => l.1 == v && !l.2) = true ↔ (v, false) ∈ c := by
          simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
          constructor
          · rintro ⟨⟨x, b⟩, hmem, rfl, rfl⟩; exact hmem
          · intro hmem; exact ⟨(v, false), hmem, rfl, rfl⟩
        have hev : ∀ α, ND.eval α ⟨k, hk⟩ =
            if α v then ND.eval α ⟨hi, by omega⟩ else ND.eval α ⟨lo, by omega⟩ := fun α => by
          rw [eval_rawBPToNodes_step, hst]
          simp only [rawStepToStep_inr, hinf.2.1, hinf.2.2.1, and_self, ↓reduceDIte, v]
          cases α (order.getD r 0) <;> rfl
        by_cases hpos : (c.any fun l => l.1 == v && l.2) = true
        · simp only [hpos, ↓reduceIte]
          rw [hget lo hinf.2.1, ih lo hinf.2.1 (by omega)]
          have hvt : (v, true) ∈ c := hpos_iff.1 hpos
          constructor
          · rintro ⟨α, hαc, hαlo⟩
            have hαv : α v = false := by
              by_contra h1
              have htrue : α v = true := by cases hx : α v <;> simp_all
              have := (Clause.eval_eq_true_iff α c).2 ⟨(v, true), hvt, by simp [htrue]⟩
              rw [hαc] at this; cases this
            exact ⟨α, hαc, by rw [hev, hαv]; exact hαlo⟩
          · rintro ⟨α, hαc, hαk⟩
            have hαv : α v = false := by
              by_contra h1
              have htrue : α v = true := by cases hx : α v <;> simp_all
              have := (Clause.eval_eq_true_iff α c).2 ⟨(v, true), hvt, by simp [htrue]⟩
              rw [hαc] at this; cases this
            rw [hev, hαv] at hαk
            exact ⟨α, hαc, hαk⟩
        · simp only [hpos, Bool.false_eq_true, ↓reduceIte]
          by_cases hneg : (c.any fun l => l.1 == v && !l.2) = true
          · simp only [hneg, ↓reduceIte]
            rw [hget hi hinf.2.2.1, ih hi hinf.2.2.1 (by omega)]
            have hvf : (v, false) ∈ c := hneg_iff.1 hneg
            constructor
            · rintro ⟨α, hαc, hαhi⟩
              have hαv : α v = true := by
                by_contra h1
                have hfalse : α v = false := by cases hx : α v <;> simp_all
                have := (Clause.eval_eq_true_iff α c).2 ⟨(v, false), hvf, by simp [hfalse]⟩
                rw [hαc] at this; cases this
              exact ⟨α, hαc, by rw [hev, hαv]; exact hαhi⟩
            · rintro ⟨α, hαc, hαk⟩
              have hαv : α v = true := by
                by_contra h1
                have hfalse : α v = false := by cases hx : α v <;> simp_all
                have := (Clause.eval_eq_true_iff α c).2 ⟨(v, false), hvf, by simp [hfalse]⟩
                rw [hαc] at this; cases this
              rw [hev, hαv] at hαk
              exact ⟨α, hαc, hαk⟩
          · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
            rw [hget lo hinf.2.1, hget hi hinf.2.2.1, Bool.or_eq_true,
              ih lo hinf.2.1 (by omega), ih hi hinf.2.2.1 (by omega)]
            have hno_t : (v, true) ∉ c := fun h => hpos (hpos_iff.2 h)
            have hno_f : (v, false) ∉ c := fun h => hneg (hneg_iff.2 h)
            have hupd_c : ∀ (α : ℕ → Bool) (b : Bool), c.eval α = false →
                c.eval (Function.update α v b) = false := fun α b hc => by
              rw [← hc]
              refine clause_eval_eq_of_agree_local fun l hl => ?_
              have hne : l.1 ≠ v := fun heq => by
                cases l with
                | mk x pol =>
                  simp only at heq; subst heq
                  cases pol with
                  | true => exact hno_t hl
                  | false => exact hno_f hl
              exact Function.update_of_ne hne b α
            constructor
            · rintro (⟨α, hαc, hαlo⟩ | ⟨α, hαc, hαhi⟩)
              · refine ⟨Function.update α v false, hupd_c α false hαc, ?_⟩
                rw [hev, Function.update_self]
                simp only [Bool.false_eq_true, ↓reduceIte]
                have heq := eval_rawBPToNodes_eq_of_rank_lt hD_nd (r₀ := r + 1)
                  (fun r' hr' hge => by
                    have hne : order[r']'hr' ≠ v := by
                      rw [hv_eq]; exact hne_ord r' r hr' hinf.1 (by omega)
                    exact Function.update_of_ne hne false α)
                  ⟨lo, by omega⟩ (by dsimp only; have := hinf.2.2.2.1; omega)
                rw [heq]; exact hαlo
              · refine ⟨Function.update α v true, hupd_c α true hαc, ?_⟩
                rw [hev, Function.update_self]
                simp only [↓reduceIte]
                have heq := eval_rawBPToNodes_eq_of_rank_lt hD_nd (r₀ := r + 1)
                  (fun r' hr' hge => by
                    have hne : order[r']'hr' ≠ v := by
                      rw [hv_eq]; exact hne_ord r' r hr' hinf.1 (by omega)
                    exact Function.update_of_ne hne true α)
                  ⟨hi, by omega⟩ (by dsimp only; have := hinf.2.2.2.2; omega)
                rw [heq]; exact hαhi
            · rintro ⟨α, hαc, hαk⟩
              rw [hev] at hαk
              cases hbit : α v with
              | false => left; exact ⟨α, hαc, by simpa [hbit] using hαk⟩
              | true => right; exact ⟨α, hαc, by simpa [hbit] using hαk⟩
  have hD_ev : ∀ α, (rawBPToBP order D).eval α = ND.eval α ⟨D.2, hD_st⟩ := fun α => by
    rw [BranchingProgram.eval, rawBPToBP_of_lt hD_st]
  unfold rawClauseFalseReach
  simp only [hD_ev]
  exact hdp D.2 hD_st

theorem rawCheckAxiomClause_spec {order : List ℕ} (hnd : order.Nodup) {c : Clause ℕ} {D : RawBP}
    (hD : rawBPValid order.length D = true) :
    rawCheckAxiomClause order c D = true →
      ∀ α : ℕ → Bool, (rawBPToBP order D).eval α = c.eval α := by
  intro hchk α
  unfold rawCheckAxiomClause at hchk
  by_cases htaut : rawClauseIsTaut c = true
  · simp only [htaut, ↓reduceIte, Bool.not_eq_true'] at hchk
    have hc_true : c.eval α = true := by
      obtain ⟨v, h1, h2⟩ := (rawClauseIsTaut_eq_true_iff c).1 htaut
      rw [Clause.eval_eq_true_iff]
      cases hv : α v with
      | true => exact ⟨(v, true), h1, by simp [hv]⟩
      | false => exact ⟨(v, false), h2, by simp [hv]⟩
    have hD_true : (rawBPToBP order D).eval α = true := by
      by_contra hne
      have hf : (rawBPToBP order D).eval α = false := by
        cases hx : (rawBPToBP order D).eval α <;> simp_all
      have hbad : rawPairBad (fun a _ => !a) D (rawConstBP false) = true :=
        (rawPairBad_eq_true_iff hnd (fun a _ => !a) hD (rawBPValid_rawConstBP _ _)).2
          ⟨α, by simp [hf]⟩
      rw [hchk] at hbad; cases hbad
    rw [hc_true, hD_true]
  · simp only [htaut, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, Bool.not_eq_true'] at hchk
    obtain ⟨⟨hvars, hlit_imp⟩, hreach⟩ := hchk
    have hnt : ¬ ClauseIsTaut c := fun h => htaut ((rawClauseIsTaut_eq_true_iff c).2 h)
    cases hc : c.eval α with
    | true =>
      obtain ⟨l, hlc, hl_ev⟩ := (Clause.eval_eq_true_iff _ _).1 hc
      have hrl : order.idxOf l.1 < order.length := hvars l hlc
      have hno := hlit_imp l hlc
      by_contra hne
      have hf : (rawBPToBP order D).eval α = false := by
        cases hx : (rawBPToBP order D).eval α <;> simp_all
      have hbad : rawPairBad (fun a b => a && !b) (rawLitBP (order.idxOf l.1) l.2) D = true := by
        refine (rawPairBad_eq_true_iff hnd _ (rawBPValid_rawLitBP hrl l.2) hD).2 ⟨α, ?_⟩
        rw [eval_rawLitBP hrl l.2, List.getElem_idxOf hrl, hf]
        have hl_eq : α l.1 = l.2 := by simpa [Literal.eval] using hl_ev
        simp [hl_eq]
      rw [hno] at hbad; cases hbad
    | false =>
      by_contra hne
      have ht : (rawBPToBP order D).eval α = true := by
        cases hx : (rawBPToBP order D).eval α <;> simp_all
      have hbad : rawClauseFalseReach order c D = true :=
        (rawClauseFalseReach_eq_true_iff hnd hnt hD).2 ⟨α, hc, ht⟩
      rw [hreach] at hbad; cases hbad

/-- **Soundness of `verifyOBDDProof`**: any accepted `(order, steps)` decodes to an actual
`IsOBDDRefutation (orderRank order) φ ds` of size `rawProofSize (order, steps)`. -/
theorem verifyOBDDProof_sound {φ : CNF ℕ} {pf : RawProof}
    (hver : verifyOBDDProof φ pf = true) :
    pf.1.Nodup ∧
    ∃ ds : List (BranchingProgram ℕ Bool),
      IsOBDDRefutation (orderRank pf.1) φ ds ∧ obddProofSize ds = rawProofSize pf := by
  unfold verifyOBDDProof at hver
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hver
  obtain ⟨⟨⟨hnd_b, hpos⟩, hsteps⟩, hlast_false⟩ := hver
  have hnd : pf.1.Nodup := (rawOrderDistinct_eq_true_iff pf.1).1 hnd_b
  refine ⟨hnd, ?_⟩
  let order := pf.1
  let steps := pf.2
  have hval_at : ∀ i < steps.length,
      rawBPValid order.length (steps.getD i (rawConstBP false, .inl 0)).1 = true := fun i hi => by
    have hmem : (steps[i]'hi, i) ∈ steps.zipIdx := by simp [List.mem_zipIdx_iff_getElem?, hi]
    have hok := hsteps _ hmem
    rw [list_getD_eq_getElem _ _ hi]
    exact hok.1
  have hpref : ∀ k ≤ steps.length,
      ∃ ds : List (BranchingProgram ℕ Bool),
        IsOBDDProof (orderRank order) φ ds ∧
        ds.length = k ∧
        obddProofSize ds = ((steps.take k).map fun s => s.1.1.length).sum ∧
        ∀ i < k, rawBPToBP order (steps.getD i (rawConstBP false, .inl 0)).1 ∈ ds := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[], .nil, rfl, by simp, fun _ h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨ds, hds_pf, hds_len, hds_sz, hds_mem⟩ := ih (Nat.le_of_succ_le hk)
      have hmem_k : (steps[k]'(by omega), k) ∈ steps.zipIdx := by
        simp [List.mem_zipIdx_iff_getElem?, show k < steps.length by omega]
      obtain ⟨hbp_valid, hrule_ok⟩ := hsteps _ hmem_k
      have hbp_obdd : IsOBDD (orderRank order) (rawBPToBP order (steps[k]'(by omega)).1) :=
        isOBDD_rawBPToBP hnd hbp_valid
      have hbp_sz : (rawBPToBP order (steps[k]'(by omega)).1).size =
          (steps[k]'(by omega)).1.1.length :=
        size_rawBPToBP (rawBPValid_node_info hbp_valid).1
      have hpf_next : IsOBDDProof (orderRank order) φ
          (rawBPToBP order (steps[k]'(by omega)).1 :: ds) := by
        cases hrl : (steps[k]'(by omega)).2 with
        | inl ci =>
          simp only [hrl, Sum.elim_inl, Bool.and_eq_true, decide_eq_true_eq] at hrule_ok
          have hc_mem : φ.getD ci [] ∈ φ := by
            rw [list_getD_eq_getElem _ _ hrule_ok.1]; exact List.getElem_mem hrule_ok.1
          exact .axiomClause hds_pf hbp_obdd hc_mem
            (rawCheckAxiomClause_spec hnd hbp_valid hrule_ok.2)
        | inr r2 =>
          cases r2 with
          | inl jk =>
            simp only [hrl, Sum.elim_inr, Sum.elim_inl, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true'] at hrule_ok
            obtain ⟨⟨hj, hk'⟩, hneq⟩ := hrule_ok
            have hval_j := hval_at jk.1 (by omega)
            have hval_k' := hval_at jk.2 (by omega)
            have hprod_val := rawBPValid_rawProdBP hval_j hval_k'
            refine .conj hds_pf hbp_obdd (hds_mem jk.1 hj) (hds_mem jk.2 hk') fun α => ?_
            by_contra hne
            have hbad : rawPairBad (fun a b => a != b) (steps[k]'(by omega)).1
                (rawProdBP (steps.getD jk.1 (rawConstBP false, .inl 0)).1
                  (steps.getD jk.2 (rawConstBP false, .inl 0)).1) = true := by
              refine (rawPairBad_eq_true_iff hnd _ hbp_valid hprod_val).2 ⟨α, ?_⟩
              rw [eval_rawProdBP hval_j hval_k']
              exact bne_iff_ne.2 hne
            rw [hneq] at hbad; cases hbad
          | inr j =>
            simp only [hrl, Sum.elim_inr, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true'] at hrule_ok
            obtain ⟨hj, hnoimp⟩ := hrule_ok
            have hval_j := hval_at j (by omega)
            refine .weaken hds_pf hbp_obdd (hds_mem j hj) fun α hα => ?_
            by_contra hne
            have hf : (rawBPToBP order (steps[k]'(by omega)).1).eval α = false := by
              cases hx : (rawBPToBP order (steps[k]'(by omega)).1).eval α <;> simp_all
            have hbad : rawPairBad (fun a b => a && !b)
                (steps.getD j (rawConstBP false, .inl 0)).1 (steps[k]'(by omega)).1 = true :=
              (rawPairBad_eq_true_iff hnd _ hval_j hbp_valid).2 ⟨α, by rw [hα, hf]; rfl⟩
            rw [hnoimp] at hbad; cases hbad
      refine ⟨rawBPToBP order (steps[k]'(by omega)).1 :: ds, hpf_next, by simp [hds_len], ?_, ?_⟩
      · rw [obddProofSize_cons, hbp_sz, hds_sz,
          List.take_succ_eq_append_getElem (by omega)]
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        omega
      · intro i hi
        by_cases hik : i = k
        · subst hik
          rw [list_getD_eq_getElem _ _ (by omega)]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hds_mem i (by omega))
  obtain ⟨ds, hds_pf, _, hds_sz, hds_mem⟩ := hpref steps.length le_rfl
  rw [List.take_length] at hds_sz
  have hlast_idx : steps.length - 1 < steps.length := by
    change pf.2.length - 1 < pf.2.length; omega
  have hlast_val := hval_at (steps.length - 1) hlast_idx
  refine ⟨ds, ⟨hds_pf, rawBPToBP order (steps.getD (steps.length - 1) (rawConstBP false, .inl 0)).1,
    hds_mem (steps.length - 1) hlast_idx, fun α => ?_⟩, hds_sz⟩
  by_contra hne
  have ht : (rawBPToBP order (steps.getD (steps.length - 1) (rawConstBP false, .inl 0)).1).eval α =
      true := by
    let last := (steps.getD (steps.length - 1) (rawConstBP false, .inl 0)).1
    cases hx : (rawBPToBP order last).eval α <;> simp_all [last]
  have hbad : rawPairBad (fun a _ => a)
      (steps.getD (steps.length - 1) (rawConstBP false, .inl 0)).1 (rawConstBP false) = true :=
    (rawPairBad_eq_true_iff hnd _ hlast_val (rawBPValid_rawConstBP _ _)).2 ⟨α, ht⟩
  rw [hlast_false] at hbad; cases hbad

/-! ### Part 2: Polynomial-Time Certifiability of `verifyOBDDProof` -/

private theorem computableInPolyTime_rawOrderDistinct :
    ComputableInPolyTime rawOrderDistinct (encList encNat) encBool := by
  have heq : rawOrderDistinct =
      fun order => order.zipIdx.all fun p => decide (order.idxOf p.1 = p.2) :=
    funext rawOrderDistinct_eq
  rw [heq]
  fun_prop

private theorem computableInPolyTime_rawBPValid :
    ComputableInPolyTime (fun p : ℕ × RawBP => rawBPValid p.1 p.2)
      (encPair encUnary encRawBP) encBool := by
  have hrank : ComputableInPolyTime
      (fun p : (ℕ × RawBP) × (RawStep × ℕ) =>
        p.2.1.elim (fun _ => true) fun t =>
          decide (t.1 < p.1.1) &&
          decide (t.2.1 < p.2.2) &&
          decide (t.2.2 < p.2.2) &&
          decide (t.1 < rawStepRank p.1.1 (p.1.2.1.getD t.2.1 (.inl false))) &&
          decide (t.1 < rawStepRank p.1.1 (p.1.2.1.getD t.2.2 (.inl false))))
      (encPair (encPair encUnary encRawBP) (encPair encRawStep encUnary)) encBool := by
    simp_rw [rawStepRank_eq]
    fun_prop
  simp_rw [rawBPValid_eq]
  exact bool_and'
    (unary_lt' ((snd (encList encRawStep) encUnary).comp (snd encUnary encRawBP))
      ((length_list encRawStep).comp
        ((fst (encList encRawStep) encUnary).comp (snd encUnary encRawBP))))
    (allWithInput ((zipIdx encRawStep).comp
      ((fst (encList encRawStep) encUnary).comp (snd encUnary encRawBP))) hrank)

/-- Flat inner branch for `rawPairBadBit` (no `RawStep` in input). -/
private def rawPairBadBranch
    (q : ((ℕ × ℕ × ℕ) × List Bool) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) : Bool :=
  let m₂ := q.1.1.1
  let u := q.1.1.2.1
  let v := q.1.1.2.2
  let dp := q.1.2
  let tA := q.2.1
  let tB := q.2.2
  if tA.1 == tB.1 then
    dp.getD (tA.2.1 * m₂ + tB.2.1) false || dp.getD (tA.2.2 * m₂ + tB.2.2) false
  else if decide (tA.1 < tB.1) then
    dp.getD (tA.2.1 * m₂ + v) false || dp.getD (tA.2.2 * m₂ + v) false
  else
    dp.getD (u * m₂ + tB.2.1) false || dp.getD (u * m₂ + tB.2.2) false

private theorem computableInPolyTime_rawPairBadBranch :
    ComputableInPolyTime rawPairBadBranch
      (encPair (encPair (encPair encUnary (encPair encUnary encUnary)) encBits)
        (encPair (encPair encUnary (encPair encUnary encUnary))
          (encPair encUnary (encPair encUnary encUnary)))) encBool := by
  let encT := encPair encUnary (encPair encUnary encUnary)
  let encIn := encPair (encPair encT encBits) (encPair encT encT)
  have h1 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ) × List Bool) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) =>
        q.1.2.getD (q.2.1.2.1 * q.1.1.1 + q.2.2.2.1) false ||
        q.1.2.getD (q.2.1.2.2 * q.1.1.1 + q.2.2.2.2) false) encIn encBool :=
    bool_or' (bitsGetDWithInput (by fun_prop) (by fun_prop) false)
      (bitsGetDWithInput (by fun_prop) (by fun_prop) false)
  have h2 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ) × List Bool) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) =>
        q.1.2.getD (q.2.1.2.1 * q.1.1.1 + q.1.1.2.2) false ||
        q.1.2.getD (q.2.1.2.2 * q.1.1.1 + q.1.1.2.2) false) encIn encBool :=
    bool_or' (bitsGetDWithInput (by fun_prop) (by fun_prop) false)
      (bitsGetDWithInput (by fun_prop) (by fun_prop) false)
  have h3 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ) × List Bool) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) =>
        q.1.2.getD (q.1.1.2.1 * q.1.1.1 + q.2.2.2.1) false ||
        q.1.2.getD (q.1.1.2.1 * q.1.1.1 + q.2.2.2.2) false) encIn encBool :=
    bool_or' (bitsGetDWithInput (by fun_prop) (by fun_prop) false)
      (bitsGetDWithInput (by fun_prop) (by fun_prop) false)
  have heq : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ) × List Bool) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) => q.2.1.1 == q.2.2.1)
      encIn encBool :=
    (by fun_prop : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ) × List Bool) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) => q.2.1.1)
      encIn encUnary).beq (by fun_prop)
  unfold rawPairBadBranch
  exact heq.ite' h1 ((unary_lt' (by fun_prop) (by fun_prop)).ite' h2 h3)

/-- Flat helper for `rawPairBadStep` (no nested `RawBP` inside `if`/`elim`). -/
private def rawPairBadBit (bad : Bool → Bool → Bool)
    (q : ((ℕ × ℕ × ℕ) × List Bool) × (RawStep × RawStep)) : Bool :=
  let m₂ := q.1.1.1
  let u := q.1.1.2.1
  let v := q.1.1.2.2
  let dp := q.1.2
  q.2.1.elim
    (fun a => q.2.2.elim
      (fun b => bad a b)
      (fun tB => dp.getD (u * m₂ + tB.2.1) false || dp.getD (u * m₂ + tB.2.2) false))
    (fun tA => q.2.2.elim
      (fun _ => dp.getD (tA.2.1 * m₂ + v) false || dp.getD (tA.2.2 * m₂ + v) false)
      (fun tB =>
        if tA.1 == tB.1 then
          dp.getD (tA.2.1 * m₂ + tB.2.1) false || dp.getD (tA.2.2 * m₂ + tB.2.2) false
        else if tA.1 < tB.1 then
          dp.getD (tA.2.1 * m₂ + v) false || dp.getD (tA.2.2 * m₂ + v) false
        else
          dp.getD (u * m₂ + tB.2.1) false || dp.getD (u * m₂ + tB.2.2) false))

private theorem computableInPolyTime_rawPairBadBit (bad : Bool → Bool → Bool) :
    ComputableInPolyTime (rawPairBadBit bad)
      (encPair (encPair (encPair encUnary (encPair encUnary encUnary)) encBits)
        (encPair encRawStep encRawStep)) encBool := by
  let encT := encPair encUnary (encPair encUnary encUnary)
  let encCtx := encPair (encPair encT encBits) (encPair encRawStep encRawStep)
  have hbad : ComputableInPolyTime (fun p : Bool × Bool => bad p.1 p.2)
      (encPair encBool encBool) encBool := of_finite _
  have hL : ComputableInPolyTime
      (fun p : (((ℕ × ℕ × ℕ) × List Bool) × (RawStep × RawStep)) × Bool =>
        p.1.2.2.elim
          (fun b => bad p.2 b)
          (fun tB => p.1.1.2.getD (p.1.1.1.2.1 * p.1.1.1.1 + tB.2.1) false ||
            p.1.1.2.getD (p.1.1.1.2.1 * p.1.1.1.1 + tB.2.2) false))
      (encPair encCtx encBool) encBool :=
    sumElimWithInput (by fun_prop)
      (hbad.comp (pair ((snd _ _).comp (fst _ _)) (snd _ _)))
      (bool_or' (bitsGetDWithInput (by fun_prop) (by fun_prop) false)
        (bitsGetDWithInput (by fun_prop) (by fun_prop) false))
  have hRR : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ × ℕ) × List Bool) × (RawStep × RawStep)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        if p.1.2.1 == p.2.1 then
          p.1.1.1.2.getD (p.1.2.2.1 * p.1.1.1.1.1 + p.2.2.1) false ||
            p.1.1.1.2.getD (p.1.2.2.2 * p.1.1.1.1.1 + p.2.2.2) false
        else if p.1.2.1 < p.2.1 then
          p.1.1.1.2.getD (p.1.2.2.1 * p.1.1.1.1.1 + p.1.1.1.1.2.2) false ||
            p.1.1.1.2.getD (p.1.2.2.2 * p.1.1.1.1.1 + p.1.1.1.1.2.2) false
        else
          p.1.1.1.2.getD (p.1.1.1.1.2.1 * p.1.1.1.1.1 + p.2.2.1) false ||
            p.1.1.1.2.getD (p.1.1.1.1.2.1 * p.1.1.1.1.1 + p.2.2.2) false)
      (encPair (encPair encCtx encT) encT) encBool := by
    have hproj : ComputableInPolyTime
        (fun p : ((((ℕ × ℕ × ℕ) × List Bool) × (RawStep × RawStep)) × (ℕ × ℕ × ℕ)) ×
            (ℕ × ℕ × ℕ) =>
          (p.1.1.1, (p.1.2, p.2)))
        (encPair (encPair encCtx encT) encT)
        (encPair (encPair encT encBits) (encPair encT encT)) := by fun_prop
    convert computableInPolyTime_rawPairBadBranch.comp hproj using 1
    funext p
    simp [rawPairBadBranch, decide_eq_true_eq]
  have hR : ComputableInPolyTime
      (fun p : (((ℕ × ℕ × ℕ) × List Bool) × (RawStep × RawStep)) × (ℕ × ℕ × ℕ) =>
        p.1.2.2.elim
          (fun _ => p.1.1.2.getD (p.2.2.1 * p.1.1.1.1 + p.1.1.1.2.2) false ||
            p.1.1.2.getD (p.2.2.2 * p.1.1.1.1 + p.1.1.1.2.2) false)
          (fun tB =>
            if p.2.1 == tB.1 then
              p.1.1.2.getD (p.2.2.1 * p.1.1.1.1 + tB.2.1) false ||
                p.1.1.2.getD (p.2.2.2 * p.1.1.1.1 + tB.2.2) false
            else if p.2.1 < tB.1 then
              p.1.1.2.getD (p.2.2.1 * p.1.1.1.1 + p.1.1.1.2.2) false ||
                p.1.1.2.getD (p.2.2.2 * p.1.1.1.1 + p.1.1.1.2.2) false
            else
              p.1.1.2.getD (p.1.1.1.2.1 * p.1.1.1.1 + tB.2.1) false ||
                p.1.1.2.getD (p.1.1.1.2.1 * p.1.1.1.1 + tB.2.2) false))
      (encPair encCtx encT) encBool :=
    sumElimWithInput (by fun_prop)
      (bool_or' (bitsGetDWithInput (by fun_prop) (by fun_prop) false)
        (bitsGetDWithInput (by fun_prop) (by fun_prop) false))
      hRR
  unfold rawPairBadBit
  exact sumElimWithInput (by fun_prop) hL hR

private theorem computableInPolyTime_rawPairBad (bad : Bool → Bool → Bool) :
    ComputableInPolyTime (fun p : RawBP × RawBP => rawPairBad bad p.1 p.2)
      (encPair encRawBP encRawBP) encBool := by
  have hstep : ComputableInPolyTime
      (fun p : (RawBP × RawBP) × List Bool => rawPairBadStep bad p.1.1 p.1.2 p.2)
      (encPair (encPair encRawBP encRawBP) encBits) encBits := by
    have hunpack : ComputableInPolyTime
        (fun p : (RawBP × RawBP) × List Bool =>
          (((p.1.2.1.length, p.2.length / p.1.2.1.length, p.2.length % p.1.2.1.length), p.2),
            (p.1.1.1.getD (p.2.length / p.1.2.1.length) (.inl false),
             p.1.2.1.getD (p.2.length % p.1.2.1.length) (.inl false))))
        (encPair (encPair encRawBP encRawBP) encBits)
        (encPair (encPair (encPair encUnary (encPair encUnary encUnary)) encBits)
          (encPair encRawStep encRawStep)) := by
      fun_prop
    have hbit := (computableInPolyTime_rawPairBadBit bad).comp hunpack
    have hcomb := bitsAppend (snd _ _)
      ((of_eq (f := fun b => [b]) (encIn := encBool) (encOut := encBits) fun _ => rfl).comp hbit)
    exact hcomb
  obtain ⟨hiter, _⟩ := iterateWith_spec
    (par := id) (count := fun p : RawBP × RawBP => p.1.1.length * p.2.1.length)
    (init := fun _ => ([] : List Bool))
    (step := fun (p : RawBP × RawBP) (dp : List Bool) => rawPairBadStep bad p.1 p.2 dp)
    (encIn := encPair encRawBP encRawBP) (encPar := encPair encRawBP encRawBP)
    (encState := encBits)
    id' (by fun_prop) (const []) hstep
    (fun _ i dp => dp.length = i)
    (fun _ => rfl)
    (fun p i dp _ h => by rw [length_rawPairBadStep, h])
    (size := fun p : RawBP × RawBP => p.1.1.length * p.2.1.length)
    (polyBounded (by fun_prop))
    (fun _ i dp hi h => by simp [h, hi])
  simp_rw [rawPairBad_eq]
  exact bitsGetDWithInput hiter (by fun_prop) false

/-- Flat inner branch for `rawProdCell` (no `RawStep` in input). -/
private def rawProdBranch
    (q : (ℕ × ℕ × ℕ) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) : RawStep :=
  let m₂ := q.1.1
  let u := q.1.2.1
  let v := q.1.2.2
  let tA := q.2.1
  let tB := q.2.2
  if tA.1 == tB.1 then
    Sum.inr (tA.1, tA.2.1 * m₂ + tB.2.1, tA.2.2 * m₂ + tB.2.2)
  else if decide (tA.1 < tB.1) then
    Sum.inr (tA.1, tA.2.1 * m₂ + v, tA.2.2 * m₂ + v)
  else
    Sum.inr (tB.1, u * m₂ + tB.2.1, u * m₂ + tB.2.2)

private theorem computableInPolyTime_rawProdBranch :
    ComputableInPolyTime rawProdBranch
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair (encPair encUnary (encPair encUnary encUnary))
          (encPair encUnary (encPair encUnary encUnary)))) encRawStep := by
  let encT := encPair encUnary (encPair encUnary encUnary)
  let encIn := encPair encT (encPair encT encT)
  have h1 : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) =>
        (Sum.inr (q.2.1.1, q.2.1.2.1 * q.1.1 + q.2.2.2.1, q.2.1.2.2 * q.1.1 + q.2.2.2.2) :
          RawStep)) encIn encRawStep := by fun_prop
  have h2 : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) =>
        (Sum.inr (q.2.1.1, q.2.1.2.1 * q.1.1 + q.1.2.2, q.2.1.2.2 * q.1.1 + q.1.2.2) :
          RawStep)) encIn encRawStep := by fun_prop
  have h3 : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) =>
        (Sum.inr (q.2.2.1, q.1.2.1 * q.1.1 + q.2.2.2.1, q.1.2.1 * q.1.1 + q.2.2.2.2) :
          RawStep)) encIn encRawStep := by fun_prop
  have heq : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) => q.2.1.1 == q.2.2.1)
      encIn encBool :=
    (by fun_prop : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) => q.2.1.1)
      encIn encUnary).beq (by fun_prop)
  unfold rawProdBranch
  exact heq.ite' h1 ((unary_lt' (by fun_prop) (by fun_prop)).ite' h2 h3)

/-- Flat helper for `rawProdBP` cell construction. -/
private def rawProdCell (q : (ℕ × ℕ × ℕ) × (RawStep × RawStep)) : RawStep :=
  let m₂ := q.1.1
  let u := q.1.2.1
  let v := q.1.2.2
  q.2.1.elim
    (fun a => q.2.2.elim
      (fun b => Sum.inl (a && b))
      (fun tB => Sum.inr (tB.1, u * m₂ + tB.2.1, u * m₂ + tB.2.2)))
    (fun tA => q.2.2.elim
      (fun _ => Sum.inr (tA.1, tA.2.1 * m₂ + v, tA.2.2 * m₂ + v))
      (fun tB =>
        if tA.1 == tB.1 then
          Sum.inr (tA.1, tA.2.1 * m₂ + tB.2.1, tA.2.2 * m₂ + tB.2.2)
        else if tA.1 < tB.1 then
          Sum.inr (tA.1, tA.2.1 * m₂ + v, tA.2.2 * m₂ + v)
        else
          Sum.inr (tB.1, u * m₂ + tB.2.1, u * m₂ + tB.2.2)))

private theorem computableInPolyTime_rawProdCell :
    ComputableInPolyTime rawProdCell
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair encRawStep encRawStep)) encRawStep := by
  let encT := encPair encUnary (encPair encUnary encUnary)
  let encCtx := encPair encT (encPair encRawStep encRawStep)
  have hL : ComputableInPolyTime
      (fun p : ((ℕ × ℕ × ℕ) × (RawStep × RawStep)) × Bool =>
        p.1.2.2.elim
          (fun b => Sum.inl (p.2 && b))
          (fun tB => Sum.inr (tB.1, p.1.1.2.1 * p.1.1.1 + tB.2.1, p.1.1.2.1 * p.1.1.1 + tB.2.2)))
      (encPair encCtx encBool) encRawStep :=
    sumElimWithInput (by fun_prop) (by fun_prop) (by fun_prop)
  have hRR : ComputableInPolyTime
      (fun p : (((ℕ × ℕ × ℕ) × (RawStep × RawStep)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        if p.1.2.1 == p.2.1 then
          Sum.inr (p.1.2.1, p.1.2.2.1 * p.1.1.1.1 + p.2.2.1, p.1.2.2.2 * p.1.1.1.1 + p.2.2.2)
        else if p.1.2.1 < p.2.1 then
          Sum.inr (p.1.2.1, p.1.2.2.1 * p.1.1.1.1 + p.1.1.1.2.2,
            p.1.2.2.2 * p.1.1.1.1 + p.1.1.1.2.2)
        else
          Sum.inr (p.2.1, p.1.1.1.2.1 * p.1.1.1.1 + p.2.2.1, p.1.1.1.2.1 * p.1.1.1.1 + p.2.2.2))
      (encPair (encPair encCtx encT) encT) encRawStep := by
    have hproj : ComputableInPolyTime
        (fun p : (((ℕ × ℕ × ℕ) × (RawStep × RawStep)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
          (p.1.1.1, (p.1.2, p.2)))
        (encPair (encPair encCtx encT) encT) (encPair encT (encPair encT encT)) := by fun_prop
    convert computableInPolyTime_rawProdBranch.comp hproj using 1
    funext p
    simp [rawProdBranch, decide_eq_true_eq]
  have hR : ComputableInPolyTime
      (fun p : ((ℕ × ℕ × ℕ) × (RawStep × RawStep)) × (ℕ × ℕ × ℕ) =>
        p.1.2.2.elim
          (fun _ => Sum.inr (p.2.1, p.2.2.1 * p.1.1.1 + p.1.1.2.2, p.2.2.2 * p.1.1.1 + p.1.1.2.2))
          (fun tB =>
            if p.2.1 == tB.1 then
              Sum.inr (p.2.1, p.2.2.1 * p.1.1.1 + tB.2.1, p.2.2.2 * p.1.1.1 + tB.2.2)
            else if p.2.1 < tB.1 then
              Sum.inr (p.2.1, p.2.2.1 * p.1.1.1 + p.1.1.2.2, p.2.2.2 * p.1.1.1 + p.1.1.2.2)
            else
              Sum.inr (tB.1, p.1.1.2.1 * p.1.1.1 + tB.2.1, p.1.1.2.1 * p.1.1.1 + tB.2.2)))
      (encPair encCtx encT) encRawStep :=
    sumElimWithInput (by fun_prop) (by fun_prop) hRR
  unfold rawProdCell
  exact sumElimWithInput (by fun_prop) hL hR

private theorem computableInPolyTime_rawProdBP :
    ComputableInPolyTime (fun p : RawBP × RawBP => rawProdBP p.1 p.2)
      (encPair encRawBP encRawBP) encRawBP := by
  have hunpack : ComputableInPolyTime
      (fun p : (RawBP × RawBP) × ℕ =>
        ((p.1.2.1.length, p.2 / p.1.2.1.length, p.2 % p.1.2.1.length),
          (p.1.1.1.getD (p.2 / p.1.2.1.length) (.inl false),
           p.1.2.1.getD (p.2 % p.1.2.1.length) (.inl false))))
      (encPair (encPair encRawBP encRawBP) encUnary)
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair encRawStep encRawStep)) := by
    fun_prop
  simp_rw [rawProdBP_eq]
  exact pair (mapWithInput (by fun_prop) (computableInPolyTime_rawProdCell.comp hunpack))
    (by fun_prop)

private theorem computableInPolyTime_litMatchPos :
    ComputableInPolyTime (fun q : ℕ × Literal ℕ => q.2.1 == q.1 && q.2.2)
      (encPair encNat (encPair encNat encBool)) encBool :=
  bool_and' (((fst encNat encBool).comp (snd _ _)).beq (fst _ _))
    ((snd encNat encBool).comp (snd _ _))

private theorem computableInPolyTime_litMatchNeg :
    ComputableInPolyTime (fun q : ℕ × Literal ℕ => q.2.1 == q.1 && !q.2.2)
      (encPair encNat (encPair encNat encBool)) encBool :=
  bool_and' (((fst encNat encBool).comp (snd _ _)).beq (fst _ _))
    (bool_not.comp ((snd encNat encBool).comp (snd _ _)))

private theorem computableInPolyTime_litOpp :
    ComputableInPolyTime (fun q : Literal ℕ × Literal ℕ => q.1.1 == q.2.1 && q.1.2 != q.2.2)
      (encPair (encPair encNat encBool) (encPair encNat encBool)) encBool :=
  bool_and'
    (((fst encNat encBool).comp (fst _ _)).beq ((fst encNat encBool).comp (snd _ _)))
    (((snd encNat encBool).comp (fst _ _)).bne ((snd encNat encBool).comp (snd _ _)))

private theorem computableInPolyTime_rawClauseFalseReach :
    ComputableInPolyTime
      (fun p : (List ℕ × Clause ℕ) × RawBP => rawClauseFalseReach p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encClause encNat)) encRawBP) encBool := by
  have hstep : ComputableInPolyTime
      (fun p : ((List ℕ × Clause ℕ) × RawBP) × List Bool =>
        rawClauseFalseReachStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encNat) (encClause encNat)) encRawBP) encBits)
      encBits := by
    have hbitFlat : ComputableInPolyTime
        (fun q : ((List ℕ × Clause ℕ) × List Bool) × RawStep =>
          q.2.elim (fun b => b) fun t =>
            let v := q.1.1.1.getD t.1 0
            let hasPos := q.1.1.2.any fun l => l.1 == v && l.2
            let hasNeg := q.1.1.2.any fun l => l.1 == v && !l.2
            if hasPos then q.1.2.getD t.2.1 false
            else if hasNeg then q.1.2.getD t.2.2 false
            else q.1.2.getD t.2.1 false || q.1.2.getD t.2.2 false)
        (encPair (encPair (encPair (encList encNat) (encClause encNat)) encBits) encRawStep)
        encBool := by
      let encQ := encPair (encPair (encList encNat) (encClause encNat)) encBits
      let encT := encPair encUnary (encPair encUnary encUnary)
      have hR : ComputableInPolyTime
          (fun p : (((List ℕ × Clause ℕ) × List Bool) × RawStep) × (ℕ × ℕ × ℕ) =>
            let v := p.1.1.1.1.getD p.2.1 0
            let hasPos := p.1.1.1.2.any fun l => l.1 == v && l.2
            let hasNeg := p.1.1.1.2.any fun l => l.1 == v && !l.2
            if hasPos then p.1.1.2.getD p.2.2.1 false
            else if hasNeg then p.1.1.2.getD p.2.2.2 false
            else p.1.1.2.getD p.2.2.1 false || p.1.1.2.getD p.2.2.2 false)
          (encPair (encPair encQ encRawStep) encT) encBool := by
        have hv : ComputableInPolyTime
            (fun p : ((((List ℕ × Clause ℕ) × List Bool) × RawStep) × (ℕ × ℕ × ℕ)) × Literal ℕ =>
              p.1.1.1.1.1.getD p.1.2.1 0)
            (encPair (encPair (encPair encQ encRawStep) encT) (encPair encNat encBool)) encNat :=
          listGetDWithInput (by fun_prop) (by fun_prop) 0
        have hpos : ComputableInPolyTime
            (fun p : (((List ℕ × Clause ℕ) × List Bool) × RawStep) × (ℕ × ℕ × ℕ) =>
              p.1.1.1.2.any fun l => l.1 == p.1.1.1.1.getD p.2.1 0 && l.2)
            (encPair (encPair encQ encRawStep) encT) encBool :=
          anyWithInput (by fun_prop) (computableInPolyTime_litMatchPos.comp (pair hv (snd _ _)))
        have hneg : ComputableInPolyTime
            (fun p : (((List ℕ × Clause ℕ) × List Bool) × RawStep) × (ℕ × ℕ × ℕ) =>
              p.1.1.1.2.any fun l => l.1 == p.1.1.1.1.getD p.2.1 0 && !l.2)
            (encPair (encPair encQ encRawStep) encT) encBool :=
          anyWithInput (by fun_prop) (computableInPolyTime_litMatchNeg.comp (pair hv (snd _ _)))
        exact hpos.ite' (bitsGetDWithInput (by fun_prop) (by fun_prop) false)
          (hneg.ite' (bitsGetDWithInput (by fun_prop) (by fun_prop) false)
            (bool_or' (bitsGetDWithInput (by fun_prop) (by fun_prop) false)
              (bitsGetDWithInput (by fun_prop) (by fun_prop) false)))
      exact sumElimWithInput (snd _ _) (snd _ _) hR
    have hunpack : ComputableInPolyTime
        (fun p : ((List ℕ × Clause ℕ) × RawBP) × List Bool =>
          ((p.1.1, p.2), p.1.2.1.getD p.2.length (.inl false)))
        (encPair (encPair (encPair (encList encNat) (encClause encNat)) encRawBP) encBits)
        (encPair (encPair (encPair (encList encNat) (encClause encNat)) encBits) encRawStep) := by
      fun_prop
    unfold rawClauseFalseReachStep
    exact bitsAppend (snd _ _)
      ((of_eq (f := fun b => [b]) (encIn := encBool) (encOut := encBits) fun _ => rfl).comp
        (hbitFlat.comp hunpack))
  obtain ⟨hiter, _⟩ := iterateWith_spec
    (par := id) (count := fun p : (List ℕ × Clause ℕ) × RawBP => p.2.1.length)
    (init := fun _ => ([] : List Bool))
    (step := fun (p : (List ℕ × Clause ℕ) × RawBP) (dp : List Bool) =>
      rawClauseFalseReachStep p.1.1 p.1.2 p.2 dp)
    (encIn := encPair (encPair (encList encNat) (encClause encNat)) encRawBP)
    (encPar := encPair (encPair (encList encNat) (encClause encNat)) encRawBP)
    (encState := encBits)
    id' (by fun_prop) (const []) hstep
    (fun _ i dp => dp.length = i)
    (fun _ => rfl)
    (fun p i dp _ h => by simp [rawClauseFalseReachStep, h])
    (size := fun p : (List ℕ × Clause ℕ) × RawBP => p.2.1.length)
    (polyBounded (by fun_prop))
    (fun _ i dp hi h => by simp [h, hi])
  unfold rawClauseFalseReach
  exact bitsGetDWithInput hiter (by fun_prop) false

private theorem computableInPolyTime_not_rawPairBad (bad : Bool → Bool → Bool) :
    ComputableInPolyTime (fun p : RawBP × RawBP => !(rawPairBad bad p.1 p.2))
      (encPair encRawBP encRawBP) encBool :=
  bool_not.comp (computableInPolyTime_rawPairBad bad)

private theorem computableInPolyTime_rawLitBP :
    ComputableInPolyTime (fun q : ℕ × Bool => rawLitBP q.1 q.2)
      (encPair encUnary encBool) encRawBP := by
  have ht : ComputableInPolyTime
      (fun q : ℕ × Bool => (([.inl false, .inl true, .inr (q.1, 0, 1)] : List RawStep), 2))
      (encPair encUnary encBool) encRawBP := by fun_prop
  have hf : ComputableInPolyTime
      (fun q : ℕ × Bool => (([.inl false, .inl true, .inr (q.1, 1, 0)] : List RawStep), 2))
      (encPair encUnary encBool) encRawBP := by fun_prop
  have heq : (fun q : ℕ × Bool => rawLitBP q.1 q.2) =
      (fun q : ℕ × Bool =>
        if q.2 = true then (([.inl false, .inl true, .inr (q.1, 0, 1)] : List RawStep), 2)
        else (([.inl false, .inl true, .inr (q.1, 1, 0)] : List RawStep), 2)) := by
    funext ⟨r, b⟩
    cases b <;> rfl
  rw [heq]
  exact (snd encUnary encBool).ite' ht hf

private theorem computableInPolyTime_rawProdBP' {α : Type} {encIn : α ↪ List Bool}
    {f g : α → RawBP} (hf : ComputableInPolyTime f encIn encRawBP)
    (hg : ComputableInPolyTime g encIn encRawBP) :
    ComputableInPolyTime (fun a => rawProdBP (f a) (g a)) encIn encRawBP :=
  (hf.prod hg).trans computableInPolyTime_rawProdBP

private theorem computableInPolyTime_not_rawPairBad' (bad : Bool → Bool → Bool)
    {α : Type} {encIn : α ↪ List Bool} {f g : α → RawBP}
    (hf : ComputableInPolyTime f encIn encRawBP)
    (hg : ComputableInPolyTime g encIn encRawBP) :
    ComputableInPolyTime (fun a => !(rawPairBad bad (f a) (g a))) encIn encBool :=
  (hf.prod hg).trans (computableInPolyTime_not_rawPairBad bad)

private theorem computableInPolyTime_rawLitBP' {α : Type} {encIn : α ↪ List Bool}
    {r : α → ℕ} {pol : α → Bool}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hp : ComputableInPolyTime pol encIn encBool) :
    ComputableInPolyTime (fun a => rawLitBP (r a) (pol a)) encIn encRawBP :=
  (hr.prod hp).trans computableInPolyTime_rawLitBP

private theorem computableInPolyTime_rawCheckAxiomClause :
    ComputableInPolyTime
      (fun p : (List ℕ × Clause ℕ) × RawBP => rawCheckAxiomClause p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encClause encNat)) encRawBP) encBool := by
  let encOrd := encList encNat
  let encCl := encClause encNat
  let encLit := encPair encNat encBool
  let encOC := encPair encOrd encCl
  let encP := encPair encOC encRawBP
  have pOrd : ComputableInPolyTime (fun p : (List ℕ × Clause ℕ) × RawBP => p.1.1) encP encOrd :=
    (fst encOC encRawBP).trans (fst encOrd encCl)
  have pCl : ComputableInPolyTime (fun p : (List ℕ × Clause ℕ) × RawBP => p.1.2) encP encCl :=
    (fst encOC encRawBP).trans (snd encOrd encCl)
  have pBP : ComputableInPolyTime (fun p : (List ℕ × Clause ℕ) × RawBP => p.2) encP encRawBP :=
    snd encOC encRawBP
  have htaut : ComputableInPolyTime
      (fun p : (List ℕ × Clause ℕ) × RawBP => rawClauseIsTaut p.1.2) encP encBool := by
    unfold rawClauseIsTaut
    exact anyWithInput pCl
      (anyWithInput ((fst encP encLit).trans pCl)
        ((((fst (encPair encP encLit) encLit).trans (snd encP encLit)).prod
          (snd (encPair encP encLit) encLit)).trans computableInPolyTime_litOpp))
  have hbranch1 : ComputableInPolyTime
      (fun p : (List ℕ × Clause ℕ) × RawBP =>
        !(rawPairBad (fun a _ => !a) p.2 (rawConstBP false))) encP encBool :=
    computableInPolyTime_not_rawPairBad' (fun a _ => !a) pBP (const (rawConstBP false))
  have hidx : ComputableInPolyTime
      (fun q : ((List ℕ × Clause ℕ) × RawBP) × Literal ℕ => q.1.1.1.idxOf q.2.1)
      (encPair encP encLit) encUnary :=
    idxOfWithInput ((fst encP encLit).trans pOrd) ((snd encP encLit).trans (fst encNat encBool))
  have hvars : ComputableInPolyTime
      (fun p : (List ℕ × Clause ℕ) × RawBP =>
        p.1.2.all fun l => decide (p.1.1.idxOf l.1 < p.1.1.length)) encP encBool :=
    allWithInput pCl
      (unary_lt' hidx (((fst encP encLit).trans pOrd).trans (length_list encNat)))
  have hlit_bp : ComputableInPolyTime
      (fun q : ((List ℕ × Clause ℕ) × RawBP) × Literal ℕ =>
        rawLitBP (q.1.1.1.idxOf q.2.1) q.2.2)
      (encPair encP encLit) encRawBP :=
    computableInPolyTime_rawLitBP' hidx ((snd encP encLit).trans (snd encNat encBool))
  have hlit_all : ComputableInPolyTime
      (fun p : (List ℕ × Clause ℕ) × RawBP =>
        p.1.2.all fun l =>
          !(rawPairBad (fun a b => a && !b) (rawLitBP (p.1.1.idxOf l.1) l.2) p.2)) encP encBool :=
    allWithInput pCl
      (computableInPolyTime_not_rawPairBad' (fun a b => a && !b) hlit_bp
        ((fst encP encLit).trans pBP))
  have hreach : ComputableInPolyTime
      (fun p : (List ℕ × Clause ℕ) × RawBP => !(rawClauseFalseReach p.1.1 p.1.2 p.2))
      encP encBool :=
    computableInPolyTime_rawClauseFalseReach.trans bool_not
  unfold rawCheckAxiomClause
  exact htaut.ite' hbranch1 (bool_and' (bool_and' hvars hlit_all) hreach)

private theorem computableInPolyTime_rawCheckAxiomClause' {α : Type} {encIn : α ↪ List Bool}
    {ord : α → List ℕ} {c : α → Clause ℕ} {D : α → RawBP}
    (hord : ComputableInPolyTime ord encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn (encClause encNat))
    (hD : ComputableInPolyTime D encIn encRawBP) :
    ComputableInPolyTime (fun a => rawCheckAxiomClause (ord a) (c a) (D a)) encIn encBool :=
  ((hord.prod hc).prod hD).trans computableInPolyTime_rawCheckAxiomClause

theorem computableInPolyTime_verifyOBDDProof :
    ComputableInPolyTime (fun p : CNF ℕ × RawProof => verifyOBDDProof p.1 p.2)
      (encPair encCNF encRawProof) encBool := by
  let encOrd := encList encNat
  let encCl := encClause encNat
  let encStep := encPair encRawBP encRawRule
  let encSteps := encList encStep
  let encIn := encPair encCNF encRawProof
  let encEntry := encPair encStep encUnary
  let encQ := encPair encIn encEntry
  let encR2 := encSum (encPair encUnary encUnary) encUnary
  let encQ2 := encPair encQ encR2
  let defStep : RawBP × RawRule := (rawConstBP false, Sum.inl 0)
  have pCNF : ComputableInPolyTime (fun p : CNF ℕ × RawProof => p.1) encIn encCNF :=
    fst encCNF encRawProof
  have pOrd : ComputableInPolyTime (fun p : CNF ℕ × RawProof => p.2.1) encIn encOrd :=
    (fst encOrd encSteps).comp' (snd encCNF encRawProof)
  have pSteps : ComputableInPolyTime (fun p : CNF ℕ × RawProof => p.2.2) encIn encSteps :=
    (snd encOrd encSteps).comp' (snd encCNF encRawProof)
  have qIn : ComputableInPolyTime
      (fun q : (CNF ℕ × RawProof) × ((RawBP × RawRule) × ℕ) => q.1) encQ encIn :=
    fst encIn encEntry
  have qBP : ComputableInPolyTime
      (fun q : (CNF ℕ × RawProof) × ((RawBP × RawRule) × ℕ) => q.2.1.1) encQ encRawBP :=
    (fst encRawBP encRawRule).comp' ((fst encStep encUnary).comp' (snd encIn encEntry))
  have qRule : ComputableInPolyTime
      (fun q : (CNF ℕ × RawProof) × ((RawBP × RawRule) × ℕ) => q.2.1.2) encQ encRawRule :=
    (snd encRawBP encRawRule).comp' ((fst encStep encUnary).comp' (snd encIn encEntry))
  have qIdx : ComputableInPolyTime
      (fun q : (CNF ℕ × RawProof) × ((RawBP × RawRule) × ℕ) => q.2.2) encQ encUnary :=
    (snd encStep encUnary).comp' (snd encIn encEntry)
  have hord : ComputableInPolyTime (fun p : CNF ℕ × RawProof => rawOrderDistinct p.2.1)
      encIn encBool :=
    computableInPolyTime_rawOrderDistinct.comp' pOrd
  have hpos : ComputableInPolyTime (fun p : CNF ℕ × RawProof => decide (0 < p.2.2.length))
      encIn encBool :=
    unary_lt' (const 0) ((length_list encStep).comp' pSteps)
  have hbpv : ComputableInPolyTime
      (fun q : (CNF ℕ × RawProof) × ((RawBP × RawRule) × ℕ) =>
        rawBPValid q.1.2.1.length q.2.1.1) encQ encBool :=
    computableInPolyTime_rawBPValid.comp' (((length_list encNat).comp' (pOrd.comp' qIn)).prod qBP)
  have hax : ComputableInPolyTime
      (fun q : ((CNF ℕ × RawProof) × ((RawBP × RawRule) × ℕ)) × ℕ =>
        decide (q.2 < q.1.1.1.length) &&
          rawCheckAxiomClause q.1.1.2.1 (q.1.1.1.getD q.2 []) q.1.2.1.1)
      (encPair encQ encUnary) encBool := by
    have aQ : ComputableInPolyTime
        (fun q : ((CNF ℕ × RawProof) × ((RawBP × RawRule) × ℕ)) × ℕ => q.1)
        (encPair encQ encUnary) encQ := fst encQ encUnary
    have aK : ComputableInPolyTime
        (fun q : ((CNF ℕ × RawProof) × ((RawBP × RawRule) × ℕ)) × ℕ => q.2)
        (encPair encQ encUnary) encUnary := snd encQ encUnary
    have hlt := unary_lt' aK ((length_list encCl).comp' (pCNF.comp' (qIn.comp' aQ)))
    have hgetC : ComputableInPolyTime
        (fun q : ((CNF ℕ × RawProof) × ((RawBP × RawRule) × ℕ)) × ℕ => q.1.1.1.getD q.2 [])
        (encPair encQ encUnary) encCl :=
      listGetDWithInput (pCNF.comp' (qIn.comp' aQ)) aK []
    exact bool_and' hlt
      (computableInPolyTime_rawCheckAxiomClause' (pOrd.comp' (qIn.comp' aQ)) hgetC (qBP.comp' aQ))
  have hconj : ComputableInPolyTime
      (fun q : (((CNF ℕ × RawProof) × ((RawBP × RawRule) × ℕ)) × ((ℕ × ℕ) ⊕ ℕ)) × (ℕ × ℕ) =>
        decide (q.2.1 < q.1.1.2.2) && decide (q.2.2 < q.1.1.2.2) &&
        !(rawPairBad (fun a b => a != b) q.1.1.2.1.1
          (rawProdBP (q.1.1.1.2.2.getD q.2.1 defStep).1
                     (q.1.1.1.2.2.getD q.2.2 defStep).1)))
      (encPair encQ2 (encPair encUnary encUnary)) encBool := by
    let encJK := encPair encUnary encUnary
    have cQ : ComputableInPolyTime
        (fun q : (((CNF ℕ × RawProof) × ((RawBP × RawRule) × ℕ)) × ((ℕ × ℕ) ⊕ ℕ)) × (ℕ × ℕ) =>
          q.1.1) (encPair encQ2 encJK) encQ :=
      (fst encQ encR2).comp' (fst encQ2 encJK)
    have cJ : ComputableInPolyTime
        (fun q : (((CNF ℕ × RawProof) × ((RawBP × RawRule) × ℕ)) × ((ℕ × ℕ) ⊕ ℕ)) × (ℕ × ℕ) =>
          q.2.1) (encPair encQ2 encJK) encUnary :=
      (fst encUnary encUnary).comp' (snd encQ2 encJK)
    have cK : ComputableInPolyTime
        (fun q : (((CNF ℕ × RawProof) × ((RawBP × RawRule) × ℕ)) × ((ℕ × ℕ) ⊕ ℕ)) × (ℕ × ℕ) =>
          q.2.2) (encPair encQ2 encJK) encUnary :=
      (snd encUnary encUnary).comp' (snd encQ2 encJK)
    have cSteps : ComputableInPolyTime
        (fun q : (((CNF ℕ × RawProof) × ((RawBP × RawRule) × ℕ)) × ((ℕ × ℕ) ⊕ ℕ)) × (ℕ × ℕ) =>
          q.1.1.1.2.2) (encPair encQ2 encJK) encSteps :=
      pSteps.comp' (qIn.comp' cQ)
    have hlt1 := unary_lt' cJ (qIdx.comp' cQ)
    have hlt2 := unary_lt' cK (qIdx.comp' cQ)
    have hget1 := (fst encRawBP encRawRule).comp' (listGetDWithInput cSteps cJ defStep)
    have hget2 := (fst encRawBP encRawRule).comp' (listGetDWithInput cSteps cK defStep)
    have hprod := computableInPolyTime_rawProdBP' hget1 hget2
    have hnotbad := computableInPolyTime_not_rawPairBad' (fun a b => a != b) (qBP.comp' cQ) hprod
    exact bool_and' (bool_and' hlt1 hlt2) hnotbad
  have hweak : ComputableInPolyTime
      (fun q : (((CNF ℕ × RawProof) × ((RawBP × RawRule) × ℕ)) × ((ℕ × ℕ) ⊕ ℕ)) × ℕ =>
        decide (q.2 < q.1.1.2.2) &&
        !(rawPairBad (fun a b => a && !b)
          (q.1.1.1.2.2.getD q.2 defStep).1 q.1.1.2.1.1))
      (encPair encQ2 encUnary) encBool := by
    have wQ : ComputableInPolyTime
        (fun q : (((CNF ℕ × RawProof) × ((RawBP × RawRule) × ℕ)) × ((ℕ × ℕ) ⊕ ℕ)) × ℕ => q.1.1)
        (encPair encQ2 encUnary) encQ :=
      (fst encQ encR2).comp' (fst encQ2 encUnary)
    have wJ : ComputableInPolyTime
        (fun q : (((CNF ℕ × RawProof) × ((RawBP × RawRule) × ℕ)) × ((ℕ × ℕ) ⊕ ℕ)) × ℕ => q.2)
        (encPair encQ2 encUnary) encUnary :=
      snd encQ2 encUnary
    have hlt := unary_lt' wJ (qIdx.comp' wQ)
    have hget := (fst encRawBP encRawRule).comp'
      (listGetDWithInput (pSteps.comp' (qIn.comp' wQ)) wJ defStep)
    have hnotbad := computableInPolyTime_not_rawPairBad' (fun a b => a && !b) hget (qBP.comp' wQ)
    exact bool_and' hlt hnotbad
  have hr2 : ComputableInPolyTime
      (fun q : ((CNF ℕ × RawProof) × ((RawBP × RawRule) × ℕ)) × ((ℕ × ℕ) ⊕ ℕ) =>
        q.2.elim
          (fun jk =>
            decide (jk.1 < q.1.2.2) && decide (jk.2 < q.1.2.2) &&
            !(rawPairBad (fun a b => a != b) q.1.2.1.1
              (rawProdBP (q.1.1.2.2.getD jk.1 defStep).1
                         (q.1.1.2.2.getD jk.2 defStep).1)))
          (fun j =>
            decide (j < q.1.2.2) &&
            !(rawPairBad (fun a b => a && !b)
              (q.1.1.2.2.getD j defStep).1 q.1.2.1.1))) encQ2 encBool :=
    sumElimWithInput (snd encQ encR2) hconj hweak
  have hrule : ComputableInPolyTime
      (fun q : (CNF ℕ × RawProof) × ((RawBP × RawRule) × ℕ) =>
        q.2.1.2.elim
          (fun k => decide (k < q.1.1.length) &&
            rawCheckAxiomClause q.1.2.1 (q.1.1.getD k []) q.2.1.1)
          (fun r2 => r2.elim
            (fun jk =>
              decide (jk.1 < q.2.2) && decide (jk.2 < q.2.2) &&
              !(rawPairBad (fun a b => a != b) q.2.1.1
                (rawProdBP (q.1.2.2.getD jk.1 defStep).1
                           (q.1.2.2.getD jk.2 defStep).1)))
            (fun j =>
              decide (j < q.2.2) &&
              !(rawPairBad (fun a b => a && !b)
                (q.1.2.2.getD j defStep).1 q.2.1.1)))) encQ encBool :=
    sumElimWithInput qRule hax hr2
  have hall : ComputableInPolyTime
      (fun p : CNF ℕ × RawProof =>
        p.2.2.zipIdx.all fun entry =>
          rawBPValid p.2.1.length entry.1.1 &&
          entry.1.2.elim
            (fun k => decide (k < p.1.length) &&
              rawCheckAxiomClause p.2.1 (p.1.getD k []) entry.1.1)
            (fun r2 => r2.elim
              (fun jk =>
                decide (jk.1 < entry.2) && decide (jk.2 < entry.2) &&
                !(rawPairBad (fun a b => a != b) entry.1.1
                  (rawProdBP (p.2.2.getD jk.1 defStep).1
                             (p.2.2.getD jk.2 defStep).1)))
              (fun j =>
                decide (j < entry.2) &&
                !(rawPairBad (fun a b => a && !b)
                  (p.2.2.getD j defStep).1 entry.1.1)))) encIn encBool :=
    allWithInput ((zipIdx encStep).comp' pSteps) (bool_and' hbpv hrule)
  have hlast_get : ComputableInPolyTime
      (fun p : CNF ℕ × RawProof => (p.2.2.getD (p.2.2.length - 1) defStep).1) encIn encRawBP :=
    (fst encRawBP encRawRule).comp'
      (listGetDWithInput pSteps
        (unary_sub.comp' (((length_list encStep).comp' pSteps).prod (const 1))) defStep)
  have hlast : ComputableInPolyTime
      (fun p : CNF ℕ × RawProof =>
        !(rawPairBad (fun a _ => a)
          (p.2.2.getD (p.2.2.length - 1) defStep).1 (rawConstBP false))) encIn encBool :=
    computableInPolyTime_not_rawPairBad' (fun a _ => a) hlast_get (const (rawConstBP false))
  unfold verifyOBDDProof
  exact bool_and' (bool_and' (bool_and' hord hpos) hall) hlast

end Papers.lipics_mfcs_2022_59

end
