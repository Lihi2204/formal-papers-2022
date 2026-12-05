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

public import Papers.arxiv_2203_09361.DLATMSound
public import Papers.arxiv_2203_09361.DLATMBounds
import Mathlib.Tactic.Linarith

/-!
# Shared Faithful ATM Model Definitions and Encoding Helpers

This module defines the shared faithful ATM computation-tree state (`ATMCfgKey`, `ATMNext`,
`DLATMReach`, `atmStepDepth`, `atmNodeConcept`, `ATMModelSpec`), rejection query `dlRejectCQ`,
carry/borrow bit arithmetic (`msbBit_succ_iff`, `msbBit_pred_iff`), and encoding-length helpers
used by `DLATMModel.lean`, `SH.lean`, and `ALCI.lean` for **Theorem 6**.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM

/-! ### Shared Rejection CQ and ATM Configuration-Tree Key -/

/-- Boolean CQ detecting a halted non-accepting configuration (`∃ x. dReject(x)`). -/
@[expose] def dlRejectCQ : CQ :=
  ⟨[0], [.concept dReject (.var 0)]⟩

/-- Key identifying a configuration node in the faithful ATM model:
`(coins, none)` is a fresh configuration node; `(coins, some b)` is a cloned child of a universal
configuration executing branch `b`. -/
abbrev ATMCfgKey := List Bool × Option Bool

/-- Whether an ATM configuration `c` accepts within some finite number of steps. -/
@[expose] def atmCfgAccepts {kT : ℕ} {QState : Type} {w : List Bool}
    (atm : MultiTapeATM kT Bool QState) (c : Cfg kT Bool QState w) : Prop :=
  ∃ m, atm.AcceptsWithin m c

/-- Canonical existential branch choice: pick `true` if `atm.next true c` accepts, else `false`. -/
@[expose] noncomputable def atmExistBranch {kT : ℕ} {QState : Type} {w : List Bool}
    (atm : MultiTapeATM kT Bool QState) (c : Cfg kT Bool QState w) : Bool :=
  @ite _ (atmCfgAccepts atm (atm.next true c)) (Classical.propDecidable _) true false

/-- Configuration reached after coin sequence `coins`. -/
@[expose] noncomputable def atmCfgOf {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (coins : List Bool) :
    Cfg kT Bool QState w :=
  atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)

/-- Whether configuration key `k` is in cloning mode (fresh + universal non-halted state). -/
@[expose] noncomputable def atmIsCloning {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (k : ATMCfgKey) : Bool :=
  match (atmCfgOf atm w k.1).state, k.2 with
  | some qS, none => atm.universal qS
  | _, _ => false

/-- The executing branch of configuration key `k`, if any. -/
@[expose] noncomputable def atmExecBranch {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (k : ATMCfgKey) : Option Bool :=
  match (atmCfgOf atm w k.1).state, k.2 with
  | some qS, none =>
      if atm.universal qS then none else some (atmExistBranch atm (atmCfgOf atm w k.1))
  | some qS, some b => if atm.universal qS then some b else none
  | none, _ => none

/-- Single-step configuration transition in the faithful ATM model. -/
@[expose] def ATMNext {kT : ℕ} {QState : Type} (atm : MultiTapeATM kT Bool QState)
    (w : List Bool) (k₁ k₂ : ATMCfgKey) : Prop :=
  (atmIsCloning atm w k₁ = true ∧ (k₂ = (k₁.1, some false) ∨ k₂ = (k₁.1, some true))) ∨
  (∃ b, atmExecBranch atm w k₁ = some b ∧ k₂ = (k₁.1 ++ [b], none))

/-- Reachable configuration keys in the faithful ATM model. -/
inductive DLATMReach {kT : ℕ} {QState : Type} (atm : MultiTapeATM kT Bool QState)
    (w : List Bool) : ATMCfgKey → Prop
  | init : DLATMReach atm w ([], none)
  | step {k₁ k₂ : ATMCfgKey} : DLATMReach atm w k₁ → ATMNext atm w k₁ k₂ → DLATMReach atm w k₂

/-- Count of universal states encountered along `rem` starting from prefix `pfx`. -/
@[expose] noncomputable def atmUnivCountAux {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (pfx : List Bool) : List Bool → ℕ
  | [] => 0
  | b :: rest =>
    (match (atmCfgOf atm w pfx).state with
     | some qS => if atm.universal qS then 1 else 0
     | none => 0) + atmUnivCountAux atm w (pfx ++ [b]) rest

theorem atmUnivCountAux_append_singleton {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (pfx coins : List Bool) (b : Bool) :
    atmUnivCountAux atm w pfx (coins ++ [b]) =
      atmUnivCountAux atm w pfx coins +
      (match (atmCfgOf atm w (pfx ++ coins)).state with
       | some qS => if atm.universal qS then 1 else 0
       | none => 0) := by
  induction coins generalizing pfx with
  | nil => simp [atmUnivCountAux]
  | cons c rest ih =>
    simp only [List.cons_append, atmUnivCountAux]
    rw [ih (pfx ++ [c]), List.append_assoc, List.singleton_append]
    omega

/-- Configuration-step depth of `k` in the faithful ATM tree (increases by 1 per `ATMNext`). -/
@[expose] noncomputable def atmStepDepth {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (k : ATMCfgKey) : ℕ :=
  atmUnivCountAux atm w [] k.1 + k.1.length + (if k.2.isSome then 1 else 0)

theorem atmStepDepth_next {kT : ℕ} {QState : Type} (atm : MultiTapeATM kT Bool QState)
    (w : List Bool) {k₁ k₂ : ATMCfgKey} (h : ATMNext atm w k₁ k₂) :
    atmStepDepth atm w k₂ = atmStepDepth atm w k₁ + 1 := by
  rcases h with ⟨hcl, rfl | rfl⟩ | ⟨b, hex, rfl⟩
  · rcases k₁ with ⟨coins, mode⟩
    cases mode with
    | none => simp [atmStepDepth]
    | some _ => simp [atmIsCloning] at hcl
  · rcases k₁ with ⟨coins, mode⟩
    cases mode with
    | none => simp [atmStepDepth]
    | some _ => simp [atmIsCloning] at hcl
  · rcases k₁ with ⟨coins, mode⟩
    simp only [atmStepDepth, atmUnivCountAux_append_singleton, List.nil_append,
      List.length_append, List.length_singleton, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero]
    unfold atmExecBranch at hex
    cases hst : (atmCfgOf atm w coins).state with
    | none => simp [hst] at hex
    | some qS =>
      rw [hst] at hex
      cases mode with
      | none =>
        cases hu : atm.universal qS
        · simp [hu]; omega
        · simp [hu] at hex
      | some b0 =>
        cases hu : atm.universal qS
        · simp [hu] at hex
        · simp [hu]; omega

theorem atmReach_accepts {kT : ℕ} {QState : Type} (atm : MultiTapeATM kT Bool QState)
    (w : List Bool) (hacc : atm.Accepts w) {k : ATMCfgKey} (hr : DLATMReach atm w k) :
    atmCfgAccepts atm (atmCfgOf atm w k.1) := by
  induction hr with
  | init =>
    obtain ⟨m, hm⟩ := hacc
    exact ⟨m, hm⟩
  | @step k₁ k₂ _ hnext ih =>
    rcases hnext with ⟨_, rfl | rfl⟩ | ⟨b, hex, rfl⟩
    · exact ih
    · exact ih
    · obtain ⟨m, hm⟩ := ih
      rcases k₁ with ⟨coins, mode⟩
      dsimp only at hex hm
      unfold atmExecBranch at hex
      dsimp only at hex
      cases hst : (atmCfgOf atm w coins).state with
      | none => simp [hst] at hex
      | some qS =>
        rw [hst] at hex
        have hstepEq : atmCfgOf atm w (coins ++ [b]) = atm.next b (atmCfgOf atm w coins) :=
          stepCoins_append_singleton atm _ coins b
        rw [hstepEq]
        cases m with
        | zero =>
          rcases hm with ⟨hnone, _⟩; rw [hst] at hnone; cases hnone
        | succ m' =>
          cases mode with
          | none =>
            dsimp only at hex
            cases hu : atm.universal qS
            · rw [hu] at hex
              simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex
              subst hex
              rw [atm.acceptsWithin_succ_of_existential hst hu] at hm
              obtain ⟨b', hb'⟩ := hm
              unfold atmExistBranch
              split_ifs with htrue
              · exact htrue
              · cases b'
                · exact ⟨m', hb'⟩
                · exact absurd ⟨m', hb'⟩ htrue
            · simp [hu] at hex
          | some b0 =>
            dsimp only at hex
            cases hu : atm.universal qS
            · simp [hu] at hex
            · rw [hu] at hex; simp only [↓reduceIte, Option.some.injEq] at hex; subst hex
              rw [atm.acceptsWithin_succ_of_universal hst hu] at hm
              exact ⟨m', hm b0⟩

theorem atmReach_halted_output {kT : ℕ} {QState : Type} (atm : MultiTapeATM kT Bool QState)
    (w : List Bool) (hacc : atm.Accepts w) {k : ATMCfgKey} (hr : DLATMReach atm w k)
    (hst : (atmCfgOf atm w k.1).state = none) :
    outStatus (atmCfgOf atm w k.1).output = 1 := by
  obtain ⟨m, hm⟩ := atmReach_accepts atm w hacc hr
  have hout := (atm.acceptsWithin_of_halted hst).mp hm
  simp [hout, outStatus_eq2]

/-! ### Faithful ATM Node Concept Assignment and Bit Arithmetic -/

/-- Expected bit at leaf path `p` for configuration key `k` in the faithful ATM model. -/
@[expose] noncomputable def atmExpBit {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (B : ℕ)
    (k : ATMCfgKey) (p : List Bool) : Bool :=
  if atmIsCloning atm w k then cfgLeafBit (atmCfgOf atm w k.1) B p
  else match atmExecBranch atm w k with
    | some b => cfgLeafBit (atmCfgOf atm w (k.1 ++ [b])) B p
    | none => false

theorem atmExpBit_eq_next_curBit {kT : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (w : List Bool) (B : ℕ)
    {k₁ k₂ : ATMCfgKey} (h : ATMNext atm w k₁ k₂) (p : List Bool) :
    atmExpBit atm w B k₁ p = cfgLeafBit (atmCfgOf atm w k₂.1) B p := by
  rcases h with ⟨hcl, rfl | rfl⟩ | ⟨b, hex, rfl⟩
  · simp [atmExpBit, hcl]
  · simp [atmExpBit, hcl]
  · have hnc : atmIsCloning atm w k₁ = false := by
      rcases k₁ with ⟨coins, mode⟩
      unfold atmIsCloning atmExecBranch at *
      cases hst : (atmCfgOf atm w coins).state with
      | none => simp [hst] at hex
      | some qS =>
        rw [hst] at hex
        cases mode with
        | none =>
          cases hu : atm.universal qS <;> simp [hu] at hex ⊢
        | some _ => rfl
    simp [atmExpBit, hnc, hex]

/-- Carry bit `dCarry B i j`: true iff all bits `d ∈ [j, B)` of `x` are `true`. -/
@[expose] def natCarryBit (B x j : ℕ) : Bool :=
  decide (∀ d, j ≤ d → d < B → msbBit B x d = true)

/-- Borrow bit `dBorrow B i j`: true iff all bits `d ∈ [j, B)` of `x` are `false`. -/
@[expose] def natBorrowBit (B x j : ℕ) : Bool :=
  decide (∀ d, j ≤ d → d < B → msbBit B x d = false)

theorem natCarryBit_B (B x : ℕ) : natCarryBit B x B = true := by
  simp only [natCarryBit, decide_eq_true_eq]; intro d hd1 hd2; omega

theorem natBorrowBit_B (B x : ℕ) : natBorrowBit B x B = true := by
  simp only [natBorrowBit, decide_eq_true_eq]; intro d hd1 hd2; omega

theorem natCarryBit_step {B x d : ℕ} (hd : d < B) :
    natCarryBit B x d = (msbBit B x d && natCarryBit B x (d + 1)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [natCarryBit, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h; exact ⟨h d le_rfl hd, fun d' h1 h2 => h d' (by omega) h2⟩
  · rintro ⟨hd0, hrest⟩ d' h1 h2
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact hd0
    · exact hrest d' (by omega) h2

theorem natBorrowBit_step {B x d : ℕ} (hd : d < B) :
    natBorrowBit B x d = (!msbBit B x d && natBorrowBit B x (d + 1)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [natBorrowBit, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro h; exact ⟨h d le_rfl hd, fun d' h1 h2 => h d' (by omega) h2⟩
  · rintro ⟨hd0, hrest⟩ d' h1 h2
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact hd0
    · exact hrest d' (by omega) h2

private theorem div_succ_le (x m : ℕ) (hm : 0 < m) : (x + 1) / m ≤ x / m + 1 := by
  refine Nat.div_le_of_le_mul ?_
  have h1 := Nat.div_add_mod x m
  have h2 := Nat.mod_lt x hm
  nlinarith

private theorem testBit_iff_div_mod (x k : ℕ) :
    x.testBit k = true ↔ (x / 2 ^ k) % 2 = 1 := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod,
    bne_iff_ne, ne_eq]
  have hm : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  omega

/-- `msbBit` of `x + 1` via `natCarryBit` when `x + 1 < 2 ^ B`. -/
theorem msbBit_succ_iff {B x d : ℕ} (hd : d < B) :
    msbBit B (x + 1) d = (msbBit B x d != natCarryBit B x (d + 1)) := by
  have h1 : ∀ j ≤ B,
      (∀ t, j ≤ t → t < B → msbBit B x t = true) ↔
        (x + 1) / 2 ^ (B - j) = x / 2 ^ (B - j) + 1 := by
    intro j hj
    induction hdiff : B - j generalizing j with
    | zero =>
      have hjB : j = B := by omega
      subst hjB
      simp only [pow_zero, Nat.div_one]
      exact iff_of_true (fun _ h1 h2 => absurd h2 (not_lt.mpr h1)) trivial
    | succ k ih =>
      have hjlt : j < B := by omega
      have hsucc : B - (j + 1) = k := by omega
      have ih1 := ih (j + 1) (by omega) hsucc
      have htest : msbBit B x j = true ↔ (x / 2 ^ k) % 2 = 1 := by
        dsimp only [msbBit_def]
        have : B - 1 - j = k := by omega
        rw [this]; exact testBit_iff_div_mod x k
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have hdiv_step : ((x + 1) / 2 ^ k) / 2 = (x / 2 ^ k) / 2 + 1 ↔
          (x / 2 ^ k) % 2 = 1 ∧ (x + 1) / 2 ^ k = x / 2 ^ k + 1 := by
        have hle1 : x / 2 ^ k ≤ (x + 1) / 2 ^ k := Nat.div_le_div_right (by omega)
        have hle2 : (x + 1) / 2 ^ k ≤ x / 2 ^ k + 1 :=
          div_succ_le x (2 ^ k) (Nat.pos_of_ne_zero (by positivity))
        omega
      rw [hdiv_step, ← htest, ← ih1]
      constructor
      · intro h; exact ⟨h j le_rfl hjlt, fun t h1 h2 => h t (by omega) h2⟩
      · rintro ⟨h0, hr⟩ t h1 h2
        rcases eq_or_lt_of_le h1 with rfl | hgt
        · exact h0
        · exact hr t (by omega) h2
  have hcarry := h1 (d + 1) (by omega)
  have hle1 : x / 2 ^ (B - (d + 1)) ≤ (x + 1) / 2 ^ (B - (d + 1)) :=
    Nat.div_le_div_right (by omega)
  have hle2 : (x + 1) / 2 ^ (B - (d + 1)) ≤ x / 2 ^ (B - (d + 1)) + 1 :=
    div_succ_le x (2 ^ (B - (d + 1))) (Nat.pos_of_ne_zero (by positivity))
  have hsub : B - 1 - d = B - (d + 1) := by omega
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, ne_eq]
  have hmt1 : msbBit B (x + 1) d = true ↔ ((x + 1) / 2 ^ (B - (d + 1))) % 2 = 1 := by
    dsimp only [msbBit_def]; rw [hsub]; exact testBit_iff_div_mod (x + 1) _
  have hmt2 : msbBit B x d = true ↔ (x / 2 ^ (B - (d + 1))) % 2 = 1 := by
    dsimp only [msbBit_def]; rw [hsub]; exact testBit_iff_div_mod x _
  have hq1 : (x / 2 ^ (B - (d + 1))) % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases hc : ∀ t, d + 1 ≤ t → t < B → msbBit B x t = true
  · have heq := hcarry.mp hc
    have hct : natCarryBit B x (d + 1) = true := by
      simp only [natCarryBit, decide_eq_true_eq]; exact hc
    rw [hct]
    cases hb : msbBit B x d
    · simp only [Bool.false_eq_true, not_false_eq_true, iff_true]
      rw [hmt1, heq]
      have h0 : (x / 2 ^ (B - (d + 1))) % 2 ≠ 1 := fun h => by
        have := hmt2.mpr h; rw [hb] at this; cases this
      omega
    · simp only [not_true_eq_false, iff_false, Bool.not_eq_true]
      cases hb1 : msbBit B (x + 1) d with
      | false => rfl
      | true =>
        have h1' := hmt1.mp hb1; have h2' := hmt2.mp hb
        rw [heq] at h1'; omega
  · have hne : (x + 1) / 2 ^ (B - (d + 1)) ≠ x / 2 ^ (B - (d + 1)) + 1 := mt hcarry.mpr hc
    have heq : (x + 1) / 2 ^ (B - (d + 1)) = x / 2 ^ (B - (d + 1)) := by omega
    have hcf : natCarryBit B x (d + 1) = false := by
      simp only [natCarryBit, decide_eq_false_iff_not]; exact hc
    rw [hcf, Bool.not_eq_false, hmt1, hmt2, heq]

/-- `msbBit` of `x - 1` via `natBorrowBit` when `0 < x`. -/
theorem msbBit_pred_iff {B x d : ℕ} (hx0 : 0 < x) (hd : d < B) :
    msbBit B (x - 1) d = (msbBit B x d != natBorrowBit B x (d + 1)) := by
  have hx1 : (x - 1) + 1 = x := by omega
  have h1 : ∀ j ≤ B,
      (∀ t, j ≤ t → t < B → msbBit B x t = false) ↔
        x / 2 ^ (B - j) = (x - 1) / 2 ^ (B - j) + 1 := by
    intro j hj
    induction hdiff : B - j generalizing j with
    | zero =>
      have hjB : j = B := by omega
      subst hjB
      simp only [pow_zero, Nat.div_one]
      exact iff_of_true (fun _ h1 h2 => absurd h2 (not_lt.mpr h1)) hx1.symm
    | succ k ih =>
      have hjlt : j < B := by omega
      have hsucc : B - (j + 1) = k := by omega
      have ih1 := ih (j + 1) (by omega) hsucc
      have htest : msbBit B x j = false ↔ (x / 2 ^ k) % 2 = 0 := by
        dsimp only [msbBit_def]
        have : B - 1 - j = k := by omega
        rw [this]
        have ht := testBit_iff_div_mod x k
        have hm : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
        cases hx' : x.testBit k
        · rw [hx'] at ht
          simp only [Bool.false_eq_true, false_iff] at ht
          simp only [true_iff]; omega
        · rw [hx'] at ht
          simp only [true_iff] at ht
          simp only [Bool.true_eq_false, false_iff]; omega
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have hdiv_step : (x / 2 ^ k) / 2 = ((x - 1) / 2 ^ k) / 2 + 1 ↔
          (x / 2 ^ k) % 2 = 0 ∧ x / 2 ^ k = (x - 1) / 2 ^ k + 1 := by
        have hle1 : (x - 1) / 2 ^ k ≤ x / 2 ^ k := Nat.div_le_div_right (by omega)
        have hle2 : x / 2 ^ k ≤ (x - 1) / 2 ^ k + 1 := by
          simpa only [hx1] using div_succ_le (x - 1) (2 ^ k) (Nat.pos_of_ne_zero (by positivity))
        omega
      rw [hdiv_step, ← htest, ← ih1]
      constructor
      · intro h; exact ⟨h j le_rfl hjlt, fun t h1 h2 => h t (by omega) h2⟩
      · rintro ⟨h0, hr⟩ t h1 h2
        rcases eq_or_lt_of_le h1 with rfl | hgt
        · exact h0
        · exact hr t (by omega) h2
  have hbor := h1 (d + 1) (by omega)
  have hle1 : (x - 1) / 2 ^ (B - (d + 1)) ≤ x / 2 ^ (B - (d + 1)) :=
    Nat.div_le_div_right (by omega)
  have hle2 : x / 2 ^ (B - (d + 1)) ≤ (x - 1) / 2 ^ (B - (d + 1)) + 1 := by
    simpa only [hx1] using div_succ_le (x - 1) (2 ^ (B - (d + 1)))
      (Nat.pos_of_ne_zero (by positivity))
  have hsub : B - 1 - d = B - (d + 1) := by omega
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, ne_eq]
  have hmt1 : msbBit B (x - 1) d = true ↔ ((x - 1) / 2 ^ (B - (d + 1))) % 2 = 1 := by
    dsimp only [msbBit_def]; rw [hsub]; exact testBit_iff_div_mod (x - 1) _
  have hmt2 : msbBit B x d = true ↔ (x / 2 ^ (B - (d + 1))) % 2 = 1 := by
    dsimp only [msbBit_def]; rw [hsub]; exact testBit_iff_div_mod x _
  have hq1 : ((x - 1) / 2 ^ (B - (d + 1))) % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases hb : ∀ t, d + 1 ≤ t → t < B → msbBit B x t = false
  · have heq := hbor.mp hb
    have hbt : natBorrowBit B x (d + 1) = true := by
      simp only [natBorrowBit, decide_eq_true_eq]; exact hb
    rw [hbt]
    cases hx' : msbBit B x d
    · simp only [Bool.false_eq_true, not_false_eq_true, iff_true]
      rw [hmt1]
      have h0 : (x / 2 ^ (B - (d + 1))) % 2 ≠ 1 := fun h => by
        have := hmt2.mpr h; rw [hx'] at this; cases this
      rw [heq] at h0; omega
    · simp only [not_true_eq_false, iff_false, Bool.not_eq_true]
      cases hx1' : msbBit B (x - 1) d with
      | false => rfl
      | true =>
        have h1' := hmt1.mp hx1'; have h2' := hmt2.mp hx'
        rw [heq] at h2'; omega
  · have hne : x / 2 ^ (B - (d + 1)) ≠ (x - 1) / 2 ^ (B - (d + 1)) + 1 := mt hbor.mpr hb
    have heq : (x - 1) / 2 ^ (B - (d + 1)) = x / 2 ^ (B - (d + 1)) := by omega
    have hbf : natBorrowBit B x (d + 1) = false := by
      simp only [natBorrowBit, decide_eq_false_iff_not]; exact hb
    rw [hbf, Bool.not_eq_false, hmt1, hmt2, heq]

/-- Row-index uniqueness in `(compileATM atm eS).rows`. -/
theorem compileATM_row_eq_of_rowIdx {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    {r₁ r₂ : ATMRow} (h₁ : r₁ ∈ (compileATM atm eS).rows) (h₂ : r₂ ∈ (compileATM atm eS).rows)
    (heq : r₁.rowIdx = r₂.rowIdx) : r₁ = r₂ := by
  simp only [compileATM_def, List.mem_map] at h₁ h₂
  obtain ⟨⟨a₁, i₁⟩, hz₁, rfl⟩ := h₁
  obtain ⟨⟨a₂, i₂⟩, hz₂, rfl⟩ := h₂
  simp only at heq; subst heq
  have hg₁ := List.mem_zipIdx_iff_getElem?.mp hz₁
  have hg₂ := List.mem_zipIdx_iff_getElem?.mp hz₂
  rw [hg₁] at hg₂
  cases hg₂; rfl

/-- Faithful concept interpretation on tree node `(k, p)` (`p.length ≤ D`; `p = []` is the
configuration root node `k`) for all concepts in `atmDLConcepts`. -/
@[expose] noncomputable def atmNodeConcept {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (k : ATMCfgKey) (p : List Bool) (c : ℕ) : Prop :=
  let tbl := compileATM atm eS
  let D := B + tapeBitsOf kT + 1
  let offset : ℕ := 2 ^ (B - 1)
  let cfg := atmCfgOf atm w k.1
  let stateIdx := match cfg.state with | some q => (eS q).val | none => numStates
  let posNat (i : Fin kT) : ℕ := (cfg.workTapePos i + (offset : ℤ)).toNat
  let tag := c % 64
  let idx := c / 64
  match tag with
  | 1 => p = []
  | 2 => k = ([], none)
  | 3 => p.length = idx ∧ idx ≤ D
  | 4 => idx < p.length ∧ p.getD idx false = true
  | 5 => p.length = D ∧ cfgLeafBit cfg B p = true
  | 6 => p.length = D ∧ atmExpBit atm w B k p = true
  | 7 => atmIsCloning atm w k = true
  | 8 => (idx = 0 ∧ atmExecBranch atm w k = some false) ∨
         (idx = 1 ∧ atmExecBranch atm w k = some true)
  | 9 => p = [] ∧ idx = stateIdx
  | 10 => p = [] ∧ idx = outStatus cfg.output
  | 11 => p = [] ∧ idx = cfg.inputPos.val
  | 12 => p = [] ∧ idx = inputSymAt w cfg.inputPos.val
  | 13 => p = [] ∧ idx / 3 < w.length + 2 ∧ idx % 3 = inputSymAt w (idx / 3)
  | 14 => ∃ hi : idx / B < kT, idx % B < B ∧ msbBit B (posNat ⟨idx / B, hi⟩) (idx % B) = true
  | 15 => p = [] ∧ ∃ b qS, atmExecBranch atm w k = some b ∧ cfg.state = some qS ∧
      ∃ hi : idx / B < kT, idx % B < B ∧
        msbBit B (((atmCfgOf atm w (k.1 ++ [b])).workTapePos ⟨idx / B, hi⟩ +
          (offset : ℤ)).toNat) (idx % B) = true
  | 16 => p = [] ∧ ∃ hi : idx / (B + 1) < kT, idx % (B + 1) ≤ B ∧
      natCarryBit B (posNat ⟨idx / (B + 1), hi⟩) (idx % (B + 1)) = true
  | 17 => p = [] ∧ ∃ hi : idx / (B + 1) < kT, idx % (B + 1) ≤ B ∧
      natBorrowBit B (posNat ⟨idx / (B + 1), hi⟩) (idx % (B + 1)) = true
  | 18 => ∃ hi : idx / (B + 1) < kT, idx % (B + 1) ≤ B ∧ idx % (B + 1) ≤ p.length ∧
      ∀ d < idx % (B + 1), p.getD d false = msbBit B (posNat ⟨idx / (B + 1), hi⟩) d
  | 19 => ∃ hi : idx / 3 < kT, idx % 3 =
      optBoolIdx (cfg.workTapes ⟨idx / 3, hi⟩ (cfg.workTapePos ⟨idx / 3, hi⟩))
  | 20 => ∃ b qS, atmExecBranch atm w k = some b ∧ cfg.state = some qS ∧
      ∃ hi : idx / 3 < kT, idx % 3 =
        optBoolIdx (((atm.action qS cfg.inputSymbol cfg.workTapeSymbols b).workTapes
          ⟨idx / 3, hi⟩).1.getD (cfg.workTapes ⟨idx / 3, hi⟩ (cfg.workTapePos ⟨idx / 3, hi⟩)))
  | 21 => p = [] ∧ ∃ b qS, atmExecBranch atm w k = some b ∧ cfg.state = some qS ∧
      ∃ hi : idx / 3 < kT, idx % 3 =
        signIdx ((atm.action qS cfg.inputSymbol cfg.workTapeSymbols b).workTapes ⟨idx / 3, hi⟩).2
  | 22 => p = [] ∧ ∃ b qS, atmExecBranch atm w k = some b ∧ cfg.state = some qS ∧
      idx = signIdx (atm.action qS cfg.inputSymbol cfg.workTapeSymbols b).inputTape
  | 23 => p = [] ∧ ∃ r ∈ tbl.rows, r.rowIdx = idx ∧ r.q = stateIdx ∧
      r.out = outStatus cfg.output ∧ r.inSym = inputSymAt w cfg.inputPos.val ∧
      ∀ i (hi : i < kT), r.wReads.getD i 0 =
        optBoolIdx (cfg.workTapes ⟨i, hi⟩ (cfg.workTapePos ⟨i, hi⟩))
  | 24 => p = [] ∧ k.2 = none
  | 26 => p = [] ∧ cfg.state = none ∧ outStatus cfg.output ≠ 1
  | _ => False

/-- Abstract specification of a faithful ATM tree interpretation over domain `Δ`. -/
structure ATMModelSpec {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) {Δ : Type*} (I : Interpretation Δ) (mod : DLMod)
    (CfgStep : Δ → Δ → Prop) (TreeStep : ℕ → Δ → Δ → Prop)
    (asTree : Δ → Option (ATMCfgKey × List Bool)) : Prop where
  modSpec : DLModSpec I mod CfgStep TreeStep
  tree_valid : ∀ x k p, asTree x = some (k, p) →
    DLATMReach atm w k ∧ p.length ≤ B + tapeBitsOf kT + 1
  tree_concept : ∀ x k p, asTree x = some (k, p) →
    ∀ c ∈ atmDLConcepts (compileATM atm eS) w.length B, c ≠ cInitRoot →
      (I.interp (conceptPred c) [x] ↔ atmNodeConcept atm eS w B k p c)
  nontree_false : ∀ x, asTree x = none →
    ¬ I.interp (conceptPred dCfg) [x] ∧
    (∀ d, ¬ I.interp (conceptPred (dLevel d)) [x]) ∧
    (∀ o, ¬ I.interp (conceptPred (dOut o)) [x]) ∧
    (∀ idx, ¬ I.interp (conceptPred (dRow idx)) [x])
  treeStep_ex : ∀ x k p, asTree x = some (k, p) → p.length < B + tapeBitsOf kT + 1 →
    ∀ b : Bool, ∃ y, TreeStep p.length x y ∧ asTree y = some (k, p ++ [b])
  treeStep_all : ∀ x k p, asTree x = some (k, p) → p.length < B + tapeBitsOf kT + 1 →
    ∀ y, TreeStep p.length x y → ∃ b : Bool, asTree y = some (k, p ++ [b])
  cfgStep_ex : ∀ u k, asTree u = some (k, []) →
    ∀ k', ATMNext atm w k k' → ∃ v, CfgStep u v ∧ asTree v = some (k', [])
  cfgStep_all : ∀ u k, asTree u = some (k, []) →
    ∀ v, CfgStep u v → ∃ k', ATMNext atm w k k' ∧ asTree v = some (k', [])

/-! ### Polynomial Encoding-Length Helpers for `EKABDomain` -/

theorem length_encList_le {α : Type} (e : α ↪ List Bool) (l : List α) (M : ℕ)
    (h : ∀ x ∈ l, (e x).length ≤ M) :
    (encList e l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons a rest ih =>
    have ha := h a List.mem_cons_self
    have hr := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

theorem length_encPredSym_le (p : PredSym) :
    (encPredSym p).length ≤ 4 * p.id + 2 * p.arity + 13 := by
  have h1 : (encPredSym p).length = 2 * (encNat p.id).length + 1 + (encNat p.arity).length :=
    length_encPair _
  have h2 := length_encNat_le_two_mul_add p.id
  have h3 := length_encNat_le_two_mul_add p.arity
  omega

theorem length_encCQAtom_le (a : CQAtom) (M : ℕ)
    (hM : match a with
      | .top (.var v) | .top (.const v) | .bot (.var v) | .bot (.const v) => v ≤ M
      | .concept c (.var v) | .concept c (.const v) => c ≤ M ∧ v ≤ M
      | .role r (.var v₁) (.var v₂) | .role r (.var v₁) (.const v₂)
      | .role r (.const v₁) (.var v₂) | .role r (.const v₁) (.const v₂) =>
          r ≤ M ∧ v₁ ≤ M ∧ v₂ ≤ M) :
    (encCQAtom a).length ≤ 16 * M + 60 := by
  have hterm : ∀ t : Term, (match t with | .var v | .const v => v ≤ M) →
      (encTerm t).length ≤ 2 * M + 5 := by
    intro t ht; cases t with
    | var v =>
      have : (encTerm (.var v)).length = 1 + (encNat v).length := by
        simp [encTerm_def, mkEnc_def]; omega
      have := length_encNat_le_two_mul_add v; omega
    | const c =>
      have : (encTerm (.const c)).length = 1 + (encNat c).length := by
        simp [encTerm_def, mkEnc_def]; omega
      have := length_encNat_le_two_mul_add c; omega
  cases a with
  | top t =>
    have h1 : (encCQAtom (.top t)).length = 2 + (encTerm t).length := by
      simp [encCQAtom_def, mkEnc_def, serializeCQAtom_eq1]; omega
    have h2 := hterm t (by cases t <;> exact hM); omega
  | bot t =>
    have h1 : (encCQAtom (.bot t)).length = 2 + (encTerm t).length := by
      simp [encCQAtom_def, mkEnc_def, serializeCQAtom_eq2]; omega
    have h2 := hterm t (by cases t <;> exact hM); omega
  | concept c t =>
    have h1 : (encCQAtom (.concept c t)).length =
        2 + (2 * (encNat c).length + 1 + (encTerm t).length) := by
      have : (encCQAtom (.concept c t)).length =
          2 + (encPair encNat encTerm (c, t)).length := by
        simp [encCQAtom_def, mkEnc_def, serializeCQAtom_eq3]; omega
      rw [this, length_encPair]
    have hc : c ≤ M := by cases t <;> exact hM.1
    have ht := hterm t (by cases t <;> exact hM.2)
    have := length_encNat_le_two_mul_add c; omega
  | role r t₁ t₂ =>
    have h1 : (encCQAtom (.role r t₁ t₂)).length =
        2 + (2 * (encNat r).length + 1 +
          (2 * (encTerm t₁).length + 1 + (encTerm t₂).length)) := by
      have : (encCQAtom (.role r t₁ t₂)).length =
          2 + (encPair encNat (encPair encTerm encTerm) (r, (t₁, t₂))).length := by
        simp [encCQAtom_def, mkEnc_def, serializeCQAtom_eq4]; omega
      rw [this, length_encPair, length_encPair]
    have hr : r ≤ M := by cases t₁ <;> cases t₂ <;> exact hM.1
    have ht1 := hterm t₁ (by cases t₁ <;> cases t₂ <;> exact hM.2.1)
    have ht2 := hterm t₂ (by cases t₁ <;> cases t₂ <;> exact hM.2.2)
    have := length_encNat_le_two_mul_add r; omega

theorem length_encCQ_le (q : CQ) (M : ℕ)
    (hv : ∀ v ∈ q.exVars, v ≤ M)
    (ha : ∀ a ∈ q.atoms, (encCQAtom a).length ≤ 16 * M + 60) :
    (encCQ q).length ≤
      2 * (q.exVars.length * (4 * M + 9)) + 1 + q.atoms.length * (32 * M + 121) := by
  have h1 : (encCQ q).length =
      2 * (encList encNat q.exVars).length + 1 + (encList encCQAtom q.atoms).length := by
    change (encPair (encList encNat) (encList encCQAtom) (q.exVars, q.atoms)).length = _
    exact length_encPair _
  have h2 := length_encList_le encNat q.exVars (2 * M + 4) fun v hvm =>
    (length_encNat_le_two_mul_add v).trans (by have := hv v hvm; omega)
  have h3 := length_encList_le encCQAtom q.atoms (16 * M + 60) ha
  nlinarith

theorem length_encEKABDomain_eq (d : EKABDomain) :
    (encEKABDomain d).length =
      2 * (encList encPredSym d.preds).length + 1 +
      (2 * (encList encEKABAction d.actions).length + 1 +
        (encList encFOFormula d.tbox).length) := by
  change (encPair (encList encPredSym)
    (encPair (encList encEKABAction) (encList encFOFormula))
    (d.preds, (d.actions, d.tbox))).length = _
  rw [length_encPair, length_encPair]

theorem atmCfgOf_def {kT : ℕ} {QState : Type} (atm : MultiTapeATM kT Bool QState) (w : List Bool)
    (coins : List Bool) :
    atmCfgOf atm w coins = atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w) := rfl

theorem atmExecBranch_def {kT : ℕ} {QState : Type} (atm : MultiTapeATM kT Bool QState)
    (w : List Bool) (k : ATMCfgKey) :
    atmExecBranch atm w k = (
  match (atmCfgOf atm w k.1).state, k.2 with
  | some qS, none =>
      if atm.universal qS then none else some (atmExistBranch atm (atmCfgOf atm w k.1))
  | some qS, some b => if atm.universal qS then some b else none
  | none, _ => none
) := rfl

theorem atmExpBit_def {kT : ℕ} {QState : Type} (atm : MultiTapeATM kT Bool QState) (w : List Bool)
    (B : ℕ) (k : ATMCfgKey) (p : List Bool) :
    atmExpBit atm w B k p = (
  if atmIsCloning atm w k then cfgLeafBit (atmCfgOf atm w k.1) B p
  else match atmExecBranch atm w k with
    | some b => cfgLeafBit (atmCfgOf atm w (k.1 ++ [b])) B p
    | none => false
) := rfl

theorem atmIsCloning_def {kT : ℕ} {QState : Type} (atm : MultiTapeATM kT Bool QState)
    (w : List Bool) (k : ATMCfgKey) :
    atmIsCloning atm w k = (
  match (atmCfgOf atm w k.1).state, k.2 with
  | some qS, none => atm.universal qS
  | _, _ => false
) := rfl

theorem atmNodeConcept_def {kT numStates : ℕ} {QState : Type} (atm : MultiTapeATM kT Bool QState)
    (eS : QState ≃ Fin numStates) (w : List Bool) (B : ℕ) (k : ATMCfgKey) (p : List Bool) (c : ℕ) :
    atmNodeConcept atm eS w B k p c = (
  let tbl := compileATM atm eS
  let D := B + tapeBitsOf kT + 1
  let offset : ℕ := 2 ^ (B - 1)
  let cfg := atmCfgOf atm w k.1
  let stateIdx := match cfg.state with | some q => (eS q).val | none => numStates
  let posNat (i : Fin kT) : ℕ := (cfg.workTapePos i + (offset : ℤ)).toNat
  let tag := c % 64
  let idx := c / 64
  match tag with
  | 1 => p = []
  | 2 => k = ([], none)
  | 3 => p.length = idx ∧ idx ≤ D
  | 4 => idx < p.length ∧ p.getD idx false = true
  | 5 => p.length = D ∧ cfgLeafBit cfg B p = true
  | 6 => p.length = D ∧ atmExpBit atm w B k p = true
  | 7 => atmIsCloning atm w k = true
  | 8 => (idx = 0 ∧ atmExecBranch atm w k = some false) ∨
         (idx = 1 ∧ atmExecBranch atm w k = some true)
  | 9 => p = [] ∧ idx = stateIdx
  | 10 => p = [] ∧ idx = outStatus cfg.output
  | 11 => p = [] ∧ idx = cfg.inputPos.val
  | 12 => p = [] ∧ idx = inputSymAt w cfg.inputPos.val
  | 13 => p = [] ∧ idx / 3 < w.length + 2 ∧ idx % 3 = inputSymAt w (idx / 3)
  | 14 => ∃ hi : idx / B < kT, idx % B < B ∧ msbBit B (posNat ⟨idx / B, hi⟩) (idx % B) = true
  | 15 => p = [] ∧ ∃ b qS, atmExecBranch atm w k = some b ∧ cfg.state = some qS ∧
      ∃ hi : idx / B < kT, idx % B < B ∧
        msbBit B (((atmCfgOf atm w (k.1 ++ [b])).workTapePos ⟨idx / B, hi⟩ +
          (offset : ℤ)).toNat) (idx % B) = true
  | 16 => p = [] ∧ ∃ hi : idx / (B + 1) < kT, idx % (B + 1) ≤ B ∧
      natCarryBit B (posNat ⟨idx / (B + 1), hi⟩) (idx % (B + 1)) = true
  | 17 => p = [] ∧ ∃ hi : idx / (B + 1) < kT, idx % (B + 1) ≤ B ∧
      natBorrowBit B (posNat ⟨idx / (B + 1), hi⟩) (idx % (B + 1)) = true
  | 18 => ∃ hi : idx / (B + 1) < kT, idx % (B + 1) ≤ B ∧ idx % (B + 1) ≤ p.length ∧
      ∀ d < idx % (B + 1), p.getD d false = msbBit B (posNat ⟨idx / (B + 1), hi⟩) d
  | 19 => ∃ hi : idx / 3 < kT, idx % 3 =
      optBoolIdx (cfg.workTapes ⟨idx / 3, hi⟩ (cfg.workTapePos ⟨idx / 3, hi⟩))
  | 20 => ∃ b qS, atmExecBranch atm w k = some b ∧ cfg.state = some qS ∧
      ∃ hi : idx / 3 < kT, idx % 3 =
        optBoolIdx (((atm.action qS cfg.inputSymbol cfg.workTapeSymbols b).workTapes
          ⟨idx / 3, hi⟩).1.getD (cfg.workTapes ⟨idx / 3, hi⟩ (cfg.workTapePos ⟨idx / 3, hi⟩)))
  | 21 => p = [] ∧ ∃ b qS, atmExecBranch atm w k = some b ∧ cfg.state = some qS ∧
      ∃ hi : idx / 3 < kT, idx % 3 =
        signIdx ((atm.action qS cfg.inputSymbol cfg.workTapeSymbols b).workTapes ⟨idx / 3, hi⟩).2
  | 22 => p = [] ∧ ∃ b qS, atmExecBranch atm w k = some b ∧ cfg.state = some qS ∧
      idx = signIdx (atm.action qS cfg.inputSymbol cfg.workTapeSymbols b).inputTape
  | 23 => p = [] ∧ ∃ r ∈ tbl.rows, r.rowIdx = idx ∧ r.q = stateIdx ∧
      r.out = outStatus cfg.output ∧ r.inSym = inputSymAt w cfg.inputPos.val ∧
      ∀ i (hi : i < kT), r.wReads.getD i 0 =
        optBoolIdx (cfg.workTapes ⟨i, hi⟩ (cfg.workTapePos ⟨i, hi⟩))
  | 24 => p = [] ∧ k.2 = none
  | 26 => p = [] ∧ cfg.state = none ∧ outStatus cfg.output ≠ 1
  | _ => False
) := rfl

theorem atmStepDepth_def {kT : ℕ} {QState : Type} (atm : MultiTapeATM kT Bool QState)
    (w : List Bool) (k : ATMCfgKey) :
    atmStepDepth atm w k = (
  atmUnivCountAux atm w [] k.1 + k.1.length + (if k.2.isSome then 1 else 0)
) := rfl

theorem atmUnivCountAux_eq1 {kT : ℕ} {QState : Type} (atm : MultiTapeATM kT Bool QState)
    (w pfx : List Bool) :
    atmUnivCountAux atm w pfx [] = 0 := rfl

theorem atmUnivCountAux_eq2 {kT : ℕ} {QState : Type} (atm : MultiTapeATM kT Bool QState)
    (w pfx : List Bool) (b : Bool) (rest : List Bool) :
    atmUnivCountAux atm w pfx (b :: rest) =
        (match (atmCfgOf atm w pfx).state with
          | some qS => if atm.universal qS = true then 1 else 0
          | none => 0) +
          atmUnivCountAux atm w (pfx ++ [b]) rest :=
  rfl

theorem dlRejectCQ_def : dlRejectCQ = ⟨[0], [.concept dReject (.var 0)]⟩ := rfl

end Papers.arxiv_2203_09361
