module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martín Escardó and Paulo Oliva, "Higher-order Games with Dependent Types", arXiv:2212.07735 (v2),
https://arxiv.org/abs/2212.07735. Original paper copyright (c) 2022–2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2212_07735.TicTacToe

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# Optimal Outcomes for Tic-Tac-Toe and Anti-Tic-Tac-Toe

This module proves that both Tic-Tac-Toe (`ticTacToeGame`) and Anti-Tic-Tac-Toe
(`antiTicTacToeGame`) from Martín Escardó and Paulo Oliva, *"Higher-order Games with Dependent
Types"* (`arXiv:2212.07735v2`), have optimal outcome `.draw`, and deduces that the selection-tree
strategies induced by `ticTacToeSTree` and `antiTicTacToeSTree` achieve `.draw`.

- `ticTacToeGame_optimalOutcome`: `ticTacToeGame.optimalOutcome = .draw`.
- `antiTicTacToeGame_optimalOutcome`: `antiTicTacToeGame.optimalOutcome = .draw`.
- `ticTacToe_strategy_outcome`:
  `ticTacToeGame.outcome (SelectionTree.strategy ticTacToeSTree ticTacToeOutcome) = .draw`.
- `antiTicTacToe_strategy_outcome`:
  `antiTicTacToeGame.outcome (SelectionTree.strategy antiTicTacToeSTree ticTacToeOutcome) = .draw`.
-/

@[expose] public section

namespace Papers.arxiv_2212_07735

section TicTacToeBitmaskProofs

private def bit9 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | _ => 256

private def boardMask (b : Fin 9 → Option Player) (p : Player) : Nat :=
  (if b 0 == some p then bit9 (0 : Fin 9).1 else 0) |||
  (if b 1 == some p then bit9 (1 : Fin 9).1 else 0) |||
  (if b 2 == some p then bit9 (2 : Fin 9).1 else 0) |||
  (if b 3 == some p then bit9 (3 : Fin 9).1 else 0) |||
  (if b 4 == some p then bit9 (4 : Fin 9).1 else 0) |||
  (if b 5 == some p then bit9 (5 : Fin 9).1 else 0) |||
  (if b 6 == some p then bit9 (6 : Fin 9).1 else 0) |||
  (if b 7 == some p then bit9 (7 : Fin 9).1 else 0) |||
  (if b 8 == some p then bit9 (8 : Fin 9).1 else 0)

private def hasWonMask (mask : Nat) : Bool :=
  (mask &&& 7 == 7) || (mask &&& 56 == 56) || (mask &&& 448 == 448) ||
  (mask &&& 73 == 73) || (mask &&& 146 == 146) || (mask &&& 292 == 292) ||
  (mask &&& 273 == 273) || (mask &&& 84 == 84)

private def isFreeMask (x o m : Nat) : Bool :=
  ((x ||| o) &&& bit9 m) == 0

private def countWinsMask (m opp : Nat) : Nat :=
  (if isFreeMask m opp 0 && hasWonMask (m ||| 1) then 1 else 0) +
  (if isFreeMask m opp 1 && hasWonMask (m ||| 2) then 1 else 0) +
  (if isFreeMask m opp 2 && hasWonMask (m ||| 4) then 1 else 0) +
  (if isFreeMask m opp 3 && hasWonMask (m ||| 8) then 1 else 0) +
  (if isFreeMask m opp 4 && hasWonMask (m ||| 16) then 1 else 0) +
  (if isFreeMask m opp 5 && hasWonMask (m ||| 32) then 1 else 0) +
  (if isFreeMask m opp 6 && hasWonMask (m ||| 64) then 1 else 0) +
  (if isFreeMask m opp 7 && hasWonMask (m ||| 128) then 1 else 0) +
  (if isFreeMask m opp 8 && hasWonMask (m ||| 256) then 1 else 0)

private def findWin (my opp : Nat) : Option Nat :=
  if isFreeMask my opp 0 && hasWonMask (my ||| 1) then some 0
  else if isFreeMask my opp 1 && hasWonMask (my ||| 2) then some 1
  else if isFreeMask my opp 2 && hasWonMask (my ||| 4) then some 2
  else if isFreeMask my opp 3 && hasWonMask (my ||| 8) then some 3
  else if isFreeMask my opp 4 && hasWonMask (my ||| 16) then some 4
  else if isFreeMask my opp 5 && hasWonMask (my ||| 32) then some 5
  else if isFreeMask my opp 6 && hasWonMask (my ||| 64) then some 6
  else if isFreeMask my opp 7 && hasWonMask (my ||| 128) then some 7
  else if isFreeMask my opp 8 && hasWonMask (my ||| 256) then some 8
  else none

private def findFork (my opp : Nat) : Option Nat :=
  if isFreeMask my opp 0 && countWinsMask (my ||| 1) opp ≥ 2 then some 0
  else if isFreeMask my opp 1 && countWinsMask (my ||| 2) opp ≥ 2 then some 1
  else if isFreeMask my opp 2 && countWinsMask (my ||| 4) opp ≥ 2 then some 2
  else if isFreeMask my opp 3 && countWinsMask (my ||| 8) opp ≥ 2 then some 3
  else if isFreeMask my opp 4 && countWinsMask (my ||| 16) opp ≥ 2 then some 4
  else if isFreeMask my opp 5 && countWinsMask (my ||| 32) opp ≥ 2 then some 5
  else if isFreeMask my opp 6 && countWinsMask (my ||| 64) opp ≥ 2 then some 6
  else if isFreeMask my opp 7 && countWinsMask (my ||| 128) opp ≥ 2 then some 7
  else if isFreeMask my opp 8 && countWinsMask (my ||| 256) opp ≥ 2 then some 8
  else none

private def isOppFork (my opp k : Nat) : Bool :=
  isFreeMask my opp k && countWinsMask (opp ||| bit9 k) my ≥ 2

private def oppForkCount (my opp : Nat) : Nat :=
  (if isOppFork my opp 0 then 1 else 0) + (if isOppFork my opp 1 then 1 else 0) +
  (if isOppFork my opp 2 then 1 else 0) + (if isOppFork my opp 3 then 1 else 0) +
  (if isOppFork my opp 4 then 1 else 0) + (if isOppFork my opp 5 then 1 else 0) +
  (if isOppFork my opp 6 then 1 else 0) + (if isOppFork my opp 7 then 1 else 0) +
  (if isOppFork my opp 8 then 1 else 0)

private def safeAntiFork (my opp m : Nat) : Bool :=
  if !isFreeMask my opp m then false
  else
    let nm := my ||| bit9 m
    countWinsMask nm opp == 1 &&
      match findWin nm opp with
      | some k => !isOppFork my opp k
      | none => false

private def firstOf (p : Nat → Bool) : List Nat → Option Nat
  | [] => none
  | m :: ms => if p m then some m else firstOf p ms

private def tttPolicy (my opp : Nat) : Nat :=
  match findWin my opp with
  | some m => m
  | none => match findWin opp my with
    | some m => m
    | none => match findFork my opp with
      | some m => m
      | none =>
        let fc := oppForkCount my opp
        if fc == 1 then (firstOf (isOppFork my opp) [0, 1, 2, 3, 4, 5, 6, 7, 8]).getD 0
        else if fc ≥ 2 then
          match firstOf (safeAntiFork my opp) [1, 3, 5, 7, 0, 2, 6, 8] with
          | some m => m
          | none => (firstOf (isFreeMask my opp) [4, 0, 2, 6, 8, 1, 3, 5, 7]).getD 0
        else (firstOf (isFreeMask my opp) [4, 0, 2, 6, 8, 1, 3, 5, 7]).getD 0

private def antiXPolicy (x o : Nat) : Nat :=
  if x == 0 && o == 0 then 4
  else (firstOf (fun m ↦ isFreeMask x o m && !isFreeMask x o (8 - m))
    [0, 1, 2, 3, 4, 5, 6, 7, 8]).getD 0

private def antiOScore (x o m : Nat) : Nat × Nat :=
  let no := o ||| bit9 m
  let oThreats := countWinsMask no x
  let centerPen := if m == 4 then 1 else 0
  let xThreats := countWinsMask x no
  (oThreats * 2 + centerPen, 10 - xThreats)

private def bestAntiO (x o : Nat) (curBest : Nat) : List Nat → Nat
  | [] => curBest
  | m :: ms =>
    if !isFreeMask x o m || hasWonMask (o ||| bit9 m) then bestAntiO x o curBest ms
    else
      let sc := antiOScore x o m
      let bsc := antiOScore x o curBest
      if sc.1 < bsc.1 || (sc.1 == bsc.1 && sc.2 < bsc.2) then bestAntiO x o m ms
      else bestAntiO x o curBest ms

private def antiOPolicy (x o : Nat) : Nat :=
  match firstOf (fun m ↦ isFreeMask x o m && !hasWonMask (o ||| bit9 m))
      [0, 1, 2, 3, 4, 5, 6, 7, 8] with
  | some m0 => bestAntiO x o m0 [0, 1, 2, 3, 4, 5, 6, 7, 8]
  | none => (firstOf (isFreeMask x o) [0, 1, 2, 3, 4, 5, 6, 7, 8]).getD 0

private def allFreeChecks (p : Nat → Bool) (x o : Nat) : Bool :=
  (!isFreeMask x o 0 || p 0) && (!isFreeMask x o 1 || p 1) && (!isFreeMask x o 2 || p 2) &&
  (!isFreeMask x o 3 || p 3) && (!isFreeMask x o 4 || p 4) && (!isFreeMask x o 5 || p 5) &&
  (!isFreeMask x o 6 || p 6) && (!isFreeMask x o 7 || p 7) && (!isFreeMask x o 8 || p 8)

private def checkPolicySafe (anti wantUpper : Bool) (pol : Nat → Nat → Nat) :
    Nat → Nat → Nat → Bool
  | 0, x, o =>
    if wantUpper then hasWonMask x || !hasWonMask o else !hasWonMask x
  | rem + 1, x, o =>
    if hasWonMask x then wantUpper
    else if hasWonMask o then !wantUpper
    else
      let isXTurn := (rem + 1) % 2 == 1
      let isMinNode := isXTurn != anti
      if isMinNode == wantUpper then
        let m := pol x o
        m < 9 && isFreeMask x o m &&
          checkPolicySafe anti wantUpper pol rem
            (if isXTurn then x ||| bit9 m else x)
            (if isXTurn then o else o ||| bit9 m)
      else
        allFreeChecks (fun m ↦
          checkPolicySafe anti wantUpper pol rem
            (if isXTurn then x ||| bit9 m else x)
            (if isXTurn then o else o ||| bit9 m)) x o

private lemma testBit_ite_zero (P : Prop) [Decidable P] (n k : Nat) :
    (if P then n else 0).testBit k = (decide P && n.testBit k) := by
  by_cases h : P <;> simp [h]

private lemma testBit_bit9 (i : Fin 9) (k : Nat) :
    (bit9 i.1).testBit k = decide (i.1 = k) := by
  by_cases hk : k < 9
  · obtain ⟨j, rfl⟩ : ∃ j : Fin 9, j.1 = k := ⟨⟨k, hk⟩, rfl⟩
    fin_cases i <;> fin_cases j <;> decide
  · have hge : 9 ≤ k := Nat.le_of_not_lt hk
    have hne : decide (i.1 = k) = false :=
      decide_eq_false (Nat.ne_of_lt (Nat.lt_of_lt_of_le i.2 hge))
    have hlt29 : bit9 i.1 < 2 ^ 9 := by fin_cases i <;> decide
    have hlt : bit9 i.1 < 2 ^ k := Nat.lt_of_lt_of_le hlt29 (Nat.pow_le_pow_right (by decide) hge)
    rw [Nat.testBit_lt_two_pow hlt, hne]

private lemma testBit_boardMask (b : Fin 9 → Option Player) (p : Player) (i : Fin 9) :
    (boardMask b p).testBit i.1 = (b i == some p) := by
  have hmem : ∀ (P : Prop) [Decidable P] (j : Fin 9),
      (if P then bit9 j.1 else 0).testBit i.1 = (decide P && decide (j = i)) := by
    intro P _ j
    rw [testBit_ite_zero, testBit_bit9]
    simp [Fin.ext_iff]
  simp only [boardMask, Nat.testBit_or, hmem, Bool.decide_eq_true]
  fin_cases i <;> simp

private lemma testBit_boardMask_ge (b : Fin 9 → Option Player) (p : Player) {k : Nat}
    (hk : 9 ≤ k) : (boardMask b p).testBit k = false := by
  have hmem : ∀ (P : Prop) [Decidable P] (j : Fin 9),
      (if P then bit9 j.1 else 0).testBit k = false := by
    intro P _ j
    rw [testBit_ite_zero, testBit_bit9,
      decide_eq_false (Nat.ne_of_lt (Nat.lt_of_lt_of_le j.2 hk)), Bool.and_false]
  simp only [boardMask, Nat.testBit_or, hmem, Bool.or_self]

private lemma band_bit9_eq_zero (m : Nat) (i : Fin 9) :
    ((m &&& bit9 i.1) == 0) = !m.testBit i.1 := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Bool.not_eq_true']
  constructor
  · intro h
    have ht := congrArg (fun n ↦ Nat.testBit n i.1) h
    simpa [Nat.testBit_and, testBit_bit9] using ht
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, testBit_bit9, Nat.zero_testBit]
    by_cases hik : i.1 = k
    · subst hik
      simp [h]
    · simp [hik]

private lemma isFreeMask_boardMask (b : Fin 9 → Option Player) (i : Fin 9) :
    isFreeMask (boardMask b .x) (boardMask b .o) i.1 = decide (b i = none) := by
  unfold isFreeMask
  rw [band_bit9_eq_zero, Nat.testBit_or, testBit_boardMask, testBit_boardMask]
  cases b i with
  | none => rfl
  | some p => cases p <;> rfl

private lemma boardMask_update_self (b : Fin 9 → Option Player) (p : Player) (i : Fin 9) :
    boardMask (Function.update b i (some p)) p = boardMask b p ||| bit9 i.1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, testBit_bit9]
  by_cases hk : k < 9
  · let j : Fin 9 := ⟨k, hk⟩
    change (boardMask (Function.update b i (some p)) p).testBit j.1 =
      ((boardMask b p).testBit j.1 || decide (i.1 = j.1))
    rw [testBit_boardMask, testBit_boardMask]
    by_cases hij : j = i
    · subst hij
      simp
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h.symm)
      simp [Function.update_of_ne hij, hne]
  · have hge : 9 ≤ k := Nat.le_of_not_lt hk
    have hne : i.1 ≠ k := Nat.ne_of_lt (Nat.lt_of_lt_of_le i.2 hge)
    simp [testBit_boardMask_ge _ _ hge, hne]

private lemma boardMask_update_other (b : Fin 9 → Option Player) {p q : Player} (hpq : p ≠ q)
    (i : Fin 9) (hi : b i = none) :
    boardMask (Function.update b i (some p)) q = boardMask b q := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 9
  · let j : Fin 9 := ⟨k, hk⟩
    change (boardMask (Function.update b i (some p)) q).testBit j.1 =
      (boardMask b q).testBit j.1
    rw [testBit_boardMask, testBit_boardMask]
    by_cases hij : j = i
    · subst hij
      simp [hi, hpq]
    · simp [Function.update_of_ne hij]
  · have hge : 9 ≤ k := Nat.le_of_not_lt hk
    simp [testBit_boardMask_ge _ _ hge]

private lemma band_triple_eq (m w : Nat) (a c d : Fin 9)
    (hw : w = bit9 a.1 ||| bit9 c.1 ||| bit9 d.1) :
    ((m &&& w) == w) = (m.testBit a.1 && m.testBit c.1 && m.testBit d.1) := by
  subst hw
  rw [Bool.eq_iff_iff, beq_iff_eq, Bool.and_eq_true, Bool.and_eq_true]
  constructor
  · intro h
    have ha := congrArg (fun n ↦ Nat.testBit n a.1) h
    have hc := congrArg (fun n ↦ Nat.testBit n c.1) h
    have hd := congrArg (fun n ↦ Nat.testBit n d.1) h
    simp only [Nat.testBit_and, Nat.testBit_or, testBit_bit9, decide_true, Bool.true_or,
      Bool.or_true, Bool.and_true] at ha hc hd
    exact ⟨⟨ha, hc⟩, hd⟩
  · rintro ⟨⟨ha, hc⟩, hd⟩
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and, Nat.testBit_or, testBit_bit9]
    by_cases hka : a.1 = k
    · subst hka; simp [ha]
    · by_cases hkc : c.1 = k
      · subst hkc; simp [hc]
      · by_cases hkd : d.1 = k
        · subst hkd; simp [hd]
        · simp [hka, hkc, hkd]

private lemma hasWonMask_boardMask (b : Fin 9 → Option Player) (p : Player) :
    hasWonMask (boardMask b p) = Player.hasWon b p := by
  unfold hasWonMask
  rw [Player.hasWon_def]
  dsimp only
  rw [band_triple_eq _ 7 0 1 2 rfl, band_triple_eq _ 56 3 4 5 rfl,
    band_triple_eq _ 448 6 7 8 rfl, band_triple_eq _ 73 0 3 6 rfl,
    band_triple_eq _ 146 1 4 7 rfl, band_triple_eq _ 292 2 5 8 rfl,
    band_triple_eq _ 273 0 4 8 rfl, band_triple_eq _ 84 2 4 6 rfl]
  simp only [testBit_boardMask]

private lemma allFreeChecks_true_of_isFreeMask {p : Nat → Bool} {x o : Nat}
    (hAll : allFreeChecks p x o = true) {m : Nat} (hm : m < 9) (hFree : isFreeMask x o m = true) :
    p m = true := by
  simp only [allFreeChecks, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hAll
  rcases hAll with ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  obtain ⟨m', rfl⟩ : ∃ m' : Fin 9, m'.1 = m := ⟨⟨m, hm⟩, rfl⟩
  fin_cases m' <;> dsimp only at hFree ⊢ <;> simp_all

private theorem kSequence_eq_mp {t₁ t₂ : TypeTree.{0}} {h : t₁ = t₂}
    (φt : QuantifierTree ThreeVal t₁) (q : Path t₂ → ThreeVal) :
    kSequence (Eq.mp (congrArg (QuantifierTree ThreeVal) h) φt) q =
      kSequence φt fun xs ↦ q (Eq.mp (congrArg Path h) xs) := by
  subst h
  rfl

private theorem path_eq_mp_cancel {t₁ t₂ : TypeTree.{0}} {h₁ : t₂ = t₁} {h₂ : t₁ = t₂}
    (xs : Path t₁) :
    Eq.mp (congrArg Path h₁) (Eq.mp (congrArg Path h₂) xs) = xs := by
  subst h₂
  rfl

private theorem kSequence_ticTacToeQTreeAt_terminal (anti : Bool) (rem : Nat)
    {s : TicTacToeState} (hT : s.isTerminal = true) :
    kSequence (ticTacToeQTreeAt anti (rem + 1) s) (ticTacToeOutcomeAt (rem + 1) s) =
      s.boardOutcome := by
  rw [ticTacToeQTreeAt_succ_of_isTerminal anti rem hT,
    kSequence_eq_mp (h := (ticTacToeTreeAt_succ_of_isTerminal rem hT).symm)
      (Structure.empty _) (ticTacToeOutcomeAt (rem + 1) s),
    kSequence_empty]
  exact ticTacToeOutcomeAt_succ_of_isTerminal rem hT _

private theorem ticTacToeOutcomeAt_nonterminal_cast {rem : Nat} {s : TicTacToeState}
    (hT : s.isTerminal = false)
    {h : (.branch s.Move fun i ↦ ticTacToeTreeAt rem (s.play i.1)) = ticTacToeTreeAt (rem + 1) s}
    (i : s.Move) (ys : Path (ticTacToeTreeAt rem (s.play i.1))) :
    ticTacToeOutcomeAt (rem + 1) s (Eq.mp (congrArg Path h) (Path.cons i ys)) =
      ticTacToeOutcomeAt rem (s.play i.1) ys := by
  rw [ticTacToeOutcomeAt_succ_of_not_isTerminal rem hT]
  dsimp only
  rw [path_eq_mp_cancel (h₁ := ticTacToeTreeAt_succ_of_not_isTerminal rem hT) (h₂ := h)]
  simp only [Path.head_cons, Path.tail_cons]

private theorem kSequence_ticTacToeQTreeAt_nonterminal (anti : Bool) (rem : Nat)
    {s : TicTacToeState} (hT : s.isTerminal = false)
    (hMove : Nonempty s.Move) :
    kSequence (ticTacToeQTreeAt anti (rem + 1) s) (ticTacToeOutcomeAt (rem + 1) s) =
      (if (s.turn == .x) != anti then minQuantifier else maxQuantifier) fun i : s.Move ↦
        kSequence (ticTacToeQTreeAt anti rem (s.play i.1))
          (ticTacToeOutcomeAt rem (s.play i.1)) := by
  rw [ticTacToeQTreeAt_succ_of_not_isTerminal anti rem hT]
  dsimp only
  rw [kSequence_eq_mp (h := (ticTacToeTreeAt_succ_of_not_isTerminal rem hT).symm),
    kSequence_cons_apply]
  refine congrArg
    (if ((s.turn == .x) != anti) = true then minQuantifier else maxQuantifier) ?_
  funext i
  congr 1
  funext ys
  exact ticTacToeOutcomeAt_nonterminal_cast hT
    (h := (ticTacToeTreeAt_succ_of_not_isTerminal rem hT).symm) i ys

private def TargetBound (wantUpper : Bool) (v : ThreeVal) : Prop :=
  if wantUpper then v ≤ .draw else .draw ≤ v

private theorem targetBound_boardOutcome {wantUpper : Bool} {s : TicTacToeState}
    (hCond : (if wantUpper then Player.hasWon s.board .x || !Player.hasWon s.board .o
      else !Player.hasWon s.board .x) = true) :
    TargetBound wantUpper s.boardOutcome := by
  cases wantUpper
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hCond
    dsimp only [TargetBound]
    simp only [Bool.false_eq_true, ↓reduceIte, TicTacToeState.boardOutcome_def, hCond]
    split_ifs <;> decide
  · dsimp only [TargetBound]
    simp only [↓reduceIte] at hCond
    simp only [↓reduceIte, TicTacToeState.boardOutcome_def]
    by_cases hx : Player.hasWon s.board .x = true
    · simp only [hx, ↓reduceIte]; decide
    · simp only [hx, Bool.false_or, Bool.not_eq_true'] at hCond
      simp only [hx, Bool.false_eq_true, ↓reduceIte, hCond]
      exact le_rfl

private theorem boardMask_play_x (s : TicTacToeState) (i : s.Move) :
    boardMask (s.play i.1).board .x =
      (if s.turn == .x then boardMask s.board .x ||| bit9 i.1.1 else boardMask s.board .x) := by
  cases hs : s.turn
  · simp only [TicTacToeState.play_board, hs, BEq.rfl, ↓reduceIte]
    exact boardMask_update_self s.board .x i.1
  · simp only [TicTacToeState.play_board, hs, beq_iff_eq, reduceCtorEq, ↓reduceIte]
    exact boardMask_update_other s.board (by decide) i.1 i.2

private theorem boardMask_play_o (s : TicTacToeState) (i : s.Move) :
    boardMask (s.play i.1).board .o =
      (if s.turn == .x then boardMask s.board .o else boardMask s.board .o ||| bit9 i.1.1) := by
  cases hs : s.turn
  · simp only [TicTacToeState.play_board, hs, BEq.rfl, ↓reduceIte]
    exact boardMask_update_other s.board (by decide) i.1 i.2
  · simp only [TicTacToeState.play_board, hs, beq_iff_eq, reduceCtorEq, ↓reduceIte]
    exact boardMask_update_self s.board .o i.1

private theorem checkPolicySafe_sound (anti wantUpper : Bool) (pol : Nat → Nat → Nat) :
    ∀ (rem : Nat) (s : TicTacToeState),
      (rem % 2 == 1) = (s.turn == .x) →
      checkPolicySafe anti wantUpper pol rem (boardMask s.board .x) (boardMask s.board .o) = true →
      TargetBound wantUpper (kSequence (ticTacToeQTreeAt anti rem s) (ticTacToeOutcomeAt rem s))
  | 0, s, _, hOk => by
    have hK : kSequence (ticTacToeQTreeAt anti 0 s) (ticTacToeOutcomeAt 0 s) = s.boardOutcome := by
      calc kSequence (ticTacToeQTreeAt anti 0 s) (ticTacToeOutcomeAt 0 s)
        _ = kSequence
              (Eq.mp (congrArg (QuantifierTree ThreeVal) (ticTacToeTreeAt_zero s).symm)
                (Structure.empty _))
              (ticTacToeOutcomeAt 0 s) :=
            congrArg (fun qt ↦ kSequence qt (ticTacToeOutcomeAt 0 s))
              (ticTacToeQTreeAt_zero anti s)
        _ = kSequence (Structure.empty _) (fun xs ↦ ticTacToeOutcomeAt 0 s
              (Eq.mp (congrArg Path (ticTacToeTreeAt_zero s).symm) xs)) :=
            kSequence_eq_mp (h := (ticTacToeTreeAt_zero s).symm)
              (Structure.empty _) (ticTacToeOutcomeAt 0 s)
        _ = ticTacToeOutcomeAt 0 s
              (Eq.mp (congrArg Path (ticTacToeTreeAt_zero s).symm) Path.empty) :=
            kSequence_empty _
        _ = s.boardOutcome := ticTacToeOutcomeAt_zero s _
    rw [hK]
    simp only [checkPolicySafe, hasWonMask_boardMask] at hOk
    exact targetBound_boardOutcome hOk
  | rem + 1, s, hTurn, hOk => by
    have hOk' := hOk
    unfold checkPolicySafe at hOk'
    rw [hasWonMask_boardMask, hasWonMask_boardMask] at hOk'
    by_cases hX : Player.hasWon s.board .x = true
    · have hTerm : s.isTerminal = true := (TicTacToeState.isTerminal_iff s).mpr (Or.inl hX)
      rw [kSequence_ticTacToeQTreeAt_terminal anti rem hTerm]
      simp only [hX, ↓reduceIte] at hOk'
      apply targetBound_boardOutcome
      cases wantUpper <;> simp_all
    · by_cases hO : Player.hasWon s.board .o = true
      · have hTerm : s.isTerminal = true :=
          (TicTacToeState.isTerminal_iff s).mpr (Or.inr (Or.inl hO))
        rw [kSequence_ticTacToeQTreeAt_terminal anti rem hTerm]
        simp only [hX, hO, Bool.false_eq_true, ↓reduceIte] at hOk'
        apply targetBound_boardOutcome
        cases wantUpper <;> simp_all
      · by_cases hFree : s.hasFree = false
        · have hTerm : s.isTerminal = true :=
            (TicTacToeState.isTerminal_iff s).mpr (Or.inr (Or.inr hFree))
          rw [kSequence_ticTacToeQTreeAt_terminal anti rem hTerm]
          apply targetBound_boardOutcome
          cases wantUpper <;> simp [hX, hO]
        · have hTerm : s.isTerminal = false := by
            simp only [TicTacToeState.isTerminal_def, Bool.or_eq_false_iff, Bool.not_eq_false']
            exact ⟨⟨Bool.eq_false_iff.mpr hX, Bool.eq_false_iff.mpr hO⟩,
              Bool.eq_true_of_not_eq_false hFree⟩
          have hMove : Nonempty s.Move := TicTacToeState.nonempty_move_of_isTerminal_false hTerm
          rw [kSequence_ticTacToeQTreeAt_nonterminal anti rem hTerm hMove]
          have hTurn' : ((rem + 1) % 2 == 1) = (s.turn == .x) := hTurn
          have hNextTurn : (rem % 2 == 1) = (s.turn.swap == .x) := by
            cases hs : s.turn <;> simp [hs] at hTurn' ⊢ <;> omega
          simp only [hX, hO, Bool.false_eq_true, ↓reduceIte, hTurn'] at hOk'
          by_cases hOur : (((s.turn == .x) != anti) == wantUpper) = true
          · simp only [hOur, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hOk'
            obtain ⟨⟨hm9, hFreeM⟩, hNext⟩ := hOk'
            let m : Fin 9 := ⟨pol (boardMask s.board .x) (boardMask s.board .o), hm9⟩
            have hmFree : s.board m = none := by
              have hb := isFreeMask_boardMask s.board m
              rw [hFreeM] at hb
              exact of_decide_eq_true hb.symm
            let mv : s.Move := ⟨m, hmFree⟩
            have hPlayTurn : (rem % 2 == 1) = ((s.play mv.1).turn == .x) := by
              rw [TicTacToeState.play_turn]
              exact hNextTurn
            have hSub := checkPolicySafe_sound anti wantUpper pol rem (s.play mv.1) hPlayTurn (by
              rwa [boardMask_play_x s mv, boardMask_play_o s mv])
            let f : s.Move → ThreeVal := fun i ↦
              kSequence (ticTacToeQTreeAt anti rem (s.play i.1))
                (ticTacToeOutcomeAt rem (s.play i.1))
            cases wantUpper
            · have hMax : ((s.turn == .x) != anti) = false := by
                cases h : ((s.turn == .x) != anti) <;> simp_all
              dsimp only [TargetBound] at hSub ⊢
              simp only [hMax, Bool.false_eq_true, ↓reduceIte] at hSub ⊢
              exact hSub.trans (le_maxQuantifier f mv)
            · have hMin : ((s.turn == .x) != anti) = true := by
                cases h : ((s.turn == .x) != anti) <;> simp_all
              dsimp only [TargetBound] at hSub ⊢
              simp only [hMin, ↓reduceIte] at hSub ⊢
              exact (minQuantifier_le f mv).trans hSub
          · simp only [hOur, Bool.false_eq_true, ↓reduceIte] at hOk'
            cases wantUpper
            · have hMin : ((s.turn == .x) != anti) = true := by
                cases h : ((s.turn == .x) != anti) <;> simp_all
              dsimp only [TargetBound]
              simp only [hMin, Bool.false_eq_true, ↓reduceIte]
              apply le_minQuantifier
              intro mv
              have hPlayTurn : (rem % 2 == 1) = ((s.play mv.1).turn == .x) := by
                rw [TicTacToeState.play_turn]
                exact hNextTurn
              have hStep :=
                checkPolicySafe_sound anti false pol rem (s.play mv.1) hPlayTurn (by
                  rw [boardMask_play_x s mv, boardMask_play_o s mv]
                  exact allFreeChecks_true_of_isFreeMask hOk' mv.1.2
                    ((isFreeMask_boardMask s.board mv.1).trans (decide_eq_true mv.2)))
              exact hStep
            · have hMax : ((s.turn == .x) != anti) = false := by
                cases h : ((s.turn == .x) != anti) <;> simp_all
              dsimp only [TargetBound]
              simp only [hMax, Bool.false_eq_true, ↓reduceIte]
              apply maxQuantifier_le
              intro mv
              have hPlayTurn : (rem % 2 == 1) = ((s.play mv.1).turn == .x) := by
                rw [TicTacToeState.play_turn]
                exact hNextTurn
              have hStep :=
                checkPolicySafe_sound anti true pol rem (s.play mv.1) hPlayTurn (by
                  rw [boardMask_play_x s mv, boardMask_play_o s mv]
                  exact allFreeChecks_true_of_isFreeMask hOk' mv.1.2
                    ((isFreeMask_boardMask s.board mv.1).trans (decide_eq_true mv.2)))
              exact hStep

private theorem tttX_ok : checkPolicySafe false true tttPolicy 9 0 0 = true := by rfl

private theorem tttO_ok_0 : checkPolicySafe false false (fun x o ↦ tttPolicy o x) 8 1 0 = true := by
  rfl
private theorem tttO_ok_1 : checkPolicySafe false false (fun x o ↦ tttPolicy o x) 8 2 0 = true := by
  rfl
private theorem tttO_ok_2 : checkPolicySafe false false (fun x o ↦ tttPolicy o x) 8 4 0 = true := by
  rfl
private theorem tttO_ok_3 : checkPolicySafe false false (fun x o ↦ tttPolicy o x) 8 8 0 = true := by
  rfl
private theorem tttO_ok_4 : checkPolicySafe false false (fun x o ↦ tttPolicy o x) 8 16 0 =
    true := by rfl
private theorem tttO_ok_5 : checkPolicySafe false false (fun x o ↦ tttPolicy o x) 8 32 0 =
    true := by rfl
private theorem tttO_ok_6 : checkPolicySafe false false (fun x o ↦ tttPolicy o x) 8 64 0 =
    true := by rfl
private theorem tttO_ok_7 : checkPolicySafe false false (fun x o ↦ tttPolicy o x) 8 128 0 =
    true := by rfl
private theorem tttO_ok_8 : checkPolicySafe false false (fun x o ↦ tttPolicy o x) 8 256 0 =
    true := by rfl

private theorem tttO_ok : checkPolicySafe false false (fun x o ↦ tttPolicy o x) 9 0 0 = true := by
  change allFreeChecks (fun m ↦
    checkPolicySafe false false (fun x o ↦ tttPolicy o x) 8 (bit9 m) 0) 0 0 = true
  simp only [allFreeChecks, isFreeMask, bit9, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  exact ⟨⟨⟨⟨⟨⟨⟨⟨Or.inr tttO_ok_0, Or.inr tttO_ok_1⟩, Or.inr tttO_ok_2⟩,
    Or.inr tttO_ok_3⟩, Or.inr tttO_ok_4⟩, Or.inr tttO_ok_5⟩,
    Or.inr tttO_ok_6⟩, Or.inr tttO_ok_7⟩, Or.inr tttO_ok_8⟩

private theorem antiX_ok : checkPolicySafe true false antiXPolicy 9 0 0 = true := by rfl

private theorem antiO_ok_0 : checkPolicySafe true true antiOPolicy 8 1 0 = true := by rfl
private theorem antiO_ok_1 : checkPolicySafe true true antiOPolicy 8 2 0 = true := by rfl
private theorem antiO_ok_2 : checkPolicySafe true true antiOPolicy 8 4 0 = true := by rfl
private theorem antiO_ok_3 : checkPolicySafe true true antiOPolicy 8 8 0 = true := by rfl
private theorem antiO_ok_4 : checkPolicySafe true true antiOPolicy 8 16 0 = true := by rfl
private theorem antiO_ok_5 : checkPolicySafe true true antiOPolicy 8 32 0 = true := by rfl
private theorem antiO_ok_6 : checkPolicySafe true true antiOPolicy 8 64 0 = true := by rfl
private theorem antiO_ok_7 : checkPolicySafe true true antiOPolicy 8 128 0 = true := by rfl
private theorem antiO_ok_8 : checkPolicySafe true true antiOPolicy 8 256 0 = true := by rfl

private theorem antiO_ok : checkPolicySafe true true antiOPolicy 9 0 0 = true := by
  change allFreeChecks (fun m ↦ checkPolicySafe true true antiOPolicy 8 (bit9 m) 0) 0 0 = true
  simp only [allFreeChecks, isFreeMask, bit9, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  exact ⟨⟨⟨⟨⟨⟨⟨⟨Or.inr antiO_ok_0, Or.inr antiO_ok_1⟩, Or.inr antiO_ok_2⟩,
    Or.inr antiO_ok_3⟩, Or.inr antiO_ok_4⟩, Or.inr antiO_ok_5⟩,
    Or.inr antiO_ok_6⟩, Or.inr antiO_ok_7⟩, Or.inr antiO_ok_8⟩

end TicTacToeBitmaskProofs

/-- Under optimal play, Tic-Tac-Toe ends in a draw. -/
theorem ticTacToeGame_optimalOutcome : ticTacToeGame.optimalOutcome = .draw := by
  rw [Game.optimalOutcome_def, ticTacToeGame_quantifiers, ticTacToeGame_outcome,
    ticTacToeQTree_def, ticTacToeOutcome_def]
  have hUpper :
      kSequence (ticTacToeQTreeAt false 9 TicTacToeState.initial)
        (ticTacToeOutcomeAt 9 TicTacToeState.initial) ≤ .draw :=
    checkPolicySafe_sound false true tttPolicy 9 TicTacToeState.initial rfl tttX_ok
  have hLower :
      .draw ≤
        kSequence (ticTacToeQTreeAt false 9 TicTacToeState.initial)
          (ticTacToeOutcomeAt 9 TicTacToeState.initial) :=
    checkPolicySafe_sound false false (fun x o ↦ tttPolicy o x) 9 TicTacToeState.initial rfl
      tttO_ok
  exact le_antisymm hUpper hLower

/-- Under optimal play, Anti-Tic-Tac-Toe also ends in a draw. -/
theorem antiTicTacToeGame_optimalOutcome : antiTicTacToeGame.optimalOutcome = .draw := by
  rw [Game.optimalOutcome_def, antiTicTacToeGame_quantifiers, antiTicTacToeGame_outcome,
    antiTicTacToeQTree_def, ticTacToeOutcome_def]
  have hUpper :
      kSequence (ticTacToeQTreeAt true 9 TicTacToeState.initial)
        (ticTacToeOutcomeAt 9 TicTacToeState.initial) ≤ .draw :=
    checkPolicySafe_sound true true antiOPolicy 9 TicTacToeState.initial rfl antiO_ok
  have hLower :
      .draw ≤
        kSequence (ticTacToeQTreeAt true 9 TicTacToeState.initial)
          (ticTacToeOutcomeAt 9 TicTacToeState.initial) :=
    checkPolicySafe_sound true false antiXPolicy 9 TicTacToeState.initial rfl antiX_ok
  exact le_antisymm hUpper hLower

/-- The strategic path induced by `ticTacToeSTree` achieves the draw outcome in Tic-Tac-Toe. -/
theorem ticTacToe_strategy_outcome :
    ticTacToeGame.outcome
      (Strategy.spath (SelectionTree.strategy ticTacToeSTree ticTacToeOutcome)) = .draw :=
  ticTacToe_strategy_isOptimal.outcome_spath_eq_optimalOutcome.trans ticTacToeGame_optimalOutcome

/-- The strategic path induced by `antiTicTacToeSTree` achieves the draw outcome in
Anti-Tic-Tac-Toe. -/
theorem antiTicTacToe_strategy_outcome :
    antiTicTacToeGame.outcome
      (Strategy.spath (SelectionTree.strategy antiTicTacToeSTree ticTacToeOutcome)) = .draw :=
  antiTicTacToe_strategy_isOptimal.outcome_spath_eq_optimalOutcome.trans
    antiTicTacToeGame_optimalOutcome

end Papers.arxiv_2212_07735
