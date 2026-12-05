module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Some Tribonacci
   Conjectures", arXiv:2210.03996v1, https://arxiv.org/abs/2210.03996v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.TribonacciWord
public import Mathlib.Computability.DFA
public import Papers.arxiv_2210_03996.Defs
public import Papers.arxiv_2210_03996.EscapeBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Synchronized Automata for `D`, `E`, `F`, `X`, and `Y`

This module constructs explicit finite-state deterministic automata over `Bool × Bool` witnessing
that `List.tribZeroCount` (`D`), `List.tribOneCount` (`E`), `List.tribTwoCount` (`F`), `gameX`
(`X`), and `gameY` (`Y`) are Tribonacci-synchronized (`IsTribSynchronized`), verifies the Section
3.2 `Walnut` induction checks `check1`, `check2`, and `check3` on `xautDFA` and `yautDFA`, and
establishes the finite-box discrepancy classification `tribState_sub_opX_cases`.

## Main declarations

* `Papers.arxiv_2210_03996.no111DFA`, `Papers.arxiv_2210_03996.tzMod3DFA`: component DFAs
  checking `List.No111` and tracking `trailingZeros % 3`.
* `Papers.arxiv_2210_03996.diffBoxDFA`: generic finite-box companion-difference DFA over
  `Bool × Bool`.
* `Papers.arxiv_2210_03996.syncCountDFA`, `Papers.arxiv_2210_03996.syncWordMod3DFA`,
  `Papers.arxiv_2210_03996.syncDFAD`, `Papers.arxiv_2210_03996.syncDFAE`,
  `Papers.arxiv_2210_03996.syncDFAF`, `Papers.arxiv_2210_03996.xautDFA`,
  `Papers.arxiv_2210_03996.yautDFA`: exact Tribonacci-synchronized DFAs for `D`, `E`, `F`, `X`,
  and `Y`.
* `Papers.arxiv_2210_03996.isTribSynchronized_tribZeroCount`,
  `Papers.arxiv_2210_03996.isTribSynchronized_tribOneCount`,
  `Papers.arxiv_2210_03996.isTribSynchronized_tribTwoCount`,
  `Papers.arxiv_2210_03996.isTribSynchronized_gameX`,
  `Papers.arxiv_2210_03996.isTribSynchronized_gameY`: Section 2 and Section 3 synchronization
  theorems.
* `Papers.arxiv_2210_03996.xautDFA_yautDFA_check1`,
  `Papers.arxiv_2210_03996.xautDFA_yautDFA_check2`,
  `Papers.arxiv_2210_03996.xautDFA_yautDFA_check3`: Section 3.2 `Walnut` verification checks.
* `Papers.arxiv_2210_03996.tribState_sub_opX_cases`: finite-box classification of
  `tribState z - opX (tribState w)` when `z.tribVal = w.tribVal + List.tribZeroCount w.tribVal`.

## Source correspondence

Corresponds to Section 2 (lines 164–174) and Section 3 (lines 210–339) of Jeffrey Shallit,
*Some Tribonacci Conjectures*, `arXiv:2210.03996v1` (2022-10-08).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_03996

/-! ### 1. Integer Pisot bounds and generic finite-box difference DFA -/

private def pLoInt (s : ℤ × ℤ × ℤ) : ℤ :=
  (if 0 ≤ s.1 then 33826 else 33842) * s.1 +
    (if 0 ≤ s.2.1 then 18392 else 18396) * s.2.1 + 10000 * s.2.2

private def pHiInt (s : ℤ × ℤ × ℤ) : ℤ :=
  (if 0 ≤ s.1 then 33842 else 33826) * s.1 +
    (if 0 ≤ s.2.1 then 18396 else 18392) * s.2.1 + 10000 * s.2.2

private lemma pLoInt_le_pisotDot (s : ℤ × ℤ × ℤ) : (pLoInt s : ℝ) ≤ 10000 * pisotDot s := by
  have ⟨h1l, h1u⟩ := tribPisot_mem_Ioo
  have ⟨h2l, h2u⟩ := tribPisot_sq_mem_Ioo
  rw [pisotDot_def, pLoInt]
  push_cast
  by_cases h1 : 0 ≤ s.1 <;> by_cases h2 : 0 ≤ s.2.1
  · have hs1 : (0 : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast h1
    have hs2 : (0 : ℝ) ≤ (s.2.1 : ℝ) := by exact_mod_cast h2
    simp only [h1, ↓reduceIte, h2]
    nlinarith
  · have hs1 : (0 : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast h1
    have hs2 : (s.2.1 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h2)
    simp only [h1, ↓reduceIte, h2]
    nlinarith
  · have hs1 : (s.1 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h1)
    have hs2 : (0 : ℝ) ≤ (s.2.1 : ℝ) := by exact_mod_cast h2
    simp only [h1, ↓reduceIte, h2]
    nlinarith
  · have hs1 : (s.1 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h1)
    have hs2 : (s.2.1 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h2)
    simp only [h1, ↓reduceIte, h2]
    nlinarith

private lemma pisotDot_le_pHiInt (s : ℤ × ℤ × ℤ) : 10000 * pisotDot s ≤ (pHiInt s : ℝ) := by
  have ⟨h1l, h1u⟩ := tribPisot_mem_Ioo
  have ⟨h2l, h2u⟩ := tribPisot_sq_mem_Ioo
  rw [pisotDot_def, pHiInt]
  push_cast
  by_cases h1 : 0 ≤ s.1 <;> by_cases h2 : 0 ≤ s.2.1
  · have hs1 : (0 : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast h1
    have hs2 : (0 : ℝ) ≤ (s.2.1 : ℝ) := by exact_mod_cast h2
    simp only [h1, ↓reduceIte, h2]
    nlinarith
  · have hs1 : (0 : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast h1
    have hs2 : (s.2.1 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h2)
    simp only [h1, ↓reduceIte, h2]
    nlinarith
  · have hs1 : (s.1 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h1)
    have hs2 : (0 : ℝ) ≤ (s.2.1 : ℝ) := by exact_mod_cast h2
    simp only [h1, ↓reduceIte, h2]
    nlinarith
  · have hs1 : (s.1 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h1)
    have hs2 : (s.2.1 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h2)
    simp only [h1, ↓reduceIte, h2]
    nlinarith

private def checkBoxClosure (box : List (ℤ × ℤ × ℤ)) (e₁ : ℤ × ℤ × ℤ) (Bscaled : ℤ) : Bool :=
  box.all fun s ↦ [false, true].all fun bw ↦ [false, true].all fun bz ↦
    let nds := List.tribStep s bz - if bw then e₁ else 0
    decide (nds ∈ box) || decide (Bscaled < pLoInt nds) || decide (pHiInt nds < -Bscaled)

private lemma abs_pisotDot_gt_of_checkBoxClosure {box : List (ℤ × ℤ × ℤ)} {e₁ : ℤ × ℤ × ℤ}
    {Bscaled : ℤ} (hclose : checkBoxClosure box e₁ Bscaled = true)
    {s : ℤ × ℤ × ℤ} (hs : s ∈ box) (bw bz : Bool)
    (hnot : List.tribStep s bz - (if bw then e₁ else 0) ∉ box) :
    (Bscaled : ℝ) / 10000 < |pisotDot (List.tribStep s bz - if bw then e₁ else 0)| := by
  have hall := List.all_eq_true.mp hclose s hs
  simp only [List.all_cons, List.all_nil, Bool.and_true] at hall
  have hbit :
      (decide (List.tribStep s bz - (if bw then e₁ else 0) ∈ box) ||
          decide (Bscaled < pLoInt (List.tribStep s bz - if bw then e₁ else 0)) ||
          decide (pHiInt (List.tribStep s bz - if bw then e₁ else 0) < -Bscaled)) = true := by
    cases bw <;> cases bz <;> simp_all
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hbit
  rcases hbit with (hmem | hlo) | hhi
  · exact absurd hmem hnot
  · have hr : (Bscaled : ℝ) < (pLoInt (List.tribStep s bz - if bw then e₁ else 0) : ℝ) := by
      exact_mod_cast hlo
    have hp := lt_of_lt_of_le hr (pLoInt_le_pisotDot _)
    have hdiv : (Bscaled : ℝ) / 10000 < pisotDot (List.tribStep s bz - if bw then e₁ else 0) := by
      linarith
    exact lt_of_lt_of_le hdiv (le_abs_self _)
  · have hr : (pHiInt (List.tribStep s bz - if bw then e₁ else 0) : ℝ) < -(Bscaled : ℝ) := by
      exact_mod_cast hhi
    have hp := lt_of_le_of_lt (pisotDot_le_pHiInt _) hr
    have hdiv : pisotDot (List.tribStep s bz - if bw then e₁ else 0) < -(Bscaled : ℝ) / 10000 := by
      linarith
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

/-- Index lookup in a finite discrepancy list `box`, returning `none` if absent. -/
def findBoxIdx (box : List (ℤ × ℤ × ℤ)) (nds : ℤ × ℤ × ℤ) : Option (Fin box.length) :=
  (List.finRange box.length).find? fun i ↦ decide (box[i] = nds)

private lemma findBoxIdx_eq_some {box : List (ℤ × ℤ × ℤ)} {nds : ℤ × ℤ × ℤ} {j : Fin box.length}
    (hj : findBoxIdx box nds = some j) : box[j] = nds := by
  have := List.find?_some hj
  simpa using this

private lemma findBoxIdx_eq_none {box : List (ℤ × ℤ × ℤ)} {nds : ℤ × ℤ × ℤ}
    (hnone : findBoxIdx box nds = none) : nds ∉ box := by
  intro hmem
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨k, hk, hget⟩
  have hn := List.find?_eq_none.mp hnone ⟨k, hk⟩ (List.mem_finRange _)
  simp [hget] at hn

/-- Finite-box companion-difference DFA over `Bool × Bool` with sink `none`. -/
def diffBoxDFA (box : List (ℤ × ℤ × ℤ)) (hne : 0 < box.length) (e₁ : ℤ × ℤ × ℤ)
    (acc : Set (Option (Fin box.length))) : DFA (Bool × Bool) (Option (Fin box.length)) where
  step q? ab :=
    match q? with
    | none => none
    | some i => findBoxIdx box (List.tribStep box[i] ab.2 - if ab.1 then e₁ else 0)
  start := some ⟨0, hne⟩
  accept := acc

/-- Definitional expansion of `diffBoxDFA`. -/
theorem diffBoxDFA_def (box : List (ℤ × ℤ × ℤ)) (hne : 0 < box.length) (e₁ : ℤ × ℤ × ℤ)
    (acc : Set (Option (Fin box.length))) :
    diffBoxDFA box hne e₁ acc =
      { step := fun q? ab ↦
          match q? with
          | none => none
          | some i => findBoxIdx box (List.tribStep box[i] ab.2 - if ab.1 then e₁ else 0)
        start := some ⟨0, hne⟩
        accept := acc } := rfl

private lemma diffBoxDFA_eval_sound (box : List (ℤ × ℤ × ℤ)) (hne : 0 < box.length)
    (hbox0 : box[0]'hne = (0, 0, 0)) (L : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ) (e₁ : ℤ × ℤ × ℤ)
    (hL0 : L (0, 0, 0) = (0, 0, 0))
    (hstep : ∀ w z bw bz,
      List.tribState (z ++ [bz]) - L (List.tribState (w ++ [bw])) =
        List.tribStep (List.tribState z - L (List.tribState w)) bz - if bw then e₁ else 0)
    (acc : Set (Option (Fin box.length))) (p : List (Bool × Bool)) (i : Fin box.length)
    (heval : (diffBoxDFA box hne e₁ acc).eval p = some i) :
    box[i] = List.tribState (p.map Prod.snd) - L (List.tribState (p.map Prod.fst)) := by
  induction p using List.reverseRecOn generalizing i with
  | nil =>
    have h0 : some (⟨0, hne⟩ : Fin box.length) = some i := by
      simpa [diffBoxDFA] using heval
    have hi : (⟨0, hne⟩ : Fin box.length) = i := Option.some.inj h0
    subst hi
    have hzero : ((0, 0, 0) : ℤ × ℤ × ℤ) - (0, 0, 0) = (0, 0, 0) := by decide
    rw [List.map_nil, List.map_nil, List.tribState_nil, hL0, hzero]
    exact hbox0
  | append_singleton p ab ih =>
    rcases ab with ⟨bw, bz⟩
    rw [DFA.eval_append_singleton] at heval
    change (diffBoxDFA box hne e₁ acc).step ((diffBoxDFA box hne e₁ acc).eval p) (bw, bz) =
      some i at heval
    rcases hprev : (diffBoxDFA box hne e₁ acc).eval p with _ | j
    · rw [hprev] at heval
      simp [diffBoxDFA] at heval
    · rw [hprev] at heval
      have heval' : findBoxIdx box (List.tribStep box[j] bz - if bw then e₁ else 0) = some i := by
        simpa [diffBoxDFA] using heval
      have hj := ih j hprev
      have hfind := findBoxIdx_eq_some heval'
      rw [hfind, hj, List.map_append, List.map_append, List.map_singleton, List.map_singleton,
        hstep]

private lemma diffBoxDFA_eval_complete (box : List (ℤ × ℤ × ℤ)) (hne : 0 < box.length)
    (hbox0 : box[0]'hne = (0, 0, 0)) (L : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ) (e₁ : ℤ × ℤ × ℤ)
    (hL0 : L (0, 0, 0) = (0, 0, 0))
    (hstep : ∀ w z bw bz,
      List.tribState (z ++ [bz]) - L (List.tribState (w ++ [bw])) =
        List.tribStep (List.tribState z - L (List.tribState w)) bz - if bw then e₁ else 0)
    {Bscaled : ℤ} (hclose : checkBoxClosure box e₁ Bscaled = true)
    (acc : Set (Option (Fin box.length))) (p : List (Bool × Bool))
    (hbound : ∀ q, q <+: p →
      |pisotDot (List.tribState (q.map Prod.snd) - L (List.tribState (q.map Prod.fst)))| ≤
        (Bscaled : ℝ) / 10000) :
    ∃ i : Fin box.length,
      (diffBoxDFA box hne e₁ acc).eval p = some i ∧
        box[i] = List.tribState (p.map Prod.snd) - L (List.tribState (p.map Prod.fst)) := by
  induction p using List.reverseRecOn with
  | nil =>
    refine ⟨⟨0, hne⟩, rfl, ?_⟩
    have hzero : ((0, 0, 0) : ℤ × ℤ × ℤ) - (0, 0, 0) = (0, 0, 0) := by decide
    rw [List.map_nil, List.map_nil, List.tribState_nil, hL0, hzero]
    exact hbox0
  | append_singleton p ab ih =>
    rcases ab with ⟨bw, bz⟩
    obtain ⟨j, hj, hjbox⟩ := ih fun q hq ↦ hbound q (hq.trans (List.prefix_append p [(bw, bz)]))
    have hpb := hbound (p ++ [(bw, bz)]) List.prefix_rfl
    have hds_eq :
        List.tribStep box[j] bz - (if bw then e₁ else 0) =
          List.tribState ((p ++ [(bw, bz)]).map Prod.snd) -
            L (List.tribState ((p ++ [(bw, bz)]).map Prod.fst)) := by
      rw [hjbox, List.map_append, List.map_append, List.map_singleton, List.map_singleton, hstep]
    cases hfind : findBoxIdx box (List.tribStep box[j] bz - if bw then e₁ else 0) with
    | none =>
      have hnot := findBoxIdx_eq_none hfind
      have hgt : (Bscaled : ℝ) / 10000 <
          |pisotDot (List.tribStep box[j] bz - if bw then e₁ else 0)| :=
        abs_pisotDot_gt_of_checkBoxClosure hclose (List.getElem_mem j.isLt) bw bz hnot
      rw [hds_eq] at hgt
      linarith
    | some i =>
      refine ⟨i, ?_, ?_⟩
      · rw [DFA.eval_append_singleton, hj]
        simpa [diffBoxDFA] using hfind
      · rw [findBoxIdx_eq_some hfind, hds_eq]

/-! ### 2. `no111DFA` and `tzMod3DFA` components -/

/-- The 4-state DFA over `Bool` recognizing `List.No111`, reusing the transition structure of
`List.tribWordDFAO`. -/
def no111DFA : DFA Bool (Fin 4) where
  step := List.tribWordDFAO.step
  start := List.tribWordDFAO.start
  accept := {0, 1, 2}

/-- Definitional expansion of `no111DFA`. -/
theorem no111DFA_def :
    no111DFA =
      { step := List.tribWordDFAO.step
        start := List.tribWordDFAO.start
        accept := {0, 1, 2} } := rfl

private lemma eval_no111DFA_eq (w : List Bool) :
    no111DFA.eval w = List.tribWordDFAO.eval w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [DFA.eval_nil, TauCeti.DFAO.eval_nil]
    rfl
  | append_singleton w b ih =>
    rw [DFA.eval_append_singleton, TauCeti.DFAO.eval_append_singleton, ih]
    rfl

private lemma tribWordDFAO_eval_of_no111_aux {w : List Bool} (hw : w.No111) :
    (List.tribWordDFAO.eval w).val = w.trailingOnes ∧ List.tribWordDFAO.eval w ≠ 3 := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [TauCeti.DFAO.eval_nil, List.tribWordDFAO_start, List.trailingOnes_nil]
    decide
  | append_singleton u b ih =>
    have hu : u.No111 := hw.of_prefix (List.prefix_append u [b])
    obtain ⟨ihv, ih3⟩ := ih hu
    rw [TauCeti.DFAO.eval_append_singleton]
    rcases hq : List.tribWordDFAO.eval u with ⟨q, hq_lt⟩
    have hq3 : q ≠ 3 := fun h ↦ ih3 (by rw [hq]; exact Fin.ext h)
    cases b with
    | false =>
      rw [List.trailingOnes_append_false]
      have h0 : List.tribWordDFAO.step ⟨q, hq_lt⟩ false = 0 := by
        interval_cases q <;> first | rfl | exact absurd rfl hq3
      rw [h0]
      exact ⟨rfl, by decide⟩
    | true =>
      rw [List.trailingOnes_append_true]
      have hlt2 : u.trailingOnes < 2 := by
        have hle2 : u.trailingOnes ≤ 2 := hu.trailingOnes_le_two
        by_contra! hge
        have heq2 : u.trailingOnes = 2 := by omega
        rw [List.trailingOnes_def] at heq2
        rcases hr : u.reverse with _ | ⟨b₁, _ | ⟨b₂, rest⟩⟩
        · simp [hr] at heq2
        · cases b₁ <;> simp [hr] at heq2
        · cases b₁ <;> cases b₂ <;> simp [hr] at heq2
          have hrev_eq : (u ++ [true]).reverse = true :: true :: true :: rest := by
            rw [List.reverse_append, hr]; rfl
          exact (List.no111_cons_true_true_true rest)
            (hrev_eq ▸ (List.no111_reverse_iff _).2 hw)
      have hq2 : q < 2 := by rw [hq] at ihv; dsimp only at ihv; omega
      rw [hq] at ihv
      dsimp only at ihv
      interval_cases q
      · have hs : List.tribWordDFAO.step ⟨0, hq_lt⟩ true = 1 := rfl
        exact ⟨by rw [hs, ← ihv]; rfl, by rw [hs]; decide⟩
      · have hs : List.tribWordDFAO.step ⟨1, hq_lt⟩ true = 2 := rfl
        exact ⟨by rw [hs, ← ihv]; rfl, by rw [hs]; decide⟩

private lemma tribWordDFAO_evalFrom_111 (q : Fin 4) :
    List.tribWordDFAO.evalFrom q [true, true, true] = 3 := by
  fin_cases q <;> simp [TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_nil]

private lemma tribWordDFAO_evalFrom_three (v : List Bool) :
    List.tribWordDFAO.evalFrom 3 v = 3 := by
  induction v with
  | nil => simp [TauCeti.DFAO.evalFrom_nil]
  | cons b v ih =>
    rw [TauCeti.DFAO.evalFrom_cons, List.tribWordDFAO_step_three, ih]

/-- Exact language characterization: `w ∈ no111DFA.accepts ↔ w.No111`. -/
@[simp]
theorem mem_accepts_no111DFA_iff (w : List Bool) : w ∈ no111DFA.accepts ↔ w.No111 := by
  rw [DFA.mem_accepts, eval_no111DFA_eq]
  change List.tribWordDFAO.eval w ∈ ({0, 1, 2} : Set (Fin 4)) ↔ w.No111
  have hmem : ∀ q : Fin 4, q ∈ ({0, 1, 2} : Set (Fin 4)) ↔ q ≠ 3 := by
    intro q; fin_cases q <;> decide
  rw [hmem]
  constructor
  · intro hne
    by_contra hnot
    rw [List.no111_iff] at hnot
    have ⟨u, v, huv⟩ := not_not.mp hnot
    have he3 : List.tribWordDFAO.eval w = 3 := by
      rw [← huv, TauCeti.DFAO.eval_append, TauCeti.DFAO.eval_append, tribWordDFAO_evalFrom_111,
        tribWordDFAO_evalFrom_three]
    exact hne he3
  · intro hw
    exact (tribWordDFAO_eval_of_no111_aux hw).2

/-- 6-state DFA over `Bool` tracking whether a `true` bit has been seen and the trailing-zero
count modulo `3`. -/
def tzMod3DFA : DFA Bool (Bool × Fin 3) where
  step q b := if b then (true, 0) else (q.1, if q.1 then q.2 + 1 else 0)
  start := (false, 0)
  accept := Set.univ

/-- Definitional expansion of `tzMod3DFA`. -/
theorem tzMod3DFA_def :
    tzMod3DFA =
      { step := fun q b ↦ if b then (true, 0) else (q.1, if q.1 then q.2 + 1 else 0)
        start := (false, 0)
        accept := Set.univ } := rfl

private lemma eval_tzMod3DFA_spec (w : List Bool) :
    ((tzMod3DFA.eval w).1 = true ↔ true ∈ w) ∧
      (true ∈ w → (tzMod3DFA.eval w).2.val = w.trailingZeros % 3) := by
  induction w using List.reverseRecOn with
  | nil => simp [tzMod3DFA]
  | append_singleton u b ih =>
    rcases ih with ⟨ih1, ih2⟩
    rw [DFA.eval_append_singleton]
    cases b with
    | true =>
      simp [tzMod3DFA, List.trailingZeros_append_true]
    | false =>
      have hstep : tzMod3DFA.step (tzMod3DFA.eval u) false =
          ((tzMod3DFA.eval u).1, if (tzMod3DFA.eval u).1 then (tzMod3DFA.eval u).2 + 1 else 0) :=
        rfl
      rw [hstep]
      have hmem : true ∈ u ++ [false] ↔ true ∈ u := by simp
      constructor
      · exact ih1.trans hmem.symm
      · intro htu
        have htu' : true ∈ u := hmem.mp htu
        have h1 : (tzMod3DFA.eval u).1 = true := ih1.mpr htu'
        have h2 : (tzMod3DFA.eval u).2.val = u.trailingZeros % 3 := ih2 htu'
        simp only [h1, ↓reduceIte, Fin.val_add, Fin.val_one, h2, List.trailingZeros_append_false]
        omega

private lemma tribVal_pos_iff_mem_true {w : List Bool} : 0 < w.tribVal ↔ true ∈ w := by
  induction w with
  | nil => simp [List.tribVal_nil]
  | cons b u ih =>
    cases b
    · simpa [List.tribVal_false_cons] using ih
    · simp only [List.tribVal_true_cons, List.mem_cons, true_or, iff_true]
      have hpos : 0 < Nat.trib (u.length + 2) := Nat.trib_pos (by omega)
      omega

private lemma leadingZeros_append_of_mem_true {u v : List Bool} (hu : true ∈ u) :
    (u ++ v).leadingZeros = u.leadingZeros := by
  induction u with
  | nil => simp at hu
  | cons b u ih =>
    cases b
    · rcases List.mem_cons.mp hu with h | hu'
      · contradiction
      · simp only [List.cons_append, List.leadingZeros_cons_false, ih hu']
    · simp [List.leadingZeros_cons_true]

private lemma eq_replicate_leadingZeros_append_tribRep {w : List Bool} (hw : w.No111)
    (ht : true ∈ w) :
    w = List.replicate w.leadingZeros false ++ w.tribVal.tribRep := by
  induction w with
  | nil => simp at ht
  | cons b u ih =>
    cases b
    · rcases List.mem_cons.mp ht with h | ht'
      · contradiction
      · have hsub := ih hw.of_cons ht'
        rw [List.leadingZeros_cons_false, List.replicate_succ, List.cons_append,
          List.tribVal_false_cons]
        exact congrArg (false :: ·) hsub
    · rw [List.leadingZeros_cons_true, List.replicate_zero, List.nil_append,
        Nat.tribRep_tribVal ((List.isTribRep_cons_true_iff u).2 hw)]

private lemma eval_tzMod3DFA_of_no111 {w : List Bool} (hw : w.No111) :
    ((tzMod3DFA.eval w).1 = true ↔ 0 < w.tribVal) ∧
      (0 < w.tribVal → (tzMod3DFA.eval w).2.val = (List.tribWord (w.tribVal - 1)).val) := by
  rcases eval_tzMod3DFA_spec w with ⟨h1, h2⟩
  refine ⟨h1.trans tribVal_pos_iff_mem_true.symm, fun hpos ↦ ?_⟩
  have hmem : true ∈ w := tribVal_pos_iff_mem_true.mp hpos
  have heq : w = List.replicate w.leadingZeros false ++ w.tribVal.tribRep :=
    eq_replicate_leadingZeros_append_tribRep hw hmem
  have htz : w.trailingZeros = w.tribVal.tribRep.trailingZeros := by
    conv_lhs => rw [heq]
    rw [List.trailingZeros_def, List.reverse_append, List.reverse_replicate]
    have htrev : true ∈ w.tribVal.tribRep.reverse := by
      rw [List.mem_reverse]
      exact tribVal_pos_iff_mem_true.mp (by simpa [Nat.tribVal_tribRep] using hpos)
    rw [leadingZeros_append_of_mem_true htrev, ← List.trailingZeros_def]
  rw [h2 hmem, htz, Nat.trailingZeros_tribRep_mod_three hpos, ← List.tribWord_val_eq_trailingOnes]

/-! ### 3. Explicit finite discrepancy boxes and synchronized DFAs for `D`, `E`, `F`, `X`, `Y` -/

/-- 13-state companion-discrepancy box for `opD`. -/
def boxD : List (ℤ × ℤ × ℤ) :=
  [(0, 0, 0), (0, 1, 0), (0, 0, -1), (0, 1, -1), (1, 0, -1), (0, -1, 0), (1, -1, 0),
   (1, -1, -1), (-1, 1, 0), (-1, 1, -1), (0, 0, 1), (0, 0, -2), (0, 2, -1)]

/-- 21-state companion-discrepancy box for `opE`. -/
def boxE : List (ℤ × ℤ × ℤ) :=
  [(0, 0, 0), (0, 1, 0), (-1, 1, 1), (-1, 2, 1), (0, 0, -1), (0, 1, -1), (-1, 1, 0),
   (-1, 2, 0), (1, 0, -1), (0, -1, 0), (-1, 0, 1), (1, -1, 0), (0, 0, 1), (1, -1, -1),
   (-2, 2, 1), (-1, 1, -1), (-1, 2, 2), (-1, 1, 2), (0, 0, -2), (0, 2, -1), (-1, 3, 0)]

/-- 34-state companion-discrepancy box for `opF`. -/
def boxF : List (ℤ × ℤ × ℤ) :=
  [(0, 0, 0), (0, 1, 0), (1, -2, 0), (1, -1, 0), (-1, 1, 1), (-1, 2, 1), (0, -1, 1),
   (0, 0, 1), (1, -1, 1), (0, 0, -1), (0, 1, -1), (1, -2, -1), (1, -1, -1), (1, 0, -1),
   (2, -2, -1), (-1, 1, 0), (-1, 2, 0), (0, -1, 0), (1, -3, 0), (2, -3, 0), (-1, 0, 1),
   (0, -2, 1), (1, -2, 1), (2, -3, -1), (-2, 2, 1), (-1, 2, 2), (0, 0, 2), (-1, 1, -1),
   (-1, 1, 2), (0, -1, 2), (0, 0, -2), (1, -2, -2), (0, 2, -1), (-1, 3, 0)]

/-- 19-state companion-discrepancy box for `opX` (`|P(ds)| ≤ 35 / 10`). -/
def boxX : List (ℤ × ℤ × ℤ) :=
  [(0, 0, 0), (0, 1, 0), (0, -1, -1), (0, 0, -1), (1, 0, 0), (1, -1, -1), (1, 0, -1),
   (-1, 0, 0), (0, -1, 0), (0, 0, 1), (0, 1, 1), (1, -1, 0), (-1, 1, 0), (0, 1, -1),
   (1, -2, -1), (-1, 0, 1), (-1, 1, 1), (-1, 1, -1), (0, 0, -2)]

/-- 26-state companion-discrepancy box for `opY` (`|P(ds)| ≤ 63 / 10`). -/
def boxY : List (ℤ × ℤ × ℤ) :=
  [(0, 0, 0), (0, 1, 0), (-1, -1, 0), (-1, 0, 0), (1, 0, 0), (1, 1, 0), (0, -1, 0),
   (-1, -1, -1), (-1, 0, -1), (1, 1, 1), (0, 0, 1), (0, 1, 1), (1, 0, 1), (-1, 1, 0),
   (0, 2, 0), (0, 2, 1), (0, -1, -1), (0, 0, -1), (1, -1, 0), (-1, 0, 1), (-1, 1, 1),
   (-1, 1, -1), (0, 1, -1), (0, -2, -1), (0, -2, 0), (-2, 1, 0)]

private lemma boxD_closure : checkBoxClosure boxD (0, 0, 1) 27000 = true := by decide
private lemma boxE_closure : checkBoxClosure boxE (1, -1, -1) 27000 = true := by decide
private lemma boxF_closure : checkBoxClosure boxF (-1, 2, 0) 27000 = true := by decide
private lemma boxX_closure : checkBoxClosure boxX (0, 1, 1) 35000 = true := by decide
private lemma boxY_closure : checkBoxClosure boxY (1, 1, 0) 63000 = true := by decide

/-- Generic product DFA checking `No111` on both inputs and companion discrepancy in `box`
ending at a state with `tribValDot = 0`. -/
def syncCountDFA (box : List (ℤ × ℤ × ℤ)) (hne : 0 < box.length)
    (e₁ : ℤ × ℤ × ℤ) : DFA (Bool × Bool) (Fin 4 × Fin 4 × Option (Fin box.length)) where
  step q ab :=
    (no111DFA.step q.1 ab.1, no111DFA.step q.2.1 ab.2,
      (diffBoxDFA box hne e₁ ∅).step q.2.2 ab)
  start := (no111DFA.start, no111DFA.start, (diffBoxDFA box hne e₁ ∅).start)
  accept :=
    { q | q.1 ∈ no111DFA.accept ∧ q.2.1 ∈ no111DFA.accept ∧
      ∃ i : Fin box.length, q.2.2 = some i ∧ tribValDot box[i] = 0 }

/-- Generic product DFA checking `No111` on both inputs, companion discrepancy in `box`, and
`tzMod3DFA` output parity on the first input against `target`. -/
def syncWordMod3DFA (box : List (ℤ × ℤ × ℤ)) (hne : 0 < box.length)
    (e₁ : ℤ × ℤ × ℤ) (target : Bool → Fin 3 → ℤ) :
    DFA (Bool × Bool) (Fin 4 × Fin 4 × Option (Fin box.length) × (Bool × Fin 3)) where
  step q ab :=
    (no111DFA.step q.1 ab.1, no111DFA.step q.2.1 ab.2,
      (diffBoxDFA box hne e₁ ∅).step q.2.2.1 ab, tzMod3DFA.step q.2.2.2 ab.1)
  start :=
    (no111DFA.start, no111DFA.start, (diffBoxDFA box hne e₁ ∅).start, tzMod3DFA.start)
  accept :=
    { q | q.1 ∈ no111DFA.accept ∧ q.2.1 ∈ no111DFA.accept ∧
      ∃ i : Fin box.length, q.2.2.1 = some i ∧
        tribValDot box[i] = target q.2.2.2.1 q.2.2.2.2 }

private lemma eval_syncCountDFA (box : List (ℤ × ℤ × ℤ)) (hne : 0 < box.length)
    (e₁ : ℤ × ℤ × ℤ) (p : List (Bool × Bool)) :
    (syncCountDFA box hne e₁).eval p =
      (no111DFA.eval (p.map Prod.fst), no111DFA.eval (p.map Prod.snd),
        (diffBoxDFA box hne e₁ ∅).eval p) := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p ab ih =>
    simp only [DFA.eval_append_singleton, ih, List.map_append, List.map_singleton]
    rfl

private lemma eval_syncWordMod3DFA (box : List (ℤ × ℤ × ℤ)) (hne : 0 < box.length)
    (e₁ : ℤ × ℤ × ℤ) (target : Bool → Fin 3 → ℤ) (p : List (Bool × Bool)) :
    (syncWordMod3DFA box hne e₁ target).eval p =
      (no111DFA.eval (p.map Prod.fst), no111DFA.eval (p.map Prod.snd),
        (diffBoxDFA box hne e₁ ∅).eval p, tzMod3DFA.eval (p.map Prod.fst)) := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p ab ih =>
    simp only [DFA.eval_append_singleton, ih, List.map_append, List.map_singleton]
    rfl

/-- Tribonacci-synchronized DFA for `List.tribZeroCount` (`D`). -/
def syncDFAD : DFA (Bool × Bool) (Fin 4 × Fin 4 × Option (Fin boxD.length)) :=
  syncCountDFA boxD (by decide) (0, 0, 1)

/-- Tribonacci-synchronized DFA for `List.tribOneCount` (`E`). -/
def syncDFAE : DFA (Bool × Bool) (Fin 4 × Fin 4 × Option (Fin boxE.length)) :=
  syncCountDFA boxE (by decide) (1, -1, -1)

/-- Tribonacci-synchronized DFA for `List.tribTwoCount` (`F`). -/
def syncDFAF : DFA (Bool × Bool) (Fin 4 × Fin 4 × Option (Fin boxF.length)) :=
  syncCountDFA boxF (by decide) (-1, 2, 0)

/-- Tribonacci-synchronized DFA (`xaut`) for `gameX` (`X`). -/
def xautDFA :
    DFA (Bool × Bool) (Fin 4 × Fin 4 × Option (Fin boxX.length) × (Bool × Fin 3)) :=
  syncWordMod3DFA boxX (by decide) (0, 1, 1) fun h1 tz ↦ if h1 && tz == 0 then -1 else 0

/-- Tribonacci-synchronized DFA (`yaut`) for `gameY` (`Y`). -/
def yautDFA :
    DFA (Bool × Bool) (Fin 4 × Fin 4 × Option (Fin boxY.length) × (Bool × Fin 3)) :=
  syncWordMod3DFA boxY (by decide) (1, 1, 0) fun h1 tz ↦
    if h1 && (tz == 0 || tz == 1) then -1 else 0

private lemma mem_accepts_syncCountDFA_aux
    {box : List (ℤ × ℤ × ℤ)} {hne : 0 < box.length} (hbox0 : box[0]'hne = (0, 0, 0))
    {L : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ} {e₁ : ℤ × ℤ × ℤ}
    (hL0 : L (0, 0, 0) = (0, 0, 0))
    (hstep : ∀ w z bw bz,
      List.tribState (z ++ [bz]) - L (List.tribState (w ++ [bw])) =
        List.tribStep (List.tribState z - L (List.tribState w)) bz - if bw then e₁ else 0)
    (hclose : checkBoxClosure box e₁ 27000 = true)
    (hesc : ∀ {w z u v : List Bool}, (w ++ u).No111 → (z ++ v).No111 → u.length = v.length →
      tribValDot (List.tribState (z ++ v) - L (List.tribState (w ++ u))) = 0 →
      |pisotDot (List.tribState z - L (List.tribState w))| ≤ (27000 : ℝ) / 10000)
    {f : ℕ → ℕ}
    (hf : ∀ {w : List Bool}, w.No111 → (f w.tribVal : ℤ) = tribValDot (L (List.tribState w)))
    (p : List (Bool × Bool)) :
    p ∈ (syncCountDFA box hne e₁).accepts ↔
      (p.map Prod.fst).No111 ∧ (p.map Prod.snd).No111 ∧
        (p.map Prod.snd).tribVal = f (p.map Prod.fst).tribVal := by
  let w := p.map Prod.fst
  let z := p.map Prod.snd
  rw [DFA.mem_accepts, eval_syncCountDFA]
  change (no111DFA.eval w ∈ no111DFA.accept ∧ no111DFA.eval z ∈ no111DFA.accept ∧
      ∃ i : Fin box.length, (diffBoxDFA box hne e₁ ∅).eval p = some i ∧ tribValDot box[i] = 0) ↔
    w.No111 ∧ z.No111 ∧ z.tribVal = f w.tribVal
  have hw_acc : no111DFA.eval w ∈ no111DFA.accept ↔ w.No111 := mem_accepts_no111DFA_iff w
  have hz_acc : no111DFA.eval z ∈ no111DFA.accept ↔ z.No111 := mem_accepts_no111DFA_iff z
  rw [hw_acc, hz_acc]
  constructor
  · rintro ⟨hw, hz, i, heval, hi0⟩
    refine ⟨hw, hz, ?_⟩
    have hbox := diffBoxDFA_eval_sound box hne hbox0 L e₁ hL0 hstep ∅ p i heval
    have hN : (z.tribVal : ℤ) = (f w.tribVal : ℤ) := by
      rw [List.tribVal_eq_tribState, hf hw]
      change tribValDot (List.tribState z) = tribValDot (L (List.tribState w))
      have hsub := tribValDot_sub (List.tribState z) (L (List.tribState w))
      rw [← hbox, hi0] at hsub
      omega
    exact_mod_cast hN
  · rintro ⟨hw, hz, hval⟩
    refine ⟨hw, hz, ?_⟩
    have hNend : tribValDot (List.tribState z - L (List.tribState w)) = 0 := by
      rw [tribValDot_sub, ← hf hw]
      have hzint : tribValDot (List.tribState z) = (z.tribVal : ℤ) :=
        (List.tribVal_eq_tribState z).symm
      omega
    have hbound : ∀ q, q <+: p →
        |pisotDot (List.tribState (q.map Prod.snd) - L (List.tribState (q.map Prod.fst)))| ≤
          (27000 : ℝ) / 10000 := by
      intro q hq
      rcases hq with ⟨r, hqr⟩
      refine hesc (u := r.map Prod.fst) (v := r.map Prod.snd) ?_ ?_ (by simp) ?_
      · rw [← List.map_append, hqr]; exact hw
      · rw [← List.map_append, hqr]; exact hz
      · rw [← List.map_append, ← List.map_append, hqr]; exact hNend
    obtain ⟨i, heval, hbox⟩ :=
      diffBoxDFA_eval_complete box hne hbox0 L e₁ hL0 hstep hclose ∅ p hbound
    exact ⟨i, heval, by rw [hbox, hNend]⟩

/-- Exact accepted language of `syncDFAD`: aligned `No111` pairs `(w, z)` with
`z.tribVal = List.tribZeroCount w.tribVal`. -/
theorem mem_accepts_syncDFAD_iff (p : List (Bool × Bool)) :
    p ∈ syncDFAD.accepts ↔
      (p.map Prod.fst).No111 ∧ (p.map Prod.snd).No111 ∧
        (p.map Prod.snd).tribVal = List.tribZeroCount (p.map Prod.fst).tribVal :=
  mem_accepts_syncCountDFA_aux (box := boxD) (hne := by decide) rfl opD_zero
    (fun w z bw bz ↦ by simpa using diff_step_opD w z bw bz) boxD_closure
    (fun hwu hzv hlen hN ↦ by
      simpa [show (27000 : ℝ) / 10000 = (27 / 10 : ℝ) by norm_num] using
        abs_pisotDot_escape_D hwu hzv hlen hN)
    (fun hw ↦ by rw [tribValDot_opD, List.tribZeroCount_tribVal_of_no111 hw]) p

/-- Exact accepted language of `syncDFAE`: aligned `No111` pairs `(w, z)` with
`z.tribVal = List.tribOneCount w.tribVal`. -/
theorem mem_accepts_syncDFAE_iff (p : List (Bool × Bool)) :
    p ∈ syncDFAE.accepts ↔
      (p.map Prod.fst).No111 ∧ (p.map Prod.snd).No111 ∧
        (p.map Prod.snd).tribVal = List.tribOneCount (p.map Prod.fst).tribVal :=
  mem_accepts_syncCountDFA_aux (box := boxE) (hne := by decide) rfl opE_zero
    (fun w z bw bz ↦ by simpa using diff_step_opE w z bw bz) boxE_closure
    (fun hwu hzv hlen hN ↦ by
      simpa [show (27000 : ℝ) / 10000 = (27 / 10 : ℝ) by norm_num] using
        abs_pisotDot_escape_E hwu hzv hlen hN)
    (fun hw ↦ by rw [tribValDot_opE, List.tribOneCount_tribVal_of_no111 hw]) p

/-- Exact accepted language of `syncDFAF`: aligned `No111` pairs `(w, z)` with
`z.tribVal = List.tribTwoCount w.tribVal`. -/
theorem mem_accepts_syncDFAF_iff (p : List (Bool × Bool)) :
    p ∈ syncDFAF.accepts ↔
      (p.map Prod.fst).No111 ∧ (p.map Prod.snd).No111 ∧
        (p.map Prod.snd).tribVal = List.tribTwoCount (p.map Prod.fst).tribVal :=
  mem_accepts_syncCountDFA_aux (box := boxF) (hne := by decide) rfl opF_zero
    (fun w z bw bz ↦ by simpa using diff_step_opF w z bw bz) boxF_closure
    (fun hwu hzv hlen hN ↦ by
      simpa [show (27000 : ℝ) / 10000 = (27 / 10 : ℝ) by norm_num] using
        abs_pisotDot_escape_F hwu hzv hlen hN)
    (fun hw ↦ by rw [tribValDot_opF, List.tribTwoCount_tribVal_of_no111 hw]) p

private lemma mem_accepts_syncWordMod3DFA_aux
    {box : List (ℤ × ℤ × ℤ)} {hne : 0 < box.length} (hbox0 : box[0]'hne = (0, 0, 0))
    {L : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ} {e₁ : ℤ × ℤ × ℤ}
    (hL0 : L (0, 0, 0) = (0, 0, 0))
    (hstep : ∀ w z bw bz,
      List.tribState (z ++ [bz]) - L (List.tribState (w ++ [bw])) =
        List.tribStep (List.tribState z - L (List.tribState w)) bz - if bw then e₁ else 0)
    {Bscaled : ℤ} (hclose : checkBoxClosure box e₁ Bscaled = true)
    (hesc : ∀ {w z u v : List Bool}, (w ++ u).No111 → (z ++ v).No111 → u.length = v.length →
      (tribValDot (List.tribState (z ++ v) - L (List.tribState (w ++ u))) = -1 ∨
        tribValDot (List.tribState (z ++ v) - L (List.tribState (w ++ u))) = 0) →
      |pisotDot (List.tribState z - L (List.tribState w))| ≤ (Bscaled : ℝ) / 10000)
    {f : ℕ → ℕ} {target : Bool → Fin 3 → ℤ}
    (htarg_val : ∀ h1 tz, target h1 tz = -1 ∨ target h1 tz = 0)
    (htarg0 : ∀ tz, target false tz = 0)
    (hf0 : f 0 = 0)
    (hf_pos : ∀ {w : List Bool}, w.No111 → 0 < w.tribVal →
      (f w.tribVal : ℤ) =
        tribValDot (L (List.tribState w)) + target true (List.tribWord (w.tribVal - 1)))
    (p : List (Bool × Bool)) :
    p ∈ (syncWordMod3DFA box hne e₁ target).accepts ↔
      (p.map Prod.fst).No111 ∧ (p.map Prod.snd).No111 ∧
        (p.map Prod.snd).tribVal = f (p.map Prod.fst).tribVal := by
  let w := p.map Prod.fst
  let z := p.map Prod.snd
  rw [DFA.mem_accepts, eval_syncWordMod3DFA]
  change (no111DFA.eval w ∈ no111DFA.accept ∧ no111DFA.eval z ∈ no111DFA.accept ∧
      ∃ i : Fin box.length, (diffBoxDFA box hne e₁ ∅).eval p = some i ∧
        tribValDot box[i] = target (tzMod3DFA.eval w).1 (tzMod3DFA.eval w).2) ↔
    w.No111 ∧ z.No111 ∧ z.tribVal = f w.tribVal
  have hw_acc : no111DFA.eval w ∈ no111DFA.accept ↔ w.No111 := mem_accepts_no111DFA_iff w
  have hz_acc : no111DFA.eval z ∈ no111DFA.accept ↔ z.No111 := mem_accepts_no111DFA_iff z
  rw [hw_acc, hz_acc]
  have htarget_eq : ∀ hw : w.No111,
      (f w.tribVal : ℤ) =
        tribValDot (L (List.tribState w)) + target (tzMod3DFA.eval w).1 (tzMod3DFA.eval w).2 := by
    intro hw
    obtain ⟨ht1, ht2⟩ := eval_tzMod3DFA_of_no111 hw
    by_cases hpos : 0 < w.tribVal
    · have hb1 : (tzMod3DFA.eval w).1 = true := ht1.mpr hpos
      have hb2 : (tzMod3DFA.eval w).2 = List.tribWord (w.tribVal - 1) := Fin.ext (ht2 hpos)
      rw [hf_pos hw hpos, hb1, hb2]
    · have hw0 : w.tribVal = 0 := Nat.eq_zero_of_not_pos hpos
      have hb1 : (tzMod3DFA.eval w).1 = false := Bool.eq_false_iff.mpr fun h ↦ hpos (ht1.mp h)
      have hsw : List.tribState w = (0, 0, 0) := by
        rw [← List.tribState_tribRep_tribVal hw, hw0, Nat.tribRep_zero, List.tribState_nil]
      rw [hw0, hf0, hsw, hL0, tribValDot_zero, zero_add, hb1, htarg0]
      rfl
  constructor
  · rintro ⟨hw, hz, i, heval, hi⟩
    refine ⟨hw, hz, ?_⟩
    have hbox := diffBoxDFA_eval_sound box hne hbox0 L e₁ hL0 hstep ∅ p i heval
    have ht := htarget_eq hw
    have hsub := tribValDot_sub (List.tribState z) (L (List.tribState w))
    have hzint : tribValDot (List.tribState z) = (z.tribVal : ℤ) :=
      (List.tribVal_eq_tribState z).symm
    rw [← hbox, hi, hzint] at hsub
    have hN : (z.tribVal : ℤ) = (f w.tribVal : ℤ) := by omega
    exact_mod_cast hN
  · rintro ⟨hw, hz, hval⟩
    refine ⟨hw, hz, ?_⟩
    have ht := htarget_eq hw
    have hzint : tribValDot (List.tribState z) = (z.tribVal : ℤ) :=
      (List.tribVal_eq_tribState z).symm
    have hNend :
        tribValDot (List.tribState z - L (List.tribState w)) =
          target (tzMod3DFA.eval w).1 (tzMod3DFA.eval w).2 := by
      rw [tribValDot_sub, hzint, hval]
      omega
    have hNdisj :
        tribValDot (List.tribState z - L (List.tribState w)) = -1 ∨
          tribValDot (List.tribState z - L (List.tribState w)) = 0 := by
      rw [hNend]
      exact htarg_val _ _
    have hbound : ∀ q, q <+: p →
        |pisotDot (List.tribState (q.map Prod.snd) - L (List.tribState (q.map Prod.fst)))| ≤
          (Bscaled : ℝ) / 10000 := by
      intro q hq
      rcases hq with ⟨r, hqr⟩
      refine hesc (u := r.map Prod.fst) (v := r.map Prod.snd) ?_ ?_ (by simp) ?_
      · rw [← List.map_append, hqr]; exact hw
      · rw [← List.map_append, hqr]; exact hz
      · rw [← List.map_append, ← List.map_append, hqr]; exact hNdisj
    obtain ⟨i, heval, hbox⟩ :=
      diffBoxDFA_eval_complete box hne hbox0 L e₁ hL0 hstep hclose ∅ p hbound
    exact ⟨i, heval, by rw [hbox, hNend]⟩

private lemma gameX_pos_formula {w : List Bool} (hw : w.No111) (hpos : 0 < w.tribVal) :
    (gameX w.tribVal : ℤ) =
      tribValDot (opX (List.tribState w)) +
        if true && List.tribWord (w.tribVal - 1) == 0 then -1 else 0 := by
  have h1 : 1 ≤ w.tribVal := hpos
  rw [theorem9_formula h1, tribValDot_opX]
  have hval : (w.tribVal : ℤ) = tribValDot (List.tribState w) := List.tribVal_eq_tribState w
  have hD : (List.tribZeroCount w.tribVal : ℤ) =
      (List.tribState w).1 + (List.tribState w).2.1 :=
    List.tribZeroCount_tribVal_of_no111 hw
  have hsucc : List.tribZeroCount w.tribVal =
      List.tribZeroCount (w.tribVal - 1) + if List.tribWord (w.tribVal - 1) = 0 then 1 else 0 := by
    conv_lhs => rw [show w.tribVal = (w.tribVal - 1) + 1 by omega]
    exact List.tribZeroCount_succ (w.tribVal - 1)
  rcases eq_or_ne (List.tribWord (w.tribVal - 1)) 0 with h0 | hne0
  · simp only [h0, ↓reduceIte] at hsucc
    simp only [h0, beq_self_eq_true, Bool.true_and, ↓reduceIte]
    omega
  · simp only [hne0, ↓reduceIte, add_zero] at hsucc
    have hbeq : (List.tribWord (w.tribVal - 1) == 0) = false := beq_false_of_ne hne0
    simp only [hbeq, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    omega

private lemma gameY_pos_formula {w : List Bool} (hw : w.No111) (hpos : 0 < w.tribVal) :
    (gameY w.tribVal : ℤ) =
      tribValDot (opY (List.tribState w)) +
        if true && (List.tribWord (w.tribVal - 1) == 0 || List.tribWord (w.tribVal - 1) == 1)
        then -1 else 0 := by
  have h1 : 1 ≤ w.tribVal := hpos
  rw [theorem8_formula h1, List.tribZeroPos_eq_tribShift,
    ite_eq_right_iff.mpr (fun h ↦ by omega), tribValDot_opY]
  have hval : (w.tribVal : ℤ) = tribValDot (List.tribState w) := List.tribVal_eq_tribState w
  have hsh : (Nat.tribShift w.tribVal : ℤ) =
      4 * (List.tribState w).1 + 2 * (List.tribState w).2.1 + (List.tribState w).2.2 := by
    rw [Nat.tribShift_eq_tribState, List.tribState_tribRep_tribVal hw]
  have hsh_add1 : Nat.tribShift w.tribVal =
      w.tribVal + List.tribZeroCount w.tribVal + List.tribOneCount w.tribVal :=
    List.tribShift_eq_add_tribZeroCount_tribOneCount w.tribVal
  have hsh_add0 : Nat.tribShift (w.tribVal - 1) + 1 =
      w.tribVal + List.tribZeroCount (w.tribVal - 1) + List.tribOneCount (w.tribVal - 1) := by
    rw [List.tribShift_eq_add_tribZeroCount_tribOneCount]
    omega
  have hDsucc : List.tribZeroCount w.tribVal =
      List.tribZeroCount (w.tribVal - 1) + if List.tribWord (w.tribVal - 1) = 0 then 1 else 0 := by
    conv_lhs => rw [show w.tribVal = (w.tribVal - 1) + 1 by omega]
    exact List.tribZeroCount_succ (w.tribVal - 1)
  have hEsucc : List.tribOneCount w.tribVal =
      List.tribOneCount (w.tribVal - 1) + if List.tribWord (w.tribVal - 1) = 1 then 1 else 0 := by
    conv_lhs => rw [show w.tribVal = (w.tribVal - 1) + 1 by omega]
    exact List.tribOneCount_succ (w.tribVal - 1)
  rcases hword : List.tribWord (w.tribVal - 1) with ⟨v, hv⟩
  interval_cases v
  · have h0 : List.tribWord (w.tribVal - 1) = 0 := Fin.ext (by simp [hword])
    have h1n : List.tribWord (w.tribVal - 1) ≠ 1 := by rw [h0]; decide
    simp only [h0, ↓reduceIte] at hDsucc
    simp only [h1n, ↓reduceIte, add_zero] at hEsucc
    have hcond :
        (true && ((⟨0, hv⟩ : Fin 3) == 0 || (⟨0, hv⟩ : Fin 3) == 1)) = true := rfl
    simp only [hcond, ↓reduceIte]
    omega
  · have h1e : List.tribWord (w.tribVal - 1) = 1 := Fin.ext (by simp [hword])
    have h0n : List.tribWord (w.tribVal - 1) ≠ 0 := by rw [h1e]; decide
    simp only [h0n, ↓reduceIte, add_zero] at hDsucc
    simp only [h1e, ↓reduceIte] at hEsucc
    have hcond :
        (true && ((⟨1, hv⟩ : Fin 3) == 0 || (⟨1, hv⟩ : Fin 3) == 1)) = true := rfl
    simp only [hcond, ↓reduceIte]
    omega
  · have h2e : List.tribWord (w.tribVal - 1) = 2 := Fin.ext (by simp [hword])
    have h0n : List.tribWord (w.tribVal - 1) ≠ 0 := by rw [h2e]; decide
    have h1n : List.tribWord (w.tribVal - 1) ≠ 1 := by rw [h2e]; decide
    simp only [h0n, ↓reduceIte, add_zero] at hDsucc
    simp only [h1n, ↓reduceIte, add_zero] at hEsucc
    have hcond :
        (true && ((⟨2, hv⟩ : Fin 3) == 0 || (⟨2, hv⟩ : Fin 3) == 1)) = false := rfl
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    omega

/-- Exact accepted language of `xautDFA`: aligned `No111` pairs `(w, z)` with
`z.tribVal = gameX w.tribVal`. -/
theorem mem_accepts_xautDFA_iff (p : List (Bool × Bool)) :
    p ∈ xautDFA.accepts ↔
      (p.map Prod.fst).No111 ∧ (p.map Prod.snd).No111 ∧
        (p.map Prod.snd).tribVal = gameX (p.map Prod.fst).tribVal :=
  mem_accepts_syncWordMod3DFA_aux (box := boxX) (hne := by decide) rfl opX_zero
    (fun w z bw bz ↦ by simpa using diff_step_opX w z bw bz) boxX_closure
    (fun hwu hzv hlen hN ↦ by
      simpa [show (35000 : ℝ) / 10000 = (35 / 10 : ℝ) by norm_num] using
        abs_pisotDot_escape_X hwu hzv hlen hN)
    (fun h1 tz ↦ by cases h1 <;> fin_cases tz <;> decide)
    (fun tz ↦ rfl) gameX_zero (fun hw hpos ↦ gameX_pos_formula hw hpos) p

/-- Exact accepted language of `yautDFA`: aligned `No111` pairs `(w, z)` with
`z.tribVal = gameY w.tribVal`. -/
theorem mem_accepts_yautDFA_iff (p : List (Bool × Bool)) :
    p ∈ yautDFA.accepts ↔
      (p.map Prod.fst).No111 ∧ (p.map Prod.snd).No111 ∧
        (p.map Prod.snd).tribVal = gameY (p.map Prod.fst).tribVal :=
  mem_accepts_syncWordMod3DFA_aux (box := boxY) (hne := by decide) rfl opY_zero
    (fun w z bw bz ↦ by simpa using diff_step_opY w z bw bz) boxY_closure
    (fun hwu hzv hlen hN ↦ by
      simpa [show (63000 : ℝ) / 10000 = (63 / 10 : ℝ) by norm_num] using
        abs_pisotDot_escape_Y hwu hzv hlen hN)
    (fun h1 tz ↦ by cases h1 <;> fin_cases tz <;> decide)
    (fun tz ↦ rfl) gameY_zero (fun hw hpos ↦ gameY_pos_formula hw hpos) p

/-! ### 4. Section 2 & Section 3 synchronization theorems and `Walnut` checks -/

private lemma tribPadPair_accepts_iff {σ : Type*} {M : DFA (Bool × Bool) σ} {f : ℕ → ℕ}
    (hM : ∀ p : List (Bool × Bool), p ∈ M.accepts ↔
      (p.map Prod.fst).No111 ∧ (p.map Prod.snd).No111 ∧
        (p.map Prod.snd).tribVal = f (p.map Prod.fst).tribVal)
    (n x : ℕ) : tribPadPair n x ∈ M.accepts ↔ x = f n := by
  have ⟨hw, hz, hvn, hvx⟩ := tribPadPair_spec n x
  rw [hM, hvn, hvx]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hw, hz, h⟩⟩

/-- Section 2: `List.tribZeroCount` (`D`) is Tribonacci-synchronized. -/
theorem isTribSynchronized_tribZeroCount : IsTribSynchronized List.tribZeroCount :=
  isTribSynchronized_of_dfa syncDFAD (tribPadPair_accepts_iff mem_accepts_syncDFAD_iff)

/-- Section 2: `List.tribOneCount` (`E`) is Tribonacci-synchronized. -/
theorem isTribSynchronized_tribOneCount : IsTribSynchronized List.tribOneCount :=
  isTribSynchronized_of_dfa syncDFAE (tribPadPair_accepts_iff mem_accepts_syncDFAE_iff)

/-- Section 2: `List.tribTwoCount` (`F`) is Tribonacci-synchronized. -/
theorem isTribSynchronized_tribTwoCount : IsTribSynchronized List.tribTwoCount :=
  isTribSynchronized_of_dfa syncDFAF (tribPadPair_accepts_iff mem_accepts_syncDFAF_iff)

/-- Section 3: `gameX` (`X`) is Tribonacci-synchronized, witnessed by `xautDFA`. -/
theorem isTribSynchronized_gameX : IsTribSynchronized gameX :=
  isTribSynchronized_of_dfa xautDFA (tribPadPair_accepts_iff mem_accepts_xautDFA_iff)

/-- Section 3: `gameY` (`Y`) is Tribonacci-synchronized, witnessed by `yautDFA`. -/
theorem isTribSynchronized_gameY : IsTribSynchronized gameY :=
  isTribSynchronized_of_dfa yautDFA (tribPadPair_accepts_iff mem_accepts_yautDFA_iff)

/-- Section 3.2 `Walnut` `check1` for `xautDFA` and `yautDFA`. -/
theorem xautDFA_yautDFA_check1 (n x y : ℕ) (hn : 1 ≤ n)
    (hx : tribPadPair n x ∈ xautDFA.accepts) (hy : tribPadPair n y ∈ yautDFA.accepts) :
    IsGood gameX gameY n x y := by
  rw [tribPadPair_accepts_iff mem_accepts_xautDFA_iff] at hx
  rw [tribPadPair_accepts_iff mem_accepts_yautDFA_iff] at hy
  subst hx; subst hy
  exact game_check1 hn

/-- Section 3.2 `Walnut` `check2` for `xautDFA`. -/
theorem xautDFA_yautDFA_check2 (n x y : ℕ) (hn : 1 ≤ n) (hg : IsGood gameX gameY n x y) :
    ∃ z : ℕ, tribPadPair n z ∈ xautDFA.accepts ∧ z ≤ x :=
  ⟨gameX n, (tribPadPair_accepts_iff mem_accepts_xautDFA_iff n (gameX n)).mpr rfl,
    game_check2 hn hg⟩

/-- Section 3.2 `Walnut` `check3` for `xautDFA` and `yautDFA`. -/
theorem xautDFA_yautDFA_check3 (n x y : ℕ) (hn : 1 ≤ n)
    (hx : tribPadPair n x ∈ xautDFA.accepts) (hg : IsGood gameX gameY n x y) :
    ∃ z : ℕ, tribPadPair n z ∈ yautDFA.accepts ∧ z ≤ y := by
  rw [tribPadPair_accepts_iff mem_accepts_xautDFA_iff] at hx
  subst hx
  exact ⟨gameY n, (tribPadPair_accepts_iff mem_accepts_yautDFA_iff n (gameY n)).mpr rfl,
    game_check3 hn hg⟩

/-! ### 5. Finite-box discrepancy classification for `opX` (Fokkink / Cassaigne bridge) -/

private lemma boxX_valZero_cases :
    ∀ i : Fin boxX.length, tribValDot boxX[i] = 0 →
      i = ⟨0, by decide⟩ ∨ i = ⟨5, by decide⟩ ∨ i = ⟨13, by decide⟩ ∨ i = ⟨16, by decide⟩ := by
  decide

private lemma boxX_idx16_preds :
    (⟨0, by decide⟩ : Fin boxX.length) ≠ ⟨16, by decide⟩ ∧
      (∀ (j : Fin boxX.length) (bw bz : Bool),
        findBoxIdx boxX (List.tribStep boxX[j] bz - if bw then (0, 1, 1) else 0) =
            some ⟨16, by decide⟩ →
          j = ⟨14, by decide⟩ ∧ bz = true) ∧
      (⟨0, by decide⟩ : Fin boxX.length) ≠ ⟨14, by decide⟩ ∧
      (∀ (k : Fin boxX.length) (bw bz : Bool),
        findBoxIdx boxX (List.tribStep boxX[k] bz - if bw then (0, 1, 1) else 0) =
            some ⟨14, by decide⟩ →
          bz = false) := by
  decide

private lemma trailingOnes_replicate_false_append (k : ℕ) (r : List Bool) :
    (List.replicate k false ++ r).trailingOnes = r.trailingOnes := by
  rw [List.trailingOnes_def, List.trailingOnes_def, List.reverse_append, List.reverse_replicate]
  induction r.reverse with
  | nil => cases k <;> rfl
  | cons b u ih =>
    cases b <;> simp [List.leadingOnes_cons_false, List.leadingOnes_cons_true, ih]

private lemma exists_snoc {α : Type*} {xs : List α} (h : xs ≠ []) :
    ∃ ys a, xs = ys ++ [a] := by
  induction xs using List.reverseRecOn with
  | nil => contradiction
  | append_singleton ys a _ => exact ⟨ys, a, rfl⟩

/-- Key companion discrepancy bridge: for any `m : ℕ`, let `p = tribPadPair m (m + D(m))`,
`w = p.map Prod.fst`, `z = p.map Prod.snd`, and `ds = tribState z - opX (tribState w)`. Then either
`ds ∈ {(0, 0, 0), (1, -1, -1), (0, 1, -1)}` or `ds = (-1, 1, 1) ∧ List.tribWord (m + D(m)) = 1`.
-/
theorem tribState_sub_opX_cases (m : ℕ) :
    let p := tribPadPair m (m + List.tribZeroCount m)
    let w := p.map Prod.fst
    let z := p.map Prod.snd
    let ds := List.tribState z - opX (List.tribState w)
    (ds = (0, 0, 0) ∨ ds = (1, -1, -1) ∨ ds = (0, 1, -1)) ∨
      (ds = (-1, 1, 1) ∧ List.tribWord (m + List.tribZeroCount m) = 1) := by
  dsimp only
  let k := m + List.tribZeroCount m
  let p := tribPadPair m k
  let w := p.map Prod.fst
  let z := p.map Prod.snd
  have ⟨hw, hz, hvw, hvz⟩ := tribPadPair_spec m k
  have hNend : tribValDot (List.tribState z - opX (List.tribState w)) = 0 := by
    have hzw : (z.tribVal : ℤ) = tribValDot (List.tribState z) := List.tribVal_eq_tribState z
    have hww : (w.tribVal : ℤ) = tribValDot (List.tribState w) := List.tribVal_eq_tribState w
    rw [tribValDot_sub, tribValDot_opX, ← hzw, ← hww, ← List.tribZeroCount_tribVal_of_no111 hw,
      hvw, hvz]
    omega
  have hbound : ∀ q, q <+: p →
      |pisotDot (List.tribState (q.map Prod.snd) - opX (List.tribState (q.map Prod.fst)))| ≤
        (35000 : ℝ) / 10000 := by
    intro q hq
    rcases hq with ⟨r, hqr⟩
    have hwu : (q.map Prod.fst ++ r.map Prod.fst).No111 := by
      rw [← List.map_append, hqr]; exact hw
    have hzv : (q.map Prod.snd ++ r.map Prod.snd).No111 := by
      rw [← List.map_append, hqr]; exact hz
    have hNq : tribValDot (List.tribState (q.map Prod.snd ++ r.map Prod.snd) -
        opX (List.tribState (q.map Prod.fst ++ r.map Prod.fst))) = 0 := by
      rw [← List.map_append, ← List.map_append, hqr]; exact hNend
    have he := abs_pisotDot_escape_X hwu hzv (by simp) (Or.inr hNq)
    linarith
  obtain ⟨i, heval, hbox⟩ :=
    diffBoxDFA_eval_complete boxX (by decide) rfl opX (0, 1, 1) opX_zero
      (fun w' z' bw bz ↦ by simpa using diff_step_opX w' z' bw bz) boxX_closure ∅ p hbound
  have hiN : tribValDot boxX[i] = 0 := by rw [hbox, hNend]
  rcases boxX_valZero_cases i hiN with rfl | rfl | rfl | rfl
  · left; left; exact hbox.symm
  · left; right; left; exact hbox.symm
  · left; right; right; exact hbox.symm
  · right
    refine ⟨hbox.symm, ?_⟩
    obtain ⟨h0ne16, h16, h0ne14, h14⟩ := boxX_idx16_preds
    have hpne : p ≠ [] := by
      intro hnil
      rw [hnil, DFA.eval_nil] at heval
      exact h0ne16 (Option.some.inj heval)
    obtain ⟨p₁, ⟨bw₂, bz₂⟩, hp_eq⟩ := exists_snoc hpne
    rw [hp_eq, DFA.eval_append_singleton] at heval
    change (diffBoxDFA boxX (by decide) (0, 1, 1) ∅).step
      ((diffBoxDFA boxX (by decide) (0, 1, 1) ∅).eval p₁) (bw₂, bz₂) =
        some ⟨16, by decide⟩ at heval
    rcases hp1 : (diffBoxDFA boxX (by decide) (0, 1, 1) ∅).eval p₁ with _ | j
    · rw [hp1] at heval
      simp [diffBoxDFA] at heval
    · rw [hp1] at heval
      have heval' : findBoxIdx boxX (List.tribStep boxX[j] bz₂ - if bw₂ then (0, 1, 1) else 0) =
          some ⟨16, by decide⟩ := by
        simpa [diffBoxDFA] using heval
      obtain ⟨rfl, rfl⟩ := h16 j bw₂ bz₂ heval'
      have hp1ne : p₁ ≠ [] := by
        intro hnil
        rw [hnil, DFA.eval_nil] at hp1
        exact h0ne14 (Option.some.inj hp1)
      obtain ⟨p₀, ⟨bw₁, bz₁⟩, hp1_eq⟩ := exists_snoc hp1ne
      rw [hp1_eq, DFA.eval_append_singleton] at hp1
      change (diffBoxDFA boxX (by decide) (0, 1, 1) ∅).step
        ((diffBoxDFA boxX (by decide) (0, 1, 1) ∅).eval p₀) (bw₁, bz₁) =
          some ⟨14, by decide⟩ at hp1
      rcases hp0 : (diffBoxDFA boxX (by decide) (0, 1, 1) ∅).eval p₀ with _ | j₀
      · rw [hp0] at hp1
        simp [diffBoxDFA] at hp1
      · rw [hp0] at hp1
        have hp1' : findBoxIdx boxX (List.tribStep boxX[j₀] bz₁ - if bw₁ then (0, 1, 1) else 0) =
            some ⟨14, by decide⟩ := by
          simpa [diffBoxDFA] using hp1
        obtain rfl := h14 j₀ bw₁ bz₁ hp1'
        have hz_eq : z = (p₀.map Prod.snd ++ [false]) ++ [true] := by
          simp [z, hp_eq, hp1_eq]
        have hz_tr : z.trailingOnes = 1 := by
          rw [hz_eq, List.trailingOnes_append_true, List.trailingOnes_append_false]
        have hz_rep : z = List.replicate (max m.tribRep.length k.tribRep.length - k.tribRep.length)
            false ++ k.tribRep := by
          simp [z, p, map_snd_tribPadPair]
        have hk_tr : k.tribRep.trailingOnes = 1 := by
          rw [← hz_tr, hz_rep]
          exact (trailingOnes_replicate_false_append _ k.tribRep).symm
        apply Fin.ext
        rw [List.tribWord_val_eq_trailingOnes, hk_tr]
        rfl

end Papers.arxiv_2210_03996
