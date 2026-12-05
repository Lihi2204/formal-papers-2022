module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Hitarth, M. Praveen, "WEX: Formal
   Specifications for Windows in Stream Processing", arXiv:2209.04244,
   https://arxiv.org/abs/2209.04244. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04244.KSLA
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Skeleton Stream Processor (Algorithm 1, Lemma `lem:mainLoopInvariant`, Corollary 1)

This module formalizes Section 3.1 (`main.tex:763-918`) and the stock-trend application from
Section 4 (`main.tex:1016-1030`) of arXiv:2209.04244 (*WEX: Formal Specifications for Windows in
Stream Processing*).

## Main definitions

* `Papers.arxiv_2209_04244.Pane`: A contiguous stream pane with start index and optional end
  index (`none` while open, `some e` once closed).
* `Papers.arxiv_2209_04244.ProcessorState`: Runtime state of Algorithm 1 tracking `prefState`,
  `wsi` (`WindowStartIndices`), `panes` (`P`), `emitted` windows, and loop iteration counter.
* `Papers.arxiv_2209_04244.stepProcessor`, `Papers.arxiv_2209_04244.runProcessor`: Repaired
  execution semantics of Algorithm 1 (emitting completed windows before inserting `x + 1` and
  guarding prefix acceptance at `t ≥ 1`).
* `Papers.arxiv_2209_04244.literalStepProcessor`: Literal line order of Algorithm 1
  (`main.tex:807-861`), used to witness the boundary discrepancy when `PA.init ∈ PA.final` or
  `WA.init ∈ WA.final`.

## Main results

* `Papers.arxiv_2209_04244.literal_processor_counterexample`: Literal Algorithm 1 emits an
  invalid inverted pair `(x + 1, x)` when `WA.init ∈ WA.final` (and triggers at `t = 0` when
  `PA.init ∈ PA.final`).
* `Papers.arxiv_2209_04244.main_loop_invariant`: Lemma `lem:mainLoopInvariant`
  (`main.tex:888-910`) — exact characterization of `prefState` and `wsi` at every loop iteration.
* `Papers.arxiv_2209_04244.processor_correctness`: Corollary `cor:processorCorrectness`
  (`main.tex:912-917`) — exact characterization of emitted windows `(x + 1, y)`.
* `Papers.arxiv_2209_04244.wsiCard_le_panes_length`: General memory invariant `|WSI| ≤ |P|`.
* `Papers.arxiv_2209_04244.stock_trend_example`: Intended-domain witness from Section 4
  Example 3 (`main.tex:1016-1030`) over `(ℚ, <)`.
-/

public section

namespace Papers.arxiv_2209_04244

/-! ### Panes and Processor State -/

/-- A pane in the set `P` maintained by Algorithm 1 (`main.tex:799-846`): `endIdx = none` for
the currently open pane and `endIdx = some e` once closed at position `e`. -/
@[ext]
structure Pane where
  /-- First stream index covered by the pane. -/
  startIdx : ℕ
  /-- Last stream index covered by the pane, or `none` if currently open. -/
  endIdx : Option ℕ
  deriving DecidableEq

/-- State of the skeleton stream processor (Algorithm 1, `main.tex:778-864`) at the start of
iteration `steps` (having read the first `k + steps` stream elements). -/
structure ProcessorState (Q_P Q_W : Type*) where
  /-- Current state of the deterministic prefix automaton `PA`. -/
  prefState : Q_P
  /-- `WindowStartIndices`: maps each state `q` of `WA` to the active window start indices whose
  copy of `WA` is currently in state `q`. -/
  wsi : Q_W → Finset ℕ
  /-- Active panes `P`. -/
  panes : List Pane
  /-- Windows `(x', x)` emitted to the output stream `O` so far. -/
  emitted : List (ℕ × ℕ)
  /-- Number of completed iterations of the main loop (`0` after reading the initial `k` items). -/
  steps : ℕ

namespace ProcessorState

variable {Q_P Q_W : Type*}

/-- Initial state of Algorithm 1 right before the main loop (`main.tex:795-803`). -/
def init (q₀P : Q_P) : ProcessorState Q_P Q_W where
  prefState := q₀P
  wsi := fun _ ↦ ∅
  panes := [⟨0, none⟩]
  emitted := []
  steps := 0

/-- Union of all active window start indices currently stored in `wsi`. -/
def activeIndices [Fintype Q_W] (s : ProcessorState Q_P Q_W) : Finset ℕ :=
  Finset.univ.biUnion s.wsi

/-- Total size of the `WindowStartIndices` map `∑ q, |wsi(q)|` (`main.tex:1110-1114`). -/
def wsiCard [Fintype Q_W] (s : ProcessorState Q_P Q_W) : ℕ :=
  ∑ q : Q_W, (s.wsi q).card

/-- Initial `wsi` map is empty at every state. -/
theorem init_wsi (q₀P : Q_P) (q : Q_W) :
    (init (Q_W := Q_W) q₀P).wsi q = ∅ := by
  rfl

/-- Initial pane list has a single open pane starting at `0`. -/
theorem init_panes (q₀P : Q_P) :
    (init (Q_W := Q_W) q₀P).panes = [⟨0, none⟩] := by
  rfl

/-- Initial `activeIndices` is empty. -/
theorem init_activeIndices [Fintype Q_W] (q₀P : Q_P) :
    (init (Q_W := Q_W) q₀P).activeIndices = ∅ := by
  ext x
  simp [activeIndices, init]

/-- Initial `wsiCard` is `0`. -/
theorem init_wsiCard [Fintype Q_W] (q₀P : Q_P) :
    (init (Q_W := Q_W) q₀P).wsiCard = 0 := by
  simp [wsiCard, init]

/-- Membership in `activeIndices`. -/
theorem mem_activeIndices_iff [Fintype Q_W] (s : ProcessorState Q_P Q_W) (x : ℕ) :
    x ∈ s.activeIndices ↔ ∃ q : Q_W, x ∈ s.wsi q := by
  simp [activeIndices]

/-- Explicit sum formula for `wsiCard`. -/
theorem wsiCard_eq [Fintype Q_W] (s : ProcessorState Q_P Q_W) :
    s.wsiCard = ∑ q : Q_W, (s.wsi q).card := by
  rfl

end ProcessorState

/-! ### Repaired Algorithm 1 Execution Semantics -/

section Execution

variable {α Ψ Q_P Q_W : Type*} {k : ℕ} {𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ}

/-- Close any currently open pane at `endPos` and open a new pane starting at `endPos + 1`
(`main.tex:836-841`). -/
def closeAndOpenPane (ps : List Pane) (endPos : ℕ) : List Pane :=
  ps.map (fun p ↦ match p.endIdx with | none => ⟨p.startIdx, some endPos⟩ | some _ => p) ++
    [⟨endPos + 1, none⟩]

/-- Prune closed panes ending strictly before the minimum active window start index
(`main.tex:844-846`). When `active` is empty, all closed panes are dropped and only open panes
remain. -/
noncomputable def prunePanes (ps : List Pane) (active : Finset ℕ) : List Pane := by
  classical
  exact ps.filter fun p ↦
    match p.endIdx with
    | none => true
    | some e => if h : active.Nonempty then decide (active.min' h ≤ e) else false

/-- Windows emitted during one iteration at stream position `lastIdx = k + t - 1` (`t ≥ 1`). -/
noncomputable def emittedAtStep [Fintype Q_W] (WA : KSLA k 𝒜 Q_W)
    (s : ProcessorState Q_P Q_W) : List (ℕ × ℕ) := by
  classical
  exact if 1 ≤ s.steps then
    (Finset.univ.filter fun q ↦ q ∈ WA.final).toList.flatMap fun q ↦
      (s.wsi q).toList.map fun x' ↦ (x', k + s.steps - 1)
  else []

/-- One iteration of the repaired Algorithm 1 (`main.tex:805-862`) on stream `w : ℕ → α`.
Compared to the literal pseudocode order, completed windows for `q_f ∈ F_WA` are emitted
before inserting `x + 1` into `wsi(init_WA)`, and prefix acceptance is checked only once at
least `k + 1` elements have been read (`1 ≤ s.steps`). -/
noncomputable def stepProcessor [Fintype Q_W]
    (PA : KSLA k 𝒜 Q_P) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_tot : WA.IsTotal)
    (w : ℕ → α) (s : ProcessorState Q_P Q_W) : ProcessorState Q_P Q_W := by
  classical
  let t := s.steps
  let b := streamBlock k w (k + t)
  let newEmitted := emittedAtStep WA s
  let didEmit : Bool := decide (1 ≤ t ∧ ∃ q, q ∈ WA.final ∧ (s.wsi q).Nonempty)
  let didTrigger : Bool := decide (1 ≤ t ∧ s.prefState ∈ PA.final)
  let wsiIns : Q_W → Finset ℕ := fun q ↦
    if didTrigger = true ∧ q = WA.init then insert (k + t) (s.wsi q) else s.wsi q
  let wsiClr : Q_W → Finset ℕ := fun q ↦
    if WA.IsDeadState q then ∅ else wsiIns q
  let panes1 := if didTrigger || didEmit then closeAndOpenPane s.panes (k + t - 1) else s.panes
  let active := Finset.univ.biUnion wsiClr
  let panes2 := prunePanes panes1 active
  let prefNext := PA.step hPA_tot s.prefState b
  let wsiNext : Q_W → Finset ℕ := fun q ↦
    (Finset.univ.filter fun q' ↦ WA.step hWA_tot q' b = q).biUnion wsiClr
  exact
    { prefState := prefNext
      wsi := wsiNext
      panes := panes2
      emitted := s.emitted ++ newEmitted
      steps := t + 1 }

/-- State of the repaired Algorithm 1 at the start of iteration `t` (`0` = before the first
loop iteration). -/
noncomputable def runProcessor [Fintype Q_W]
    (PA : KSLA k 𝒜 Q_P) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_tot : WA.IsTotal)
    (w : ℕ → α) : ℕ → ProcessorState Q_P Q_W
  | 0 => ProcessorState.init PA.init
  | t + 1 => stepProcessor PA hPA_tot WA hWA_tot w (runProcessor PA hPA_tot WA hWA_tot w t)

/-- `runProcessor` at step `0`. -/
theorem runProcessor_zero [Fintype Q_W]
    (PA : KSLA k 𝒜 Q_P) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_tot : WA.IsTotal) (w : ℕ → α) :
    runProcessor PA hPA_tot WA hWA_tot w 0 = ProcessorState.init PA.init := by
  rfl

/-- `runProcessor` step recurrence. -/
theorem runProcessor_succ [Fintype Q_W]
    (PA : KSLA k 𝒜 Q_P) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_tot : WA.IsTotal) (w : ℕ → α) (t : ℕ) :
    runProcessor PA hPA_tot WA hWA_tot w (t + 1) =
      stepProcessor PA hPA_tot WA hWA_tot w (runProcessor PA hPA_tot WA hWA_tot w t) := by
  rfl

/-- The `steps` counter of `runProcessor ... w t` equals `t`. -/
theorem steps_runProcessor [Fintype Q_W]
    (PA : KSLA k 𝒜 Q_P) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_tot : WA.IsTotal) (w : ℕ → α) (t : ℕ) :
    (runProcessor PA hPA_tot WA hWA_tot w t).steps = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [runProcessor_succ, stepProcessor, ih]

/-- Explicit list formula for `closeAndOpenPane`. -/
theorem closeAndOpenPane_eq (ps : List Pane) (endPos : ℕ) :
    closeAndOpenPane ps endPos =
      ps.map (fun p ↦ match p.endIdx with | none => ⟨p.startIdx, some endPos⟩ | some _ => p) ++
        [⟨endPos + 1, none⟩] := by
  rfl

/-- `prunePanes` returns a sublist of the input pane list. -/
theorem prunePanes_sublist (ps : List Pane) (active : Finset ℕ) :
    List.Sublist (prunePanes ps active) ps := by
  classical
  exact List.filter_sublist

/-- Membership characterization for `prunePanes`. -/
theorem mem_prunePanes_iff (ps : List Pane) (active : Finset ℕ) (p : Pane) :
    p ∈ prunePanes ps active ↔
      p ∈ ps ∧
        match p.endIdx with
        | none => True
        | some e => ∃ h : active.Nonempty, active.min' h ≤ e := by
  classical
  simp only [prunePanes, List.mem_filter]
  refine and_congr_right fun _ ↦ ?_
  cases p.endIdx with
  | none => simp
  | some e =>
    split_ifs with h
    · simp only [decide_eq_true_eq]
      exact ⟨fun hle ↦ ⟨h, hle⟩, fun ⟨_, hle⟩ ↦ hle⟩
    · simp only [false_iff, not_exists]
      exact fun hne _ ↦ h hne

/-- Membership characterization for `(stepProcessor ...).activeIndices`. -/
theorem mem_stepProcessor_activeIndices_iff [Fintype Q_W]
    (PA : KSLA k 𝒜 Q_P) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_tot : WA.IsTotal)
    (w : ℕ → α) (s : ProcessorState Q_P Q_W) (x : ℕ) :
    x ∈ (stepProcessor PA hPA_tot WA hWA_tot w s).activeIndices ↔
      ∃ q : Q_W, ¬ WA.IsDeadState q ∧
        ((1 ≤ s.steps ∧ s.prefState ∈ PA.final ∧ q = WA.init ∧ x = k + s.steps) ∨
          x ∈ s.wsi q) := by
  classical
  simp only [ProcessorState.activeIndices, stepProcessor, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, q, _, hclr⟩
    have hnd : ¬ WA.IsDeadState q := by
      intro hd; simp [hd] at hclr
    simp only [hnd, ↓reduceIte] at hclr
    refine ⟨q, hnd, ?_⟩
    split_ifs at hclr with hc
    · rcases Finset.mem_insert.mp hclr with rfl | hmem
      · rw [decide_eq_true_eq] at hc
        exact Or.inl ⟨hc.1.1, hc.1.2, hc.2, rfl⟩
      · exact Or.inr hmem
    · exact Or.inr hclr
  · rintro ⟨q, hnd, hcase⟩
    refine ⟨WA.step hWA_tot q (streamBlock k w (k + s.steps)), q, rfl, ?_⟩
    simp only [hnd, ↓reduceIte]
    split_ifs with hc
    · rcases hcase with ⟨_, _, _, rfl⟩ | hmem
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hmem
    · rcases hcase with ⟨h1, h2, h3, _⟩ | hmem
      · exact False.elim (hc ⟨by rw [decide_eq_true_eq]; exact ⟨h1, h2⟩, h3⟩)
      · exact hmem

/-- Pane list update of `stepProcessor` when a pane boundary (trigger or emission) occurs. -/
theorem stepProcessor_panes_of_boundary [Fintype Q_W]
    (PA : KSLA k 𝒜 Q_P) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_tot : WA.IsTotal)
    (w : ℕ → α) (s : ProcessorState Q_P Q_W)
    (hb : (1 ≤ s.steps ∧ s.prefState ∈ PA.final) ∨
      (1 ≤ s.steps ∧ ∃ q ∈ WA.final, (s.wsi q).Nonempty)) :
    (stepProcessor PA hPA_tot WA hWA_tot w s).panes =
      prunePanes (closeAndOpenPane s.panes (k + s.steps - 1))
        (stepProcessor PA hPA_tot WA hWA_tot w s).activeIndices := by
  classical
  have hact : (Finset.univ.biUnion fun q : Q_W ↦
      if WA.IsDeadState q then ∅
      else if decide (1 ≤ s.steps ∧ s.prefState ∈ PA.final) = true ∧ q = WA.init then
        insert (k + s.steps) (s.wsi q)
      else s.wsi q) = (stepProcessor PA hPA_tot WA hWA_tot w s).activeIndices := by
    ext x
    rw [mem_stepProcessor_activeIndices_iff]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq⟩
      have hnd : ¬ WA.IsDeadState q := by intro hd; simp [hd] at hq
      simp only [hnd, ↓reduceIte] at hq
      refine ⟨q, hnd, ?_⟩
      split_ifs at hq with hc
      · rcases Finset.mem_insert.mp hq with rfl | hm
        · rw [decide_eq_true_eq] at hc
          exact Or.inl ⟨hc.1.1, hc.1.2, hc.2, rfl⟩
        · exact Or.inr hm
      · exact Or.inr hq
    · rintro ⟨q, hnd, hcase⟩
      refine ⟨q, ?_⟩
      simp only [hnd, ↓reduceIte]
      split_ifs with hc
      · rcases hcase with ⟨_, _, _, rfl⟩ | hm
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hm
      · rcases hcase with ⟨h1, h2, h3, _⟩ | hm
        · exact False.elim (hc ⟨by rw [decide_eq_true_eq]; exact ⟨h1, h2⟩, h3⟩)
        · exact hm
  have hcond : (decide (1 ≤ s.steps ∧ s.prefState ∈ PA.final) ||
      decide (1 ≤ s.steps ∧ ∃ q, q ∈ WA.final ∧ (s.wsi q).Nonempty)) = true := by
    rcases hb with h1 | ⟨h1, q, hqf, hne⟩
    · simp [h1]
    · simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨h1, q, hqf, hne⟩
  change prunePanes (if (decide (1 ≤ s.steps ∧ s.prefState ∈ PA.final) ||
      decide (1 ≤ s.steps ∧ ∃ q, q ∈ WA.final ∧ (s.wsi q).Nonempty)) = true then
      closeAndOpenPane s.panes (k + s.steps - 1) else s.panes) _ = _
  simp only [hcond, ↓reduceIte, hact]

/-- Pane list update of `stepProcessor` when neither trigger nor emission occurs. -/
theorem stepProcessor_panes_of_not_boundary [Fintype Q_W]
    (PA : KSLA k 𝒜 Q_P) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_tot : WA.IsTotal)
    (w : ℕ → α) (s : ProcessorState Q_P Q_W)
    (hnb : ¬ ((1 ≤ s.steps ∧ s.prefState ∈ PA.final) ∨
      (1 ≤ s.steps ∧ ∃ q ∈ WA.final, (s.wsi q).Nonempty))) :
    (stepProcessor PA hPA_tot WA hWA_tot w s).panes =
      prunePanes s.panes (stepProcessor PA hPA_tot WA hWA_tot w s).activeIndices := by
  classical
  have hact : (Finset.univ.biUnion fun q : Q_W ↦
      if WA.IsDeadState q then ∅
      else if decide (1 ≤ s.steps ∧ s.prefState ∈ PA.final) = true ∧ q = WA.init then
        insert (k + s.steps) (s.wsi q)
      else s.wsi q) = (stepProcessor PA hPA_tot WA hWA_tot w s).activeIndices := by
    ext x
    rw [mem_stepProcessor_activeIndices_iff]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq⟩
      have hnd : ¬ WA.IsDeadState q := by intro hd; simp [hd] at hq
      simp only [hnd, ↓reduceIte] at hq
      refine ⟨q, hnd, ?_⟩
      split_ifs at hq with hc
      · rcases Finset.mem_insert.mp hq with rfl | hm
        · rw [decide_eq_true_eq] at hc
          exact Or.inl ⟨hc.1.1, hc.1.2, hc.2, rfl⟩
        · exact Or.inr hm
      · exact Or.inr hq
    · rintro ⟨q, hnd, hcase⟩
      refine ⟨q, ?_⟩
      simp only [hnd, ↓reduceIte]
      split_ifs with hc
      · rcases hcase with ⟨_, _, _, rfl⟩ | hm
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hm
      · rcases hcase with ⟨h1, h2, h3, _⟩ | hm
        · exact False.elim (hc ⟨by rw [decide_eq_true_eq]; exact ⟨h1, h2⟩, h3⟩)
        · exact hm
  have hcond : ¬ ((decide (1 ≤ s.steps ∧ s.prefState ∈ PA.final) ||
      decide (1 ≤ s.steps ∧ ∃ q, q ∈ WA.final ∧ (s.wsi q).Nonempty)) = true) := by
    intro h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    exact hnb h
  change prunePanes (if (decide (1 ≤ s.steps ∧ s.prefState ∈ PA.final) ||
      decide (1 ≤ s.steps ∧ ∃ q, q ∈ WA.final ∧ (s.wsi q).Nonempty)) = true then
      closeAndOpenPane s.panes (k + s.steps - 1) else s.panes) _ = _
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, hact]

/-! ### Literal Algorithm 1 & Boundary Counterexample (`main.tex:812-830`) -/

/-- Exact literal line order of Algorithm 1 lines 812–830 (`main.tex:812-830`): checks
`prefState ∈ F_PA` and inserts `x + 1` into `wsi(init_WA)` BEFORE emitting windows for
`q_f ∈ F_WA`, with no `t ≥ 1` guard on `prefState ∈ F_PA`. -/
noncomputable def literalStepEmitted [Fintype Q_W]
    (PA : KSLA k 𝒜 Q_P) (WA : KSLA k 𝒜 Q_W)
    (s : ProcessorState Q_P Q_W) (x : ℕ) : List (ℕ × ℕ) := by
  classical
  let wsiIns : Q_W → Finset ℕ := fun q ↦
    if s.prefState ∈ PA.final ∧ q = WA.init then insert (x + 1) (s.wsi q) else s.wsi q
  exact (Finset.univ.filter fun q ↦ q ∈ WA.final).toList.flatMap fun q ↦
    (wsiIns q).toList.map fun x' ↦ (x', x)

/-- Counterexample to the literal line order of Algorithm 1 (`main.tex:812-830`) and Corollary 1
(`main.tex:915-916`): whenever `PA.init ∈ PA.final` and `WA.init ∈ WA.final`, literal Algorithm 1
immediately emits the invalid inverted pair `(x + 1, x)` at the very first iteration (`x = k - 1`,
or any `x` where `PA` accepts), even though `x + 1 > x` and no word of length `< k + 1` belongs
to `L(PA)`. -/
theorem literal_processor_counterexample {k : ℕ} (hk : 1 ≤ k) :
    let 𝒜 : AlphabetTheory Unit (Fin (k + 1)) Bool :=
      { bot := false, top := true, not := (!·), and := (· && ·), or := (· || ·),
        models := fun _ b ↦ b = true,
        decModels := fun _ b ↦ inferInstanceAs (Decidable (b = true)),
        models_bot := fun _ ↦ by simp, models_top := fun _ ↦ rfl,
        models_not := fun _ b ↦ by cases b <;> simp,
        models_and := fun _ a b ↦ by cases a <;> cases b <;> simp,
        models_or := fun _ a b ↦ by cases a <;> cases b <;> simp }
    let PA : KSLA k 𝒜 Unit := ⟨(), {()}, fun _ _ ↦ true⟩
    let WA : KSLA k 𝒜 Unit := ⟨(), {()}, fun _ _ ↦ true⟩
    PA.IsDeterministic ∧ PA.IsTotal ∧ WA.IsDeterministic ∧ WA.IsTotal ∧
      (k, k - 1) ∈ literalStepEmitted PA WA (ProcessorState.init PA.init) (k - 1) ∧
      k > k - 1 ∧
      streamSlice (fun _ ↦ ()) 0 (k - 1) ∉ PA.language := by
  intro 𝒜 PA WA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [KSLA.isDeterministic_iff]
    intro _ q₁ q₂ _ _ _; exact Subsingleton.elim q₁ q₂
  · rw [KSLA.isTotal_iff]; intro _ _; exact ⟨(), rfl⟩
  · rw [KSLA.isDeterministic_iff]
    intro _ q₁ q₂ _ _ _; exact Subsingleton.elim q₁ q₂
  · rw [KSLA.isTotal_iff]; intro _ _; exact ⟨(), rfl⟩
  · classical
    simp only [literalStepEmitted, ProcessorState.init, List.mem_flatMap, List.mem_map,
      Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(), rfl, k, ?_, ?_⟩
    · have hadd : k - 1 + 1 = k := by omega
      simp [PA, hadd]
    · rfl
  · omega
  · intro hmem
    have hge := PA.length_ge_of_mem_language hmem
    rw [length_streamSlice] at hge
    omega

/-! ### Helper Lemmas on `blockList` and `streamSlice` -/

private lemma blockList_streamSlice_append_one (k : ℕ) (w : ℕ → α) {i n : ℕ} (hi : i + k ≤ n) :
    blockList k (streamSlice w i (n + 1)) =
      blockList k (streamSlice w i n) ++ [streamBlock k w (n + 1)] := by
  rw [blockList_streamSlice w (by omega : i + k ≤ n + 1), blockList_streamSlice w hi]
  apply List.ext_getElem
  · simp; omega
  · intro t h₁ h₂
    simp only [List.length_ofFn] at h₁
    by_cases ht : t < n + 1 - i - k
    · rw [List.getElem_append_left (by simpa using ht)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.getElem_singleton, List.getElem_ofFn]
      have ht_eq : t = n + 1 - i - k := by omega
      subst ht_eq
      congr 1; omega

private lemma blockList_streamSlice_singleton (k : ℕ) (w : ℕ → α) {n : ℕ} (hn : k ≤ n) :
    blockList k (streamSlice w (n - k) n) = [streamBlock k w n] := by
  rw [blockList_streamSlice w (by omega : n - k + k ≤ n)]
  apply List.ext_getElem
  · simp; omega
  · intro t h₁ h₂
    simp only [List.length_ofFn] at h₁
    have ht0 : t = 0 := by omega
    subst ht0
    simp only [List.getElem_ofFn, List.getElem_singleton]
    congr 1; omega

/-! ### Lemma `lem:mainLoopInvariant` (`main.tex:888-910`) -/

/-- Exact characterization of `prefState` at the start of iteration `t`: for `t ≥ 1`,
`prefState` is the state reached by `PA` after reading `w[0 : k + t - 1]`. -/
theorem prefState_runProcessor [Fintype Q_W]
    (PA : KSLA k 𝒜 Q_P) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_tot : WA.IsTotal)
    (w : ℕ → α) (t : ℕ) (ht : 1 ≤ t) :
    (runProcessor PA hPA_tot WA hWA_tot w t).prefState =
      PA.runBlocks hPA_tot PA.init (blockList k (streamSlice w 0 (k + t - 1))) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [runProcessor_succ]
    simp only [stepProcessor, steps_runProcessor]
    cases t with
    | zero =>
      simp only [runProcessor_zero, ProcessorState.init, Nat.add_zero]
      have heq : k + (0 + 1) - 1 = k := by omega
      have hbl : blockList k (streamSlice w 0 k) = [streamBlock k w k] := by
        simpa using blockList_streamSlice_singleton k w (le_refl k)
      rw [heq, hbl]
      simp [KSLA.runBlocks_cons, KSLA.runBlocks_nil]
    | succ t =>
      have ih' := ih (by omega)
      rw [ih']
      have hbl : blockList k (streamSlice w 0 (k + (t + 1 + 1) - 1)) =
          blockList k (streamSlice w 0 (k + (t + 1) - 1)) ++
            [streamBlock k w (k + (t + 1))] := by
        have h1 := blockList_streamSlice_append_one k w (i := 0) (n := k + t) (by omega)
        have heq1 : k + (t + 1 + 1) - 1 = k + t + 1 := by omega
        have heq2 : k + (t + 1) - 1 = k + t := by omega
        have heq3 : k + (t + 1) = k + t + 1 := by omega
        rw [heq1, heq2, heq3]
        exact h1
      rw [hbl, PA.runBlocks_append]
      simp [KSLA.runBlocks_cons, KSLA.runBlocks_nil]

/-- Soundness of `wsi` (for ALL states `q`, including dead states): every index `x' ∈ wsi(q)`
at iteration `t` comes from an accepting prefix `w[0 : x' - 1] ∈ L(PA)` with `k + 1 ≤ x' < k + t`
and a valid `WA`-run from `WA.init` to `q` on `w[x' - k : k + t - 1]`. -/
theorem mem_wsi_sound [Fintype Q_W]
    (PA : KSLA k 𝒜 Q_P) (hPA_det : PA.IsDeterministic) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_det : WA.IsDeterministic) (hWA_tot : WA.IsTotal)
    (w : ℕ → α) (t : ℕ) (q : Q_W) (x' : ℕ)
    (hx : x' ∈ (runProcessor PA hPA_tot WA hWA_tot w t).wsi q) :
    ∃ i : ℕ, k ≤ i ∧ i + 1 < k + t ∧ x' = i + 1 ∧
      streamSlice w 0 i ∈ PA.language ∧
      WA.Reachable WA.init (blockList k (streamSlice w (i + 1 - k) (k + t - 1))) q := by
  induction t generalizing q with
  | zero =>
    simp [runProcessor_zero, ProcessorState.init] at hx
  | succ t ih =>
    classical
    rw [runProcessor_succ] at hx
    simp only [stepProcessor, steps_runProcessor, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx
    rcases hx with ⟨q', hstep, hclr⟩
    have hnd' : ¬ WA.IsDeadState q' := by
      intro hd; simp [hd] at hclr
    simp only [hnd', ↓reduceIte] at hclr
    by_cases htrig : 1 ≤ t ∧ (runProcessor PA hPA_tot WA hWA_tot w t).prefState ∈ PA.final ∧
        q' = WA.init
    · rcases htrig with ⟨ht1, hpref, rfl⟩
      simp only [ht1, hpref, and_self, decide_true, ↓reduceIte, Finset.mem_insert] at hclr
      rcases hclr with rfl | hold
      · refine ⟨k + t - 1, by omega, by omega, by omega, ?_, ?_⟩
        · rw [KSLA.mem_language_iff]
          refine ⟨(runProcessor PA hPA_tot WA hWA_tot w t).prefState, hpref,
            by rw [length_streamSlice]; omega, ?_⟩
          rw [PA.reachable_iff_runBlocks hPA_det hPA_tot]
          exact (prefState_runProcessor PA hPA_tot WA hWA_tot w t ht1).symm
        · have heq1 : k + t - 1 + 1 - k = k + t - k := by omega
          have heq2 : k + (t + 1) - 1 = k + t := by omega
          rw [heq1, heq2, blockList_streamSlice_singleton k w (by omega),
            KSLA.reachable_singleton]
          exact (WA.step_eq_iff hWA_det hWA_tot _ _ _).mp hstep
      · obtain ⟨i, hki, hilt, rfl, hPA, hWA⟩ := ih WA.init hold
        refine ⟨i, hki, by omega, rfl, hPA, ?_⟩
        have hbl : blockList k (streamSlice w (i + 1 - k) (k + (t + 1) - 1)) =
            blockList k (streamSlice w (i + 1 - k) (k + t - 1)) ++
              [streamBlock k w (k + t)] := by
          have h1 := blockList_streamSlice_append_one k w (i := i + 1 - k) (n := k + t - 1)
            (by omega)
          have heq1 : k + t - 1 + 1 = k + t := by omega
          have heq2 : k + (t + 1) - 1 = k + t := by omega
          rw [heq1] at h1
          rw [heq2]
          exact h1
        rw [hbl, KSLA.reachable_append]
        exact ⟨WA.init, hWA, (KSLA.reachable_singleton _ _ _ _).mpr
          ((WA.step_eq_iff hWA_det hWA_tot _ _ _).mp hstep)⟩
    · have hcond : ¬ ((decide (1 ≤ t ∧ (runProcessor PA hPA_tot WA hWA_tot w t).prefState ∈
          PA.final)) = true ∧ q' = WA.init) := by
        simp only [decide_eq_true_eq]
        rintro ⟨⟨h1, h2⟩, h3⟩
        exact htrig ⟨h1, h2, h3⟩
      simp only [hcond, ↓reduceIte] at hclr
      obtain ⟨i, hki, hilt, rfl, hPA, hWA⟩ := ih q' hclr
      refine ⟨i, hki, by omega, rfl, hPA, ?_⟩
      have hbl : blockList k (streamSlice w (i + 1 - k) (k + (t + 1) - 1)) =
          blockList k (streamSlice w (i + 1 - k) (k + t - 1)) ++
            [streamBlock k w (k + t)] := by
        have h1 := blockList_streamSlice_append_one k w (i := i + 1 - k) (n := k + t - 1)
          (by omega)
        have heq1 : k + t - 1 + 1 = k + t := by omega
        have heq2 : k + (t + 1) - 1 = k + t := by omega
        rw [heq1] at h1
        rw [heq2]
        exact h1
      rw [hbl, KSLA.reachable_append]
      exact ⟨q', hWA, (KSLA.reachable_singleton _ _ _ _).mpr
        ((WA.step_eq_iff hWA_det hWA_tot _ _ _).mp hstep)⟩

/-- Completeness of `wsi` for non-dead states (`lem:mainLoopInvariant` item 2, `main.tex:897-900`):
if `k ≤ i`, `i + 1 < k + t`, `w[0 : i] ∈ L(PA)`, `WA` reaches `q` on `w[i + 1 - k : k + t - 1]`,
and `q` is not dead, then `i + 1 ∈ (runProcessor ... w t).wsi q`. -/
theorem mem_wsi_complete [Fintype Q_W]
    (PA : KSLA k 𝒜 Q_P) (hPA_det : PA.IsDeterministic) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_det : WA.IsDeterministic) (hWA_tot : WA.IsTotal)
    (w : ℕ → α) (t : ℕ) (i : ℕ) (hki : k ≤ i) (hilt : i + 1 < k + t)
    (hPA : streamSlice w 0 i ∈ PA.language) (q : Q_W)
    (hWA : WA.Reachable WA.init (blockList k (streamSlice w (i + 1 - k) (k + t - 1))) q)
    (hnd : ¬ WA.IsDeadState q) :
    i + 1 ∈ (runProcessor PA hPA_tot WA hWA_tot w t).wsi q := by
  induction t generalizing q with
  | zero => omega
  | succ t ih =>
    classical
    rw [runProcessor_succ]
    simp only [stepProcessor, steps_runProcessor, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hlast : i + 1 = k + t
    · have ht1 : 1 ≤ t := by omega
      have hbl : blockList k (streamSlice w (i + 1 - k) (k + (t + 1) - 1)) =
          [streamBlock k w (k + t)] := by
        have heq1 : i + 1 - k = k + t - k := by omega
        have heq2 : k + (t + 1) - 1 = k + t := by omega
        rw [heq1, heq2]
        exact blockList_streamSlice_singleton k w (by omega)
      rw [hbl, KSLA.reachable_singleton] at hWA
      have hnd0 : ¬ WA.IsDeadState WA.init :=
        WA.not_isDeadState_of_reachable ((KSLA.reachable_singleton _ _ _ _).mpr hWA) hnd
      have hpref : (runProcessor PA hPA_tot WA hWA_tot w t).prefState ∈ PA.final := by
        rw [prefState_runProcessor PA hPA_tot WA hWA_tot w t ht1]
        have hi_eq : k + t - 1 = i := by omega
        rw [hi_eq]
        rw [KSLA.mem_language_iff] at hPA
        rcases hPA with ⟨qf, hqf, _, hr⟩
        rw [PA.reachable_iff_runBlocks hPA_det hPA_tot] at hr
        exact hr ▸ hqf
      refine ⟨WA.init, (WA.step_eq_iff hWA_det hWA_tot _ _ _).mpr hWA, ?_⟩
      simp [hnd0, ht1, hpref, hlast]
    · have hilt' : i + 1 < k + t := by omega
      have hbl : blockList k (streamSlice w (i + 1 - k) (k + (t + 1) - 1)) =
          blockList k (streamSlice w (i + 1 - k) (k + t - 1)) ++
            [streamBlock k w (k + t)] := by
        have h1 := blockList_streamSlice_append_one k w (i := i + 1 - k) (n := k + t - 1)
          (by omega)
        have heq1 : k + t - 1 + 1 = k + t := by omega
        have heq2 : k + (t + 1) - 1 = k + t := by omega
        rw [heq1] at h1
        rw [heq2]
        exact h1
      rw [hbl, KSLA.reachable_append] at hWA
      rcases hWA with ⟨q', hWA', hstep'⟩
      have hnd' : ¬ WA.IsDeadState q' := WA.not_isDeadState_of_reachable hstep' hnd
      rw [KSLA.reachable_singleton] at hstep'
      have hmem' := ih hilt' q' hWA' hnd'
      refine ⟨q', (WA.step_eq_iff hWA_det hWA_tot _ _ _).mpr hstep', ?_⟩
      simp only [hnd', ↓reduceIte]
      split_ifs
      · exact Finset.mem_insert_of_mem hmem'
      · exact hmem'

/-- Lemma `lem:mainLoopInvariant` (`main.tex:888-910`): at the start of every loop iteration
`t ≥ 1` (where `n = k + t - 1` is the index of the last read symbol):
1. `prefState` equals the state of `PA` after reading `w[0 : n]`.
2. For every non-dead state `q` of `WA` and every `x' : ℕ`, `x' ∈ wsi q` if and only if
   `x' = i + 1` for some `k ≤ i < n` with `w[0 : i] ∈ L(PA)` and `WA` reaching `q` on
   `w[i + 1 - k : n]`. -/
theorem main_loop_invariant [Fintype Q_W]
    (PA : KSLA k 𝒜 Q_P) (hPA_det : PA.IsDeterministic) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_det : WA.IsDeterministic) (hWA_tot : WA.IsTotal)
    (w : ℕ → α) (t : ℕ) (ht : 1 ≤ t) :
    (runProcessor PA hPA_tot WA hWA_tot w t).prefState =
      PA.runBlocks hPA_tot PA.init (blockList k (streamSlice w 0 (k + t - 1))) ∧
    ∀ q : Q_W, ¬ WA.IsDeadState q → ∀ x' : ℕ,
      x' ∈ (runProcessor PA hPA_tot WA hWA_tot w t).wsi q ↔
        ∃ i : ℕ, k ≤ i ∧ i < k + t - 1 ∧ x' = i + 1 ∧
          streamSlice w 0 i ∈ PA.language ∧
          WA.Reachable WA.init (blockList k (streamSlice w (i + 1 - k) (k + t - 1))) q := by
  refine ⟨prefState_runProcessor PA hPA_tot WA hWA_tot w t ht, fun q hnd x' ↦ ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨i, hki, hilt, rfl, hPA, hWA⟩ :=
      mem_wsi_sound PA hPA_det hPA_tot WA hWA_det hWA_tot w t q x' hx
    exact ⟨i, hki, by omega, rfl, hPA, hWA⟩
  · rintro ⟨i, hki, hilt, rfl, hPA, hWA⟩
    exact mem_wsi_complete PA hPA_det hPA_tot WA hWA_det hWA_tot w t i hki (by omega)
      hPA q hWA hnd

/-! ### Corollary `cor:processorCorrectness` (`main.tex:912-917`) -/

/-- Exact characterization of the windows emitted during iteration `t` (`y = k + t - 1`). -/
theorem mem_emittedAtStep_iff [Fintype Q_W]
    (PA : KSLA k 𝒜 Q_P) (hPA_det : PA.IsDeterministic) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_det : WA.IsDeterministic) (hWA_tot : WA.IsTotal)
    (w : ℕ → α) (t x y : ℕ) :
    (x + 1, y) ∈ emittedAtStep WA (runProcessor PA hPA_tot WA hWA_tot w t) ↔
      1 ≤ t ∧ y = k + t - 1 ∧ k ≤ x ∧ x < y ∧
        streamSlice w 0 x ∈ PA.language ∧
        streamSlice w (x + 1 - k) y ∈ WA.language := by
  classical
  simp only [emittedAtStep, steps_runProcessor]
  by_cases ht : 1 ≤ t
  · simp only [ht, ↓reduceIte, List.mem_flatMap, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨qf, hqf, x', hx', hx_eq, hy_eq⟩
      obtain ⟨i, hki, hilt, hx'i, hPA, hWA⟩ :=
        mem_wsi_sound PA hPA_det hPA_tot WA hWA_det hWA_tot w t qf x' hx'
      have hxi : i = x := by omega
      subst hxi
      refine ⟨hy_eq.symm, hki, by omega, hPA, ?_⟩
      rw [KSLA.mem_language_iff]
      refine ⟨qf, hqf, by rw [length_streamSlice]; omega, ?_⟩
      rw [← hy_eq]
      exact hWA
    · rintro ⟨rfl, hkx, hxy, hPA, hWA⟩
      rw [KSLA.mem_language_iff] at hWA
      rcases hWA with ⟨qf, hqf, _, hreach⟩
      have hnd : ¬ WA.IsDeadState qf := WA.not_isDeadState_of_mem_final hqf
      have hmem := mem_wsi_complete PA hPA_det hPA_tot WA hWA_det hWA_tot w t x hkx (by omega)
        hPA qf hreach hnd
      exact ⟨qf, hqf, x + 1, hmem, rfl, rfl⟩
  · simp [ht]

/-- Corollary `cor:processorCorrectness` (`main.tex:912-917`): the stream processor eventually
emits `(x + 1, y)` into the output stream `O` if and only if `k ≤ x < y`,
`w[0 : x] ∈ L(PA)`, and `w[x + 1 - k : y] ∈ L(WA)`. -/
theorem processor_correctness [Fintype Q_W]
    (PA : KSLA k 𝒜 Q_P) (hPA_det : PA.IsDeterministic) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_det : WA.IsDeterministic) (hWA_tot : WA.IsTotal)
    (w : ℕ → α) (x y : ℕ) :
    (∃ T : ℕ, (x + 1, y) ∈ (runProcessor PA hPA_tot WA hWA_tot w T).emitted) ↔
      k ≤ x ∧ x < y ∧ streamSlice w 0 x ∈ PA.language ∧
        streamSlice w (x + 1 - k) y ∈ WA.language := by
  have hem : ∀ T : ℕ, (x + 1, y) ∈ (runProcessor PA hPA_tot WA hWA_tot w T).emitted ↔
      ∃ t < T, (x + 1, y) ∈ emittedAtStep WA (runProcessor PA hPA_tot WA hWA_tot w t) := by
    intro T
    induction T with
    | zero => simp [runProcessor_zero, ProcessorState.init]
    | succ T ih =>
      rw [runProcessor_succ]
      simp only [stepProcessor, List.mem_append, ih]
      constructor
      · rintro (⟨t, ht, hm⟩ | hm)
        · exact ⟨t, Nat.lt_succ_of_lt ht, hm⟩
        · exact ⟨T, Nat.lt_succ_self T, hm⟩
      · rintro ⟨t, ht, hm⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
        · exact Or.inl ⟨t, hlt, hm⟩
        · exact Or.inr hm
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨t, _, hm⟩ := (hem T).mp hT
    obtain ⟨_, _, hkx, hxy, hPA, hWA⟩ :=
      (mem_emittedAtStep_iff PA hPA_det hPA_tot WA hWA_det hWA_tot w t x y).mp hm
    exact ⟨hkx, hxy, hPA, hWA⟩
  · rintro ⟨hkx, hxy, hPA, hWA⟩
    let t := y + 1 - k
    refine ⟨t + 1, (hem (t + 1)).mpr ⟨t, Nat.lt_succ_self t, ?_⟩⟩
    exact (mem_emittedAtStep_iff PA hPA_det hPA_tot WA hWA_det hWA_tot w t x y).mpr
      ⟨by omega, by omega, hkx, hxy, hPA, hWA⟩

/-! ### Structural Memory Invariants (`wsiCard` and `panes`) -/

/-- Because `WA` is deterministic, the sets `wsi q` at different states `q` are pairwise disjoint,
so `wsiCard` equals the cardinality of `activeIndices`. -/
theorem wsiCard_eq_activeIndices_card [Fintype Q_W]
    (PA : KSLA k 𝒜 Q_P) (hPA_det : PA.IsDeterministic) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_det : WA.IsDeterministic) (hWA_tot : WA.IsTotal)
    (w : ℕ → α) (t : ℕ) :
    (runProcessor PA hPA_tot WA hWA_tot w t).wsiCard =
      (runProcessor PA hPA_tot WA hWA_tot w t).activeIndices.card := by
  classical
  rw [ProcessorState.wsiCard, ProcessorState.activeIndices, Finset.card_biUnion]
  intro q₁ _ q₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro x' h1 h2
  obtain ⟨i₁, _, _, rfl, _, hr₁⟩ :=
    mem_wsi_sound PA hPA_det hPA_tot WA hWA_det hWA_tot w t q₁ x' h1
  obtain ⟨i₂, _, _, heq, _, hr₂⟩ :=
    mem_wsi_sound PA hPA_det hPA_tot WA hWA_det hWA_tot w t q₂ (i₁ + 1) h2
  have hi : i₁ = i₂ := by omega
  subst hi
  exact hne (WA.reachable_unique hWA_det hr₁ hr₂)

/-- Every index in `activeIndices` at step `t` satisfies `k + 1 ≤ x' < k + t`. -/
theorem mem_activeIndices_bounds [Fintype Q_W]
    (PA : KSLA k 𝒜 Q_P) (hPA_det : PA.IsDeterministic) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_det : WA.IsDeterministic) (hWA_tot : WA.IsTotal)
    (w : ℕ → α) (t x' : ℕ)
    (hx : x' ∈ (runProcessor PA hPA_tot WA hWA_tot w t).activeIndices) :
    k + 1 ≤ x' ∧ x' < k + t := by
  simp only [ProcessorState.activeIndices, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨q, hq⟩
  obtain ⟨i, hki, hilt, rfl, _, _⟩ :=
    mem_wsi_sound PA hPA_det hPA_tot WA hWA_det hWA_tot w t q x' hq
  exact ⟨by omega, hilt⟩

/-- Pane retention invariant: at every iteration `t`, there is at least one open pane
(`endIdx = none`), and for every two active indices `a < b` in `activeIndices`, there is a
closed pane in `panes` with `endIdx = some (b - 1)`. -/
private lemma panes_invariants [Fintype Q_W]
    (PA : KSLA k 𝒜 Q_P) (hPA_det : PA.IsDeterministic) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_det : WA.IsDeterministic) (hWA_tot : WA.IsTotal)
    (w : ℕ → α) (t : ℕ) :
    (∃ p ∈ (runProcessor PA hPA_tot WA hWA_tot w t).panes, p.endIdx = none) ∧
    (∀ a b : ℕ,
      a ∈ (runProcessor PA hPA_tot WA hWA_tot w t).activeIndices →
      b ∈ (runProcessor PA hPA_tot WA hWA_tot w t).activeIndices →
      a < b →
      ∃ p ∈ (runProcessor PA hPA_tot WA hWA_tot w t).panes, p.endIdx = some (b - 1)) := by
  classical
  induction t with
  | zero =>
    refine ⟨⟨⟨0, none⟩, by simp [runProcessor_zero, ProcessorState.init], rfl⟩, ?_⟩
    intro a _ ha
    simp [runProcessor_zero, ProcessorState.init, ProcessorState.activeIndices] at ha
  | succ t ih =>
    let s := runProcessor PA hPA_tot WA hWA_tot w t
    let s' := runProcessor PA hPA_tot WA hWA_tot w (t + 1)
    let didEmit : Bool := decide (1 ≤ t ∧ ∃ q, q ∈ WA.final ∧ (s.wsi q).Nonempty)
    let didTrigger : Bool := decide (1 ≤ t ∧ s.prefState ∈ PA.final)
    let wsiIns : Q_W → Finset ℕ := fun q ↦
      if didTrigger = true ∧ q = WA.init then insert (k + t) (s.wsi q) else s.wsi q
    let wsiClr : Q_W → Finset ℕ := fun q ↦
      if WA.IsDeadState q then ∅ else wsiIns q
    let activeClr : Finset ℕ := Finset.univ.biUnion wsiClr
    have hact_eq : s'.activeIndices = activeClr := by
      ext x
      simp only [s', runProcessor_succ, stepProcessor, steps_runProcessor,
        ProcessorState.activeIndices, activeClr, wsiClr, wsiIns, didTrigger,
        Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨q, q', _, hmem⟩
        exact ⟨q', hmem⟩
      · rintro ⟨q', hmem⟩
        exact ⟨WA.step hWA_tot q' (streamBlock k w (k + t)), q', rfl, hmem⟩
    have hsub : ∀ x ∈ activeClr, x ∈ s.activeIndices ∨ (didTrigger = true ∧ x = k + t) := by
      intro x hx
      simp only [activeClr, wsiClr, wsiIns, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨q, hq⟩
      by_cases hd : WA.IsDeadState q
      · simp [hd] at hq
      · simp only [hd, ↓reduceIte] at hq
        by_cases hc : didTrigger = true ∧ q = WA.init
        · simp only [hc, and_self, ↓reduceIte, Finset.mem_insert] at hq
          rcases hq with rfl | hold
          · exact Or.inr ⟨hc.1, rfl⟩
          · have hqi : q = WA.init := hc.2
            subst hqi
            exact Or.inl (Finset.mem_biUnion.mpr ⟨WA.init, Finset.mem_univ _, hold⟩)
        · simp only [hc, ↓reduceIte] at hq
          exact Or.inl (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hq⟩)
    have hopen1 : ∃ p ∈ (if didTrigger || didEmit then closeAndOpenPane s.panes (k + t - 1)
        else s.panes), p.endIdx = none := by
      by_cases hb : (didTrigger || didEmit) = true
      · simp only [hb, ↓reduceIte, closeAndOpenPane]
        exact ⟨⟨k + t - 1 + 1, none⟩, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ih.1
    refine ⟨?_, ?_⟩
    · rcases hopen1 with ⟨p, hp, hnone⟩
      refine ⟨p, ?_, hnone⟩
      rw [runProcessor_succ]
      simp only [stepProcessor, steps_runProcessor, prunePanes, List.mem_filter, hnone, and_true]
      exact hp
    · intro a b ha hb hab
      rw [hact_eq] at ha hb
      have hne_act : activeClr.Nonempty := ⟨a, ha⟩
      have hmin_le : activeClr.min' hne_act ≤ b - 1 := by
        have h1 : activeClr.min' hne_act ≤ a := Finset.min'_le activeClr a ha
        omega
      have hex_panes1 : ∃ p ∈ (if didTrigger || didEmit then closeAndOpenPane s.panes (k + t - 1)
          else s.panes), p.endIdx = some (b - 1) := by
        rcases hsub b hb with hb_old | ⟨htrig, rfl⟩
        · have ha_old : a ∈ s.activeIndices := by
            rcases hsub a ha with ha' | ⟨_, rfl⟩
            · exact ha'
            · have hb_lt := (mem_activeIndices_bounds PA hPA_det hPA_tot WA hWA_det hWA_tot w t b
                hb_old).2
              omega
          obtain ⟨p, hp, hp_end⟩ := ih.2 a b ha_old hb_old hab
          by_cases hfl : (didTrigger || didEmit) = true
          · simp only [hfl, ↓reduceIte, closeAndOpenPane]
            refine ⟨p, List.mem_append_left _ ?_, hp_end⟩
            rw [List.mem_map]
            exact ⟨p, hp, by simp [hp_end]⟩
          · simp only [hfl, Bool.false_eq_true, ↓reduceIte]
            exact ⟨p, hp, hp_end⟩
        · have hfl : (didTrigger || didEmit) = true := by simp [htrig]
          simp only [hfl, ↓reduceIte, closeAndOpenPane]
          obtain ⟨p, hp, hnone⟩ := ih.1
          refine ⟨⟨p.startIdx, some (k + t - 1)⟩, List.mem_append_left _ ?_, rfl⟩
          rw [List.mem_map]
          exact ⟨p, hp, by simp [hnone]⟩
      rcases hex_panes1 with ⟨p, hp, hp_end⟩
      refine ⟨p, ?_, hp_end⟩
      rw [runProcessor_succ]
      simp only [stepProcessor, steps_runProcessor, prunePanes, List.mem_filter, hp_end]
      refine ⟨?_, ?_⟩
      · simpa [s, didTrigger, didEmit] using hp
      · simp only [activeClr, wsiClr, wsiIns, didTrigger, s] at hne_act hmin_le
        split_ifs with hne'
        · rw [decide_eq_true_eq]
          exact hmin_le
        · exact False.elim (hne' hne_act)

/-- General memory inequality of Algorithm 1: at every step `t`, the total number of stored
window start indices is at most the number of panes `|WSI| ≤ |P|`. Consequently, unbounded
`WindowStartIndices` always implies unbounded `P`. -/
theorem wsiCard_le_panes_length [Fintype Q_W]
    (PA : KSLA k 𝒜 Q_P) (hPA_det : PA.IsDeterministic) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_det : WA.IsDeterministic) (hWA_tot : WA.IsTotal)
    (w : ℕ → α) (t : ℕ) :
    (runProcessor PA hPA_tot WA hWA_tot w t).wsiCard ≤
      (runProcessor PA hPA_tot WA hWA_tot w t).panes.length := by
  classical
  rw [wsiCard_eq_activeIndices_card PA hPA_det hPA_tot WA hWA_det hWA_tot w t]
  let s := runProcessor PA hPA_tot WA hWA_tot w t
  change s.activeIndices.card ≤ s.panes.length
  obtain ⟨hopen, hclosed⟩ := panes_invariants PA hPA_det hPA_tot WA hWA_det hWA_tot w t
  by_cases hne : s.activeIndices.Nonempty
  · let aMin := s.activeIndices.min' hne
    let endSet : Finset (Option ℕ) := (s.panes.map Pane.endIdx).toFinset
    let f : ℕ → Option ℕ := fun b ↦ if b = aMin then none else some (b - 1)
    have hmaps : s.activeIndices.image f ⊆ endSet := by
      intro o ho
      rw [Finset.mem_image] at ho
      rcases ho with ⟨b, hb, rfl⟩
      simp only [endSet, List.mem_toFinset, List.mem_map]
      by_cases hba : b = aMin
      · simp only [f, hba, ↓reduceIte]
        exact hopen
      · simp only [f, hba, ↓reduceIte]
        have hle : aMin ≤ b := Finset.min'_le s.activeIndices b hb
        have hlt : aMin < b := lt_of_le_of_ne hle (Ne.symm hba)
        exact hclosed aMin b (Finset.min'_mem s.activeIndices hne) hb hlt
    have hinj : Set.InjOn f (s.activeIndices : Set ℕ) := by
      intro b₁ hb₁ b₂ hb₂ heq
      have hge1 : k + 1 ≤ b₁ :=
        (mem_activeIndices_bounds PA hPA_det hPA_tot WA hWA_det hWA_tot w t b₁ hb₁).1
      have hge2 : k + 1 ≤ b₂ :=
        (mem_activeIndices_bounds PA hPA_det hPA_tot WA hWA_det hWA_tot w t b₂ hb₂).1
      by_cases h1 : b₁ = aMin <;> by_cases h2 : b₂ = aMin
      · exact h1.trans h2.symm
      · simp [f, h1, h2] at heq
      · simp [f, h1, h2] at heq
      · simp only [f, h1, h2, ↓reduceIte, Option.some.injEq] at heq
        omega
    calc s.activeIndices.card
        = (s.activeIndices.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ endSet.card := Finset.card_le_card hmaps
      _ ≤ (s.panes.map Pane.endIdx).length := List.toFinset_card_le _
      _ = s.panes.length := List.length_map _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-! ### Section 4 Example 3: Stock-Market Trend Witness (`main.tex:1016-1030`) -/

/-- Guard `x_{-1} < x_0` ("current stock price strictly higher than previous price") in the
theory `(ℚ, <)` with lookback `k = 1` (`main.tex:1022-1026`). -/
def stockPriceUpGuard : QFFormula ltRelSig (Fin 2) :=
  .atom ⟨(), ![0, 1]⟩

/-- Prefix automaton `PA` accepting all words of length `≥ 2` (`True⁺`) over `(ℚ, <)` with
lookback `k = 1` (`main.tex:1025-1026`). -/
def stockTrendPA : KSLA 1 (ratLtTheory.toAlphabetTheory (Fin 2)) Unit where
  init := ()
  final := {()}
  delta _ _ := .top

/-- Window automaton `WA` accepting 2-element rising price windows `(x_0 > x_{-1})` over
`(ℚ, <)` with lookback `k = 1` (`main.tex:1026`). States: `0` = initial, `1` = accepted
single rising transition, `2` = dead sink after length `> 1` or non-rising step. -/
def stockTrendWA : KSLA 1 (ratLtTheory.toAlphabetTheory (Fin 2)) (Fin 3) where
  init := 0
  final := {1}
  delta q₁ q₂ := match q₁.val, q₂.val with
    | 0, 1 => stockPriceUpGuard
    | 0, 2 => .not stockPriceUpGuard
    | 1, 2 => .top
    | 2, 2 => .top
    | _, _ => .bot

/-- Intended-domain witness from Section 4 Example 3 (`main.tex:1016-1030`): `stockTrendPA` and
`stockTrendWA` are deterministic and total over `(ℚ, <)`, and on the stock price stream
`(10, 12, 11, 15, 15, ...)` the stream processor emits `(3, 3)` (rising step `11 < 15`) and
does not emit `(2, 2)` (falling step `12 > 11`). -/
theorem stock_trend_example :
    let w : ℕ → ℚ := fun i ↦ match i with | 0 => 10 | 1 => 12 | 2 => 11 | _ => 15
    ∃ (hPA_tot : stockTrendPA.IsTotal) (hWA_tot : stockTrendWA.IsTotal),
      stockTrendPA.IsDeterministic ∧ stockTrendWA.IsDeterministic ∧
      (∃ T, (3, 3) ∈ (runProcessor stockTrendPA hPA_tot stockTrendWA hWA_tot w T).emitted) ∧
      ¬ (∃ T, (2, 2) ∈ (runProcessor stockTrendPA hPA_tot stockTrendWA hWA_tot w T).emitted) := by
  intro w
  have hPA_det : stockTrendPA.IsDeterministic := by
    rw [KSLA.isDeterministic_iff]
    intro _ q₁ q₂ _ _ _; exact Subsingleton.elim q₁ q₂
  have hPA_tot : stockTrendPA.IsTotal := by
    rw [KSLA.isTotal_iff]
    intro _ _
    exact ⟨(), by rw [RelAlphabetTheory.models_toAlphabetTheory]; trivial⟩
  have hWA_det : stockTrendWA.IsDeterministic := by
    rw [KSLA.isDeterministic_iff]
    intro q q₁ q₂ b h1 h2
    rw [RelAlphabetTheory.models_toAlphabetTheory] at h1 h2
    fin_cases q <;> fin_cases q₁ <;> fin_cases q₂
    all_goals
      simp only [stockTrendWA, stockPriceUpGuard, RelAlphabetTheory.modelsQF_bot,
        RelAlphabetTheory.modelsQF_top, RelAlphabetTheory.modelsQF_atom,
        RelAlphabetTheory.modelsQF_not, ratLtTheory_modelsAtom_iff,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    all_goals first | rfl | exact absurd h1 h2 | exact absurd h2 h1
  have hWA_tot : stockTrendWA.IsTotal := by
    rw [KSLA.isTotal_iff]
    intro q b
    fin_cases q
    · by_cases hlt : b 0 < b 1
      · refine ⟨1, ?_⟩
        rw [RelAlphabetTheory.models_toAlphabetTheory]
        simp [stockTrendWA, stockPriceUpGuard, RelAlphabetTheory.modelsQF_atom,
          ratLtTheory_modelsAtom_iff, hlt]
      · refine ⟨2, ?_⟩
        rw [RelAlphabetTheory.models_toAlphabetTheory]
        simp [stockTrendWA, stockPriceUpGuard, RelAlphabetTheory.modelsQF_not,
          RelAlphabetTheory.modelsQF_atom, ratLtTheory_modelsAtom_iff, hlt]
    · refine ⟨2, ?_⟩
      rw [RelAlphabetTheory.models_toAlphabetTheory]
      simp [stockTrendWA, RelAlphabetTheory.modelsQF_top]
    · refine ⟨2, ?_⟩
      rw [RelAlphabetTheory.models_toAlphabetTheory]
      simp [stockTrendWA, RelAlphabetTheory.modelsQF_top]
  refine ⟨hPA_tot, hWA_tot, hPA_det, hWA_det, ?_, ?_⟩
  · rw [processor_correctness stockTrendPA hPA_det hPA_tot stockTrendWA hWA_det hWA_tot w 2 3]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [KSLA.mem_language_iff]
      refine ⟨(), rfl, by rw [length_streamSlice]; omega, ?_⟩
      rw [stockTrendPA.reachable_iff_runBlocks hPA_det hPA_tot]
    · rw [KSLA.mem_language_iff]
      refine ⟨1, rfl, by rw [length_streamSlice], ?_⟩
      have hbl : blockList 1 (streamSlice w 2 3) = [streamBlock 1 w 3] :=
        blockList_streamSlice_singleton 1 w (n := 3) (by omega)
      rw [hbl, KSLA.reachable_singleton, RelAlphabetTheory.models_toAlphabetTheory]
      change streamBlock 1 w 3 0 < streamBlock 1 w 3 1
      rw [streamBlock_apply, streamBlock_apply]
      norm_num [w]
  · rw [processor_correctness stockTrendPA hPA_det hPA_tot stockTrendWA hWA_det hWA_tot w 1 2]
    rintro ⟨_, _, _, hWA⟩
    rw [KSLA.mem_language_iff] at hWA
    rcases hWA with ⟨qf, hqf, _, hreach⟩
    have hqf1 : qf = 1 := hqf
    subst hqf1
    have hbl : blockList 1 (streamSlice w 1 2) = [streamBlock 1 w 2] := by
      simpa using blockList_streamSlice_singleton 1 w (n := 2) (by omega)
    rw [hbl, KSLA.reachable_singleton, RelAlphabetTheory.models_toAlphabetTheory] at hreach
    have hlt : w (2 - 1 + 0) < w (2 - 1 + 1) := by
      simpa [stockTrendWA, stockPriceUpGuard, RelAlphabetTheory.modelsQF_atom,
        ratLtTheory_modelsAtom_iff, streamBlock_apply] using hreach
    simp only [w] at hlt
    norm_num at hlt

end Execution

end Papers.arxiv_2209_04244
