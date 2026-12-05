module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Freedman, Michael Starbird,
   "Shrinking Without Doing Much At All", arXiv:2209.07630 (v2),
   https://arxiv.org/abs/2209.07630, DOI: https://doi.org/10.2140/agt.2025.25.2099. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07630.Defs
public import Papers.arxiv_2209_07630.TangentCircles
public import Papers.arxiv_2209_07630.RetraceWiggle

/-!
# Global Bullseye / `[A, ε-W]` State Machine and `smallDisplacementBingTree`

This module defines the inductive northwest-quadrant bullseye and `[A, ε-W]` retrace-wiggle state
machine used in the main construction of Michael Freedman and Michael Starbird, *Shrinking Without
Doing Much At All* (`Shrinking_Without_Doing_Much.tex`,
`arXiv:2209.07630v2`), proves its step and prefix invariants, constructs the resulting
`smallDisplacementBingTree`, and establishes its domain-width and clasp-displacement bounds.

## Main declarations

- `BingTree.ShrinkState`, `BingTree.initShrinkState`, `BingTree.stateDelta`,
  `BingTree.stateClasp`, `BingTree.stepStay`, `BingTree.stepShrinkState`,
  `BingTree.shrinkState`, `BingTree.exitRetraceLt`: inductive bullseye / `[A, ε-W]` state
  machine and step predicates.
- `BingTree.StateInv`, `BingTree.stateInv_and_step_bounds`: joint inductive invariant for the
  bullseye arc, pause-prefix state, and one-step clasp displacements.
- `BingTree.smallDisplacementBingTree`, `BingTree.smallDisplacementBingTree_domain_length_lt`,
  `BingTree.smallDisplacementBingTree_clasp_displacement_lt`: explicit `BingTree` built from
  `shrinkState`, domain width `< 1 + εL`, and clasp displacements `< ε σ.length`.

## Source correspondence

`Shrinking_Without_Doing_Much.tex`:

- Inductive construction in the proof of Theorem 1 (lines 246--285):
  `BingTree.ShrinkState`, `BingTree.stepShrinkState`, `BingTree.shrinkState`,
  `BingTree.StateInv`, `BingTree.stateInv_and_step_bounds`,
  `BingTree.smallDisplacementBingTree`, `BingTree.smallDisplacementBingTree_domain_length_lt`,
  `BingTree.smallDisplacementBingTree_clasp_displacement_lt`.
-/

public section

namespace Papers.arxiv_2209_07630

namespace BingTree

/-! ### Global Bullseye / `[A, ε-W]` State Machine -/

/-- Inductive state of the northwest-quadrant bullseye and `[A, ε-W]` retrace-wiggle machine
along binary strings `σ : List Bool`. -/
structure ShrinkState where
  /-- Left endpoint `c` of the current domain interval. -/
  c : ℝ
  /-- Right endpoint `d` of the current domain interval. -/
  d : ℝ
  /-- Left domain endpoint `c₀` at the start of the active pause block. -/
  c₀ : ℝ
  /-- Right domain endpoint `d₀` at the start of the active pause block. -/
  d₀ : ℝ
  /-- Left endpoint `u` of the active middle-third target interval. -/
  u : ℝ
  /-- Right endpoint `v` of the active middle-third target interval. -/
  v : ℝ
  /-- Maximum admissible bullseye displacement step `δMax` for the active pause block. -/
  δMax : ℝ
  /-- Active retrace split parameter `t₀` in `[c₀, d₀]`. -/
  t₀ : ℝ
  /-- Current phase error budget `εCur = (1 / 2) ^ phase`. -/
  εCur : ℝ
  /-- Accumulated wiggle bound `η₀` at the start of the active pause block. -/
  η₀ : ℝ
  /-- Running maximum of left daughter clasps `a` within the active pause block. -/
  mAccL : ℝ
  /-- Running minimum of right daughter clasps `b` within the active pause block. -/
  mAccR : ℝ
  /-- Active retrace orientation mode (`false` for left-anchored, `true` for right-anchored). -/
  mode : Bool
  /-- Whether the current node is the start of a pause block (`pausePrefix = σ`). -/
  isPauseStart : Bool
  /-- Current diameter-halving phase index. -/
  phase : ℕ
  /-- Binary string prefix at which the active pause block began. -/
  pausePrefix : List Bool

/-- Initial state of the bullseye / `[A, ε-W]` machine at the root string `[]`. -/
@[expose] noncomputable def initShrinkState : ShrinkState :=
  { c := 0, d := 1, c₀ := 0, d₀ := 1, u := 1 / 3, v := 2 / 3, δMax := 1 / 2, t₀ := 1,
    εCur := 1, η₀ := 0, mAccL := 0, mAccR := 0, mode := false, isPauseStart := true,
    phase := 0, pausePrefix := [] }

@[simp, grind =]
theorem initShrinkState_t₀ : initShrinkState.t₀ = 1 := rfl

@[simp, grind =]
theorem initShrinkState_η₀ : initShrinkState.η₀ = 0 := rfl

@[simp, grind =]
theorem initShrinkState_mode : initShrinkState.mode = false := rfl

@[simp, grind =]
theorem initShrinkState_phase : initShrinkState.phase = 0 := rfl

/-- One-step bullseye displacement pair `(δL, δR)` at string depth `n` and state `st`. -/
@[expose] noncomputable def stateDelta (εL : ℝ) (ε : ℕ → ℝ) (n : ℕ) (st : ShrinkState) : ℝ × ℝ :=
  let B := 1 + εL
  let R := bullseyeOffset st.c₀ st.d₀ st.u st.v B st.δMax
  let cap := bullseyeCap st.c₀ st.d₀ st.u st.v B st.δMax
  bullseyeStep (st.u - R) (st.v + R) st.c st.d (min cap (ε n / 2))

/-- Definitional unfolding of `BingTree.stateDelta`. -/
theorem stateDelta_eq (εL : ℝ) (ε : ℕ → ℝ) (n : ℕ) (st : ShrinkState) :
    stateDelta εL ε n st =
      bullseyeStep (st.u - bullseyeOffset st.c₀ st.d₀ st.u st.v (1 + εL) st.δMax)
        (st.v + bullseyeOffset st.c₀ st.d₀ st.u st.v (1 + εL) st.δMax)
        st.c st.d (min (bullseyeCap st.c₀ st.d₀ st.u st.v (1 + εL) st.δMax) (ε n / 2)) :=
  rfl

/-- Daughter clasp pair `(a, b) = (c + δL, d - δR)` at string depth `n` and state `st`. -/
@[expose] noncomputable def stateClasp (εL : ℝ) (ε : ℕ → ℝ) (n : ℕ) (st : ShrinkState) : ℝ × ℝ :=
  let δ := stateDelta εL ε n st; (st.c + δ.1, st.d - δ.2)

@[simp, grind =]
theorem stateClasp_fst (εL : ℝ) (ε : ℕ → ℝ) (n : ℕ) (st : ShrinkState) :
    (stateClasp εL ε n st).1 = st.c + (stateDelta εL ε n st).1 :=
  rfl

@[simp, grind =]
theorem stateClasp_snd (εL : ℝ) (ε : ℕ → ℝ) (n : ℕ) (st : ShrinkState) :
    (stateClasp εL ε n st).2 = st.d - (stateDelta εL ε n st).2 :=
  rfl

/-- Predicate asserting that taking branch `bit` from state `st` at depth `n` stays inside the
northwest-quadrant bullseye region `{c' ≤ st.u, st.v ≤ d'}`. -/
@[expose] def stepStay (εL : ℝ) (ε : ℕ → ℝ) (n : ℕ) (st : ShrinkState) (bit : Bool) : Prop :=
  let δ := stateDelta εL ε n st
  (if bit = false then st.c - δ.1 else st.c + δ.1) ≤ st.u ∧
    st.v ≤ (if bit = false then st.d - δ.2 else st.d + δ.2)

/-- Single-step state transition of the bullseye / `[A, ε-W]` machine along branch `bit` at depth
`n`, recording `nextPrefix` when a new pause block starts. -/
@[expose] noncomputable def stepShrinkState (εL : ℝ) (ε : ℕ → ℝ) (n : ℕ) (st : ShrinkState)
    (bit : Bool) (nextPrefix : List Bool) : ShrinkState :=
  let δ := stateDelta εL ε n st; let a := st.c + δ.1; let b := st.d - δ.2
  let M' := if st.isPauseStart then a else max st.mAccL a
  let m' := if st.isPauseStart then b else min st.mAccR b
  let c' := if bit = false then st.c - δ.1 else st.c + δ.1
  let d' := if bit = false then st.d - δ.2 else st.d + δ.2
  if (if bit = false then st.c - δ.1 else st.c + δ.1) ≤ st.u ∧
      st.v ≤ (if bit = false then st.d - δ.2 else st.d + δ.2) then
    { st with c := c', d := d', mAccL := M', mAccR := m', isPauseStart := false }
  else
    let modeRaw := rawPostExitMode st.mode st.u st.v c' d'
    let tRaw := rawPostExitSplit st.mode st.u st.v c' d' M' m' st.t₀
    let ηRaw := rawPostExitWiggle st.mode st.u st.v c' d' st.η₀ st.δMax
    let retRaw := retraceWidth c' d' tRaw modeRaw
    if retRaw < st.εCur then
      let ε₁ := st.εCur / 2
      { c := c', d := d', c₀ := c', d₀ := d',
        u := middleThirdLeft c' d' d' false, v := middleThirdRight c' d' d' false,
        δMax := ε₁ / 2, t₀ := d', εCur := ε₁, η₀ := 0, mAccL := M', mAccR := m',
        mode := false, isPauseStart := true, phase := st.phase + 1, pausePrefix := nextPrefix }
    else
      { c := c', d := d', c₀ := c', d₀ := d',
        u := middleThirdLeft c' d' tRaw modeRaw, v := middleThirdRight c' d' tRaw modeRaw,
        δMax := (st.εCur - ηRaw) / 2, t₀ := tRaw, εCur := st.εCur, η₀ := ηRaw,
        mAccL := M', mAccR := m', mode := modeRaw, isPauseStart := true,
        phase := st.phase, pausePrefix := nextPrefix }

private noncomputable def shrinkStateRev (εL : ℝ) (ε : ℕ → ℝ) : List Bool → ShrinkState
  | [] => initShrinkState
  | bit :: rev =>
      stepShrinkState εL ε rev.length (shrinkStateRev εL ε rev) bit (rev.reverse ++ [bit])

/-- Inductive state of the bullseye / `[A, ε-W]` machine at binary string `σ : List Bool`. -/
noncomputable def shrinkState (εL : ℝ) (ε : ℕ → ℝ) (σ : List Bool) : ShrinkState :=
  shrinkStateRev εL ε σ.reverse

/-- At the empty string `[]`, `shrinkState` equals `initShrinkState`. -/
theorem shrinkState_nil (εL : ℝ) (ε : ℕ → ℝ) :
    shrinkState εL ε [] = initShrinkState := by
  simp [shrinkState, shrinkStateRev]

/-- Appending `bit` to `σ` advances `shrinkState` by `stepShrinkState`. -/
theorem shrinkState_snoc (εL : ℝ) (ε : ℕ → ℝ) (σ : List Bool) (bit : Bool) :
    shrinkState εL ε (σ ++ [bit]) =
      stepShrinkState εL ε σ.length (shrinkState εL ε σ) bit (σ ++ [bit]) := by
  simp [shrinkState, shrinkStateRev]

private lemma shrinkState_nil_c (εL : ℝ) (ε : ℕ → ℝ) : (shrinkState εL ε []).c = 0 := rfl

private lemma shrinkState_nil_d (εL : ℝ) (ε : ℕ → ℝ) : (shrinkState εL ε []).d = 1 := rfl

/-- Left domain endpoint recurrence along `σ ++ [bit]` in `shrinkState`. -/
theorem shrinkState_snoc_c_raw (εL : ℝ) (ε : ℕ → ℝ) (σ : List Bool) (bit : Bool) :
    (shrinkState εL ε (σ ++ [bit])).c =
      if bit = false then
        (shrinkState εL ε σ).c - (stateDelta εL ε σ.length (shrinkState εL ε σ)).1
      else (shrinkState εL ε σ).c + (stateDelta εL ε σ.length (shrinkState εL ε σ)).1 := by
  rw [shrinkState_snoc]; dsimp only [stepShrinkState]; split_ifs <;> rfl

/-- Right domain endpoint recurrence along `σ ++ [bit]` in `shrinkState`. -/
theorem shrinkState_snoc_d_raw (εL : ℝ) (ε : ℕ → ℝ) (σ : List Bool) (bit : Bool) :
    (shrinkState εL ε (σ ++ [bit])).d =
      if bit = false then
        (shrinkState εL ε σ).d - (stateDelta εL ε σ.length (shrinkState εL ε σ)).2
      else (shrinkState εL ε σ).d + (stateDelta εL ε σ.length (shrinkState εL ε σ)).2 := by
  rw [shrinkState_snoc]; dsimp only [stepShrinkState]; split_ifs <;> rfl

/-- Condition triggering a phase advance (`εCur ↦ εCur / 2`) upon exiting the bullseye region. -/
@[expose] def exitRetraceLt (εL : ℝ) (ε : ℕ → ℝ) (n : ℕ) (st : ShrinkState) (bit : Bool) : Prop :=
  let δ := stateDelta εL ε n st
  let M' := if st.isPauseStart then st.c + δ.1 else max st.mAccL (st.c + δ.1)
  let m' := if st.isPauseStart then st.d - δ.2 else min st.mAccR (st.d - δ.2)
  let c' := if bit = false then st.c - δ.1 else st.c + δ.1
  let d' := if bit = false then st.d - δ.2 else st.d + δ.2
  retraceWidth c' d' (rawPostExitSplit st.mode st.u st.v c' d' M' m' st.t₀)
    (rawPostExitMode st.mode st.u st.v c' d') < st.εCur

/-- Characterization of `BingTree.exitRetraceLt`. -/
theorem exitRetraceLt_iff (εL : ℝ) (ε : ℕ → ℝ) (n : ℕ) (st : ShrinkState) (bit : Bool) :
    exitRetraceLt εL ε n st bit ↔
      let δ := stateDelta εL ε n st
      let M' := if st.isPauseStart then st.c + δ.1 else max st.mAccL (st.c + δ.1)
      let m' := if st.isPauseStart then st.d - δ.2 else min st.mAccR (st.d - δ.2)
      let c' := if bit = false then st.c - δ.1 else st.c + δ.1
      let d' := if bit = false then st.d - δ.2 else st.d + δ.2
      retraceWidth c' d' (rawPostExitSplit st.mode st.u st.v c' d' M' m' st.t₀)
        (rawPostExitMode st.mode st.u st.v c' d') < st.εCur :=
  Iff.rfl

/-- Explicit state update when `stepStay` holds at `(μ, bit)`. -/
theorem stepShrinkState_stay {εL : ℝ} {ε : ℕ → ℝ} {μ : List Bool} {bit : Bool}
    (hstay : stepStay εL ε μ.length (shrinkState εL ε μ) bit) :
    let st := shrinkState εL ε μ; let δ := stateDelta εL ε μ.length st
    let a := st.c + δ.1; let b := st.d - δ.2
    shrinkState εL ε (μ ++ [bit]) =
      { st with
        c := if bit = false then st.c - δ.1 else st.c + δ.1
        d := if bit = false then st.d - δ.2 else st.d + δ.2
        mAccL := if st.isPauseStart then a else max st.mAccL a
        mAccR := if st.isPauseStart then b else min st.mAccR b
        isPauseStart := false } := by
  dsimp only [stepStay] at hstay
  rw [shrinkState_snoc]; dsimp only [stepShrinkState]; rw [ite_eq_left hstay]

/-- Field equations after a bullseye exit with `exitRetraceLt` (phase increments by `1`). -/
theorem stepShrinkState_exit_lt_fields {εL : ℝ} {ε : ℕ → ℝ} {μ : List Bool} {bit : Bool}
    (hexit : ¬ stepStay εL ε μ.length (shrinkState εL ε μ) bit)
    (hlt : exitRetraceLt εL ε μ.length (shrinkState εL ε μ) bit) :
    let st := shrinkState εL ε μ; let δ := stateDelta εL ε μ.length st
    let c' := if bit = false then st.c - δ.1 else st.c + δ.1
    let d' := if bit = false then st.d - δ.2 else st.d + δ.2
    let st' := shrinkState εL ε (μ ++ [bit])
    st'.c = c' ∧ st'.d = d' ∧ st'.c₀ = c' ∧ st'.d₀ = d' ∧
      st'.u = middleThirdLeft c' d' d' false ∧ st'.v = middleThirdRight c' d' d' false ∧
      st'.δMax = (st.εCur / 2) / 2 ∧ st'.t₀ = d' ∧ st'.εCur = st.εCur / 2 ∧
      st'.η₀ = 0 ∧ st'.mode = false ∧ st'.isPauseStart = true ∧
      st'.phase = st.phase + 1 ∧ st'.pausePrefix = μ ++ [bit] := by
  dsimp only [stepStay] at hexit; dsimp only [exitRetraceLt] at hlt
  rw [shrinkState_snoc]; dsimp only [stepShrinkState]; rw [ite_eq_right hexit, ite_eq_left hlt]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Field equations after a bullseye exit with `¬ exitRetraceLt` (retrace width shrinks by
`≤ 2 / 3` at the same phase). -/
theorem stepShrinkState_exit_ge_fields {εL : ℝ} {ε : ℕ → ℝ} {μ : List Bool} {bit : Bool}
    (hexit : ¬ stepStay εL ε μ.length (shrinkState εL ε μ) bit)
    (hge : ¬ exitRetraceLt εL ε μ.length (shrinkState εL ε μ) bit) :
    let st := shrinkState εL ε μ; let δ := stateDelta εL ε μ.length st
    let M' := if st.isPauseStart then st.c + δ.1 else max st.mAccL (st.c + δ.1)
    let m' := if st.isPauseStart then st.d - δ.2 else min st.mAccR (st.d - δ.2)
    let c' := if bit = false then st.c - δ.1 else st.c + δ.1
    let d' := if bit = false then st.d - δ.2 else st.d + δ.2
    let modeRaw := rawPostExitMode st.mode st.u st.v c' d'
    let tRaw := rawPostExitSplit st.mode st.u st.v c' d' M' m' st.t₀
    let ηRaw := rawPostExitWiggle st.mode st.u st.v c' d' st.η₀ st.δMax
    let st' := shrinkState εL ε (μ ++ [bit])
    st'.c = c' ∧ st'.d = d' ∧ st'.c₀ = c' ∧ st'.d₀ = d' ∧
      st'.u = middleThirdLeft c' d' tRaw modeRaw ∧
      st'.v = middleThirdRight c' d' tRaw modeRaw ∧
      st'.δMax = (st.εCur - ηRaw) / 2 ∧ st'.t₀ = tRaw ∧ st'.εCur = st.εCur ∧
      st'.η₀ = ηRaw ∧ st'.mode = modeRaw ∧ st'.isPauseStart = true ∧
      st'.phase = st.phase ∧ st'.pausePrefix = μ ++ [bit] := by
  dsimp only [stepStay] at hexit; dsimp only [exitRetraceLt] at hge
  rw [shrinkState_snoc]; dsimp only [stepShrinkState]; rw [ite_eq_right hexit, ite_eq_right hge]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma stepShrinkState_c_false (εL : ℝ) (ε : ℕ → ℝ) (σ : List Bool) :
    (shrinkState εL ε (σ ++ [false])).c =
      2 * (shrinkState εL ε σ).c - (stateClasp εL ε σ.length (shrinkState εL ε σ)).1 := by
  rw [shrinkState_snoc]; dsimp only [stepShrinkState, stateClasp]; simp only [↓reduceIte]
  split_ifs <;> ring

private lemma stepShrinkState_d_false (εL : ℝ) (ε : ℕ → ℝ) (σ : List Bool) :
    (shrinkState εL ε (σ ++ [false])).d =
      (stateClasp εL ε σ.length (shrinkState εL ε σ)).2 := by
  rw [shrinkState_snoc]; dsimp only [stepShrinkState, stateClasp]; simp only [↓reduceIte]
  split_ifs <;> rfl

private lemma stepShrinkState_c_true (εL : ℝ) (ε : ℕ → ℝ) (σ : List Bool) :
    (shrinkState εL ε (σ ++ [true])).c =
      (stateClasp εL ε σ.length (shrinkState εL ε σ)).1 := by
  rw [shrinkState_snoc]; dsimp only [stepShrinkState, stateClasp]
  simp only [Bool.true_eq_false, ↓reduceIte]; split_ifs <;> rfl

private lemma stepShrinkState_d_true (εL : ℝ) (ε : ℕ → ℝ) (σ : List Bool) :
    (shrinkState εL ε (σ ++ [true])).d =
      2 * (shrinkState εL ε σ).d - (stateClasp εL ε σ.length (shrinkState εL ε σ)).2 := by
  rw [shrinkState_snoc]; dsimp only [stepShrinkState, stateClasp]
  simp only [Bool.true_eq_false, ↓reduceIte]; split_ifs <;> ring

/-! ### Prefix Endpoint Bounds and State Invariants -/

/-- Mutual list-prefix relation implies equality. -/
theorem prefix_antisymm {α : Type*} {l₁ l₂ : List α}
    (h₁ : l₁ <+: l₂) (h₂ : l₂ <+: l₁) : l₁ = l₂ := by
  rcases h₁ with ⟨s, hs⟩; have hlen : l₂.length ≤ l₁.length := h₂.length_le
  rw [← hs, List.length_append] at hlen
  have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
  rwa [hs0, List.append_nil] at hs

/-- Left-prepending a common prefix `τ` preserves `List.IsPrefix`. -/
theorem prefix_append_left {τ l₁ l₂ : List Bool} (h : l₁ <+: l₂) :
    τ ++ l₁ <+: τ ++ l₂ := by
  rcases h with ⟨s, rfl⟩; exact ⟨s, List.append_assoc τ l₁ s⟩

/-- A proper prefix of `μ ++ [bit]` is a prefix of `μ`. -/
theorem prefix_of_prefix_snoc_of_ne {ν μ : List Bool} {bit : Bool}
    (hpre : ν <+: μ ++ [bit]) (hne : ν ≠ μ ++ [bit]) : ν <+: μ := by
  rcases hpre with ⟨s, hs⟩
  induction s using List.reverseRecOn with
  | nil => rw [List.append_nil] at hs; exact absurd hs hne
  | append_singleton s' _ _ =>
      rw [← List.append_assoc] at hs; exact ⟨s', List.append_inj_left' hs rfl⟩

private lemma prefix_endpoint_bounds_of_clasps {c d a b : List Bool → ℝ}
    {τ σ : List Bool} (hpre : τ <+: σ) (hne : τ ≠ σ)
    (hca : ∀ ν, τ <+: ν → ν <+: σ → ν ≠ σ → c ν ≤ a ν)
    (hbd : ∀ ν, τ <+: ν → ν <+: σ → ν ≠ σ → b ν ≤ d ν)
    (hcf : ∀ ν, τ <+: ν → ν ++ [false] <+: σ → c (ν ++ [false]) = 2 * c ν - a ν)
    (hdf : ∀ ν, τ <+: ν → ν ++ [false] <+: σ → d (ν ++ [false]) = b ν)
    (hct : ∀ ν, τ <+: ν → ν ++ [true] <+: σ → c (ν ++ [true]) = a ν)
    (hdt : ∀ ν, τ <+: ν → ν ++ [true] <+: σ → d (ν ++ [true]) = 2 * d ν - b ν)
    {M m : ℝ} (hM₀ : c τ ≤ M) (hm₀ : m ≤ d τ)
    (hMm : ∀ μ, τ <+: μ → μ <+: σ → μ ≠ σ → a μ ≤ M ∧ m ≤ b μ) :
    c σ ≤ M ∧ m ≤ d σ := by
  induction σ using List.reverseRecOn with
  | nil => exact absurd (List.prefix_nil.mp hpre) hne
  | append_singleton ν bit ih =>
      have hne_ν : ν ≠ ν ++ [bit] := by
        intro heq; have hl := congrArg List.length heq; simp at hl
      by_cases hτν : τ = ν
      · subst hτν
        obtain ⟨ha, hb⟩ := hMm τ List.prefix_rfl ⟨[bit], rfl⟩ hne_ν
        cases bit with
        | false =>
            rw [hcf τ List.prefix_rfl List.prefix_rfl, hdf τ List.prefix_rfl List.prefix_rfl]
            exact ⟨by linarith [hca τ List.prefix_rfl ⟨[false], rfl⟩ hne_ν], hb⟩
        | true =>
            rw [hct τ List.prefix_rfl List.prefix_rfl, hdt τ List.prefix_rfl List.prefix_rfl]
            exact ⟨ha, by linarith [hbd τ List.prefix_rfl ⟨[true], rfl⟩ hne_ν]⟩
      · have hτ_pre_ν : τ <+: ν := prefix_of_prefix_snoc_of_ne hpre hne
        have hext : ∀ μ, μ <+: ν → μ <+: ν ++ [bit] := fun _ h ↦ h.trans ⟨[bit], rfl⟩
        have hne_ext : ∀ μ, μ <+: ν → μ ≠ ν → μ ≠ ν ++ [bit] := fun μ hμ _ heq ↦ by
          have hl := hμ.length_le; rw [heq, List.length_append] at hl; simp at hl
        obtain ⟨hcν, hdν⟩ := ih hτ_pre_ν hτν
          (fun μ h1 h2 h3 ↦ hca μ h1 (hext μ h2) (hne_ext μ h2 h3))
          (fun μ h1 h2 h3 ↦ hbd μ h1 (hext μ h2) (hne_ext μ h2 h3))
          (fun μ h1 h2 ↦ hcf μ h1 (h2.trans ⟨[bit], rfl⟩))
          (fun μ h1 h2 ↦ hdf μ h1 (h2.trans ⟨[bit], rfl⟩))
          (fun μ h1 h2 ↦ hct μ h1 (h2.trans ⟨[bit], rfl⟩))
          (fun μ h1 h2 ↦ hdt μ h1 (h2.trans ⟨[bit], rfl⟩))
          (fun μ h1 h2 h3 ↦ hMm μ h1 (hext μ h2) (hne_ext μ h2 h3))
        obtain ⟨haν, hbν⟩ := hMm ν hτ_pre_ν ⟨[bit], rfl⟩ hne_ν
        cases bit with
        | false =>
            rw [hcf ν hτ_pre_ν List.prefix_rfl, hdf ν hτ_pre_ν List.prefix_rfl]
            exact ⟨by linarith [hca ν hτ_pre_ν ⟨[false], rfl⟩ hne_ν], hbν⟩
        | true =>
            rw [hct ν hτ_pre_ν List.prefix_rfl, hdt ν hτ_pre_ν List.prefix_rfl]
            exact ⟨haν, by linarith [hbd ν hτ_pre_ν ⟨[true], rfl⟩ hne_ν]⟩

/-- Joint inductive invariant maintained by `shrinkState εL ε σ` across all binary strings `σ`. -/
@[expose] def StateInv (εL : ℝ) (ε : ℕ → ℝ) (σ : List Bool) (st : ShrinkState) : Prop :=
  st.c < st.d ∧ st.d - st.c < 1 + εL ∧
    st.c₀ < st.u ∧ st.u < st.v ∧ st.v < st.d₀ ∧ st.d₀ - st.c₀ < 1 + εL ∧
    0 < st.δMax ∧ st.δMax = (st.εCur - st.η₀) / 2 ∧
    st.εCur = (1 / 2 : ℝ) ^ st.phase ∧ 0 ≤ st.η₀ ∧ st.η₀ < st.εCur ∧
    ModeBounds st.c₀ st.d₀ st.t₀ st.mode ∧
    st.u = middleThirdLeft st.c₀ st.d₀ st.t₀ st.mode ∧
    st.v = middleThirdRight st.c₀ st.d₀ st.t₀ st.mode ∧
    InBullseyeArc st.c₀ st.d₀ st.u st.v (1 + εL) st.δMax st.c st.d ∧
    st.pausePrefix <+: σ ∧
    (st.isPauseStart = true ↔ st.pausePrefix = σ) ∧
    (st.pausePrefix = σ → st.c = st.c₀ ∧ st.d = st.d₀) ∧
    (st.isPauseStart = false → st.mAccL ≤ st.u + (st.v - st.u) / 4 ∧
      st.v - (st.v - st.u) / 4 ≤ st.mAccR) ∧
    (∀ μ : List Bool, st.pausePrefix <+: μ → μ <+: σ → μ ≠ σ →
      (shrinkState εL ε μ).c ≤ st.u ∧ st.v ≤ (shrinkState εL ε μ).d ∧
        (stateClasp εL ε μ.length (shrinkState εL ε μ)).1 ≤ st.mAccL ∧
        st.mAccR ≤ (stateClasp εL ε μ.length (shrinkState εL ε μ)).2 ∧
        (shrinkState εL ε μ).c₀ = st.c₀ ∧ (shrinkState εL ε μ).d₀ = st.d₀ ∧
        (shrinkState εL ε μ).u = st.u ∧ (shrinkState εL ε μ).v = st.v ∧
        (shrinkState εL ε μ).δMax = st.δMax ∧ (shrinkState εL ε μ).t₀ = st.t₀ ∧
        (shrinkState εL ε μ).εCur = st.εCur ∧ (shrinkState εL ε μ).η₀ = st.η₀ ∧
        (shrinkState εL ε μ).mode = st.mode ∧ (shrinkState εL ε μ).phase = st.phase ∧
        (shrinkState εL ε μ).pausePrefix = st.pausePrefix) ∧
    (st.isPauseStart = false →
      (∃ μa : List Bool, st.pausePrefix <+: μa ∧ μa <+: σ ∧ μa ≠ σ ∧
        st.mAccL = (stateClasp εL ε μa.length (shrinkState εL ε μa)).1) ∧
      (∃ μb : List Bool, st.pausePrefix <+: μb ∧ μb <+: σ ∧ μb ≠ σ ∧
        st.mAccR = (stateClasp εL ε μb.length (shrinkState εL ε μb)).2))

private lemma stateInv_nil {εL : ℝ} (hεL : 0 < εL) (ε : ℕ → ℝ) :
    StateInv εL ε [] initShrinkState := by
  refine ⟨by dsimp [initShrinkState]; norm_num, by dsimp [initShrinkState]; linarith,
    by dsimp [initShrinkState]; norm_num, by dsimp [initShrinkState]; norm_num,
    by dsimp [initShrinkState]; norm_num, by dsimp [initShrinkState]; linarith,
    by dsimp [initShrinkState]; norm_num, by dsimp [initShrinkState]; norm_num,
    by dsimp [initShrinkState]; norm_num, by dsimp [initShrinkState]; norm_num,
    by dsimp [initShrinkState]; norm_num, ?_, ?_, ?_, ?_,
    List.prefix_rfl, by simp [initShrinkState], fun _ ↦ ⟨rfl, rfl⟩,
    fun h ↦ Bool.noConfusion h, fun μ h1 h2 hne ↦ ?_,
    fun h ↦ Bool.noConfusion h⟩
  · dsimp [initShrinkState]; rw [modeBounds_false_iff]; norm_num
  · dsimp [initShrinkState]; rw [middleThirdLeft_false]; norm_num
  · dsimp [initShrinkState]; rw [middleThirdRight_false]; norm_num
  · dsimp [initShrinkState]
    exact inBullseyeArc_init (by norm_num) (by norm_num) (by norm_num) (by linarith) (by norm_num)
  · dsimp [initShrinkState] at h1
    exact absurd (prefix_antisymm h2 h1) hne

private lemma stateInv_step_stay {εL : ℝ} {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i)
    {μ : List Bool} (bit : Bool) (ih_inv : StateInv εL ε μ (shrinkState εL ε μ))
    (hstay : stepStay εL ε μ.length (shrinkState εL ε μ) bit) :
    StateInv εL ε (μ ++ [bit]) (shrinkState εL ε (μ ++ [bit])) := by
  let st := shrinkState εL ε μ
  obtain ⟨hcd_μ, hlen_μ, hc₀u, huv, hvd₀, hlen₀, hδMax, hδ_eq, hε_eq, hη₀_nn, hη₀_lt,
    hmode, hu_eq, hv_eq, harc, hpre_p, hpause_iff, _, hacc, hanc, hreal⟩ := ih_inv
  let cap := bullseyeCap st.c₀ st.d₀ st.u st.v (1 + εL) st.δMax
  have hstep_pos : 0 < min cap (ε μ.length / 2) :=
    lt_min (bullseyeCap_pos huv hlen₀ hδMax) (half_pos (hε_pos μ.length))
  obtain ⟨⟨hδL_pos, hδL_le, hδR_pos, hδR_le, hsum_lt⟩, ⟨hcdF, hBF⟩, ⟨hcdT, hBT⟩,
    _, _, harcF, harcT⟩ :=
    bullseyeStep_properties hc₀u huv hvd₀ hlen₀ hδMax harc hstep_pos (min_le_left _ _)
  have hcap_vu : cap ≤ (st.v - st.u) / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hstep_vu : min cap (ε μ.length / 2) ≤ (st.v - st.u) / 4 := (min_le_left _ _).trans hcap_vu
  dsimp only [cap] at hδL_pos hδL_le hδR_pos hδR_le hsum_lt hstep_vu
  let δ := stateDelta εL ε μ.length st
  let a := st.c + δ.1; let b := st.d - δ.2
  let M' := if st.isPauseStart = true then a else max st.mAccL a
  let m' := if st.isPauseStart = true then b else min st.mAccR b
  let c' := if bit = false then st.c - δ.1 else st.c + δ.1
  let d' := if bit = false then st.d - δ.2 else st.d + δ.2
  have harc' := harc
  rw [inBullseyeArc_iff] at harc'
  have ha_ub : a ≤ st.u + (st.v - st.u) / 4 := by
    dsimp only [a, δ, stateDelta]; linarith [harc'.2.1, hδL_le, hstep_vu]
  have hb_lb : st.v - (st.v - st.u) / 4 ≤ b := by
    dsimp only [b, δ, stateDelta]; linarith [harc'.2.2.1, hδR_le, hstep_vu]
  have hcd'_width : c' < d' ∧ d' - c' < 1 + εL := by
    dsimp only [cap] at hcdF hBF hcdT hBT
    dsimp only [c', d', δ, stateDelta, st]
    cases bit
    · exact ⟨sub_pos.mp hcdF, hBF⟩
    · exact ⟨sub_pos.mp hcdT, hBT⟩
  have hM'_ub : M' ≤ st.u + (st.v - st.u) / 4 := by
    by_cases hps : st.isPauseStart = true
    · simp only [M', ite_eq_left hps]; exact ha_ub
    · simp only [M', ite_eq_right hps]; exact max_le (hacc (Bool.eq_false_iff.mpr hps)).1 ha_ub
  have hm'_lb : st.v - (st.v - st.u) / 4 ≤ m' := by
    by_cases hps : st.isPauseStart = true
    · simp only [m', ite_eq_left hps]; exact hb_lb
    · simp only [m', ite_eq_right hps]; exact le_min (hacc (Bool.eq_false_iff.mpr hps)).2 hb_lb
  have harc_new : InBullseyeArc st.c₀ st.d₀ st.u st.v (1 + εL) st.δMax c' d' := by
    dsimp only [c', d', δ, stateDelta]
    dsimp only [stepStay, stateDelta] at hstay
    cases bit with
    | false => exact harcF hstay
    | true => exact harcT hstay
  have hne_pre : st.pausePrefix ≠ μ ++ [bit] := by
    intro heq; have hl := hpre_p.length_le; rw [heq, List.length_append] at hl; simp at hl
  rw [stepShrinkState_stay hstay]
  refine ⟨hcd'_width.1, hcd'_width.2, hc₀u, huv, hvd₀, hlen₀, hδMax, hδ_eq, hε_eq,
    hη₀_nn, hη₀_lt, hmode, hu_eq, hv_eq, harc_new, hpre_p.trans ⟨[bit], rfl⟩,
    ⟨fun h ↦ Bool.noConfusion h, fun h ↦ absurd h hne_pre⟩, fun h ↦ absurd h hne_pre,
    fun _ ↦ ⟨hM'_ub, hm'_lb⟩, fun ν hν₁ hν₂ hνne ↦ ?_, fun _ ↦ ?_⟩
  · have hν_le : ν <+: μ := prefix_of_prefix_snoc_of_ne hν₂ hνne
    by_cases hνμ : ν = μ
    · rw [hνμ]
      refine ⟨harc'.2.1, harc'.2.2.1, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · change a ≤ (if st.isPauseStart = true then a else max st.mAccL a)
        by_cases hps : st.isPauseStart = true
        · rw [ite_eq_left hps]
        · rw [ite_eq_right hps]; exact le_max_right _ _
      · change (if st.isPauseStart = true then b else min st.mAccR b) ≤ b
        by_cases hps : st.isPauseStart = true
        · rw [ite_eq_left hps]
        · rw [ite_eq_right hps]; exact min_le_right _ _
    · obtain ⟨hcν, hdν, haν, hbν, hc₀ν, hd₀ν, huν, hvν, hδν, ht₀ν, hεν, hην, hmν, hpν, hppν⟩ :=
        hanc ν hν₁ hν_le hνμ
      have hps : st.isPauseStart = false := by
        by_contra htrue
        have hpm : st.pausePrefix = μ := hpause_iff.mp (Bool.eq_true_of_not_eq_false htrue)
        rw [hpm] at hν₁
        exact hνμ (prefix_antisymm hν_le hν₁)
      have hM_le : st.mAccL ≤ (if st.isPauseStart = true then a else max st.mAccL a) := by
        rw [ite_eq_right (by simp [hps])]; exact le_max_left _ _
      have hm_le : (if st.isPauseStart = true then b else min st.mAccR b) ≤ st.mAccR := by
        rw [ite_eq_right (by simp [hps])]; exact min_le_left _ _
      exact ⟨hcν, hdν, haν.trans hM_le, hm_le.trans hbν,
        hc₀ν, hd₀ν, huν, hvν, hδν, ht₀ν, hεν, hην, hmν, hpν, hppν⟩
  · constructor
    · by_cases hps : st.isPauseStart = true
      · refine ⟨μ, hpre_p, ⟨[bit], rfl⟩,
          by intro h; have hl := congrArg List.length h; simp at hl, ?_⟩
        dsimp only [M']; rw [ite_eq_left hps]; rfl
      · obtain ⟨⟨μa, hμa₁, hμa₂, _, hμa_eq⟩, _⟩ := hreal (Bool.eq_false_iff.mpr hps)
        rcases le_total st.mAccL a with hle | hge
        · refine ⟨μ, hpre_p, ⟨[bit], rfl⟩,
            by intro h; have hl := congrArg List.length h; simp at hl, ?_⟩
          dsimp only [M']; rw [ite_eq_right hps, max_eq_right hle]; rfl
        · refine ⟨μa, hμa₁, hμa₂.trans ⟨[bit], rfl⟩,
            by intro h; have hl := hμa₂.length_le; rw [h, List.length_append] at hl; simp at hl, ?_⟩
          dsimp only [M']; rw [ite_eq_right hps, max_eq_left hge, hμa_eq]
    · by_cases hps : st.isPauseStart = true
      · refine ⟨μ, hpre_p, ⟨[bit], rfl⟩,
          by intro h; have hl := congrArg List.length h; simp at hl, ?_⟩
        dsimp only [m']; rw [ite_eq_left hps]; rfl
      · obtain ⟨_, ⟨μb, hμb₁, hμb₂, _, hμb_eq⟩⟩ := hreal (Bool.eq_false_iff.mpr hps)
        rcases le_total st.mAccR b with hle | hge
        · refine ⟨μb, hμb₁, hμb₂.trans ⟨[bit], rfl⟩,
            by intro h; have hl := hμb₂.length_le; rw [h, List.length_append] at hl; simp at hl, ?_⟩
          dsimp only [m']; rw [ite_eq_right hps, min_eq_left hle, hμb_eq]
        · refine ⟨μ, hpre_p, ⟨[bit], rfl⟩,
            by intro h; have hl := congrArg List.length h; simp at hl, ?_⟩
          dsimp only [m']; rw [ite_eq_right hps, min_eq_right hge]; rfl

private lemma stateInv_step_exit {εL : ℝ} {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i)
    {n : ℕ} {μ : List Bool} (hμlen : μ.length ≤ n) (bit : Bool)
    (ih : ∀ σ : List Bool, σ.length ≤ n →
      let st := shrinkState εL ε σ; let cl := stateClasp εL ε σ.length st
      StateInv εL ε σ st ∧ st.c ≤ cl.1 ∧ cl.1 < cl.2 ∧ cl.2 ≤ st.d ∧
        cl.1 - st.c < ε σ.length ∧ st.d - cl.2 < ε σ.length)
    (hexit : ¬ stepStay εL ε μ.length (shrinkState εL ε μ) bit) :
    StateInv εL ε (μ ++ [bit]) (shrinkState εL ε (μ ++ [bit])) := by
  let st := shrinkState εL ε μ
  obtain ⟨hcd_μ, hlen_μ, hc₀u, huv, hvd₀, hlen₀, hδMax, hδ_eq, hε_eq, hη₀_nn, hη₀_lt,
    hmode, hu_eq, hv_eq, harc, hpre_p, hpause_iff, hpause_eq, hacc, hanc, _⟩ := (ih μ hμlen).1
  let cap := bullseyeCap st.c₀ st.d₀ st.u st.v (1 + εL) st.δMax
  have hstep_pos : 0 < min cap (ε μ.length / 2) :=
    lt_min (bullseyeCap_pos huv hlen₀ hδMax) (half_pos (hε_pos μ.length))
  obtain ⟨⟨hδL_pos, hδL_le, hδR_pos, hδR_le, hsum_lt⟩, ⟨hcdF, hBF⟩, ⟨hcdT, hBT⟩, _⟩ :=
    bullseyeStep_properties hc₀u huv hvd₀ hlen₀ hδMax harc hstep_pos (min_le_left _ _)
  have hcap_vu : cap ≤ (st.v - st.u) / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hstep_vu : min cap (ε μ.length / 2) ≤ (st.v - st.u) / 4 := (min_le_left _ _).trans hcap_vu
  dsimp only [cap] at hδL_pos hδL_le hδR_pos hδR_le hsum_lt hstep_vu
  let δ := stateDelta εL ε μ.length st
  let a := st.c + δ.1; let b := st.d - δ.2
  let M' := if st.isPauseStart = true then a else max st.mAccL a
  let m' := if st.isPauseStart = true then b else min st.mAccR b
  let c' := if bit = false then st.c - δ.1 else st.c + δ.1
  let d' := if bit = false then st.d - δ.2 else st.d + δ.2
  have harc' := harc
  rw [inBullseyeArc_iff] at harc'
  have ha_ub : a ≤ st.u + (st.v - st.u) / 4 := by
    dsimp only [a, δ, stateDelta]; linarith [harc'.2.1, hδL_le, hstep_vu]
  have hb_lb : st.v - (st.v - st.u) / 4 ≤ b := by
    dsimp only [b, δ, stateDelta]; linarith [harc'.2.2.1, hδR_le, hstep_vu]
  have hcd'_width : c' < d' ∧ d' - c' < 1 + εL := by
    dsimp only [cap] at hcdF hBF hcdT hBT
    dsimp only [c', d', δ, stateDelta, st]
    cases bit
    · exact ⟨sub_pos.mp hcdF, hBF⟩
    · exact ⟨sub_pos.mp hcdT, hBT⟩
  have hc'_le_ub : c' ≤ st.u + (st.v - st.u) / 4 := by
    dsimp only [c', δ, stateDelta, st]
    cases bit with
    | false => simp only [↓reduceIte]; linarith [harc'.2.1, hδL_pos]
    | true => simp only [Bool.true_eq_false, ↓reduceIte]; linarith [harc'.2.1, hδL_le, hstep_vu]
  have hd'_ge_lb : st.v - (st.v - st.u) / 4 ≤ d' := by
    dsimp only [d', δ, stateDelta, st]
    cases bit with
    | false => simp only [↓reduceIte]; linarith [harc'.2.2.1, hδR_le, hstep_vu]
    | true => simp only [Bool.true_eq_false, ↓reduceIte]; linarith [harc'.2.2.1, hδR_pos]
  have hM'_ub : M' ≤ st.u + (st.v - st.u) / 4 := by
    by_cases hps : st.isPauseStart = true
    · simp only [M', ite_eq_left hps]; exact ha_ub
    · simp only [M', ite_eq_right hps]; exact max_le (hacc (Bool.eq_false_iff.mpr hps)).1 ha_ub
  have hm'_lb : st.v - (st.v - st.u) / 4 ≤ m' := by
    by_cases hps : st.isPauseStart = true
    · simp only [m', ite_eq_left hps]; exact hb_lb
    · simp only [m', ite_eq_right hps]; exact le_min (hacc (Bool.eq_false_iff.mpr hps)).2 hb_lb
  have hMm_anc : ∀ ν, st.pausePrefix <+: ν → ν <+: μ ++ [bit] → ν ≠ μ ++ [bit] →
      (stateClasp εL ε ν.length (shrinkState εL ε ν)).1 ≤ M' ∧
        m' ≤ (stateClasp εL ε ν.length (shrinkState εL ε ν)).2 := by
    intro ν hν₁ hν₂ hνne
    have hν_le : ν <+: μ := prefix_of_prefix_snoc_of_ne hν₂ hνne
    by_cases hνμ : ν = μ
    · rw [hνμ]
      change a ≤ M' ∧ m' ≤ b
      by_cases hps : st.isPauseStart = true
      · simp only [M', m', ite_eq_left hps]; exact ⟨le_rfl, le_rfl⟩
      · simp only [M', m', ite_eq_right hps]; exact ⟨le_max_right _ _, min_le_right _ _⟩
    · obtain ⟨_, _, haν, hbν, _⟩ := hanc ν hν₁ hν_le hνμ
      have hps : st.isPauseStart = false := by
        by_contra htrue
        have hpm : st.pausePrefix = μ := hpause_iff.mp (Bool.eq_true_of_not_eq_false htrue)
        rw [hpm] at hν₁
        exact hνμ (prefix_antisymm hν_le hν₁)
      have hnt : st.isPauseStart ≠ true := Bool.false_ne_true ∘ hps.symm.trans
      simp only [M', m', ite_eq_right hnt]
      exact ⟨haν.trans (le_max_left _ _), (min_le_left _ _).trans hbν⟩
  have hpre_ne : st.pausePrefix ≠ μ ++ [bit] := by
    intro heq; have hl := hpre_p.length_le; rw [heq, List.length_append] at hl; simp at hl
  have hst_len : st.pausePrefix.length ≤ n := hpre_p.length_le.trans hμlen
  have hM₀ : (shrinkState εL ε st.pausePrefix).c ≤ M' := by
    obtain ⟨ha0, _⟩ := hMm_anc st.pausePrefix List.prefix_rfl (hpre_p.trans ⟨[bit], rfl⟩) hpre_ne
    exact (ih st.pausePrefix hst_len).2.1.trans ha0
  have hm₀ : m' ≤ (shrinkState εL ε st.pausePrefix).d := by
    obtain ⟨_, hb0⟩ := hMm_anc st.pausePrefix List.prefix_rfl (hpre_p.trans ⟨[bit], rfl⟩) hpre_ne
    exact hb0.trans (ih st.pausePrefix hst_len).2.2.2.1
  have hbounds_end := prefix_endpoint_bounds_of_clasps
    (c := fun ν ↦ (shrinkState εL ε ν).c) (d := fun ν ↦ (shrinkState εL ε ν).d)
    (a := fun ν ↦ (stateClasp εL ε ν.length (shrinkState εL ε ν)).1)
    (b := fun ν ↦ (stateClasp εL ε ν.length (shrinkState εL ε ν)).2)
    (hpre_p.trans ⟨[bit], rfl⟩) hpre_ne
    (fun ν _ hν₂ hνne ↦ (ih ν (by
      have hle := (prefix_of_prefix_snoc_of_ne hν₂ hνne).length_le; exact hle.trans hμlen)).2.1)
    (fun ν _ hν₂ hνne ↦ (ih ν (by
      have hle := (prefix_of_prefix_snoc_of_ne hν₂ hνne).length_le; exact hle.trans hμlen)).2.2.2.1)
    (fun ν _ _ ↦ stepShrinkState_c_false εL ε ν)
    (fun ν _ _ ↦ stepShrinkState_d_false εL ε ν)
    (fun ν _ _ ↦ stepShrinkState_c_true εL ε ν)
    (fun ν _ _ ↦ stepShrinkState_d_true εL ε ν)
    hM₀ hm₀ hMm_anc
  have hst_p := (ih st.pausePrefix hst_len).1
  have hM_lo₀ : st.c₀ ≤ M' ∧ m' ≤ st.d₀ := by
    by_cases hpm : st.pausePrefix = μ
    · obtain ⟨hc_eq, hd_eq⟩ := hpause_eq hpm
      rw [hpm] at hM₀ hm₀
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨_, _, _, _, hc₀p, hd₀p, _, _, _, _, _, _, _, _, hpp_p⟩ :=
        hanc st.pausePrefix List.prefix_rfl hpre_p hpm
      have hp_eq := hst_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpp_p
      exact ⟨by linarith, by linarith⟩
  have hM_lo' : c' ≤ M' := by
    rw [show c' = (shrinkState εL ε (μ ++ [bit])).c from (shrinkState_snoc_c_raw εL ε μ bit).symm]
    exact hbounds_end.1
  have hm_hi' : m' ≤ d' := by
    rw [show d' = (shrinkState εL ε (μ ++ [bit])).d from (shrinkState_snoc_d_raw εL ε μ bit).symm]
    exact hbounds_end.2
  have hexit' : ¬ ((if bit = false then st.c - δ.1 else st.c + δ.1) ≤ st.u ∧
      st.v ≤ (if bit = false then st.d - δ.2 else st.d + δ.2)) := by
    simpa [stepStay, δ] using hexit
  obtain ⟨hmode_raw, _, hη_raw_nn, hη_raw_hi⟩ := rawPostExit_bounds hmode hη₀_nn hδMax
    hM_lo₀.1 hM_lo' (hu_eq ▸ hv_eq ▸ hM'_ub) (hu_eq ▸ hv_eq ▸ hm'_lb) hm_hi' hM_lo₀.2
    (hu_eq ▸ hv_eq ▸ hc'_le_ub) (hu_eq ▸ hv_eq ▸ hd'_ge_lb) (hu_eq ▸ hv_eq ▸ hexit')
  rw [← hu_eq, ← hv_eq] at hmode_raw hη_raw_nn hη_raw_hi
  have hη_raw_lt : rawPostExitWiggle st.mode st.u st.v c' d' st.η₀ st.δMax < st.εCur := by linarith
  by_cases hphase : exitRetraceLt εL ε μ.length st bit
  · obtain ⟨hc, hd, hc₀, hd₀, hu, hv, hδM, ht₀, hεC, hη₀, hmd, hps, hph, hpp⟩ :=
      stepShrinkState_exit_lt_fields hexit hphase
    have hmode₁ : ModeBounds c' d' d' false :=
      (modeBounds_false_iff _ _ _).mpr ⟨hcd'_width.1, le_rfl⟩
    obtain ⟨hcu₁, huv₁, hvd₁, _, _, _⟩ := middleThird_bounds hmode₁
    have hε₁_eq : st.εCur / 2 = (1 / 2 : ℝ) ^ (st.phase + 1) := by rw [hε_eq, pow_succ]; ring
    have hε₁_pos : (0 : ℝ) < st.εCur / 2 := by
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ (st.phase + 1) := by positivity
      linarith
    have hδ₁_pos : 0 < (st.εCur / 2) / 2 := half_pos hε₁_pos
    dsimp only [StateInv]
    rw [hc, hd, hc₀, hd₀, hu, hv, hδM, ht₀, hεC, hη₀, hmd, hps, hph, hpp]
    dsimp only [c', d', δ, st] at hcd'_width hcu₁ huv₁ hvd₁
    exact ⟨hcd'_width.1, hcd'_width.2, hcu₁, huv₁, hvd₁, hcd'_width.2, hδ₁_pos, by ring,
      hε₁_eq, le_rfl, hε₁_pos, hmode₁, rfl, rfl,
      inBullseyeArc_init hcu₁ huv₁ hvd₁ hcd'_width.2 hδ₁_pos, List.prefix_rfl, by simp,
      fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ Bool.noConfusion h,
      fun ν h1 h2 hne ↦ absurd (prefix_antisymm h2 h1) hne, fun h ↦ Bool.noConfusion h⟩
  · obtain ⟨hc, hd, hc₀, hd₀, hu, hv, hδM, ht₀, hεC, hη₀, hmd, hps, hph, hpp⟩ :=
      stepShrinkState_exit_ge_fields hexit hphase
    obtain ⟨hcu₁, huv₁, hvd₁, _, _, _⟩ := middleThird_bounds hmode_raw
    have hδ₁_pos : 0 < (st.εCur - rawPostExitWiggle st.mode st.u st.v c' d' st.η₀ st.δMax) / 2 :=
      half_pos (sub_pos.mpr hη_raw_lt)
    dsimp only [StateInv]
    rw [hc, hd, hc₀, hd₀, hu, hv, hδM, ht₀, hεC, hη₀, hmd, hps, hph, hpp]
    dsimp only [c', d', M', m', δ, st] at hcd'_width hcu₁ huv₁ hvd₁ hmode_raw hη_raw_nn hη_raw_lt
    exact ⟨hcd'_width.1, hcd'_width.2, hcu₁, huv₁, hvd₁, hcd'_width.2, hδ₁_pos, rfl,
      hε_eq, hη_raw_nn, hη_raw_lt, hmode_raw, rfl, rfl,
      inBullseyeArc_init hcu₁ huv₁ hvd₁ hcd'_width.2 hδ₁_pos, List.prefix_rfl, by simp,
      fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ Bool.noConfusion h,
      fun ν h1 h2 hne ↦ absurd (prefix_antisymm h2 h1) hne, fun h ↦ Bool.noConfusion h⟩

/-- Simultaneous induction establishing `StateInv εL ε σ (shrinkState εL ε σ)` together with
strict clasp ordering `c ≤ a < b ≤ d` and clasp-displacement bounds `< ε σ.length`. -/
theorem stateInv_and_step_bounds {εL : ℝ} (hεL : 0 < εL)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) :
    ∀ n : ℕ, ∀ σ : List Bool, σ.length ≤ n →
      let st := shrinkState εL ε σ; let cl := stateClasp εL ε σ.length st
      StateInv εL ε σ st ∧ st.c ≤ cl.1 ∧ cl.1 < cl.2 ∧ cl.2 ≤ st.d ∧
        cl.1 - st.c < ε σ.length ∧ st.d - cl.2 < ε σ.length := by
  intro n
  induction n with
  | zero =>
      intro σ hlen
      obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      rw [shrinkState_nil]
      have hinit : StateInv εL ε [] initShrinkState := stateInv_nil hεL ε
      have harc0 : InBullseyeArc (0 : ℝ) 1 (1 / 3) (2 / 3) (1 + εL) (1 / 2) 0 1 := by
        simpa [initShrinkState] using hinit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hcap : 0 < bullseyeCap (0 : ℝ) 1 (1 / 3) (2 / 3) (1 + εL) (1 / 2) :=
        bullseyeCap_pos (by norm_num) (by linarith) (by norm_num)
      have hstep : 0 < min (bullseyeCap (0 : ℝ) 1 (1 / 3) (2 / 3) (1 + εL) (1 / 2)) (ε 0 / 2) :=
        lt_min hcap (half_pos (hε_pos 0))
      obtain ⟨⟨hδL_pos, hδL_le, hδR_pos, hδR_le, hsum_lt⟩, _⟩ :=
        bullseyeStep_properties (by norm_num) (by norm_num) (by norm_num) (by linarith)
          (by norm_num) harc0 hstep (min_le_left _ _)
      have hlt : min (bullseyeCap (0 : ℝ) 1 (1 / 3) (2 / 3) (1 + εL) (1 / 2)) (ε 0 / 2) < ε 0 :=
        (min_le_right _ _).trans_lt (half_lt_self (hε_pos 0))
      dsimp only [stateClasp, stateDelta, initShrinkState]
      rw [List.length_nil]
      exact ⟨hinit, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  | succ n ih =>
      intro σ hlen
      cases σ using List.reverseRecOn with
      | nil => exact ih [] (Nat.zero_le _)
      | append_singleton μ bit =>
          have hμlen : μ.length ≤ n := by
            rw [List.length_append, List.length_singleton] at hlen; omega
          have hinv_next : StateInv εL ε (μ ++ [bit]) (shrinkState εL ε (μ ++ [bit])) := by
            by_cases hstay : stepStay εL ε μ.length (shrinkState εL ε μ) bit
            · exact stateInv_step_stay hε_pos bit (ih μ hμlen).1 hstay
            · exact stateInv_step_exit hε_pos hμlen bit ih hstay
          obtain ⟨_, _, hc₀u', huv', hvd₀', hlen₀', hδMax', _, _, _, _, _, _, _, harc', _⟩ :=
            id hinv_next
          let st' := shrinkState εL ε (μ ++ [bit])
          let cap' := bullseyeCap st'.c₀ st'.d₀ st'.u st'.v (1 + εL) st'.δMax
          have hstep' : 0 < min cap' (ε (μ ++ [bit]).length / 2) :=
            lt_min (bullseyeCap_pos huv' hlen₀' hδMax') (half_pos (hε_pos _))
          obtain ⟨⟨hδL', hδL_le', hδR', hδR_le', hsum'⟩, _⟩ :=
            bullseyeStep_properties hc₀u' huv' hvd₀' hlen₀' hδMax' harc' hstep' (min_le_left _ _)
          have hlt' : min cap' (ε (μ ++ [bit]).length / 2) < ε (μ ++ [bit]).length :=
            (min_le_right _ _).trans_lt (half_lt_self (hε_pos _))
          dsimp only [stateClasp, stateDelta]
          exact ⟨hinv_next, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Construction and Basic Bounds of `smallDisplacementBingTree` -/

/-- Explicit small-displacement shrinking `BingTree` for any positive domain-length tolerance `εL`
and positive clasp-displacement budget `ε : ℕ → ℝ`. -/
noncomputable def smallDisplacementBingTree
    {εL : ℝ} (hεL : 0 < εL) {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) : BingTree :=
  let c : List Bool → ℝ := fun σ ↦ (shrinkState εL ε σ).c
  let d : List Bool → ℝ := fun σ ↦ (shrinkState εL ε σ).d
  let a : List Bool → ℝ := fun σ ↦ (stateClasp εL ε σ.length (shrinkState εL ε σ)).1
  let b : List Bool → ℝ := fun σ ↦ (stateClasp εL ε σ.length (shrinkState εL ε σ)).2
  ofEndpoints c d a b (shrinkState_nil_c εL ε) (shrinkState_nil_d εL ε)
    (fun σ ↦ (stateInv_and_step_bounds hεL hε_pos σ.length σ le_rfl).2.1)
    (fun σ ↦ (stateInv_and_step_bounds hεL hε_pos σ.length σ le_rfl).2.2.1)
    (fun σ ↦ (stateInv_and_step_bounds hεL hε_pos σ.length σ le_rfl).2.2.2.1)
    (fun σ ↦ stepShrinkState_c_false εL ε σ)
    (fun σ ↦ stepShrinkState_d_false εL ε σ)
    (fun σ ↦ stepShrinkState_c_true εL ε σ)
    (fun σ ↦ stepShrinkState_d_true εL ε σ)

/-- Left domain endpoint of `smallDisplacementBingTree` equals `(shrinkState εL ε σ).c`. -/
theorem smallDisplacementBingTree_c_eq {εL : ℝ} (hεL : 0 < εL)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) (σ : List Bool) :
    (smallDisplacementBingTree hεL hε_pos).c σ = (shrinkState εL ε σ).c :=
  congrFun (ofEndpoints_c _ _ _ _ _ _ _ _ _ _ _ _ _) σ

/-- Right domain endpoint of `smallDisplacementBingTree` equals `(shrinkState εL ε σ).d`. -/
theorem smallDisplacementBingTree_d_eq {εL : ℝ} (hεL : 0 < εL)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) (σ : List Bool) :
    (smallDisplacementBingTree hεL hε_pos).d σ = (shrinkState εL ε σ).d :=
  congrFun (ofEndpoints_d _ _ _ _ _ _ _ _ _ _ _ _ _) σ

/-- Left clasp point of `smallDisplacementBingTree` equals `(stateClasp ...).1`. -/
theorem smallDisplacementBingTree_a_eq {εL : ℝ} (hεL : 0 < εL)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) (σ : List Bool) :
    (smallDisplacementBingTree hεL hε_pos).a σ =
      (stateClasp εL ε σ.length (shrinkState εL ε σ)).1 :=
  congrFun (ofEndpoints_a _ _ _ _ _ _ _ _ _ _ _ _ _) σ

/-- Right clasp point of `smallDisplacementBingTree` equals `(stateClasp ...).2`. -/
theorem smallDisplacementBingTree_b_eq {εL : ℝ} (hεL : 0 < εL)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) (σ : List Bool) :
    (smallDisplacementBingTree hεL hε_pos).b σ =
      (stateClasp εL ε σ.length (shrinkState εL ε σ)).2 :=
  congrFun (ofEndpoints_b _ _ _ _ _ _ _ _ _ _ _ _ _) σ

/-- Every domain interval of `smallDisplacementBingTree hεL hε_pos` has length strictly less than
`1 + εL`. -/
theorem smallDisplacementBingTree_domain_length_lt
    {εL : ℝ} (hεL : 0 < εL) {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) (σ : List Bool) :
    |(smallDisplacementBingTree hεL hε_pos).d σ -
        (smallDisplacementBingTree hεL hε_pos).c σ| < 1 + εL := by
  obtain ⟨hcd, hlen, _⟩ := (stateInv_and_step_bounds hεL hε_pos σ.length σ le_rfl).1
  rw [smallDisplacementBingTree_d_eq, smallDisplacementBingTree_c_eq,
    abs_of_pos (sub_pos.mpr hcd)]
  exact hlen

/-- Every clasp displacement of `smallDisplacementBingTree hεL hε_pos` at string `σ` is strictly
less than `ε σ.length`. -/
theorem smallDisplacementBingTree_clasp_displacement_lt
    {εL : ℝ} (hεL : 0 < εL) {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) (σ : List Bool) :
    |(smallDisplacementBingTree hεL hε_pos).a σ -
        (smallDisplacementBingTree hεL hε_pos).c σ| < ε σ.length ∧
      |(smallDisplacementBingTree hεL hε_pos).d σ -
        (smallDisplacementBingTree hεL hε_pos).b σ| < ε σ.length := by
  obtain ⟨_, hca, _, hbd, ha_lt, hb_lt⟩ := stateInv_and_step_bounds hεL hε_pos σ.length σ le_rfl
  rw [smallDisplacementBingTree_a_eq, smallDisplacementBingTree_c_eq,
    smallDisplacementBingTree_d_eq, smallDisplacementBingTree_b_eq,
    abs_of_nonneg (sub_nonneg.mpr hca), abs_of_nonneg (sub_nonneg.mpr hbd)]
  exact ⟨ha_lt, hb_lt⟩

end BingTree

end Papers.arxiv_2209_07630
