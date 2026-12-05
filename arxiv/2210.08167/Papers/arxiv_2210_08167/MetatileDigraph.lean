module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "Combinations without
   specified separations", arXiv:2210.08167, https://arxiv.org/abs/2210.08167, DOI:
   https://doi.org/10.22049/CCO.2024.29370.1959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08167.Metatiles

/-!
# Metatile Generating Digraph and $(l, 1, r)$-Comb Walks (`arXiv:2210.08167`)

Formalizes the metatile generating directed pseudograph (states, transitions, arc length
contributions, first-return walks, and covered-cell invariants), proves positivity of first-return
walk lengths (`one_le_walkLength_of_isFirstReturnWalk`), and classifies all first-return walks for
$(l, 1, r)$-combs.

## Main declarations

- **Digraph states and transitions**: `TileStep`, `MetatileState`, `combMask`,
  `MetatileState.stepSquare`, `MetatileState.stepComb`, `nextState`, `stepLength`, `stepCombs`.
- **Walks and covered-cell invariant**: `walkState`, `walkLengthFrom`, `walkLength`, `walkCombs`,
  `IsFirstReturnWalk`, `MetatileWalk`, `length_nextState_le`,
  `one_le_walkLength_of_isFirstReturnWalk`, `tileCells`, `stateCovered`, `stateCovered_nextState`.
- **$(l, 1, r)$-comb examples**: `metatileWalk_eq_of_l1r`, `isFirstReturnWalk_l1r_examples`.

## Source correspondence

Source file: `Comb_01.tex` (`arXiv:2210.08167`):
- Section 3, lines 310–333, 355–384 (`TileStep`, `MetatileState`, `nextState`, `stepLength`,
  `IsFirstReturnWalk`, `MetatileWalk`, `metatileWalk_eq_of_l1r`, `isFirstReturnWalk_l1r_examples`).
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

/-! ### Digraph States, Bit Masks, and Transitions -/

section DigraphDefs

/-- Action along an arc of the metatile generating digraph: place a square `S` or a comb `C`. -/
inductive TileStep : Type | square | comb deriving DecidableEq, Repr

/-- Node of the metatile generating digraph: `zero` or trimmed `bits` starting with `false` and
ending with `true`. -/
inductive MetatileState : Type
  | zero
  | nonempty (bits : List Bool) (hhead : bits.head? = some false)
      (hlast : bits.getLast? = some true)
  deriving DecidableEq

/-- Number of digits `d` in a node label (`0` at `zero`, `bits.length` otherwise). -/
def MetatileState.length : MetatileState → ℕ | .zero => 0 | .nonempty bs _ _ => bs.length

@[simp] theorem MetatileState.length_zero : MetatileState.zero.length = 0 := by rfl
@[simp] theorem MetatileState.length_nonempty (b : List Bool) (hh hl) :
    (MetatileState.nonempty b hh hl).length = b.length := by rfl

/-- `0`-indexed binary occupancy mask of a comb `C`. -/
def combMask (C : Comb) : List Bool := (List.range C.length).map (fun i ↦ decide (i ∈ C.cells))

/-- Definitional unfolding of `combMask`. -/
theorem combMask_def (C : Comb) :
    combMask C = (List.range C.length).map (fun i ↦ decide (i ∈ C.cells)) := by rfl

@[simp] theorem length_combMask (C : Comb) : (combMask C).length = C.length := by simp [combMask]

theorem getElem?_combMask (C : Comb) (i : ℕ) :
    (combMask C)[i]? = if i < C.length then some (decide (i ∈ C.cells)) else none := by
  by_cases hi : i < C.length
  · rw [combMask, List.getElem?_map, List.getElem?_range hi, ite_eq_left_iff.mpr (by omega)]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), ite_eq_right_iff.mpr (by omega)]

theorem combMask_zero (C : Comb) : (combMask C)[0]? = some true := by
  rw [getElem?_combMask, ite_eq_left_iff.mpr (fun h ↦ (h C.length_pos).elim)]
  simp [C.zero_mem_cells]

theorem getLast?_combMask (C : Comb) : (combMask C).getLast? = some true := by
  rw [List.getLast?_eq_getElem?, length_combMask, getElem?_combMask,
    ite_eq_left_iff.mpr (fun h ↦ (h (Nat.sub_lt C.length_pos Nat.one_pos)).elim)]
  simp [C.length_sub_one_mem_cells]

private def dropTrue : List Bool → List Bool | true :: xs => dropTrue xs | xs => xs

private lemma dropTrue_sublist (bs : List Bool) : (dropTrue bs).Sublist bs := by
  induction bs with | nil => exact .refl _ | cons b _ ih =>
    cases b <;> [exact .refl _; exact ih.trans (List.sublist_cons_self _ _)]

private lemma head?_dropTrue {bs : List Bool} (hne : dropTrue bs ≠ []) :
    (dropTrue bs).head? = some false := by
  induction bs with | nil => exact (hne rfl).elim | cons b _ ih => cases b <;> [rfl; exact ih hne]

private lemma getLast?_dropTrue {bs : List Bool} (hne : dropTrue bs ≠ []) :
    (dropTrue bs).getLast? = bs.getLast? := by
  induction bs with | nil => exact (hne rfl).elim | cons b tl ih =>
    cases b with | false => rfl | true =>
      have htl : tl ≠ [] := fun h ↦ by subst h; exact hne rfl
      rw [dropTrue, ih hne]; cases tl with
      | nil => exact (htl rfl).elim | cons _ _ => exact (List.getLast?_cons_cons).symm

private lemma getElem?_lt_dropTrue {bs : List Bool} {i : ℕ}
    (hi : i < bs.length - (dropTrue bs).length) : bs[i]? = some true := by
  induction bs generalizing i with | nil => simp at hi | cons b tl ih =>
    cases b with | false => simp [dropTrue] at hi | true =>
      cases i with | zero => rfl | succ _ =>
        have := (dropTrue_sublist tl).length_le
        simp only [dropTrue, List.length_cons] at hi; exact ih (by omega)

private lemma getElem?_dropTrue_add {bs : List Bool} (k : ℕ) :
    (dropTrue bs)[k]? = bs[(bs.length - (dropTrue bs).length) + k]? := by
  induction bs with | nil => simp [dropTrue] | cons b tl ih =>
    cases b with | false => simp [dropTrue] | true =>
      have := (dropTrue_sublist tl).length_le
      simp only [dropTrue, List.length_cons] at ih ⊢
      rw [show tl.length + 1 - (dropTrue tl).length + k =
        (tl.length - (dropTrue tl).length + k) + 1 by omega]; exact ih

private def stateOfBits (bs : List Bool) (hlast : bs.getLast? = some true) : MetatileState :=
  let t := dropTrue bs
  if h : t = [] then .zero else .nonempty t (head?_dropTrue h) (hlast ▸ getLast?_dropTrue h)

private lemma length_stateOfBits (bs : List Bool) (hl : bs.getLast? = some true) :
    (stateOfBits bs hl).length = (dropTrue bs).length := by
  dsimp [stateOfBits]; split_ifs with h <;> simp [h]

private lemma stateOfBits_eq_zero {bs : List Bool} {hl : bs.getLast? = some true}
    (h : dropTrue bs = []) : stateOfBits bs hl = .zero := by
  dsimp [stateOfBits]; simp only [h, ↓reduceDIte]

private lemma stateOfBits_eq_nonempty {bs t : List Bool} {hl : bs.getLast? = some true}
    (hh : t.head? = some false) (hl' : t.getLast? = some true) (h : dropTrue bs = t)
    (ht : t ≠ []) : stateOfBits bs hl = .nonempty t hh hl' := by
  dsimp [stateOfBits]; split_ifs with h0 <;> [exact (ht (h ▸ h0)).elim; simp only [h]]

private lemma stateOfBits_cons_true {tl : List Bool}
    (htl : (true :: tl).getLast? = some true) (htl' : tl.getLast? = some true) :
    stateOfBits tl htl' = stateOfBits (true :: tl) htl := by
  by_cases h : dropTrue tl = []
  · rw [stateOfBits_eq_zero h, stateOfBits_eq_zero (show dropTrue (true :: tl) = [] from h)]
  · have hh := head?_dropTrue h; have hl' := htl' ▸ getLast?_dropTrue h
    rw [stateOfBits_eq_nonempty hh hl' rfl h,
      stateOfBits_eq_nonempty hh hl' (show dropTrue (true :: tl) = dropTrue tl from rfl) h]

private lemma length_stateOfBits_le {bs : List Bool} (hl : bs.getLast? = some true)
    (h0 : bs[0]? = some true) : (stateOfBits bs hl).length ≤ bs.length - 1 := by
  rw [length_stateOfBits]; cases bs with | nil => simp at h0 | cons _ tl =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; subst h0
    simpa [dropTrue] using (dropTrue_sublist tl).length_le

private lemma stateOfBits_tail_props {bits : List Bool} (hh : bits.head? = some false)
    (hl : bits.getLast? = some true) : bits.tail.getLast? = some true := by
  cases bits with | nil => simp at hh | cons _ tl =>
    cases tl with | nil => simp_all | cons _ _ => simpa using hl

/-- Transition from a node `s` upon adding a unit square `S`. -/
def MetatileState.stepSquare : MetatileState → MetatileState
  | .zero => .zero
  | .nonempty bits hh hl => stateOfBits bits.tail (stateOfBits_tail_props hh hl)

@[simp] theorem MetatileState.stepSquare_zero : MetatileState.zero.stepSquare = .zero := by rfl

/-- Stepping by a unit square from a non-zero node strictly decreases the label length. -/
theorem MetatileState.length_stepSquare_lt {s : MetatileState} (hs : s ≠ .zero) :
    s.stepSquare.length < s.length := by
  cases s with
  | zero => exact (hs rfl).elim
  | nonempty bs hh _ =>
    have hpos : 0 < bs.length := by cases bs with | nil => simp at hh | cons _ _ => simp
    dsimp [MetatileState.stepSquare]
    rw [length_stateOfBits]
    have hsub := (dropTrue_sublist bs.tail).length_le
    simp only [List.length_tail] at hsub
    simp only [MetatileState.length_nonempty]; omega

private lemma orBits_getLast?_eq_true (C : Comb) (bits : List Bool)
    (hl : bits.getLast? = some true) :
    ((List.range (max bits.length C.length)).map
      (fun i ↦ bits[i]?.getD false || (combMask C)[i]?.getD false)).getLast? = some true := by
  set M := max bits.length C.length
  have hM : 0 < M := lt_of_lt_of_le C.length_pos (le_max_right _ _)
  rw [List.getLast?_eq_getElem?, List.length_map, List.length_range, List.getElem?_map,
    List.getElem?_range (Nat.sub_lt hM Nat.one_pos)]
  simp only [Option.map_some, Option.some.injEq, Bool.or_eq_true]
  by_cases hle : bits.length ≤ C.length
  · refine Or.inr ?_; rw [show M = C.length from max_eq_right hle, getElem?_combMask]
    simp [Nat.sub_lt C.length_pos Nat.one_pos, C.length_sub_one_mem_cells]
  · refine Or.inl ?_
    rw [List.getLast?_eq_getElem?, show bits.length = M from (max_eq_left (by omega)).symm] at hl
    cases hget : bits[M - 1]? with | none => rw [hget] at hl; simp at hl | some _ =>
      rw [hget] at hl; simp only [Option.some.injEq] at hl; subst hl; rfl

/-- Transition from a node `s` upon adding a comb `C`. -/
def MetatileState.stepComb (C : Comb) : MetatileState → MetatileState
  | .zero => stateOfBits (combMask C) (getLast?_combMask C)
  | .nonempty bits _ hl =>
    let orBits := (List.range (max bits.length C.length)).map
      (fun i ↦ bits[i]?.getD false || (combMask C)[i]?.getD false)
    stateOfBits orBits (orBits_getLast?_eq_true C bits hl)

/-- Next node in the metatile digraph for tile step `a : TileStep`. -/
def nextState (C : Comb) (s : MetatileState) : TileStep → MetatileState
  | .square => s.stepSquare | .comb => s.stepComb C

/-- Definitional unfolding of `nextState`. -/
theorem nextState_def (C : Comb) (s : MetatileState) (a : TileStep) :
    nextState C s a = match a with | .square => s.stepSquare | .comb => s.stepComb C := by rfl

@[simp] theorem nextState_square (C : Comb) (s : MetatileState) :
    nextState C s .square = s.stepSquare := by rfl
@[simp] theorem nextState_comb (C : Comb) (s : MetatileState) :
    nextState C s .comb = s.stepComb C := by rfl

/-- Length contribution of the arc leaving `s` labeled by `a : TileStep`. -/
def stepLength (C : Comb) (s : MetatileState) : TileStep → ℕ
  | .square => match s with | .zero => 1 | .nonempty _ _ _ => 0
  | .comb => match s with | .zero => C.length | .nonempty bits _ _ => C.length - bits.length

/-- Definitional unfolding of `stepLength`. -/
theorem stepLength_def (C : Comb) (s : MetatileState) (a : TileStep) :
    stepLength C s a = match a with
      | .square => match s with | .zero => 1 | .nonempty _ _ _ => 0
      | .comb => match s with | .zero => C.length | .nonempty bits _ _ => C.length - bits.length :=
  by rfl

@[simp] theorem stepLength_zero_square (C : Comb) : stepLength C .zero .square = 1 := by rfl
@[simp] theorem stepLength_zero_comb (C : Comb) : stepLength C .zero .comb = C.length := by rfl
@[simp] theorem stepLength_nonempty_square (C : Comb) (bs : List Bool) (hh hl) :
    stepLength C (.nonempty bs hh hl) .square = 0 := by rfl
@[simp] theorem stepLength_nonempty_comb (C : Comb) (bs : List Bool) (hh hl) :
    stepLength C (.nonempty bs hh hl) .comb = C.length - bs.length := by rfl

/-- Number of combs contributed by step `a : TileStep`. -/
def stepCombs : TileStep → ℕ | .square => 0 | .comb => 1

/-- Definitional unfolding of `stepCombs`. -/
theorem stepCombs_def (a : TileStep) :
    stepCombs a = match a with | .square => 0 | .comb => 1 := by rfl

@[simp] theorem stepCombs_square : stepCombs .square = 0 := by rfl
@[simp] theorem stepCombs_comb : stepCombs .comb = 1 := by rfl

/-- State reached after following `steps` starting from `s`. -/
def walkState (C : Comb) (s : MetatileState) : List TileStep → MetatileState
  | [] => s | a :: rest => walkState C (nextState C s a) rest

@[simp] theorem walkState_nil (C : Comb) (s : MetatileState) : walkState C s [] = s := by rfl
@[simp] theorem walkState_cons (C : Comb) (s : MetatileState) (a : TileStep)
    (rest : List TileStep) :
    walkState C s (a :: rest) = walkState C (nextState C s a) rest := by rfl

/-- Total arc length contribution of `steps` starting from `s`. -/
def walkLengthFrom (C : Comb) (s : MetatileState) : List TileStep → ℕ
  | [] => 0 | a :: rest => stepLength C s a + walkLengthFrom C (nextState C s a) rest

@[simp] theorem walkLengthFrom_nil (C : Comb) (s : MetatileState) :
    walkLengthFrom C s [] = 0 := by rfl
@[simp] theorem walkLengthFrom_cons (C : Comb) (s : MetatileState) (a : TileStep)
    (rest : List TileStep) :
    walkLengthFrom C s (a :: rest) =
      stepLength C s a + walkLengthFrom C (nextState C s a) rest := by rfl

/-- Total arc length contribution of a walk starting from the `0`-node. -/
def walkLength (C : Comb) (steps : List TileStep) : ℕ := walkLengthFrom C .zero steps

/-- Definitional unfolding of `walkLength`. -/
theorem walkLength_def (C : Comb) (steps : List TileStep) :
    walkLength C steps = walkLengthFrom C .zero steps := by rfl

@[simp] theorem walkLength_nil (C : Comb) : walkLength C [] = 0 := by rfl
@[simp] theorem walkLength_cons (C : Comb) (a : TileStep) (rest : List TileStep) :
    walkLength C (a :: rest) =
      stepLength C .zero a + walkLengthFrom C (nextState C .zero a) rest := by rfl

/-- Total number of comb steps in `steps`. -/
def walkCombs (steps : List TileStep) : ℕ := steps.count .comb

/-- Definitional unfolding of `walkCombs`. -/
theorem walkCombs_def (steps : List TileStep) : walkCombs steps = steps.count .comb := by rfl

/-- Predicate that `steps` is a nonempty walk starting at `s` and returning to
`MetatileState.zero` strictly for the first time at the end. -/
def IsFirstReturnWalk (C : Comb) (s : MetatileState) : List TileStep → Prop
  | [] => False
  | [a] => nextState C s a = .zero
  | a :: b :: rest => nextState C s a ≠ .zero ∧ IsFirstReturnWalk C (nextState C s a) (b :: rest)

@[simp] theorem isFirstReturnWalk_nil (C : Comb) (s : MetatileState) :
    IsFirstReturnWalk C s [] ↔ False := by rfl
@[simp] theorem isFirstReturnWalk_singleton (C : Comb) (s : MetatileState) (a : TileStep) :
    IsFirstReturnWalk C s [a] ↔ nextState C s a = .zero := by rfl
@[simp] theorem isFirstReturnWalk_cons_cons (C : Comb) (s : MetatileState)
    (a b : TileStep) (rest : List TileStep) :
    IsFirstReturnWalk C s (a :: b :: rest) ↔
      nextState C s a ≠ .zero ∧ IsFirstReturnWalk C (nextState C s a) (b :: rest) := by rfl

/-- Type of first-return walks from the `0`-node to itself in the metatile digraph of `C`. -/
abbrev MetatileWalk (C : Comb) : Type := {steps : List TileStep // IsFirstReturnWalk C .zero steps}

theorem walkState_append (C : Comb) (s : MetatileState) (u v : List TileStep) :
    walkState C s (u ++ v) = walkState C (walkState C s u) v := by
  induction u generalizing s with | nil => rfl | cons _ _ ih => exact ih _

theorem walkLengthFrom_append (C : Comb) (s : MetatileState) (u v : List TileStep) :
    walkLengthFrom C s (u ++ v) = walkLengthFrom C s u + walkLengthFrom C (walkState C s u) v := by
  induction u generalizing s with
  | nil => simp [walkLengthFrom, walkState]
  | cons _ _ ih => simp only [List.cons_append, walkLengthFrom, walkState, ih, Nat.add_assoc]

theorem length_nextState_le (C : Comb) (s : MetatileState) (hs : s.length ≤ C.length - 1)
    (a : TileStep) : (nextState C s a).length ≤ C.length - 1 := by
  cases s with
  | zero => cases a with
    | square => simp [nextState, MetatileState.stepSquare]
    | comb => simpa [nextState, MetatileState.stepComb, length_combMask] using
        length_stateOfBits_le (getLast?_combMask C) (combMask_zero C)
  | nonempty bits hh hl => cases a with
    | square =>
      have h1 : (nextState C (.nonempty bits hh hl) .square).length ≤ bits.tail.length := by
        dsimp [nextState, MetatileState.stepSquare]; rw [length_stateOfBits]
        exact (dropTrue_sublist _).length_le
      have : bits.length ≤ C.length - 1 := hs; simp only [List.length_tail] at h1; omega
    | comb =>
      let orBits := (List.range (max bits.length C.length)).map
        (fun i ↦ bits[i]?.getD false || (combMask C)[i]?.getD false)
      have h0 : orBits[0]? = some true := by
        have hM : 0 < max bits.length C.length := lt_of_lt_of_le C.length_pos (le_max_right _ _)
        dsimp [orBits]; rw [List.getElem?_map, List.getElem?_range hM]
        simp [Option.getD, combMask_zero C]
      have hor_last : orBits.getLast? = some true := orBits_getLast?_eq_true C bits hl
      have : bits.length ≤ C.length - 1 := hs
      have hle : orBits.length - 1 ≤ C.length - 1 := by
        simp only [orBits, List.length_map, List.length_range]; omega
      exact (length_stateOfBits_le hor_last h0).trans hle

theorem walkState_eq_zero_of_isFirstReturnWalk {C : Comb} {s : MetatileState}
    {steps : List TileStep} (h : IsFirstReturnWalk C s steps) : walkState C s steps = .zero := by
  induction steps generalizing s with | nil => exact h.elim | cons _ r ih =>
    cases r with | nil => exact h | cons _ _ => exact ih h.2

theorem walkState_take_ne_zero_of_isFirstReturnWalk {C : Comb} {s : MetatileState}
    {steps : List TileStep} (h : IsFirstReturnWalk C s steps) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < steps.length) : walkState C s (steps.take k) ≠ .zero := by
  induction steps generalizing s k with | nil => simp at hk2 | cons _ rest ih =>
    cases rest with | nil => simp at hk2; omega | cons b rest' =>
      cases k with | zero => omega | succ k' => cases k' with
        | zero => exact h.1
        | succ k'' =>
          have hk2' : k'' + 1 < (b :: rest').length := by simp at hk2 ⊢; omega
          simp only [List.take_succ_cons, walkState]; exact ih h.2 (Nat.succ_pos k'') hk2'

theorem isFirstReturnWalk_iff_walkState {C : Comb} {s : MetatileState}
    {steps : List TileStep} :
    IsFirstReturnWalk C s steps ↔ steps ≠ [] ∧ walkState C s steps = .zero ∧
        ∀ k : ℕ, 1 ≤ k → k < steps.length → walkState C s (steps.take k) ≠ .zero := by
  refine ⟨fun h ↦ ⟨by cases steps <;> simp [IsFirstReturnWalk] at h ⊢,
      walkState_eq_zero_of_isFirstReturnWalk h,
      fun k hk1 hk2 ↦ walkState_take_ne_zero_of_isFirstReturnWalk h hk1 hk2⟩, ?_⟩
  intro ⟨hne, hend, hmid⟩
  induction steps generalizing s with | nil => exact (hne rfl).elim | cons _ rest ih =>
    cases rest with | nil => exact hend | cons b _ =>
      refine ⟨hmid 1 le_rfl (by simp), ih (List.cons_ne_nil _ _) hend fun k hk1 hk2 ↦ ?_⟩
      simpa [walkState] using hmid (k + 1) (Nat.succ_pos k) (by simp at hk2 ⊢; omega)

/-- Every first-return walk from `MetatileState.zero` has positive length
(`1 ≤ walkLength C steps`). -/
theorem one_le_walkLength_of_isFirstReturnWalk {C : Comb} {steps : List TileStep}
    (h : IsFirstReturnWalk C .zero steps) : 1 ≤ walkLength C steps := by
  cases steps with
  | nil => exact h.elim
  | cons a rest =>
    rw [walkLength_cons]
    cases a with
    | square => rw [stepLength_zero_square]; omega
    | comb => rw [stepLength_zero_comb]; have := C.length_pos; omega

/-- Every `w : MetatileWalk C` has positive walk length (`1 ≤ walkLength C w.1`). -/
theorem one_le_walkLength_metatileWalk {C : Comb} (w : MetatileWalk C) :
    1 ≤ walkLength C w.1 :=
  one_le_walkLength_of_isFirstReturnWalk w.2

end DigraphDefs

/-! ### Covered-Cell State Invariant -/

section StateCovered

/-- Board cells occupied by a positioned tile `(pos, step)` of comb `C`. -/
def tileCells (C : Comb) (t : ℕ × TileStep) : Finset ℕ :=
  match t.2 with | .square => {t.1} | .comb => C.cells.image (· + t.1)

/-- Definitional unfolding of `tileCells`. -/
theorem tileCells_def (C : Comb) (t : ℕ × TileStep) :
    tileCells C t = match t.2 with | .square => {t.1} | .comb => C.cells.image (· + t.1) := by rfl

@[simp] theorem tileCells_square (C : Comb) (x : ℕ) : tileCells C (x, .square) = {x} := by rfl

@[simp] theorem tileCells_comb (C : Comb) (x : ℕ) :
    tileCells C (x, .comb) = C.cells.image (· + x) := by rfl

theorem tileCells_eq_square (C : Comb) {t : ℕ × TileStep} (h : t.2 = .square) :
    tileCells C t = {t.1} := by cases t; simp_all

theorem tileCells_eq_comb (C : Comb) {t : ℕ × TileStep} (h : t.2 = .comb) :
    tileCells C t = C.cells.image (· + t.1) := by cases t; simp_all

theorem le_of_mem_tileCells {C : Comb} {t : ℕ × TileStep} {z : ℕ}
    (hz : z ∈ tileCells C t) : t.1 ≤ z := by
  cases h2 : t.2
  · rw [tileCells_eq_square C h2, Finset.mem_singleton] at hz; omega
  · rw [tileCells_eq_comb C h2, Finset.mem_image] at hz; rcases hz with ⟨_, _, rfl⟩; omega

/-- `i`-th bit (`false` out of bounds or at `MetatileState.zero`) of a digraph state `s`. -/
def stateBit (s : MetatileState) (i : ℕ) : Bool :=
  match s with | .zero => false | .nonempty bs _ _ => bs[i]?.getD false

@[simp] theorem stateBit_zero (i : ℕ) : stateBit .zero i = false := by rfl
@[simp] theorem stateBit_nonempty (bs : List Bool) (hh hl) (i : ℕ) :
    stateBit (.nonempty bs hh hl) i = bs[i]?.getD false := by rfl

/-- Set of board cells in `{1, …, M}` currently covered by a partial metatile in state `s`. -/
def stateCovered (M : ℕ) (s : MetatileState) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun z ↦ z ≤ M - s.length ∨ stateBit s (z - (M + 1 - s.length)) = true)

/-- Definitional unfolding of `stateCovered`. -/
theorem stateCovered_def (M : ℕ) (s : MetatileState) : stateCovered M s =
    (Finset.Icc 1 M).filter (fun z ↦ z ≤ M - s.length ∨ stateBit s (z - (M + 1 - s.length)) = true)
    := by rfl

theorem mem_stateCovered_iff {M z : ℕ} {s : MetatileState} :
    z ∈ stateCovered M s ↔ 1 ≤ z ∧ z ≤ M ∧
      (z ≤ M - s.length ∨ stateBit s (z - (M + 1 - s.length)) = true) := by
  simp [stateCovered, and_assoc]

theorem stateCovered_zero (M : ℕ) : stateCovered M .zero = Finset.Icc 1 M := by
  ext z; simp only [mem_stateCovered_iff, MetatileState.length_zero, Nat.sub_zero, Finset.mem_Icc]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, Or.inl h2⟩⟩

theorem pos_notMem_stateCovered {M : ℕ} {s : MetatileState} (hs : s.length ≤ M) :
    M + 1 - s.length ∉ stateCovered M s := by
  rw [mem_stateCovered_iff]; cases s with
  | zero => simp [MetatileState.length_zero]
  | nonempty bs hh _ =>
    have : 0 < bs.length := by cases bs with | nil => simp at hh | cons _ _ => simp
    have : bs.length ≤ M := hs; simp [stateBit, List.head?_eq_getElem?.symm ▸ hh]; omega

theorem Icc_lt_pos_subset_stateCovered (M : ℕ) (s : MetatileState) :
    Finset.Icc 1 (M - s.length) ⊆ stateCovered M s := fun z hz ↦
  mem_stateCovered_iff.mpr ⟨(Finset.mem_Icc.mp hz).1, by
    have := (Finset.mem_Icc.mp hz).2; omega, Or.inl (Finset.mem_Icc.mp hz).2⟩

theorem stateCovered_eq_Icc_iff {M m : ℕ} {s : MetatileState}
    (hs : s.length ≤ M) (hm : 1 ≤ m) (hcov : stateCovered M s = Finset.Icc 1 m) :
    M = m ∧ s = .zero := by
  have hm_mem := mem_stateCovered_iff.mp (hcov ▸ Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)
  have hM1 : 1 ≤ M := le_trans hm hm_mem.2.1
  have hmax : M ∈ stateCovered M s := by
    rw [mem_stateCovered_iff]; refine ⟨hM1, le_rfl, ?_⟩; cases s with
    | zero => left; simp
    | nonempty bs hh hl =>
      have : 0 < bs.length := by cases bs with | nil => simp at hh | cons _ _ => simp
      have : bs.length ≤ M := hs; right; simp only [stateBit, MetatileState.length_nonempty]
      rw [show M - (M + 1 - bs.length) = bs.length - 1 by omega, List.getLast?_eq_getElem?] at *
      cases h : bs[bs.length - 1]? with | none => rw [h] at hl; simp at hl | some _ =>
        rw [h] at hl; simp only [Option.some.injEq] at hl; simp [hl]
  have hMm : M = m := le_antisymm (Finset.mem_Icc.mp (hcov ▸ hmax)).2 hm_mem.2.1
  refine ⟨hMm, ?_⟩; by_contra hne; cases hsk : s with
  | zero => exact hne hsk
  | nonempty bs hh hl =>
    have hpos := pos_notMem_stateCovered (M := M) (s := .nonempty bs hh hl) (hsk ▸ hs)
    rw [hsk] at hcov; rw [hcov, hMm, MetatileState.length_nonempty, Finset.mem_Icc] at hpos
    have : 0 < bs.length := by cases bs with | nil => simp at hh | cons _ _ => simp
    have : bs.length ≤ m := by simpa [hsk, hMm] using hs
    exact hpos ⟨by omega, by omega⟩

private lemma option_getD_false_eq_true (o : Option Bool) :
    o.getD false = true ↔ o = some true := by cases o <;> simp

private lemma mem_stateCovered_stateOfBits (bs : List Bool) (hl : bs.getLast? = some true)
    (pos M' z : ℕ) (hpos : 1 ≤ pos) (hM' : M' + 1 = pos + bs.length) :
    z ∈ stateCovered M' (stateOfBits bs hl) ↔
      (1 ≤ z ∧ z < pos) ∨ (pos ≤ z ∧ z ≤ M' ∧ bs[z - pos]? = some true) := by
  have ht_le : (dropTrue bs).length ≤ bs.length := (dropTrue_sublist bs).length_le
  have hbs_pos : 0 < bs.length := List.length_pos_of_ne_nil (fun h ↦ by simp [h] at hl)
  rw [mem_stateCovered_iff, length_stateOfBits]; by_cases hzp : pos ≤ z
  · suffices hiff : ∀ hzM : z ≤ M', (z ≤ M' - (dropTrue bs).length ∨
        stateBit (stateOfBits bs hl) (z - (M' + 1 - (dropTrue bs).length)) = true) ↔
        bs[z - pos]? = some true from
      ⟨fun ⟨_, hzM, hor⟩ ↦ Or.inr ⟨hzp, hzM, (hiff hzM).mp hor⟩,
        fun h ↦ h.elim (fun ⟨_, _⟩ ↦ by omega) fun ⟨_, hzM, hb⟩ ↦
          ⟨by omega, hzM, (hiff hzM).mpr hb⟩⟩
    intro hzM; dsimp [stateOfBits]; split_ifs with ht
    · simp only [ht, List.length_nil, Nat.sub_zero, hzM, true_or, true_iff]
      exact getElem?_lt_dropTrue (by rw [ht]; simp; omega)
    · simp only [stateBit]
      by_cases hlt : z - pos < bs.length - (dropTrue bs).length
      · have hz_le : z ≤ M' - (dropTrue bs).length := by omega
        simp only [hz_le, true_or, true_iff]; exact getElem?_lt_dropTrue hlt
      · have hz_not : ¬ z ≤ M' - (dropTrue bs).length := by omega
        have hidx : z - (M' + 1 - (dropTrue bs).length) =
            z - pos - (bs.length - (dropTrue bs).length) := by omega
        simp only [hz_not, false_or, hidx, option_getD_false_eq_true]
        rw [getElem?_dropTrue_add, show bs.length - (dropTrue bs).length +
          (z - pos - (bs.length - (dropTrue bs).length)) = z - pos by omega]
  · have hle : z ≤ M' - (dropTrue bs).length := by omega
    exact ⟨fun ⟨hz1, _⟩ ↦ Or.inl ⟨hz1, by omega⟩,
      fun h ↦ h.elim (fun ⟨hz1, _⟩ ↦ ⟨hz1, by omega, Or.inl hle⟩) fun ⟨_, _⟩ ↦ by omega⟩

private lemma getElem?_cons_tail {bs : List Bool} (hh : bs.head? = some false) (i : ℕ) :
    (true :: bs.tail)[i]? = if i = 0 then some true else bs[i]? := by
  cases bs with | nil => simp at hh | cons _ _ => cases i with | zero => rfl | succ _ => simp

theorem stateCovered_nextState (C : Comb) {M : ℕ} {s : MetatileState}
    (hs_len : s.length ≤ C.length - 1) (hs_le : s.length ≤ M) (a : TileStep) :
    let pos := M + 1 - s.length; let M' := M + stepLength C s a; let s' := nextState C s a
    s'.length ≤ M' ∧ pos < M' + 1 - s'.length ∧
      stateCovered M' s' = stateCovered M s ∪ tileCells C (pos, a) := by
  dsimp only; cases s with
  | zero => cases a with
    | square =>
      refine ⟨Nat.zero_le _, by simp [stepLength, nextState, MetatileState.stepSquare], ?_⟩
      ext z; simp [mem_stateCovered_iff, stepLength, nextState, MetatileState.stepSquare,
        tileCells]; omega
    | comb =>
      have hs0 := length_stateOfBits_le (getLast?_combMask C) (combMask_zero C)
      rw [length_combMask] at hs0
      simp only [stepLength, nextState, MetatileState.stepComb, MetatileState.length_zero,
        Nat.sub_zero]
      have hCpos := C.length_pos
      refine ⟨by omega, by omega, ?_⟩
      ext z; rw [Finset.mem_union, mem_stateCovered_stateOfBits _ _ (M + 1) (M + C.length) z
        (by omega) (by simp; omega)]
      simp only [stateCovered_zero, Finset.mem_Icc, tileCells, Finset.mem_image, getElem?_combMask]
      refine ⟨?_, ?_⟩
      · rintro (⟨hz1, hzp⟩ | ⟨hzp, hzM, hcm⟩)
        · exact Or.inl ⟨hz1, by omega⟩
        · rw [ite_eq_left_iff.mpr (by omega)] at hcm
          exact Or.inr ⟨z - (M + 1), by simpa using hcm, by omega⟩
      · rintro (⟨hz1, hzM⟩ | ⟨c, hc, rfl⟩)
        · exact Or.inl ⟨hz1, by omega⟩
        · exact Or.inr ⟨by omega, by have := C.lt_length_of_mem_cells hc; omega,
            by simp [C.lt_length_of_mem_cells hc, hc]⟩
  | nonempty bits hh hl =>
    have hb_pos : 0 < bits.length := by cases bits with | nil => simp at hh | cons _ _ => simp
    simp only [MetatileState.length_nonempty] at hs_len hs_le ⊢
    cases a with
    | square =>
      have hl' : (true :: bits.tail).getLast? = some true := by
        have htp := stateOfBits_tail_props hh hl
        cases htl : bits.tail with
        | nil => rw [htl] at htp; simp at htp | cons _ _ => simpa [htl] using htp
      have hlen_t : (true :: bits.tail).length = bits.length := by simp; omega
      have hs0 : (stateOfBits (true :: bits.tail) hl').length ≤ bits.length - 1 := by
        simpa [hlen_t] using length_stateOfBits_le hl' rfl
      rw [show nextState C (.nonempty bits hh hl) .square = stateOfBits (true :: bits.tail) hl' from
          (stateOfBits_cons_true hl' (stateOfBits_tail_props hh hl)).symm,
        show stepLength C (.nonempty bits hh hl) .square = 0 from rfl, add_zero]
      refine ⟨by omega, by omega, ?_⟩; ext z
      rw [Finset.mem_union, mem_stateCovered_stateOfBits _ _ (M + 1 - bits.length) M z
        (by omega) (by rw [hlen_t]; omega), mem_stateCovered_iff]
      simp only [tileCells, Finset.mem_singleton, MetatileState.length_nonempty, stateBit,
        option_getD_false_eq_true, getElem?_cons_tail hh]
      refine ⟨?_, ?_⟩
      · rintro (⟨hz1, hzp⟩ | ⟨hzp, hzM, htb⟩)
        · exact Or.inl ⟨hz1, by omega, Or.inl (by omega)⟩
        · split_ifs at htb with hz0
          · exact Or.inr (by omega)
          · exact Or.inl ⟨by omega, hzM, Or.inr htb⟩
      · rintro (⟨hz1, hzM, hle | htb⟩ | rfl)
        · exact Or.inl ⟨hz1, by omega⟩
        · by_cases hzp : M + 1 - bits.length ≤ z
          · refine Or.inr ⟨hzp, hzM, ?_⟩
            have hne : z - (M + 1 - bits.length) ≠ 0 := fun h0 ↦ by
              rw [h0, ← List.head?_eq_getElem?, hh] at htb; simp at htb
            simp [hne, htb]
          · exact Or.inl ⟨hz1, by omega⟩
        · exact Or.inr ⟨le_rfl, by omega, by simp⟩
    | comb =>
      let orBits := (List.range (max bits.length C.length)).map
        (fun i ↦ bits[i]?.getD false || (combMask C)[i]?.getD false)
      have hmax : max bits.length C.length = C.length := max_eq_right (by omega)
      have hor_len : orBits.length = C.length := by simp [orBits, hmax]
      have hor_get : ∀ i < C.length,
          orBits[i]? = some (bits[i]?.getD false || (combMask C)[i]?.getD false) := fun i hi ↦ by
        simp [orBits, hmax, hi]
      have hor0 : orBits[0]? = some true := by rw [hor_get 0 C.length_pos, combMask_zero C]; simp
      have hor_last : orBits.getLast? = some true := orBits_getLast?_eq_true C bits hl
      have hs0 : (stateOfBits orBits hor_last).length ≤ C.length - 1 := by
        simpa [hor_len] using length_stateOfBits_le hor_last hor0
      change (stateOfBits orBits hor_last).length ≤ M + (C.length - bits.length) ∧
        M + 1 - bits.length < M + (C.length - bits.length) + 1 -
          (stateOfBits orBits hor_last).length ∧
        stateCovered (M + (C.length - bits.length)) (stateOfBits orBits hor_last) =
          stateCovered M (.nonempty bits hh hl) ∪ tileCells C (M + 1 - bits.length, .comb)
      refine ⟨by omega, by omega, ?_⟩; ext z
      rw [Finset.mem_union, mem_stateCovered_stateOfBits orBits hor_last
        (M + 1 - bits.length) (M + (C.length - bits.length)) z (by omega) (by rw [hor_len]; omega),
        mem_stateCovered_iff]
      simp only [tileCells, Finset.mem_image, MetatileState.length_nonempty, stateBit,
        option_getD_false_eq_true]
      refine ⟨?_, ?_⟩
      · rintro (⟨hz1, hzp⟩ | ⟨hzp, hzM, hor⟩)
        · exact Or.inl ⟨hz1, by omega, Or.inl (by omega)⟩
        · have hltC : z - (M + 1 - bits.length) < C.length := by omega
          rw [hor_get _ hltC, Option.some.injEq, Bool.or_eq_true, option_getD_false_eq_true,
            option_getD_false_eq_true, getElem?_combMask, ite_eq_left_iff.mpr (by omega)] at hor
          rcases hor with hbi | hci
          · have hlt_b := (List.getElem?_eq_some_iff.mp hbi).1
            exact Or.inl ⟨by omega, by omega, Or.inr hbi⟩
          · rw [Option.some.injEq, decide_eq_true_eq] at hci
            exact Or.inr ⟨z - (M + 1 - bits.length), hci, by omega⟩
      · rintro (⟨hz1, hzM, hle | hbi⟩ | ⟨c, hc, rfl⟩)
        · exact Or.inl ⟨hz1, by omega⟩
        · by_cases hzp : M + 1 - bits.length ≤ z
          · refine Or.inr ⟨hzp, by omega, ?_⟩
            rw [hor_get _ (by omega), Option.some.injEq, Bool.or_eq_true, option_getD_false_eq_true]
            exact Or.inl hbi
          · exact Or.inl ⟨hz1, by omega⟩
        · have hc_lt := C.lt_length_of_mem_cells hc
          refine Or.inr ⟨by omega, by omega, ?_⟩
          rw [show c + (M + 1 - bits.length) - (M + 1 - bits.length) = c by omega,
            hor_get c hc_lt, Option.some.injEq, Bool.or_eq_true]
          exact Or.inr (by rw [option_getD_false_eq_true, getElem?_combMask]; simp [hc_lt, hc])

end StateCovered

/-! ### `(l, 1, r)`-Comb Metatile Digraph Examples -/

section L1RExamples

private lemma dropTrue_replicate_true_append (k : ℕ) (xs : List Bool) :
    dropTrue (List.replicate k true ++ xs) = dropTrue xs := by
  induction k with | zero => rfl | succ _ ih => exact ih

private lemma getLast?_false_replicate_true (r : ℕ) (hr : 0 < r) :
    (false :: List.replicate r true).getLast? = some true := by
  cases r with | zero => omega | succ _ => rw [List.getLast?_eq_getElem?]; simp

private def l1rMidState (r : ℕ) (hr : 0 < r) : MetatileState :=
  .nonempty (false :: List.replicate r true) rfl (getLast?_false_replicate_true r hr)

private lemma list_eq_of_getElem?_eq {α : Type*} {xs ys : List α} (hlen : xs.length = ys.length)
    (hget : ∀ i < xs.length, xs[i]? = ys[i]?) : xs = ys := by
  refine List.ext_getElem? fun i ↦ if hi : i < xs.length then hget i hi else by
    rw [List.getElem?_eq_none (not_lt.mp hi), List.getElem?_eq_none (by omega)]

private lemma mem_cells_l1r {l r i : ℕ} (hl : 0 < l) (hr : 0 < r) :
    i ∈ (Comb.cons l 1 hl Nat.one_pos (Comb.omino r hr)).cells ↔
      i < l ∨ (l + 1 ≤ i ∧ i < l + 1 + r) := by
  simp only [Comb.cells_cons, Comb.cells_omino, Finset.mem_union, Finset.mem_range,
    Finset.mem_image]
  exact ⟨fun h ↦ h.elim Or.inl fun ⟨_, _, _⟩ ↦ Or.inr ⟨by omega, by omega⟩,
    fun h ↦ h.elim Or.inl fun ⟨_, _⟩ ↦ Or.inr ⟨i - (l + 1), by omega, by omega⟩⟩

private lemma l1r_digraph_steps (l r : ℕ) (hl : 0 < l) (hr : 0 < r) :
    let C := Comb.cons l 1 hl Nat.one_pos (Comb.omino r hr)
    let s0 := l1rMidState r hr
    nextState C .zero .square = .zero ∧ nextState C .zero .comb = s0 ∧
      nextState C s0 .square = .zero ∧ (l ≤ r → nextState C s0 .comb = .zero) ∧
      (r < l → nextState C s0 .comb = s0) ∧ stepLength C .zero .square = 1 ∧
      stepLength C .zero .comb = l + 1 + r ∧ stepLength C s0 .square = 0 ∧
      stepLength C s0 .comb = l := by
  intro C s0; set bits0 := false :: List.replicate r true
  have hClen : C.length = l + 1 + r := by simp [C]
  have hmax : max bits0.length C.length = C.length := by simp [bits0, hClen]
  have hmask : combMask C = List.replicate l true ++ bits0 := by
    refine list_eq_of_getElem?_eq (by simp [bits0, hClen]; omega) fun i hi ↦ ?_
    rw [length_combMask] at hi
    rw [getElem?_combMask, ite_eq_left_iff.mpr (by omega), List.getElem?_append,
      List.length_replicate]
    by_cases hi1 : i < l
    · have hc : i ∈ C.cells := (mem_cells_l1r hl hr).mpr (Or.inl hi1)
      simp only [hi1, ↓reduceIte, hc, decide_true, List.getElem?_replicate]
    · rw [ite_eq_right_iff.mpr (by omega)]
      by_cases heq : i = l
      · have hnot : l ∉ C.cells := by rw [mem_cells_l1r hl hr]; omega
        rw [heq, Nat.sub_self]; simp [bits0, hnot]
      · have hci : i ∈ C.cells := (mem_cells_l1r hl hr).mpr (Or.inr ⟨by omega, by omega⟩)
        have hb : bits0[i - l]? = some true := by
          rw [show i - l = (i - l - 1) + 1 by omega]; simp [bits0, show i - l - 1 < r by omega]
        simp [hb, hci]
  have hdrop0 : dropTrue (combMask C) = bits0 := by
    rw [hmask, dropTrue_replicate_true_append]; rfl
  have hcomb0 : nextState C .zero .comb = s0 := @stateOfBits_eq_nonempty (combMask C) bits0
    (getLast?_combMask C) rfl (getLast?_false_replicate_true r hr) hdrop0 (List.cons_ne_nil _ _)
  have hsq_s0 : nextState C s0 .square = .zero := @stateOfBits_eq_zero bits0.tail
    (stateOfBits_tail_props rfl (getLast?_false_replicate_true r hr)) (by
      have : ∀ k, dropTrue (List.replicate k true) = [] := fun k ↦ by
        induction k with | zero => rfl | succ _ ih => exact ih
      exact this r)
  refine ⟨rfl, hcomb0, hsq_s0, fun hlr ↦ ?_, fun hrl ↦ ?_, rfl, by simp [stepLength, C], rfl, ?_⟩
  · have hor : (List.range (max bits0.length C.length)).map
        (fun i ↦ bits0[i]?.getD false || (combMask C)[i]?.getD false) =
        List.replicate C.length true := by
      refine list_eq_of_getElem?_eq (by simp [hmax]) fun i hi ↦ ?_
      simp only [List.length_map, List.length_range, hmax] at hi
      rw [List.getElem?_map, List.getElem?_range (by omega), List.getElem?_replicate,
        ite_eq_left_iff.mpr (by omega), Option.map_some, Option.some.injEq, Bool.or_eq_true,
        getElem?_combMask, ite_eq_left_iff.mpr (by omega)]
      by_cases heq : i = l
      · left; have hir : i - 1 < r := by omega
        rw [show i = (i - 1) + 1 by omega]; simp [bits0, hir]
      · right; have hci : i ∈ C.cells := (mem_cells_l1r hl hr).mpr
          (if hlt : i < l then Or.inl hlt else Or.inr ⟨by omega, by omega⟩)
        simp [hci]
    have hor_last : ((List.range (max bits0.length C.length)).map
        (fun i ↦ bits0[i]?.getD false || (combMask C)[i]?.getD false)).getLast? = some true :=
      orBits_getLast?_eq_true C bits0 (getLast?_false_replicate_true r hr)
    exact @stateOfBits_eq_zero _ hor_last (by
      rw [hor, ← List.append_nil (List.replicate C.length true),
        dropTrue_replicate_true_append]; rfl)
  · have hor : (List.range (max bits0.length C.length)).map
        (fun i ↦ bits0[i]?.getD false || (combMask C)[i]?.getD false) = combMask C := by
      refine list_eq_of_getElem?_eq (by simp [hmax]) fun i hi ↦ ?_
      simp only [List.length_map, List.length_range, hmax] at hi
      have hcm : (combMask C)[i]? = some (decide (i ∈ C.cells)) := by
        rw [getElem?_combMask, ite_eq_left_iff.mpr (by omega)]
      rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, hcm,
        Option.some.injEq]
      cases hbi : bits0[i]? with
      | none => simp
      | some _ =>
        have hil : i < r + 1 := by
          by_contra hge; rw [List.getElem?_eq_none (by simp [bits0]; omega)] at hbi; simp at hbi
        have hc : i ∈ C.cells := (mem_cells_l1r hl hr).mpr (Or.inl (by omega))
        simp [hc]
    exact @stateOfBits_eq_nonempty _ bits0
      (orBits_getLast?_eq_true C bits0 (getLast?_false_replicate_true r hr))
      rfl (getLast?_false_replicate_true r hr) (by rw [hor]; exact hdrop0)
      (List.cons_ne_nil _ _)
  · simp only [stepLength, s0, l1rMidState, List.length_cons, List.length_replicate, hClen]; omega

private lemma l1r_from_s0_iff {l r : ℕ} (hl : 0 < l) (hr : 0 < r) (hrl : r < l)
    (xs : List TileStep) :
    IsFirstReturnWalk (Comb.cons l 1 hl Nat.one_pos (Comb.omino r hr)) (l1rMidState r hr) xs ↔
      ∃ k : ℕ, xs = List.replicate k .comb ++ [.square] := by
  set C := Comb.cons l 1 hl Nat.one_pos (Comb.omino r hr)
  rcases l1r_digraph_steps l r hl hr with ⟨_, _, hsS, _, hgt, _, _, _, _⟩
  set s0 := l1rMidState r hr; have hs0_ne : s0 ≠ .zero := by simp [s0, l1rMidState]
  refine ⟨fun hxs ↦ ?_, ?_⟩
  · induction xs with | nil => exact hxs.elim | cons b ys ih => cases b with
      | square => cases ys with | nil => exact ⟨0, rfl⟩ | cons _ _ => exact (hxs.1 hsS).elim
      | comb =>
        have hys : IsFirstReturnWalk C s0 ys := by
          cases ys with | nil => exact (hs0_ne (by rw [← hgt hrl]; exact hxs)).elim | cons _ _ =>
            have h2 := hxs.2; rwa [hgt hrl] at h2
        rcases ih hys with ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩
  · rintro ⟨k, rfl⟩; induction k with | zero => exact hsS | succ k' ih =>
      rw [List.replicate_succ, List.cons_append]
      rcases List.exists_cons_of_ne_nil
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) with ⟨_, _, hk'⟩
      rw [hk']; exact ⟨by rw [hgt hrl]; exact hs0_ne, by rw [hgt hrl, ← hk']; exact ih⟩

private lemma l1r_from_s0_length {l r : ℕ} (hl : 0 < l) (hr : 0 < r) (hrl : r < l) (k : ℕ) :
    walkLengthFrom (Comb.cons l 1 hl Nat.one_pos (Comb.omino r hr)) (l1rMidState r hr)
      (List.replicate k .comb ++ [.square]) = k * l := by
  rcases l1r_digraph_steps l r hl hr with ⟨_, _, _, _, hgt, _, _, hlsS, hlsC⟩
  induction k with
  | zero => dsimp [walkLengthFrom]; rw [hlsS]; ring
  | succ k' ih =>
    rw [List.replicate_succ, List.cons_append, walkLengthFrom, hgt hrl, hlsC, ih]; ring

/-- Classification of all first-return walks (metatiles) in the digraph of an `(l, 1, r)`-comb:
when `r ≥ l` there are exactly 3 metatiles (`S`, `CS`, `C^2`), and when `r < l` the metatiles
form the infinite family `S` (`m = 0`) and `C^m S` (`m ≥ 1`) of length `m * l + r + 1`. -/
theorem metatileWalk_eq_of_l1r {l r : ℕ} (hl : 0 < l) (hr : 0 < r)
    (w : MetatileWalk (Comb.cons l 1 hl Nat.one_pos (Comb.omino r hr))) :
    (l ≤ r → w.1 = [.square] ∨ w.1 = [.comb, .square] ∨ w.1 = [.comb, .comb]) ∧
      (r < l → w.1 = [.square] ∨ ∃ m : ℕ, 1 ≤ m ∧ w.1 = List.replicate m .comb ++ [.square] ∧
        walkLength (Comb.cons l 1 hl Nat.one_pos (Comb.omino r hr)) w.1 = m * l + r + 1 ∧
        walkCombs w.1 = m) := by
  rcases w with ⟨steps, hw⟩; dsimp only
  set C := Comb.cons l 1 hl Nat.one_pos (Comb.omino r hr)
  rcases l1r_digraph_steps l r hl hr with ⟨h0S, h0C, hsS, hle, _, _, hl0C, _, _⟩
  set s0 := l1rMidState r hr; have hs0_ne : s0 ≠ .zero := by simp [s0, l1rMidState]
  cases steps with | nil => exact hw.elim | cons a rest => cases a with
    | square => cases rest with
      | nil => exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl⟩
      | cons _ _ => exact (hw.1 (by rw [h0S])).elim
    | comb =>
      have hrest : IsFirstReturnWalk C s0 rest := by
        cases rest with | nil => exact (hs0_ne (by rw [← h0C]; exact hw)).elim | cons _ _ =>
          have h2 := hw.2; rwa [h0C] at h2
      refine ⟨fun hlr ↦ ?_, fun hrl ↦ Or.inr ?_⟩
      · cases rest with | nil => exact hrest.elim | cons b rest' => cases b with
          | square => cases rest' with
            | nil => exact Or.inr (Or.inl rfl) | cons _ _ => exact (hrest.1 hsS).elim
          | comb => cases rest' with
            | nil => exact Or.inr (Or.inr rfl) | cons _ _ => exact (hrest.1 (hle hlr)).elim
      · rcases (l1r_from_s0_iff hl hr hrl rest).mp hrest with ⟨k, rfl⟩
        refine ⟨k + 1, Nat.succ_pos k, rfl, ?_, ?_⟩
        · dsimp [walkLength, walkLengthFrom]
          rw [h0C, hl0C, l1r_from_s0_length hl hr hrl k]; ring
        · simp [walkCombs, List.count_append]

/-- Existence direction for `(l, 1, r)`-combs: the listed walks are indeed first-return walks
in the metatile digraph with the stated lengths and comb counts. -/
theorem isFirstReturnWalk_l1r_examples {l r : ℕ} (hl : 0 < l) (hr : 0 < r) :
    let C := Comb.cons l 1 hl Nat.one_pos (Comb.omino r hr)
    IsFirstReturnWalk C .zero [.square] ∧
      IsFirstReturnWalk C .zero [.comb, .square] ∧
      (l ≤ r → IsFirstReturnWalk C .zero [.comb, .comb]) ∧
      (r < l → ∀ m : ℕ, 1 ≤ m →
        IsFirstReturnWalk C .zero (List.replicate m .comb ++ [.square]) ∧
          walkLength C (List.replicate m .comb ++ [.square]) = m * l + r + 1 ∧
          walkCombs (List.replicate m .comb ++ [.square]) = m) := by
  intro C
  rcases l1r_digraph_steps l r hl hr with ⟨h0S, h0C, hsS, hle, _, _, hl0C, _, _⟩
  set s0 := l1rMidState r hr; have hs0_ne : s0 ≠ .zero := by simp [s0, l1rMidState]
  refine ⟨h0S, ⟨by rw [h0C]; exact hs0_ne, by rw [h0C]; exact hsS⟩,
    fun hlr ↦ ⟨by rw [h0C]; exact hs0_ne, by rw [h0C]; exact hle hlr⟩, fun hrl m hm ↦ ?_⟩
  cases m with | zero => omega | succ k =>
    have hw := (l1r_from_s0_iff hl hr hrl (List.replicate k .comb ++ [.square])).mpr ⟨k, rfl⟩
    have hlen := l1r_from_s0_length hl hr hrl k
    rw [List.replicate_succ, List.cons_append]
    rcases List.exists_cons_of_ne_nil
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) with ⟨_, _, hk⟩
    refine ⟨?_, by dsimp [walkLength, walkLengthFrom]; rw [h0C, hl0C, hlen]; ring,
      by simp [walkCombs, List.count_append]⟩
    rw [hk]; exact ⟨by rw [h0C]; exact hs0_ne, by rw [h0C, ← hk]; exact hw⟩

end L1RExamples

end Papers.arxiv_2210_08167
