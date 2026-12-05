module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Szykuła, Adam Zyzik, "An Improved
   Algorithm for Finding the Shortest Synchronizing Words", arXiv:2207.05495,
   https://arxiv.org/abs/2207.05495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Perm.Basic

import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

/-! # Static Radix Trie with Variable State Ordering and Size Elimination

Formalizes the static radix trie data structure from Section 2.2.1 (`main.tex:536-568`), including:
- variable state ordering choosing a splitting state `x` maximizing the number of stored sets
  containing `x` while excluding states contained in all sets (yielding path compression,
  `main.tex:544-550`),
- leaf threshold `MIN` (`main.tex:552-555`),
- size elimination via stored subtree minimum cardinalities `m_v` (`main.tex:561-564`),
- single-set queries (`ContainsSubset`) and cardinality-grouped joint queries (`main.tex:557-564`),
- the `< n` height bound and `O(|L_BFS| · n²)` construction work bound (`main.tex:567`).
-/

public section

namespace Papers.arxiv_2207_05495

/-- Static radix trie storing subsets of `Fin n` with per-node division state, subtree minimum
cardinality `minCard`, and leaf bucket threshold (`main.tex:536-568`). -/
inductive StaticRadixTrie (n : ℕ) where
  /-- Leaf storing a bucket of subsets and their minimum cardinality. -/
  | leaf (minCard : ℕ) (sets : List (Finset (Fin n)))
  /-- Internal node splitting on `splitState`, storing subtree minimum cardinality `minCard`,
  `zeroChild` (sets missing `splitState`), and `oneChild` (sets containing `splitState`). -/
  | node (splitState : Fin n) (minCard : ℕ)
      (zeroChild : StaticRadixTrie n) (oneChild : StaticRadixTrie n)

namespace StaticRadixTrie

variable {n : ℕ}

/-- Flattened list of all subsets stored in a static radix trie. -/
@[expose] def sets : StaticRadixTrie n → List (Finset (Fin n))
  | .leaf _ ss => ss
  | .node _ _ z o => z.sets ++ o.sets

/-- Minimum cardinality field stored at the root of the trie (`m_v`, `main.tex:562`). -/
@[expose] def minCardVal : StaticRadixTrie n → ℕ
  | .leaf m _ => m
  | .node _ m _ _ => m

/-- Number of internal splitting levels along the deepest root-to-leaf path (`main.tex:567`). -/
@[expose] def height : StaticRadixTrie n → ℕ
  | .leaf _ _ => 0
  | .node _ _ z o => 1 + max z.height o.height

/-- Total internal-node construction work (scanning all stored sets across `n` states at each
internal node to select the splitting state and partition, `main.tex:567`). -/
@[expose] def internalWork : StaticRadixTrie n → ℕ
  | .leaf _ _ => 0
  | .node _ _ z o => (z.sets.length + o.sets.length) * n + z.internalWork + o.internalWork

/-- Total construction work (internal splitting work plus leaf-bucket writes, `main.tex:567`). -/
@[expose] def buildWork : StaticRadixTrie n → ℕ
  | .leaf _ ss => ss.length
  | .node _ _ z o => (z.sets.length + o.sets.length) * n + z.buildWork + o.buildWork

/-- Structural well-formedness invariant of a static radix trie: bit-partition invariants,
nonempty children (path compression), and valid subtree minimum-cardinality lower bounds. -/
def WF : StaticRadixTrie n → Prop
  | .leaf m ss => ∀ s ∈ ss, m ≤ s.card
  | .node x m z o =>
      (∀ s ∈ z.sets, x ∉ s) ∧
      (∀ s ∈ o.sets, x ∈ s) ∧
      z.sets ≠ [] ∧
      o.sets ≠ [] ∧
      (∀ s ∈ z.sets ++ o.sets, m ≤ s.card) ∧
      z.WF ∧
      o.WF

/-- At every node of a well-formed trie, `minCardVal` lower-bounds the cardinality of every
stored subset. -/
theorem WF.minCardVal_le {t : StaticRadixTrie n} (h : t.WF) {s : Finset (Fin n)}
    (hs : s ∈ t.sets) : t.minCardVal ≤ s.card := by
  cases t with
  | leaf m ss => exact h s hs
  | node x m z o => exact h.2.2.2.2.1 s hs

/-- Internal construction work is bounded by `height * n * sets.length`. -/
theorem internalWork_le_height_mul (t : StaticRadixTrie n) :
    t.internalWork ≤ t.height * n * t.sets.length := by
  induction t with
  | leaf m ss => simp [internalWork, height]
  | node x m z o ihz iho =>
    simp only [internalWork, height, sets, List.length_append]
    have hz : z.internalWork ≤ max z.height o.height * n * z.sets.length :=
      le_trans ihz (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _)))
    have ho : o.internalWork ≤ max z.height o.height * n * o.sets.length :=
      le_trans iho (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _)))
    have hsum : (z.sets.length + o.sets.length) * n +
        (max z.height o.height * n * z.sets.length +
          max z.height o.height * n * o.sets.length) =
        (1 + max z.height o.height) * n * (z.sets.length + o.sets.length) := by
      ring
    omega

/-- Total construction work is bounded by `(height * n + 1) * sets.length`. -/
theorem buildWork_le_height_mul (t : StaticRadixTrie n) :
    t.buildWork ≤ (t.height * n + 1) * t.sets.length := by
  induction t with
  | leaf m ss => simp [buildWork, height, sets]
  | node x m z o ihz iho =>
    simp only [buildWork, height, sets, List.length_append]
    have hz : z.buildWork ≤ (max z.height o.height * n + 1) * z.sets.length :=
      le_trans ihz (Nat.mul_le_mul_right _
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_left _ _)) 1))
    have ho : o.buildWork ≤ (max z.height o.height * n + 1) * o.sets.length :=
      le_trans iho (Nat.mul_le_mul_right _
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_right _ _)) 1))
    have hsum : (z.sets.length + o.sets.length) * n +
        ((max z.height o.height * n + 1) * z.sets.length +
          (max z.height o.height * n + 1) * o.sets.length) =
        ((1 + max z.height o.height) * n + 1) * (z.sets.length + o.sets.length) := by
      ring
    omega

/-- Single-set subset query `ContainsSubset` with size elimination (`main.tex:538-540, 561-564`). -/
@[expose] def containsSubset (t : StaticRadixTrie n) (Y : Finset (Fin n)) : Bool :=
  if Y.card < t.minCardVal then
    false
  else
    match t with
    | .leaf _ ss => ss.any fun X ↦ decide (X ⊆ Y)
    | .node x _ z o =>
      if x ∈ Y then
        z.containsSubset Y || o.containsSubset Y
      else
        z.containsSubset Y

/-- **Correctness of single-set trie queries (`main.tex:538-540, 561-564`)**: for any
well-formed static radix trie `t`, `t.containsSubset Y = true` iff `t` stores some `X ⊆ Y`. -/
theorem containsSubset_eq_true_iff {t : StaticRadixTrie n} (hWF : t.WF) (Y : Finset (Fin n)) :
    t.containsSubset Y = true ↔ ∃ X ∈ t.sets, X ⊆ Y := by
  induction t with
  | leaf m ss =>
    unfold containsSubset
    by_cases hlt : Y.card < m
    · simp only [minCardVal, hlt, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro X hX hsub
      have hm : m ≤ X.card := hWF X hX
      have hcard : X.card ≤ Y.card := Finset.card_le_card hsub
      omega
    · simp only [minCardVal, hlt, ↓reduceIte, sets, List.any_eq_true, decide_eq_true_eq]
  | node x m z o ihz iho =>
    unfold containsSubset
    by_cases hlt : Y.card < m
    · simp only [minCardVal, hlt, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro X hX hsub
      have hm : m ≤ X.card := hWF.2.2.2.2.1 X hX
      have hcard : X.card ≤ Y.card := Finset.card_le_card hsub
      omega
    · simp only [minCardVal, hlt, ↓reduceIte]
      by_cases hxY : x ∈ Y
      · simp only [hxY, ↓reduceIte, Bool.or_eq_true, ihz hWF.2.2.2.2.2.1, iho hWF.2.2.2.2.2.2,
          sets, List.mem_append, or_and_right, exists_or]
      · simp only [hxY, ↓reduceIte, ihz hWF.2.2.2.2.2.1, sets, List.mem_append]
        constructor
        · rintro ⟨X, hX, hsub⟩
          exact ⟨X, Or.inl hX, hsub⟩
        · rintro ⟨X, hXz | hXo, hsub⟩
          · exact ⟨X, hXz, hsub⟩
          · exact False.elim (hxY (hsub (hWF.2.1 X hXo)))

/-- Cardinality-grouped joint query (`main.tex:557-564`): tests whether `t` contains a subset of
some set in `B`, assuming all sets in `B` have cardinality `c`, using size elimination once per
node and partitioning `B` by `splitState`. -/
@[expose] def jointContainsSubset (t : StaticRadixTrie n) (B : List (Finset (Fin n)))
    (c : ℕ) : Bool :=
  if B.isEmpty ∨ c < t.minCardVal then
    false
  else
    match t with
    | .leaf _ ss => ss.any fun X ↦ B.any fun Y ↦ decide (X ⊆ Y)
    | .node x _ z o =>
      if z.jointContainsSubset B c then
        true
      else
        let B₁ := B.filter fun Y ↦ decide (x ∈ Y)
        o.jointContainsSubset B₁ c

/-- **Correctness of cardinality-grouped joint queries (`main.tex:557-564`)**: for any
well-formed static radix trie `t` and list `B` of sets of cardinality `c`,
`t.jointContainsSubset B c = true` iff there exist `X ∈ t.sets` and `Y ∈ B` with `X ⊆ Y`. -/
theorem jointContainsSubset_eq_true_iff {t : StaticRadixTrie n} (hWF : t.WF)
    {B : List (Finset (Fin n))} {c : ℕ} (hcard : ∀ Y ∈ B, Y.card = c) :
    t.jointContainsSubset B c = true ↔ ∃ X ∈ t.sets, ∃ Y ∈ B, X ⊆ Y := by
  induction t generalizing B with
  | leaf m ss =>
    unfold jointContainsSubset
    by_cases hskip : B.isEmpty ∨ c < m
    · simp only [minCardVal, hskip, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro X hX Y hY hsub
      rcases hskip with hEmpty | hlt
      · simp [List.isEmpty_iff] at hEmpty
        simp [hEmpty] at hY
      · have hm : m ≤ X.card := hWF X hX
        have hXY : X.card ≤ Y.card := Finset.card_le_card hsub
        have hc : Y.card = c := hcard Y hY
        omega
    · simp only [minCardVal, hskip, ↓reduceIte, sets, List.any_eq_true, decide_eq_true_eq]
  | node x m z o ihz iho =>
    unfold jointContainsSubset
    by_cases hskip : B.isEmpty ∨ c < m
    · simp only [minCardVal, hskip, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro X hX Y hY hsub
      rcases hskip with hEmpty | hlt
      · simp [List.isEmpty_iff] at hEmpty
        simp [hEmpty] at hY
      · have hm : m ≤ X.card := hWF.2.2.2.2.1 X hX
        have hXY : X.card ≤ Y.card := Finset.card_le_card hsub
        have hc : Y.card = c := hcard Y hY
        omega
    · simp only [minCardVal, hskip, ↓reduceIte]
      cases hzHit : z.jointContainsSubset B c with
      | true =>
        simp only [↓reduceIte, true_iff]
        rcases (ihz hWF.2.2.2.2.2.1 hcard).mp hzHit with ⟨X, hX, Y, hY, hsub⟩
        exact ⟨X, List.mem_append_left _ hX, Y, hY, hsub⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hcard1 : ∀ Y ∈ B.filter (fun Y ↦ decide (x ∈ Y)), Y.card = c := fun Y hY ↦
          hcard Y (List.mem_filter.mp hY).1
        rw [iho hWF.2.2.2.2.2.2 hcard1]
        simp only [sets, List.mem_append, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨X, hXo, Y, ⟨hYB, _⟩, hsub⟩
          exact ⟨X, Or.inr hXo, Y, hYB, hsub⟩
        · rintro ⟨X, hXz | hXo, Y, hYB, hsub⟩
          · have hHit : z.jointContainsSubset B c = true :=
              (ihz hWF.2.2.2.2.2.1 hcard).mpr ⟨X, hXz, Y, hYB, hsub⟩
            simp [hzHit] at hHit
          · exact ⟨X, hXo, Y, ⟨hYB, hsub (hWF.2.1 X hXo)⟩, hsub⟩

end StaticRadixTrie

section BuildStaticTrie

variable {n : ℕ}

/-- Minimum cardinality of sets in `L` (defaulting to `n + 1` when `L` is empty). -/
@[expose] def listMinCard (L : List (Finset (Fin n))) : ℕ :=
  L.foldl (fun acc s ↦ min acc s.card) (n + 1)

private theorem foldl_min_le_init (L : List (Finset (Fin n))) (init : ℕ) :
    L.foldl (fun acc s ↦ min acc s.card) init ≤ init := by
  induction L generalizing init with
  | nil => exact le_rfl
  | cons s ss ih =>
    exact le_trans (ih (min init s.card)) (min_le_left _ _)

private theorem foldl_min_le_of_mem (L : List (Finset (Fin n))) (init : ℕ)
    {s : Finset (Fin n)} (hs : s ∈ L) :
    L.foldl (fun acc t ↦ min acc t.card) init ≤ s.card := by
  induction L generalizing init with
  | nil => simp at hs
  | cons t ts ih =>
    rcases List.mem_cons.mp hs with hEq | hts
    · rw [hEq]
      exact le_trans (foldl_min_le_init ts (min init t.card)) (min_le_right _ _)
    · exact ih (min init t.card) hts

/-- `listMinCard L` lower-bounds the cardinality of every set in `L`. -/
theorem listMinCard_le_of_mem {L : List (Finset (Fin n))} {s : Finset (Fin n)} (hs : s ∈ L) :
    listMinCard L ≤ s.card :=
  foldl_min_le_of_mem L (n + 1) hs

/-- Number of sets in `L` containing state `x`. -/
@[expose] def countContaining (x : Fin n) (L : List (Finset (Fin n))) : ℕ :=
  L.countP fun s ↦ decide (x ∈ s)

/-- A state `x` is a valid non-degenerate division state for `L` iff some but not all sets in `L`
contain `x` (`main.tex:549-550`). -/
@[expose] def isValidSplit (x : Fin n) (L : List (Finset (Fin n))) : Bool :=
  decide (0 < countContaining x L ∧ countContaining x L < L.length)

/-- Set of coordinates that split `L` nontrivially. -/
def undecidedCoords (L : List (Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ 0 < countContaining x L ∧ countContaining x L < L.length

/-- Variable state ordering (`main.tex:544-550`): selects a non-universal division state `x`
maximizing the number of sets in `L` containing `x`, or `none` if no state splits `L`. -/
@[expose] def chooseSplitState (L : List (Finset (Fin n))) : Option (Fin n) :=
  (List.finRange n).foldl (fun best x ↦
    if isValidSplit x L then
      match best with
      | none => some x
      | some b => if countContaining b L < countContaining x L then some x else some b
    else
      best) none

private def chooseStep (L : List (Finset (Fin n))) (best : Option (Fin n)) (x : Fin n) :
    Option (Fin n) :=
  if isValidSplit x L then
    match best with
    | none => some x
    | some b => if countContaining b L < countContaining x L then some x else some b
  else
    best

private theorem foldl_chooseStep_spec (L : List (Finset (Fin n)))
    (xs : List (Fin n)) (init : Option (Fin n))
    (hinit : ∀ b, init = some b → isValidSplit b L = true) :
    let res := xs.foldl (chooseStep L) init
    (∀ b, res = some b → isValidSplit b L = true) ∧
    (∀ b, res = some b → ∀ y ∈ xs, isValidSplit y L = true →
      countContaining y L ≤ countContaining b L) ∧
    (∀ b₀, init = some b₀ → ∃ b, res = some b ∧ countContaining b₀ L ≤ countContaining b L) ∧
    (res = none → init = none ∧ ∀ y ∈ xs, isValidSplit y L = false) := by
  induction xs generalizing init with
  | nil =>
    refine ⟨hinit, fun _ _ _ hy _ ↦ False.elim (by simp at hy),
      fun b₀ hb₀ ↦ ⟨b₀, hb₀, le_rfl⟩,
      fun hnone ↦ ⟨hnone, fun _ hy ↦ False.elim (by simp at hy)⟩⟩
  | cons x xs ih =>
    have hstepInit : ∀ b, chooseStep L init x = some b → isValidSplit b L = true := by
      intro b hb
      unfold chooseStep at hb
      split_ifs at hb with hvalid
      · cases hinitEq : init with
        | none =>
          simp only [hinitEq, Option.some.injEq] at hb
          exact hb ▸ hvalid
        | some b₀ =>
          simp only [hinitEq] at hb
          split_ifs at hb with hlt
          · simp only [Option.some.injEq] at hb
            exact hb ▸ hvalid
          · simp only [Option.some.injEq] at hb
            exact hb ▸ hinit b₀ hinitEq
      · exact hinit b hb
    rcases ih (chooseStep L init x) hstepInit with ⟨hValidRes, hMaxTail, hMonoTail, hNoneTail⟩
    have hStepMono : ∀ b₀, init = some b₀ →
        ∃ b₁, chooseStep L init x = some b₁ ∧ countContaining b₀ L ≤ countContaining b₁ L := by
      intro b₀ hb₀
      unfold chooseStep
      split_ifs with hvalid
      · simp only [hb₀]
        split_ifs with hlt
        · exact ⟨x, rfl, le_of_lt hlt⟩
        · exact ⟨b₀, rfl, le_rfl⟩
      · exact ⟨b₀, hb₀, le_rfl⟩
    have hStepCoversX : isValidSplit x L = true →
        ∃ b₁, chooseStep L init x = some b₁ ∧ countContaining x L ≤ countContaining b₁ L := by
      intro hx
      unfold chooseStep
      simp only [hx, ↓reduceIte]
      cases hinitEq : init with
      | none => exact ⟨x, rfl, le_rfl⟩
      | some b₀ =>
        dsimp only
        split_ifs with hlt
        · exact ⟨x, rfl, le_rfl⟩
        · exact ⟨b₀, rfl, Nat.le_of_not_lt hlt⟩
    refine ⟨hValidRes, ?_, ?_, ?_⟩
    · intro b hb y hy hyValid
      simp only [List.foldl_cons] at hb
      rcases List.mem_cons.mp hy with rfl | hyt
      · rcases hStepCoversX hyValid with ⟨b₁, hb₁, hle₁⟩
        rcases hMonoTail b₁ hb₁ with ⟨b', hb', hle'⟩
        rw [hb] at hb'
        cases hb'
        exact le_trans hle₁ hle'
      · exact hMaxTail b hb y hyt hyValid
    · intro b₀ hb₀
      rcases hStepMono b₀ hb₀ with ⟨b₁, hb₁, hle₁⟩
      rcases hMonoTail b₁ hb₁ with ⟨b, hb, hle₂⟩
      exact ⟨b, hb, le_trans hle₁ hle₂⟩
    · intro hnone
      simp only [List.foldl_cons] at hnone
      rcases hNoneTail hnone with ⟨hstepNone, hTailFalse⟩
      have hinitNone : init = none := by
        cases hinitEq : init with
        | none => rfl
        | some b₀ =>
          rcases hStepMono b₀ hinitEq with ⟨b₁, hb₁, _⟩
          rw [hstepNone] at hb₁
          cases hb₁
      have hxFalse : isValidSplit x L = false := by
        cases hx : isValidSplit x L with
        | false => rfl
        | true =>
          rcases hStepCoversX hx with ⟨b₁, hb₁, _⟩
          rw [hstepNone] at hb₁
          cases hb₁
      refine ⟨hinitNone, fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyt
      · exact hxFalse
      · exact hTailFalse y hyt

/-- Specification of `chooseSplitState` when a division state is returned: it splits `L`
nontrivially and maximizes `countContaining` among all valid division states
(`main.tex:544-550`). -/
theorem chooseSplitState_some_spec {L : List (Finset (Fin n))} {x : Fin n}
    (hx : chooseSplitState L = some x) :
    0 < countContaining x L ∧ countContaining x L < L.length ∧
      ∀ y : Fin n, 0 < countContaining y L → countContaining y L < L.length →
        countContaining y L ≤ countContaining x L := by
  have hspec := foldl_chooseStep_spec L (List.finRange n) none (fun _ h ↦ by cases h)
  have hEq : (List.finRange n).foldl (chooseStep L) none = some x := hx
  have hvalid : isValidSplit x L = true := hspec.1 x hEq
  have hbounds : 0 < countContaining x L ∧ countContaining x L < L.length := by
    simpa [isValidSplit] using hvalid
  refine ⟨hbounds.1, hbounds.2, fun y hy1 hy2 ↦ ?_⟩
  exact hspec.2.1 x hEq y (List.mem_finRange y) (by simp [isValidSplit, hy1, hy2])

/-- Specification of `chooseSplitState` when `none` is returned: no coordinate splits `L`. -/
theorem chooseSplitState_none_spec {L : List (Finset (Fin n))}
    (hnone : chooseSplitState L = none) (y : Fin n) :
    countContaining y L = 0 ∨ countContaining y L = L.length := by
  have hspec := foldl_chooseStep_spec L (List.finRange n) none (fun _ h ↦ by cases h)
  have hEq : (List.finRange n).foldl (chooseStep L) none = none := hnone
  have hyFalse : isValidSplit y L = false := (hspec.2.2.2 hEq).2 y (List.mem_finRange y)
  have hle : countContaining y L ≤ L.length := List.countP_le_length
  simp only [isValidSplit, decide_eq_false_iff_not, not_and_or, not_lt] at hyFalse
  omega

private theorem countContaining_eq_filter_length (x : Fin n) (L : List (Finset (Fin n))) :
    countContaining x L = (L.filter fun s ↦ decide (x ∈ s)).length := by
  simp [countContaining, List.countP_eq_length_filter]

private theorem perm_partition_trie {α : Type*} (p : α → Bool) (L : List α) :
    ((L.partition p).1 ++ (L.partition p).2).Perm L := by
  rw [List.partition_eq_filter_filter]
  have h : (L.filter (fun x ↦ !p x) ++ L.filter p).Perm L := by
    induction L with
    | nil => simp
    | cons x xs ih =>
      cases hx : p x
      · simp only [List.filter_cons, hx, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
          List.cons_append]
        exact ih.cons x
      · simp only [List.filter_cons, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact List.perm_middle.trans (ih.cons x)
  exact List.perm_append_comm.trans h

/-- Splitting `L` by a valid division state strictly decreases both partition lengths. -/
theorem partition_lengths_lt {L : List (Finset (Fin n))} {x : Fin n}
    (hpos : 0 < countContaining x L) (hlt : countContaining x L < L.length) :
    (L.partition fun s ↦ decide (x ∉ s)).1.length < L.length ∧
      (L.partition fun s ↦ decide (x ∉ s)).2.length < L.length := by
  have hsum : (L.partition fun s ↦ decide (x ∉ s)).1.length +
      (L.partition fun s ↦ decide (x ∉ s)).2.length = L.length := by
    simpa [List.length_append] using
      (perm_partition_trie (fun s : Finset (Fin n) ↦ decide (x ∉ s)) L).length_eq
  have h2 : (L.partition fun s ↦ decide (x ∉ s)).2.length = countContaining x L := by
    rw [List.partition_eq_filter_filter, countContaining_eq_filter_length]
    dsimp only
    congr 1
    apply List.filter_congr
    intro s _
    simp
  omega

/-- **Static radix trie constructor (`BuildStaticTrie`, `main.tex:341, 536-568`)** with variable
state ordering, leaf threshold `minLeaf`, path compression, and stored subtree minimum
cardinalities. -/
@[expose] def buildStaticTrie (minLeaf : ℕ) (L : List (Finset (Fin n))) : StaticRadixTrie n :=
  if L.length ≤ minLeaf then
    .leaf (listMinCard L) L
  else
    match h : chooseSplitState L with
    | none => .leaf (listMinCard L) L
    | some x =>
      let part := L.partition fun s ↦ decide (x ∉ s)
      .node x (listMinCard L)
        (buildStaticTrie minLeaf part.1)
        (buildStaticTrie minLeaf part.2)
termination_by L.length
decreasing_by
  · exact (partition_lengths_lt (chooseSplitState_some_spec h).1
      (chooseSplitState_some_spec h).2.1).1
  · exact (partition_lengths_lt (chooseSplitState_some_spec h).1
      (chooseSplitState_some_spec h).2.1).2

/-- The flattened list of subsets stored in `buildStaticTrie minLeaf L` is a permutation of `L`. -/
theorem buildStaticTrie_sets_perm (minLeaf : ℕ) (L : List (Finset (Fin n))) :
    (buildStaticTrie minLeaf L).sets.Perm L := by
  rw [buildStaticTrie]
  split_ifs with hle
  · exact List.Perm.refl L
  · split
    · exact List.Perm.refl L
    · rename_i x hx
      have hspec := chooseSplitState_some_spec hx
      have _h1 : (L.partition fun s ↦ decide (x ∉ s)).1.length < L.length :=
        (partition_lengths_lt hspec.1 hspec.2.1).1
      have _h2 : (L.partition fun s ↦ decide (x ∉ s)).2.length < L.length :=
        (partition_lengths_lt hspec.1 hspec.2.1).2
      have ih1 := buildStaticTrie_sets_perm minLeaf (L.partition fun s ↦ decide (x ∉ s)).1
      have ih2 := buildStaticTrie_sets_perm minLeaf (L.partition fun s ↦ decide (x ∉ s)).2
      have hp := perm_partition_trie (fun s : Finset (Fin n) ↦ decide (x ∉ s)) L
      exact (ih1.append ih2).trans hp
termination_by L.length
decreasing_by
  · exact _h1
  · exact _h2

/-- Membership characterization for `buildStaticTrie`. -/
@[simp] theorem mem_buildStaticTrie_sets {minLeaf : ℕ} {L : List (Finset (Fin n))}
    {s : Finset (Fin n)} :
    s ∈ (buildStaticTrie minLeaf L).sets ↔ s ∈ L :=
  (buildStaticTrie_sets_perm minLeaf L).mem_iff

/-- `buildStaticTrie minLeaf L` is always structurally well-formed. -/
theorem buildStaticTrie_wf (minLeaf : ℕ) (L : List (Finset (Fin n))) :
    (buildStaticTrie minLeaf L).WF := by
  rw [buildStaticTrie]
  split_ifs with hle
  · intro s hs
    exact listMinCard_le_of_mem hs
  · split
    · intro s hs
      exact listMinCard_le_of_mem hs
    · rename_i x hx
      have hspec := chooseSplitState_some_spec hx
      have hlt := partition_lengths_lt hspec.1 hspec.2.1
      have _h1 := hlt.1
      have _h2 := hlt.2
      let part := L.partition fun s ↦ decide (x ∉ s)
      have hperm1 := buildStaticTrie_sets_perm minLeaf part.1
      have hperm2 := buildStaticTrie_sets_perm minLeaf part.2
      have hpart1_mem : ∀ s ∈ part.1, s ∈ L ∧ x ∉ s := by
        intro s hs
        simpa [part, List.partition_eq_filter_filter, List.mem_filter] using hs
      have hpart2_mem : ∀ s ∈ part.2, s ∈ L ∧ x ∈ s := by
        intro s hs
        simpa [part, List.partition_eq_filter_filter, List.mem_filter] using hs
      have hsum : part.1.length + part.2.length = L.length := by
        have hp := (perm_partition_trie (fun s : Finset (Fin n) ↦ decide (x ∉ s)) L).length_eq
        rw [List.length_append] at hp
        exact hp
      have hne1 : part.1 ≠ [] := by
        intro hEmpty
        have hlen0 : part.1.length = 0 := by simp [hEmpty]
        have h2lt : part.2.length < L.length := _h2
        omega
      have hne2 : part.2 ≠ [] := by
        intro hEmpty
        have hlen0 : part.2.length = 0 := by simp [hEmpty]
        have h1lt : part.1.length < L.length := _h1
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, buildStaticTrie_wf minLeaf part.1,
        buildStaticTrie_wf minLeaf part.2⟩
      · intro s hs
        exact (hpart1_mem s (hperm1.mem_iff.mp hs)).2
      · intro s hs
        exact (hpart2_mem s (hperm2.mem_iff.mp hs)).2
      · intro hEmpty
        exact hne1 (List.Perm.nil_eq (hEmpty ▸ hperm1)).symm
      · intro hEmpty
        exact hne2 (List.Perm.nil_eq (hEmpty ▸ hperm2)).symm
      · intro s hs
        rcases List.mem_append.mp hs with hs1 | hs2
        · exact listMinCard_le_of_mem (hpart1_mem s (hperm1.mem_iff.mp hs1)).1
        · exact listMinCard_le_of_mem (hpart2_mem s (hperm2.mem_iff.mp hs2)).1
termination_by L.length
decreasing_by
  · exact _h1
  · exact _h2

private theorem countContaining_zero_iff (x : Fin n) (L : List (Finset (Fin n))) :
    countContaining x L = 0 ↔ ∀ s ∈ L, x ∉ s := by
  simp [countContaining, List.countP_eq_zero]

private theorem countContaining_eq_length_iff (x : Fin n) (L : List (Finset (Fin n))) :
    countContaining x L = L.length ↔ ∀ s ∈ L, x ∈ s := by
  simp [countContaining, List.countP_eq_length]

private theorem undecidedCoords_partition_ssubset {L : List (Finset (Fin n))} {x : Fin n}
    (hx : x ∈ undecidedCoords L) :
    undecidedCoords (L.partition fun s ↦ decide (x ∉ s)).1 ⊂ undecidedCoords L ∧
      undecidedCoords (L.partition fun s ↦ decide (x ∉ s)).2 ⊂ undecidedCoords L := by
  have hpartSub : ∀ (p : Finset (Fin n) → Bool),
      undecidedCoords (L.filter p) ⊆ undecidedCoords L := by
    intro p y hy
    rcases Finset.mem_filter.mp hy with ⟨_, hypos, hylt⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_, ?_⟩
    · by_contra hzero
      have h0 : countContaining y L = 0 := by omega
      have hall := (countContaining_zero_iff y L).mp h0
      have h0' : countContaining y (L.filter p) = 0 :=
        (countContaining_zero_iff y _).mpr fun s hs ↦ hall s (List.mem_filter.mp hs).1
      omega
    · by_contra hge
      have hle : countContaining y L ≤ L.length := List.countP_le_length
      have hfull : countContaining y L = L.length := by omega
      have hall := (countContaining_eq_length_iff y L).mp hfull
      have hfull' : countContaining y (L.filter p) = (L.filter p).length :=
        (countContaining_eq_length_iff y _).mpr fun s hs ↦ hall s (List.mem_filter.mp hs).1
      omega
  rw [List.partition_eq_filter_filter]
  dsimp only
  constructor
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨hpartSub _, ?_⟩
    intro hEq
    have hx' : x ∈ undecidedCoords (L.filter fun s ↦ decide (x ∉ s)) := hEq.symm ▸ hx
    have hpos := (Finset.mem_filter.mp hx').2.1
    have h0 : countContaining x (L.filter fun s ↦ decide (x ∉ s)) = 0 :=
      (countContaining_zero_iff x _).mpr fun s hs ↦ by simpa using (List.mem_filter.mp hs).2
    omega
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨hpartSub _, ?_⟩
    intro hEq
    have hx' : x ∈ undecidedCoords (L.filter (not ∘ fun s ↦ decide (x ∉ s))) := hEq.symm ▸ hx
    have hlt := (Finset.mem_filter.mp hx').2.2
    have hfull : countContaining x (L.filter (not ∘ fun s ↦ decide (x ∉ s))) =
        (L.filter (not ∘ fun s ↦ decide (x ∉ s))).length :=
      (countContaining_eq_length_iff x _).mpr fun s hs ↦ by simpa using (List.mem_filter.mp hs).2
    omega

private theorem length_le_two_pow_undecidedCoords {L : List (Finset (Fin n))} (hNodup : L.Nodup) :
    L.length ≤ 2 ^ (undecidedCoords L).card := by
  let f : Finset (Fin n) → Finset (Fin n) := fun s ↦ s ∩ undecidedCoords L
  have hmaps : ∀ s ∈ L.toFinset, f s ∈ (undecidedCoords L).powerset := by
    intro s _
    exact Finset.mem_powerset.mpr Finset.inter_subset_right
  have hinj : Set.InjOn f (L.toFinset : Set (Finset (Fin n))) := by
    intro s hs t ht hEq
    have hsL : s ∈ L := List.mem_toFinset.mp hs
    have htL : t ∈ L := List.mem_toFinset.mp ht
    ext y
    by_cases hy : y ∈ undecidedCoords L
    · have h1 : y ∈ s ∩ undecidedCoords L ↔ y ∈ t ∩ undecidedCoords L := by
        rw [show s ∩ undecidedCoords L = t ∩ undecidedCoords L from hEq]
      simpa [Finset.mem_inter, hy] using h1
    · have hle : countContaining y L ≤ L.length := List.countP_le_length
      have hnot : ¬ (0 < countContaining y L ∧ countContaining y L < L.length) := by
        simpa [undecidedCoords] using hy
      have hcases : countContaining y L = 0 ∨ countContaining y L = L.length := by omega
      rcases hcases with h0 | hfull
      · have hall := (countContaining_zero_iff y L).mp h0
        exact ⟨fun h ↦ False.elim (hall s hsL h), fun h ↦ False.elim (hall t htL h)⟩
      · have hall := (countContaining_eq_length_iff y L).mp hfull
        exact ⟨fun _ ↦ hall t htL, fun _ ↦ hall s hsL⟩
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [List.toFinset_card_of_nodup hNodup, Finset.card_powerset] at hcard
  exact hcard

private theorem buildStaticTrie_height_le_undecided (minLeaf : ℕ) (L : List (Finset (Fin n))) :
    (buildStaticTrie minLeaf L).height ≤ (undecidedCoords L).card := by
  rw [buildStaticTrie]
  split_ifs with hle
  · simp [StaticRadixTrie.height]
  · split
    · simp [StaticRadixTrie.height]
    · rename_i x hx
      have hspec := chooseSplitState_some_spec hx
      have hxU : x ∈ undecidedCoords L :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hspec.1, hspec.2.1⟩
      have hlt := partition_lengths_lt hspec.1 hspec.2.1
      have _h1 := hlt.1
      have _h2 := hlt.2
      have hsub := undecidedCoords_partition_ssubset hxU
      have ih1 := buildStaticTrie_height_le_undecided minLeaf
        (L.partition fun s ↦ decide (x ∉ s)).1
      have ih2 := buildStaticTrie_height_le_undecided minLeaf
        (L.partition fun s ↦ decide (x ∉ s)).2
      have hc1 := Finset.card_lt_card hsub.1
      have hc2 := Finset.card_lt_card hsub.2
      simp only [StaticRadixTrie.height]
      omega
termination_by L.length
decreasing_by
  · exact _h1
  · exact _h2

private theorem buildStaticTrie_height_le_undecided_sub_one {minLeaf : ℕ} (hmin : 2 ≤ minLeaf)
    {L : List (Finset (Fin n))} (hNodup : L.Nodup) :
    (buildStaticTrie minLeaf L).height ≤ (undecidedCoords L).card - 1 := by
  rw [buildStaticTrie]
  split_ifs with hle
  · simp [StaticRadixTrie.height]
  · split
    · simp [StaticRadixTrie.height]
    · rename_i x hx
      have hspec := chooseSplitState_some_spec hx
      have hxU : x ∈ undecidedCoords L :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hspec.1, hspec.2.1⟩
      have hlt := partition_lengths_lt hspec.1 hspec.2.1
      have _h1 := hlt.1
      have _h2 := hlt.2
      have hsub := undecidedCoords_partition_ssubset hxU
      have hNodup1 : (L.partition fun s ↦ decide (x ∉ s)).1.Nodup := by
        rw [List.partition_eq_filter_filter]
        exact hNodup.filter _
      have hNodup2 : (L.partition fun s ↦ decide (x ∉ s)).2.Nodup := by
        rw [List.partition_eq_filter_filter]
        exact hNodup.filter _
      have ih1 := buildStaticTrie_height_le_undecided_sub_one hmin hNodup1
      have ih2 := buildStaticTrie_height_le_undecided_sub_one hmin hNodup2
      have hc1 := Finset.card_lt_card hsub.1
      have hc2 := Finset.card_lt_card hsub.2
      have hUge2 : 2 ≤ (undecidedCoords L).card := by
        by_contra hlt2
        have hlenLe := length_le_two_pow_undecidedCoords hNodup
        have hcases : (undecidedCoords L).card = 0 ∨ (undecidedCoords L).card = 1 := by omega
        rcases hcases with h0 | h1
        · rw [h0] at hlenLe; omega
        · rw [h1] at hlenLe; omega
      simp only [StaticRadixTrie.height]
      omega
termination_by L.length
decreasing_by
  · exact _h1
  · exact _h2

/-- **Trie depth bound (`main.tex:567`)**: the static radix trie has height at most `n`. -/
theorem buildStaticTrie_height_le (minLeaf : ℕ) (L : List (Finset (Fin n))) :
    (buildStaticTrie minLeaf L).height ≤ n := by
  have h1 := buildStaticTrie_height_le_undecided minLeaf L
  have h2 : (undecidedCoords L).card ≤ n := by simpa using Finset.card_le_univ (undecidedCoords L)
  exact le_trans h1 h2

/-- **Strict `< n` levels bound (`main.tex:567`)**: for duplicate-free `L`, leaf threshold
`minLeaf ≥ 2` (e.g. `MIN = 10` in the paper), and `n ≥ 1`, the static radix trie has strictly
fewer than `n` splitting levels. -/
theorem buildStaticTrie_height_lt {minLeaf : ℕ} (hmin : 2 ≤ minLeaf) (hn : 1 ≤ n)
    {L : List (Finset (Fin n))} (hNodup : L.Nodup) :
    (buildStaticTrie minLeaf L).height < n := by
  have h1 := buildStaticTrie_height_le_undecided_sub_one hmin hNodup
  have h2 : (undecidedCoords L).card ≤ n := by simpa using Finset.card_le_univ (undecidedCoords L)
  omega

/-- **`O(|L_BFS| · n²)` trie build work bound (`main.tex:567`)**: total internal work is at most
`n² · |L|` (and total build work including leaf writes is at most `(n² + 1) · |L|`). -/
theorem buildStaticTrie_internalWork_le (minLeaf : ℕ) (L : List (Finset (Fin n))) :
    (buildStaticTrie minLeaf L).internalWork ≤ n ^ 2 * L.length := by
  have hwork := (buildStaticTrie minLeaf L).internalWork_le_height_mul
  have hh := buildStaticTrie_height_le minLeaf L
  have hlen : (buildStaticTrie minLeaf L).sets.length = L.length :=
    (buildStaticTrie_sets_perm minLeaf L).length_eq
  rw [hlen] at hwork
  calc
    (buildStaticTrie minLeaf L).internalWork
        ≤ (buildStaticTrie minLeaf L).height * n * L.length := hwork
    _ ≤ n * n * L.length := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)
    _ = n ^ 2 * L.length := by rw [sq]

/-- Total build work (internal node splits + leaf bucket writes) is at most
`(n² + 1) · |L|` (`main.tex:567`). -/
theorem buildStaticTrie_buildWork_le (minLeaf : ℕ) (L : List (Finset (Fin n))) :
    (buildStaticTrie minLeaf L).buildWork ≤ (n ^ 2 + 1) * L.length := by
  have hwork := (buildStaticTrie minLeaf L).buildWork_le_height_mul
  have hh := buildStaticTrie_height_le minLeaf L
  have hlen : (buildStaticTrie minLeaf L).sets.length = L.length :=
    (buildStaticTrie_sets_perm minLeaf L).length_eq
  rw [hlen] at hwork
  calc
    (buildStaticTrie minLeaf L).buildWork
        ≤ ((buildStaticTrie minLeaf L).height * n + 1) * L.length := hwork
    _ ≤ (n * n + 1) * L.length :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh) 1)
    _ = (n ^ 2 + 1) * L.length := by rw [sq]

end BuildStaticTrie

end Papers.arxiv_2207_05495
