module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jagadish Bapanapally and Ruben Gamboa, "A Free Group of Rotations of Rank 2", arXiv:2205.11699
(EPTCS 359, 2022, pp. 76-82; DOI: 10.4204/EPTCS.359.8), https://arxiv.org/abs/2205.11699.
Original paper copyright (c) 2022 J. Bapanapally and R. Gamboa, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import TauCeti.GroupTheory.FreeGroup.StartsWith

/-!
# A Free Group of Reduced Words

This file formalizes Section 2 (A Free Group of Reduced Words) of Jagadish Bapanapally and
Ruben Gamboa, "A Free Group of Rotations of Rank 2" (`arXiv:2205.11699`, EPTCS 359, 2022,
pp. 76–82), constructing the group of reduced words on `{a, b}` (via `Fin 2 × Bool` with `0`
for `a`, `1` for `b`, `true` for generators, and `false` for inverses) and establishing its
canonical isomorphism with `FreeGroup (Fin 2)`.

Weak words are modeled as `List (α × Bool)` (specialized to `List (Fin 2 × Bool)` for rank 2),
and reduced words use Mathlib's `FreeGroup.IsReduced`.

## Main declarations

* `Papers.arxiv_2205_11699.wordFlip`, `Papers.arxiv_2205_11699.wordInverse`,
  `Papers.arxiv_2205_11699.wordFix`, `Papers.arxiv_2205_11699.wordCompose`: sign flip,
  formal inverse (`FreeGroup.invRev`), tail-recursive reduction (`FreeGroup.reduce`), and word
  composition.
* `Papers.arxiv_2205_11699.wordFix_append_wordFix_right`,
  `Papers.arxiv_2205_11699.wordFix_reverse`, `Papers.arxiv_2205_11699.wordCompose_assoc`,
  `Papers.arxiv_2205_11699.wordCompose_wordInverse`,
  `Papers.arxiv_2205_11699.wordInverse_wordCompose`: reduction, associativity, and inverse laws.
* `Papers.arxiv_2205_11699.RankTwoReducedWord`,
  `Papers.arxiv_2205_11699.instGroupRankTwoReducedWord`,
  `Papers.arxiv_2205_11699.rankTwoReducedWordEquivFreeGroup`: the structure of rank-2 reduced
  words, its `Group` instance, and its canonical isomorphism to `FreeGroup (Fin 2)`.
* `Papers.arxiv_2205_11699.IsAWord`, `Papers.arxiv_2205_11699.IsAInvWord`,
  `Papers.arxiv_2205_11699.IsBWord`, `Papers.arxiv_2205_11699.IsBInvWord`,
  `Papers.arxiv_2205_11699.isReduced_iff_branches`,
  `Papers.arxiv_2205_11699.setOf_isReduced_eq_union`,
  `Papers.arxiv_2205_11699.pairwise_disjoint_wordBranches`,
  `Papers.arxiv_2205_11699.univ_eq_union_startsWith_rankTwo`,
  `Papers.arxiv_2205_11699.pairwise_disjoint_startsWith_rankTwo`: five-way branch partition into
  `{[]}` (or `{1}`), `W(a)`, `W(a⁻¹)`, `W(b)`, `W(b⁻¹)` on reduced words and `FreeGroup (Fin 2)`.

## Source correspondence

All items correspond to Section 2 (A Free Group of Reduced Words) of `arXiv:2205.11699`:

* `word-flip` ↦ `Papers.arxiv_2205_11699.wordFlip` (`wordFlip_def`, `wordFlip_nil`,
  `wordFlip_cons`, `wordFlip_wordFlip`, `wordFlip_append`, `wordFlip_reverse`, `length_wordFlip`).
* `word-inverse` ↦ `Papers.arxiv_2205_11699.wordInverse` (`wordInverse_def`,
  `wordInverse_eq_invRev`, `wordInverse_nil`, `wordInverse_cons`, `wordInverse_wordInverse`,
  `wordInverse_append`, `length_wordInverse`).
* `word-fix` ↦ `Papers.arxiv_2205_11699.wordFix` (`wordFix_nil`, `wordFix_cons`,
  `wordFix_eq_reduce`, `wordFix_wordFix`, `wordFix_wordFlip`, `wordFix_wordInverse`,
  `wordFix_eq_of_isReduced`, `isReduced_iff_wordFix_eq`).
* `compose` ↦ `Papers.arxiv_2205_11699.wordCompose` (`wordCompose_def`).
* `a-wordp`, `a-inv-wordp`, `b-wordp`, `b-inv-wordp` ↦ `Papers.arxiv_2205_11699.IsAWord`
  (`isAWord_def`, `isAWord_iff`, `isAWord_singleton_zero_true`),
  `Papers.arxiv_2205_11699.IsAInvWord` (`isAInvWord_def`, `isAInvWord_iff`,
  `isAInvWord_singleton_zero_false`), `Papers.arxiv_2205_11699.IsBWord` (`isBWord_def`,
  `isBWord_iff`, `isBWord_singleton_one_true`), `Papers.arxiv_2205_11699.IsBInvWord`
  (`isBInvWord_def`, `isBInvWord_iff`, `isBInvWord_singleton_one_false`).
* `reducedwordp` ↦ `Papers.arxiv_2205_11699.isReduced_iff_branches`.
* Partition $W(a,b) = \{\text{'}()\} \cup W(a) \cup W(a^{-1}) \cup W(b) \cup W(b^{-1})$ ↦
  `Papers.arxiv_2205_11699.setOf_isReduced_eq_union`,
  `Papers.arxiv_2205_11699.pairwise_disjoint_wordBranches`,
  `Papers.arxiv_2205_11699.univ_eq_union_startsWith_rankTwo`,
  `Papers.arxiv_2205_11699.pairwise_disjoint_startsWith_rankTwo`,
  `Papers.arxiv_2205_11699.mem_startsWith_zero_true_iff_isAWord`,
  `Papers.arxiv_2205_11699.mem_startsWith_zero_false_iff_isAInvWord`,
  `Papers.arxiv_2205_11699.mem_startsWith_one_true_iff_isBWord`,
  `Papers.arxiv_2205_11699.mem_startsWith_one_false_iff_isBInvWord`.
* `weak-wordp-equivalent` & `closure-prop` ↦ `Papers.arxiv_2205_11699.isReduced_wordFix`,
  `Papers.arxiv_2205_11699.isReduced_wordCompose`.
* Associativity & `compose-assoc-lemma1` ↦
  `Papers.arxiv_2205_11699.wordFix_append_wordFix_right`,
  `Papers.arxiv_2205_11699.wordFix_reverse`, `Papers.arxiv_2205_11699.wordCompose_assoc`,
  `Papers.arxiv_2205_11699.wordCompose_nil_left`,
  `Papers.arxiv_2205_11699.wordCompose_nil_right`.
* Reducedness & `reduced-inverse` ↦ `Papers.arxiv_2205_11699.isReduced_reverse`,
  `Papers.arxiv_2205_11699.isReduced_wordFlip`, `Papers.arxiv_2205_11699.isReduced_wordInverse`,
  `Papers.arxiv_2205_11699.wordCompose_wordInverse`,
  `Papers.arxiv_2205_11699.wordInverse_wordCompose`.
* Group structure on $W(a, b)$ and $F_2$ isomorphism ↦
  `Papers.arxiv_2205_11699.RankTwoReducedWord`,
  `Papers.arxiv_2205_11699.instGroupRankTwoReducedWord`,
  `Papers.arxiv_2205_11699.rankTwoReducedWordEquivFreeGroup`.
-/

public section

namespace Papers.arxiv_2205_11699

open FreeGroup

section WordOperations

variable {α : Type*}

/-- Flip the sign of every letter in a weak word, replacing each generator by its formal inverse
and vice versa (`word-flip`). -/
def wordFlip (w : List (α × Bool)) : List (α × Bool) :=
  w.map fun p ↦ (p.1, !p.2)

/-- Definitional expansion of `wordFlip`. -/
theorem wordFlip_def (w : List (α × Bool)) :
    wordFlip w = w.map fun p ↦ (p.1, !p.2) := by
  rw [wordFlip]

@[simp, grind =]
theorem wordFlip_nil : wordFlip ([] : List (α × Bool)) = [] := by
  rw [wordFlip_def, List.map_nil]

@[simp, grind =]
theorem wordFlip_cons (p : α × Bool) (w : List (α × Bool)) :
    wordFlip (p :: w) = (p.1, !p.2) :: wordFlip w := by
  rw [wordFlip_def, List.map_cons, ← wordFlip_def]

@[simp, grind =]
theorem wordFlip_wordFlip (w : List (α × Bool)) : wordFlip (wordFlip w) = w := by
  rw [wordFlip_def, wordFlip_def, List.map_map]
  simp [Function.comp_def]

@[simp, grind =]
theorem wordFlip_append (u v : List (α × Bool)) :
    wordFlip (u ++ v) = wordFlip u ++ wordFlip v := by
  simp only [wordFlip_def, List.map_append]

@[simp, grind =]
theorem wordFlip_reverse (w : List (α × Bool)) :
    wordFlip w.reverse = (wordFlip w).reverse := by
  simp only [wordFlip_def, List.map_reverse]

/-- `wordFlip` preserves word length. -/
theorem length_wordFlip (w : List (α × Bool)) : (wordFlip w).length = w.length := by
  rw [wordFlip_def, List.length_map]

/-- Formal inverse of a weak word, obtained by flipping each letter's sign and reversing the
list (`word-inverse`). -/
def wordInverse (w : List (α × Bool)) : List (α × Bool) :=
  (wordFlip w).reverse

/-- Definitional expansion of `wordInverse`. -/
theorem wordInverse_def (w : List (α × Bool)) : wordInverse w = (wordFlip w).reverse := by
  rw [wordInverse]

/-- `wordInverse` coincides with Mathlib's `FreeGroup.invRev`. -/
theorem wordInverse_eq_invRev (w : List (α × Bool)) : wordInverse w = invRev w := by
  rw [wordInverse_def, wordFlip_def, invRev]

@[simp, grind =]
theorem wordInverse_nil : wordInverse ([] : List (α × Bool)) = [] := by
  rw [wordInverse_def, wordFlip_nil, List.reverse_nil]

@[simp, grind =]
theorem wordInverse_cons (p : α × Bool) (w : List (α × Bool)) :
    wordInverse (p :: w) = wordInverse w ++ [(p.1, !p.2)] := by
  rw [wordInverse_def, wordFlip_cons, List.reverse_cons, ← wordInverse_def]

/-- Applying `wordInverse` twice recovers the original weak word. -/
@[simp, grind =]
theorem wordInverse_wordInverse (w : List (α × Bool)) : wordInverse (wordInverse w) = w := by
  simp only [wordInverse_def, wordFlip_reverse, wordFlip_wordFlip, List.reverse_reverse]

@[simp, grind =]
theorem wordInverse_append (u v : List (α × Bool)) :
    wordInverse (u ++ v) = wordInverse v ++ wordInverse u := by
  simp only [wordInverse_def, wordFlip_append, List.reverse_append]

/-- `wordInverse` preserves word length. -/
theorem length_wordInverse (w : List (α × Bool)) : (wordInverse w).length = w.length := by
  rw [wordInverse_def, List.length_reverse, length_wordFlip]

section Reduce

variable [DecidableEq α]

/-- Recursively reduce a weak word from the tail by deleting adjacent inverse pairs
(`word-fix`). -/
def wordFix : List (α × Bool) → List (α × Bool)
  | [] => []
  | p :: w =>
    match wordFix w with
    | [] => [p]
    | q :: rest =>
      if p.1 = q.1 ∧ p.2 = !q.2 then rest else p :: q :: rest

@[simp, grind =]
theorem wordFix_nil : wordFix ([] : List (α × Bool)) = [] := by
  rw [wordFix]

@[simp, grind =]
theorem wordFix_cons (p : α × Bool) (w : List (α × Bool)) :
    wordFix (p :: w) =
      match wordFix w with
      | [] => [p]
      | q :: rest =>
        if p.1 = q.1 ∧ p.2 = !q.2 then rest else p :: q :: rest := by
  conv_lhs => rw [wordFix]
  rfl

/-- `wordFix` agrees with Mathlib's `FreeGroup.reduce` on every weak word. -/
theorem wordFix_eq_reduce (w : List (α × Bool)) : wordFix w = reduce w := by
  induction w with
  | nil => simp [wordFix_nil]
  | cons p w ih =>
    rw [wordFix_cons, reduce.cons, ih]
    cases reduce w <;> rfl

/-- `wordFix` is idempotent on all weak words. -/
@[simp, grind =]
theorem wordFix_wordFix (w : List (α × Bool)) : wordFix (wordFix w) = wordFix w := by
  rw [wordFix_eq_reduce, wordFix_eq_reduce, reduce.idem]

/-- Applying `wordFix` to any weak word produces a reduced word (`weak-wordp-equivalent`). -/
theorem isReduced_wordFix (w : List (α × Bool)) : IsReduced (wordFix w) := by
  rw [isReduced_iff_reduce_eq, ← wordFix_eq_reduce, wordFix_wordFix]

/-- A reduced word is fixed by `wordFix`. -/
theorem wordFix_eq_of_isReduced {w : List (α × Bool)} (hw : IsReduced w) : wordFix w = w := by
  rw [wordFix_eq_reduce, hw.reduce_eq]

/-- A weak word is reduced if and only if it is fixed by `wordFix`. -/
theorem isReduced_iff_wordFix_eq {w : List (α × Bool)} : IsReduced w ↔ wordFix w = w := by
  rw [wordFix_eq_reduce, isReduced_iff_reduce_eq]

/-- `wordFix` commutes with `wordFlip`. -/
@[simp, grind =]
theorem wordFix_wordFlip (w : List (α × Bool)) :
    wordFix (wordFlip w) = wordFlip (wordFix w) := by
  induction w with
  | nil => rw [wordFlip_nil, wordFix_nil, wordFlip_nil]
  | cons p w ih =>
    rw [wordFlip_cons, wordFix_cons, wordFix_cons, ih]
    cases wordFix w with
    | nil => rw [wordFlip_cons, wordFlip_nil]
    | cons q rest =>
      cases p with | mk p₁ p₂ =>
      cases q with | mk q₁ q₂ =>
      cases p₂ <;> cases q₂ <;> simp only [wordFlip_cons, Bool.not_true, Bool.not_false] <;>
        split_ifs <;> rfl

/-- `wordFix` commutes with `wordInverse`. -/
@[simp, grind =]
theorem wordFix_wordInverse (w : List (α × Bool)) :
    wordFix (wordInverse w) = wordInverse (wordFix w) := by
  rw [wordFix_eq_reduce, wordInverse_eq_invRev, reduce_invRev, ← wordFix_eq_reduce,
    ← wordInverse_eq_invRev]

/-- `wordFix` commutes with list reversal for all weak words. While the paper's prose mentions
reduced words, its associativity derivation uses this identity for general weak words. -/
@[simp, grind =]
theorem wordFix_reverse (w : List (α × Bool)) :
    wordFix w.reverse = (wordFix w).reverse := by
  have hrev : w.reverse = wordInverse (wordFlip w) := by
    rw [wordInverse_def, wordFlip_wordFlip]
  rw [hrev, wordFix_wordInverse, wordFix_wordFlip, wordInverse_def, wordFlip_wordFlip]

/-- Reducing a suffix `y ++ z` before prepending `x` and reducing gives the same result as
reducing `x ++ y ++ z` directly (`compose-assoc-lemma1`). -/
theorem wordFix_append_wordFix_right (x y z : List (α × Bool)) :
    wordFix (x ++ wordFix (y ++ z)) = wordFix (x ++ y ++ z) := by
  induction x with
  | nil => simp
  | cons p x ih =>
    simp only [List.cons_append, wordFix_cons, ih]

/-- Group composition of two weak words, formed by appending them and reducing adjacent inverse
pairs (`compose`). -/
def wordCompose (x y : List (α × Bool)) : List (α × Bool) :=
  wordFix (x ++ y)

/-- Definitional expansion of `wordCompose`. -/
theorem wordCompose_def (x y : List (α × Bool)) : wordCompose x y = wordFix (x ++ y) := by
  rw [wordCompose]

/-- Composing any two weak words produces a reduced word (`closure-prop`). -/
theorem isReduced_wordCompose (x y : List (α × Bool)) : IsReduced (wordCompose x y) :=
  wordCompose_def x y ▸ isReduced_wordFix (x ++ y)

/-- `wordCompose` is associative on all weak words. -/
theorem wordCompose_assoc (x y z : List (α × Bool)) :
    wordCompose (wordCompose x y) z = wordCompose x (wordCompose y z) :=
  calc
    wordCompose (wordCompose x y) z
      = wordFix (wordFix (x ++ y) ++ z) := by rw [wordCompose_def, wordCompose_def]
    _ = (wordFix (wordFix (x ++ y) ++ z)).reverse.reverse := (List.reverse_reverse _).symm
    _ = (wordFix (wordFix (x ++ y) ++ z).reverse).reverse := by rw [wordFix_reverse]
    _ = (wordFix (z.reverse ++ (wordFix (x ++ y)).reverse)).reverse := by rw [List.reverse_append]
    _ = (wordFix (z.reverse ++ wordFix (x ++ y).reverse)).reverse := by rw [wordFix_reverse]
    _ = (wordFix (z.reverse ++ wordFix (y.reverse ++ x.reverse))).reverse := by
      rw [List.reverse_append]
    _ = (wordFix (z.reverse ++ y.reverse ++ x.reverse)).reverse := by
      rw [wordFix_append_wordFix_right]
    _ = wordFix (z.reverse ++ y.reverse ++ x.reverse).reverse := (wordFix_reverse _).symm
    _ = wordFix (x ++ y ++ z) := by simp [List.append_assoc]
    _ = wordFix (x ++ wordFix (y ++ z)) := (wordFix_append_wordFix_right x y z).symm
    _ = wordCompose x (wordCompose y z) := by rw [← wordCompose_def, ← wordCompose_def]

/-- The empty word is a left identity for `wordCompose` on reduced words. -/
theorem wordCompose_nil_left {x : List (α × Bool)} (hx : IsReduced x) :
    wordCompose [] x = x := by
  simpa [wordCompose_def] using wordFix_eq_of_isReduced hx

/-- The empty word is a right identity for `wordCompose` on reduced words. -/
theorem wordCompose_nil_right {x : List (α × Bool)} (hx : IsReduced x) :
    wordCompose x [] = x := by
  simpa [wordCompose_def] using wordFix_eq_of_isReduced hx

/-- Composing a weak word with its formal inverse on the right yields the empty word
(`reduced-inverse`, proved here for all weak words). -/
@[simp, grind =]
theorem wordCompose_wordInverse (x : List (α × Bool)) :
    wordCompose x (wordInverse x) = [] := by
  rw [wordCompose_def, wordFix_eq_reduce, wordInverse_eq_invRev, ← invRev_invRev (L₁ := x)]
  simpa only [invRev_invRev] using reduce_invRev_left_cancel (L := invRev x)

/-- Composing the formal inverse of a weak word with the word on the left yields the empty
word. -/
@[simp, grind =]
theorem wordInverse_wordCompose (x : List (α × Bool)) :
    wordCompose (wordInverse x) x = [] := by
  rw [wordCompose_def, wordFix_eq_reduce, wordInverse_eq_invRev]
  exact reduce_invRev_left_cancel

end Reduce

/-- A weak word is reduced if and only if its reversal is reduced. -/
theorem isReduced_reverse {w : List (α × Bool)} : IsReduced w.reverse ↔ IsReduced w := by
  classical
  rw [isReduced_iff_wordFix_eq, isReduced_iff_wordFix_eq, wordFix_reverse, List.reverse_inj]

/-- A weak word is reduced if and only if its letter-wise sign flip is reduced. -/
theorem isReduced_wordFlip {w : List (α × Bool)} : IsReduced (wordFlip w) ↔ IsReduced w := by
  classical
  rw [isReduced_iff_wordFix_eq, isReduced_iff_wordFix_eq, wordFix_wordFlip]
  exact ⟨fun h ↦ by simpa using congrArg wordFlip h, fun h ↦ by rw [h]⟩

/-- A weak word is reduced if and only if its formal inverse is reduced. -/
theorem isReduced_wordInverse {w : List (α × Bool)} :
    IsReduced (wordInverse w) ↔ IsReduced w := by
  rw [wordInverse_eq_invRev, isReduced_invRev]

end WordOperations

section RankTwo

/-- Reduced word over the two-letter alphabet `{a, b}`, where `0 : Fin 2` represents `a` and
`1 : Fin 2` represents `b`. -/
@[ext]
structure RankTwoReducedWord where
  /-- The underlying list of signed generators. -/
  val : List (Fin 2 × Bool)
  /-- Proof that `val` is reduced. -/
  isReduced : IsReduced val

/-- Predicate recognizing reduced words over `{a, b}` that start with `a` (`a-wordp`). -/
def IsAWord (w : List (Fin 2 × Bool)) : Prop :=
  w.head? = some (0, true) ∧ IsReduced w

/-- Predicate recognizing reduced words over `{a, b}` that start with `a⁻¹` (`a-inv-wordp`). -/
def IsAInvWord (w : List (Fin 2 × Bool)) : Prop :=
  w.head? = some (0, false) ∧ IsReduced w

/-- Predicate recognizing reduced words over `{a, b}` that start with `b` (`b-wordp`). -/
def IsBWord (w : List (Fin 2 × Bool)) : Prop :=
  w.head? = some (1, true) ∧ IsReduced w

/-- Predicate recognizing reduced words over `{a, b}` that start with `b⁻¹` (`b-inv-wordp`). -/
def IsBInvWord (w : List (Fin 2 × Bool)) : Prop :=
  w.head? = some (1, false) ∧ IsReduced w

/-- Definitional expansion of `IsAWord`. -/
theorem isAWord_def (w : List (Fin 2 × Bool)) :
    IsAWord w = (w.head? = some (0, true) ∧ IsReduced w) := by
  rw [IsAWord]

/-- Definitional expansion of `IsAInvWord`. -/
theorem isAInvWord_def (w : List (Fin 2 × Bool)) :
    IsAInvWord w = (w.head? = some (0, false) ∧ IsReduced w) := by
  rw [IsAInvWord]

/-- Definitional expansion of `IsBWord`. -/
theorem isBWord_def (w : List (Fin 2 × Bool)) :
    IsBWord w = (w.head? = some (1, true) ∧ IsReduced w) := by
  rw [IsBWord]

/-- Definitional expansion of `IsBInvWord`. -/
theorem isBInvWord_def (w : List (Fin 2 × Bool)) :
    IsBInvWord w = (w.head? = some (1, false) ∧ IsReduced w) := by
  rw [IsBInvWord]

@[simp, grind =]
theorem isAWord_iff {w : List (Fin 2 × Bool)} :
    IsAWord w ↔ w.head? = some (0, true) ∧ IsReduced w := by
  rw [isAWord_def]

@[simp, grind =]
theorem isAInvWord_iff {w : List (Fin 2 × Bool)} :
    IsAInvWord w ↔ w.head? = some (0, false) ∧ IsReduced w := by
  rw [isAInvWord_def]

@[simp, grind =]
theorem isBWord_iff {w : List (Fin 2 × Bool)} :
    IsBWord w ↔ w.head? = some (1, true) ∧ IsReduced w := by
  rw [isBWord_def]

@[simp, grind =]
theorem isBInvWord_iff {w : List (Fin 2 × Bool)} :
    IsBInvWord w ↔ w.head? = some (1, false) ∧ IsReduced w := by
  rw [isBInvWord_def]

/-- Non-vacuity witness: `[(0, true)]` satisfies `IsAWord`. -/
theorem isAWord_singleton_zero_true : IsAWord [(0, true)] :=
  isAWord_iff.mpr ⟨rfl, .singleton⟩

/-- Non-vacuity witness: `[(0, false)]` satisfies `IsAInvWord`. -/
theorem isAInvWord_singleton_zero_false : IsAInvWord [(0, false)] :=
  isAInvWord_iff.mpr ⟨rfl, .singleton⟩

/-- Non-vacuity witness: `[(1, true)]` satisfies `IsBWord`. -/
theorem isBWord_singleton_one_true : IsBWord [(1, true)] :=
  isBWord_iff.mpr ⟨rfl, .singleton⟩

/-- Non-vacuity witness: `[(1, false)]` satisfies `IsBInvWord`. -/
theorem isBInvWord_singleton_one_false : IsBInvWord [(1, false)] :=
  isBInvWord_iff.mpr ⟨rfl, .singleton⟩

/-- A weak word over `{a, b}` is reduced if and only if it is empty or lies in one of the four
first-letter branches `IsAWord`, `IsAInvWord`, `IsBWord`, `IsBInvWord` (`reducedwordp`). -/
theorem isReduced_iff_branches {w : List (Fin 2 × Bool)} :
    IsReduced w ↔ IsAWord w ∨ IsAInvWord w ∨ IsBWord w ∨ IsBInvWord w ∨ w = [] := by
  constructor
  · intro hw
    cases w with
    | nil => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    | cons p tl =>
      rcases p with ⟨⟨_ | _ | n, hi⟩, false | true⟩
      · exact Or.inr (Or.inl (isAInvWord_iff.mpr ⟨rfl, hw⟩))
      · exact Or.inl (isAWord_iff.mpr ⟨rfl, hw⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (isBInvWord_iff.mpr ⟨rfl, hw⟩))))
      · exact Or.inr (Or.inr (Or.inl (isBWord_iff.mpr ⟨rfl, hw⟩)))
      · omega
      · omega
  · rintro (h | h | h | h | rfl) <;> simp_all

/-- The set of reduced words over `{a, b}` is the union of `{[]}` and the four branches
`W(a)`, `W(a⁻¹)`, `W(b)`, `W(b⁻¹)`. -/
theorem setOf_isReduced_eq_union :
    {w : List (Fin 2 × Bool) | IsReduced w} =
      {[]} ∪ {w | IsAWord w} ∪ {w | IsAInvWord w} ∪ {w | IsBWord w} ∪ {w | IsBInvWord w} := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, isReduced_iff_branches]
  grind

/-- The five branches `{[]}`, `W(a)`, `W(a⁻¹)`, `W(b)`, `W(b⁻¹)` of reduced words over `{a, b}`
are pairwise disjoint. -/
theorem pairwise_disjoint_wordBranches :
    Pairwise (Function.onFun Disjoint fun i : Fin 5 ↦
      match i with
      | 0 => ({[]} : Set (List (Fin 2 × Bool)))
      | 1 => {w | IsAWord w}
      | 2 => {w | IsAInvWord w}
      | 3 => {w | IsBWord w}
      | 4 => {w | IsBInvWord w}) := by
  rintro ⟨_ | _ | _ | _ | _ | i, hi⟩ ⟨_ | _ | _ | _ | _ | j, hj⟩ hij <;>
    try (exfalso; omega)
  all_goals
    rw [Function.onFun, Set.disjoint_left]
    intro w hwi hwj
    simp_all

/-- An element of `FreeGroup (Fin 2)` starts with `a` if and only if its reduced word satisfies
`IsAWord`. -/
theorem mem_startsWith_zero_true_iff_isAWord {g : FreeGroup (Fin 2)} :
    g ∈ startsWith (0, true) ↔ IsAWord g.toWord :=
  ⟨fun h ↦ isAWord_iff.mpr ⟨mem_startsWith_iff_head?_eq.mp h, isReduced_toWord⟩,
    fun h ↦ mem_startsWith_iff_head?_eq.mpr (isAWord_iff.mp h).1⟩

/-- An element of `FreeGroup (Fin 2)` starts with `a⁻¹` if and only if its reduced word
satisfies `IsAInvWord`. -/
theorem mem_startsWith_zero_false_iff_isAInvWord {g : FreeGroup (Fin 2)} :
    g ∈ startsWith (0, false) ↔ IsAInvWord g.toWord :=
  ⟨fun h ↦ isAInvWord_iff.mpr ⟨mem_startsWith_iff_head?_eq.mp h, isReduced_toWord⟩,
    fun h ↦ mem_startsWith_iff_head?_eq.mpr (isAInvWord_iff.mp h).1⟩

/-- An element of `FreeGroup (Fin 2)` starts with `b` if and only if its reduced word satisfies
`IsBWord`. -/
theorem mem_startsWith_one_true_iff_isBWord {g : FreeGroup (Fin 2)} :
    g ∈ startsWith (1, true) ↔ IsBWord g.toWord :=
  ⟨fun h ↦ isBWord_iff.mpr ⟨mem_startsWith_iff_head?_eq.mp h, isReduced_toWord⟩,
    fun h ↦ mem_startsWith_iff_head?_eq.mpr (isBWord_iff.mp h).1⟩

/-- An element of `FreeGroup (Fin 2)` starts with `b⁻¹` if and only if its reduced word
satisfies `IsBInvWord`. -/
theorem mem_startsWith_one_false_iff_isBInvWord {g : FreeGroup (Fin 2)} :
    g ∈ startsWith (1, false) ↔ IsBInvWord g.toWord :=
  ⟨fun h ↦ isBInvWord_iff.mpr ⟨mem_startsWith_iff_head?_eq.mp h, isReduced_toWord⟩,
    fun h ↦ mem_startsWith_iff_head?_eq.mpr (isBInvWord_iff.mp h).1⟩

/-- The free group of rank 2 is the union of `{1}` and the four `startsWith` branches
`W(a)`, `W(a⁻¹)`, `W(b)`, `W(b⁻¹)`. -/
theorem univ_eq_union_startsWith_rankTwo :
    (Set.univ : Set (FreeGroup (Fin 2))) =
      {1} ∪ startsWith (0, true) ∪ startsWith (0, false) ∪
        startsWith (1, true) ∪ startsWith (1, false) := by
  ext g
  simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, true_iff]
  by_cases hg : g = 1
  · exact Or.inl (Or.inl (Or.inl (Or.inl hg)))
  · have hmem : g ∈ ⋃ w : Fin 2 × Bool, startsWith w :=
      (iUnion_startsWith (α := Fin 2)).symm ▸ hg
    rcases Set.mem_iUnion.1 hmem with ⟨⟨⟨_ | _ | n, hi⟩, false | true⟩, hgb⟩
    · exact Or.inl (Or.inl (Or.inr hgb))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hgb)))
    · exact Or.inr hgb
    · exact Or.inl (Or.inr hgb)
    · omega
    · omega

/-- The five branches `{1}`, `W(a)`, `W(a⁻¹)`, `W(b)`, `W(b⁻¹)` of `FreeGroup (Fin 2)` are
pairwise disjoint. -/
theorem pairwise_disjoint_startsWith_rankTwo :
    Pairwise (Function.onFun Disjoint fun i : Fin 5 ↦
      match i with
      | 0 => ({1} : Set (FreeGroup (Fin 2)))
      | 1 => startsWith (0, true)
      | 2 => startsWith (0, false)
      | 3 => startsWith (1, true)
      | 4 => startsWith (1, false)) := by
  rintro ⟨_ | _ | _ | _ | _ | i, hi⟩ ⟨_ | _ | _ | _ | _ | j, hj⟩ hij <;>
    try (exfalso; omega)
  all_goals
    rw [Function.onFun]
    first
      | exact Set.disjoint_singleton_left.2 fun h ↦ startsWith.ne_one 1 h rfl
      | exact Set.disjoint_singleton_right.2 fun h ↦ startsWith.ne_one 1 h rfl
      | exact startsWith.disjoint_iff_ne.2 (by decide)

/-- The group structure on `RankTwoReducedWord` with identity `[]`, multiplication given by
`wordCompose`, and inversion given by `wordInverse`. -/
instance instGroupRankTwoReducedWord : Group RankTwoReducedWord where
  one := ⟨[], .nil⟩
  mul x y := ⟨wordCompose x.val y.val, isReduced_wordCompose x.val y.val⟩
  inv x := ⟨wordInverse x.val, isReduced_wordInverse.2 x.isReduced⟩
  mul_assoc x y z := RankTwoReducedWord.ext (wordCompose_assoc x.val y.val z.val)
  one_mul x := RankTwoReducedWord.ext (wordCompose_nil_left x.isReduced)
  mul_one x := RankTwoReducedWord.ext (wordCompose_nil_right x.isReduced)
  inv_mul_cancel x := RankTwoReducedWord.ext (wordInverse_wordCompose x.val)

@[simp, grind =]
theorem val_one_rankTwoReducedWord : (1 : RankTwoReducedWord).val = [] :=
  rfl

@[simp, grind =]
theorem val_mul_rankTwoReducedWord (x y : RankTwoReducedWord) :
    (x * y).val = wordCompose x.val y.val :=
  rfl

@[simp, grind =]
theorem val_inv_rankTwoReducedWord (x : RankTwoReducedWord) :
    (x⁻¹).val = wordInverse x.val :=
  rfl

/-- The canonical group isomorphism between the group of reduced words over `{a, b}` and
`FreeGroup (Fin 2)`. -/
def rankTwoReducedWordEquivFreeGroup : RankTwoReducedWord ≃* FreeGroup (Fin 2) where
  toFun x := mk x.val
  invFun g := ⟨g.toWord, isReduced_toWord⟩
  left_inv x := RankTwoReducedWord.ext (by simp [x.isReduced.reduce_eq])
  right_inv _ := mk_toWord
  map_mul' x y := by
    rw [val_mul_rankTwoReducedWord, wordCompose_def, wordFix_eq_reduce, reduce.self, mul_mk]

@[simp, grind =]
theorem rankTwoReducedWordEquivFreeGroup_apply (x : RankTwoReducedWord) :
    rankTwoReducedWordEquivFreeGroup x = mk x.val := by
  rw [rankTwoReducedWordEquivFreeGroup]
  rfl

@[simp, grind =]
theorem rankTwoReducedWordEquivFreeGroup_symm_apply (g : FreeGroup (Fin 2)) :
    rankTwoReducedWordEquivFreeGroup.symm g = ⟨g.toWord, isReduced_toWord⟩ := by
  rw [rankTwoReducedWordEquivFreeGroup]
  rfl

end RankTwo

end Papers.arxiv_2205_11699
