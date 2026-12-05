module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwing Hei Li, "Formalizing May's Theorem",
   arXiv:2210.05342, https://arxiv.org/abs/2210.05342. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup

/-!
# Definitions for May's Theorem (`arXiv:2210.05342`)

Core definitions and semantic APIs for Kwing Hei Li's formalization of Kenneth May's theorem
(`arXiv:2210.05342`, Section 3 and Section 5).

## Main definitions

* `Papers.arxiv_2210_05342.Candidate`, `Preferences`, `SocialChoiceFunction`: two-candidate
  preferences with indifference (`Option Bool`), preference profiles on a voter type `V`, and
  social choice functions.
* `swap`, `IsAnonymous`: swapping two voters' preferences and the anonymity property.
* `flip`, `flipVote`, `IsNeutral`: flipping a candidate/profile and the neutrality property.
* `update`, `IsMonotone`: single-voter preference update and the monotonicity (positive
  responsiveness) property.
* `isSomeTrue`, `isSomeFalse`, `countHelper`, `count`, `majorityElection`: vote counting and
  the simple majority election rule.
* `upgradeVoteList`, `swaps`, `leftTrueRightFalse`, `leftFalseRightTrue`,
  `countTrueSameSwapListHelper`: constructive profile-transformation helpers from Section 5.
-/

public section

namespace Papers.arxiv_2210_05342

universe u

variable {V : Type u}

/-- A two-candidate preference or election outcome: `some true` represents preferring `x` over `y`,
`some false` represents preferring `y` over `x`, and `none` represents indifference or a tie
(`main.tex`, Section 3). -/
abbrev Candidate : Type := Option Bool

/-- A preference profile assigning each voter a two-candidate preference (`main.tex`, Section 3). -/
abbrev Preferences (V : Type u) : Type u := V → Candidate

/-- A social choice function mapping every preference profile to an election outcome
(`main.tex`, Section 3). -/
abbrev SocialChoiceFunction (V : Type u) : Type u := Preferences V → Candidate

/-! ### Anonymity (`swap`, `IsAnonymous`) -/

/-- Swap the preferences of voters `v1` and `v2` in profile `p`, leaving all other voters unchanged
(`main.tex`, Section 3). -/
@[expose] def swap [DecidableEq V] (v1 v2 : V) (p : Preferences V) : Preferences V :=
  fun v ↦ if v = v1 then p v2 else if v = v2 then p v1 else p v

/-- Evaluating `swap v1 v2 p` at `v1` yields `p v2`. -/
@[simp] theorem swap_left [DecidableEq V] (v1 v2 : V) (p : Preferences V) :
    swap v1 v2 p v1 = p v2 := by
  simp [swap]

/-- Evaluating `swap v1 v2 p` at `v2` yields `p v1`. -/
@[simp] theorem swap_right [DecidableEq V] (v1 v2 : V) (p : Preferences V) :
    swap v1 v2 p v2 = p v1 := by
  by_cases h : v2 = v1 <;> simp [swap, h]

/-- Evaluating `swap v1 v2 p` at a voter distinct from both `v1` and `v2` yields `p v`. -/
theorem swap_of_ne [DecidableEq V] {v1 v2 v : V} (h1 : v ≠ v1) (h2 : v ≠ v2)
    (p : Preferences V) : swap v1 v2 p v = p v := by
  simp [swap, h1, h2]

/-- Swapping `v1` and `v2` is symmetric in `v1` and `v2`. -/
theorem swap_comm [DecidableEq V] (v1 v2 : V) (p : Preferences V) :
    swap v1 v2 p = swap v2 v1 p := by
  funext v
  simp only [swap]
  split_ifs <;> simp_all

/-- Swapping a voter with itself leaves the preference profile unchanged (`main.tex`,
Section 4.1, `swap_same`). -/
@[simp] theorem swap_same [DecidableEq V] (v : V) (p : Preferences V) :
    swap v v p = p := by
  funext v'
  by_cases h : v' = v <;> simp [swap, h]

/-- Swapping the same two voters twice recovers the original profile. -/
@[simp] theorem swap_swap [DecidableEq V] (v1 v2 : V) (p : Preferences V) :
    swap v1 v2 (swap v1 v2 p) = p := by
  funext v
  by_cases h1 : v = v1
  · subst h1; simp
  · by_cases h2 : v = v2
    · subst h2; simp
    · simp [swap_of_ne h1 h2]

/-- Swapping `v1` and `v2` agrees with precomposition by `Equiv.swap v1 v2`. -/
theorem swap_eq_comp_equivSwap [DecidableEq V] (v1 v2 : V) (p : Preferences V) :
    swap v1 v2 p = p ∘ Equiv.swap v1 v2 := by
  funext v
  by_cases h1 : v = v1
  · subst h1; simp
  · by_cases h2 : v = v2
    · subst h2; simp
    · simp [swap_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- A social choice function is **anonymous** if swapping any two voters' preferences leaves the
outcome unchanged (`main.tex`, Section 3, `anonymous`). -/
@[expose] def IsAnonymous [DecidableEq V] (scf : SocialChoiceFunction V) : Prop :=
  ∀ (p : Preferences V) (v1 v2 : V), scf p = scf (swap v1 v2 p)

/-! ### Neutrality (`flip`, `flipVote`, `IsNeutral`) -/

/-- Flip a candidate preference: `some true` and `some false` are exchanged, while `none` is fixed
(`main.tex`, Section 3, `flip`). -/
@[expose] def flip (cand : Candidate) : Candidate :=
  match cand with
  | some b => some (!b)
  | none => none

/-- Flipping `some b` yields `some (!b)`. -/
@[simp] theorem flip_some (b : Bool) : flip (some b) = some (!b) := rfl

/-- Flipping `none` yields `none`. -/
@[simp] theorem flip_none : flip none = none := rfl

/-- `flip` is an involution on `Candidate`. -/
@[simp] theorem flip_flip (c : Candidate) : flip (flip c) = c := by
  cases c with
  | none => rfl
  | some b => cases b <;> rfl

/-- `flip` is injective on `Candidate`. -/
theorem flip_injective : Function.Injective flip :=
  Function.LeftInverse.injective flip_flip

/-- `flip c = none` if and only if `c = none`. -/
@[simp] theorem flip_eq_none_iff (c : Candidate) : flip c = none ↔ c = none := by
  cases c <;> simp

/-- `flip c = some true` if and only if `c = some false`. -/
@[simp] theorem flip_eq_some_true_iff (c : Candidate) : flip c = some true ↔ c = some false := by
  cases c with
  | none => simp
  | some b => cases b <;> simp

/-- `flip c = some false` if and only if `c = some true`. -/
@[simp] theorem flip_eq_some_false_iff (c : Candidate) : flip c = some false ↔ c = some true := by
  cases c with
  | none => simp
  | some b => cases b <;> simp

/-- Flip every voter's preference in profile `p` (`main.tex`, Section 3, `flip_vote`). -/
@[expose] def flipVote (p : Preferences V) : Preferences V :=
  fun v ↦ flip (p v)

/-- Evaluating `flipVote p` at voter `v` yields `flip (p v)`. -/
@[simp] theorem flipVote_apply (p : Preferences V) (v : V) :
    flipVote p v = flip (p v) := rfl

/-- `flipVote` is an involution on `Preferences V`. -/
@[simp] theorem flipVote_flipVote (p : Preferences V) :
    flipVote (flipVote p) = p := by
  funext v
  exact flip_flip (p v)

/-- Indifferent voters in `p` coincide with indifferent voters in `flipVote p`. -/
theorem flipVote_eq_none_iff (p : Preferences V) (v : V) :
    flipVote p v = none ↔ p v = none :=
  flip_eq_none_iff (p v)

/-- A social choice function is **neutral** if flipping every voter's preference flips the outcome
(`main.tex`, Section 3, `neutral`). -/
@[expose] def IsNeutral (scf : SocialChoiceFunction V) : Prop :=
  ∀ p : Preferences V, scf p = flip (scf (flipVote p))

/-- Equivalent form of neutrality: `scf (flipVote p) = flip (scf p)`. -/
theorem IsNeutral.apply_flipVote {scf : SocialChoiceFunction V} (h : IsNeutral scf)
    (p : Preferences V) : scf (flipVote p) = flip (scf p) := by
  have h1 := h (flipVote p)
  rw [flipVote_flipVote] at h1
  exact h1

/-! ### Monotonicity (`update`, `IsMonotone`) -/

/-- Update voter `v`'s preference in profile `p` to `i`, leaving all other voters unchanged
(`main.tex`, Section 3, `update`). -/
@[expose] def update [DecidableEq V] (v : V) (i : Candidate) (p : Preferences V) :
    Preferences V :=
  fun v' ↦ if v' = v then i else p v'

/-- Evaluating `update v i p` at `v` yields `i`. -/
@[simp] theorem update_same [DecidableEq V] (v : V) (i : Candidate) (p : Preferences V) :
    update v i p v = i := by
  simp [update]

/-- Evaluating `update v i p` at any voter `v' ≠ v` yields `p v'`. -/
@[simp] theorem update_of_ne [DecidableEq V] {v v' : V} (h : v' ≠ v) (i : Candidate)
    (p : Preferences V) : update v i p v' = p v' := by
  simp [update, h]

/-- Updating voter `v` to their existing preference leaves `p` unchanged. -/
theorem update_eq_self [DecidableEq V] {v : V} {i : Candidate} {p : Preferences V}
    (h : p v = i) : update v i p = p := by
  funext v'
  by_cases hv : v' = v
  · subst hv; simp [h]
  · simp [hv]

/-- Updating the same voter twice keeps the outer update. -/
@[simp] theorem update_update_same [DecidableEq V] (v : V) (i j : Candidate)
    (p : Preferences V) : update v i (update v j p) = update v i p := by
  funext v'
  by_cases hv : v' = v <;> simp [hv]

/-- `update v i p` equals `Function.update p v i`. -/
theorem update_eq_functionUpdate [DecidableEq V] (v : V) (i : Candidate) (p : Preferences V) :
    update v i p = Function.update p v i := by
  funext v'
  by_cases hv : v' = v <;> simp [hv]

/-- `flipVote` commutes with `update`. -/
theorem flipVote_update [DecidableEq V] (v : V) (i : Candidate) (p : Preferences V) :
    flipVote (update v i p) = update v (flip i) (flipVote p) := by
  funext v'
  by_cases hv : v' = v <;> simp [hv]

/-- A social choice function is **monotone** (positively responsive towards `some true`) if
whenever the outcome is `some true` or `none`, any single-voter move towards `some true`
(`some false → none`, `some false → some true`, or `none → some true`) results in `some true`
(`main.tex`, Section 3, `monotone`). -/
@[expose] def IsMonotone [DecidableEq V] (scf : SocialChoiceFunction V) : Prop :=
  ∀ p : Preferences V, (scf p = some true ∨ scf p = none) →
    (∀ v : V, p v = some false → scf (update v none p) = some true) ∧
    (∀ v : V, p v = some false → scf (update v (some true) p) = some true) ∧
    (∀ v : V, p v = none → scf (update v (some true) p) = some true)

/-! ### Vote Counting and Simple Majority (`countHelper`, `count`, `majorityElection`) -/

/-- Boolean predicate recognizing votes for candidate `x` (`some true`) (`main.tex`, Section 3). -/
@[expose] def isSomeTrue (c : Candidate) : Bool :=
  match c with
  | some true => true
  | _ => false

/-- Boolean predicate recognizing votes for candidate `y` (`some false`) (`main.tex`,
Section 3). -/
@[expose] def isSomeFalse (c : Candidate) : Bool :=
  match c with
  | some false => true
  | _ => false

/-- `isSomeTrue (some b) = b`. -/
@[simp] theorem isSomeTrue_some (b : Bool) : isSomeTrue (some b) = b := by
  cases b <;> rfl

/-- `isSomeTrue none = false`. -/
@[simp] theorem isSomeTrue_none : isSomeTrue none = false := rfl

/-- `isSomeFalse (some b) = !b`. -/
@[simp] theorem isSomeFalse_some (b : Bool) : isSomeFalse (some b) = !b := by
  cases b <;> rfl

/-- `isSomeFalse none = false`. -/
@[simp] theorem isSomeFalse_none : isSomeFalse none = false := rfl

/-- `isSomeTrue c = true` if and only if `c = some true`. -/
@[simp] theorem isSomeTrue_eq_true_iff (c : Candidate) : isSomeTrue c = true ↔ c = some true := by
  cases c with
  | none => simp
  | some b => cases b <;> simp

/-- `isSomeFalse c = true` if and only if `c = some false`. -/
@[simp] theorem isSomeFalse_eq_true_iff (c : Candidate) :
    isSomeFalse c = true ↔ c = some false := by
  cases c with
  | none => simp
  | some b => cases b <;> simp

/-- `isSomeFalse (flip c) = isSomeTrue c`. -/
@[simp] theorem isSomeFalse_flip (c : Candidate) : isSomeFalse (flip c) = isSomeTrue c := by
  cases c with
  | none => rfl
  | some b => cases b <;> rfl

/-- `isSomeTrue (flip c) = isSomeFalse c`. -/
@[simp] theorem isSomeTrue_flip (c : Candidate) : isSomeTrue (flip c) = isSomeFalse c := by
  cases c with
  | none => rfl
  | some b => cases b <;> rfl

/-- Count voters in list `l` whose preference in `p` satisfies predicate `f` (`main.tex`,
Sections 3–5, `count_helper`). -/
@[expose] def countHelper (f : Candidate → Bool) (p : Preferences V) (l : List V) : ℕ :=
  l.countP (fun v ↦ f (p v))

/-- `countHelper` on the empty list is `0`. -/
@[simp] theorem countHelper_nil (f : Candidate → Bool) (p : Preferences V) :
    countHelper f p [] = 0 := rfl

/-- `countHelper` on `v :: l` adds `1` if `f (p v) = true` and `0` otherwise. -/
@[simp] theorem countHelper_cons (f : Candidate → Bool) (p : Preferences V) (v : V) (l : List V) :
    countHelper f p (v :: l) = (if f (p v) then 1 else 0) + countHelper f p l := by
  simp only [countHelper, List.countP_cons]
  split_ifs <;> omega

/-- `countHelper` distributes additively over list concatenation. -/
@[simp] theorem countHelper_append (f : Candidate → Bool) (p : Preferences V) (l1 l2 : List V) :
    countHelper f p (l1 ++ l2) = countHelper f p l1 + countHelper f p l2 := by
  simp only [countHelper, List.countP_append]

/-- `countHelper` agrees on two profiles that take identical values on every element of `l`. -/
theorem countHelper_congr {f : Candidate → Bool} {p q : Preferences V} {l : List V}
    (h : ∀ v ∈ l, p v = q v) : countHelper f p l = countHelper f q l := by
  simp only [countHelper]
  exact List.countP_congr fun v hv ↦ by rw [h v hv]

/-- `countHelper` equals the length of the corresponding filtered list. -/
theorem countHelper_eq_length_filter (f : Candidate → Bool) (p : Preferences V) (l : List V) :
    countHelper f p l = (l.filter (fun v ↦ f (p v))).length :=
  List.countP_eq_length_filter

/-- Total count of voters in a finite electorate `V` whose preference in `p` satisfies `f`
(`main.tex`, Section 3, `count`). -/
@[expose] def count [Fintype V] (f : Candidate → Bool) (p : Preferences V) : ℕ :=
  (Finset.univ.filter (fun v ↦ f (p v) = true)).card

/-- `count f p` equals the cardinality of the filtered `Finset.univ`. -/
theorem count_eq_card_filter [Fintype V] (f : Candidate → Bool) (p : Preferences V) :
    count f p = (Finset.univ.filter (fun v ↦ f (p v) = true)).card := rfl

/-- For any duplicate-free enumeration `l` of `V`, `countHelper f p l` equals `count f p`. -/
theorem countHelper_eq_count [Fintype V] (f : Candidate → Bool) (p : Preferences V)
    {l : List V} (hl : l.Nodup) (hmem : ∀ v : V, v ∈ l) :
    countHelper f p l = count f p := by
  classical
  have hfilt : (l.filter (fun v ↦ f (p v))).toFinset =
      Finset.univ.filter (fun v ↦ f (p v) = true) := by
    ext v
    simp [hmem v]
  rw [countHelper, List.countP_eq_length_filter, count, ← hfilt,
    List.toFinset_card_of_nodup (hl.filter _)]

/-- Obtain a duplicate-free complete list of voters for any finite type `V`. -/
theorem exists_nodup_complete_list [Finite V] :
    ∃ l : List V, l.Nodup ∧ ∀ v : V, v ∈ l := by
  have := Fintype.ofFinite V
  rcases Quotient.exists_rep (Finset.univ : Finset V).val with ⟨l, hl⟩
  refine ⟨l, ?_, ?_⟩
  · have hnd : (Finset.univ : Finset V).val.Nodup := (Finset.univ : Finset V).nodup
    rwa [← hl] at hnd
  · intro v
    have hv : v ∈ (Finset.univ : Finset V).val := Finset.mem_univ v
    rwa [← hl] at hv

/-- The **simple majority election rule**: `some true` if strictly more voters prefer `x` to `y`,
`some false` if strictly more voters prefer `y` to `x`, and `none` in case of a tie
(`main.tex`, Section 3, `majority_election`). -/
@[expose] def majorityElection [Fintype V] (p : Preferences V) : Candidate :=
  let trueNum := count isSomeTrue p
  let falseNum := count isSomeFalse p
  if falseNum < trueNum then some true
  else if trueNum < falseNum then some false
  else none

/-- `majorityElection p = some true` when `some true` votes strictly outnumber `some false`
votes. -/
theorem majorityElection_of_lt [Fintype V] {p : Preferences V}
    (h : count isSomeFalse p < count isSomeTrue p) :
    majorityElection p = some true := by
  simp [majorityElection, h]

/-- `majorityElection p = some false` when `some false` votes strictly outnumber `some true`
votes. -/
theorem majorityElection_of_gt [Fintype V] {p : Preferences V}
    (h : count isSomeTrue p < count isSomeFalse p) :
    majorityElection p = some false := by
  have hnot : ¬ count isSomeFalse p < count isSomeTrue p := Nat.not_lt.mpr (Nat.le_of_lt h)
  simp [majorityElection, h, hnot]

/-- `majorityElection p = none` when `some true` and `some false` votes are tied. -/
theorem majorityElection_of_eq [Fintype V] {p : Preferences V}
    (h : count isSomeFalse p = count isSomeTrue p) :
    majorityElection p = none := by
  simp [majorityElection, h]

/-- `majorityElection p = some true` iff strictly more voters prefer `x` to `y`. -/
theorem majorityElection_eq_some_true_iff [Fintype V] (p : Preferences V) :
    majorityElection p = some true ↔ count isSomeFalse p < count isSomeTrue p := by
  simp only [majorityElection]
  split_ifs <;> simp_all

/-- `majorityElection p = some false` iff strictly more voters prefer `y` to `x`. -/
theorem majorityElection_eq_some_false_iff [Fintype V] (p : Preferences V) :
    majorityElection p = some false ↔ count isSomeTrue p < count isSomeFalse p := by
  simp only [majorityElection]
  split_ifs with h1 h2
  · simp only [Option.some.injEq, Bool.true_eq_false, false_iff]
    omega
  · simp [h2]
  · simp [h2]

/-- `majorityElection p = none` iff `some true` and `some false` votes are equal. -/
theorem majorityElection_eq_none_iff [Fintype V] (p : Preferences V) :
    majorityElection p = none ↔ count isSomeFalse p = count isSomeTrue p := by
  simp only [majorityElection]
  split_ifs with h1 h2
  · simp only [false_iff]
    omega
  · simp only [false_iff]
    omega
  · simp only [true_iff]
    omega

/-- Two profiles with equal `some true` and `some false` vote counts have the same
`majorityElection` outcome. -/
theorem majorityElection_eq_of_counts_eq [Fintype V] {p q : Preferences V}
    (ht : count isSomeTrue p = count isSomeTrue q)
    (hf : count isSomeFalse p = count isSomeFalse q) :
    majorityElection p = majorityElection q := by
  simp only [majorityElection, ht, hf]

/-- Profiles with swapped `some true` and `some false` vote counts have flipped `majorityElection`
outcomes. -/
theorem majorityElection_flip_of_counts [Fintype V] {p q : Preferences V}
    (ht : count isSomeTrue q = count isSomeFalse p)
    (hf : count isSomeFalse q = count isSomeTrue p) :
    majorityElection p = flip (majorityElection q) := by
  rcases Nat.lt_trichotomy (count isSomeFalse p) (count isSomeTrue p) with hlt | heq | hgt
  · rw [majorityElection_of_lt hlt, majorityElection_of_gt (by omega)]
    rfl
  · rw [majorityElection_of_eq heq, majorityElection_of_eq (by omega)]
    rfl
  · rw [majorityElection_of_gt hgt, majorityElection_of_lt (by omega)]
    rfl

/-! ### Section 5 Constructive Helpers (`upgradeVoteList`, `swaps`, swap-list builder) -/

/-- Sequentially update every voter in `l` to vote `some true` (`main.tex`, Section 5.1,
`upgrade_vote_list`). -/
@[expose] def upgradeVoteList [DecidableEq V] (p : Preferences V) (l : List V) : Preferences V :=
  match l with
  | [] => p
  | hd :: tl => update hd (some true) (upgradeVoteList p tl)

/-- `upgradeVoteList` on the empty list returns `p`. -/
@[simp] theorem upgradeVoteList_nil [DecidableEq V] (p : Preferences V) :
    upgradeVoteList p [] = p := rfl

/-- `upgradeVoteList` on `hd :: tl` updates `hd` to `some true` after upgrading `tl`. -/
@[simp] theorem upgradeVoteList_cons [DecidableEq V] (p : Preferences V) (hd : V) (tl : List V) :
    upgradeVoteList p (hd :: tl) = update hd (some true) (upgradeVoteList p tl) := rfl

/-- Evaluating `upgradeVoteList p l` at a voter in `l` yields `some true`. -/
theorem upgradeVoteList_apply_of_mem [DecidableEq V] (p : Preferences V) {l : List V} {v : V}
    (hv : v ∈ l) : upgradeVoteList p l v = some true := by
  induction l with
  | nil => cases hv
  | cons hd tl ih =>
    simp only [upgradeVoteList_cons]
    by_cases h : v = hd
    · subst h; simp
    · simp only [update_of_ne h]
      exact ih (List.mem_of_ne_of_mem h hv)

/-- Evaluating `upgradeVoteList p l` at a voter not in `l` yields `p v`. -/
theorem upgradeVoteList_apply_of_notMem [DecidableEq V] (p : Preferences V) {l : List V} {v : V}
    (hv : v ∉ l) : upgradeVoteList p l v = p v := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    have hne : v ≠ hd := fun h ↦ hv (h ▸ List.mem_cons_self)
    have htl : v ∉ tl := fun h ↦ hv (List.mem_cons_of_mem hd h)
    simp only [upgradeVoteList_cons, update_of_ne hne, ih htl]

/-- Sequentially swap each pair of voters `(x, y)` in `l` (`main.tex`, Section 5.1, `swaps`). -/
@[expose] def swaps [DecidableEq V] (p : Preferences V) (l : List (V × V)) : Preferences V :=
  match l with
  | [] => p
  | (x, y) :: tl => swap x y (swaps p tl)

/-- `swaps` on the empty list returns `p`. -/
@[simp] theorem swaps_nil [DecidableEq V] (p : Preferences V) :
    swaps p [] = p := rfl

/-- `swaps` on `(x, y) :: tl` swaps `x` and `y` after applying `tl`. -/
@[simp] theorem swaps_cons [DecidableEq V] (p : Preferences V) (x y : V) (tl : List (V × V)) :
    swaps p ((x, y) :: tl) = swap x y (swaps p tl) := rfl

/-- Voters in `l` who vote `some true` in `p` and `some false` in `p'` (`main.tex`, Section 5.1,
`left_true_right_false`). -/
@[expose] def leftTrueRightFalse (p p' : Preferences V) (l : List V) : List V :=
  l.filter (fun v ↦ isSomeTrue (p v) && isSomeFalse (p' v))

/-- `leftTrueRightFalse` on the empty list is `[]`. -/
@[simp] theorem leftTrueRightFalse_nil (p p' : Preferences V) :
    leftTrueRightFalse p p' [] = [] := rfl

/-- Characterization of membership in `leftTrueRightFalse p p' l`. -/
theorem mem_leftTrueRightFalse {p p' : Preferences V} {l : List V} {v : V} :
    v ∈ leftTrueRightFalse p p' l ↔ v ∈ l ∧ p v = some true ∧ p' v = some false := by
  simp [leftTrueRightFalse, Bool.and_eq_true]

/-- `leftTrueRightFalse` preserves `List.Nodup`. -/
theorem nodup_leftTrueRightFalse {p p' : Preferences V} {l : List V} (hl : l.Nodup) :
    (leftTrueRightFalse p p' l).Nodup :=
  hl.filter _

/-- Length of `leftTrueRightFalse` on `v :: l`. -/
theorem length_leftTrueRightFalse_cons (p p' : Preferences V) (v : V) (l : List V) :
    (leftTrueRightFalse p p' (v :: l)).length =
      (if isSomeTrue (p v) && isSomeFalse (p' v) then 1 else 0) +
        (leftTrueRightFalse p p' l).length := by
  simp only [leftTrueRightFalse, List.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

/-- Voters in `l` who vote `some false` in `p` and `some true` in `p'` (`main.tex`, Section 5.1,
`left_false_right_true`). -/
@[expose] def leftFalseRightTrue (p p' : Preferences V) (l : List V) : List V :=
  l.filter (fun v ↦ isSomeFalse (p v) && isSomeTrue (p' v))

/-- `leftFalseRightTrue` on the empty list is `[]`. -/
@[simp] theorem leftFalseRightTrue_nil (p p' : Preferences V) :
    leftFalseRightTrue p p' [] = [] := rfl

/-- Characterization of membership in `leftFalseRightTrue p p' l`. -/
theorem mem_leftFalseRightTrue {p p' : Preferences V} {l : List V} {v : V} :
    v ∈ leftFalseRightTrue p p' l ↔ v ∈ l ∧ p v = some false ∧ p' v = some true := by
  simp [leftFalseRightTrue, Bool.and_eq_true]

/-- `leftFalseRightTrue` preserves `List.Nodup`. -/
theorem nodup_leftFalseRightTrue {p p' : Preferences V} {l : List V} (hl : l.Nodup) :
    (leftFalseRightTrue p p' l).Nodup :=
  hl.filter _

/-- Length of `leftFalseRightTrue` on `v :: l`. -/
theorem length_leftFalseRightTrue_cons (p p' : Preferences V) (v : V) (l : List V) :
    (leftFalseRightTrue p p' (v :: l)).length =
      (if isSomeFalse (p v) && isSomeTrue (p' v) then 1 else 0) +
        (leftFalseRightTrue p p' l).length := by
  simp only [leftFalseRightTrue, List.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

/-- `leftTrueRightFalse p p' l` and `leftFalseRightTrue p p' l` are disjoint. -/
theorem disjoint_leftTrueRightFalse_leftFalseRightTrue (p p' : Preferences V) (l : List V) :
    (leftTrueRightFalse p p' l).Disjoint (leftFalseRightTrue p p' l) := by
  intro v h1 h2
  have hp1 : p v = some true := (mem_leftTrueRightFalse.mp h1).2.1
  have hp2 : p v = some false := (mem_leftFalseRightTrue.mp h2).2.1
  rw [hp1] at hp2
  cases hp2

/-- Constructive list of voter pairs to swap in order to transform `p'` into `p` (`main.tex`,
Section 5.1, `count_true_same_swap_list_helper`). -/
@[expose] def countTrueSameSwapListHelper (p p' : Preferences V) (l : List V) : List (V × V) :=
  let l1 := leftTrueRightFalse p p' l
  let l2 := leftFalseRightTrue p p' l
  l1.zip l2

/-- `countTrueSameSwapListHelper` zips `leftTrueRightFalse` with `leftFalseRightTrue`. -/
theorem countTrueSameSwapListHelper_eq_zip (p p' : Preferences V) (l : List V) :
    countTrueSameSwapListHelper p p' l =
      (leftTrueRightFalse p p' l).zip (leftFalseRightTrue p p' l) := rfl

end Papers.arxiv_2210_05342
