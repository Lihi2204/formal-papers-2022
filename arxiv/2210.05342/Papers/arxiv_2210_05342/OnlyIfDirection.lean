module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwing Hei Li, "Formalizing May's Theorem",
   arXiv:2210.05342, https://arxiv.org/abs/2210.05342. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05342.IfDirection
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup

/-!
# Only-If Direction of May's Theorem (`arXiv:2210.05342`, Section 5)

Proves the "only if" direction of May's theorem following the constructive flip-upgrade-swap
proof in Section 5 of `arXiv:2210.05342`: every anonymous, neutral, and monotone social choice
function coincides with `majorityElection`.

## Main results

* `Papers.arxiv_2210_05342.upgrade_vote_list_monotone`: monotonicity preservation across
  `upgradeVoteList` (`main.tex`, Section 5.1).
* `upgrade_vote_list_monotone_weak`: weak monotonicity invariant across `upgradeVoteList`
  (`main.tex`, Section 5.2).
* `count_true_difference_relation`: equality of the lengths of `leftTrueRightFalse` and
  `leftFalseRightTrue` (`main.tex`, Section 5.1; generalizes the source by omitting the unused
  `NoDup` premise).
* `same_true_num_implies_swappable`: two profiles with the same indifferent voters and the same
  number of `some true` votes are related by a finite list of swaps (`main.tex`, Section 5.1).
* `only_if_case1`, `only_if_case2`, `only_if_case3`, `apply_eq_majorityElection`: the three
  reduced mismatch contradictions and the full "only if" direction (`main.tex`, Section 5).
-/

public section

namespace Papers.arxiv_2210_05342

universe u

variable {V : Type u}

/-! ### Monotonicity Along `upgradeVoteList` -/

/-- Upgrading any list of voters to `some true` preserves a `some true` outcome under a monotone
social choice function (`main.tex`, Section 5.1, `upgrade_vote_list_monotone`). -/
theorem upgrade_vote_list_monotone [DecidableEq V] (scf : SocialChoiceFunction V)
    (p : Preferences V) (l : List V) (hm : IsMonotone scf) (hp : scf p = some true) :
    scf (upgradeVoteList p l) = some true := by
  induction l with
  | nil => exact hp
  | cons hd tl ih =>
    simp only [upgradeVoteList_cons]
    cases hq : upgradeVoteList p tl hd with
    | none => exact (hm _ (Or.inl ih)).2.2 hd hq
    | some b =>
      cases b with
      | false => exact (hm _ (Or.inl ih)).2.1 hd hq
      | true =>
        rw [update_eq_self hq]
        exact ih

/-- Upgrading any list of voters to `some true` preserves the disjunction
`scf p = some true ∨ scf p = none` under a monotone social choice function (`main.tex`,
Section 5.2, `upgrade_vote_list_monotone_weak`). -/
theorem upgrade_vote_list_monotone_weak [DecidableEq V] (scf : SocialChoiceFunction V)
    (p : Preferences V) (l : List V) (hm : IsMonotone scf)
    (hp : scf p = some true ∨ scf p = none) :
    scf (upgradeVoteList p l) = some true ∨ scf (upgradeVoteList p l) = none := by
  induction l with
  | nil => exact hp
  | cons hd tl ih =>
    simp only [upgradeVoteList_cons]
    cases hq : upgradeVoteList p tl hd with
    | none => exact Or.inl ((hm _ ih).2.2 hd hq)
    | some b =>
      cases b with
      | false => exact Or.inl ((hm _ ih).2.1 hd hq)
      | true =>
        rw [update_eq_self hq]
        exact ih

/-- Upgrading a nonempty duplicate-free list of `some false` voters from an outcome in
`{some true, none}` strictly produces `some true`. -/
private theorem upgrade_vote_list_strict_of_nonempty [DecidableEq V]
    {scf : SocialChoiceFunction V} {p : Preferences V} {l : List V}
    (hm : IsMonotone scf) (hp : scf p = some true ∨ scf p = none)
    (hne : l ≠ []) (hl : l.Nodup) (hfalse : ∀ v ∈ l, p v = some false) :
    scf (upgradeVoteList p l) = some true := by
  cases l with
  | nil => exact absurd rfl hne
  | cons hd tl =>
    rw [List.nodup_cons] at hl
    have hweak := upgrade_vote_list_monotone_weak scf p tl hm hp
    have hhd : upgradeVoteList p tl hd = some false := by
      rw [upgradeVoteList_apply_of_notMem p hl.1]
      exact hfalse hd List.mem_cons_self
    simp only [upgradeVoteList_cons]
    exact (hm _ hweak).2.1 hd hhd

/-- Upgrading a list of voters who all vote `some false` leaves the set of indifferent (`none`)
voters unchanged. -/
private theorem upgradeVoteList_eq_none_iff [DecidableEq V] {p : Preferences V} {l : List V}
    (hfalse : ∀ v ∈ l, p v = some false) (v : V) :
    upgradeVoteList p l v = none ↔ p v = none := by
  by_cases hv : v ∈ l
  · rw [upgradeVoteList_apply_of_mem p hv, hfalse v hv]
    simp
  · rw [upgradeVoteList_apply_of_notMem p hv]

/-- Upgrading a duplicate-free list `l` of `some false` voters increases `count isSomeTrue` by
`l.length` and decreases `count isSomeFalse` by `l.length`. -/
private theorem count_upgradeVoteList_of_false [Fintype V] [DecidableEq V]
    {p : Preferences V} {l : List V} (hl : l.Nodup) (hfalse : ∀ v ∈ l, p v = some false) :
    count isSomeTrue (upgradeVoteList p l) = count isSomeTrue p + l.length ∧
      count isSomeFalse (upgradeVoteList p l) + l.length = count isSomeFalse p := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ih_t, ih_f⟩ := ih hl.2 (fun v hv ↦ hfalse v (List.mem_cons_of_mem hd hv))
    have hhd : upgradeVoteList p tl hd = some false := by
      rw [upgradeVoteList_apply_of_notMem p hl.1]
      exact hfalse hd List.mem_cons_self
    have ht := count_update_eq isSomeTrue (upgradeVoteList p tl) hd (some true)
    have hf := count_update_eq isSomeFalse (upgradeVoteList p tl) hd (some true)
    rw [hhd] at ht hf
    simp only [isSomeTrue_some, Bool.false_eq_true, ↓reduceIte, isSomeFalse_some,
      Bool.not_false, Bool.not_true] at ht hf
    simp only [upgradeVoteList_cons, List.length_cons]
    omega

/-- Given `k ≤ count isSomeFalse p`, there is a duplicate-free list of length `k` consisting of
voters who vote `some false` in `p` (the first `k` such voters in an enumeration of `V`). -/
private theorem exists_nodup_false_list [Fintype V] (p : Preferences V) {k : ℕ}
    (hk : k ≤ count isSomeFalse p) :
    ∃ l : List V, l.Nodup ∧ l.length = k ∧ ∀ v ∈ l, p v = some false := by
  obtain ⟨enum, hnd, hmem⟩ := exists_nodup_complete_list (V := V)
  let falseVoters := enum.filter (fun v ↦ isSomeFalse (p v))
  have hlen : falseVoters.length = count isSomeFalse p := by
    rw [← countHelper_eq_count isSomeFalse p hnd hmem, countHelper_eq_length_filter]
  refine ⟨falseVoters.take k, (hnd.filter _).take, ?_, ?_⟩
  · rw [List.length_take, hlen]
    exact Nat.min_eq_left hk
  · intro v hv
    have hv' : v ∈ falseVoters := List.mem_of_mem_take hv
    have hbf : isSomeFalse (p v) = true := (List.mem_filter.mp hv').2
    exact (isSomeFalse_eq_true_iff (p v)).mp hbf

/-! ### Constructive Swap List (`count_true_difference_relation`,
`same_true_num_implies_swappable`) -/

/-- Balance identity relating `countHelper isSomeTrue` on two profiles with identical `none` voters
to the lengths of `leftTrueRightFalse` and `leftFalseRightTrue`. -/
private theorem countHelper_add_length_eq (p p' : Preferences V) (l : List V)
    (hnone : ∀ x : V, p x = none ↔ p' x = none) :
    countHelper isSomeTrue p l + (leftFalseRightTrue p p' l).length =
      countHelper isSomeTrue p' l + (leftTrueRightFalse p p' l).length := by
  induction l with
  | nil => simp
  | cons v tl ih =>
    rw [countHelper_cons, countHelper_cons, length_leftTrueRightFalse_cons,
      length_leftFalseRightTrue_cons]
    have hv := hnone v
    cases hp : p v <;> cases hp' : p' v
    · simp only [isSomeTrue_none, isSomeFalse_none, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]; omega
    · simp [hp, hp'] at hv
    · simp [hp, hp'] at hv
    · rename_i b1 b2
      cases b1 <;> cases b2 <;>
        simp only [isSomeTrue_some, isSomeFalse_some, Bool.not_false, Bool.not_true,
          Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;>
        omega

/-- If two profiles have the same indifferent voters and the same `some true` count on `l`, then
`leftTrueRightFalse p p' l` and `leftFalseRightTrue p p' l` have equal length (`main.tex`,
Section 5.1, `count_true_difference_relation`; omits the unnecessary `NoDup` premise). -/
theorem count_true_difference_relation (p p' : Preferences V) (l : List V)
    (hnone : ∀ x : V, p x = none ↔ p' x = none)
    (hcount : countHelper isSomeTrue p l = countHelper isSomeTrue p' l) :
    (leftTrueRightFalse p p' l).length = (leftFalseRightTrue p p' l).length := by
  have h := countHelper_add_length_eq p p' l hnone
  omega

/-- Pointwise behavior of `swaps p' (l1.zip l2)` when `l1` and `l2` are duplicate-free, disjoint,
and of equal length, with `p' = some false` on `l1` and `p' = some true` on `l2`. -/
private theorem swaps_zip_spec [DecidableEq V] (p' : Preferences V) :
    ∀ (l1 l2 : List V),
      l1.Nodup → l2.Nodup → l1.Disjoint l2 → l1.length = l2.length →
      (∀ x ∈ l1, p' x = some false) → (∀ y ∈ l2, p' y = some true) →
      ∀ v : V,
        (v ∈ l1 → swaps p' (l1.zip l2) v = some true) ∧
        (v ∈ l2 → swaps p' (l1.zip l2) v = some false) ∧
        (v ∉ l1 → v ∉ l2 → swaps p' (l1.zip l2) v = p' v)
  | [], [], _, _, _, _, _, _, _ => by simp
  | [], _ :: _, _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _, _ => by simp at hlen
  | x :: t1, y :: t2, hnd1, hnd2, hdisj, hlen, hf, ht, v => by
    rw [List.nodup_cons] at hnd1 hnd2
    have hlen' : t1.length = t2.length := by simpa using hlen
    have hdisj' : t1.Disjoint t2 := fun u hu1 hu2 ↦
      hdisj (List.mem_cons_of_mem x hu1) (List.mem_cons_of_mem y hu2)
    have hxy : x ≠ y := fun h ↦ hdisj List.mem_cons_self (h ▸ List.mem_cons_self)
    have hx_t2 : x ∉ t2 := fun h ↦ hdisj List.mem_cons_self (List.mem_cons_of_mem y h)
    have hy_t1 : y ∉ t1 := fun h ↦ hdisj (List.mem_cons_of_mem x h) List.mem_cons_self
    have ih := swaps_zip_spec p' t1 t2 hnd1.2 hnd2.2 hdisj' hlen'
      (fun u hu ↦ hf u (List.mem_cons_of_mem x hu))
      (fun u hu ↦ ht u (List.mem_cons_of_mem y hu))
    have hqx : swaps p' (t1.zip t2) x = some false := by
      rw [(ih x).2.2 hnd1.1 hx_t2]
      exact hf x List.mem_cons_self
    have hqy : swaps p' (t1.zip t2) y = some true := by
      rw [(ih y).2.2 hy_t1 hnd2.1]
      exact ht y List.mem_cons_self
    simp only [List.zip_cons_cons, swaps_cons]
    refine ⟨?_, ?_, ?_⟩
    · intro hv1
      rcases List.mem_cons.mp hv1 with rfl | hvt1
      · rw [swap_left, hqy]
      · have hvx : v ≠ x := fun h ↦ hnd1.1 (h ▸ hvt1)
        have hvy : v ≠ y := fun h ↦ hy_t1 (h ▸ hvt1)
        rw [swap_of_ne hvx hvy]
        exact (ih v).1 hvt1
    · intro hv2
      rcases List.mem_cons.mp hv2 with rfl | hvt2
      · rw [swap_right, hqx]
      · have hvx : v ≠ x := fun h ↦ hx_t2 (h ▸ hvt2)
        have hvy : v ≠ y := fun h ↦ hnd2.1 (h ▸ hvt2)
        rw [swap_of_ne hvx hvy]
        exact (ih v).2.1 hvt2
    · intro hv1 hv2
      have hvx : v ≠ x := fun h ↦ hv1 (h ▸ List.mem_cons_self)
      have hvy : v ≠ y := fun h ↦ hv2 (h ▸ List.mem_cons_self)
      have hvt1 : v ∉ t1 := fun h ↦ hv1 (List.mem_cons_of_mem x h)
      have hvt2 : v ∉ t2 := fun h ↦ hv2 (List.mem_cons_of_mem y h)
      rw [swap_of_ne hvx hvy]
      exact (ih v).2.2 hvt1 hvt2

/-- If two profiles have the same indifferent voters and the same total number of `some true`
votes, then `p` can be obtained from `p'` by a finite list of pairwise swaps (`main.tex`,
Section 5.1, `same_true_num_implies_swappable`). -/
theorem same_true_num_implies_swappable [Fintype V] [DecidableEq V] (p p' : Preferences V)
    (hnone : ∀ x : V, p x = none ↔ p' x = none)
    (hcount : count isSomeTrue p = count isSomeTrue p') :
    ∃ l : List (V × V), p = swaps p' l := by
  obtain ⟨enum, hnd, hmem⟩ := exists_nodup_complete_list (V := V)
  refine ⟨countTrueSameSwapListHelper p p' enum, ?_⟩
  rw [countTrueSameSwapListHelper_eq_zip]
  have hcount_l : countHelper isSomeTrue p enum = countHelper isSomeTrue p' enum := by
    rw [countHelper_eq_count isSomeTrue p hnd hmem, countHelper_eq_count isSomeTrue p' hnd hmem]
    exact hcount
  have hlen := count_true_difference_relation p p' enum hnone hcount_l
  have hspec := swaps_zip_spec p'
    (leftTrueRightFalse p p' enum) (leftFalseRightTrue p p' enum)
    (nodup_leftTrueRightFalse hnd) (nodup_leftFalseRightTrue hnd)
    (disjoint_leftTrueRightFalse_leftFalseRightTrue p p' enum) hlen
    (fun x hx ↦ (mem_leftTrueRightFalse.mp hx).2.2)
    (fun y hy ↦ (mem_leftFalseRightTrue.mp hy).2.2)
  funext v
  by_cases hv1 : v ∈ leftTrueRightFalse p p' enum
  · rw [(hspec v).1 hv1, (mem_leftTrueRightFalse.mp hv1).2.1]
  · by_cases hv2 : v ∈ leftFalseRightTrue p p' enum
    · rw [(hspec v).2.1 hv2, (mem_leftFalseRightTrue.mp hv2).2.1]
    · rw [(hspec v).2.2 hv1 hv2]
      have hnv := hnone v
      cases hp : p v <;> cases hp' : p' v
      · rfl
      · simp [hp, hp'] at hnv
      · simp [hp, hp'] at hnv
      · rename_i b1 b2
        cases b1 <;> cases b2
        · rfl
        · exfalso
          exact hv2 (mem_leftFalseRightTrue.mpr ⟨hmem v, hp, hp'⟩)
        · exfalso
          exact hv1 (mem_leftTrueRightFalse.mpr ⟨hmem v, hp, hp'⟩)
        · rfl

/-- Anonymity is invariant under any finite sequence of pairwise voter swaps. -/
theorem IsAnonymous.apply_swaps [DecidableEq V] {scf : SocialChoiceFunction V}
    (ha : IsAnonymous scf) (p : Preferences V) (l : List (V × V)) :
    scf (swaps p l) = scf p := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, y⟩
    simp only [swaps_cons]
    rw [← ha (swaps p tl) x y, ih]

/-! ### The Three Contradiction Cases and the Only-If Direction -/

/-- Case 1 (`main.tex`, Section 5.1): `count isSomeFalse p < count isSomeTrue p` and
`scf p = some false` is impossible under anonymity, neutrality, and monotonicity. -/
theorem only_if_case1 [Fintype V] [DecidableEq V] {scf : SocialChoiceFunction V}
    (ha : IsAnonymous scf) (hn : IsNeutral scf) (hm : IsMonotone scf)
    {p : Preferences V} (hlt : count isSomeFalse p < count isSomeTrue p)
    (hscf : scf p = some false) : False := by
  -- Step 1: Flip all votes to obtain `p1` with `scf p1 = some true`.
  let p1 := flipVote p
  have hp1_f : count isSomeFalse p1 = count isSomeTrue p := count_isSomeFalse_flipVote p
  have hp1_t : count isSomeTrue p1 = count isSomeFalse p := count_isSomeTrue_flipVote p
  have hscf1 : scf p1 = some true := by
    rw [hn.apply_flipVote p, hscf]
    rfl
  -- Step 2: Upgrade `a - b` voters voting `some false` in `p1` to `some true`, yielding `p2`.
  have hsub : count isSomeTrue p - count isSomeFalse p ≤ count isSomeFalse p1 := by omega
  obtain ⟨u, hu_nd, hu_len, hu_false⟩ := exists_nodup_false_list p1 hsub
  let p2 := upgradeVoteList p1 u
  have hp2_cnt := count_upgradeVoteList_of_false hu_nd hu_false
  have hp2_t : count isSomeTrue p = count isSomeTrue p2 := by
    dsimp only [p2]
    omega
  have hp2_none : ∀ x : V, p x = none ↔ p2 x = none := fun x ↦
    (flipVote_eq_none_iff p x).symm.trans (upgradeVoteList_eq_none_iff hu_false x).symm
  have hscf2 : scf p2 = some true := upgrade_vote_list_monotone scf p1 u hm hscf1
  -- Step 3: Relate `p` and `p2` by swaps and apply anonymity.
  obtain ⟨ls, hls⟩ := same_true_num_implies_swappable p p2 hp2_none hp2_t
  have hcontra : scf p = some true := by
    rw [hls, ha.apply_swaps p2 ls, hscf2]
  rw [hscf] at hcontra
  cases hcontra

/-- Case 2 (`main.tex`, Section 5.2): `count isSomeFalse p < count isSomeTrue p` and
`scf p = none` is impossible under anonymity, neutrality, and monotonicity. -/
theorem only_if_case2 [Fintype V] [DecidableEq V] {scf : SocialChoiceFunction V}
    (ha : IsAnonymous scf) (hn : IsNeutral scf) (hm : IsMonotone scf)
    {p : Preferences V} (hlt : count isSomeFalse p < count isSomeTrue p)
    (hscf : scf p = none) : False := by
  -- Step 1: Flip all votes to obtain `p1` with `scf p1 = none`.
  let p1 := flipVote p
  have hp1_f : count isSomeFalse p1 = count isSomeTrue p := count_isSomeFalse_flipVote p
  have hp1_t : count isSomeTrue p1 = count isSomeFalse p := count_isSomeTrue_flipVote p
  have hscf1 : scf p1 = none := by
    rw [hn.apply_flipVote p, hscf]
    rfl
  -- Step 2: Upgrade `a - b > 0` voters voting `some false` in `p1` to `some true`, yielding `p2`.
  have hsub : count isSomeTrue p - count isSomeFalse p ≤ count isSomeFalse p1 := by omega
  obtain ⟨u, hu_nd, hu_len, hu_false⟩ := exists_nodup_false_list p1 hsub
  have hu_ne : u ≠ [] := by
    intro hemp
    rw [hemp, List.length_nil] at hu_len
    omega
  let p2 := upgradeVoteList p1 u
  have hp2_cnt := count_upgradeVoteList_of_false hu_nd hu_false
  have hp2_t : count isSomeTrue p = count isSomeTrue p2 := by
    dsimp only [p2]
    omega
  have hp2_none : ∀ x : V, p x = none ↔ p2 x = none := fun x ↦
    (flipVote_eq_none_iff p x).symm.trans (upgradeVoteList_eq_none_iff hu_false x).symm
  have hscf2 : scf p2 = some true :=
    upgrade_vote_list_strict_of_nonempty hm (Or.inr hscf1) hu_ne hu_nd hu_false
  -- Step 3: Relate `p` and `p2` by swaps and apply anonymity.
  obtain ⟨ls, hls⟩ := same_true_num_implies_swappable p p2 hp2_none hp2_t
  have hcontra : scf p = some true := by
    rw [hls, ha.apply_swaps p2 ls, hscf2]
  rw [hscf] at hcontra
  cases hcontra

/-- Case 3 (`main.tex`, Section 5.3): `count isSomeFalse p = count isSomeTrue p` and
`scf p = some false` is impossible under anonymity and neutrality. -/
theorem only_if_case3 [Fintype V] [DecidableEq V] {scf : SocialChoiceFunction V}
    (ha : IsAnonymous scf) (hn : IsNeutral scf)
    {p : Preferences V} (heq : count isSomeFalse p = count isSomeTrue p)
    (hscf : scf p = some false) : False := by
  let p1 := flipVote p
  have hp1_t : count isSomeTrue p = count isSomeTrue p1 := by
    rw [count_isSomeTrue_flipVote, heq]
  have hp1_none : ∀ x : V, p x = none ↔ p1 x = none := fun x ↦
    (flipVote_eq_none_iff p x).symm
  have hscf1 : scf p1 = some true := by
    rw [hn.apply_flipVote p, hscf]
    rfl
  obtain ⟨ls, hls⟩ := same_true_num_implies_swappable p p1 hp1_none hp1_t
  have hcontra : scf p = some true := by
    rw [hls, ha.apply_swaps p1 ls, hscf1]
  rw [hscf] at hcontra
  cases hcontra

/-- Pointwise "only if" direction of May's theorem (`main.tex`, Section 5): any anonymous,
neutral, and monotone social choice function agrees with `majorityElection` on every profile. -/
theorem apply_eq_majorityElection [Fintype V] [DecidableEq V] {scf : SocialChoiceFunction V}
    (ha : IsAnonymous scf) (hn : IsNeutral scf) (hm : IsMonotone scf) (p : Preferences V) :
    scf p = majorityElection p := by
  rcases Nat.lt_trichotomy (count isSomeFalse p) (count isSomeTrue p) with hlt | heq | hgt
  · rw [majorityElection_of_lt hlt]
    cases h : scf p with
    | none => exact False.elim (only_if_case2 ha hn hm hlt h)
    | some b =>
      cases b with
      | true => rfl
      | false => exact False.elim (only_if_case1 ha hn hm hlt h)
  · rw [majorityElection_of_eq heq]
    cases h : scf p with
    | none => rfl
    | some b =>
      cases b with
      | false => exact False.elim (only_if_case3 ha hn heq h)
      | true =>
        have h' : scf (flipVote p) = some false := by
          rw [hn.apply_flipVote p, h]
          rfl
        have heq' : count isSomeFalse (flipVote p) = count isSomeTrue (flipVote p) := by
          rw [count_isSomeFalse_flipVote, count_isSomeTrue_flipVote, heq]
        exact False.elim (only_if_case3 ha hn heq' h')
  · rw [majorityElection_of_gt hgt]
    have hlt' : count isSomeFalse (flipVote p) < count isSomeTrue (flipVote p) := by
      rw [count_isSomeFalse_flipVote, count_isSomeTrue_flipVote]
      exact hgt
    cases h : scf p with
    | none =>
      have h' : scf (flipVote p) = none := by
        rw [hn.apply_flipVote p, h]
        rfl
      exact False.elim (only_if_case2 ha hn hm hlt' h')
    | some b =>
      cases b with
      | false => rfl
      | true =>
        have h' : scf (flipVote p) = some false := by
          rw [hn.apply_flipVote p, h]
          rfl
        exact False.elim (only_if_case1 ha hn hm hlt' h')

end Papers.arxiv_2210_05342
