module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwing Hei Li, "Formalizing May's Theorem",
   arXiv:2210.05342, https://arxiv.org/abs/2210.05342. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05342.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup

/-!
# If Direction of May's Theorem (`arXiv:2210.05342`, Sections 1 and 4)

Proves the list decomposition lemma from Section 1 (`two_elements_exist`) and the "if" direction of
May's theorem from Section 4: the simple majority rule `majorityElection` is anonymous, neutral,
and monotone.

## Main results

* `Papers.arxiv_2210_05342.two_elements_exist`: decomposition of a list containing two distinct
  elements (`main.tex`, Section 1; generalizes the source by omitting the unused `NoDup` premise).
* `swap_not_in_list`, `swap_invariant_count`, `anonymous_majorityElection`: anonymity of
  `majorityElection` (`main.tex`, Section 4.1).
* `flip_reverse_count1`, `flip_reverse_count2`, `neutral_majorityElection`: neutrality of
  `majorityElection` (`main.tex`, Section 4.2).
* `upgrade_not_in_list`, `update_count_lemma_1`, `monotone_majorityElection`: monotonicity of
  `majorityElection` (`main.tex`, Section 4.3).
-/

public section

namespace Papers.arxiv_2210_05342

universe u

variable {V : Type u}

/-! ### Section 1: List Decomposition Lemma -/

/-- If two distinct elements `x` and `y` belong to a list `l`, then `l` decomposes as
`l1 ++ [x] ++ l2 ++ [y] ++ l3` or `l1 ++ [y] ++ l2 ++ [x] ++ l3` (`main.tex`, Section 1,
`two_elements_exist`; omits the unnecessary `NoDup` hypothesis). -/
theorem two_elements_exist {A : Type*} (l : List A) (x y : A) (hne : x ≠ y)
    (hx : x ∈ l) (hy : y ∈ l) :
    ∃ l1 l2 l3 : List A,
      l = l1 ++ [x] ++ l2 ++ [y] ++ l3 ∨ l = l1 ++ [y] ++ l2 ++ [x] ++ l3 := by
  rcases List.append_of_mem hx with ⟨a, b, rfl⟩
  simp only [List.mem_append, List.mem_cons] at hy
  rcases hy with hya | rfl | hyb
  · rcases List.append_of_mem hya with ⟨l1, l2, rfl⟩
    exact ⟨l1, l2, b, Or.inr (by simp [List.append_assoc])⟩
  · exact absurd rfl hne
  · rcases List.append_of_mem hyb with ⟨l2, l3, rfl⟩
    exact ⟨a, l2, l3, Or.inl (by simp [List.append_assoc])⟩

/-! ### Section 4.1: Anonymity -/

/-- Swapping two voters not in `l` does not change `countHelper` on `l` (`main.tex`, Section 4.1,
`swap_not_in_list`). -/
theorem swap_not_in_list [DecidableEq V] (p : Preferences V) (f : Candidate → Bool)
    (v1 v2 : V) (l : List V) (h1 : v1 ∉ l) (h2 : v2 ∉ l) :
    countHelper f p l = countHelper f (swap v1 v2 p) l := by
  refine countHelper_congr fun v hv ↦ ?_
  have hv1 : v ≠ v1 := fun h ↦ h1 (h ▸ hv)
  have hv2 : v ≠ v2 := fun h ↦ h2 (h ▸ hv)
  exact (swap_of_ne hv1 hv2 p).symm

/-- Helper for `swap_invariant_count` when `l = l1 ++ [a] ++ l2 ++ [b] ++ l3` is duplicate-free. -/
private theorem swap_invariant_count_split [DecidableEq V] (p : Preferences V)
    (f : Candidate → Bool) {a b : V} {l1 l2 l3 : List V}
    (hl : (l1 ++ [a] ++ l2 ++ [b] ++ l3).Nodup) :
    countHelper f p (l1 ++ [a] ++ l2 ++ [b] ++ l3) =
      countHelper f (swap a b p) (l1 ++ [a] ++ l2 ++ [b] ++ l3) := by
  have hnd : (l1 ++ a :: (l2 ++ b :: l3)).Nodup := by
    simpa [List.append_assoc] using hl
  rw [List.nodup_append] at hnd
  obtain ⟨_, hnd_r, hdisj1⟩ := hnd
  rw [List.nodup_cons] at hnd_r
  obtain ⟨ha_r, hnd_r2⟩ := hnd_r
  rw [List.nodup_append] at hnd_r2
  obtain ⟨_, hnd_b, hdisj2⟩ := hnd_r2
  rw [List.nodup_cons] at hnd_b
  obtain ⟨hb_3, _⟩ := hnd_b
  have ha1 : a ∉ l1 := fun h ↦ hdisj1 a h a List.mem_cons_self rfl
  have hb1 : b ∉ l1 := fun h ↦
    hdisj1 b h b (List.mem_cons_of_mem a (List.mem_append_right l2 List.mem_cons_self)) rfl
  have ha2 : a ∉ l2 := fun h ↦ ha_r (List.mem_append_left _ h)
  have hb2 : b ∉ l2 := fun h ↦ hdisj2 b h b List.mem_cons_self rfl
  have ha3 : a ∉ l3 := fun h ↦ ha_r (List.mem_append_right l2 (List.mem_cons_of_mem b h))
  have hc1 := swap_not_in_list p f a b l1 ha1 hb1
  have hc2 := swap_not_in_list p f a b l2 ha2 hb2
  have hc3 := swap_not_in_list p f a b l3 ha3 hb_3
  simp only [countHelper_append, countHelper_cons, countHelper_nil, swap_left, swap_right, hc1,
    hc2, hc3]
  omega

/-- Swapping two voters inside a duplicate-free list `l` preserves `countHelper` (`main.tex`,
Section 4.1, `swap_invariant_count`). -/
theorem swap_invariant_count [DecidableEq V] (p : Preferences V) (f : Candidate → Bool)
    (l : List V) (v1 v2 : V) (hl : l.Nodup) (h1 : v1 ∈ l) (h2 : v2 ∈ l) :
    countHelper f p l = countHelper f (swap v1 v2 p) l := by
  by_cases heq : v1 = v2
  · subst heq
    rw [swap_same]
  · rcases two_elements_exist l v1 v2 heq h1 h2 with ⟨l1, l2, l3, rfl | rfl⟩
    · exact swap_invariant_count_split p f hl
    · rw [swap_comm v1 v2 p]
      exact swap_invariant_count_split p f hl

/-- Swapping any two voters preserves the total vote count `count f`. -/
theorem count_swap [Fintype V] [DecidableEq V] (f : Candidate → Bool) (p : Preferences V)
    (v1 v2 : V) : count f (swap v1 v2 p) = count f p := by
  obtain ⟨l, hl, hmem⟩ := exists_nodup_complete_list (V := V)
  rw [← countHelper_eq_count f (swap v1 v2 p) hl hmem, ← countHelper_eq_count f p hl hmem]
  exact (swap_invariant_count p f l v1 v2 hl (hmem v1) (hmem v2)).symm

/-- The simple majority election rule is anonymous (`main.tex`, Section 4.1). -/
theorem anonymous_majorityElection [Fintype V] [DecidableEq V] :
    IsAnonymous (majorityElection (V := V)) := by
  intro p v1 v2
  exact majorityElection_eq_of_counts_eq
    (count_swap isSomeTrue p v1 v2).symm
    (count_swap isSomeFalse p v1 v2).symm

/-! ### Section 4.2: Neutrality -/

/-- Flipping every vote turns `some true` counts into `some false` counts (`main.tex`, Section 4.2,
`flip_reverse_count1`). -/
theorem flip_reverse_count1 (p : Preferences V) (l : List V) :
    countHelper isSomeFalse (flipVote p) l = countHelper isSomeTrue p l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [countHelper_cons, flipVote_apply, isSomeFalse_flip, ih]

/-- Flipping every vote turns `some false` counts into `some true` counts (`main.tex`, Section 4.2,
`flip_reverse_count2`). -/
theorem flip_reverse_count2 (p : Preferences V) (l : List V) :
    countHelper isSomeTrue (flipVote p) l = countHelper isSomeFalse p l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [countHelper_cons, flipVote_apply, isSomeTrue_flip, ih]

/-- Total count of `some false` in `flipVote p` equals total count of `some true` in `p`. -/
theorem count_isSomeFalse_flipVote [Fintype V] (p : Preferences V) :
    count isSomeFalse (flipVote p) = count isSomeTrue p := by
  obtain ⟨l, hl, hmem⟩ := exists_nodup_complete_list (V := V)
  rw [← countHelper_eq_count isSomeFalse (flipVote p) hl hmem,
    ← countHelper_eq_count isSomeTrue p hl hmem]
  exact flip_reverse_count1 p l

/-- Total count of `some true` in `flipVote p` equals total count of `some false` in `p`. -/
theorem count_isSomeTrue_flipVote [Fintype V] (p : Preferences V) :
    count isSomeTrue (flipVote p) = count isSomeFalse p := by
  obtain ⟨l, hl, hmem⟩ := exists_nodup_complete_list (V := V)
  rw [← countHelper_eq_count isSomeTrue (flipVote p) hl hmem,
    ← countHelper_eq_count isSomeFalse p hl hmem]
  exact flip_reverse_count2 p l

/-- The simple majority election rule is neutral (`main.tex`, Section 4.2). -/
theorem neutral_majorityElection [Fintype V] :
    IsNeutral (majorityElection (V := V)) := by
  intro p
  exact majorityElection_flip_of_counts
    (count_isSomeTrue_flipVote p)
    (count_isSomeFalse_flipVote p)

/-! ### Section 4.3: Monotonicity -/

/-- Updating a voter outside `l` does not affect `countHelper` on `l` (`main.tex`, Section 4.3,
`upgrade_not_in_list`). -/
theorem upgrade_not_in_list [DecidableEq V] (f : Candidate → Bool) (p : Preferences V)
    (v : V) (cand : Candidate) (l : List V) (hv : v ∉ l) :
    countHelper f p l = countHelper f (update v cand p) l := by
  refine countHelper_congr fun u hu ↦ ?_
  have hne : u ≠ v := fun h ↦ hv (h ▸ hu)
  exact (update_of_ne hne cand p).symm

/-- General single-voter update identity for `countHelper` on a duplicate-free list containing
`v`. -/
theorem countHelper_update_of_mem [DecidableEq V] (f : Candidate → Bool) (p : Preferences V)
    (v : V) (cand : Candidate) (l : List V) (hl : l.Nodup) (hv : v ∈ l) :
    countHelper f (update v cand p) l + (if f (p v) then 1 else 0) =
      countHelper f p l + (if f cand then 1 else 0) := by
  rcases List.append_of_mem hv with ⟨l1, l2, rfl⟩
  rw [List.nodup_append] at hl
  obtain ⟨_, hnd2, hdisj⟩ := hl
  rw [List.nodup_cons] at hnd2
  obtain ⟨hv2, _⟩ := hnd2
  have hv1 : v ∉ l1 := fun h ↦ hdisj v h v List.mem_cons_self rfl
  have hc1 := upgrade_not_in_list f p v cand l1 hv1
  have hc2 := upgrade_not_in_list f p v cand l2 hv2
  simp only [countHelper_append, countHelper_cons, update_same, hc1, hc2]
  omega

/-- Changing a voter's preference from `some false` to `none` decreases the `some false` count on
a duplicate-free list containing that voter by `1` (`main.tex`, Section 4.3,
`update_count_lemma_1`). -/
theorem update_count_lemma_1 [DecidableEq V] (v : V) (p : Preferences V) (l : List V)
    (hl : l.Nodup) (hp : p v = some false) (hv : v ∈ l) :
    countHelper isSomeFalse p l = 1 + countHelper isSomeFalse (update v none p) l := by
  have h := countHelper_update_of_mem isSomeFalse p v none l hl hv
  rw [hp] at h
  simp only [isSomeFalse_some, Bool.not_false, ↓reduceIte, isSomeFalse_none,
    Bool.false_eq_true] at h
  omega

/-- General single-voter update identity for total vote count `count`. -/
theorem count_update_eq [Fintype V] [DecidableEq V] (f : Candidate → Bool) (p : Preferences V)
    (v : V) (cand : Candidate) :
    count f (update v cand p) + (if f (p v) then 1 else 0) =
      count f p + (if f cand then 1 else 0) := by
  obtain ⟨l, hl, hmem⟩ := exists_nodup_complete_list (V := V)
  rw [← countHelper_eq_count f (update v cand p) hl hmem, ← countHelper_eq_count f p hl hmem]
  exact countHelper_update_of_mem f p v cand l hl (hmem v)

/-- The simple majority election rule is monotone (`main.tex`, Section 4.3). -/
theorem monotone_majorityElection [Fintype V] [DecidableEq V] :
    IsMonotone (majorityElection (V := V)) := by
  intro p hp
  have hle : count isSomeFalse p ≤ count isSomeTrue p := by
    rcases hp with ht | hn
    · by_contra hgt
      have hlt : count isSomeTrue p < count isSomeFalse p := Nat.lt_of_not_ge hgt
      rw [majorityElection_of_gt hlt] at ht
      cases ht
    · by_contra hgt
      have hlt : count isSomeTrue p < count isSomeFalse p := Nat.lt_of_not_ge hgt
      rw [majorityElection_of_gt hlt] at hn
      cases hn
  refine ⟨?_, ?_, ?_⟩
  · intro v hpv
    have hf := count_update_eq isSomeFalse p v none
    have ht := count_update_eq isSomeTrue p v none
    rw [hpv] at hf ht
    simp only [isSomeFalse_some, Bool.not_false, ↓reduceIte, isSomeFalse_none,
      isSomeTrue_some, isSomeTrue_none, Bool.false_eq_true] at hf ht
    exact majorityElection_of_lt (by omega)
  · intro v hpv
    have hf := count_update_eq isSomeFalse p v (some true)
    have ht := count_update_eq isSomeTrue p v (some true)
    rw [hpv] at hf ht
    simp only [isSomeFalse_some, Bool.not_false, Bool.not_true, ↓reduceIte,
      isSomeTrue_some, Bool.false_eq_true] at hf ht
    exact majorityElection_of_lt (by omega)
  · intro v hpv
    have hf := count_update_eq isSomeFalse p v (some true)
    have ht := count_update_eq isSomeTrue p v (some true)
    rw [hpv] at hf ht
    simp only [isSomeFalse_none, isSomeFalse_some, Bool.not_true,
      isSomeTrue_none, isSomeTrue_some, ↓reduceIte, Bool.false_eq_true] at hf ht
    exact majorityElection_of_lt (by omega)

end Papers.arxiv_2210_05342
