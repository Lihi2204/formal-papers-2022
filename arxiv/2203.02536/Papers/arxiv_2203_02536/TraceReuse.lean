module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley Smith, Aidan Goldfarb, Chen Ding,
   "Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication",
   arXiv:2203.02536, https://arxiv.org/abs/2203.02536. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02536.Framework
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Nodup

/-!
# Compositional Trace Reuse-Distance Infrastructure

This module establishes universal trace-composition lemmas for `reuseDistMultiset` over
arbitrary memory-address types: prefix/suffix cross-boundary decomposition, disjoint-prefix
invariance, `Nodup` vanishing, and injective-relabeling invariance.

## Main definitions

* `prefixBeforeFirst` and `suffixFromLast`: prefix strictly before the first occurrence of `x`,
  and suffix strictly after the last occurrence of `x`.
* `crossReuseMultiset`: index-free multiset of cross-boundary reuse distances between `tr₁` and
  `tr₂`, given as the image of `tr₁.toFinset ∩ tr₂.toFinset` under the suffix-union-prefix
  cardinality map.

## Main results

* `reuseDistMultiset_append`: `reuseDistMultiset (tr₁ ++ tr₂) = reuseDistMultiset tr₁ +
  reuseDistMultiset tr₂ + crossReuseMultiset tr₁ tr₂`.
* `reuseDistMultiset_append_of_disjoint` and `reuseDistMultiset_of_nodup`.
* `reuseDistMultiset_map_injective` and `crossReuseMultiset_map_injective`.
* `crossReuseMultiset_append_left_disjoint`: prepending a prefix disjoint from `tr₂` preserves
  `crossReuseMultiset`.
-/

public section

namespace Papers.arxiv_2203_02536

section TraceComposition

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Prefix of `tr` strictly before the first occurrence of `x`. -/
@[expose] def prefixBeforeFirst : List α → α → List α
  | [], _ => []
  | a :: tl, x => if a = x then [] else a :: prefixBeforeFirst tl x

/-- Suffix of `tr` strictly after the last occurrence of `x`. -/
@[expose] def suffixFromLast (tr : List α) (x : α) : List α :=
  (prefixBeforeFirst tr.reverse x).reverse

/-- Multiset of cross-boundary finite reuse distances incurred at first-in-`tr₂` accesses that
previously occurred in `tr₁`. -/
@[expose] def crossReuseMultiset (tr₁ tr₂ : List α) : Multiset ℕ :=
  (tr₁.toFinset ∩ tr₂.toFinset).val.map fun x ↦
    (insert x ((suffixFromLast tr₁ x).toFinset ∪ (prefixBeforeFirst tr₂ x).toFinset)).card

/-- Finite reuse distance at position `t` (`0` if cold or out of bounds). -/
def reuseDistVal (tr : List α) (t : ℕ) : ℕ :=
  match prevAccess tr t with
  | none => 0
  | some s => ((tr.drop s).take (t - s + 1)).toFinset.card

theorem list_toFinset_map (f : α → β) (l : List α) :
    (l.map f).toFinset = l.toFinset.image f := by
  ext y; simp

theorem finset_union_val_of_disjoint {s t : Finset α} (h : Disjoint s t) :
    (s ∪ t).val = s.val + t.val := by
  ext x
  rw [Multiset.count_add]
  by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t
  · exact absurd hxt (Finset.disjoint_left.mp h hxs)
  · simp [Multiset.count_eq_one_of_mem (Finset.nodup _) hxs,
      Multiset.count_eq_zero.mpr hxt]
  · simp [Multiset.count_eq_one_of_mem (Finset.nodup _) hxt,
      Multiset.count_eq_zero.mpr hxs]
  · simp [Multiset.count_eq_zero.mpr hxs, Multiset.count_eq_zero.mpr hxt]

theorem prefixBeforeFirst_spec {tr : List α} {x : α} (hx : x ∈ tr) :
    ∃ post, tr = prefixBeforeFirst tr x ++ x :: post ∧ x ∉ prefixBeforeFirst tr x := by
  induction tr with
  | nil => simp at hx
  | cons a tl ih =>
    by_cases hax : a = x
    · subst hax
      exact ⟨tl, by simp [prefixBeforeFirst], by simp [prefixBeforeFirst]⟩
    · have hxa : x ≠ a := Ne.symm hax
      have hx' : x ∈ tl := by simpa [hxa] using hx
      rcases ih hx' with ⟨post, htl, hnot⟩
      refine ⟨post, ?_, ?_⟩
      · simp only [prefixBeforeFirst, hax, ↓reduceIte, List.cons_append]
        exact congrArg (a :: ·) htl
      · simp [prefixBeforeFirst, hax, hxa, hnot]

theorem prefixBeforeFirst_eq_of_split {l₁ l₂ : List α} {x : α} (hnot : x ∉ l₁) :
    prefixBeforeFirst (l₁ ++ x :: l₂) x = l₁ := by
  induction l₁ with
  | nil => simp [prefixBeforeFirst]
  | cons a tl ih =>
    simp only [List.mem_cons, not_or] at hnot
    have hne : a ≠ x := Ne.symm hnot.1
    simp [prefixBeforeFirst, hne, ih hnot.2]

theorem prefixBeforeFirst_append_of_mem_left {tr₁ tr₂ : List α} {x : α} (hx : x ∈ tr₁) :
    prefixBeforeFirst (tr₁ ++ tr₂) x = prefixBeforeFirst tr₁ x := by
  rcases prefixBeforeFirst_spec hx with ⟨post, htr₁, hnot⟩
  conv_lhs => rw [htr₁, List.append_assoc, List.cons_append]
  exact prefixBeforeFirst_eq_of_split hnot

theorem prefixBeforeFirst_append_of_notMem_left {tr₁ tr₂ : List α} {x : α} (hx : x ∉ tr₁) :
    prefixBeforeFirst (tr₁ ++ tr₂) x = tr₁ ++ prefixBeforeFirst tr₂ x := by
  induction tr₁ with
  | nil => simp
  | cons a tl ih =>
    simp only [List.mem_cons, not_or] at hx
    have hne : a ≠ x := Ne.symm hx.1
    simp [prefixBeforeFirst, hne, ih hx.2]

theorem prefixBeforeFirst_map {f : α → β} (hf : Function.Injective f) (tr : List α) (x : α) :
    prefixBeforeFirst (tr.map f) (f x) = (prefixBeforeFirst tr x).map f := by
  induction tr with
  | nil => simp [prefixBeforeFirst]
  | cons a tl ih =>
    by_cases hax : a = x
    · subst hax; simp [prefixBeforeFirst]
    · have hne : f a ≠ f x := fun h ↦ hax (hf h)
      simp [prefixBeforeFirst, hax, hne, ih]

theorem suffixFromLast_spec {tr : List α} {x : α} (hx : x ∈ tr) :
    ∃ pre, tr = pre ++ x :: suffixFromLast tr x ∧ x ∉ suffixFromLast tr x := by
  rcases prefixBeforeFirst_spec (List.mem_reverse.mpr hx) with ⟨post, hrev, hnot⟩
  refine ⟨post.reverse, ?_, by simpa [suffixFromLast] using hnot⟩
  have h := congrArg List.reverse hrev
  simpa [suffixFromLast, List.reverse_append, List.append_assoc] using h

theorem suffixFromLast_eq_of_split {l₁ l₂ : List α} {x : α} (hnot : x ∉ l₂) :
    suffixFromLast (l₁ ++ x :: l₂) x = l₂ := by
  unfold suffixFromLast
  have hrev : (l₁ ++ x :: l₂).reverse = l₂.reverse ++ x :: l₁.reverse := by
    simp [List.reverse_append, List.append_assoc]
  rw [hrev, prefixBeforeFirst_eq_of_split (by simpa using hnot), List.reverse_reverse]

theorem suffixFromLast_append_of_mem_right {tr₁ tr₂ : List α} {x : α} (hx : x ∈ tr₂) :
    suffixFromLast (tr₁ ++ tr₂) x = suffixFromLast tr₂ x := by
  unfold suffixFromLast
  rw [List.reverse_append, prefixBeforeFirst_append_of_mem_left (List.mem_reverse.mpr hx)]

theorem suffixFromLast_append_of_notMem_right {tr₁ tr₂ : List α} {x : α} (hx : x ∉ tr₂) :
    suffixFromLast (tr₁ ++ tr₂) x = suffixFromLast tr₁ x ++ tr₂ := by
  unfold suffixFromLast
  rw [List.reverse_append, prefixBeforeFirst_append_of_notMem_left (by simpa using hx),
    List.reverse_append, List.reverse_reverse]

theorem suffixFromLast_map {f : α → β} (hf : Function.Injective f) (tr : List α) (x : α) :
    suffixFromLast (tr.map f) (f x) = (suffixFromLast tr x).map f := by
  unfold suffixFromLast
  rw [← List.map_reverse, prefixBeforeFirst_map hf, List.map_reverse]

theorem prevAccess_append_left {tr₁ tr₂ : List α} {t : ℕ} (ht : t < tr₁.length) :
    prevAccess (tr₁ ++ tr₂) t = prevAccess tr₁ t := by
  cases h : prevAccess tr₁ t with
  | none =>
    rw [prevAccess_eq_none_iff] at h ⊢
    intro _ s hs
    have hs₁ : s < tr₁.length := Nat.lt_trans hs ht
    simpa [List.getElem_append_left hs₁, List.getElem_append_left ht] using h ht s hs
  | some s =>
    rw [prevAccess_eq_some_iff] at h ⊢
    rcases h with ⟨_, hs, hget, hmax⟩
    have hs₁ : s < tr₁.length := Nat.lt_trans hs ht
    refine ⟨by simp; omega, hs, ?_, ?_⟩
    · simpa [List.getElem_append_left hs₁, List.getElem_append_left ht] using hget
    · intro r hsr hrt
      have hr₁ : r < tr₁.length := Nat.lt_trans hrt ht
      simpa [List.getElem_append_left hr₁, List.getElem_append_left ht] using hmax r hsr hrt

theorem reuseDistVal_append_left {tr₁ tr₂ : List α} {t : ℕ} (ht : t < tr₁.length) :
    reuseDistVal (tr₁ ++ tr₂) t = reuseDistVal tr₁ t := by
  unfold reuseDistVal
  rw [prevAccess_append_left ht]
  cases h : prevAccess tr₁ t with
  | none => rfl
  | some s =>
    dsimp only
    rcases prevAccess_eq_some_iff.mp h with ⟨_, hs, _, _⟩
    have hdrop : ((tr₁ ++ tr₂).drop s).take (t - s + 1) = (tr₁.drop s).take (t - s + 1) := by
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
    rw [hdrop]

theorem prevAccess_append_right_of_some {tr₁ tr₂ : List α} {j s : ℕ}
    (h : prevAccess tr₂ j = some s) :
    prevAccess (tr₁ ++ tr₂) (tr₁.length + j) = some (tr₁.length + s) := by
  rw [prevAccess_eq_some_iff] at h ⊢
  rcases h with ⟨hj, hs, hget, hmax⟩
  refine ⟨by simp; omega, by omega, ?_, ?_⟩
  · simpa [List.getElem_append_right (Nat.le_add_right _ _)] using hget
  · intro r hsr hrt
    have hr_ge : tr₁.length ≤ r := by omega
    have hr' : r - tr₁.length < j := by omega
    have h1 := hmax (r - tr₁.length) (by omega) hr'
    simpa [List.getElem_append_right hr_ge, List.getElem_append_right (Nat.le_add_right _ _)]
      using h1

theorem reuseDistVal_append_right_of_some {tr₁ tr₂ : List α} {j s : ℕ}
    (h : prevAccess tr₂ j = some s) :
    reuseDistVal (tr₁ ++ tr₂) (tr₁.length + j) = reuseDistVal tr₂ j := by
  unfold reuseDistVal
  rw [prevAccess_append_right_of_some h, h]
  dsimp only
  have hsub : tr₁.length + j - (tr₁.length + s) + 1 = j - s + 1 := by omega
  have hdrop : (tr₁ ++ tr₂).drop (tr₁.length + s) = tr₂.drop s := by
    rw [List.drop_append]
    have hle : tr₁.length + s - tr₁.length = s := Nat.add_sub_cancel_left _ _
    rw [List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append, hle]
  rw [hsub, hdrop]

theorem prevAccess_append_right_of_none_notMem {tr₁ tr₂ : List α} {j : ℕ}
    (hj : j < tr₂.length) (hnone : prevAccess tr₂ j = none) (hnot : tr₂[j]'hj ∉ tr₁) :
    prevAccess (tr₁ ++ tr₂) (tr₁.length + j) = none := by
  rw [prevAccess_eq_none_iff] at hnone ⊢
  intro _ s hs
  by_cases hs1 : s < tr₁.length
  · intro heq
    rw [List.getElem_append_left hs1, List.getElem_append_right (Nat.le_add_right _ _)] at heq
    simp only [Nat.add_sub_cancel_left] at heq
    exact hnot (heq ▸ List.getElem_mem hs1)
  · have hs_ge : tr₁.length ≤ s := by omega
    have h1 := hnone hj (s - tr₁.length) (by omega)
    simpa [List.getElem_append_right hs_ge, List.getElem_append_right (Nat.le_add_right _ _)]
      using h1

theorem prevAccess_between (l₁ l₂ l₃ : List α) {x : α} (hnot : x ∉ l₂) :
    prevAccess (l₁ ++ x :: l₂ ++ x :: l₃) (l₁.length + 1 + l₂.length) = some l₁.length := by
  rw [prevAccess_eq_some_iff]
  have hlen : l₁.length + 1 + l₂.length < (l₁ ++ x :: l₂ ++ x :: l₃).length := by simp; omega
  have hget_s : (l₁ ++ x :: l₂ ++ x :: l₃)[l₁.length]'(by omega) = x := by
    have heq : l₁ ++ x :: l₂ ++ x :: l₃ = l₁ ++ (x :: l₂ ++ x :: l₃) := by
      simp [List.append_assoc]
    have hlt : l₁.length < (l₁ ++ (x :: l₂ ++ x :: l₃)).length := by simp
    have h1 : (l₁ ++ x :: l₂ ++ x :: l₃)[l₁.length]'(by omega) =
        (l₁ ++ (x :: l₂ ++ x :: l₃))[l₁.length]'hlt := by congr 1
    rw [h1, List.getElem_append_right (le_refl _)]
    simp
  have hget_t : (l₁ ++ x :: l₂ ++ x :: l₃)[l₁.length + 1 + l₂.length]'hlen = x := by
    have hge : (l₁ ++ x :: l₂).length ≤ l₁.length + 1 + l₂.length := by simp; omega
    rw [List.getElem_append_right hge]
    have hsub : l₁.length + 1 + l₂.length - (l₁ ++ x :: l₂).length = 0 := by simp; omega
    simp only [hsub, List.getElem_cons_zero]
  refine ⟨hlen, by omega, by rw [hget_s, hget_t], ?_⟩
  intro r hsr hrt
  rw [hget_t]
  have hr_lt : r < (l₁ ++ x :: l₂).length := by simp; omega
  rw [List.getElem_append_left hr_lt]
  have hmem : (l₁ ++ x :: l₂)[r]'hr_lt ∈ l₂ := by
    have hge' : (l₁ ++ [x]).length ≤ r := by simp; omega
    have hr' : r < ((l₁ ++ [x]) ++ l₂).length := by simp; omega
    have hget' : (l₁ ++ x :: l₂)[r]'hr_lt = ((l₁ ++ [x]) ++ l₂)[r]'hr' := by
      congr 1; simp
    rw [hget', List.getElem_append_right hge']
    exact List.getElem_mem _
  intro heq
  exact hnot (heq ▸ hmem)

theorem reuseDistVal_between (l₁ l₂ l₃ : List α) {x : α} (hnot : x ∉ l₂) :
    reuseDistVal (l₁ ++ x :: l₂ ++ x :: l₃) (l₁.length + 1 + l₂.length) =
      (insert x l₂.toFinset).card := by
  unfold reuseDistVal
  rw [prevAccess_between l₁ l₂ l₃ hnot]
  dsimp only
  have hdrop : (l₁ ++ x :: l₂ ++ x :: l₃).drop l₁.length = x :: l₂ ++ x :: l₃ := by
    rw [List.append_assoc, List.drop_left]
  have hsub : l₁.length + 1 + l₂.length - l₁.length + 1 = l₂.length + 2 := by omega
  rw [hdrop, hsub]
  have htake : (x :: l₂ ++ x :: l₃).take (l₂.length + 2) = x :: (l₂ ++ [x]) := by
    have h1 : x :: l₂ ++ x :: l₃ = (x :: l₂) ++ (x :: l₃) := rfl
    rw [h1, List.take_append]
    have hlen1 : (x :: l₂).length = l₂.length + 1 := by simp
    rw [List.take_of_length_le (by omega), hlen1]
    have h2 : l₂.length + 2 - (l₂.length + 1) = 1 := by omega
    rw [h2, List.take_succ_cons, List.take_zero]
    rfl
  rw [htake]
  congr 1
  ext y
  simp [List.mem_toFinset]

/-- Cross-boundary reuse characterization at a first-in-`tr₂` position whose address occurs in
`tr₁`. -/
private theorem cross_pos_spec {tr₁ tr₂ : List α} {j : ℕ} (hj : j < tr₂.length)
    (hnone : prevAccess tr₂ j = none) (hmem : tr₂[j]'hj ∈ tr₁) :
    (prevAccess (tr₁ ++ tr₂) (tr₁.length + j)).isSome = true ∧
    reuseDistVal (tr₁ ++ tr₂) (tr₁.length + j) =
      (insert (tr₂[j]'hj)
        ((suffixFromLast tr₁ (tr₂[j]'hj)).toFinset ∪
          (prefixBeforeFirst tr₂ (tr₂[j]'hj)).toFinset)).card := by
  set x := tr₂[j]'hj
  rcases suffixFromLast_spec hmem with ⟨pre₁, htr₁, hnot₁⟩
  rcases prefixBeforeFirst_spec (x := x) (List.getElem_mem hj) with ⟨post₂, htr₂, hnot₂⟩
  have hj_eq : j = (prefixBeforeFirst tr₂ x).length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget : tr₂[j]'hj = (prefixBeforeFirst tr₂ x)[j]'hlt := by
        have hlen' : j < (prefixBeforeFirst tr₂ x ++ x :: post₂).length := by rw [← htr₂]; exact hj
        have h1 : tr₂[j]'hj = (prefixBeforeFirst tr₂ x ++ x :: post₂)[j]'hlen' := by
          congr 1
        rw [h1, List.getElem_append_left hlt]
      have hmem_pre : (prefixBeforeFirst tr₂ x)[j]'hlt ∈ prefixBeforeFirst tr₂ x :=
        List.getElem_mem hlt
      rw [← hget] at hmem_pre
      exact hnot₂ hmem_pre
    · have hlen_pre : (prefixBeforeFirst tr₂ x).length < tr₂.length := by
        have := congrArg List.length htr₂; simp at this; omega
      have hget_pre : tr₂[(prefixBeforeFirst tr₂ x).length]'hlen_pre = x := by
        have hlen' : (prefixBeforeFirst tr₂ x).length <
            (prefixBeforeFirst tr₂ x ++ x :: post₂).length := by simp
        have h1 : tr₂[(prefixBeforeFirst tr₂ x).length]'hlen_pre =
            (prefixBeforeFirst tr₂ x ++ x :: post₂)[(prefixBeforeFirst tr₂ x).length]'hlen' := by
          congr 1
        rw [h1, List.getElem_append_right (le_refl _)]
        simp
      exact prevAccess_eq_none_iff.mp hnone hj (prefixBeforeFirst tr₂ x).length hgt hget_pre
  have hsplit : tr₁ ++ tr₂ =
      pre₁ ++ x :: (suffixFromLast tr₁ x ++ prefixBeforeFirst tr₂ x) ++ x :: post₂ := by
    conv_lhs => rw [htr₁, htr₂]
    simp [List.append_assoc]
  have hpos : tr₁.length + j =
      pre₁.length + 1 + (suffixFromLast tr₁ x ++ prefixBeforeFirst tr₂ x).length := by
    have hlen1 : tr₁.length = pre₁.length + 1 + (suffixFromLast tr₁ x).length := by
      have := congrArg List.length htr₁; simp at this; omega
    rw [hlen1, hj_eq, List.length_append]; omega
  have hnot : x ∉ suffixFromLast tr₁ x ++ prefixBeforeFirst tr₂ x := by
    simp [List.mem_append, hnot₁, hnot₂]
  constructor
  · rw [hsplit, hpos, prevAccess_between pre₁ _ post₂ hnot]; rfl
  · rw [hsplit, hpos, reuseDistVal_between pre₁ _ post₂ hnot, List.toFinset_append]

/-- Exact multiset decomposition of `reuseDistMultiset (tr₁ ++ tr₂)` into internal reuses of
`tr₁`, internal reuses of `tr₂`, and cross-boundary reuses `crossReuseMultiset tr₁ tr₂`. -/
theorem reuseDistMultiset_append (tr₁ tr₂ : List α) :
    reuseDistMultiset (tr₁ ++ tr₂) =
      reuseDistMultiset tr₁ + reuseDistMultiset tr₂ + crossReuseMultiset tr₁ tr₂ := by
  ext d
  rw [Multiset.count_add, Multiset.count_add]
  rw [reuseDistMultiset_eq_val_map, reuseDistMultiset_eq_val_map, reuseDistMultiset_eq_val_map]
  unfold crossReuseMultiset
  simp only [Multiset.count_map]
  rw [← Finset.filter_val, ← Finset.filter_val, ← Finset.filter_val, ← Finset.filter_val,
    Finset.card_val, Finset.card_val, Finset.card_val, Finset.card_val]
  let S := ((Finset.range (tr₁ ++ tr₂).length).filter
      fun t ↦ (prevAccess (tr₁ ++ tr₂) t).isSome).filter
      fun t ↦ d = reuseDistVal (tr₁ ++ tr₂) t
  let S₁ := S.filter fun t ↦ t < tr₁.length
  let S₂ := S.filter fun t ↦ tr₁.length ≤ t ∧ (prevAccess tr₂ (t - tr₁.length)).isSome
  let S₃ := S.filter fun t ↦ tr₁.length ≤ t ∧ prevAccess tr₂ (t - tr₁.length) = none
  have hpart : S = S₁ ∪ S₂ ∪ S₃ := by
    ext t
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter]
    by_cases htS : t ∈ S
    · simp only [htS, true_and]
      cases hp : prevAccess tr₂ (t - tr₁.length) <;>
        simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, reduceCtorEq,
          and_false, and_true, or_false, true_iff] <;> omega
    · simp [htS]
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun t h1 h2 ↦ by
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
  have hd13 : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun t h1 h3 ↦ by
    simp only [S₁, S₃, Finset.mem_filter] at h1 h3; omega
  have hd23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun t h2 h3 ↦ by
    simp only [S₂, S₃, Finset.mem_filter] at h2 h3
    rw [h3.2.2] at h2; simp at h2
  have hcardS : S.card = S₁.card + S₂.card + S₃.card := by
    rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12]
  have hc1 : S₁.card =
      (((Finset.range tr₁.length).filter fun t ↦ (prevAccess tr₁ t).isSome).filter
        fun t ↦ d = reuseDistVal tr₁ t).card := by
    congr 1; ext t
    simp only [S₁, S, Finset.mem_filter, Finset.mem_range, List.length_append]
    constructor
    · rintro ⟨⟨⟨_, hsome⟩, hdeq⟩, ht1⟩
      rw [prevAccess_append_left ht1] at hsome
      rw [reuseDistVal_append_left ht1] at hdeq
      exact ⟨⟨ht1, hsome⟩, hdeq⟩
    · rintro ⟨⟨ht1, hsome⟩, hdeq⟩
      refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ht1⟩
      · rwa [prevAccess_append_left ht1]
      · rwa [reuseDistVal_append_left ht1]
  have hc2 : S₂.card =
      (((Finset.range tr₂.length).filter fun t ↦ (prevAccess tr₂ t).isSome).filter
        fun t ↦ d = reuseDistVal tr₂ t).card := by
    refine Finset.card_bij (fun t _ ↦ t - tr₁.length) ?_ ?_ ?_
    · intro t ht
      simp only [S₂, S, Finset.mem_filter, Finset.mem_range, List.length_append] at ht ⊢
      rcases ht with ⟨⟨⟨ht_len, _⟩, hdeq⟩, hge, hsome2⟩
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome2
      have hadd : tr₁.length + (t - tr₁.length) = t := Nat.add_sub_of_le hge
      rw [← hadd, reuseDistVal_append_right_of_some hs] at hdeq
      exact ⟨⟨by omega, hsome2⟩, hdeq⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [S₂, Finset.mem_filter] at ht₁ ht₂
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      rcases hj with ⟨⟨hj_lt, hsome2⟩, hdeq⟩
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome2
      refine ⟨tr₁.length + j, ?_, Nat.add_sub_cancel_left _ _⟩
      simp only [S₂, S, Finset.mem_filter, Finset.mem_range, List.length_append,
        Nat.add_sub_cancel_left]
      refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, Nat.le_add_right _ _, hsome2⟩
      · rw [prevAccess_append_right_of_some hs]; rfl
      · rwa [reuseDistVal_append_right_of_some hs]
  have hc3 : S₃.card =
      ((tr₁.toFinset ∩ tr₂.toFinset).filter fun x ↦
        d = (insert x
          ((suffixFromLast tr₁ x).toFinset ∪ (prefixBeforeFirst tr₂ x).toFinset)).card).card := by
    have hj_lt_of_mem : ∀ t ∈ S₃, t - tr₁.length < tr₂.length := fun t ht ↦ by
      simp only [S₃, S, Finset.mem_filter, Finset.mem_range, List.length_append] at ht; omega
    refine Finset.card_bij (fun t ht ↦ tr₂[t - tr₁.length]'(hj_lt_of_mem t ht)) ?_ ?_ ?_
    · intro t ht
      have hj := hj_lt_of_mem t ht
      simp only [S₃, S, Finset.mem_filter, Finset.mem_range, List.length_append] at ht
      rcases ht with ⟨⟨⟨_, hsome⟩, hdeq⟩, hge, hnone2⟩
      have hadd : tr₁.length + (t - tr₁.length) = t := Nat.add_sub_of_le hge
      have hmem1 : tr₂[t - tr₁.length]'hj ∈ tr₁ := by
        by_contra hnot
        have hnp := prevAccess_append_right_of_none_notMem hj hnone2 hnot
        rw [hadd] at hnp
        rw [hnp] at hsome
        simp at hsome
      have hspec := cross_pos_spec hj hnone2 hmem1
      rw [hadd] at hspec
      rw [hspec.2] at hdeq
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr hmem1, List.mem_toFinset.mpr (List.getElem_mem hj)⟩, hdeq⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have hj₁ := hj_lt_of_mem t₁ ht₁
      have hj₂ := hj_lt_of_mem t₂ ht₂
      simp only [S₃, Finset.mem_filter] at ht₁ ht₂
      have hne_sub : t₁ - tr₁.length = t₂ - tr₁.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact prevAccess_eq_none_iff.mp ht₂.2.2 hj₂ (t₁ - tr₁.length) hlt heq
        · exact prevAccess_eq_none_iff.mp ht₁.2.2 hj₁ (t₂ - tr₁.length) hgt heq.symm
      omega
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hx_inter, hdeq⟩
      rcases Finset.mem_inter.mp hx_inter with ⟨hx1, hx2⟩
      rw [List.mem_toFinset] at hx1 hx2
      rcases prefixBeforeFirst_spec hx2 with ⟨post, htr₂, hnot⟩
      let j := (prefixBeforeFirst tr₂ x).length
      have hj_lt : j < tr₂.length := by
        have := congrArg List.length htr₂; simp [j] at this ⊢; omega
      have hget : tr₂[j]'hj_lt = x := by
        have hlen' : j < (prefixBeforeFirst tr₂ x ++ x :: post).length := by simp [j]
        have h1 : tr₂[j]'hj_lt = (prefixBeforeFirst tr₂ x ++ x :: post)[j]'hlen' := by congr 1
        rw [h1, List.getElem_append_right (le_refl _)]; simp
      have hnone : prevAccess tr₂ j = none := by
        rw [prevAccess_eq_none_iff]
        intro _ s hs heq
        rw [hget] at heq
        have hlen' : s < (prefixBeforeFirst tr₂ x ++ x :: post).length := by
          rw [← htr₂]; exact Nat.lt_trans hs hj_lt
        have h1 : tr₂[s]'(Nat.lt_trans hs hj_lt) =
            (prefixBeforeFirst tr₂ x ++ x :: post)[s]'hlen' := by congr 1
        rw [h1, List.getElem_append_left hs] at heq
        have hmem_pre : (prefixBeforeFirst tr₂ x)[s]'hs ∈ prefixBeforeFirst tr₂ x :=
          List.getElem_mem hs
        rw [heq] at hmem_pre
        exact hnot hmem_pre
      have hspec := cross_pos_spec hj_lt hnone (hget.symm ▸ hx1)
      have hmemS3 : tr₁.length + j ∈ S₃ := by
        simp only [S₃, S, Finset.mem_filter, Finset.mem_range, List.length_append,
          Nat.add_sub_cancel_left]
        exact ⟨⟨⟨by omega, hspec.1⟩, by rw [hspec.2, hget]; exact hdeq⟩,
          Nat.le_add_right _ _, hnone⟩
      refine ⟨tr₁.length + j, hmemS3, ?_⟩
      simpa [Nat.add_sub_cancel_left] using hget
  change S.card = _
  rw [hcardS, hc1, hc2, hc3]
  rfl

theorem crossReuseMultiset_eq_zero_of_disjoint {tr₁ tr₂ : List α}
    (hdisj : Disjoint tr₁.toFinset tr₂.toFinset) :
    crossReuseMultiset tr₁ tr₂ = 0 := by
  simp [crossReuseMultiset, Finset.disjoint_iff_inter_eq_empty.mp hdisj]

theorem reuseDistMultiset_append_of_disjoint {tr₁ tr₂ : List α}
    (hdisj : Disjoint tr₁.toFinset tr₂.toFinset) :
    reuseDistMultiset (tr₁ ++ tr₂) = reuseDistMultiset tr₁ + reuseDistMultiset tr₂ := by
  rw [reuseDistMultiset_append, crossReuseMultiset_eq_zero_of_disjoint hdisj, add_zero]

theorem reuseDistMultiset_of_nodup {tr : List α} (hnd : tr.Nodup) :
    reuseDistMultiset tr = 0 := by
  rw [reuseDistMultiset_eq_val_map]
  have hempty : (Finset.range tr.length).filter (fun t ↦ (prevAccess tr t).isSome) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro t ht
    have ht_lt : t < tr.length := Finset.mem_range.mp ht
    have hnone : prevAccess tr t = none := by
      rw [prevAccess_eq_none_iff]
      intro _ s hs heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq
      omega
    simp [hnone]
  rw [hempty]
  simp

theorem prevAccess_map_injective {f : α → β} (hf : Function.Injective f) (tr : List α) (t : ℕ) :
    prevAccess (tr.map f) t = prevAccess tr t := by
  cases h : prevAccess tr t with
  | none =>
    rw [prevAccess_eq_none_iff] at h ⊢
    intro ht s hs heq
    simp only [List.length_map] at ht
    simp only [List.getElem_map] at heq
    exact h ht s hs (hf heq)
  | some s =>
    rw [prevAccess_eq_some_iff] at h ⊢
    rcases h with ⟨ht, hs, hget, hmax⟩
    refine ⟨by simpa using ht, hs, by simp [hget], fun r hsr hrt heq ↦ ?_⟩
    simp only [List.getElem_map] at heq
    exact hmax r hsr hrt (hf heq)

/-- Injective-relabeling invariance of `reuseDistMultiset`. -/
theorem reuseDistMultiset_map_injective {f : α → β} (hf : Function.Injective f) (tr : List α) :
    reuseDistMultiset (tr.map f) = reuseDistMultiset tr := by
  rw [reuseDistMultiset_eq_val_map, reuseDistMultiset_eq_val_map, List.length_map]
  have hfilt : (Finset.range tr.length).filter (fun t ↦ (prevAccess (tr.map f) t).isSome) =
      (Finset.range tr.length).filter (fun t ↦ (prevAccess tr t).isSome) := by
    ext t; simp [prevAccess_map_injective hf]
  rw [hfilt]
  apply Multiset.map_congr rfl
  intro t _
  rw [prevAccess_map_injective hf]
  cases prevAccess tr t with
  | none => rfl
  | some s =>
    dsimp only
    rw [← List.map_drop, ← List.map_take, list_toFinset_map]
    exact Finset.card_image_of_injective _ hf

/-- Injective-relabeling invariance of `crossReuseMultiset`. -/
theorem crossReuseMultiset_map_injective {f : α → β} (hf : Function.Injective f)
    (tr₁ tr₂ : List α) :
    crossReuseMultiset (tr₁.map f) (tr₂.map f) = crossReuseMultiset tr₁ tr₂ := by
  unfold crossReuseMultiset
  rw [list_toFinset_map, list_toFinset_map, ← Finset.image_inter _ _ hf,
    Finset.image_val_of_injOn hf.injOn, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro x _
  dsimp only [Function.comp_apply]
  rw [suffixFromLast_map hf, prefixBeforeFirst_map hf, list_toFinset_map, list_toFinset_map,
    ← Finset.image_union, ← Finset.image_insert]
  exact Finset.card_image_of_injective _ hf

/-- Prepending a prefix `tr₀` disjoint from `tr₂` leaves `crossReuseMultiset` unchanged. -/
theorem crossReuseMultiset_append_left_disjoint {tr₀ tr₁ tr₂ : List α}
    (hdisj : Disjoint tr₀.toFinset tr₂.toFinset) :
    crossReuseMultiset (tr₀ ++ tr₁) tr₂ = crossReuseMultiset tr₁ tr₂ := by
  unfold crossReuseMultiset
  have hinter : (tr₀ ++ tr₁).toFinset ∩ tr₂.toFinset = tr₁.toFinset ∩ tr₂.toFinset := by
    rw [List.toFinset_append, Finset.union_inter_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.empty_union]
  rw [hinter]
  apply Multiset.map_congr rfl
  intro x hx
  have hx1 : x ∈ tr₁ := List.mem_toFinset.mp (Finset.mem_inter.mp hx).1
  rw [suffixFromLast_append_of_mem_right hx1]

theorem crossReuseMultiset_eq_map (tr₁ tr₂ : List α) :
    crossReuseMultiset tr₁ tr₂ =
      (tr₁.toFinset ∩ tr₂.toFinset).val.map fun x ↦
        (insert x ((suffixFromLast tr₁ x).toFinset ∪ (prefixBeforeFirst tr₂ x).toFinset)).card :=
  rfl

theorem dmd_crossReuseMultiset (tr₁ tr₂ : List α) :
    dmd (crossReuseMultiset tr₁ tr₂) =
      ∑ x ∈ tr₁.toFinset ∩ tr₂.toFinset,
        Real.sqrt ((insert x ((suffixFromLast tr₁ x).toFinset ∪
          (prefixBeforeFirst tr₂ x).toFinset)).card : ℝ) := by
  rw [crossReuseMultiset_eq_map, dmd_map_finset]

theorem traceDmd_append (tr₁ tr₂ : List α) :
    traceDmd (tr₁ ++ tr₂) =
      traceDmd tr₁ + traceDmd tr₂ + dmd (crossReuseMultiset tr₁ tr₂) := by
  rw [traceDmd_eq_dmd_of_eq (reuseDistMultiset_append tr₁ tr₂), dmd_add, dmd_add]
  rfl

theorem traceDmd_of_nodup {tr : List α} (h : tr.Nodup) : traceDmd tr = 0 := by
  rw [traceDmd_eq_dmd_of_eq (reuseDistMultiset_of_nodup h), dmd_zero]

@[simp]
theorem prefixBeforeFirst_nil (x : α) : prefixBeforeFirst ([] : List α) x = [] := rfl

theorem prefixBeforeFirst_cons (a : α) (tl : List α) (x : α) :
    prefixBeforeFirst (a :: tl) x = if a = x then [] else a :: prefixBeforeFirst tl x := rfl

theorem suffixFromLast_eq_reverse_prefixBeforeFirst (tr : List α) (x : α) :
    suffixFromLast tr x = (prefixBeforeFirst tr.reverse x).reverse := rfl

@[simp]
theorem suffixFromLast_nil (x : α) : suffixFromLast ([] : List α) x = [] := rfl

theorem mem_of_mem_prefixBeforeFirst {tr : List α} {x y : α} (hy : y ∈ prefixBeforeFirst tr x) :
    y ∈ tr := by
  induction tr with
  | nil => simp [prefixBeforeFirst] at hy
  | cons a tl ih =>
    simp only [prefixBeforeFirst] at hy
    split_ifs at hy with h
    · simp at hy
    · simp only [List.mem_cons] at hy ⊢
      rcases hy with rfl | hy'
      · exact Or.inl rfl
      · exact Or.inr (ih hy')

theorem mem_of_mem_suffixFromLast {tr : List α} {x y : α} (hy : y ∈ suffixFromLast tr x) :
    y ∈ tr := by
  unfold suffixFromLast at hy
  rw [List.mem_reverse] at hy
  exact List.mem_reverse.mp (mem_of_mem_prefixBeforeFirst hy)

end TraceComposition

end Papers.arxiv_2203_02536
