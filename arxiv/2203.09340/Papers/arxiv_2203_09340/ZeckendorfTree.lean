module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Fox, "Connecting Slow Solutions to
Nested Recurrences with Linear Recurrent Sequences", arXiv:2203.09340 (v2),
https://arxiv.org/abs/2203.09340. Original paper copyright (c) 2022 Nathan Fox, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2203_09340.NestedTheorem

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Tree-Zeckendorf Bijection, Subtree Leaf Counts, and Leaf-Counting Frequencies

Subsection 4.1 (`prop:ztree`, `fig:conbij`, `cor:ztree`, `prop:ztreecount`, `TreeStuff.tex`,
lines 669–755, and `contree_diagram.tex`) of Nathan Fox (`arXiv:2203.09340v2`).

## Main declarations
* `walkChildren`, `erratum_propZtree_counterexample`, `digitsToLeaf?`, `digitsToLeaf`,
  `leafToDigitsWalk`, `zeckLeafSubtreeEquiv`, `zeckLeafSupernodeEquiv`, `zeckLeafOrderIso`,
  `nthSkeletonLeaf`, `card_leavesLt_eq_iff`.
* `ncard_leaves_below_special`, `ncard_leaves_below_supernode`.
* `firstLeafLabel_eq_cumWeight_nthSkeletonLeaf`, `fiber_leafCount_eq_Ico`,
  `ncard_regular_in_leafInterval`, `ncard_supernode_in_leafInterval`, `seqFreq_leafCount_eq`,
  `mem_fiber_leafCount_iff`.

## Formalization Notes
*  (`TreeStuff.tex`, line 675, `arXiv:2203.09340v2`): starting at the `M`-th
  supernode fails at `M = 0, 1` (`erratum_propZtree_counterexample`); repaired via
  `special a d.length`.
-/

public section
namespace Papers.arxiv_2203_09340
open SkeletonNode

section Traversals
/-- Top-down child traversal on `T[a]`: reads digits left to right via `(v.children)[ℓ]?`. -/
def walkChildren (a : LinearRecSpec) : SkeletonNode a → List ℕ → Option (SkeletonNode a)
  | v, [] => some v
  | v, ℓ :: ds => (v.children)[ℓ]? >>= fun u ↦ walkChildren a u ds
@[simp] theorem walkChildren_nil (a : LinearRecSpec) (v : SkeletonNode a) :
    walkChildren a v [] = some v := by rfl
@[simp] theorem walkChildren_cons (a : LinearRecSpec) (v : SkeletonNode a) (ℓ : ℕ) (ds : List ℕ) :
    walkChildren a v (ℓ :: ds) = ((v.children)[ℓ]? >>= fun u ↦ walkChildren a u ds) := by rfl
/-- Concatenation law for `walkChildren`. -/
theorem walkChildren_append (a : LinearRecSpec) (v : SkeletonNode a) (ds₁ ds₂ : List ℕ) :
    walkChildren a v (ds₁ ++ ds₂) = (walkChildren a v ds₁ >>= fun u ↦ walkChildren a u ds₂) := by
  induction ds₁ generalizing v with
  | nil => rfl
  | cons ℓ ds₁ ih => cases h : (v.children)[ℓ]? <;> simp [walkChildren_cons, h, ih]
/-- Counterexample to the "`M`-th supernode" start in `prop:ztree` (`TreeStuff.tex`, line 675). -/
theorem erratum_propZtree_counterexample :
    (¬ (special LinearRecSpec.conolly 0).isSupernode ∧
      walkChildren LinearRecSpec.conolly (special LinearRecSpec.conolly 0) [1] = none) ∧
    (IsAZeckWord LinearRecSpec.conolly [1, 1] ∧
      walkChildren LinearRecSpec.conolly (special LinearRecSpec.conolly 1) [1, 1] = none) :=
  ⟨⟨by simp, by rfl⟩, ⟨by decide, by decide⟩⟩
private theorem copy_eq_of_parts {a : LinearRecSpec} {m₁ m₂ : ℕ}
    {r₁ r₂ : Fin (a.totalLambda - 1)} {p₁ p₂ : List ℕ}
    {hp₁ : IsPath (finiteTree a m₁) p₁} {hp₂ : IsPath (finiteTree a m₂) p₂}
    (hm : m₁ = m₂) (hr : r₁.1 = r₂.1) (hp : p₁ = p₂) : copy m₁ r₁ p₁ hp₁ = copy m₂ r₂ p₂ hp₂ := by
  subst hm; cases Fin.ext hr; subst hp; rfl
private theorem zeroTailLength_eq_trailingZeros (q : List ℕ) :
    zeroTailLength q = trailingZeros q := by
  induction q using List.reverseRecOn with
  | nil => rfl
  | append_singleton p x ih =>
    cases x with
    | zero => rw [zeroTailLength_append_zero, trailingZeros_append_zero, ih]
    | succ k => rw [zeroTailLength_append_succ, trailingZeros_append_ne_zero _ k.succ_ne_zero]
private theorem trailingZeros_cons_ne_zero {h : ℕ} (hh : h ≠ 0) (q : List ℕ) :
    trailingZeros (h :: q) = trailingZeros q := by
  suffices ∀ l : List ℕ, leadingZeros (l ++ [h]) = leadingZeros l by
    simpa [trailingZeros_def] using this q.reverse
  intro l; induction l with
  | nil => simp [hh]
  | cons y ys ih => by_cases hy : y = 0 <;> simp [hy, ih]
private theorem isPath_finiteTree_iff_isAZeckWord (a : LinearRecSpec) (m : ℕ)
    (r : Fin (a.totalLambda - 1)) {p : List ℕ} (hp_len : p.length ≤ m) :
    IsPath (finiteTree a m) p ↔ IsAZeckWord a ((r.1 + 1) :: p) := by
  have hr_lt : r.1 + 1 < a.totalLambda := by have := a.two_le_totalLambda; have := r.2; omega
  induction p using List.reverseRecOn with
  | nil => exact ⟨fun _ ↦ (isAZeckWord_singleton_iff a _).mpr ⟨Nat.succ_pos _, hr_lt⟩,
      fun _ ↦ isPath_nil _⟩
  | append_singleton q l ih =>
    have hq_lt : q.length < m := by rw [List.length_append, List.length_singleton] at hp_len; omega
    have htz : trailingZeros ((r.1 + 1) :: q) = zeroTailLength q :=
      (trailingZeros_cons_ne_zero r.1.succ_ne_zero q).trans (zeroTailLength_eq_trailingZeros q).symm
    refine ⟨fun hp ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨hq, hl_lt⟩ := lt_children_length_of_isPath_append_singleton hp
      rw [children_length_subtreeAt_finiteTree a m hq
        (by rw [isLeaf_subtreeAt_finiteTree_iff]; omega)] at hl_lt
      rwa [← List.cons_append, isAZeckWord_append_singleton_iff ((ih hq_lt.le).mp hq) l, htz]
    · have hw' : IsAZeckWord a (((r.1 + 1) :: q) ++ [l]) := by simpa using hw
      have hw_q : IsAZeckWord a ((r.1 + 1) :: q) := by
        simpa [List.take_left] using hw'.take q.length.succ_pos (by simp)
      refine isPath_append_singleton ((ih hq_lt.le).mpr hw_q) ?_
      rw [children_length_subtreeAt_finiteTree a m _
        (by rw [isLeaf_subtreeAt_finiteTree_iff]; omega), ← htz]
      exact (isAZeckWord_append_singleton_iff hw_q l).mp hw'
private def headCopyFin {a : LinearRecSpec} (w : AZeckWord a) : Fin (a.totalLambda - 1) :=
  ⟨(w.digits[0]'w.isAZeck.length_pos) - 1, Nat.sub_lt_sub_right w.isAZeck.head_pos
    (w.isAZeck.lt_totalLambda (List.getElem_mem w.isAZeck.length_pos))⟩
private theorem digits_eq_headCopyFin_cons_tail {a : LinearRecSpec} (w : AZeckWord a) :
    ((headCopyFin w).1 + 1) :: w.digits.tail = w.digits := by
  obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil w.isAZeck.ne_nil
  have hval : (headCopyFin w).1 + 1 = x := by
    simp only [headCopyFin]
    simpa [hxs] using Nat.sub_add_cancel (by simpa [hxs] using w.isAZeck.head_pos : 0 < x)
  simp [hval, hxs]
private theorem isPath_tail_of_aZeckWord {a : LinearRecSpec} (w : AZeckWord a) :
    IsPath (finiteTree a (w.digits.length - 1)) w.digits.tail :=
  (isPath_finiteTree_iff_isAZeckWord a (w.digits.length - 1) (headCopyFin w) (by simp)).mpr
    ((digits_eq_headCopyFin_cons_tail w).symm ▸ w.isAZeck)
/-- Partial Digits-to-Leaves traversal starting at `special a d.length`. -/
def digitsToLeaf? (a : LinearRecSpec) (d : List ℕ) : Option (SkeletonNode a) :=
  walkChildren a (special a d.length) d
/-- Definitional equality for `digitsToLeaf?`. -/
theorem digitsToLeaf?_def (a : LinearRecSpec) (d : List ℕ) :
    digitsToLeaf? a d = walkChildren a (special a d.length) d := by rfl
/-- Repaired Digits-to-Leaves map sending an `a`-valid word `w` to a non-leftmost leaf of `T[a]`. -/
def digitsToLeaf (a : LinearRecSpec) (w : AZeckWord a) : SkeletonNode a :=
  .copy (w.digits.length - 1) (headCopyFin w) w.digits.tail (isPath_tail_of_aZeckWord w)
private theorem walkChildren_copy_nil (a : LinearRecSpec) (m : ℕ) (r : Fin (a.totalLambda - 1))
    {p : List ℕ} (hp : IsPath (finiteTree a m) p) :
    walkChildren a (.copy m r [] (isPath_nil _)) p = some (.copy m r p hp) := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton q idx ih =>
    obtain ⟨hq, hidx⟩ := lt_children_length_of_isPath_append_singleton hp
    rw [walkChildren_append, ih hq]
    change ((copy m r q hq).children)[idx]? >>= (fun u ↦ some u) = some (copy m r (q ++ [idx]) hp)
    simp only [children, List.getElem?_ofFn, hidx, ↓reduceDIte]; rfl
/-- From `special a w.digits.length`, `walkChildren` follows `w.digits` to `digitsToLeaf`. -/
theorem walkChildren_special_digits (a : LinearRecSpec) (w : AZeckWord a) :
    walkChildren a (special a w.digits.length) w.digits = some (digitsToLeaf a w) := by
  conv_lhs => arg 2; rw [(Nat.sub_add_cancel w.isAZeck.length_pos).symm, special_succ]
  conv_lhs => arg 3; rw [← digits_eq_headCopyFin_cons_tail w]
  have hc : ((supernode (w.digits.length - 1) : SkeletonNode a).children)[(headCopyFin w).1 + 1]? =
      some (.copy (w.digits.length - 1) (headCopyFin w) [] (isPath_nil _)) := by
    simp only [children, List.getElem?_cons_succ, List.getElem?_ofFn, (headCopyFin w).2,
      ↓reduceDIte]
  rw [walkChildren_cons, hc]
  exact walkChildren_copy_nil a (w.digits.length - 1) (headCopyFin w) (isPath_tail_of_aZeckWord w)
@[simp] theorem digitsToLeaf?_digits (a : LinearRecSpec) (w : AZeckWord a) :
    digitsToLeaf? a w.digits = some (digitsToLeaf a w) := walkChildren_special_digits a w
/-- Diagram check for `contree_diagram.tex`: `[1, 1]` and `[1, 0, 1, 0]`. -/
theorem digitsToLeaf?_conolly_fig_checks :
    (digitsToLeaf? LinearRecSpec.conolly [1, 1]).isSome = true ∧
      (digitsToLeaf? LinearRecSpec.conolly [1, 0, 1, 0]).isSome = true := by
  rw [digitsToLeaf?_digits LinearRecSpec.conolly ⟨[1, 1], by decide⟩,
    digitsToLeaf?_digits LinearRecSpec.conolly ⟨[1, 0, 1, 0], by decide⟩]; exact ⟨rfl, rfl⟩
@[simp] theorem isLeaf_digitsToLeaf (a : LinearRecSpec) (w : AZeckWord a) :
    (digitsToLeaf a w).isLeaf := by simp [digitsToLeaf]
@[simp] theorem digitsToLeaf_ne_leaf0 (a : LinearRecSpec) (w : AZeckWord a) :
    digitsToLeaf a w ≠ .leaf0 := by simp [digitsToLeaf]
@[simp] theorem not_isSupernode_digitsToLeaf (a : LinearRecSpec) (w : AZeckWord a) :
    ¬ (digitsToLeaf a w).isSupernode := by simp [digitsToLeaf]
@[simp] theorem subskeletonIndex_digitsToLeaf (a : LinearRecSpec) (w : AZeckWord a) :
    (digitsToLeaf a w).subskeletonIndex = w.digits.length := Nat.sub_add_cancel w.isAZeck.length_pos
private def walkDepth {a : LinearRecSpec} : SkeletonNode a → ℕ
  | .leaf0 | .supernode _ => 0
  | .copy _ _ p _ => p.length + 1
/-- Computable bottom-up Leaves-to-Digits walk. -/
def leafToDigitsWalk (a : LinearRecSpec) (v : SkeletonNode a) : List ℕ :=
  if v.isSupernode ∨ v = .leaf0 then [] else leafToDigitsWalk a (parent a v) ++ [v.nodeType]
termination_by walkDepth v
decreasing_by
  cases v with | copy _ _ p _ => cases p <;> simp [parent, walkDepth] | _ => simp_all
@[simp] theorem leafToDigitsWalk_leaf0 (a : LinearRecSpec) :
    leafToDigitsWalk a .leaf0 = [] := by rw [leafToDigitsWalk]; simp
/-- `leafToDigitsWalk` stops immediately with `[]` at any supernode. -/
theorem leafToDigitsWalk_of_isSupernode (a : LinearRecSpec) {v : SkeletonNode a}
    (hv : v.isSupernode) : leafToDigitsWalk a v = [] := by rw [leafToDigitsWalk]; simp [hv]
/-- Bottom-up step of `leafToDigitsWalk` when `¬ v.isSupernode` and `v ≠ .leaf0`. -/
theorem leafToDigitsWalk_step (a : LinearRecSpec) {v : SkeletonNode a}
    (hs : ¬ v.isSupernode) (hne : v ≠ .leaf0) :
    leafToDigitsWalk a v = leafToDigitsWalk a (parent a v) ++ [v.nodeType] := by
  rw [leafToDigitsWalk]; simp [hs, hne]
private theorem leafToDigitsWalk_copy (a : LinearRecSpec) (m : ℕ) (r : Fin (a.totalLambda - 1))
    (p : List ℕ) (hp : IsPath (finiteTree a m) p) :
    leafToDigitsWalk a (.copy m r p hp) = (r.1 + 1) :: p := by
  induction p using List.reverseRecOn with
  | nil => rw [leafToDigitsWalk_step a (by simp) (by simp), parent_copy_nil, nodeType_copy_nil,
      leafToDigitsWalk_of_isSupernode a (isSupernode_supernode m |>.mpr trivial), List.nil_append]
  | append_singleton q idx ih => rw [leafToDigitsWalk_step a (by simp) (by simp),
      parent_copy_append, nodeType_copy_append, ih (isPath_prefix hp), List.cons_append]
/-- `leafToDigitsWalk` is left-inverse to `digitsToLeaf`. -/
@[simp] theorem leafToDigitsWalk_digitsToLeaf (a : LinearRecSpec) (w : AZeckWord a) :
    leafToDigitsWalk a (digitsToLeaf a w) = w.digits := by
  rw [digitsToLeaf, leafToDigitsWalk_copy, digits_eq_headCopyFin_cons_tail]
/-- Injectivity of `digitsToLeaf a`. -/
theorem digitsToLeaf_injective (a : LinearRecSpec) : Function.Injective (digitsToLeaf a) :=
  fun w₁ w₂ h ↦ AZeckWord.ext (by
    rw [← leafToDigitsWalk_digitsToLeaf a w₁, h, leafToDigitsWalk_digitsToLeaf])
/-- For any non-leftmost leaf `v`, `leafToDigitsWalk a v` is `a`-valid. -/
theorem isAZeckWord_leafToDigitsWalk {a : LinearRecSpec} {v : SkeletonNode a}
    (hv : v.isLeaf) (hne : v ≠ .leaf0) : IsAZeckWord a (leafToDigitsWalk a v) := by
  cases v with
  | copy m r p hp => exact (leafToDigitsWalk_copy a m r p hp) ▸
      (isPath_finiteTree_iff_isAZeckWord a m r ((isLeaf_copy m r p hp).mp hv).le).mp hp
  | _ => simp at hv hne
/-- For any non-leftmost leaf `v`, `(leafToDigitsWalk a v).length = v.subskeletonIndex`. -/
theorem length_leafToDigitsWalk {a : LinearRecSpec} {v : SkeletonNode a}
    (hv : v.isLeaf) (hne : v ≠ .leaf0) : (leafToDigitsWalk a v).length = v.subskeletonIndex := by
  cases v with
  | copy m r p hp => rw [leafToDigitsWalk_copy, List.length_cons, subskeletonIndex_copy,
      (isLeaf_copy m r p hp).mp hv]
  | _ => simp at hv hne
/-- `digitsToLeaf` is right-inverse to `leafToDigitsWalk` on non-leftmost leaves. -/
theorem digitsToLeaf_leafToDigitsWalk {a : LinearRecSpec} {v : SkeletonNode a}
    (hv : v.isLeaf) (hne : v ≠ .leaf0) :
    digitsToLeaf a ⟨leafToDigitsWalk a v, isAZeckWord_leafToDigitsWalk hv hne⟩ = v := by
  cases v with
  | copy m r p hp =>
    exact copy_eq_of_parts (by simp [leafToDigitsWalk_copy, (isLeaf_copy m r p hp).mp hv])
      (by simp [headCopyFin, leafToDigitsWalk_copy]) (by simp [leafToDigitsWalk_copy])
  | _ => simp at hv hne
/-- **Proposition  (subtree bijection):** `a`-valid words of length `≤ t`
biject with non-leftmost leaves below `special a t`. -/
def zeckLeafSubtreeEquiv (a : LinearRecSpec) (t : ℕ) :
    { w : AZeckWord a // w.digits.length ≤ t } ≃
      { v : SkeletonNode a // v ≠ .leaf0 ∧ IsAncestor a (special a t) v ∧ v.isLeaf } where
  toFun w := ⟨digitsToLeaf a w.1, digitsToLeaf_ne_leaf0 a w.1,
    (isAncestor_special_iff_subskeletonIndex_le a t _).mpr
      ((subskeletonIndex_digitsToLeaf a w.1).trans_le w.2), isLeaf_digitsToLeaf a w.1⟩
  invFun v := ⟨⟨leafToDigitsWalk a v.1, isAZeckWord_leafToDigitsWalk v.2.2.2 v.2.1⟩,
    (length_leafToDigitsWalk v.2.2.2 v.2.1).trans_le
      ((isAncestor_special_iff_subskeletonIndex_le a t v.1).mp v.2.2.1)⟩
  left_inv w := Subtype.ext (AZeckWord.ext (leafToDigitsWalk_digitsToLeaf a w.1))
  right_inv v := Subtype.ext (digitsToLeaf_leafToDigitsWalk v.2.2.2 v.2.1)
/-- **Proposition  (`t`-th supernode form):** `a`-valid words of length `≤ t`
biject with non-leftmost leaves below `.supernode (t - 1)` for `1 ≤ t`. -/
def zeckLeafSupernodeEquiv (a : LinearRecSpec) {t : ℕ} (ht : 1 ≤ t) :
    { w : AZeckWord a // w.digits.length ≤ t } ≃
      { v : SkeletonNode a // v ≠ .leaf0 ∧ IsAncestor a (.supernode (t - 1)) v ∧ v.isLeaf } :=
  (zeckLeafSubtreeEquiv a t).trans (Equiv.subtypeEquivRight fun _ ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0); rfl)
end Traversals

section OrderAndSubtreeCount
private theorem compareList_eq_lt_iff_lex :
    ∀ p q : List ℕ, compareList p q = .lt ↔ List.Lex (· < ·) p q
  | [], [] | [], _ :: _ | _ :: _, [] => by simp
  | x :: xs, y :: ys => by
    rw [compareList_cons_cons]
    rcases lt_trichotomy x y with h | rfl | h
    · simp only [Nat.compare_eq_lt.mpr h, true_iff]; exact List.Lex.rel h
    · simp only [Nat.compare_eq_eq.mpr rfl, compareList_eq_lt_iff_lex xs ys]
      exact ⟨List.Lex.cons, fun hlex ↦ by cases hlex with
        | rel hlt => exact absurd hlt (lt_irrefl x) | cons hr => exact hr⟩
    · simp only [Nat.compare_eq_gt.mpr h, reduceCtorEq, false_iff]
      intro hlex; cases hlex with | rel hlt => exact lt_asymm h hlt | cons _ => exact lt_irrefl x h
/-- `digitsToLeaf` strictly preserves and reflects order ( part 2). -/
theorem digitsToLeaf_lt_iff (a : LinearRecSpec) (w₁ w₂ : AZeckWord a) :
    digitsToLeaf a w₁ < digitsToLeaf a w₂ ↔ w₁ < w₂ := by
  rw [AZeckWord.lt_iff]
  rcases lt_trichotomy w₁.digits.length w₂.digits.length with hlen | hlen | hlen
  · exact iff_of_true (lt_of_subskeletonIndex_lt (by simpa using hlen)) (Or.inl hlen)
  · have hcopy : digitsToLeaf a w₂ = copy (w₁.digits.length - 1) (headCopyFin w₂) w₂.digits.tail
        (congrArg (· - 1) hlen ▸ isPath_tail_of_aZeckWord w₂) :=
      copy_eq_of_parts (congrArg (· - 1) hlen.symm) rfl rfl
    rw [hcopy, digitsToLeaf, lt_copy_iff_of_eq]
    simp only [hlen, lt_irrefl, false_or, true_and]
    rw [← digits_eq_headCopyFin_cons_tail w₁, ← digits_eq_headCopyFin_cons_tail w₂]
    rcases lt_trichotomy (headCopyFin w₁).1 (headCopyFin w₂).1 with hr | hr | hr
    · simp only [hr, true_or, true_iff]; exact List.Lex.rel (Nat.succ_lt_succ hr)
    · simp only [lt_irrefl, Fin.ext hr, true_and, false_or, compareList_eq_lt_iff_lex]
      exact ⟨List.Lex.cons, fun hlex ↦ by cases hlex with
        | rel hlt => exact absurd hlt (lt_irrefl _) | cons hrest => exact hrest⟩
    · have hne : headCopyFin w₁ ≠ headCopyFin w₂ := fun heq ↦ hr.ne' (congrArg Fin.val heq)
      simp only [Nat.not_lt_of_gt hr, hne, false_and, or_false, false_iff]
      generalize (headCopyFin w₁).1 = c₁, (headCopyFin w₂).1 = c₂ at hr ⊢
      intro hlex; cases hlex with | rel hlt => omega | cons _ => omega
  · exact iff_of_false (lt_asymm (lt_of_subskeletonIndex_lt (by simpa using hlen)))
      (by rintro (h | ⟨heq, _⟩) <;> omega)
/-- Non-strict order preservation and reflection for `digitsToLeaf`. -/
theorem digitsToLeaf_le_iff (a : LinearRecSpec) (w₁ w₂ : AZeckWord a) :
    digitsToLeaf a w₁ ≤ digitsToLeaf a w₂ ↔ w₁ ≤ w₂ :=
  not_lt.symm.trans ((digitsToLeaf_lt_iff a w₂ w₁).not.trans not_lt)
/-- Global order isomorphism between `AZeckWord a` and non-leftmost leaves of `T[a]`. -/
def zeckLeafOrderIso (a : LinearRecSpec) :
    AZeckWord a ≃o { v : SkeletonNode a // v ≠ .leaf0 ∧ v.isLeaf } where
  toFun w := ⟨digitsToLeaf a w, digitsToLeaf_ne_leaf0 a w, isLeaf_digitsToLeaf a w⟩
  invFun v := ⟨leafToDigitsWalk a v.1, isAZeckWord_leafToDigitsWalk v.2.2 v.2.1⟩
  left_inv w := AZeckWord.ext (leafToDigitsWalk_digitsToLeaf a w)
  right_inv v := Subtype.ext (digitsToLeaf_leafToDigitsWalk v.2.2 v.2.1)
  map_rel_iff' := digitsToLeaf_le_iff a _ _
/-- `0`-indexed leaf enumeration (`nthSkeletonLeaf a N` is the `(N + 1)`-st leaf from the left). -/
def nthSkeletonLeaf (a : LinearRecSpec) : ℕ → SkeletonNode a
  | 0 => .leaf0
  | N + 1 => digitsToLeaf a (aZeckRep a (N + 1))
@[simp] theorem nthSkeletonLeaf_zero (a : LinearRecSpec) : nthSkeletonLeaf a 0 = .leaf0 := by rfl
@[simp] theorem nthSkeletonLeaf_succ (a : LinearRecSpec) (N : ℕ) :
    nthSkeletonLeaf a (N + 1) = digitsToLeaf a (aZeckRep a (N + 1)) := by rfl
@[simp] theorem isLeaf_nthSkeletonLeaf (a : LinearRecSpec) (k : ℕ) :
    (nthSkeletonLeaf a k).isLeaf := by cases k <;> simp
@[simp] theorem not_isSupernode_nthSkeletonLeaf (a : LinearRecSpec) (k : ℕ) :
    ¬ (nthSkeletonLeaf a k).isSupernode := by cases k <;> simp
/-- For `1 ≤ N`, `nthSkeletonLeaf a N = digitsToLeaf a (aZeckRep a N)`. -/
theorem nthSkeletonLeaf_of_pos (a : LinearRecSpec) {N : ℕ} (hN : 1 ≤ N) :
    nthSkeletonLeaf a N = digitsToLeaf a (aZeckRep a N) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0); rfl
/-- `nthSkeletonLeaf a` is strictly increasing in pre-order on `SkeletonNode a`. -/
theorem nthSkeletonLeaf_strictMono (a : LinearRecSpec) : StrictMono (nthSkeletonLeaf a) := by
  intro i j hij; obtain ⟨m₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  cases i with
  | zero => exact lt_of_le_of_ne (leaf0_le _) (digitsToLeaf_ne_leaf0 a _).symm
  | succ m₁ => simpa [digitsToLeaf_lt_iff, aZeckRep_lt_iff m₁.succ_pos m₂.succ_pos] using hij
private theorem exists_nthSkeletonLeaf_of_isLeaf {a : LinearRecSpec} {v : SkeletonNode a}
    (hv : v.isLeaf) : ∃ k : ℕ, nthSkeletonLeaf a k = v := by
  by_cases h0 : v = .leaf0
  · exact ⟨0, h0.symm⟩
  · let w : AZeckWord a := ⟨leafToDigitsWalk a v, isAZeckWord_leafToDigitsWalk hv h0⟩
    have hrep : aZeckRep a (aZeckRank a w + 1) = w := aZeckRep_eq_iff.mpr rfl
    exact ⟨aZeckRank a w + 1,
      by rw [nthSkeletonLeaf_succ, hrep, digitsToLeaf_leafToDigitsWalk hv h0]⟩
/-- Exactly `k` leaves strictly precede `nthSkeletonLeaf a k` in pre-order. -/
@[simp] theorem card_leavesLt_nthSkeletonLeaf (a : LinearRecSpec) (k : ℕ) :
    ((nthSkeletonLeaf a k).leavesLt a).card = k := by
  have himg : (nthSkeletonLeaf a k).leavesLt a = (Finset.range k).image (nthSkeletonLeaf a) := by
    ext u; simp only [mem_leavesLt, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨hlt, hul⟩ ↦ ?_, fun ⟨j, hj, hju⟩ ↦ hju ▸ ⟨nthSkeletonLeaf_strictMono a hj,
      isLeaf_nthSkeletonLeaf a j⟩⟩
    obtain ⟨j, rfl⟩ := exists_nthSkeletonLeaf_of_isLeaf hul
    exact ⟨j, (nthSkeletonLeaf_strictMono a).lt_iff_lt.mp hlt, rfl⟩
  rw [himg, Finset.card_image_of_injective _ (nthSkeletonLeaf_strictMono a).injective,
    Finset.card_range]
/-- Every leaf `v` equals `nthSkeletonLeaf a (v.leavesLt a).card`. -/
theorem eq_nthSkeletonLeaf_card_leavesLt {a : LinearRecSpec} {v : SkeletonNode a}
    (hv : v.isLeaf) : nthSkeletonLeaf a (v.leavesLt a).card = v := by
  obtain ⟨k, rfl⟩ := exists_nthSkeletonLeaf_of_isLeaf hv; rw [card_leavesLt_nthSkeletonLeaf]
/-- For any leaf `v` and `1 ≤ N`, `(v.leavesLt a).card = N ↔ v = digitsToLeaf a (aZeckRep a N)`. -/
theorem card_leavesLt_eq_iff_eq_digitsToLeaf {a : LinearRecSpec} {v : SkeletonNode a}
    (hv : v.isLeaf) {N : ℕ} (hN : 1 ≤ N) :
    (v.leavesLt a).card = N ↔ v = digitsToLeaf a (aZeckRep a N) := by
  rw [← nthSkeletonLeaf_of_pos a hN]
  exact ⟨fun hc ↦ hc ▸ (eq_nthSkeletonLeaf_card_leavesLt hv).symm,
    fun h ↦ h ▸ card_leavesLt_nthSkeletonLeaf a N⟩
/-- **Proposition  (`(N + 1)`-st leaf characterization):** for `v.isLeaf` and
`1 ≤ N`, `(v.leavesLt a).card = N ↔ v ≠ .leaf0 ∧ leafToDigitsWalk a v = (aZeckRep a N).digits`. -/
theorem card_leavesLt_eq_iff {a : LinearRecSpec} {v : SkeletonNode a}
    (hv : v.isLeaf) {N : ℕ} (hN : 1 ≤ N) :
    (v.leavesLt a).card = N ↔ v ≠ .leaf0 ∧ leafToDigitsWalk a v = (aZeckRep a N).digits := by
  rw [card_leavesLt_eq_iff_eq_digitsToLeaf hv hN]
  refine ⟨fun h ↦ h ▸ ⟨digitsToLeaf_ne_leaf0 a _, leafToDigitsWalk_digitsToLeaf a _⟩,
    fun ⟨hne, hwalk⟩ ↦ ?_⟩
  rw [← (AZeckWord.ext hwalk :
    (⟨leafToDigitsWalk a v, isAZeckWord_leafToDigitsWalk hv hne⟩ : AZeckWord a) = aZeckRep a N),
    digitsToLeaf_leafToDigitsWalk hv hne]
/-- **Corollary  (`special a t` form):** `a_t` leaves lie below `special a t`. -/
theorem ncard_leaves_below_special (a : LinearRecSpec) (t : ℕ) :
    Set.ncard { v : SkeletonNode a | IsAncestor a (special a t) v ∧ v.isLeaf } = a.seq t := by
  let emb : AZeckWord a ↪ SkeletonNode a := ⟨digitsToLeaf a, digitsToLeaf_injective a⟩
  rw [show ({ v : SkeletonNode a | IsAncestor a (special a t) v ∧ v.isLeaf } : Set _) =
      ↑(insert .leaf0 ((wordFinsetLe a t).map emb)) by
    ext v; simp only [Set.mem_ofPred_eq, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
      Finset.mem_map, mem_wordFinsetLe, emb, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨hanc, hleaf⟩ ↦ ?_, ?_⟩
    · by_cases h0 : v = .leaf0
      · exact Or.inl h0
      · exact Or.inr ⟨⟨leafToDigitsWalk a v, isAZeckWord_leafToDigitsWalk hleaf h0⟩,
          (length_leafToDigitsWalk hleaf h0).trans_le
            ((isAncestor_special_iff_subskeletonIndex_le a t v).mp hanc),
          digitsToLeaf_leafToDigitsWalk hleaf h0⟩
    · rintro (rfl | ⟨w, hw, rfl⟩)
      · exact ⟨(isAncestor_special_iff_subskeletonIndex_le a t .leaf0).mpr t.zero_le, trivial⟩
      · exact ⟨(isAncestor_special_iff_subskeletonIndex_le a t _).mpr
          ((subskeletonIndex_digitsToLeaf a w).trans_le hw), isLeaf_digitsToLeaf a w⟩,
    Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [emb]), Finset.card_map,
    card_wordFinsetLe]
  have := a.one_le_seq t; omega
/-- **Corollary  (`t`-th supernode form):** `a_t` leaves lie below
`.supernode (t - 1)` for `1 ≤ t`. -/
theorem ncard_leaves_below_supernode (a : LinearRecSpec) {t : ℕ} (ht : 1 ≤ t) :
    Set.ncard { v : SkeletonNode a | IsAncestor a (.supernode (t - 1)) v ∧ v.isLeaf } = a.seq t :=
  Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) |>.elim fun m hm ↦
    hm ▸ ncard_leaves_below_special a (m + 1)
end OrderAndSubtreeCount

section Frequencies
private theorem add_one_le_seq_nat (a : LinearRecSpec) (i : ℕ) : i + 1 ≤ a.seq i := by
  induction i with
  | zero => rw [Nat.cast_zero, a.seq_le_zero le_rfl]
  | succ i ih =>
    have hlt : a.seq (i : ℕ) < a.seq (i + 1 : ℕ) := a.seq_strictMono_nat (Nat.lt_succ_self i); omega
/-- Equivalence between integer and natural-number membership in the sequence `(a_i)`. -/
theorem exists_seq_int_iff_nat (a : LinearRecSpec) (N : ℕ) :
    (∃ i : ℤ, N = a.seq i) ↔ ∃ i : ℕ, N = a.seq i := by
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨i, hi⟩⟩
  by_cases h0 : i ≤ 0
  · exact ⟨0, by rw [hi, a.seq_le_zero h0, Nat.cast_zero, a.seq_le_zero le_rfl]⟩
  · exact ⟨i.natAbs, hi.trans (by congr 1; omega)⟩
/-- Computable decidability of membership in `(a_i)_{i : ℕ}`. -/
instance instDecidableExistsSeqNat (a : LinearRecSpec) (N : ℕ) :
    Decidable (∃ i : ℕ, N = a.seq i) :=
  decidable_of_iff (∃ i ∈ Finset.range (N + 1), N = a.seq i)
    ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦
      ⟨i, Finset.mem_range.mpr (by have := add_one_le_seq_nat a i; omega), hi⟩⟩
/-- Computable decidability of membership in `(a_i)_{i : ℤ}`. -/
instance instDecidableExistsSeqInt (a : LinearRecSpec) (N : ℕ) :
    Decidable (∃ i : ℤ, N = a.seq i) :=
  decidable_of_iff (∃ i : ℕ, N = a.seq i) (exists_seq_int_iff_nat a N).symm
/-- For `1 ≤ N`, `firstLeafLabel a s N` equals `(nthSkeletonLeaf a (N - 1)).cumWeight a s`. -/
theorem firstLeafLabel_eq_cumWeight_nthSkeletonLeaf (a : LinearRecSpec) (s : ℕ) {N : ℕ}
    (hN : 1 ≤ N) : firstLeafLabel a s N = (nthSkeletonLeaf a (N - 1)).cumWeight a s := by
  set v := nthSkeletonLeaf a (N - 1); rw [firstLeafLabel_eq_iff]; refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [leafCount_eq_ncard, show ({ u : SkeletonNode a |
        u.isLeaf ∧ u.cumWeight a s ≤ v.cumWeight a s } : Set _) = ↑(insert v (v.leavesLt a)) by
      ext u; simp only [Set.mem_ofPred_eq, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
        mem_leavesLt]
      refine ⟨fun ⟨hul, hcw⟩ ↦ (eq_or_lt_of_le (by
          by_contra hgt; have hns : ¬ u.isSupernode := by cases u <;> simp at hul ⊢
          exact not_lt_of_ge hcw (cumWeight_lt_of_lt_of_not_isSupernode a s (lt_of_not_ge hgt)
            hns))).elim Or.inl (fun hlt ↦ Or.inr ⟨hlt, hul⟩),
        fun h ↦ h.elim (fun hu ↦ hu.symm ▸ ⟨isLeaf_nthSkeletonLeaf a (N - 1), le_rfl⟩)
          (fun ⟨hlt, hul⟩ ↦ ⟨hul, cumWeight_mono a s hlt.le⟩)⟩,
      Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp), card_leavesLt_nthSkeletonLeaf]
    omega
  · have hsub : { u : SkeletonNode a | u.isLeaf ∧ u.cumWeight a s ≤ m } ⊆ ↑(v.leavesLt a) :=
      fun u ⟨hul, huc⟩ ↦ Finset.mem_coe.mpr ((mem_leavesLt u v).mpr
        ⟨by by_contra hge; have := cumWeight_mono a s (le_of_not_gt hge); omega, hul⟩)
    have hcard := Set.ncard_le_ncard hsub (v.leavesLt a).finite_toSet
    rw [← leafCount_eq_ncard, Set.ncard_coe_finset, card_leavesLt_nthSkeletonLeaf] at hcard; omega
/-- For `1 ≤ N`, `{n ≥ 1 | L_{T,s}(n) = N} = [firstLeafLabel a s N, firstLeafLabel a s (N + 1))`. -/
theorem fiber_leafCount_eq_Ico (a : LinearRecSpec) (s : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    { n : ℕ | 1 ≤ n ∧ leafCount a s n = N } =
      Set.Ico (firstLeafLabel a s N) (firstLeafLabel a s (N + 1)) := by
  ext n; simp only [Set.mem_ofPred_eq, Set.mem_Ico, firstLeafLabel_le_iff, lt_firstLeafLabel_iff]
  refine ⟨fun ⟨_, h⟩ ↦ by omega, fun ⟨hle, hlt⟩ ↦ ?_⟩
  have := one_le_firstLeafLabel a s hN; have := (firstLeafLabel_le_iff a s N n).mpr hle; omega
private theorem not_lex_replicate_zero :
    ∀ l : List ℕ, ¬ List.Lex (· < ·) l (List.replicate l.length 0)
  | [], h => by cases h
  | x :: xs, h => by
    rw [List.length_cons, List.replicate_succ] at h
    cases h with
    | rel hx => exact x.not_lt_zero hx
    | cons hxs => exact not_lex_replicate_zero xs hxs
private theorem not_lex_append_replicate_zero {p q : List ℕ} (h : List.Lex (· < ·) p q) :
    ¬ List.Lex (· < ·) q (p ++ List.replicate (q.length - p.length) 0) := by
  induction h with
  | nil => exact not_lex_replicate_zero (_ :: _)
  | rel hxy =>
    intro hq; cases hq with
    | rel hyx => exact lt_asymm hxy hyx
    | cons _ => exact hxy.ne rfl
  | cons _ ih =>
    intro hq; simp only [List.length_cons, Nat.succ_sub_succ_eq_sub, List.cons_append] at hq
    cases hq with | rel hxx => exact lt_irrefl _ hxx | cons hqs => exact ih hqs
private theorem compareList_prefix_lt :
    ∀ (p : List ℕ) {q : List ℕ}, q ≠ [] → compareList p (p ++ q) = .lt
  | [], q, hq => by obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hq; rfl
  | x :: xs, q, hq => by
    rw [List.cons_append, compareList_cons_cons, Nat.compare_eq_eq.mpr rfl]
    exact compareList_prefix_lt xs hq
private theorem isPath_take {α : Type*} :
    ∀ {t : OrderedTree α} {p : List ℕ}, IsPath t p → ∀ j : ℕ, IsPath t (p.take j)
  | _, [], _, _ => by simp [isPath_nil]
  | .node _ _, _ :: _, _, 0 => isPath_nil _
  | .node l cs, i :: p, hp, j + 1 =>
    let ⟨hi, hp'⟩ := (isPath_cons_iff l cs i p).mp hp
    (isPath_cons_iff l cs i (p.take j)).mpr ⟨hi, isPath_take hp' j⟩
private theorem isPath_append_replicate_zero {a : LinearRecSpec} {m : ℕ} {p : List ℕ}
    (hp : IsPath (finiteTree a m) p) {d : ℕ} (hd : p.length + d ≤ m) :
    IsPath (finiteTree a m) (p ++ List.replicate d 0) := by
  let r₀ : Fin (a.totalLambda - 1) := ⟨0, Nat.sub_pos_of_lt a.two_le_totalLambda⟩
  exact (isPath_finiteTree_iff_isAZeckWord a m r₀ (by simp; omega)).mpr
    (by simpa only [List.cons_append] using
      ((isPath_finiteTree_iff_isAZeckWord a m r₀ (by omega)).mp hp).append_replicate_zero d)
private def firstLeaf (a : LinearRecSpec) : SkeletonNode a → SkeletonNode a
  | .leaf0 => .leaf0
  | .supernode m => nthSkeletonLeaf a (a.seq m)
  | .copy m r p hp => .copy m r (p ++ List.replicate (m - p.length) 0)
      (isPath_append_replicate_zero hp
        (by have := length_le_height_of_isPath hp; simp at this; omega))
private theorem isLeaf_firstLeaf (a : LinearRecSpec) (x : SkeletonNode a) :
    (firstLeaf a x).isLeaf := by
  cases x with
  | copy m r p hp =>
    have hlen : p.length ≤ m := by simpa using length_le_height_of_isPath hp
    simp [firstLeaf, Nat.add_sub_of_le hlen]
  | _ => simp [firstLeaf]
private theorem le_firstLeaf (a : LinearRecSpec) (x : SkeletonNode a) : x ≤ firstLeaf a x := by
  cases x with
  | leaf0 => exact le_rfl
  | supernode m =>
    exact special_le_of_subskeletonIndex_ge (i := m + 1)
      (by simp [firstLeaf, nthSkeletonLeaf_of_pos a (a.one_le_seq m)])
  | copy m r p hp =>
    have hlen : p.length ≤ m := by simpa using length_le_height_of_isPath hp
    rcases eq_or_lt_of_le hlen with heq | hlt
    · exact (copy_eq_of_parts rfl rfl (by simp [heq] : p = p ++ List.replicate (m - p.length) 0)).le
    · exact (lt_copy_iff_of_eq.mpr (Or.inr ⟨rfl, compareList_prefix_lt p (by simp; omega)⟩)).le
private theorem firstLeaf_le_of_le_of_isLeaf {a : LinearRecSpec} {x w : SkeletonNode a}
    (hle : x ≤ w) (hw : w.isLeaf) : firstLeaf a x ≤ w := by
  cases x with
  | leaf0 => exact leaf0_le w
  | supernode m =>
    have hidx : m + 1 ≤ w.subskeletonIndex := subskeletonIndex_le_of_le hle
    have hne : w ≠ .leaf0 := by rintro rfl; simp at hidx
    let uw : AZeckWord a := ⟨leafToDigitsWalk a w, isAZeckWord_leafToDigitsWalk hw hne⟩
    have hlen : m + 1 ≤ uw.digits.length := (length_leafToDigitsWalk hw hne).symm ▸ hidx
    rw [firstLeaf, nthSkeletonLeaf_of_pos a (a.one_le_seq m),
      ← digitsToLeaf_leafToDigitsWalk hw hne, digitsToLeaf_le_iff]
    by_contra hgt
    rcases (AZeckWord.lt_iff uw (aZeckRep a (a.seq m))).mp (lt_of_not_ge hgt) with hlt | ⟨heq, hl⟩
    · simp only [digits_aZeckRep_seq, List.singleton_append, List.length_cons,
        List.length_replicate] at hlt; omega
    · obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil uw.isAZeck.ne_nil
      have hc0 : 0 < c := by simpa [hcs] using uw.isAZeck.head_pos
      simp only [digits_aZeckRep_seq, List.singleton_append, hcs, List.length_cons,
        List.length_replicate, Nat.add_right_cancel_iff] at heq hl
      cases hl with | rel hc1 => omega | cons hr => exact not_lex_replicate_zero cs (heq ▸ hr)
  | copy m r p hp =>
    rcases lt_or_eq_of_le (subskeletonIndex_le_of_le hle) with hlt_idx | heq_idx
    · exact (lt_of_subskeletonIndex_lt (by simpa [firstLeaf] using hlt_idx)).le
    · cases w with
      | copy m' r' q hq =>
        cases Nat.succ.inj heq_idx
        have hq_len : q.length = m := (isLeaf_copy m r' q hq).mp hw
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [← heq]; have hp_len : p.length = m := (isLeaf_copy m r p hp).mp (heq ▸ hw)
          exact (copy_eq_of_parts rfl rfl (by simp [hp_len])).le
        · rcases lt_copy_iff_of_eq.mp hlt with hr | ⟨rfl, hcmp⟩
          · exact (lt_copy_iff_of_eq.mpr (Or.inl hr)).le
          · by_contra hgt
            have hlt' := (lt_copy_iff_of_eq.mp (lt_of_not_ge hgt)).resolve_left (lt_irrefl r)
            exact not_lex_append_replicate_zero ((compareList_eq_lt_iff_lex p q).mp hcmp)
              (hq_len.symm ▸ (compareList_eq_lt_iff_lex _ _).mp hlt'.2)
      | _ => simp at heq_idx hw
private theorem isLeaf_lt_nthSkeletonLeaf_iff {a : LinearRecSpec} {w : SkeletonNode a}
    (hw : w.isLeaf) {N : ℕ} (hN : 1 ≤ N) :
    w < nthSkeletonLeaf a N ↔ w ≤ nthSkeletonLeaf a (N - 1) := by
  obtain ⟨k, rfl⟩ := exists_nthSkeletonLeaf_of_isLeaf hw
  rw [(nthSkeletonLeaf_strictMono a).lt_iff_lt, (nthSkeletonLeaf_strictMono a).le_iff_le]; omega
private def openLeafInterval (a : LinearRecSpec) (N : ℕ) : Finset (SkeletonNode a) :=
  ((nthSkeletonLeaf a N).nodesLt a).filter (nthSkeletonLeaf a (N - 1) < ·)
private theorem mem_openLeafInterval_iff {a : LinearRecSpec} {N : ℕ} (hN : 1 ≤ N)
    (u : SkeletonNode a) :
    u ∈ openLeafInterval a N ↔ ¬ u.isLeaf ∧ firstLeaf a u = nthSkeletonLeaf a N := by
  simp only [openLeafInterval, Finset.mem_filter, mem_nodesLt]
  refine ⟨fun ⟨hu_lt, hu_gt⟩ ↦ ?_, fun ⟨hnl, hfl⟩ ↦ ?_⟩
  · refine ⟨fun hul ↦ not_le_of_gt hu_gt ((isLeaf_lt_nthSkeletonLeaf_iff hul hN).mp hu_lt),
      le_antisymm (firstLeaf_le_of_le_of_isLeaf hu_lt.le (isLeaf_nthSkeletonLeaf a N)) ?_⟩
    by_contra hlt; exact not_le_of_gt hu_gt ((le_firstLeaf a u).trans
      ((isLeaf_lt_nthSkeletonLeaf_iff (isLeaf_firstLeaf a u) hN).mp (lt_of_not_ge hlt)))
  · refine ⟨lt_of_le_of_ne (hfl ▸ le_firstLeaf a u)
      (fun heq ↦ hnl (heq ▸ isLeaf_nthSkeletonLeaf a N)), ?_⟩
    by_contra hle; exact not_lt_of_ge (hfl ▸ firstLeaf_le_of_le_of_isLeaf (le_of_not_gt hle)
      (isLeaf_nthSkeletonLeaf a (N - 1))) (nthSkeletonLeaf_strictMono a (by omega : N - 1 < N))
private theorem card_filter_isSupernode_openLeafInterval (a : LinearRecSpec) {N : ℕ} (hN : 1 ≤ N) :
    ((openLeafInterval a N).filter (·.isSupernode)).card =
      if ∃ i : ℤ, N = a.seq i then 1 else 0 := by
  simp only [exists_seq_int_iff_nat]
  have hmem : ∀ u : SkeletonNode a, u ∈ (openLeafInterval a N).filter (·.isSupernode) ↔
      ∃ m : ℕ, u = .supernode m ∧ N = a.seq m := fun u ↦ by
    rw [Finset.mem_filter, mem_openLeafInterval_iff hN]
    refine ⟨fun ⟨⟨_, hfl⟩, hs⟩ ↦ ?_, fun ⟨m, hu, hm⟩ ↦ ?_⟩
    · cases u with
      | supernode m => exact ⟨m, rfl, ((nthSkeletonLeaf_strictMono a).injective hfl).symm⟩
      | _ => simp at hs
    · subst hu hm; exact ⟨⟨by simp, rfl⟩, trivial⟩
  split_ifs with hex
  · obtain ⟨m, hm⟩ := hex
    rw [show (openLeafInterval a N).filter (·.isSupernode) = {.supernode m} by
      ext u; rw [hmem, Finset.mem_singleton]
      exact ⟨fun ⟨m', hu, hm'⟩ ↦ hu ▸ congrArg supernode
        (a.seq_strictMono_nat.injective (hm'.symm.trans hm)), fun hu ↦ ⟨m, hu, hm⟩⟩,
      Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu; obtain ⟨m, _, hm⟩ := (hmem u).mp hu; exact hex ⟨m, hm⟩
private theorem card_filter_not_isSupernode_openLeafInterval (a : LinearRecSpec) {N : ℕ}
    (hN : 1 ≤ N) : ((openLeafInterval a N).filter (¬ ·.isSupernode)).card =
      trailingZeros (aZeckRep a N).digits := by
  obtain ⟨w, hw⟩ : ∃ w, aZeckRep a N = w := ⟨_, rfl⟩
  set m := w.digits.length - 1; set r := headCopyFin w; set q := w.digits.tail
  set z := trailingZeros w.digits; set hq := isPath_tail_of_aZeckWord w
  have hq_len : q.length = m := by simp [q, m]
  have hz_eq : z = trailingZeros q := by
    simp only [z, q]; conv_lhs => rw [← digits_eq_headCopyFin_cons_tail w]
    exact trailingZeros_cons_ne_zero r.1.succ_ne_zero _
  have hz_le : z ≤ m := hz_eq ▸ hq_len ▸ trailingZeros_le_length q
  let emb : ℕ → SkeletonNode a := fun j ↦ .copy m r (q.take j) (isPath_take hq j)
  have heq_fin : (openLeafInterval a N).filter (¬ ·.isSupernode) =
      (Finset.Ico (m - z) m).image emb := by
    ext u; simp only [Finset.mem_filter, mem_openLeafInterval_iff hN, nthSkeletonLeaf_of_pos a hN,
      hw, Finset.mem_image, Finset.mem_Ico]
    refine ⟨fun ⟨⟨hnl, hfl⟩, hns⟩ ↦ ?_, fun ⟨j, ⟨hj1, hj2⟩, hu⟩ ↦ ?_⟩
    · cases u with
      | copy m' r' p hp =>
        have hidx := congrArg subskeletonIndex hfl
        simp only [firstLeaf, subskeletonIndex_copy, subskeletonIndex_digitsToLeaf] at hidx
        have hm' : m' = m := by omega
        subst hm'
        have hp_lt : p.length < m := lt_of_le_of_ne
          (by simpa using length_le_height_of_isPath hp) ((isLeaf_copy m r' p hp).not.mp hnl)
        have hwalk := congrArg (leafToDigitsWalk a) hfl
        rw [firstLeaf, leafToDigitsWalk_copy, leafToDigitsWalk_digitsToLeaf,
          ← digits_eq_headCopyFin_cons_tail w, List.cons.injEq, Nat.add_right_cancel_iff] at hwalk
        obtain ⟨hr', hp_app⟩ := hwalk; change p ++ List.replicate (m - p.length) 0 = q at hp_app
        have htz : m - z ≤ p.length := by
          have := congrArg trailingZeros hp_app
          rw [trailingZeros_append_replicate_zero, ← hz_eq] at this; omega
        exact ⟨p.length, ⟨htz, hp_lt⟩,
          copy_eq_of_parts rfl hr'.symm (by rw [← hp_app, List.take_left' rfl])⟩
      | _ => simp at hnl hns
    · subst hu; have hlen_tj : (q.take j).length = j := by simp [hq_len, hj2.le]
      have hd := congrArg (List.drop j) (eq_take_append_replicate_trailingZeros q)
      have htl : (q.take (q.length - trailingZeros q)).length ≤ j := by
        rw [List.length_take, hq_len, ← hz_eq, Nat.min_eq_left (Nat.sub_le m z)]; exact hj1
      rw [List.drop_append, List.drop_eq_nil_of_le htl, List.nil_append, List.drop_replicate] at hd
      have hdrop : q.drop j = List.replicate (m - j) 0 := by
        rw [hd]; congr 1; rw [List.length_take, hq_len, ← hz_eq]; omega
      refine ⟨⟨by simp [emb, hlen_tj, hj2.ne], ?_⟩, by simp [emb]⟩
      exact copy_eq_of_parts rfl rfl (by simp [hlen_tj, ← hdrop]; rfl)
  have hinj : Set.InjOn emb (Finset.Ico (m - z) m) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
    have htake : q.take j₁ = q.take j₂ := by
      simpa [emb, leafToDigitsWalk_copy] using congrArg (leafToDigitsWalk a) heq
    simpa [List.length_take, hq_len, Nat.min_eq_left hj₁.2.le, Nat.min_eq_left hj₂.2.le] using
      congrArg List.length htake
  rw [hw, heq_fin, Finset.card_image_of_injOn hinj, Nat.card_Ico]; omega
/-- Exact count of regular nodes in `[nthSkeletonLeaf a (N - 1), nthSkeletonLeaf a N)` (`1 ≤ N`). -/
theorem ncard_regular_in_leafInterval (a : LinearRecSpec) {N : ℕ} (hN : 1 ≤ N) :
    Set.ncard { u : SkeletonNode a |
      nthSkeletonLeaf a (N - 1) ≤ u ∧ u < nthSkeletonLeaf a N ∧ u.isRegular } =
      trailingZeros (aZeckRep a N).digits := by
  rw [show ({ u : SkeletonNode a |
      nthSkeletonLeaf a (N - 1) ≤ u ∧ u < nthSkeletonLeaf a N ∧ u.isRegular } : Set _) =
      ↑((openLeafInterval a N).filter (¬ ·.isSupernode)) by
    ext x; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, openLeafInterval,
      mem_nodesLt, SkeletonNode.isRegular_iff]
    exact ⟨fun ⟨h1, h2, hnl, hns⟩ ↦
        ⟨⟨h2, lt_of_le_of_ne h1 fun heq ↦ hnl (heq ▸ isLeaf_nthSkeletonLeaf a (N - 1))⟩, hns⟩,
      fun ⟨⟨h2, h1⟩, hns⟩ ↦ ⟨h1.le, h2, fun hxl ↦
        not_le_of_gt h1 ((isLeaf_lt_nthSkeletonLeaf_iff hxl hN).mp h2), hns⟩⟩,
    Set.ncard_coe_finset, card_filter_not_isSupernode_openLeafInterval a hN]
/-- Exact count of supernodes in `[nthSkeletonLeaf a (N - 1), nthSkeletonLeaf a N)` (`1 ≤ N`). -/
theorem ncard_supernode_in_leafInterval (a : LinearRecSpec) {N : ℕ} (hN : 1 ≤ N) :
    Set.ncard { u : SkeletonNode a |
      nthSkeletonLeaf a (N - 1) ≤ u ∧ u < nthSkeletonLeaf a N ∧ u.isSupernode } =
      if ∃ i : ℤ, N = a.seq i then 1 else 0 := by
  rw [show ({ u : SkeletonNode a |
      nthSkeletonLeaf a (N - 1) ≤ u ∧ u < nthSkeletonLeaf a N ∧ u.isSupernode } : Set _) =
      ↑((openLeafInterval a N).filter (·.isSupernode)) by
    ext x; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, openLeafInterval,
      mem_nodesLt]
    exact ⟨fun ⟨h1, h2, hs⟩ ↦ ⟨⟨h2, lt_of_le_of_ne h1 fun heq ↦
        not_isSupernode_nthSkeletonLeaf a (N - 1) (heq ▸ hs)⟩, hs⟩,
      fun ⟨⟨h2, h1⟩, hs⟩ ↦ ⟨h1.le, h2, hs⟩⟩,
    Set.ncard_coe_finset, card_filter_isSupernode_openLeafInterval a hN]
/-- Difference `firstLeafLabel a s (N + 1) - firstLeafLabel a s N` for `1 ≤ N`. -/
theorem firstLeafLabel_succ_sub_eq (a : LinearRecSpec) (s : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    firstLeafLabel a s (N + 1) - firstLeafLabel a s N =
      if ∃ i : ℤ, N = a.seq i then
        1 + trailingZeros (aZeckRep a N).digits + s
      else
        1 + trailingZeros (aZeckRep a N).digits := by
  rw [firstLeafLabel_eq_cumWeight_nthSkeletonLeaf a s (Nat.succ_pos N),
    firstLeafLabel_eq_cumWeight_nthSkeletonLeaf a s hN]
  change (nthSkeletonLeaf a N).cumWeight a s - (nthSkeletonLeaf a (N - 1)).cumWeight a s = _
  set u₀ := nthSkeletonLeaf a (N - 1); set v₁ := nthSkeletonLeaf a N
  have hu₀_lt : u₀ < v₁ := nthSkeletonLeaf_strictMono a (by omega)
  let I := openLeafInterval a N
  have hsdiff : v₁.nodesBelow a \ u₀.nodesBelow a = insert v₁ I := by
    ext x; simp only [Finset.mem_sdiff, mem_nodesBelow, Finset.mem_insert, I, openLeafInterval,
      Finset.mem_filter, mem_nodesLt, not_le]
    exact ⟨fun ⟨hle, hgt⟩ ↦ (eq_or_lt_of_le hle).elim Or.inl (fun hlt ↦ Or.inr ⟨hlt, hgt⟩),
      fun h ↦ h.elim (fun hx ↦ hx.symm ▸ ⟨le_rfl, hu₀_lt⟩) (fun ⟨hlt, hgt⟩ ↦ ⟨hlt.le, hgt⟩)⟩
  have hnot_mem : v₁ ∉ I := fun hv ↦
    lt_irrefl v₁ ((mem_nodesLt v₁ v₁).mp (Finset.mem_filter.mp hv).1)
  have hcw : v₁.cumWeight a s = u₀.cumWeight a s + 1 + ∑ x ∈ I, x.nodeWeight s := by
    have hsum := Finset.sum_sdiff (f := nodeWeight s) (fun x hx ↦
      (mem_nodesBelow x v₁).mpr (((mem_nodesBelow x u₀).mp hx).trans hu₀_lt.le))
    rw [hsdiff, Finset.sum_insert hnot_mem,
      nodeWeight_of_not_isSupernode s (not_isSupernode_nthSkeletonLeaf a N)] at hsum
    change (1 + ∑ x ∈ I, x.nodeWeight s) + u₀.cumWeight a s = v₁.cumWeight a s at hsum; omega
  have hwt : ∀ x ∈ I, x.nodeWeight s = if x.isSupernode then s else 1 := fun x _ ↦ by
    cases x <;> [exact nodeWeight_of_not_isSupernode s (by simp); exact nodeWeight_supernode s _;
      exact nodeWeight_of_not_isSupernode s (by simp)]
  rw [hcw, Finset.sum_congr rfl hwt, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, mul_one, card_filter_isSupernode_openLeafInterval a hN,
    card_filter_not_isSupernode_openLeafInterval a hN]
  split_ifs <;> omega
private theorem seqFreq_leafCount_eq_sub (a : LinearRecSpec) (s : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    seqFreq (leafCount a s) N = firstLeafLabel a s (N + 1) - firstLeafLabel a s N := by
  rw [seqFreq_def, fiber_leafCount_eq_Ico a s hN, ← Finset.coe_Ico, Set.ncard_coe_finset,
    Nat.card_Ico]
/-- **Proposition :** frequency of `N ≥ 1` in `(L_{T,s}(n))_{n ≥ 1}`. -/
theorem seqFreq_leafCount_eq (a : LinearRecSpec) (s : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    seqFreq (leafCount a s) N =
      if ∃ i : ℤ, N = a.seq i then
        1 + trailingZeros (aZeckRep a N).digits + s
      else
        1 + trailingZeros (aZeckRep a N).digits :=
  (seqFreq_leafCount_eq_sub a s hN).trans (firstLeafLabel_succ_sub_eq a s hN)
/-- Natural-number index form of Proposition . -/
theorem seqFreq_leafCount_eq_nat (a : LinearRecSpec) (s : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    seqFreq (leafCount a s) N =
      if ∃ i : ℕ, N = a.seq i then
        1 + trailingZeros (aZeckRep a N).digits + s
      else
        1 + trailingZeros (aZeckRep a N).digits := by
  simp only [seqFreq_leafCount_eq a s hN, exists_seq_int_iff_nat]
/-- Exact fiber interval characterization of `leafCount a s` at `N ≥ 1`. -/
theorem mem_fiber_leafCount_iff (a : LinearRecSpec) (s : ℕ) {N n : ℕ} (hN : 1 ≤ N) :
    1 ≤ n ∧ leafCount a s n = N ↔
      firstLeafLabel a s N ≤ n ∧ n < firstLeafLabel a s N + seqFreq (leafCount a s) N := by
  rw [seqFreq_leafCount_eq_sub a s hN,
    Nat.add_sub_of_le (firstLeafLabel_mono a s (Nat.le_succ N))]
  simpa only [Set.mem_ofPred_eq, Set.mem_Ico] using
    Set.ext_iff.mp (fiber_leafCount_eq_Ico a s hN) n
end Frequencies
end Papers.arxiv_2203_09340
