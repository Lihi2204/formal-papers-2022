module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iiro Kumpulainen, Nikolaj Tatti, "Dense
   subgraphs induced by edge labels", arXiv:2210.10583, https://arxiv.org/abs/2210.10583.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10583.HullMerge
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Lower-Right Convex Hull (`arXiv:2210.10583`, Overmars–van Leeuwen)

This module implements the outer leaf-oriented AVL tree (`DynNode`, `DynamicHull`) over the
reversible `O(log n)` `HullBST` merge/unmerge engine (`HullMerge`), realizing the dynamic
lower-right convex hull of Overmars and van Leeuwen (1981) used by Algorithm 2 (`GreedyOr`,
`main.tex:415-452, 560-573`):

* `DynamicHull.insert`, `DynamicHull.erase`, `DynamicHull.update`: `O(log²(|P| + 2))` visits
  (`insert_spec`, `erase_spec`, `update_spec`), maintaining the exact lower-right convex hull of
  all currently stored points with zero height drift across rotations.
* `DynamicHull.queryBest`: `O(log(|P| + 1))` binary search (`queryBest_spec`) returning an exact
  maximizer of `(m + p.x) / (n + p.y)` over all stored points `p`.
-/

public section

namespace Papers.arxiv_2210_10583

/-! ### Lexicographic Key Order on `HullPoint` -/

section KeyOrder

variable {ι : Type*} [LinearOrder ι]

/-- Strict lexicographic key order on `HullPoint ι`: compares `(x, y, tag)`. -/
@[expose] def HullPoint.ltKey (a b : HullPoint ι) : Prop :=
  a.x < b.x ∨ (a.x = b.x ∧ (a.y < b.y ∨ (a.y = b.y ∧ a.tag < b.tag)))

/-- Non-strict lexicographic key order on `HullPoint ι`: `a.ltKey b ∨ a = b`. -/
@[expose] def HullPoint.leKey (a b : HullPoint ι) : Prop :=
  a.ltKey b ∨ a = b

instance HullPoint.instDecidableLtKey (a b : HullPoint ι) : Decidable (a.ltKey b) :=
  inferInstanceAs (Decidable (a.x < b.x ∨ (a.x = b.x ∧ (a.y < b.y ∨ (a.y = b.y ∧ a.tag < b.tag)))))

instance HullPoint.instDecidableLeKey (a b : HullPoint ι) : Decidable (a.leKey b) :=
  inferInstanceAs (Decidable (a.ltKey b ∨ a = b))

/-- `ltKey` implies the weak `(x, y)` lexicographic separation required by `mergeHulls_spec`. -/
theorem HullPoint.ltKey.toLex {a b : HullPoint ι} (h : a.ltKey b) :
    a.x < b.x ∨ (a.x = b.x ∧ a.y ≤ b.y) := by
  rcases h with hx | ⟨hx, hy | ⟨hy, _⟩⟩
  · exact Or.inl hx
  · exact Or.inr ⟨hx, le_of_lt hy⟩
  · exact Or.inr ⟨hx, le_of_eq hy⟩

/-- `ltKey` is irreflexive. -/
theorem HullPoint.ltKey_irrefl (a : HullPoint ι) : ¬ a.ltKey a := by
  rintro (hx | ⟨_, hy | ⟨_, ht⟩⟩)
  · exact lt_irrefl _ hx
  · exact lt_irrefl _ hy
  · exact lt_irrefl _ ht

/-- `ltKey` is asymmetric. -/
theorem HullPoint.ltKey_asymm {a b : HullPoint ι} (h1 : a.ltKey b) (h2 : b.ltKey a) : False := by
  rcases h1 with hx1 | ⟨hx1, hy1 | ⟨hy1, ht1⟩⟩ <;>
    rcases h2 with hx2 | ⟨hx2, hy2 | ⟨hy2, ht2⟩⟩
  · exact lt_asymm hx1 hx2
  · exact lt_irrefl _ (hx2 ▸ hx1)
  · exact lt_irrefl _ (hx2 ▸ hx1)
  · exact lt_irrefl _ (hx1 ▸ hx2)
  · exact lt_asymm hy1 hy2
  · exact lt_irrefl _ (hy2 ▸ hy1)
  · exact lt_irrefl _ (hx1 ▸ hx2)
  · exact lt_irrefl _ (hy1 ▸ hy2)
  · exact lt_asymm ht1 ht2

/-- `ltKey` is transitive. -/
theorem HullPoint.ltKey_trans {a b c : HullPoint ι} (h1 : a.ltKey b) (h2 : b.ltKey c) :
    a.ltKey c := by
  rcases h1 with hx1 | ⟨hx1, hy1 | ⟨hy1, ht1⟩⟩ <;>
    rcases h2 with hx2 | ⟨hx2, hy2 | ⟨hy2, ht2⟩⟩
  · exact Or.inl (lt_trans hx1 hx2)
  · exact Or.inl (hx2 ▸ hx1)
  · exact Or.inl (hx2 ▸ hx1)
  · exact Or.inl (hx1.symm ▸ hx2)
  · exact Or.inr ⟨hx1.trans hx2, Or.inl (lt_trans hy1 hy2)⟩
  · exact Or.inr ⟨hx1.trans hx2, Or.inl (hy2 ▸ hy1)⟩
  · exact Or.inl (hx1.symm ▸ hx2)
  · exact Or.inr ⟨hx1.trans hx2, Or.inl (hy1.symm ▸ hy2)⟩
  · exact Or.inr ⟨hx1.trans hx2, Or.inr ⟨hy1.trans hy2, lt_trans ht1 ht2⟩⟩

/-- Trichotomy of `ltKey`. -/
theorem HullPoint.ltKey_trichotomy (a b : HullPoint ι) : a.ltKey b ∨ a = b ∨ b.ltKey a := by
  rcases lt_trichotomy a.x b.x with hx | hx | hx
  · exact Or.inl (Or.inl hx)
  · rcases lt_trichotomy a.y b.y with hy | hy | hy
    · exact Or.inl (Or.inr ⟨hx, Or.inl hy⟩)
    · rcases lt_trichotomy a.tag b.tag with ht | ht | ht
      · exact Or.inl (Or.inr ⟨hx, Or.inr ⟨hy, ht⟩⟩)
      · right; left; cases a; cases b; simp only at hx hy ht; subst hx; subst hy; subst ht; rfl
      · exact Or.inr (Or.inr (Or.inr ⟨hx.symm, Or.inr ⟨hy.symm, ht⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hx.symm, Or.inl hy⟩))
  · exact Or.inr (Or.inr (Or.inl hx))

/-- `¬ a.leKey b` implies `b.ltKey a`. -/
theorem HullPoint.ltKey_of_not_leKey {a b : HullPoint ι} (h : ¬ a.leKey b) : b.ltKey a := by
  rcases ltKey_trichotomy a b with hlt | heq | hgt
  · exact absurd (Or.inl hlt) h
  · exact absurd (Or.inr heq) h
  · exact hgt

/-- `a.ltKey b` implies `a ≠ b`. -/
theorem HullPoint.ne_of_ltKey {a b : HullPoint ι} (h : a.ltKey b) : a ≠ b :=
  fun heq ↦ ltKey_irrefl a (heq ▸ h)

end KeyOrder

/-! ### Outer Leaf-Oriented AVL Tree (`DynNode`) -/

/-- Internal node of the Overmars–van Leeuwen leaf-oriented AVL tree storing reversible
`MergeInfo` leftovers at each branch and the rightmost leaf `maxP` for `O(1)` routing. -/
inductive DynNode (ι : Type*) where
  /-- Leaf storing a single point `p`. -/
  | leaf (p : HullPoint ι) : DynNode ι
  /-- Branch caching AVL height `h`, rightmost leaf `maxP`, and reversible hull merge leftovers. -/
  | branch (h : ℕ) (maxP : HullPoint ι) (info : MergeInfo ι)
      (left right : DynNode ι) : DynNode ι

namespace DynNode

variable {ι : Type*}

/-- Cached outer AVL height (`leaf` has height `0`). -/
@[expose] def height : DynNode ι → ℕ
  | .leaf _ => 0
  | .branch h _ _ _ _ => h

/-- Height of a leaf is `0`. -/
@[simp] theorem height_leaf (p : HullPoint ι) : (DynNode.leaf p).height = 0 := rfl

/-- Height of a branch is its cached height field `h`. -/
@[simp] theorem height_branch (h : ℕ) (m : HullPoint ι) (info : MergeInfo ι)
    (l r : DynNode ι) : (DynNode.branch h m info l r).height = h := rfl

/-- Cached maximum (rightmost) leaf in the subtree (`O(1)`). -/
@[expose] def maxLeaf : DynNode ι → HullPoint ι
  | .leaf p => p
  | .branch _ m _ _ _ => m

/-- Maximum leaf of a leaf node is its own point. -/
@[simp] theorem maxLeaf_leaf (p : HullPoint ι) : (DynNode.leaf p).maxLeaf = p := rfl

/-- Maximum leaf of a branch is its cached `maxP` field. -/
@[simp] theorem maxLeaf_branch (h : ℕ) (m : HullPoint ι) (info : MergeInfo ι)
    (l r : DynNode ι) : (DynNode.branch h m info l r).maxLeaf = m := rfl

/-- Number of stored leaves. -/
@[expose] def leafCount : DynNode ι → ℕ
  | .leaf _ => 1
  | .branch _ _ _ l r => l.leafCount + r.leafCount

/-- Leaf count of a leaf node is `1`. -/
@[simp] theorem leafCount_leaf (p : HullPoint ι) : (DynNode.leaf p).leafCount = 1 := rfl

/-- Leaf count of a branch is the sum of its children's leaf counts. -/
@[simp] theorem leafCount_branch (h : ℕ) (m : HullPoint ι) (info : MergeInfo ι)
    (l r : DynNode ι) : (DynNode.branch h m info l r).leafCount = l.leafCount + r.leafCount := rfl

/-- Inorder list of all stored points (leaves from left to right). -/
@[expose] def leaves : DynNode ι → List (HullPoint ι)
  | .leaf p => [p]
  | .branch _ _ _ l r => l.leaves ++ r.leaves

/-- Leaves of a leaf node are `[p]`. -/
@[simp] theorem leaves_leaf (p : HullPoint ι) : (DynNode.leaf p).leaves = [p] := rfl

/-- Leaves of a branch are the concatenation of its children's leaves. -/
@[simp] theorem leaves_branch (h : ℕ) (m : HullPoint ι) (info : MergeInfo ι)
    (l r : DynNode ι) : (DynNode.branch h m info l r).leaves = l.leaves ++ r.leaves := rfl

/-- `u.leaves.length = u.leafCount`. -/
@[simp] theorem length_leaves (u : DynNode ι) : u.leaves.length = u.leafCount := by
  induction u with
  | leaf _ => rfl
  | branch _ _ _ l r ihl ihr => simp [leaves, leafCount, ihl, ihr]

/-- Every `DynNode` has at least one leaf. -/
theorem leafCount_pos (u : DynNode ι) : 0 < u.leafCount := by
  induction u with
  | leaf _ => simp [leafCount]
  | branch _ _ _ l r ihl _ => simp [leafCount]; omega

/-- `u.leaves` is never empty. -/
theorem leaves_ne_nil (u : DynNode ι) : u.leaves ≠ [] := by
  intro h; have := u.leafCount_pos; rw [← u.length_leaves, h] at this; cases this

/-- Shape-independent validity invariant linking an outer `DynNode u` with its top-level hull
tree `H : HullBST ι`. Because `MergeInfo.ValidFor` depends only on `H.toList`, `ValidWith u H`
is invariant under replacing `H` by any valid `H'` with `H'.toList = H.toList`. -/
def ValidWith [LinearOrder ι] : DynNode ι → HullBST ι → Prop
  | .leaf p, H => H.Valid ∧ H.toList = [p]
  | .branch h m info l r, H =>
      ∃ HL HR : HullBST ι,
        h = max l.height r.height + 1 ∧
        l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1 ∧
        m = r.maxLeaf ∧
        (∀ a ∈ l.leaves, ∀ b ∈ r.leaves, a.ltKey b) ∧
        IsHullOf (l.leaves ++ r.leaves) H ∧
        H ≠ .nil ∧
        info.ValidFor H.toList HL.toList HR.toList ∧
        ValidWith l HL ∧
        ValidWith r HR

section ValidTheory

variable [LinearOrder ι]

omit [LinearOrder ι] in
/-- Helper: `IsHullOf pts H` depends only on `H.Valid` and `H.toList`. -/
private theorem isHullOf_of_toList_eq {pts : List (HullPoint ι)} {H H' : HullBST ι}
    (h : IsHullOf pts H) (hV' : H'.Valid) (hEq : H'.toList = H.toList) :
    IsHullOf pts H' :=
  ⟨⟨hV', by rw [hEq]; exact h.1.2⟩,
   fun p hp ↦ h.2.1 p (hEq ▸ hp),
   by rw [hEq]; exact h.2.2⟩

/-- `ValidWith u H` is invariant under replacing `H` by any valid `H'` with the same `toList`. -/
theorem ValidWith.of_toList_eq {u : DynNode ι} {H H' : HullBST ι}
    (hu : ValidWith u H) (hV' : H'.Valid) (hEq : H'.toList = H.toList) :
    ValidWith u H' := by
  cases u with
  | leaf p => exact ⟨hV', hEq.trans hu.2⟩
  | branch h m info l r =>
    obtain ⟨HL, HR, hh, hlr, hrl, hm, hord, hhull, hne, hinfo, hVL, hVR⟩ := hu
    have hne' : H' ≠ .nil := fun heq ↦
      HullBST.toList_eq_nil_iff.not.mpr hne (hEq.symm.trans (by rw [heq]; rfl))
    exact ⟨HL, HR, hh, hlr, hrl, hm, hord, isHullOf_of_toList_eq hhull hV' hEq,
      hne', hEq ▸ hinfo, hVL, hVR⟩

/-- A valid `(u, H)` pair implies `IsHullOf u.leaves H` and `H ≠ .nil`. -/
theorem ValidWith.isHullOf {u : DynNode ι} {H : HullBST ι} (hu : ValidWith u H) :
    IsHullOf u.leaves H ∧ H ≠ .nil := by
  cases u with
  | leaf p =>
    obtain ⟨hV, hL⟩ := hu
    have hsing := isHullOf_singleton p
    have hEq : H.toList = (HullBST.singleton p).toList := by
      simpa [HullBST.toList_singleton] using hL
    refine ⟨isHullOf_of_toList_eq hsing hV hEq, fun heq ↦ ?_⟩
    rw [heq] at hL; simp at hL
  | branch h m info l r =>
    obtain ⟨_, _, _, _, _, _, _, hhull, hne, _, _, _⟩ := hu
    exact ⟨hhull, hne⟩

/-- `ValidWith u H` implies `H.Valid`. -/
theorem ValidWith.hullValid {u : DynNode ι} {H : HullBST ι} (hu : ValidWith u H) : H.Valid :=
  hu.isHullOf.1.1.1

/-- `u.leaves` is strictly sorted by `ltKey`. -/
theorem ValidWith.leaves_pairwise_ltKey {u : DynNode ι} {H : HullBST ι} (hu : ValidWith u H) :
    u.leaves.Pairwise HullPoint.ltKey := by
  induction u generalizing H with
  | leaf p => exact List.pairwise_singleton _ _
  | branch h m info l r ihl ihr =>
    obtain ⟨HL, HR, _, _, _, _, hord, _, _, _, hVL, hVR⟩ := hu
    exact List.pairwise_append.mpr ⟨ihl hVL, ihr hVR, hord⟩

/-- `u.leaves` has no duplicate points. -/
theorem ValidWith.leaves_nodup {u : DynNode ι} {H : HullBST ι} (hu : ValidWith u H) :
    u.leaves.Nodup :=
  hu.leaves_pairwise_ltKey.imp fun h ↦ HullPoint.ne_of_ltKey h

/-- `u.maxLeaf` lies in `u.leaves` and is `≥` every leaf of `u` under `leKey`. -/
theorem ValidWith.maxLeaf_spec {u : DynNode ι} {H : HullBST ι} (hu : ValidWith u H) :
    u.maxLeaf ∈ u.leaves ∧ ∀ p ∈ u.leaves, p.leKey u.maxLeaf := by
  induction u generalizing H with
  | leaf p =>
    exact ⟨by simp [maxLeaf, leaves], fun q hq ↦ by
      simp only [leaves, List.mem_singleton] at hq; exact Or.inr hq⟩
  | branch h m info l r ihl ihr =>
    obtain ⟨HL, HR, _, _, _, rfl, hord, _, _, _, hVL, hVR⟩ := hu
    obtain ⟨hrmem, hrmax⟩ := ihr hVR
    refine ⟨List.mem_append_right _ hrmem, fun p hp ↦ ?_⟩
    rcases List.mem_append.mp hp with hpl | hpr
    · exact Or.inl (hord p hpl r.maxLeaf hrmem)
    · exact hrmax p hpr

/-- `H.toList.length ≤ u.leafCount` (every hull vertex is a distinct element of `u.leaves`). -/
theorem ValidWith.hull_length_le {u : DynNode ι} {H : HullBST ι} (hu : ValidWith u H) :
    H.toList.length ≤ u.leafCount := by
  have hhull := hu.isHullOf.1
  have hnd : H.toList.Nodup :=
    hhull.1.1.2.2.2.pairwise_lt.imp fun {a b} (h : a.x < b.x) (heq : a = b) ↦
      lt_irrefl a.x (heq ▸ h)
  have hsub : H.toList.toFinset ⊆ u.leaves.toFinset := fun p hp ↦
    List.mem_toFinset.mpr (hhull.2.1 p (List.mem_toFinset.mp hp))
  calc H.toList.length
      = H.toList.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ u.leaves.toFinset.card := Finset.card_le_card hsub
    _ ≤ u.leaves.length := List.toFinset_card_le _
    _ = u.leafCount := u.length_leaves

/-- **Zero-drift inner height bound**: `H.height ≤ 2 * Nat.log 2 (u.leafCount + 1)`. -/
theorem ValidWith.hull_height_le {u : DynNode ι} {H : HullBST ι} (hu : ValidWith u H) :
    H.height ≤ 2 * Nat.log 2 (u.leafCount + 1) := by
  have hsz : H.size = H.toList.length := (HullBST.length_toList H).symm
  calc H.height
      ≤ 2 * Nat.log 2 (H.size + 1) := hu.hullValid.height_le_two_mul_log
    _ ≤ 2 * Nat.log 2 (u.leafCount + 1) :=
        Nat.mul_le_mul_left 2 (Nat.log_mono_right (by have := hu.hull_length_le; omega))

/-- **Fibonacci lower bound for outer AVL tree**: `Nat.fib (u.height + 2) ≤ u.leafCount`. -/
private theorem fib_step_dyn {n m : ℕ} (hnm : n ≤ m + 1) (hmn : m ≤ n + 1) :
    Nat.fib (1 + max n m + 2) ≤ Nat.fib (n + 2) + Nat.fib (m + 2) := by
  wlog hle : m ≤ n generalizing n m
  · simpa only [max_comm, add_comm (Nat.fib (n + 2))] using this hmn hnm (by omega)
  rw [max_eq_left hle, Nat.add_comm 1 n]
  exact Nat.fib_add_two.trans_le ((Nat.add_le_add_right (Nat.fib_mono (by omega)) _).trans_eq
    (Nat.add_comm _ _))

private theorem two_pow_half_succ_le_fib_dyn : ∀ h : ℕ, 2 ^ ((h + 1) / 2) ≤ Nat.fib (h + 2)
  | 0 => by decide
  | 1 => by decide
  | h + 2 => by
    have ih := two_pow_half_succ_le_fib_dyn h
    have hmono : Nat.fib (h + 2) ≤ Nat.fib (h + 2 + 1) := Nat.fib_le_fib_succ
    rw [Nat.add_right_comm h 2 1, Nat.add_div_right _ zero_lt_two, pow_succ, Nat.fib_add_two]
    omega

/-- **Outer AVL logarithmic height bound**: `u.height ≤ 2 * Nat.log 2 u.leafCount`. -/
theorem ValidWith.height_le_two_mul_log {u : DynNode ι} {H : HullBST ι} (hu : ValidWith u H) :
    u.height ≤ 2 * Nat.log 2 u.leafCount := by
  have hfib : ∀ (v : DynNode ι) (Hv : HullBST ι), ValidWith v Hv →
      Nat.fib (v.height + 2) ≤ v.leafCount := by
    intro v
    induction v with
    | leaf _ => intro _ _; simp
    | branch h m info l r ihl ihr =>
      intro Hv hv
      obtain ⟨HL, HR, rfl, hlr, hrl, _, _, _, _, _, hVL, hVR⟩ := hv
      have h1 := fib_step_dyn hlr hrl
      have h2 := Nat.add_le_add (ihl HL hVL) (ihr HR hVR)
      simp only [height_branch, leafCount_branch]
      have hcomm : Nat.fib (max l.height r.height + 1 + 2) =
          Nat.fib (1 + max l.height r.height + 2) := by congr 1; omega
      rw [hcomm]
      exact h1.trans h2
  have hlog : (u.height + 1) / 2 ≤ Nat.log 2 u.leafCount :=
    Nat.le_log_of_pow_le (by decide) ((two_pow_half_succ_le_fib_dyn u.height).trans (hfib u H hu))
  omega

/-- Zero-drift unmerge lemma at a branch: reconstructs valid child pairs `(l, HL')` and `(r, HR')`
in at most `24 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 6` visits. -/
theorem unmergeBranch_spec {h : ℕ} {m : HullPoint ι} {info : MergeInfo ι}
    {l r : DynNode ι} {H : HullBST ι}
    (hu : ValidWith (.branch h m info l r) H) :
    let res := unmergeHulls info H
    ValidWith l res.1 ∧
    ValidWith r res.2 ∧
    unmergeHullsVisits info H ≤ 24 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 6 := by
  have hHV : H.Valid := hu.hullValid
  have hH_h : H.height ≤ 2 * Nat.log 2 (l.leafCount + r.leafCount + 1) := hu.hull_height_le
  obtain ⟨HL, HR, _, _, _, _, _, _, _, hinfo, hVL, hVR⟩ := hu
  obtain ⟨h1V, h2V, h1L, h2L, hVis⟩ := unmergeHulls_spec hHV hinfo
  obtain ⟨hlD_len, hrD_len⟩ := hinfo.drop_length_le
  obtain ⟨hlDV, hrDV⟩ := hinfo.drop_valid
  have hlD_sz : info.leftDrop.size ≤ l.leafCount + r.leafCount := by
    rw [← HullBST.length_toList]
    have := hVL.hull_length_le; omega
  have hrD_sz : info.rightDrop.size ≤ l.leafCount + r.leafCount := by
    rw [← HullBST.length_toList]
    have := hVR.hull_length_le; omega
  have hlD_h : info.leftDrop.height ≤ 2 * Nat.log 2 (l.leafCount + r.leafCount + 1) :=
    hlDV.height_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hrD_h : info.rightDrop.height ≤ 2 * Nat.log 2 (l.leafCount + r.leafCount + 1) :=
    hrDV.height_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  exact ⟨hVL.of_toList_eq h1V h1L, hVR.of_toList_eq h2V h2L, by omega⟩

/-! ### Branch Construction (`mkBranch`) and AVL Rebalancing (`balanceDyn`) -/

/-- Build a branch from two balanced, key-separated valid subtrees via `mergeHulls`. -/
@[expose] def mkBranch (l : DynNode ι) (HL : HullBST ι) (r : DynNode ι) (HR : HullBST ι) :
    DynNode ι × HullBST ι × ℕ :=
  let res := mergeHulls HL HR
  (.branch (max l.height r.height + 1) r.maxLeaf res.2 l r, res.1, mergeHullsVisits HL HR)

/-- Contract of `mkBranch`: preserves `ValidWith`, exact `leaves`, height `max l.h r.h + 1`, and
pays at most `40 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 8` visits. -/
theorem mkBranch_spec {l r : DynNode ι} {HL HR : HullBST ι}
    (hVL : ValidWith l HL) (hVR : ValidWith r HR)
    (hlr : l.height ≤ r.height + 1) (hrl : r.height ≤ l.height + 1)
    (hord : ∀ a ∈ l.leaves, ∀ b ∈ r.leaves, a.ltKey b) :
    let res := mkBranch l HL r HR
    ValidWith res.1 res.2.1 ∧
    res.1.leaves = l.leaves ++ r.leaves ∧
    res.1.height = max l.height r.height + 1 ∧
    res.2.2 ≤ 40 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 8 := by
  have hlex : ∀ a ∈ l.leaves, ∀ b ∈ r.leaves, a.x < b.x ∨ (a.x = b.x ∧ a.y ≤ b.y) :=
    fun a ha b hb ↦ (hord a ha b hb).toLex
  obtain ⟨hhull, hne, hinfoV, _, _, _, _, _, _, hmVis, _⟩ :=
    mergeHulls_spec hVL.isHullOf.1 hVR.isHullOf.1 hVL.isHullOf.2 hVR.isHullOf.2 hlex
  have hHL_h : HL.height ≤ 2 * Nat.log 2 (l.leafCount + r.leafCount + 1) :=
    hVL.hull_height_le.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hHR_h : HR.height ≤ 2 * Nat.log 2 (l.leafCount + r.leafCount + 1) :=
    hVR.hull_height_le.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  refine ⟨⟨HL, HR, rfl, hlr, hrl, rfl, hord, hhull, hne, hinfoV, hVL, hVR⟩,
    rfl, rfl, by dsimp only [mkBranch]; omega⟩

/-- AVL rebalancing of two valid subtrees with `|l.height - r.height| ≤ 2`, using at most
2 `unmergeHulls` and 3 `mkBranch` calls. -/
@[expose] def balanceDyn (l : DynNode ι) (HL : HullBST ι) (r : DynNode ι) (HR : HullBST ι) :
    DynNode ι × HullBST ι × ℕ :=
  if l.height > r.height + 1 then
    match l with
    | .leaf _ => mkBranch l HL r HR
    | .branch _ _ infoL ll lr =>
        let (Hll, Hlr) := unmergeHulls infoL HL
        let v1 := unmergeHullsVisits infoL HL
        if lr.height ≤ ll.height then
          -- Single right rotation:
          let (nr, Hnr, v2) := mkBranch lr Hlr r HR
          let (u, Hu, v3) := mkBranch ll Hll nr Hnr
          (u, Hu, v1 + v2 + v3 + 1)
        else
          -- Double left-right rotation:
          match lr with
          | .leaf _ =>
              let (nr, Hnr, v2) := mkBranch lr Hlr r HR
              let (u, Hu, v3) := mkBranch ll Hll nr Hnr
              (u, Hu, v1 + v2 + v3 + 1)
          | .branch _ _ infoLR lrl lrr =>
              let (Hlrl, Hlrr) := unmergeHulls infoLR Hlr
              let v2 := unmergeHullsVisits infoLR Hlr
              let (nl, Hnl, v3) := mkBranch ll Hll lrl Hlrl
              let (nr, Hnr, v4) := mkBranch lrr Hlrr r HR
              let (u, Hu, v5) := mkBranch nl Hnl nr Hnr
              (u, Hu, v1 + v2 + v3 + v4 + v5 + 1)
  else if r.height > l.height + 1 then
    match r with
    | .leaf _ => mkBranch l HL r HR
    | .branch _ _ infoR rl rr =>
        let (Hrl, Hrr) := unmergeHulls infoR HR
        let v1 := unmergeHullsVisits infoR HR
        if rl.height ≤ rr.height then
          -- Single left rotation:
          let (nl, Hnl, v2) := mkBranch l HL rl Hrl
          let (u, Hu, v3) := mkBranch nl Hnl rr Hrr
          (u, Hu, v1 + v2 + v3 + 1)
        else
          -- Double right-left rotation:
          match rl with
          | .leaf _ =>
              let (nl, Hnl, v2) := mkBranch l HL rl Hrl
              let (u, Hu, v3) := mkBranch nl Hnl rr Hrr
              (u, Hu, v1 + v2 + v3 + 1)
          | .branch _ _ infoRL rll rlr =>
              let (Hrll, Hrlr) := unmergeHulls infoRL Hrl
              let v2 := unmergeHullsVisits infoRL Hrl
              let (nl, Hnl, v3) := mkBranch l HL rll Hrll
              let (nr, Hnr, v4) := mkBranch rlr Hrlr rr Hrr
              let (u, Hu, v5) := mkBranch nl Hnl nr Hnr
              (u, Hu, v1 + v2 + v3 + v4 + v5 + 1)
  else
    mkBranch l HL r HR

/-- **Contract of `balanceDyn`**: restores outer AVL balance for `|l.height - r.height| ≤ 2`,
preserving exact `leaves`, `ValidWith`, sharp height bounds
`l.height + r.height + 2 ≤ 2 * res.h` and `res.h ≤ max l.h r.h + 1`,
and paying at most `168 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 40` visits. -/
theorem balanceDyn_spec {l r : DynNode ι} {HL HR : HullBST ι}
    (hVL : ValidWith l HL) (hVR : ValidWith r HR)
    (hlr : l.height ≤ r.height + 2) (hrl : r.height ≤ l.height + 2)
    (hord : ∀ a ∈ l.leaves, ∀ b ∈ r.leaves, a.ltKey b) :
    let res := balanceDyn l HL r HR
    ValidWith res.1 res.2.1 ∧
    res.1.leaves = l.leaves ++ r.leaves ∧
    l.height + r.height + 2 ≤ 2 * res.1.height ∧
    res.1.height ≤ max l.height r.height + 1 ∧
    res.2.2 ≤ 168 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 40 := by
  unfold balanceDyn
  dsimp only
  set N := l.leafCount + r.leafCount
  by_cases hLbig : l.height > r.height + 1
  · simp only [hLbig, ↓reduceIte]
    cases l with
    | leaf _ => simp only [height_leaf] at hLbig; omega
    | branch lh lm infoL ll lr =>
      dsimp only
      have hLh_eq : lh = max ll.height lr.height + 1 := by
        obtain ⟨_, _, h1, _⟩ := hVL; exact h1
      have hLL1 : ll.height ≤ lr.height + 1 := by obtain ⟨_, _, _, h1, _⟩ := hVL; exact h1
      have hLL2 : lr.height ≤ ll.height + 1 := by obtain ⟨_, _, _, _, h2, _⟩ := hVL; exact h2
      have hLL_ord : ∀ a ∈ ll.leaves, ∀ b ∈ lr.leaves, a.ltKey b := by
        obtain ⟨_, _, _, _, _, _, h1, _⟩ := hVL; exact h1
      obtain ⟨hVll, hVlr, hv1⟩ := unmergeBranch_spec hVL
      set Hll := (unmergeHulls infoL HL).1
      set Hlr := (unmergeHulls infoL HL).2
      have hv1_N : unmergeHullsVisits infoL HL ≤ 24 * Nat.log 2 (N + 1) + 6 :=
        hv1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 24
          (Nat.log_mono_right (by simp only [N, leafCount_branch]; omega))) 6)
      have hord_lr_r : ∀ a ∈ lr.leaves, ∀ b ∈ r.leaves, a.ltKey b := fun a ha b hb ↦
        hord a (List.mem_append_right _ ha) b hb
      by_cases hll_ge : lr.height ≤ ll.height
      · simp only [hll_ge, ↓reduceIte]
        have hlr_r1 : lr.height ≤ r.height + 1 := by
          simp only [height_branch] at hLbig hlr; omega
        have hlr_r2 : r.height ≤ lr.height + 1 := by
          simp only [height_branch] at hLbig hlr; omega
        obtain ⟨hVnr, hnrL, hnrH, hv2⟩ := mkBranch_spec hVlr hVR hlr_r1 hlr_r2 hord_lr_r
        set nr := (mkBranch lr Hlr r HR).1
        set Hnr := (mkBranch lr Hlr r HR).2.1
        have hord_ll_nr : ∀ a ∈ ll.leaves, ∀ b ∈ nr.leaves, a.ltKey b := by
          intro a ha b hb; rw [hnrL] at hb
          rcases List.mem_append.mp hb with h1 | h2
          · exact hLL_ord a ha b h1
          · exact hord a (List.mem_append_left _ ha) b h2
        have hll_nr1 : ll.height ≤ nr.height + 1 := by
          simp only [height_branch] at hLbig hlr; omega
        have hll_nr2 : nr.height ≤ ll.height + 1 := by
          simp only [height_branch] at hLbig hlr; omega
        obtain ⟨hVu, huL, huH, hv3⟩ := mkBranch_spec hVll hVnr hll_nr1 hll_nr2 hord_ll_nr
        have hnr_cnt : nr.leafCount = lr.leafCount + r.leafCount := by
          rw [← nr.length_leaves, hnrL, List.length_append, lr.length_leaves, r.length_leaves]
        have hv2_N : (mkBranch lr Hlr r HR).2.2 ≤ 40 * Nat.log 2 (N + 1) + 8 :=
          hv2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 40
            (Nat.log_mono_right (by simp only [N, leafCount_branch]; omega))) 8)
        have hv3_N : (mkBranch ll Hll nr Hnr).2.2 ≤ 40 * Nat.log 2 (N + 1) + 8 :=
          hv3.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 40
            (Nat.log_mono_right (by simp only [N, leafCount_branch]; omega))) 8)
        refine ⟨hVu, by simp only [huL, hnrL, leaves_branch, List.append_assoc],
          ?_, ?_, ?_⟩
        · simp only [height_branch] at hLbig hlr ⊢; omega
        · simp only [height_branch] at hLbig hlr ⊢; omega
        · change unmergeHullsVisits infoL HL + (mkBranch lr Hlr r HR).2.2 +
            (mkBranch ll Hll nr Hnr).2.2 + 1 ≤ 168 * Nat.log 2 (N + 1) + 40
          omega
      · simp only [hll_ge, ↓reduceIte]
        cases lr with
        | leaf _ => simp only [height_leaf] at hll_ge; omega
        | branch lrh lrm infoLR lrl lrr =>
          dsimp only
          have hlrh_eq : lrh = max lrl.height lrr.height + 1 := by
            obtain ⟨_, _, h1, _⟩ := hVlr; exact h1
          have hlrl1 : lrl.height ≤ lrr.height + 1 := by
            obtain ⟨_, _, _, h1, _⟩ := hVlr; exact h1
          have hlrl2 : lrr.height ≤ lrl.height + 1 := by
            obtain ⟨_, _, _, _, h2, _⟩ := hVlr; exact h2
          have hlrl_ord : ∀ a ∈ lrl.leaves, ∀ b ∈ lrr.leaves, a.ltKey b := by
            obtain ⟨_, _, _, _, _, _, h1, _⟩ := hVlr; exact h1
          obtain ⟨hVlrl, hVlrr, hv2⟩ := unmergeBranch_spec hVlr
          set Hlrl := (unmergeHulls infoLR Hlr).1
          set Hlrr := (unmergeHulls infoLR Hlr).2
          have hv2_N : unmergeHullsVisits infoLR Hlr ≤ 24 * Nat.log 2 (N + 1) + 6 :=
            hv2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 24
              (Nat.log_mono_right (by simp only [N, leafCount_branch]; omega))) 6)
          have hord_ll_lrl : ∀ a ∈ ll.leaves, ∀ b ∈ lrl.leaves, a.ltKey b := fun a ha b hb ↦
            hLL_ord a ha b (List.mem_append_left _ hb)
          have hord_lrr_r : ∀ a ∈ lrr.leaves, ∀ b ∈ r.leaves, a.ltKey b := fun a ha b hb ↦
            hord_lr_r a (List.mem_append_right _ ha) b hb
          have hll_lrl1 : ll.height ≤ lrl.height + 1 := by
            simp only [height_branch] at hLbig hlr hll_ge hLh_eq hLL1 hLL2; omega
          have hll_lrl2 : lrl.height ≤ ll.height + 1 := by
            simp only [height_branch] at hLbig hlr hll_ge hLh_eq hLL1 hLL2; omega
          have hlrr_r1 : lrr.height ≤ r.height + 1 := by
            simp only [height_branch] at hLbig hlr hll_ge hLh_eq hLL1 hLL2; omega
          have hlrr_r2 : r.height ≤ lrr.height + 1 := by
            simp only [height_branch] at hLbig hlr hll_ge hLh_eq hLL1 hLL2; omega
          obtain ⟨hVnl, hnlL, hnlH, hv3⟩ := mkBranch_spec hVll hVlrl hll_lrl1 hll_lrl2 hord_ll_lrl
          obtain ⟨hVnr, hnrL, hnrH, hv4⟩ := mkBranch_spec hVlrr hVR hlrr_r1 hlrr_r2 hord_lrr_r
          set nl := (mkBranch ll Hll lrl Hlrl).1
          set Hnl := (mkBranch ll Hll lrl Hlrl).2.1
          set nr := (mkBranch lrr Hlrr r HR).1
          set Hnr := (mkBranch lrr Hlrr r HR).2.1
          have hord_nl_nr : ∀ a ∈ nl.leaves, ∀ b ∈ nr.leaves, a.ltKey b := by
            intro a ha b hb; rw [hnlL] at ha; rw [hnrL] at hb
            rcases List.mem_append.mp ha with ha1 | ha2 <;>
              rcases List.mem_append.mp hb with hb1 | hb2
            · exact hLL_ord a ha1 b (List.mem_append_right _ hb1)
            · exact hord a (List.mem_append_left _ ha1) b hb2
            · exact hlrl_ord a ha2 b hb1
            · exact hord_lr_r a (List.mem_append_left _ ha2) b hb2
          have hnl_nr1 : nl.height ≤ nr.height + 1 := by
            simp only [height_branch] at hLbig hlr hll_ge hLh_eq hLL1 hLL2; omega
          have hnl_nr2 : nr.height ≤ nl.height + 1 := by
            simp only [height_branch] at hLbig hlr hll_ge hLh_eq hLL1 hLL2; omega
          obtain ⟨hVu, huL, huH, hv5⟩ := mkBranch_spec hVnl hVnr hnl_nr1 hnl_nr2 hord_nl_nr
          have hnl_cnt : nl.leafCount = ll.leafCount + lrl.leafCount := by
            rw [← nl.length_leaves, hnlL, List.length_append, ll.length_leaves, lrl.length_leaves]
          have hnr_cnt : nr.leafCount = lrr.leafCount + r.leafCount := by
            rw [← nr.length_leaves, hnrL, List.length_append, lrr.length_leaves, r.length_leaves]
          have hv3_N : (mkBranch ll Hll lrl Hlrl).2.2 ≤ 40 * Nat.log 2 (N + 1) + 8 :=
            hv3.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 40
              (Nat.log_mono_right (by simp only [N, leafCount_branch]; omega))) 8)
          have hv4_N : (mkBranch lrr Hlrr r HR).2.2 ≤ 40 * Nat.log 2 (N + 1) + 8 :=
            hv4.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 40
              (Nat.log_mono_right (by simp only [N, leafCount_branch]; omega))) 8)
          have hv5_N : (mkBranch nl Hnl nr Hnr).2.2 ≤ 40 * Nat.log 2 (N + 1) + 8 :=
            hv5.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 40
              (Nat.log_mono_right (by simp only [N, leafCount_branch]; omega))) 8)
          refine ⟨hVu, by simp only [huL, hnlL, hnrL, leaves_branch, List.append_assoc],
            ?_, ?_, ?_⟩
          · simp only [height_branch] at hLbig hlr hll_ge hLh_eq hLL1 hLL2 ⊢; omega
          · simp only [height_branch] at hLbig hlr hll_ge hLh_eq hLL1 hLL2 ⊢; omega
          · change unmergeHullsVisits infoL HL + unmergeHullsVisits infoLR Hlr +
              (mkBranch ll Hll lrl Hlrl).2.2 + (mkBranch lrr Hlrr r HR).2.2 +
              (mkBranch nl Hnl nr Hnr).2.2 + 1 ≤ 168 * Nat.log 2 (N + 1) + 40
            omega
  · simp only [hLbig, ↓reduceIte]
    by_cases hRbig : r.height > l.height + 1
    · simp only [hRbig, ↓reduceIte]
      cases r with
      | leaf _ => simp only [height_leaf] at hRbig; omega
      | branch rh rm infoR rl rr =>
        dsimp only
        have hRh_eq : rh = max rl.height rr.height + 1 := by
          obtain ⟨_, _, h1, _⟩ := hVR; exact h1
        have hRR1 : rl.height ≤ rr.height + 1 := by obtain ⟨_, _, _, h1, _⟩ := hVR; exact h1
        have hRR2 : rr.height ≤ rl.height + 1 := by obtain ⟨_, _, _, _, h2, _⟩ := hVR; exact h2
        have hRR_ord : ∀ a ∈ rl.leaves, ∀ b ∈ rr.leaves, a.ltKey b := by
          obtain ⟨_, _, _, _, _, _, h1, _⟩ := hVR; exact h1
        obtain ⟨hVrl, hVrr, hv1⟩ := unmergeBranch_spec hVR
        set Hrl := (unmergeHulls infoR HR).1
        set Hrr := (unmergeHulls infoR HR).2
        have hv1_N : unmergeHullsVisits infoR HR ≤ 24 * Nat.log 2 (N + 1) + 6 :=
          hv1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 24
            (Nat.log_mono_right (by simp only [N, leafCount_branch]; omega))) 6)
        have hord_l_rl : ∀ a ∈ l.leaves, ∀ b ∈ rl.leaves, a.ltKey b := fun a ha b hb ↦
          hord a ha b (List.mem_append_left _ hb)
        by_cases hrr_ge : rl.height ≤ rr.height
        · simp only [hrr_ge, ↓reduceIte]
          have hl_rl1 : l.height ≤ rl.height + 1 := by
            simp only [height_branch] at hRbig hrl; omega
          have hl_rl2 : rl.height ≤ l.height + 1 := by
            simp only [height_branch] at hRbig hrl; omega
          obtain ⟨hVnl, hnlL, hnlH, hv2⟩ := mkBranch_spec hVL hVrl hl_rl1 hl_rl2 hord_l_rl
          set nl := (mkBranch l HL rl Hrl).1
          set Hnl := (mkBranch l HL rl Hrl).2.1
          have hord_nl_rr : ∀ a ∈ nl.leaves, ∀ b ∈ rr.leaves, a.ltKey b := by
            intro a ha b hb; rw [hnlL] at ha
            rcases List.mem_append.mp ha with h1 | h2
            · exact hord a h1 b (List.mem_append_right _ hb)
            · exact hRR_ord a h2 b hb
          have hnl_rr1 : nl.height ≤ rr.height + 1 := by
            simp only [height_branch] at hRbig hrl; omega
          have hnl_rr2 : rr.height ≤ nl.height + 1 := by
            simp only [height_branch] at hRbig hrl; omega
          obtain ⟨hVu, huL, huH, hv3⟩ := mkBranch_spec hVnl hVrr hnl_rr1 hnl_rr2 hord_nl_rr
          have hnl_cnt : nl.leafCount = l.leafCount + rl.leafCount := by
            rw [← nl.length_leaves, hnlL, List.length_append, l.length_leaves, rl.length_leaves]
          have hv2_N : (mkBranch l HL rl Hrl).2.2 ≤ 40 * Nat.log 2 (N + 1) + 8 :=
            hv2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 40
              (Nat.log_mono_right (by simp only [N, leafCount_branch]; omega))) 8)
          have hv3_N : (mkBranch nl Hnl rr Hrr).2.2 ≤ 40 * Nat.log 2 (N + 1) + 8 :=
            hv3.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 40
              (Nat.log_mono_right (by simp only [N, leafCount_branch]; omega))) 8)
          refine ⟨hVu, by simp only [huL, hnlL, leaves_branch, List.append_assoc],
            ?_, ?_, ?_⟩
          · simp only [height_branch] at hRbig hrl ⊢; omega
          · simp only [height_branch] at hRbig hrl ⊢; omega
          · change unmergeHullsVisits infoR HR + (mkBranch l HL rl Hrl).2.2 +
              (mkBranch nl Hnl rr Hrr).2.2 + 1 ≤ 168 * Nat.log 2 (N + 1) + 40
            omega
        · simp only [hrr_ge, ↓reduceIte]
          cases rl with
          | leaf _ => simp only [height_leaf] at hrr_ge; omega
          | branch rlh rlm infoRL rll rlr =>
            dsimp only
            have hrlh_eq : rlh = max rll.height rlr.height + 1 := by
              obtain ⟨_, _, h1, _⟩ := hVrl; exact h1
            have hrll1 : rll.height ≤ rlr.height + 1 := by
              obtain ⟨_, _, _, h1, _⟩ := hVrl; exact h1
            have hrll2 : rlr.height ≤ rll.height + 1 := by
              obtain ⟨_, _, _, _, h2, _⟩ := hVrl; exact h2
            have hrll_ord : ∀ a ∈ rll.leaves, ∀ b ∈ rlr.leaves, a.ltKey b := by
              obtain ⟨_, _, _, _, _, _, h1, _⟩ := hVrl; exact h1
            obtain ⟨hVrll, hVrlr, hv2⟩ := unmergeBranch_spec hVrl
            set Hrll := (unmergeHulls infoRL Hrl).1
            set Hrlr := (unmergeHulls infoRL Hrl).2
            have hv2_N : unmergeHullsVisits infoRL Hrl ≤ 24 * Nat.log 2 (N + 1) + 6 :=
              hv2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 24
                (Nat.log_mono_right (by simp only [N, leafCount_branch]; omega))) 6)
            have hord_l_rll : ∀ a ∈ l.leaves, ∀ b ∈ rll.leaves, a.ltKey b := fun a ha b hb ↦
              hord_l_rl a ha b (List.mem_append_left _ hb)
            have hord_rlr_rr : ∀ a ∈ rlr.leaves, ∀ b ∈ rr.leaves, a.ltKey b := fun a ha b hb ↦
              hRR_ord a (List.mem_append_right _ ha) b hb
            have hl_rll1 : l.height ≤ rll.height + 1 := by
              simp only [height_branch] at hRbig hrl hrr_ge hRh_eq hRR1 hRR2; omega
            have hl_rll2 : rll.height ≤ l.height + 1 := by
              simp only [height_branch] at hRbig hrl hrr_ge hRh_eq hRR1 hRR2; omega
            have hrlr_rr1 : rlr.height ≤ rr.height + 1 := by
              simp only [height_branch] at hRbig hrl hrr_ge hRh_eq hRR1 hRR2; omega
            have hrlr_rr2 : rr.height ≤ rlr.height + 1 := by
              simp only [height_branch] at hRbig hrl hrr_ge hRh_eq hRR1 hRR2; omega
            obtain ⟨hVnl, hnlL, hnlH, hv3⟩ := mkBranch_spec hVL hVrll hl_rll1 hl_rll2 hord_l_rll
            obtain ⟨hVnr, hnrL, hnrH, hv4⟩ := mkBranch_spec hVrlr hVrr hrlr_rr1 hrlr_rr2 hord_rlr_rr
            set nl := (mkBranch l HL rll Hrll).1
            set Hnl := (mkBranch l HL rll Hrll).2.1
            set nr := (mkBranch rlr Hrlr rr Hrr).1
            set Hnr := (mkBranch rlr Hrlr rr Hrr).2.1
            have hord_nl_nr : ∀ a ∈ nl.leaves, ∀ b ∈ nr.leaves, a.ltKey b := by
              intro a ha b hb; rw [hnlL] at ha; rw [hnrL] at hb
              rcases List.mem_append.mp ha with ha1 | ha2 <;>
                rcases List.mem_append.mp hb with hb1 | hb2
              · exact hord_l_rl a ha1 b (List.mem_append_right _ hb1)
              · exact hord a ha1 b (List.mem_append_right _ hb2)
              · exact hrll_ord a ha2 b hb1
              · exact hRR_ord a (List.mem_append_left _ ha2) b hb2
            have hnl_nr1 : nl.height ≤ nr.height + 1 := by
              simp only [height_branch] at hRbig hrl hrr_ge hRh_eq hRR1 hRR2; omega
            have hnl_nr2 : nr.height ≤ nl.height + 1 := by
              simp only [height_branch] at hRbig hrl hrr_ge hRh_eq hRR1 hRR2; omega
            obtain ⟨hVu, huL, huH, hv5⟩ := mkBranch_spec hVnl hVnr hnl_nr1 hnl_nr2 hord_nl_nr
            have hnl_cnt : nl.leafCount = l.leafCount + rll.leafCount := by
              rw [← nl.length_leaves, hnlL, List.length_append, l.length_leaves, rll.length_leaves]
            have hnr_cnt : nr.leafCount = rlr.leafCount + rr.leafCount := by
              rw [← nr.length_leaves, hnrL, List.length_append, rlr.length_leaves, rr.length_leaves]
            have hv3_N : (mkBranch l HL rll Hrll).2.2 ≤ 40 * Nat.log 2 (N + 1) + 8 :=
              hv3.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 40
                (Nat.log_mono_right (by simp only [N, leafCount_branch]; omega))) 8)
            have hv4_N : (mkBranch rlr Hrlr rr Hrr).2.2 ≤ 40 * Nat.log 2 (N + 1) + 8 :=
              hv4.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 40
                (Nat.log_mono_right (by simp only [N, leafCount_branch]; omega))) 8)
            have hv5_N : (mkBranch nl Hnl nr Hnr).2.2 ≤ 40 * Nat.log 2 (N + 1) + 8 :=
              hv5.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 40
                (Nat.log_mono_right (by simp only [N, leafCount_branch]; omega))) 8)
            refine ⟨hVu, by simp only [huL, hnlL, hnrL, leaves_branch, List.append_assoc],
              ?_, ?_, ?_⟩
            · simp only [height_branch] at hRbig hrl hrr_ge hRh_eq hRR1 hRR2 ⊢; omega
            · simp only [height_branch] at hRbig hrl hrr_ge hRh_eq hRR1 hRR2 ⊢; omega
            · change unmergeHullsVisits infoR HR + unmergeHullsVisits infoRL Hrl +
                (mkBranch l HL rll Hrll).2.2 + (mkBranch rlr Hrlr rr Hrr).2.2 +
                (mkBranch nl Hnl nr Hnr).2.2 + 1 ≤ 168 * Nat.log 2 (N + 1) + 40
              omega
    · simp only [hRbig, ↓reduceIte]
      obtain ⟨hVu, huL, huH, hv⟩ := mkBranch_spec hVL hVR (by omega) (by omega) hord
      exact ⟨hVu, huL, by omega, by omega, by dsimp only [N]; omega⟩

/-! ### `O(log² n)` Insertion (`insertDyn`) and Deletion (`eraseDyn`) -/

/-- Insert point `p` into a nonempty outer tree `(u, H)`, returning `(u', H', visits)`. -/
@[expose] def insertDyn (p : HullPoint ι) :
    DynNode ι → HullBST ι → DynNode ι × HullBST ι × ℕ
  | .leaf q, H =>
      if p.ltKey q then mkBranch (.leaf p) (HullBST.singleton p) (.leaf q) H
      else if q.ltKey p then mkBranch (.leaf q) H (.leaf p) (HullBST.singleton p)
      else (.leaf q, H, 1)
  | .branch _ _ info l r, H =>
      let (HL, HR) := unmergeHulls info H
      let vDown := unmergeHullsVisits info H
      if p.leKey l.maxLeaf then
        let (l', HL', vRec) := insertDyn p l HL
        let (u', H', vBal) := balanceDyn l' HL' r HR
        (u', H', vDown + vRec + vBal + 1)
      else
        let (r', HR', vRec) := insertDyn p r HR
        let (u', H', vBal) := balanceDyn l HL r' HR'
        (u', H', vDown + vRec + vBal + 1)

/-- Contract of `insertDyn`: preserves `ValidWith`, inserts `p` (idempotent if already present),
keeps `u.height ≤ u'.height ≤ u.height + 1`, and pays at most
`(u.height + 1) * (192 * Nat.log 2 (u.leafCount + 2) + 47)` visits. -/
theorem insertDyn_spec (p : HullPoint ι) {u : DynNode ι} {H : HullBST ι}
    (hu : ValidWith u H) :
    let res := insertDyn p u H
    ValidWith res.1 res.2.1 ∧
    (∀ q, q ∈ res.1.leaves ↔ q = p ∨ q ∈ u.leaves) ∧
    res.1.leafCount ≤ u.leafCount + 1 ∧
    u.height ≤ res.1.height ∧
    res.1.height ≤ u.height + 1 ∧
    res.2.2 ≤ (u.height + 1) * (192 * Nat.log 2 (u.leafCount + 2) + 47) := by
  induction u generalizing H with
  | leaf q =>
    unfold insertDyn
    dsimp only
    by_cases h1 : p.ltKey q
    · simp only [h1, ↓reduceIte]
      have hVp : ValidWith (.leaf p) (HullBST.singleton p) :=
        ⟨HullBST.valid_singleton p, HullBST.toList_singleton p⟩
      obtain ⟨hVu, huL, huH, hv⟩ := mkBranch_spec hVp hu
        (by simp only [height_leaf]; omega) (by simp only [height_leaf]; omega)
        (fun a ha b hb ↦ by
          simp only [leaves_leaf, List.mem_singleton] at ha hb; subst ha; subst hb; exact h1)
      refine ⟨hVu, fun x ↦ by simp [huL, leaves], ?_, ?_, ?_, ?_⟩
      · rw [← (mkBranch (.leaf p) (HullBST.singleton p) (.leaf q) H).1.length_leaves, huL]
        simp only [leaves_leaf, leafCount_leaf, List.length_append, List.length_singleton]; omega
      · simp only [height_leaf]; omega
      · simp only [height_leaf, huH]; omega
      · simp only [height_leaf, leafCount_leaf] at hv ⊢
        have h3 : (1 : ℕ) + 1 + 1 = 1 + 2 := rfl
        rw [h3] at hv; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : q.ltKey p
      · simp only [h2, ↓reduceIte]
        have hVp : ValidWith (.leaf p) (HullBST.singleton p) :=
          ⟨HullBST.valid_singleton p, HullBST.toList_singleton p⟩
        obtain ⟨hVu, huL, huH, hv⟩ := mkBranch_spec hu hVp
          (by simp only [height_leaf]; omega) (by simp only [height_leaf]; omega)
          (fun a ha b hb ↦ by
            simp only [leaves_leaf, List.mem_singleton] at ha hb; subst ha; subst hb; exact h2)
        refine ⟨hVu, fun x ↦ by simp [huL, leaves, or_comm], ?_, ?_, ?_, ?_⟩
        · rw [← (mkBranch (.leaf q) H (.leaf p) (HullBST.singleton p)).1.length_leaves, huL]
          simp only [leaves_leaf, leafCount_leaf, List.length_append, List.length_singleton]; omega
        · simp only [height_leaf]; omega
        · simp only [height_leaf, huH]; omega
        · simp only [height_leaf, leafCount_leaf] at hv ⊢
          have h3 : (1 : ℕ) + 1 + 1 = 1 + 2 := rfl
          rw [h3] at hv; omega
      · simp only [h2, ↓reduceIte]
        have hpq : p = q := by
          rcases HullPoint.ltKey_trichotomy p q with h | h | h
          · exact absurd h h1
          · exact h
          · exact absurd h h2
        subst hpq
        refine ⟨hu, fun x ↦ by simp [leaves], Nat.le_succ _, le_rfl, Nat.le_succ _, by simp⟩
  | branch h m info l r ihl ihr =>
    unfold insertDyn
    dsimp only
    obtain ⟨hVL, hVR, hvDown⟩ := unmergeBranch_spec hu
    obtain ⟨HL0, HR0, hh_eq, hlr, hrl, _, hord, _, _, _, hVL0, hVR0⟩ := hu
    set HL := (unmergeHulls info H).1
    set HR := (unmergeHulls info H).2
    have hlogL : Nat.log 2 (l.leafCount + 2) ≤ Nat.log 2 (l.leafCount + r.leafCount + 2) :=
      Nat.log_mono_right (by omega)
    have hlogR : Nat.log 2 (r.leafCount + 2) ≤ Nat.log 2 (l.leafCount + r.leafCount + 2) :=
      Nat.log_mono_right (by omega)
    by_cases hle : p.leKey l.maxLeaf
    · simp only [hle, ↓reduceIte]
      obtain ⟨hVl', hl'mem, hl'cnt, hl'h1, hl'h2, hvRec⟩ := ihl hVL
      set l' := (insertDyn p l HL).1
      set HL' := (insertDyn p l HL).2.1
      have hord' : ∀ a ∈ l'.leaves, ∀ b ∈ r.leaves, a.ltKey b := by
        intro a ha b hb
        rcases (hl'mem a).mp ha with rfl | hal
        · rcases hle with hlt | rfl
          · exact HullPoint.ltKey_trans hlt (hord l.maxLeaf hVL.maxLeaf_spec.1 b hb)
          · exact hord l.maxLeaf hVL.maxLeaf_spec.1 b hb
        · exact hord a hal b hb
      obtain ⟨hVu', hu'L, hu'h1, hu'h2, hvBal⟩ :=
        balanceDyn_spec hVl' hVR (by omega) (by omega) hord'
      have hu'cnt : (balanceDyn l' HL' r HR).1.leafCount ≤ l.leafCount + r.leafCount + 1 := by
        rw [← (balanceDyn l' HL' r HR).1.length_leaves, hu'L, List.length_append,
          l'.length_leaves, r.length_leaves]
        omega
      have hvDown_le : unmergeHullsVisits info H ≤
          24 * Nat.log 2 (l.leafCount + r.leafCount + 2) + 6 :=
        hvDown.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 24
          (Nat.log_mono_right (by omega))) 6)
      have hvBal_le : (balanceDyn l' HL' r HR).2.2 ≤
          168 * Nat.log 2 (l.leafCount + r.leafCount + 2) + 40 :=
        hvBal.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 168
          (Nat.log_mono_right (by omega))) 40)
      have hvRec_le : (insertDyn p l HL).2.2 ≤
          h * (192 * Nat.log 2 (l.leafCount + r.leafCount + 2) + 47) := by
        calc (insertDyn p l HL).2.2
            ≤ (l.height + 1) * (192 * Nat.log 2 (l.leafCount + 2) + 47) := hvRec
          _ ≤ h * (192 * Nat.log 2 (l.leafCount + r.leafCount + 2) + 47) :=
              Nat.mul_le_mul (by omega) (by omega)
      refine ⟨hVu', fun q ↦ by simp only [hu'L, leaves_branch, List.mem_append, hl'mem]; tauto,
        hu'cnt, by simp only [height_branch]; omega, by simp only [height_branch]; omega, ?_⟩
      simp only [height_branch, leafCount_branch]
      change unmergeHullsVisits info H + (insertDyn p l HL).2.2 + (balanceDyn l' HL' r HR).2.2 + 1 ≤
        (h + 1) * (192 * Nat.log 2 (l.leafCount + r.leafCount + 2) + 47)
      have hmul : (h + 1) * (192 * Nat.log 2 (l.leafCount + r.leafCount + 2) + 47) =
          h * (192 * Nat.log 2 (l.leafCount + r.leafCount + 2) + 47) +
            (192 * Nat.log 2 (l.leafCount + r.leafCount + 2) + 47) := Nat.succ_mul _ _
      omega
    · simp only [hle, ↓reduceIte]
      have hgt : l.maxLeaf.ltKey p := HullPoint.ltKey_of_not_leKey hle
      obtain ⟨hVr', hr'mem, hr'cnt, hr'h1, hr'h2, hvRec⟩ := ihr hVR
      set r' := (insertDyn p r HR).1
      set HR' := (insertDyn p r HR).2.1
      have hord' : ∀ a ∈ l.leaves, ∀ b ∈ r'.leaves, a.ltKey b := by
        intro a ha b hb
        rcases (hr'mem b).mp hb with rfl | hbr
        · rcases hVL.maxLeaf_spec.2 a ha with hlt | rfl
          · exact HullPoint.ltKey_trans hlt hgt
          · exact hgt
        · exact hord a ha b hbr
      obtain ⟨hVu', hu'L, hu'h1, hu'h2, hvBal⟩ :=
        balanceDyn_spec hVL hVr' (by omega) (by omega) hord'
      have hu'cnt : (balanceDyn l HL r' HR').1.leafCount ≤ l.leafCount + r.leafCount + 1 := by
        rw [← (balanceDyn l HL r' HR').1.length_leaves, hu'L, List.length_append,
          l.length_leaves, r'.length_leaves]
        omega
      have hvDown_le : unmergeHullsVisits info H ≤
          24 * Nat.log 2 (l.leafCount + r.leafCount + 2) + 6 :=
        hvDown.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 24
          (Nat.log_mono_right (by omega))) 6)
      have hvBal_le : (balanceDyn l HL r' HR').2.2 ≤
          168 * Nat.log 2 (l.leafCount + r.leafCount + 2) + 40 :=
        hvBal.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 168
          (Nat.log_mono_right (by omega))) 40)
      have hvRec_le : (insertDyn p r HR).2.2 ≤
          h * (192 * Nat.log 2 (l.leafCount + r.leafCount + 2) + 47) := by
        calc (insertDyn p r HR).2.2
            ≤ (r.height + 1) * (192 * Nat.log 2 (r.leafCount + 2) + 47) := hvRec
          _ ≤ h * (192 * Nat.log 2 (l.leafCount + r.leafCount + 2) + 47) :=
              Nat.mul_le_mul (by omega) (by omega)
      refine ⟨hVu', fun q ↦ by simp only [hu'L, leaves_branch, List.mem_append, hr'mem]; tauto,
        hu'cnt, by simp only [height_branch]; omega, by simp only [height_branch]; omega, ?_⟩
      simp only [height_branch, leafCount_branch]
      change unmergeHullsVisits info H + (insertDyn p r HR).2.2 + (balanceDyn l HL r' HR').2.2 + 1 ≤
        (h + 1) * (192 * Nat.log 2 (l.leafCount + r.leafCount + 2) + 47)
      have hmul : (h + 1) * (192 * Nat.log 2 (l.leafCount + r.leafCount + 2) + 47) =
          h * (192 * Nat.log 2 (l.leafCount + r.leafCount + 2) + 47) +
            (192 * Nat.log 2 (l.leafCount + r.leafCount + 2) + 47) := Nat.succ_mul _ _
      omega

/-- Erase point `p` from a nonempty outer tree `(u, H)`, returning `none` if `u` was the single
leaf `p`, otherwise `some (u', H')`, together with total node visits. -/
@[expose] def eraseDyn (p : HullPoint ι) :
    DynNode ι → HullBST ι → Option (DynNode ι × HullBST ι) × ℕ
  | .leaf q, H =>
      if p = q then (none, 1) else (some (.leaf q, H), 1)
  | .branch _ _ info l r, H =>
      let (HL, HR) := unmergeHulls info H
      let vDown := unmergeHullsVisits info H
      if p.leKey l.maxLeaf then
        match eraseDyn p l HL with
        | (none, vRec) => (some (r, HR), vDown + vRec + 1)
        | (some (l', HL'), vRec) =>
            let (u', H', vBal) := balanceDyn l' HL' r HR
            (some (u', H'), vDown + vRec + vBal + 1)
      else
        match eraseDyn p r HR with
        | (none, vRec) => (some (l, HL), vDown + vRec + 1)
        | (some (r', HR'), vRec) =>
            let (u', H', vBal) := balanceDyn l HL r' HR'
            (some (u', H'), vDown + vRec + vBal + 1)

/-- Contract of `eraseDyn`: preserves `ValidWith`, removes `p` cleanly from `leaves`, shrinks
height by at most `1`, and pays at most
`(u.height + 1) * (192 * Nat.log 2 (u.leafCount + 1) + 47)` visits. -/
theorem eraseDyn_spec (p : HullPoint ι) {u : DynNode ι} {H : HullBST ι}
    (hu : ValidWith u H) :
    let res := eraseDyn p u H
    (match res.1 with
     | none => u.leaves = [p]
     | some (u', H') =>
         ValidWith u' H' ∧
         (∀ q, q ∈ u'.leaves ↔ q ∈ u.leaves ∧ q ≠ p) ∧
         u'.leafCount ≤ u.leafCount ∧
         u.height ≤ u'.height + 1 ∧
         u'.height ≤ u.height) ∧
    res.2 ≤ (u.height + 1) * (192 * Nat.log 2 (u.leafCount + 1) + 47) := by
  induction u generalizing H with
  | leaf q =>
    unfold eraseDyn
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, leaves_leaf, height_leaf, leafCount_leaf]; exact ⟨trivial, by omega⟩
    · simp only [hpq, ↓reduceIte]
      refine ⟨⟨hu, fun x ↦ ?_, le_rfl, by simp only [height_leaf]; omega, le_rfl⟩, by simp⟩
      simp only [leaves, List.mem_singleton]
      exact ⟨fun h ↦ ⟨h, fun heq ↦ hpq (heq.symm.trans h)⟩, fun h ↦ h.1⟩
  | branch h m info l r ihl ihr =>
    unfold eraseDyn
    dsimp only
    obtain ⟨hVL, hVR, hvDown⟩ := unmergeBranch_spec hu
    obtain ⟨_, _, hh_eq, hlr, hrl, _, hord, _, _, _, _, _⟩ := hu
    set HL := (unmergeHulls info H).1
    set HR := (unmergeHulls info H).2
    have hlogL : Nat.log 2 (l.leafCount + 1) ≤ Nat.log 2 (l.leafCount + r.leafCount + 1) :=
      Nat.log_mono_right (by omega)
    have hlogR : Nat.log 2 (r.leafCount + 1) ≤ Nat.log 2 (l.leafCount + r.leafCount + 1) :=
      Nat.log_mono_right (by omega)
    by_cases hle : p.leKey l.maxLeaf
    · simp only [hle, ↓reduceIte]
      have hp_not_r : p ∉ r.leaves := fun hpr ↦ by
        rcases hle with hlt | rfl
        · exact HullPoint.ltKey_asymm hlt (hord l.maxLeaf hVL.maxLeaf_spec.1 p hpr)
        · exact HullPoint.ltKey_irrefl _ (hord l.maxLeaf hVL.maxLeaf_spec.1 l.maxLeaf hpr)
      obtain ⟨hrec, hvRec⟩ := ihl hVL
      cases hEq : eraseDyn p l HL with
      | mk opt vRec =>
        rw [hEq] at hrec hvRec
        have hvRec_le : vRec ≤ h * (192 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 47) :=
          hvRec.trans (Nat.mul_le_mul (by omega) (by omega))
        cases opt with
        | none =>
          dsimp only at hrec
          have hl_h0 : l.height = 0 := by
            cases l with
            | leaf _ => rfl
            | branch lh lm linfo ll lr =>
              have hlen : (DynNode.branch lh lm linfo ll lr).leaves.length = 1 := by rw [hrec]; rfl
              rw [length_leaves] at hlen; simp only [leafCount_branch] at hlen
              have := ll.leafCount_pos; have := lr.leafCount_pos; omega
          refine ⟨⟨hVR, fun q ↦ ?_, by simp only [leafCount_branch]; omega,
            by simp only [height_branch]; omega, by simp only [height_branch]; omega⟩, ?_⟩
          · simp only [leaves_branch, List.mem_append, hrec, List.mem_singleton]
            exact ⟨fun hq ↦ ⟨Or.inr hq, fun hEq ↦ hp_not_r (hEq ▸ hq)⟩,
              fun ⟨h1, hne⟩ ↦ h1.resolve_left hne⟩
          · simp only [height_branch, leafCount_branch]
            have hmul : (h + 1) * (192 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 47) =
                h * (192 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 47) +
                  (192 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 47) := Nat.succ_mul _ _
            omega
        | some pair =>
          rcases pair with ⟨l', HL'⟩
          dsimp only at hrec
          obtain ⟨hVl', hl'mem, hl'cnt, hl'h1, hl'h2⟩ := hrec
          have hord' : ∀ a ∈ l'.leaves, ∀ b ∈ r.leaves, a.ltKey b := fun a ha b hb ↦
            hord a ((hl'mem a).mp ha).1 b hb
          obtain ⟨hVu', hu'L, hu'h1, hu'h2, hvBal⟩ :=
            balanceDyn_spec hVl' hVR (by omega) (by omega) hord'
          have hu'cnt : (balanceDyn l' HL' r HR).1.leafCount ≤ l.leafCount + r.leafCount := by
            rw [← (balanceDyn l' HL' r HR).1.length_leaves, hu'L, List.length_append,
              l'.length_leaves, r.length_leaves]
            omega
          have hvBal_le : (balanceDyn l' HL' r HR).2.2 ≤
              168 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 40 :=
            hvBal.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 168
              (Nat.log_mono_right (by omega))) 40)
          dsimp only
          refine ⟨⟨hVu', fun q ↦ ?_, hu'cnt,
            by simp only [height_branch]; omega, by simp only [height_branch]; omega⟩, ?_⟩
          · simp only [hu'L, leaves_branch, List.mem_append, hl'mem]
            constructor
            · rintro (⟨h1, h2⟩ | h1)
              · exact ⟨Or.inl h1, h2⟩
              · exact ⟨Or.inr h1, fun hEq ↦ hp_not_r (hEq ▸ h1)⟩
            · rintro ⟨h1 | h1, h2⟩
              · exact Or.inl ⟨h1, h2⟩
              · exact Or.inr h1
          · simp only [height_branch, leafCount_branch]
            change unmergeHullsVisits info H + vRec + (balanceDyn l' HL' r HR).2.2 + 1 ≤
              (h + 1) * (192 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 47)
            have hmul : (h + 1) * (192 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 47) =
                h * (192 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 47) +
                  (192 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 47) := Nat.succ_mul _ _
            omega
    · simp only [hle, ↓reduceIte]
      have hp_not_l : p ∉ l.leaves := fun hpl ↦ hle (hVL.maxLeaf_spec.2 p hpl)
      obtain ⟨hrec, hvRec⟩ := ihr hVR
      cases hEq : eraseDyn p r HR with
      | mk opt vRec =>
        rw [hEq] at hrec hvRec
        have hvRec_le : vRec ≤ h * (192 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 47) :=
          hvRec.trans (Nat.mul_le_mul (by omega) (by omega))
        cases opt with
        | none =>
          dsimp only at hrec
          have hr_h0 : r.height = 0 := by
            cases r with
            | leaf _ => rfl
            | branch rh rm rinfo rl rr =>
              have hlen : (DynNode.branch rh rm rinfo rl rr).leaves.length = 1 := by rw [hrec]; rfl
              rw [length_leaves] at hlen; simp only [leafCount_branch] at hlen
              have := rl.leafCount_pos; have := rr.leafCount_pos; omega
          refine ⟨⟨hVL, fun q ↦ ?_, by simp only [leafCount_branch]; omega,
            by simp only [height_branch]; omega, by simp only [height_branch]; omega⟩, ?_⟩
          · simp only [leaves_branch, List.mem_append, hrec, List.mem_singleton]
            exact ⟨fun hq ↦ ⟨Or.inl hq, fun hEq ↦ hp_not_l (hEq ▸ hq)⟩,
              fun ⟨h1, hne⟩ ↦ h1.resolve_right hne⟩
          · simp only [height_branch, leafCount_branch]
            have hmul : (h + 1) * (192 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 47) =
                h * (192 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 47) +
                  (192 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 47) := Nat.succ_mul _ _
            omega
        | some pair =>
          rcases pair with ⟨r', HR'⟩
          dsimp only at hrec
          obtain ⟨hVr', hr'mem, hr'cnt, hr'h1, hr'h2⟩ := hrec
          have hord' : ∀ a ∈ l.leaves, ∀ b ∈ r'.leaves, a.ltKey b := fun a ha b hb ↦
            hord a ha b ((hr'mem b).mp hb).1
          obtain ⟨hVu', hu'L, hu'h1, hu'h2, hvBal⟩ :=
            balanceDyn_spec hVL hVr' (by omega) (by omega) hord'
          have hu'cnt : (balanceDyn l HL r' HR').1.leafCount ≤ l.leafCount + r.leafCount := by
            rw [← (balanceDyn l HL r' HR').1.length_leaves, hu'L, List.length_append,
              l.length_leaves, r'.length_leaves]
            omega
          have hvBal_le : (balanceDyn l HL r' HR').2.2 ≤
              168 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 40 :=
            hvBal.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 168
              (Nat.log_mono_right (by omega))) 40)
          dsimp only
          refine ⟨⟨hVu', fun q ↦ ?_, hu'cnt,
            by simp only [height_branch]; omega, by simp only [height_branch]; omega⟩, ?_⟩
          · simp only [hu'L, leaves_branch, List.mem_append, hr'mem]
            constructor
            · rintro (h1 | ⟨h1, h2⟩)
              · exact ⟨Or.inl h1, fun hEq ↦ hp_not_l (hEq ▸ h1)⟩
              · exact ⟨Or.inr h1, h2⟩
            · rintro ⟨h1 | h1, h2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨h1, h2⟩
          · simp only [height_branch, leafCount_branch]
            change unmergeHullsVisits info H + vRec + (balanceDyn l HL r' HR').2.2 + 1 ≤
              (h + 1) * (192 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 47)
            have hmul : (h + 1) * (192 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 47) =
                h * (192 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 47) +
                  (192 * Nat.log 2 (l.leafCount + r.leafCount + 1) + 47) := Nat.succ_mul _ _
            omega

end ValidTheory

end DynNode

/-! ### Top-Level `DynamicHull` API (`insert`, `erase`, `update`, `queryBest`) -/

/-- Dynamic lower-right convex hull supporting `O(log² n)` point insert/erase/update and
`O(log n)` fractional-objective queries (`main.tex:415-452, 560-573`). -/
inductive DynamicHull (ι : Type*) where
  /-- Empty point set. -/
  | empty : DynamicHull ι
  /-- Nonempty point set storing outer leaf-oriented AVL tree `root` and root hull `hull`. -/
  | nonempty (root : DynNode ι) (hull : HullBST ι) : DynamicHull ι

namespace DynamicHull

variable {ι : Type*} [LinearOrder ι]

/-- List of all points stored in the dynamic hull. -/
@[expose] def points : DynamicHull ι → List (HullPoint ι)
  | .empty => []
  | .nonempty u _ => u.leaves

omit [LinearOrder ι] in
/-- The empty `DynamicHull` stores the empty point list. -/
@[simp] theorem points_empty : (empty : DynamicHull ι).points = [] := rfl

/-- Number of points stored in the dynamic hull. -/
@[expose] def size : DynamicHull ι → ℕ
  | .empty => 0
  | .nonempty u _ => u.leafCount

omit [LinearOrder ι] in
/-- `d.points.length = d.size`. -/
@[simp] theorem length_points (d : DynamicHull ι) : d.points.length = d.size := by
  cases d with
  | empty => rfl
  | nonempty u _ => exact u.length_leaves

/-- Structural invariant of `DynamicHull`. -/
def Valid : DynamicHull ι → Prop
  | .empty => True
  | .nonempty u H => u.ValidWith H

/-- On a valid `DynamicHull`, `d.size = d.points.toFinset.card`. -/
theorem Valid.size_eq_card_toFinset {d : DynamicHull ι} (hd : d.Valid) :
    d.size = d.points.toFinset.card := by
  cases d with
  | empty => rfl
  | nonempty u H =>
    rw [size, points, ← u.length_leaves, List.toFinset_card_of_nodup hd.leaves_nodup]

/-- `empty` is valid. -/
theorem valid_empty : Valid (.empty : DynamicHull ι) := trivial

/-- Insert a point `p`, returning `(newHull, visits)`. -/
@[expose] def insert (p : HullPoint ι) : DynamicHull ι → DynamicHull ι × ℕ
  | .empty => (.nonempty (.leaf p) (HullBST.singleton p), 1)
  | .nonempty u H =>
      let (u', H', vis) := DynNode.insertDyn p u H
      (.nonempty u' H', vis)

/-- Erase a point `p`, returning `(newHull, visits)`. -/
@[expose] def erase (p : HullPoint ι) : DynamicHull ι → DynamicHull ι × ℕ
  | .empty => (.empty, 1)
  | .nonempty u H =>
      match DynNode.eraseDyn p u H with
      | (none, vis) => (.empty, vis)
      | (some (u', H'), vis) => (.nonempty u' H', vis)

/-- Replace `oldP` by `newP` via `erase` followed by `insert`, returning `(newHull, visits)`. -/
@[expose] def update (oldP newP : HullPoint ι) (d : DynamicHull ι) : DynamicHull ι × ℕ :=
  let (d1, v1) := erase oldP d
  let (d2, v2) := insert newP d1
  (d2, v1 + v2)

/-- Query a point maximizing `(m + p.x) / (n + p.y)` via `O(log n)` binary search on the root
lower-right convex hull (`main.tex:560`). -/
@[expose] def queryBest (m n : ℚ) : DynamicHull ι → Option (HullPoint ι) × ℕ
  | .empty => (none, 1)
  | .nonempty _ H => (HullBST.binarySearchHull H m n, HullBST.binarySearchHullVisits H m n)

/-- **Contract of `DynamicHull.insert`**: preserves `Valid`, inserts `p` into `points.toFinset`,
and runs in `≤ 400 * (Nat.log 2 (d.size + 2) + 1) ^ 2` visits. -/
theorem insert_spec (p : HullPoint ι) {d : DynamicHull ι} (hd : d.Valid) :
    let res := insert p d
    res.1.Valid ∧
    res.1.points.toFinset = Insert.insert p d.points.toFinset ∧
    res.1.size ≤ d.size + 1 ∧
    res.2 ≤ 400 * (Nat.log 2 (d.size + 2) + 1) ^ 2 := by
  cases d with
  | empty =>
    refine ⟨⟨HullBST.valid_singleton p, HullBST.toList_singleton p⟩, by simp [insert, points],
      by simp [insert, size], ?_⟩
    have : 1 ≤ (Nat.log 2 (0 + 2) + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
    dsimp only [insert, size]; omega
  | nonempty u H =>
    obtain ⟨hVu', hmem, hcnt, _, _, hvis⟩ := DynNode.insertDyn_spec p hd
    have hh_le : u.height ≤ 2 * Nat.log 2 (u.leafCount + 2) :=
      hd.height_le_two_mul_log.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
    refine ⟨hVu', ?_, hcnt, ?_⟩
    · ext q; simp only [insert, points, List.mem_toFinset, Finset.mem_insert, hmem]
    · dsimp only [insert, size]
      set L := Nat.log 2 (u.leafCount + 2)
      have h1 : (u.height + 1) * (192 * L + 47) ≤ (2 * L + 1) * (192 * L + 47) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 * L + 1) * (192 * L + 47) ≤ 400 * (L + 1) ^ 2 := by
        have hsq : 400 * (L + 1) ^ 2 = 400 * L * L + 800 * L + 400 := by ring
        have hlhs : (2 * L + 1) * (192 * L + 47) = 384 * L * L + 286 * L + 47 := by ring
        have hLL : 384 * L * L ≤ 400 * L * L :=
          Nat.mul_le_mul_right L (Nat.mul_le_mul_right L (by omega))
        omega
      exact hvis.trans (h1.trans h2)

/-- **Contract of `DynamicHull.erase`**: preserves `Valid`, erases `p` from `points.toFinset`,
and runs in `≤ 400 * (Nat.log 2 (d.size + 1) + 1) ^ 2` visits. -/
theorem erase_spec (p : HullPoint ι) {d : DynamicHull ι} (hd : d.Valid) :
    let res := erase p d
    res.1.Valid ∧
    res.1.points.toFinset = d.points.toFinset.erase p ∧
    res.1.size ≤ d.size ∧
    res.2 ≤ 400 * (Nat.log 2 (d.size + 1) + 1) ^ 2 := by
  cases d with
  | empty =>
    refine ⟨trivial, by simp [erase, points], le_rfl, ?_⟩
    have : 1 ≤ (Nat.log 2 (0 + 1) + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
    dsimp only [erase, size]; omega
  | nonempty u H =>
    obtain ⟨hspec, hvis⟩ := DynNode.eraseDyn_spec p hd
    have hh_le : u.height ≤ 2 * Nat.log 2 (u.leafCount + 1) :=
      hd.height_le_two_mul_log.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
    have hvis_bound : (DynNode.eraseDyn p u H).2 ≤ 400 * (Nat.log 2 (u.leafCount + 1) + 1) ^ 2 := by
      set L := Nat.log 2 (u.leafCount + 1)
      have h1 : (u.height + 1) * (192 * L + 47) ≤ (2 * L + 1) * (192 * L + 47) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 * L + 1) * (192 * L + 47) ≤ 400 * (L + 1) ^ 2 := by
        have hsq : 400 * (L + 1) ^ 2 = 400 * L * L + 800 * L + 400 := by ring
        have hlhs : (2 * L + 1) * (192 * L + 47) = 384 * L * L + 286 * L + 47 := by ring
        have hLL : 384 * L * L ≤ 400 * L * L :=
          Nat.mul_le_mul_right L (Nat.mul_le_mul_right L (by omega))
        omega
      exact hvis.trans (h1.trans h2)
    dsimp only [erase, size]
    cases hEq : DynNode.eraseDyn p u H with
    | mk opt vis =>
      rw [hEq] at hspec hvis_bound
      cases opt with
      | none =>
        dsimp only at hspec
        refine ⟨trivial, ?_, Nat.zero_le _, hvis_bound⟩
        ext q; simp [points, hspec]
      | some pair =>
        rcases pair with ⟨u', H'⟩
        obtain ⟨hVu', hmem, hcnt, _, _⟩ := hspec
        refine ⟨hVu', ?_, hcnt, hvis_bound⟩
        ext q; simp only [points, List.mem_toFinset, Finset.mem_erase, hmem]; tauto

/-- **Contract of `DynamicHull.update`**: preserves `Valid`, replaces `oldP` by `newP`, and runs in
`≤ 800 * (Nat.log 2 (d.size + 2) + 1) ^ 2` visits. -/
theorem update_spec (oldP newP : HullPoint ι) {d : DynamicHull ι} (hd : d.Valid) :
    let res := update oldP newP d
    res.1.Valid ∧
    res.1.points.toFinset = Insert.insert newP (d.points.toFinset.erase oldP) ∧
    res.1.size ≤ d.size + 1 ∧
    res.2 ≤ 800 * (Nat.log 2 (d.size + 2) + 1) ^ 2 := by
  obtain ⟨hV1, hP1, hS1, hVis1⟩ := erase_spec oldP hd
  obtain ⟨hV2, hP2, hS2, hVis2⟩ := insert_spec newP hV1
  have hlog1 : Nat.log 2 (d.size + 1) ≤ Nat.log 2 (d.size + 2) := Nat.log_mono_right (by omega)
  have hlog2 : Nat.log 2 ((erase oldP d).1.size + 2) ≤ Nat.log 2 (d.size + 2) :=
    Nat.log_mono_right (by omega)
  have hsq1 : (Nat.log 2 (d.size + 1) + 1) ^ 2 ≤ (Nat.log 2 (d.size + 2) + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hsq2 : (Nat.log 2 ((erase oldP d).1.size + 2) + 1) ^ 2 ≤
      (Nat.log 2 (d.size + 2) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  dsimp only [update]
  exact ⟨hV2, by simpa only [hP1] using hP2, by omega, by omega⟩

/-- **Optimality of `DynamicHull.queryBest` (`main.tex:560`, Theorem 4 + Lemma 2)**: on any
nonempty valid `DynamicHull` with `0 ≤ n`, `∀ p ∈ d.points, 0 ≤ p.y`, `0 ≤ m + p.x`, and
`0 < n + p.y`, `queryBest m n d` returns `some pStar` with `pStar ∈ d.points` maximizing
`(m + p.x) / (n + p.y)` over ALL `p ∈ d.points` in `≤ 2 * Nat.log 2 (d.size + 1)` visits! -/
theorem queryBest_spec {d : DynamicHull ι} (hd : d.Valid) (hne : d.points ≠ [])
    {m n : ℚ} (hn : (0 : ℝ) ≤ (n : ℝ))
    (hnonneg : ∀ p ∈ d.points, (0 : ℝ) ≤ (p.y : ℝ))
    (hnum : ∀ p ∈ d.points, (0 : ℝ) ≤ (m : ℝ) + (p.x : ℝ))
    (hden : ∀ p ∈ d.points, (0 : ℝ) < (n : ℝ) + (p.y : ℝ)) :
    ∃ pStar ∈ d.points,
      (queryBest m n d).1 = some pStar ∧
      (∀ p ∈ d.points,
        ((m : ℝ) + (p.x : ℝ)) / ((n : ℝ) + (p.y : ℝ)) ≤
          ((m : ℝ) + (pStar.x : ℝ)) / ((n : ℝ) + (pStar.y : ℝ))) ∧
      (queryBest m n d).2 ≤ 2 * Nat.log 2 (d.size + 1) := by
  cases d with
  | empty => exact absurd rfl hne
  | nonempty u H =>
    obtain ⟨hhull, hHne⟩ := hd.isHullOf
    obtain ⟨pStar, hpStar_H, hret, hopt_H, hvis⟩ := HullBST.binarySearchHull_spec hhull.1 hHne hn
      (fun p hp ↦ hnonneg p (hhull.2.1 p hp)) (fun p hp ↦ hden p (hhull.2.1 p hp))
    have hpStar_u : pStar ∈ u.leaves := hhull.2.1 pStar hpStar_H
    -- Lift optimality from the hull `H.toList` to ALL stored points `u.leaves` via Theorem 4!
    have hopt_all : ∀ p ∈ u.leaves,
        ((m : ℝ) + (p.x : ℝ)) / ((n : ℝ) + (p.y : ℝ)) ≤
          ((m : ℝ) + (pStar.x : ℝ)) / ((n : ℝ) + (pStar.y : ℝ)) := by
      intro p hp
      have hPne : (hullCoordSet u.leaves).Nonempty :=
        ⟨p.toProd, mem_hullCoordSet.mpr ⟨p, hp, rfl⟩⟩
      have hpos_all : ∀ q ∈ hullCoordSet u.leaves,
          (0 : ℝ) ≤ (m : ℝ) + q.1 ∧ (0 : ℝ) < (n : ℝ) + q.2 := by
        intro q hq
        obtain ⟨w, hw, rfl⟩ := mem_hullCoordSet.mp hq
        exact ⟨hnum w hw, hden w hw⟩
      have hsup := optimal_on_convex_hull_general hhull.2.2 hPne hpos_all
      have hp_le : ((m : ℝ) + (p.x : ℝ)) / ((n : ℝ) + (p.y : ℝ)) ≤
          (hullCoordSet H.toList).sup' (hhull.2.2.nonempty hPne)
            (fun q ↦ ((m : ℝ) + q.1) / ((n : ℝ) + q.2)) := by
        rw [← hsup]
        exact Finset.le_sup' (fun q : ℝ × ℝ ↦ ((m : ℝ) + q.1) / ((n : ℝ) + q.2))
          (mem_hullCoordSet.mpr ⟨p, hp, rfl⟩)
      exact hp_le.trans (Finset.sup'_le _ _ fun q hq ↦ by
        obtain ⟨w, hw_H, rfl⟩ := mem_hullCoordSet.mp hq
        exact hopt_H w hw_H)
    have hvis_u : HullBST.binarySearchHullVisits H m n ≤ 2 * Nat.log 2 (u.leafCount + 1) := by
      have hsz : H.size ≤ u.leafCount := by rw [← HullBST.length_toList]; exact hd.hull_length_le
      exact hvis.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
    exact ⟨pStar, hpStar_u, hret, hopt_all, hvis_u⟩

end DynamicHull

end Papers.arxiv_2210_10583
