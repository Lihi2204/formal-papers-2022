module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Armon, "A proof of the $\frac{n!}{2}$
   conjecture for hook shapes", arXiv:2203.15146 (v2), https://arxiv.org/abs/2203.15146.
   Original paper copyright (c) 2022 Sam Armon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.OrderDual
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.TakeWhile

/-!
# Foata-Like Arm and Leg Rearrangement Maps on Words

This file formalizes under standard Lean axioms the Foata-like word rearrangement maps
$\mathsf{arm}_u$ and $\mathsf{leg}_v$, their domain predicates $\mathcal{A}_u$ and $\mathcal{L}_v$,
vertical-bar block decompositions, order-dual reversal symmetry, worked examples, and per-element
row and column inversion multiplicity identities over arbitrary linearly ordered alphabets.

## Main declarations

* `Papers.arxiv_2203_15146.IsArmWord`, `Papers.arxiv_2203_15146.armWordSet`,
  `Papers.arxiv_2203_15146.IsLegWord`, `Papers.arxiv_2203_15146.legWordSet`: domain predicates
  $\mathcal{A}_u$ and $\mathcal{L}_v$ and order-dual reversal symmetry
  `isLegWord_iff_isArmWord_reverse_orderDual`.
* `Papers.arxiv_2203_15146.armMap`, `Papers.arxiv_2203_15146.firstGt`,
  `Papers.arxiv_2203_15146.head_armMap`, `Papers.arxiv_2203_15146.armMap_example`: the map
  $\mathsf{arm}_u$, block-shuffle equivalence (`armMap_eq_armBarBlocks_shuffle`), permutation
  invariance (`armMap_perm`), first-letter formula, and worked arm example.
* `Papers.arxiv_2203_15146.legMap`, `Papers.arxiv_2203_15146.lastLt`,
  `Papers.arxiv_2203_15146.legMap_eq_reverse_armMap_orderDual`,
  `Papers.arxiv_2203_15146.getLast_legMap_lt`, `Papers.arxiv_2203_15146.legMap_example`: the
  map $\mathsf{leg}_v$, block-shuffle equivalence (`legMap_eq_legBarBlocks_shuffle`), order-dual
  reversal duality with `armMap`, last-letter bound, and worked leg example.
* `Papers.arxiv_2203_15146.wordRowInv`, `Papers.arxiv_2203_15146.wordRowInvCount`,
  `Papers.arxiv_2203_15146.wordColInv`, `Papers.arxiv_2203_15146.wordColInvCount`,
  `Papers.arxiv_2203_15146.wordRowInvCount_armMap_eq_cons`,
  `Papers.arxiv_2203_15146.wordColInvCount_cons_legMap_eq`: word row/column inversions and exact
  per-element multiplicity identities under $\mathsf{arm}_u$ and $\mathsf{leg}_v$.

## Source correspondence

* Section 4 (lines 356–478 of `half-n-fact-hooks-short.tex`, `arXiv:2203.15146v2`):
  $\mathcal{W}$, $\mathcal{A}_u$, $\mathsf{arm}_u$, Example 4.1 (`armMap_example`), $\mathcal{L}_v$,
  $\mathsf{leg}_v$, and Example 4.2 (`legMap_example`).
* Section 4, proof of Theorem 4.2 (lines 539–575, Equations (2) and (3)): per-element row and column
  inversion multiplicity preservation (`wordRowInvCount_armMap_eq_cons`,
  `wordColInvCount_cons_legMap_eq`).

## Formalization Notes

Equations (2) and (3) of Theorem 4.2 write set-builder notation while the immediately following
proof (lines 550–574) establishes and uses exact per-element multiplicity equality so all $y_r$ and
$x_d$ exponents agree; both multiplicity and support-set equalities are proved below.
-/

public section

namespace Papers.arxiv_2203_15146

/-! ### 1. Arm and Leg Word Domains ($\mathcal{A}_u$ and $\mathcal{L}_v$) -/

private theorem getLast_append_right {α : Type*} {l₁ l₂ : List α} (h₂ : l₂ ≠ [])
    (h : l₁ ++ l₂ ≠ []) : (l₁ ++ l₂).getLast h = l₂.getLast h₂ := by
  induction l₁ with
  | nil => rfl
  | cons a as ih =>
    have has : as ++ l₂ ≠ [] := by simp [h₂]
    simp only [List.cons_append]; rw [List.getLast_cons has, ih has]

private theorem head_congr' {α : Type*} {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (h : l₁ = l₂) : l₁.head h₁ = l₂.head h₂ := by subst h; rfl

private theorem length_dropWhile_le_self {α : Type*} {p : α → Bool} (l : List α) :
    (l.dropWhile p).length ≤ l.length := by
  have h := congrArg List.length (List.takeWhile_append_dropWhile (p := p) (l := l))
  rw [List.length_append] at h; omega

private theorem takeWhile_append_of_forall_of_head_not {α : Type*} {p : α → Bool} {l₁ l₂ : List α}
    (hl₁ : ∀ x ∈ l₁, p x = true) (hl₂ : ∀ h : l₂ ≠ [], p (l₂.head h) = false) :
    (l₁ ++ l₂).takeWhile p = l₁ := by
  induction l₁ with
  | nil => cases l₂ with
    | nil => simp
    | cons y ys => have hy : p y = false := hl₂ (List.cons_ne_nil y ys); simp [hy]
  | cons x xs ih =>
    simp [hl₁ x List.mem_cons_self, ih (fun y hy ↦ hl₁ y (List.mem_cons_of_mem x hy))]

private theorem dropWhile_append_of_forall_of_head_not {α : Type*} {p : α → Bool} {l₁ l₂ : List α}
    (hl₁ : ∀ x ∈ l₁, p x = true) (hl₂ : ∀ h : l₂ ≠ [], p (l₂.head h) = false) :
    (l₁ ++ l₂).dropWhile p = l₂ := by
  induction l₁ with
  | nil => cases l₂ with
    | nil => simp
    | cons y ys => have hy : p y = false := hl₂ (List.cons_ne_nil y ys); simp [hy]
  | cons x xs ih =>
    simp [hl₁ x List.mem_cons_self, ih (fun y hy ↦ hl₁ y (List.mem_cons_of_mem x hy))]

private theorem head_dropWhile_eq_false {α : Type*} {p : α → Bool} {l : List α}
    (hne : l.dropWhile p ≠ []) : p ((l.dropWhile p).head hne) = false := by
  induction l with
  | nil => simp at hne
  | cons x xs ih =>
    by_cases hx : p x = true
    · simp only [List.dropWhile_cons, hx, ↓reduceIte] at hne ⊢; exact ih hne
    · simp only [Bool.not_eq_true] at hx; simp [hx]

private theorem dropWhile_eq_nil_of_takeWhile_eq_nil {α : Type*} {p : α → Bool} {l : List α}
    (ht : l.takeWhile p = []) (hd : ∀ h : l ≠ [], p (l.head h) = true) : l = [] := by
  cases l with
  | nil => rfl
  | cons x xs => have hx : p x = true := hd (List.cons_ne_nil x xs); simp [hx] at ht

private theorem no_bar_of_append {α : Type*} {P Q : α → Prop} {A C : List α}
    (hA : ∀ a ∈ A, ¬ P a) (hC : ∀ c ∈ C, ¬ Q c) :
    ∀ l₁ x y l₂, A ++ C = l₁ ++ x :: y :: l₂ → ¬ (P x ∧ Q y) := by
  induction A with
  | nil =>
    intro l₁ x y l₂ heq ⟨_, hy⟩; simp only [List.nil_append] at heq; rw [heq] at hC
    exact hC y (List.mem_append_right _ (List.mem_cons_of_mem x List.mem_cons_self)) hy
  | cons a as ih =>
    intro l₁ x y l₂ heq; cases l₁ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact fun ⟨hPx, _⟩ ↦ hA a List.mem_cons_self (heq.1 ▸ hPx)
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      exact ih (fun a' ha' ↦ hA a' (List.mem_cons_of_mem a ha')) bs x y l₂ heq.2

section Domains
variable {α : Type*} [LinearOrder α]

/-- Domain predicate $\mathcal{A}_u$: words avoiding $u$ that are nonempty and end with $> u$. -/
@[expose] def IsArmWord (u : α) (w : List α) : Prop := u ∉ w ∧ ∃ hw : w ≠ [], u < w.getLast hw

/-- Unfolding equation for `IsArmWord`. -/
theorem isArmWord_def (u : α) (w : List α) :
    IsArmWord u w = (u ∉ w ∧ ∃ hw : w ≠ [], u < w.getLast hw) := rfl

@[simp, grind =] theorem isArmWord_iff {u : α} {w : List α} :
    IsArmWord u w ↔ u ∉ w ∧ ∃ hw : w ≠ [], u < w.getLast hw := Iff.rfl

/-- An arm word is nonempty. -/
theorem IsArmWord.ne_nil {u : α} {w : List α} (hw : IsArmWord u w) : w ≠ [] := hw.2.choose
/-- The last entry of an arm word with pivot $u$ is $> u$. -/
theorem IsArmWord.lt_getLast {u : α} {w : List α} (hw : IsArmWord u w) :
    u < w.getLast hw.ne_nil := hw.2.choose_spec
/-- Every letter of an arm word with pivot $u$ is either $< u$ or $> u$. -/
theorem IsArmWord.lt_or_gt_of_mem {u x : α} {w : List α} (hw : IsArmWord u w) (hx : x ∈ w) :
    x < u ∨ u < x := lt_or_gt_of_ne (fun h ↦ hw.1 (h ▸ hx))
/-- The empty word does not satisfy `IsArmWord u`. -/
theorem not_isArmWord_nil (u : α) : ¬ IsArmWord u [] := by simp

/-- Any nonempty suffix of an arm word with pivot $u$ is again an arm word with pivot $u$. -/
theorem IsArmWord.of_suffix {u : α} {s w : List α} (hw : IsArmWord u w) (hs : s ≠ [])
    (hsuff : s <:+ w) : IsArmWord u s := by
  refine ⟨fun hu ↦ hw.1 (hsuff.subset hu), hs, ?_⟩
  rcases hsuff with ⟨pref, rfl⟩; exact getLast_append_right hs hw.ne_nil ▸ hw.lt_getLast

/-- Domain predicate $\mathcal{L}_v$: words avoiding $v$ that are nonempty and start with $< v$. -/
@[expose] def IsLegWord (v : α) (w : List α) : Prop := v ∉ w ∧ ∃ hw : w ≠ [], w.head hw < v

/-- Unfolding equation for `IsLegWord`. -/
theorem isLegWord_def (v : α) (w : List α) :
    IsLegWord v w = (v ∉ w ∧ ∃ hw : w ≠ [], w.head hw < v) := rfl

@[simp, grind =] theorem isLegWord_iff {v : α} {w : List α} :
    IsLegWord v w ↔ v ∉ w ∧ ∃ hw : w ≠ [], w.head hw < v := Iff.rfl

/-- A leg word is nonempty. -/
theorem IsLegWord.ne_nil {v : α} {w : List α} (hw : IsLegWord v w) : w ≠ [] := hw.2.choose
/-- The first entry of a leg word with pivot $v$ is $< v$. -/
theorem IsLegWord.head_lt {v : α} {w : List α} (hw : IsLegWord v w) :
    w.head hw.ne_nil < v := hw.2.choose_spec
/-- Every letter of a leg word with pivot $v$ is either $< v$ or $> v$. -/
theorem IsLegWord.lt_or_gt_of_mem {v x : α} {w : List α} (hw : IsLegWord v w) (hx : x ∈ w) :
    x < v ∨ v < x := lt_or_gt_of_ne (fun h ↦ hw.1 (h ▸ hx))
/-- The empty word does not satisfy `IsLegWord v`. -/
theorem not_isLegWord_nil (v : α) : ¬ IsLegWord v [] := by simp

/-- Order-dual reversal duality between leg words and arm words. -/
theorem isLegWord_iff_isArmWord_reverse_orderDual {v : α} {w : List α} :
    IsLegWord v w ↔ IsArmWord (OrderDual.toDual v) (w.reverse.map OrderDual.toDual) := by
  simp only [isLegWord_iff, isArmWord_iff, List.mem_map, List.mem_reverse,
    OrderDual.toDual.injective.eq_iff, exists_eq_right, ne_eq, List.map_eq_nil_iff,
    List.reverse_eq_nil_iff]
  refine and_congr_right' ⟨fun ⟨hw, hlt⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, hlt⟩ ↦ ⟨hw, ?_⟩⟩
  · rw [List.getLast_map (f := OrderDual.toDual), List.getLast_reverse]
    exact OrderDual.toDual_lt_toDual.mpr hlt
  · rw [List.getLast_map (f := OrderDual.toDual), List.getLast_reverse] at hlt
    exact OrderDual.toDual_lt_toDual.mp hlt

/-- Set $\mathcal{A}_u \subseteq \mathcal{W}$ of natural-number arm words for pivot $u$. -/
def armWordSet (u : ℕ) : Set (List ℕ) := {w | IsArmWord u w}
/-- Unfolding equation for `armWordSet`. -/
theorem armWordSet_def (u : ℕ) : armWordSet u = {w | IsArmWord u w} := by rfl
@[simp, grind =] theorem mem_armWordSet_iff {u : ℕ} {w : List ℕ} :
    w ∈ armWordSet u ↔ IsArmWord u w := Iff.rfl

/-- Set $\mathcal{L}_v \subseteq \mathcal{W}$ of natural-number leg words for pivot $v$. -/
def legWordSet (v : ℕ) : Set (List ℕ) := {w | IsLegWord v w}
/-- Unfolding equation for `legWordSet`. -/
theorem legWordSet_def (v : ℕ) : legWordSet v = {w | IsLegWord v w} := by rfl
@[simp, grind =] theorem mem_legWordSet_iff {v : ℕ} {w : List ℕ} :
    w ∈ legWordSet v ↔ IsLegWord v w := Iff.rfl

end Domains

/-! ### 2. Extremal Witness Entries (`firstGt` and `lastLt`) -/

section ExtremalEntries
variable {α : Type*} [LinearOrder α]

/-- Filtering an arm word with pivot $u$ for entries $> u$ yields a nonempty list. -/
theorem filter_gt_ne_nil_of_isArmWord {u : α} {w : List α} (hw : IsArmWord u w) :
    w.filter (u < ·) ≠ [] := by
  intro hnil
  have hmem : w.getLast hw.ne_nil ∈ w.filter (u < ·) :=
    List.mem_filter.mpr ⟨List.getLast_mem hw.ne_nil, decide_eq_true hw.lt_getLast⟩
  rw [hnil] at hmem; simp at hmem

/-- Leftmost entry of an arm word $w \in \mathcal{A}_u$ strictly greater than $u$. -/
def firstGt (u : α) (w : List α) (hw : IsArmWord u w) : α :=
  (w.filter (u < ·)).head (filter_gt_ne_nil_of_isArmWord hw)
/-- Unfolding equation for `firstGt`. -/
theorem firstGt_def (u : α) (w : List α) (hw : IsArmWord u w) :
    firstGt u w hw = (w.filter (u < ·)).head (filter_gt_ne_nil_of_isArmWord hw) := by rfl
/-- `firstGt u w hw` is strictly greater than $u$. -/
theorem u_lt_firstGt {u : α} {w : List α} (hw : IsArmWord u w) : u < firstGt u w hw :=
  of_decide_eq_true (List.mem_filter.mp (List.head_mem (filter_gt_ne_nil_of_isArmWord hw))).2
/-- `firstGt u w hw` belongs to $w$. -/
theorem firstGt_mem {u : α} {w : List α} (hw : IsArmWord u w) : firstGt u w hw ∈ w :=
  (List.mem_filter.mp (List.head_mem (filter_gt_ne_nil_of_isArmWord hw))).1

/-- Filtering a leg word with pivot $v$ for entries $< v$ yields a nonempty list. -/
theorem filter_lt_ne_nil_of_isLegWord {v : α} {w : List α} (hw : IsLegWord v w) :
    w.filter (· < v) ≠ [] := by
  intro hnil
  have hmem : w.head hw.ne_nil ∈ w.filter (· < v) :=
    List.mem_filter.mpr ⟨List.head_mem hw.ne_nil, decide_eq_true hw.head_lt⟩
  rw [hnil] at hmem; simp at hmem

/-- Rightmost entry of a leg word $w \in \mathcal{L}_v$ strictly less than $v$. -/
def lastLt (v : α) (w : List α) (hw : IsLegWord v w) : α :=
  (w.filter (· < v)).getLast (filter_lt_ne_nil_of_isLegWord hw)
/-- Unfolding equation for `lastLt`. -/
theorem lastLt_def (v : α) (w : List α) (hw : IsLegWord v w) :
    lastLt v w hw = (w.filter (· < v)).getLast (filter_lt_ne_nil_of_isLegWord hw) := by rfl
/-- `lastLt v w hw` is strictly less than $v$. -/
theorem lastLt_lt {v : α} {w : List α} (hw : IsLegWord v w) : lastLt v w hw < v :=
  of_decide_eq_true (List.mem_filter.mp (List.getLast_mem (filter_lt_ne_nil_of_isLegWord hw))).2

end ExtremalEntries

/-! ### 3. The Arm Rearrangement Map ($\mathsf{arm}_u$) and Block Structure -/

section ArmMap
variable {α : Type*} [LinearOrder α]

/-- Fuel-indexed structural recursion underlying `armMap`. -/
@[expose] def armMapFuel (u : α) : ℕ → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, x :: xs =>
    if x < u then
      match (xs.dropWhile (· < u)).takeWhile (u ≤ ·) with
      | [] => x :: xs.takeWhile (· < u)
      | z :: gtTail => (z :: ((x :: xs.takeWhile (· < u)) ++ gtTail)) ++
          armMapFuel u fuel ((xs.dropWhile (· < u)).dropWhile (u ≤ ·))
    else x :: armMapFuel u fuel xs

private theorem armMapFuel_eq (u : α) : ∀ {f₁ f₂ : ℕ} {w : List α},
    w.length ≤ f₁ → w.length ≤ f₂ → armMapFuel u f₁ w = armMapFuel u f₂ w
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, w, h₁, _ => by simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp h₁), armMapFuel]
  | _ + 1, 0, w, _, h₂ => by simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp h₂), armMapFuel]
  | _ + 1, _ + 1, [], _, _ => rfl
  | f₁ + 1, f₂ + 1, x :: xs, h₁, h₂ => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at h₁ h₂
    have hdw := (length_dropWhile_le_self (p := (u ≤ ·)) _).trans
      (length_dropWhile_le_self (p := (· < u)) xs)
    simp only [armMapFuel]; split_ifs
    · cases (xs.dropWhile (· < u)).takeWhile (u ≤ ·) with
      | nil => rfl
      | cons z gtTail => rw [armMapFuel_eq u (hdw.trans h₁) (hdw.trans h₂)]
    · rw [armMapFuel_eq u h₁ h₂]

/-- Foata-like arm rearrangement map $\mathsf{arm}_u$: leaves leading entries $\ge u$ fixed, and
within each maximal active block moves the leftmost entry $\ge u$ to the front of the block. -/
@[expose] def armMap (u : α) (w : List α) : List α := armMapFuel u w.length w

@[simp, grind =] theorem armMap_nil (u : α) : armMap u [] = [] := by rfl

private theorem armMap_cons (u x : α) (xs : List α) :
    armMap u (x :: xs) = if x < u then
        match (xs.dropWhile (· < u)).takeWhile (u ≤ ·) with
        | [] => x :: xs.takeWhile (· < u)
        | z :: gtTail => (z :: ((x :: xs.takeWhile (· < u)) ++ gtTail)) ++
            armMap u ((xs.dropWhile (· < u)).dropWhile (u ≤ ·))
      else x :: armMap u xs := by
  have hdw := (length_dropWhile_le_self (p := (u ≤ ·)) _).trans
    (length_dropWhile_le_self (p := (· < u)) xs)
  simp only [armMap, List.length_cons, armMapFuel]; split_ifs
  · cases (xs.dropWhile (· < u)).takeWhile (u ≤ ·) with
    | nil => rfl
    | cons z gtTail => rw [armMapFuel_eq u hdw (le_refl _)]
  · rfl

private theorem armMap_cons_of_le {u x : α} (hx : u ≤ x) (xs : List α) :
    armMap u (x :: xs) = x :: armMap u xs := by rw [armMap_cons]; simp [not_lt_of_ge hx]

/-- When $u < x$, `armMap u` fixes $x$ at the front and recurses on the tail. -/
theorem armMap_cons_of_gt {u x : α} (hx : u < x) (xs : List α) :
    armMap u (x :: xs) = x :: armMap u xs := armMap_cons_of_le (le_of_lt hx) xs

private theorem armMap_of_forall_le {u : α} {w : List α} (hw : ∀ x ∈ w, u ≤ x) :
    armMap u w = w := by
  induction w with
  | nil => simp
  | cons x xs ih => rw [armMap_cons_of_le (hw x List.mem_cons_self),
      ih (fun y hy ↦ hw y (List.mem_cons_of_mem x hy))]

/-- If every entry of $w$ is strictly greater than $u$, then `armMap u w = w`. -/
theorem armMap_of_forall_gt {u : α} {w : List α} (hw : ∀ x ∈ w, u < x) : armMap u w = w :=
  armMap_of_forall_le (fun x hx ↦ le_of_lt (hw x hx))

private theorem armMap_of_forall_lt {u : α} {w : List α} (hw : ∀ x ∈ w, x < u) :
    armMap u w = w := by
  cases w with
  | nil => simp
  | cons x xs =>
    have hxs : ∀ y ∈ xs, decide (y < u) = true :=
      fun y hy ↦ decide_eq_true (hw y (List.mem_cons_of_mem x hy))
    rw [armMap_cons]; simp [hw x List.mem_cons_self, List.takeWhile_eq_self_iff.mpr hxs,
      List.dropWhile_eq_nil_iff.mpr hxs]

private theorem armMap_append_of_forall_le {u : α} {pref : List α}
    (hp : ∀ x ∈ pref, u ≤ x) (w : List α) : armMap u (pref ++ w) = pref ++ armMap u w := by
  induction pref with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append]; rw [armMap_cons_of_le (hp x List.mem_cons_self),
      ih (fun y hy ↦ hp y (List.mem_cons_of_mem x hy))]

private theorem exists_armBlock_le {u x : α} {xs : List α}
    (hlast : u ≤ (x :: xs).getLast (List.cons_ne_nil x xs)) (hx : x < u) :
    ∃ (ltRun : List α) (z : α) (gtTail rest2 : List α),
      x :: xs = (ltRun ++ (z :: gtTail)) ++ rest2 ∧ ltRun ≠ [] ∧ (∀ a ∈ ltRun, a < u) ∧
      u ≤ z ∧ (∀ g ∈ gtTail, u ≤ g) ∧ (∀ h : rest2 ≠ [], rest2.head h < u) ∧
      (∀ h : rest2 ≠ [], u ≤ rest2.getLast h) := by
  have hnotall : ¬ ∀ a ∈ xs, a < u := fun hall ↦
    (List.mem_cons.mp (List.getLast_mem (List.cons_ne_nil x xs))).elim
      (fun heq ↦ not_lt_of_ge hlast (by rw [heq]; exact hx))
      (fun hxs ↦ not_lt_of_ge hlast (hall _ hxs))
  have hdw1_ne : xs.dropWhile (· < u) ≠ [] :=
    fun hnil ↦ hnotall (fun a ha ↦ of_decide_eq_true (List.dropWhile_eq_nil_iff.mp hnil a ha))
  rcases List.exists_cons_of_ne_nil hdw1_ne with ⟨z, zs, hdw1_eq⟩
  let ltRun := x :: xs.takeWhile (· < u)
  let gtTail := zs.takeWhile (u ≤ ·); let rest2 := zs.dropWhile (u ≤ ·)
  have hdecomp : x :: xs = (ltRun ++ (z :: gtTail)) ++ rest2 := by
    have h1 : xs = xs.takeWhile (· < u) ++ xs.dropWhile (· < u) :=
      (List.takeWhile_append_dropWhile).symm
    have h2 : zs = gtTail ++ rest2 := (List.takeWhile_append_dropWhile).symm
    rw [hdw1_eq, h2] at h1; simp only [ltRun, List.cons_append, List.append_assoc]
    exact congrArg (x :: ·) h1
  have hltRun : ∀ a ∈ ltRun, a < u := fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hx)
    (fun ha' ↦ of_decide_eq_true (List.mem_takeWhile_imp (p := (· < u)) ha'))
  have hz_le : u ≤ z := by
    have hf := head_dropWhile_eq_false (p := (· < u)) hdw1_ne; simpa [hdw1_eq] using hf
  have hgtTail : ∀ g ∈ gtTail, u ≤ g :=
    fun g hg ↦ of_decide_eq_true (List.mem_takeWhile_imp (p := (u ≤ ·)) hg)
  have hrest2_head : ∀ h : rest2 ≠ [], rest2.head h < u := by
    intro h; have hf := head_dropWhile_eq_false (p := (u ≤ ·)) h; simpa [rest2] using hf
  have hrest2_last : ∀ h : rest2 ≠ [], u ≤ rest2.getLast h := fun h ↦
    ((List.getLast_congr (List.cons_ne_nil x xs) (by simp) hdecomp).trans
      (getLast_append_right h (by simp))) ▸ hlast
  exact ⟨ltRun, z, gtTail, rest2, hdecomp, List.cons_ne_nil _ _, hltRun, hz_le, hgtTail,
    hrest2_head, hrest2_last⟩

private theorem exists_armBlock_of_head_lt {u x : α} {xs : List α}
    (hw : IsArmWord u (x :: xs)) (hx : x < u) :
    ∃ (ltRun : List α) (z : α) (gtTail rest2 : List α),
      x :: xs = (ltRun ++ (z :: gtTail)) ++ rest2 ∧
      ltRun ≠ [] ∧ (∀ a ∈ ltRun, a < u) ∧ u < z ∧ (∀ g ∈ gtTail, u < g) ∧
      (∀ h : rest2 ≠ [], rest2.head h < u) := by
  rcases exists_armBlock_le (le_of_lt hw.lt_getLast) hx with
    ⟨ltRun, z, gtTail, rest2, hdecomp, hlt_ne, hltRun, hz_le, hgtTail, hrest2_head, _⟩
  exact ⟨ltRun, z, gtTail, rest2, hdecomp, hlt_ne, hltRun,
    (hw.lt_or_gt_of_mem (hdecomp ▸ List.mem_append_left _
      (List.mem_append_right _ List.mem_cons_self))).resolve_left (not_lt_of_ge hz_le),
    fun g hg ↦ (hw.lt_or_gt_of_mem (hdecomp ▸ List.mem_append_left _
      (List.mem_append_right _ (List.mem_cons_of_mem z hg)))).resolve_left
      (not_lt_of_ge (hgtTail g hg)), hrest2_head⟩

/-- Action of `armMap u` on an active block `ltRun ++ (z :: gtTail)` followed by `rest`. -/
theorem armMap_block_append {u : α} {ltRun : List α} {z : α} {gtTail rest : List α}
    (hlt_ne : ltRun ≠ []) (hlt : ∀ r ∈ ltRun, r < u) (hz : u ≤ z)
    (hgt : ∀ g ∈ gtTail, u ≤ g) (hrest : ∀ h : rest ≠ [], rest.head h < u) :
    armMap u ((ltRun ++ (z :: gtTail)) ++ rest) = (z :: (ltRun ++ gtTail)) ++ armMap u rest := by
  rcases List.exists_cons_of_ne_nil hlt_ne with ⟨x, xs, rfl⟩
  have hxs_p : ∀ r ∈ xs, decide (r < u) = true :=
    fun r hr ↦ decide_eq_true (hlt r (List.mem_cons_of_mem x hr))
  have hz_false : decide (z < u) = false := decide_eq_false (not_lt_of_ge hz)
  have htw1 : (xs ++ (z :: gtTail ++ rest)).takeWhile (· < u) = xs :=
    takeWhile_append_of_forall_of_head_not hxs_p (fun _ ↦ hz_false)
  have hdw1 : (xs ++ (z :: gtTail ++ rest)).dropWhile (· < u) = z :: gtTail ++ rest :=
    dropWhile_append_of_forall_of_head_not hxs_p (fun _ ↦ hz_false)
  have hgt_p : ∀ g ∈ z :: gtTail, decide (u ≤ g) = true := fun g hg ↦
    (List.mem_cons.mp hg).elim (fun h ↦ decide_eq_true (h ▸ hz)) (fun h ↦ decide_eq_true (hgt g h))
  have hrest_false : ∀ h : rest ≠ [], decide (u ≤ rest.head h) = false :=
    fun h ↦ decide_eq_false (not_le_of_gt (hrest h))
  have htw2 : ((z :: gtTail) ++ rest).takeWhile (u ≤ ·) = z :: gtTail :=
    takeWhile_append_of_forall_of_head_not hgt_p hrest_false
  have hdw2 : ((z :: gtTail) ++ rest).dropWhile (u ≤ ·) = rest :=
    dropWhile_append_of_forall_of_head_not hgt_p hrest_false
  simp only [List.cons_append, List.append_assoc] at htw1 hdw1 htw2 hdw2 ⊢
  rw [armMap_cons]
  simp only [hlt x List.mem_cons_self, ↓reduceIte, htw1, hdw1, htw2, hdw2, List.cons_append,
    List.append_assoc]

/-- Action of `armMap u` on a single active block `ltRun ++ (z :: gtTail)`. -/
theorem armMap_single_block {u : α} {ltRun : List α} {z : α} {gtTail : List α}
    (hlt_ne : ltRun ≠ []) (hlt : ∀ r ∈ ltRun, r < u) (hz : u ≤ z) (hgt : ∀ g ∈ gtTail, u ≤ g) :
    armMap u (ltRun ++ (z :: gtTail)) = z :: (ltRun ++ gtTail) := by
  have h := armMap_block_append (rest := []) hlt_ne hlt hz hgt (by intro h; exact (h rfl).elim)
  rwa [List.append_nil, armMap_nil, List.append_nil] at h

private theorem armMap_append_of_bar {u : α} (l₁ l₂ : List α)
    (hbar : l₁ = [] ∨ l₂ = [] ∨
      (∃ h₁ : l₁ ≠ [], u ≤ l₁.getLast h₁ ∧ ∃ h₂ : l₂ ≠ [], l₂.head h₂ < u)) :
    armMap u (l₁ ++ l₂) = armMap u l₁ ++ armMap u l₂ := by
  rcases hbar with rfl | rfl | ⟨h₁, hlast, _, hhead⟩
  · simp
  · simp
  · induction hlen : l₁.length using Nat.strong_induction_on generalizing l₁ with
    | _ n ih =>
      rcases List.exists_cons_of_ne_nil h₁ with ⟨x, xs, rfl⟩
      by_cases hx : x < u
      · rcases exists_armBlock_le hlast hx with ⟨ltRun, z, gtTail, rest2, hdecomp, hlt_ne, hltRun,
          hz_le, hgtTail, hrest2_head, hrest2_last⟩
        by_cases hr2 : rest2 = []
        · rw [hdecomp, hr2, List.append_nil,
            armMap_block_append hlt_ne hltRun hz_le hgtTail (fun _ ↦ hhead),
            armMap_single_block hlt_ne hltRun hz_le hgtTail, List.cons_append, List.append_assoc]
        · have hlen2 : rest2.length < n := by
            have hpos : 0 < (ltRun ++ (z :: gtTail)).length := by simp; omega
            rw [← hlen, hdecomp, List.length_append]; omega
          rw [hdecomp, List.append_assoc, armMap_block_append hlt_ne hltRun hz_le hgtTail
              (fun _ ↦ by rw [List.head_append_of_ne_nil hr2]; exact hrest2_head hr2),
            armMap_block_append hlt_ne hltRun hz_le hgtTail hrest2_head,
            ih rest2.length hlen2 rest2 hr2 (hrest2_last hr2) rfl, List.append_assoc]
      · simp only [not_lt] at hx; simp only [List.cons_append]
        rw [armMap_cons_of_le hx, armMap_cons_of_le hx, List.cons_append]
        cases xs with
        | nil => simp
        | cons y ys => exact congrArg (x :: ·) (ih (y :: ys).length (by simp [← hlen]) (y :: ys)
            (List.cons_ne_nil y ys) (by simpa using hlast) rfl)

/-- `armMap u w` is a permutation of `w` for every word `w`. -/
theorem armMap_perm (u : α) (w : List α) : (armMap u w).Perm w := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    cases w with
    | nil => simp
    | cons x xs =>
      by_cases hx : x < u
      · rw [armMap_cons]; simp only [hx, ↓reduceIte]
        let ltRun := x :: xs.takeWhile (· < u); let rest1 := xs.dropWhile (· < u)
        have hsplit1 : x :: xs = ltRun ++ rest1 := by
          simp [ltRun, rest1, List.takeWhile_append_dropWhile]
        cases htw : rest1.takeWhile (u ≤ ·) with
        | nil =>
          have hrest1 : rest1 = [] := dropWhile_eq_nil_of_takeWhile_eq_nil htw (fun h ↦ by
            have hf := head_dropWhile_eq_false (p := (· < u)) h
            simp only [decide_eq_false_iff_not, not_lt] at hf; exact decide_eq_true hf)
          rw [hsplit1, hrest1, List.append_nil]
        | cons z gtTail =>
          let rest2 := rest1.dropWhile (u ≤ ·)
          have hsplit2 : rest1 = (z :: gtTail) ++ rest2 :=
            htw ▸ (List.takeWhile_append_dropWhile).symm
          have hlen2 : rest2.length < n := by
            have h1 := length_dropWhile_le_self (p := (· < u)) xs
            have h2 := length_dropWhile_le_self (p := (u ≤ ·)) rest1
            dsimp only [rest1, rest2] at h2 ⊢; simp only [← hlen, List.length_cons]; omega
          have hperm_block : (z :: (ltRun ++ gtTail)).Perm (ltRun ++ (z :: gtTail)) := by
            simpa [List.append_assoc] using
              (List.perm_middle (l₁ := ltRun) (a := z) (l₂ := gtTail)).symm
          rw [hsplit1, hsplit2, ← List.append_assoc]
          exact hperm_block.append (ih rest2.length hlen2 rest2 rfl)
      · rw [armMap_cons_of_le (not_lt.mp hx)]; exact (ih xs.length (by simp [← hlen]) xs rfl).cons x

@[simp, grind =] theorem length_armMap (u : α) (w : List α) : (armMap u w).length = w.length :=
  (armMap_perm u w).length_eq
@[simp, grind =] theorem mem_armMap_iff {u x : α} {w : List α} : x ∈ armMap u w ↔ x ∈ w :=
  (armMap_perm u w).mem_iff
@[simp, grind =] theorem nodup_armMap_iff {u : α} {w : List α} : (armMap u w).Nodup ↔ w.Nodup :=
  (armMap_perm u w).nodup_iff
@[simp, grind =] theorem armMap_eq_nil_iff {u : α} {w : List α} : armMap u w = [] ↔ w = [] := by
  rw [← List.length_eq_zero_iff, length_armMap, List.length_eq_zero_iff]

/-- On $\mathcal{A}_u$, `armMap u w` is nonempty. -/
theorem armMap_ne_nil_of_isArmWord {u : α} {w : List α} (hw : IsArmWord u w) : armMap u w ≠ [] :=
  armMap_eq_nil_iff.not.mpr hw.ne_nil

/-- First-letter formula for $\mathsf{arm}_u$: for $w \in \mathcal{A}_u$, the first letter of
$\mathsf{arm}_u(w)$ equals `firstGt u w hw`. -/
theorem head_armMap {u : α} {w : List α} (hw : IsArmWord u w)
    (hne : armMap u w ≠ [] := armMap_ne_nil_of_isArmWord hw) :
    (armMap u w).head hne = firstGt u w hw := by
  rcases List.exists_cons_of_ne_nil hw.ne_nil with ⟨x, xs, rfl⟩
  rcases hw.lt_or_gt_of_mem List.mem_cons_self with hx | hx
  · rcases exists_armBlock_of_head_lt hw hx with
      ⟨ltRun, z, gtTail, rest2, hdecomp, hlt_ne, hltRun, hz_gt, hgtTail, hrest2_head⟩
    have harm_eq : armMap u (x :: xs) = (z :: (ltRun ++ gtTail)) ++ armMap u rest2 :=
      hdecomp ▸ armMap_block_append hlt_ne hltRun (le_of_lt hz_gt)
        (fun g hg ↦ le_of_lt (hgtTail g hg)) hrest2_head
    have hlt_filt : ltRun.filter (u < ·) = [] :=
      List.filter_eq_nil_iff.mpr (fun a ha ↦ by simp [not_lt_of_gt (hltRun a ha)])
    have hfilt_eq : (x :: xs).filter (u < ·) = z :: (gtTail ++ rest2).filter (u < ·) := by
      rw [hdecomp, List.append_assoc, List.filter_append, hlt_filt, List.nil_append,
        List.cons_append]; simp [hz_gt]
    rw [firstGt]; simp [harm_eq, hfilt_eq]
  · simp [armMap_cons_of_gt hx, firstGt, hx]

/-- For $w \in \mathcal{A}_u$, the first letter of $\mathsf{arm}_u(w)$ is $> u$. -/
theorem u_lt_head_armMap {u : α} {w : List α} (hw : IsArmWord u w)
    (hne : armMap u w ≠ [] := armMap_ne_nil_of_isArmWord hw) : u < (armMap u w).head hne := by
  rw [head_armMap hw hne]; exact u_lt_firstGt hw

/-- Vertical-bar index predicate for $\mathsf{arm}_u$. -/
@[expose] def isArmBarIndex (u : α) (w : List α) (b : ℕ) : Prop :=
  ∃ hb : b < w.length, w[b] < u ∧ (b = 0 ∨ ∃ _ : 0 < b, u < w[b - 1])

/-- Block-level shuffle moving the leftmost entry $> u$ in an active block $B$ to the front. -/
def shuffleArmBlock (u : α) (B : List α) : List α :=
  if B.any (· < u) then
    match B.dropWhile (· ≤ u) with
    | [] => B
    | z :: after => z :: (B.takeWhile (· ≤ u) ++ after)
  else B

/-- Partition of $w$ into contiguous blocks cut at every transition $w_{b-1} > u$, $w_b < u$. -/
def armBarBlocks (u : α) : List α → List (List α)
  | [] => []
  | [x] => [[x]]
  | x :: y :: rest =>
    match armBarBlocks u (y :: rest) with
    | [] => [[x]]
    | B :: Bs => if u < x ∧ y < u then [x] :: B :: Bs else (x :: B) :: Bs

private theorem armBarBlocks_ne_nil_of_ne_nil {u : α} {w : List α} (hw : w ≠ []) :
    armBarBlocks u w ≠ [] := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons x xs => cases xs with
    | nil => simp [armBarBlocks]
    | cons y rest => rw [armBarBlocks]; cases armBarBlocks u (y :: rest) with
      | nil => simp
      | cons B Bs => split_ifs <;> simp

@[simp] theorem flatten_armBarBlocks (u : α) (w : List α) : (armBarBlocks u w).flatten = w := by
  induction w with
  | nil => simp [armBarBlocks]
  | cons x xs ih => cases xs with
    | nil => simp [armBarBlocks]
    | cons y rest =>
      rcases List.exists_cons_of_ne_nil (armBarBlocks_ne_nil_of_ne_nil (u := u)
        (List.cons_ne_nil y rest)) with ⟨B, Bs, heq⟩
      rw [armBarBlocks, heq]
      have hflat : (B :: Bs).flatten = y :: rest := heq ▸ ih
      split_ifs <;> simp [List.flatten_cons, ← hflat]

private theorem armBarBlocks_append_of_bar {u : α} {l₁ l₂ : List α}
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) (hl₁ : u < l₁.getLast h₁) (hl₂ : l₂.head h₂ < u) :
    armBarBlocks u (l₁ ++ l₂) = armBarBlocks u l₁ ++ armBarBlocks u l₂ := by
  induction l₁ with
  | nil => exact (h₁ rfl).elim
  | cons x xs ih => cases xs with
    | nil =>
      rcases List.exists_cons_of_ne_nil h₂ with ⟨y, ys, rfl⟩
      rcases List.exists_cons_of_ne_nil (armBarBlocks_ne_nil_of_ne_nil (u := u)
        (List.cons_ne_nil y ys)) with ⟨B, Bs, heq⟩
      simp only [List.getLast_singleton] at hl₁; simp only [List.head_cons] at hl₂
      simp [armBarBlocks, heq, hl₁, hl₂]
    | cons x' xs' =>
      have hxs_ne : x' :: xs' ≠ [] := List.cons_ne_nil x' xs'
      have hih := ih hxs_ne (by simpa using hl₁)
      rcases List.exists_cons_of_ne_nil (armBarBlocks_ne_nil_of_ne_nil (u := u) hxs_ne) with
        ⟨B, Bs, heq⟩
      simp only [List.cons_append] at hih ⊢
      rw [armBarBlocks, hih, heq, List.cons_append, armBarBlocks, heq]; split_ifs <;> simp

private theorem armBarBlocks_of_no_bar {u : α} {w : List α} (hw : w ≠ [])
    (hnobar : ∀ l₁ x y l₂, w = l₁ ++ x :: y :: l₂ → ¬ (u < x ∧ y < u)) :
    armBarBlocks u w = [w] := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons x xs ih => cases xs with
    | nil => simp [armBarBlocks]
    | cons y rest =>
      have hih := ih (List.cons_ne_nil y rest)
        (fun l₁ a b l₂ heq ↦ hnobar (x :: l₁) a b l₂ (by simp [heq]))
      simp [armBarBlocks, hih, hnobar [] x y rest rfl]

/-- Equivalence of `armMap` with the vertical-bar block decomposition and block shuffle on
$\mathcal{A}_u$. -/
theorem armMap_eq_armBarBlocks_shuffle {u : α} {w : List α} (hw : IsArmWord u w) :
    armMap u w = ((armBarBlocks u w).map (shuffleArmBlock u)).flatten := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    let pref := w.takeWhile (u ≤ ·); let rest := w.dropWhile (u ≤ ·)
    have hw_split : w = pref ++ rest := (List.takeWhile_append_dropWhile).symm
    have hpref_gt : ∀ a ∈ pref, u < a := fun a ha ↦
      (hw.lt_or_gt_of_mem (hw_split ▸ List.mem_append_left _ ha)).resolve_left
        (not_lt_of_ge (of_decide_eq_true (List.mem_takeWhile_imp (p := (u ≤ ·)) ha)))
    cases hrest_eq : rest with
    | nil =>
      have hw_gt : ∀ a ∈ w, u < a := by rw [hw_split, hrest_eq, List.append_nil]; exact hpref_gt
      have hblocks : armBarBlocks u w = [w] := armBarBlocks_of_no_bar hw.ne_nil
        (no_bar_of_append (A := []) (C := w) (by simp) (fun c hc ↦ not_lt_of_gt (hw_gt c hc)))
      have hany : w.any (· < u) = false :=
        List.any_eq_false.mpr (fun a ha ↦ by simp [not_lt_of_gt (hw_gt a ha)])
      rw [armMap_of_forall_gt hw_gt, hblocks]; simp [shuffleArmBlock, hany]
    | cons r rs =>
      have hrest_ne : rest ≠ [] := hrest_eq ▸ List.cons_ne_nil r rs
      have hr_lt : r < u := by
        have hf := head_dropWhile_eq_false (p := (u ≤ ·)) hrest_ne
        have hhead_eq : (w.dropWhile (u ≤ ·)).head hrest_ne = r := by
          change rest.head hrest_ne = r; simp [hrest_eq]
        rw [hhead_eq, decide_eq_false_iff_not, not_le] at hf; exact hf
      by_cases hpref_ne : pref ≠ []
      · have hrest_arm : IsArmWord u (r :: rs) :=
          hw.of_suffix (List.cons_ne_nil r rs) ⟨pref, by rw [← hrest_eq, ← hw_split]⟩
        have hbar := armBarBlocks_append_of_bar hpref_ne (List.cons_ne_nil r rs)
          (hpref_gt _ (List.getLast_mem hpref_ne)) hr_lt
        have hp_blocks : armBarBlocks u pref = [pref] := armBarBlocks_of_no_bar hpref_ne
          (no_bar_of_append (A := []) (C := pref) (by simp)
            (fun c hc ↦ not_lt_of_gt (hpref_gt c hc)))
        have hp_any : pref.any (· < u) = false :=
          List.any_eq_false.mpr (fun a ha ↦ by simp [not_lt_of_gt (hpref_gt a ha)])
        have hlen_rest : (r :: rs).length < n := by
          have hp_pos : 0 < pref.length := List.length_pos_of_ne_nil hpref_ne
          rw [← hlen, hw_split, hrest_eq, List.length_append]; omega
        rw [hw_split, hrest_eq, armMap_append_of_forall_le (fun a ha ↦ le_of_lt (hpref_gt a ha)),
          hbar, hp_blocks, List.map_append, List.flatten_append,
          ih (r :: rs).length hlen_rest hrest_arm rfl]; simp [shuffleArmBlock, hp_any]
      · simp only [ne_eq, Decidable.not_not] at hpref_ne
        have hw_eq : w = r :: rs := by simpa [hpref_ne, hrest_eq] using hw_split
        subst hw_eq
        rcases exists_armBlock_of_head_lt hw hr_lt with
          ⟨ltRun, z, gtTail, rest2, hdecomp, hlt_ne, hltRun, hz_gt, hgtTail, hrest2_head⟩
        let B := ltRun ++ (z :: gtTail)
        have hB_ne : B ≠ [] := by simp [B, hlt_ne]
        have hB_nobar : armBarBlocks u B = [B] := armBarBlocks_of_no_bar hB_ne
          (no_bar_of_append (fun a ha ↦ not_lt_of_gt (hltRun a ha)) (fun c hc ↦
            (List.mem_cons.mp hc).elim (fun h ↦ not_lt_of_gt (h ▸ hz_gt))
              (fun h ↦ not_lt_of_gt (hgtTail c h))))
        have hB_shuffle : shuffleArmBlock u B = z :: (ltRun ++ gtTail) := by
          have hany : B.any (· < u) = true := List.any_eq_true.mpr ⟨ltRun.head hlt_ne,
            List.mem_append_left _ (List.head_mem hlt_ne),
            decide_eq_true (hltRun _ (List.head_mem hlt_ne))⟩
          have hlt_p : ∀ a ∈ ltRun, decide (a ≤ u) = true :=
            fun a ha ↦ decide_eq_true (le_of_lt (hltRun a ha))
          have hz_p : decide (z ≤ u) = false := decide_eq_false (not_le_of_gt hz_gt)
          have htwB : B.takeWhile (· ≤ u) = ltRun :=
            takeWhile_append_of_forall_of_head_not hlt_p (fun _ ↦ hz_p)
          have hdwB : B.dropWhile (· ≤ u) = z :: gtTail :=
            dropWhile_append_of_forall_of_head_not hlt_p (fun _ ↦ hz_p)
          rw [shuffleArmBlock]; simp [hany, htwB, hdwB]
        by_cases hrest2_ne : rest2 ≠ []
        · have hB_last : u < B.getLast hB_ne := by
            rw [getLast_append_right (List.cons_ne_nil z gtTail) hB_ne]
            exact (List.mem_cons.mp (List.getLast_mem (List.cons_ne_nil z gtTail))).elim
              (fun heq ↦ by rw [heq]; exact hz_gt) (fun hgt ↦ hgtTail _ hgt)
          have hrest2_arm : IsArmWord u rest2 := hw.of_suffix hrest2_ne ⟨B, hdecomp.symm⟩
          have hlen2 : rest2.length < n := by
            have hB_pos : 0 < (ltRun ++ (z :: gtTail)).length := by simp; omega
            rw [← hlen, hdecomp, List.length_append]; omega
          rw [hdecomp, armMap_block_append hlt_ne hltRun (le_of_lt hz_gt)
              (fun g hg ↦ le_of_lt (hgtTail g hg)) hrest2_head,
            armBarBlocks_append_of_bar hB_ne hrest2_ne hB_last (hrest2_head hrest2_ne),
            hB_nobar, List.map_append, List.flatten_append, ih rest2.length hlen2 hrest2_arm rfl]
          simp [hB_shuffle]
        · simp only [ne_eq, Decidable.not_not] at hrest2_ne
          rw [hdecomp, hrest2_ne, List.append_nil,
            armMap_single_block hlt_ne hltRun (le_of_lt hz_gt)
              (fun g hg ↦ le_of_lt (hgtTail g hg)), hB_nobar]; simp [hB_shuffle]

/-- Concrete evaluation of $\mathsf{arm}_5(49263187) = 94628317$. -/
theorem armMap_example :
    armMap (5 : ℕ) [4, 9, 2, 6, 3, 1, 8, 7] = [9, 4, 6, 2, 8, 3, 1, 7] := by decide

end ArmMap

/-! ### 4. The Leg Rearrangement Map ($\mathsf{leg}_v$) and Order-Dual Reversal Duality -/

section LegMap

variable {α : Type*} [LinearOrder α]

/-- Fuel-indexed structural recursion underlying `legMap`. -/
@[expose] def legMapFuel (v : α) : ℕ → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, x :: xs =>
    match ((x :: xs).dropWhile (· ≤ v)).takeWhile (v < ·) with
    | [] => (x :: xs).takeWhile (· ≤ v)
    | g :: gs =>
      match ((x :: xs).takeWhile (· ≤ v)).reverse with
      | [] => (g :: gs) ++ legMapFuel v fuel (((x :: xs).dropWhile (· ≤ v)).dropWhile (v < ·))
      | t :: revInit =>
        (revInit.reverse ++ (g :: gs) ++ [t]) ++
          legMapFuel v fuel (((x :: xs).dropWhile (· ≤ v)).dropWhile (v < ·))

private theorem legRest_length_le (v x : α) (xs : List α) :
    (((x :: xs).dropWhile (· ≤ v)).dropWhile (v < ·)).length ≤ xs.length := by
  by_cases hx : x ≤ v
  · have h1 := length_dropWhile_le_self (p := (· ≤ v)) xs
    have h2 := length_dropWhile_le_self (p := (v < ·)) (xs.dropWhile (· ≤ v))
    simp [hx]; omega
  · simpa [hx, not_le.mp hx] using length_dropWhile_le_self xs

private theorem legMapFuel_eq (v : α) : ∀ {f₁ f₂ : ℕ} {w : List α},
    w.length ≤ f₁ → w.length ≤ f₂ → legMapFuel v f₁ w = legMapFuel v f₂ w
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, w, h₁, _ => by simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp h₁), legMapFuel]
  | _ + 1, 0, w, _, h₂ => by simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp h₂), legMapFuel]
  | _ + 1, _ + 1, [], _, _ => rfl
  | f₁ + 1, f₂ + 1, x :: xs, h₁, h₂ => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at h₁ h₂; simp only [legMapFuel]
    cases ((x :: xs).dropWhile (· ≤ v)).takeWhile (v < ·) with
    | nil => rfl
    | cons g gs =>
      cases ((x :: xs).takeWhile (· ≤ v)).reverse <;>
        simp [legMapFuel_eq v ((legRest_length_le v x xs).trans h₁)
          ((legRest_length_le v x xs).trans h₂)]

/-- Foata-like leg rearrangement map $\mathsf{leg}_v$. -/
@[expose] def legMap (v : α) (w : List α) : List α := legMapFuel v w.length w

@[simp, grind =] theorem legMap_nil (v : α) : legMap v [] = [] := by rfl

private theorem legMap_cons (v x : α) (xs : List α) :
    legMap v (x :: xs) =
      match ((x :: xs).dropWhile (· ≤ v)).takeWhile (v < ·) with
      | [] => (x :: xs).takeWhile (· ≤ v)
      | g :: gs =>
        match ((x :: xs).takeWhile (· ≤ v)).reverse with
        | [] => (g :: gs) ++ legMap v (((x :: xs).dropWhile (· ≤ v)).dropWhile (v < ·))
        | t :: revInit =>
          (revInit.reverse ++ (g :: gs) ++ [t]) ++
            legMap v (((x :: xs).dropWhile (· ≤ v)).dropWhile (v < ·)) := by
  simp only [legMap, List.length_cons, legMapFuel]
  cases ((x :: xs).dropWhile (· ≤ v)).takeWhile (v < ·) with
  | nil => rfl
  | cons g gs =>
    cases ((x :: xs).takeWhile (· ≤ v)).reverse <;>
      simp [legMapFuel_eq v (legRest_length_le v x xs) (le_refl _)]

private theorem legMap_of_forall_le {v : α} {w : List α} (hw : ∀ x ∈ w, x ≤ v) :
    legMap v w = w := by
  cases w with
  | nil => simp
  | cons x xs =>
    have htw : (x :: xs).takeWhile (· ≤ v) = x :: xs :=
      List.takeWhile_eq_self_iff.mpr (fun a ha ↦ decide_eq_true (hw a ha))
    have hdw : (x :: xs).dropWhile (· ≤ v) = [] :=
      List.dropWhile_eq_nil_iff.mpr (fun a ha ↦ decide_eq_true (hw a ha))
    rw [legMap_cons]; simp [htw, hdw]

/-- If every entry of $w$ is strictly less than $v$, then `legMap v w = w`. -/
theorem legMap_of_forall_lt {v : α} {w : List α} (hw : ∀ x ∈ w, x < v) : legMap v w = w :=
  legMap_of_forall_le (fun x hx ↦ le_of_lt (hw x hx))

/-- Action of `legMap v` on an active block `(ltInit ++ [t]) ++ gtRun` followed by `rest`. -/
theorem legMap_block_append {v : α} {ltInit : List α} {t : α} {gtRun rest : List α}
    (hltInit : ∀ y ∈ ltInit, y ≤ v) (ht : t ≤ v) (hgt_ne : gtRun ≠ [])
    (hgt : ∀ g ∈ gtRun, v < g) (hrest : ∀ h : rest ≠ [], rest.head h ≤ v) :
    legMap v (((ltInit ++ [t]) ++ gtRun) ++ rest) = (ltInit ++ gtRun ++ [t]) ++ legMap v rest := by
  have hne : ((ltInit ++ [t]) ++ gtRun) ++ rest ≠ [] := by simp
  rcases List.exists_cons_of_ne_nil hne with ⟨x, xs, heq⟩
  rcases List.exists_cons_of_ne_nil hgt_ne with ⟨g, gs, rfl⟩
  have hlt_p : ∀ y ∈ ltInit ++ [t], decide (y ≤ v) = true := fun y hy ↦
    (List.mem_append.mp hy).elim (fun h1 ↦ decide_eq_true (hltInit y h1))
      (fun h2 ↦ decide_eq_true ((List.mem_singleton.mp h2) ▸ ht))
  have hgt_head_false : ∀ h : (g :: gs) ++ rest ≠ [],
      decide (((g :: gs) ++ rest).head h ≤ v) = false :=
    fun _ ↦ decide_eq_false (not_le_of_gt (hgt g List.mem_cons_self))
  have htw1 : (x :: xs).takeWhile (· ≤ v) = ltInit ++ [t] := by
    rw [← heq, List.append_assoc]; exact takeWhile_append_of_forall_of_head_not hlt_p hgt_head_false
  have hdw1 : (x :: xs).dropWhile (· ≤ v) = (g :: gs) ++ rest := by
    rw [← heq, List.append_assoc]; exact dropWhile_append_of_forall_of_head_not hlt_p hgt_head_false
  have htw2 : ((g :: gs) ++ rest).takeWhile (v < ·) = g :: gs :=
    takeWhile_append_of_forall_of_head_not (fun a ha ↦ decide_eq_true (hgt a ha))
      (fun h ↦ decide_eq_false (not_lt_of_ge (hrest h)))
  have hdw2 : ((g :: gs) ++ rest).dropWhile (v < ·) = rest :=
    dropWhile_append_of_forall_of_head_not (fun a ha ↦ decide_eq_true (hgt a ha))
      (fun h ↦ decide_eq_false (not_lt_of_ge (hrest h)))
  simp only [List.cons_append] at hdw1 htw2 hdw2
  rw [heq, legMap_cons]; simp [htw1, hdw1, htw2, hdw2]

/-- Action of `legMap v` on a single active block `(ltInit ++ [t]) ++ gtRun`. -/
theorem legMap_single_block {v : α} {ltInit : List α} {t : α} {gtRun : List α}
    (hltInit : ∀ y ∈ ltInit, y ≤ v) (ht : t ≤ v) (hgt_ne : gtRun ≠ []) (hgt : ∀ g ∈ gtRun, v < g) :
    legMap v ((ltInit ++ [t]) ++ gtRun) = ltInit ++ gtRun ++ [t] := by
  have h := legMap_block_append (rest := []) hltInit ht hgt_ne hgt (by intro h; exact (h rfl).elim)
  rwa [List.append_nil, legMap_nil, List.append_nil] at h

private theorem split_legWord_le (v : α) (w : List α) :
    (∀ y ∈ w, y ≤ v) ∨ ∃ (ltBlock gtRun rest2 : List α), w = (ltBlock ++ gtRun) ++ rest2 ∧
      (∀ y ∈ ltBlock, y ≤ v) ∧ gtRun ≠ [] ∧ (∀ g ∈ gtRun, v < g) ∧
      (∀ h : rest2 ≠ [], rest2.head h ≤ v) ∧
      (ltBlock = [] → legMap v w = gtRun ++ legMap v rest2) := by
  cases w with
  | nil => left; simp
  | cons x xs =>
    let w0 := x :: xs; let ltBlock := w0.takeWhile (· ≤ v); let rest1 := w0.dropWhile (· ≤ v)
    let gtRun := rest1.takeWhile (v < ·); let rest2 := rest1.dropWhile (v < ·)
    have hltBlock : ∀ y ∈ ltBlock, y ≤ v :=
      fun y hy ↦ of_decide_eq_true (List.mem_takeWhile_imp (p := (· ≤ v)) hy)
    cases hgt : gtRun with
    | nil =>
      left
      have hrest1 : rest1 = [] := dropWhile_eq_nil_of_takeWhile_eq_nil hgt (fun h ↦ by
        have hf := head_dropWhile_eq_false (p := (· ≤ v)) h
        simp only [decide_eq_false_iff_not, not_le] at hf; exact decide_eq_true hf)
      have hw0_eq : x :: xs = ltBlock := by
        have h1 : w0 = ltBlock ++ rest1 := (List.takeWhile_append_dropWhile).symm
        simpa [w0, hrest1] using h1
      intro y hy; rw [hw0_eq] at hy; exact hltBlock y hy
    | cons g gs =>
      right
      have hw0_split : w0 = (ltBlock ++ (g :: gs)) ++ rest2 := by
        have h1 : w0 = ltBlock ++ rest1 := (List.takeWhile_append_dropWhile).symm
        have h2 : rest1 = gtRun ++ rest2 := (List.takeWhile_append_dropWhile).symm
        rw [h1, h2, hgt, List.append_assoc]
      have hgtRun : ∀ a ∈ g :: gs, v < a :=
        fun a ha ↦ of_decide_eq_true (List.mem_takeWhile_imp (p := (v < ·)) (hgt ▸ ha))
      have hrest2_head : ∀ h : rest2 ≠ [], rest2.head h ≤ v := by
        intro h; have hf := head_dropWhile_eq_false (p := (v < ·)) h; simpa [rest2] using hf
      have hnil_leg : ltBlock = [] → legMap v (x :: xs) = (g :: gs) ++ legMap v rest2 := by
        intro hnil; rw [legMap_cons]
        change (match gtRun with
          | [] => ltBlock
          | g' :: gs' => match ltBlock.reverse with
            | [] => (g' :: gs') ++ legMap v rest2
            | t :: revInit => (revInit.reverse ++ (g' :: gs') ++ [t]) ++ legMap v rest2) = _
        simp [hgt, hnil]
      exact ⟨ltBlock, g :: gs, rest2, hw0_split, hltBlock, List.cons_ne_nil g gs, hgtRun,
        hrest2_head, hnil_leg⟩

private theorem exists_legBlock_of_isLegWord {v : α} {w : List α} (hw : IsLegWord v w) :
    (∀ y ∈ w, y < v) ∨ ∃ (ltInit : List α) (t : α) (gtRun rest2 : List α),
      w = ((ltInit ++ [t]) ++ gtRun) ++ rest2 ∧ (∀ y ∈ ltInit, y < v) ∧ t < v ∧ gtRun ≠ [] ∧
      (∀ g ∈ gtRun, v < g) ∧ (∀ h : rest2 ≠ [], rest2.head h < v) := by
  rcases split_legWord_le v w with hw_le |
    ⟨ltBlock, gtRun, rest2, hw_split, hltBlock, hgt_ne, hgtRun, hrest2_head, _⟩
  · exact Or.inl (fun y hy ↦ lt_of_le_of_ne (hw_le y hy) (fun h ↦ hw.1 (h ▸ hy)))
  · right
    have hlt_ne : ltBlock ≠ [] := by
      intro hnil; rw [hnil, List.nil_append] at hw_split
      have hhead := (head_congr' hw.ne_nil (by simp [hgt_ne]) hw_split).trans
        (List.head_append_of_ne_nil hgt_ne)
      exact lt_asymm hw.head_lt (hhead ▸ hgtRun _ (List.head_mem hgt_ne))
    rcases List.exists_cons_of_ne_nil (mt List.reverse_eq_nil_iff.mp hlt_ne) with
      ⟨t, revInit, hlt_rev⟩
    have hlt_eq : ltBlock = revInit.reverse ++ [t] := by
      have := congrArg List.reverse hlt_rev; simpa using this
    have hltBlock' : ∀ y ∈ ltBlock, y < v := fun y hy ↦ lt_of_le_of_ne (hltBlock y hy)
      (fun h ↦ hw.1 (h ▸ hw_split ▸ List.mem_append_left _ (List.mem_append_left _ hy)))
    have hrest2_lt : ∀ h : rest2 ≠ [], rest2.head h < v := fun h ↦ lt_of_le_of_ne (hrest2_head h)
      (fun heq ↦ hw.1 (hw_split ▸ List.mem_append_right _ (heq ▸ List.head_mem h)))
    exact ⟨revInit.reverse, t, gtRun, rest2, by rw [hw_split, hlt_eq],
      fun y hy ↦ hltBlock' y (hlt_eq ▸ List.mem_append_left _ hy),
      hltBlock' t (hlt_eq ▸ by simp), hgt_ne, hgtRun, hrest2_lt⟩

/-- Exact order-dual reversal duality between $\mathsf{leg}_v$ and $\mathsf{arm}_v$. -/
theorem legMap_eq_reverse_armMap_orderDual (v : α) (w : List α) :
    legMap v w =
      (armMap (OrderDual.toDual v) (w.reverse.map OrderDual.toDual)).reverse.map
        OrderDual.ofDual := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases split_legWord_le v w with hw_le |
      ⟨ltBlock, gtRun, rest2, hw_split, hltBlock, hgt, hgtRun, hrest2_head, hnil_leg⟩
    · have hdual_le : ∀ a ∈ w.reverse.map OrderDual.toDual, OrderDual.toDual v ≤ a := by
        intro a ha; rcases List.mem_map.mp ha with ⟨y, hy, rfl⟩
        exact hw_le y (List.mem_reverse.mp hy)
      rw [legMap_of_forall_le hw_le, armMap_of_forall_le hdual_le]
      simp [List.map_reverse, List.map_map]
    · have hlen2 : rest2.length < n := by
        have hpos : 0 < gtRun.length := List.length_pos_of_ne_nil hgt
        rw [← hlen, hw_split, List.length_append, List.length_append]; omega
      have hih := ih rest2.length hlen2 rest2 rfl
      let L₁ := rest2.reverse.map OrderDual.toDual
      let L₂ := (gtRun.reverse.map OrderDual.toDual) ++ (ltBlock.reverse.map OrderDual.toDual)
      have hrev_eq : w.reverse.map OrderDual.toDual = L₁ ++ L₂ := by
        rw [hw_split]; simp [L₁, L₂, List.reverse_append, List.map_append, List.append_assoc]
      have hbar : L₁ = [] ∨ L₂ = [] ∨ (∃ h₁ : L₁ ≠ [], OrderDual.toDual v ≤ L₁.getLast h₁ ∧
          ∃ h₂ : L₂ ≠ [], L₂.head h₂ < OrderDual.toDual v) := by
        by_cases hr2 : rest2 = []
        · left; simp [L₁, hr2]
        · right; right
          have hL₁ : L₁ ≠ [] := by simp [L₁, hr2]
          have hgt_rev_ne : gtRun.reverse.map OrderDual.toDual ≠ [] := by simp [hgt]
          have hL₂ : L₂ ≠ [] := by simp [L₂, hgt]
          refine ⟨hL₁, ?_, hL₂, ?_⟩
          · rw [show L₁.getLast hL₁ = OrderDual.toDual (rest2.head hr2) by
              simp [L₁, List.getLast_reverse]]; exact hrest2_head hr2
          · rw [show L₂.head hL₂ = OrderDual.toDual (gtRun.getLast hgt) by
              simp only [L₂]; rw [List.head_append_of_ne_nil hgt_rev_ne, List.head_map,
                List.head_reverse]]; exact hgtRun _ (List.getLast_mem hgt)
      have harm_split : armMap (OrderDual.toDual v) (w.reverse.map OrderDual.toDual) =
          armMap (OrderDual.toDual v) L₁ ++ armMap (OrderDual.toDual v) L₂ :=
        hrev_eq ▸ armMap_append_of_bar L₁ L₂ hbar
      have hgt_dual : ∀ r ∈ gtRun.reverse.map OrderDual.toDual, r < OrderDual.toDual v := by
        intro r hr; rcases List.mem_map.mp hr with ⟨g, hg, rfl⟩
        exact hgtRun g (List.mem_reverse.mp hg)
      cases hlt_rev : ltBlock.reverse with
      | nil =>
        have hlt_nil : ltBlock = [] := List.reverse_eq_nil_iff.mp hlt_rev
        have harmL₂ : armMap (OrderDual.toDual v) L₂ = gtRun.reverse.map OrderDual.toDual := by
          rw [show L₂ = gtRun.reverse.map OrderDual.toDual by simp [L₂, hlt_nil]]
          exact armMap_of_forall_lt hgt_dual
        rw [hnil_leg hlt_nil, hih, harm_split, harmL₂]
        simp [L₁, List.reverse_append, List.map_append, List.map_reverse, List.map_map]
      | cons t revInit =>
        have hlt_eq : ltBlock = revInit.reverse ++ [t] := by
          have := congrArg List.reverse hlt_rev; simpa using this
        have ht_le : t ≤ v := hltBlock t (by rw [hlt_eq]; simp)
        have hinit_le : ∀ y ∈ revInit.reverse, y ≤ v :=
          fun y hy ↦ hltBlock y (by rw [hlt_eq]; exact List.mem_append_left _ hy)
        have hrevInit_dual : ∀ g ∈ revInit.map OrderDual.toDual, OrderDual.toDual v ≤ g := by
          intro g hg; rcases List.mem_map.mp hg with ⟨y, hy, rfl⟩
          exact hinit_le y (List.mem_reverse.mpr hy)
        have harmL₂ : armMap (OrderDual.toDual v) L₂ = OrderDual.toDual t ::
            ((gtRun.reverse.map OrderDual.toDual) ++ (revInit.map OrderDual.toDual)) := by
          rw [show L₂ = (gtRun.reverse.map OrderDual.toDual) ++
              (OrderDual.toDual t :: revInit.map OrderDual.toDual) by simp [L₂, hlt_rev]]
          exact armMap_single_block (by simp [hgt]) hgt_dual ht_le hrevInit_dual
        have hleg_eq : legMap v w = (revInit.reverse ++ gtRun ++ [t]) ++ legMap v rest2 := by
          rw [hw_split, hlt_eq]; exact legMap_block_append hinit_le ht_le hgt hgtRun hrest2_head
        rw [hleg_eq, hih, harm_split, harmL₂]
        simp [L₁, List.reverse_append, List.map_append, List.map_reverse, List.map_map,
          List.append_assoc]

/-- `legMap v w` is a permutation of `w` for every word `w`. -/
theorem legMap_perm (v : α) (w : List α) : (legMap v w).Perm w := by
  rw [legMap_eq_reverse_armMap_orderDual]
  have h1 := (List.reverse_perm _).trans (armMap_perm (OrderDual.toDual v)
    (w.reverse.map OrderDual.toDual))
  have h2 : ((armMap (OrderDual.toDual v) (w.reverse.map OrderDual.toDual)).reverse.map
      OrderDual.ofDual).Perm w.reverse := by simpa [List.map_map] using h1.map OrderDual.ofDual
  exact h2.trans (List.reverse_perm w)

@[simp, grind =] theorem length_legMap (v : α) (w : List α) : (legMap v w).length = w.length :=
  (legMap_perm v w).length_eq
@[simp, grind =] theorem mem_legMap_iff {v x : α} {w : List α} : x ∈ legMap v w ↔ x ∈ w :=
  (legMap_perm v w).mem_iff
@[simp, grind =] theorem nodup_legMap_iff {v : α} {w : List α} : (legMap v w).Nodup ↔ w.Nodup :=
  (legMap_perm v w).nodup_iff
@[simp, grind =] theorem legMap_eq_nil_iff {v : α} {w : List α} : legMap v w = [] ↔ w = [] := by
  rw [← List.length_eq_zero_iff, length_legMap, List.length_eq_zero_iff]

/-- On $\mathcal{L}_v$, `legMap v w` is nonempty. -/
theorem legMap_ne_nil_of_isLegWord {v : α} {w : List α} (hw : IsLegWord v w) : legMap v w ≠ [] :=
  legMap_eq_nil_iff.not.mpr hw.ne_nil

/-- Last-letter formula for $\mathsf{leg}_v$: for $w \in \mathcal{L}_v$, the last letter of
$\mathsf{leg}_v(w)$ equals `lastLt v w hw`. -/
theorem getLast_legMap {v : α} {w : List α} (hw : IsLegWord v w)
    (hne : legMap v w ≠ [] := legMap_ne_nil_of_isLegWord hw) :
    (legMap v w).getLast hne = lastLt v w hw := by
  have hw_dual := isLegWord_iff_isArmWord_reverse_orderDual.mp hw
  have harm_ne := armMap_ne_nil_of_isArmWord hw_dual
  have hlast_eq : (legMap v w).getLast hne =
      OrderDual.ofDual ((armMap (OrderDual.toDual v) (w.reverse.map OrderDual.toDual)).head
        harm_ne) := by simp [legMap_eq_reverse_armMap_orderDual, List.getLast_reverse]
  rw [hlast_eq, head_armMap hw_dual harm_ne, firstGt, lastLt]
  have hfilt_eq : (w.reverse.map OrderDual.toDual).filter (OrderDual.toDual v < ·) =
      (w.filter (· < v)).reverse.map OrderDual.toDual := by
    rw [List.filter_map, ← List.filter_reverse]; rfl
  have hmap_ne : (w.filter (· < v)).reverse.map OrderDual.toDual ≠ [] := fun hnil ↦
    filter_lt_ne_nil_of_isLegWord hw (List.reverse_eq_nil_iff.mp (List.map_eq_nil_iff.mp hnil))
  rw [head_congr' (filter_gt_ne_nil_of_isArmWord hw_dual) hmap_ne hfilt_eq,
    List.head_map, List.head_reverse, OrderDual.ofDual_toDual]

/-- For $w \in \mathcal{L}_v$, the last letter of $\mathsf{leg}_v(w)$ is $< v$. -/
theorem getLast_legMap_lt {v : α} {w : List α} (hw : IsLegWord v w)
    (hne : legMap v w ≠ [] := legMap_ne_nil_of_isLegWord hw) : (legMap v w).getLast hne < v := by
  rw [getLast_legMap hw hne]; exact lastLt_lt hw

/-- Vertical-bar index predicate for $\mathsf{leg}_v$. -/
@[expose] def isLegBarIndex (v : α) (w : List α) (c : ℕ) : Prop :=
  ∃ hc : c < w.length, v < w[c] ∧ (c + 1 = w.length ∨ ∃ hc1 : c + 1 < w.length, w[c + 1] < v)

/-- Block-level shuffle moving the rightmost entry $< v$ in an active block $B$ to the end. -/
def shuffleLegBlock (v : α) (B : List α) : List α :=
  if B.any (v < ·) then
    match B.reverse.dropWhile (v ≤ ·) with
    | [] => B
    | t :: revBefore => revBefore.reverse ++ (B.reverse.takeWhile (v ≤ ·)).reverse ++ [t]
  else B

/-- Partition of $w$ into contiguous blocks cut to the right of every transition $w_c > v$,
$w_{c + 1} < v$. -/
def legBarBlocks (v : α) (w : List α) : List (List α) := armBarBlocks v w
@[simp] theorem flatten_legBarBlocks (v : α) (w : List α) : (legBarBlocks v w).flatten = w :=
  flatten_armBarBlocks v w

/-- Equivalence of `legMap` with the vertical-bar block decomposition and block shuffle on
$\mathcal{L}_v$. -/
theorem legMap_eq_legBarBlocks_shuffle {v : α} {w : List α} (hw : IsLegWord v w) :
    legMap v w = ((legBarBlocks v w).map (shuffleLegBlock v)).flatten := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases exists_legBlock_of_isLegWord hw with hw_lt |
      ⟨ltInit, t, gtRun, rest2, hw_B, hinit_lt, ht_lt, hgt_ne, hgtRun, hrest2_head⟩
    · have hnobar : ∀ l₁ x y l₂, w = l₁ ++ x :: y :: l₂ → ¬ (v < x ∧ y < v) := by
        simpa using no_bar_of_append (A := w) (C := []) (Q := (· < v))
          (fun a ha ↦ not_lt_of_gt (hw_lt a ha)) (by simp)
      have hany : w.any (v < ·) = false :=
        List.any_eq_false.mpr (fun a ha ↦ by simp [not_lt_of_gt (hw_lt a ha)])
      rw [legMap_of_forall_lt hw_lt, legBarBlocks, armBarBlocks_of_no_bar hw.ne_nil hnobar]
      simp [shuffleLegBlock, hany]
    · let B := (ltInit ++ [t]) ++ gtRun
      have hB_ne : B ≠ [] := by simp [B]
      have hB_nobar : legBarBlocks v B = [B] := armBarBlocks_of_no_bar hB_ne (no_bar_of_append
        (fun a ha ↦ (List.mem_append.mp ha).elim (fun h1 ↦ not_lt_of_gt (hinit_lt a h1))
          (fun h2 ↦ not_lt_of_gt ((List.mem_singleton.mp h2) ▸ ht_lt)))
        (fun c hc ↦ not_lt_of_gt (hgtRun c hc)))
      have hB_shuffle : shuffleLegBlock v B = ltInit ++ gtRun ++ [t] := by
        have hany : B.any (v < ·) = true := List.any_eq_true.mpr ⟨gtRun.head hgt_ne,
          List.mem_append_right _ (List.head_mem hgt_ne),
          decide_eq_true (hgtRun _ (List.head_mem hgt_ne))⟩
        have hrevB : B.reverse = gtRun.reverse ++ (t :: ltInit.reverse) := by
          simp [B, List.reverse_append, List.append_assoc]
        have hgt_rev_p : ∀ g ∈ gtRun.reverse, decide (v ≤ g) = true :=
          fun g hg ↦ decide_eq_true (le_of_lt (hgtRun g (List.mem_reverse.mp hg)))
        have ht_p : decide (v ≤ t) = false := decide_eq_false (not_le_of_gt ht_lt)
        have htwB : B.reverse.takeWhile (v ≤ ·) = gtRun.reverse := by
          rw [hrevB]; exact takeWhile_append_of_forall_of_head_not hgt_rev_p (fun _ ↦ ht_p)
        have hdwB : B.reverse.dropWhile (v ≤ ·) = t :: ltInit.reverse := by
          rw [hrevB]; exact dropWhile_append_of_forall_of_head_not hgt_rev_p (fun _ ↦ ht_p)
        rw [shuffleLegBlock]; simp [hany, htwB, hdwB]
      by_cases hrest2_ne : rest2 ≠ []
      · have hrest2_leg : IsLegWord v rest2 :=
          ⟨fun hv ↦ hw.1 (hw_B ▸ List.mem_append_right _ hv), hrest2_ne, hrest2_head hrest2_ne⟩
        have hB_last : v < B.getLast hB_ne := by
          rw [getLast_append_right hgt_ne hB_ne]; exact hgtRun _ (List.getLast_mem hgt_ne)
        have hlen2 : rest2.length < n := by
          have hB_pos : 0 < ((ltInit ++ [t]) ++ gtRun).length := by simp; omega
          rw [← hlen, hw_B, List.length_append]; omega
        rw [hw_B,
          legMap_block_append (fun y hy ↦ le_of_lt (hinit_lt y hy)) (le_of_lt ht_lt) hgt_ne hgtRun
            (fun h ↦ le_of_lt (hrest2_head h)),
          legBarBlocks, armBarBlocks_append_of_bar hB_ne hrest2_ne hB_last (hrest2_head hrest2_ne),
          show armBarBlocks v B = legBarBlocks v B from rfl, hB_nobar,
          show armBarBlocks v rest2 = legBarBlocks v rest2 from rfl,
          List.map_append, List.flatten_append, ih rest2.length hlen2 hrest2_leg rfl]
        simp [hB_shuffle]
      · simp only [ne_eq, Decidable.not_not] at hrest2_ne
        rw [hw_B, hrest2_ne, List.append_nil,
          legMap_single_block (fun y hy ↦ le_of_lt (hinit_lt y hy)) (le_of_lt ht_lt) hgt_ne hgtRun,
          hB_nobar]; simp [hB_shuffle]

/-- Concrete evaluation of $\mathsf{leg}_5(48731926) = 87439162$. -/
theorem legMap_example :
    legMap (5 : ℕ) [4, 8, 7, 3, 1, 9, 2, 6] = [8, 7, 4, 3, 9, 1, 6, 2] := by decide

end LegMap

/-! ### 5. Word Row and Column Inversions and Multiplicity Preservation -/

section Inversions

variable {α : Type*} [LinearOrder α]

/-- Row inversions of $w$: pairs $(t, r)$ with $t > r$ and $t$ to the left of $r$ in $w$. -/
@[expose] def wordRowInv (w : List α) : Finset (α × α) :=
  ((Finset.univ : Finset (Fin w.length × Fin w.length)).filter
    (fun p ↦ p.1 < p.2 ∧ w[p.2.1] < w[p.1.1])).image (fun p ↦ (w[p.1.1], w[p.2.1]))

/-- Unfolding equation for `wordRowInv`. -/
theorem wordRowInv_def (w : List α) : wordRowInv w =
    ((Finset.univ : Finset (Fin w.length × Fin w.length)).filter
      (fun p ↦ p.1 < p.2 ∧ w[p.2.1] < w[p.1.1])).image (fun p ↦ (w[p.1.1], w[p.2.1])) := rfl

@[simp, grind =] theorem mem_wordRowInv_iff {w : List α} {p : α × α} :
    p ∈ wordRowInv w ↔ ∃ i j : Fin w.length, i < j ∧ p.2 < p.1 ∧ w[i.1] = p.1 ∧ w[j.1] = p.2 := by
  rcases p with ⟨t, r⟩
  simp only [wordRowInv, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists, Prod.mk.injEq]
  exact ⟨fun ⟨i, j, ⟨hij, hlt⟩, hi, hj⟩ ↦ ⟨i, j, hij, hi ▸ hj ▸ hlt, hi, hj⟩,
    fun ⟨i, j, hij, hlt, hi, hj⟩ ↦ ⟨i, j, ⟨hij, by rw [hi, hj]; exact hlt⟩, hi, hj⟩⟩

@[simp] theorem wordRowInv_nil : wordRowInv ([] : List α) = ∅ := by ext p; simp

/-- Recursive characterization of `wordRowInv (x :: xs)`. -/
theorem mem_wordRowInv_cons {x : α} {xs : List α} {t r : α} :
    (t, r) ∈ wordRowInv (x :: xs) ↔ (t = x ∧ r ∈ xs ∧ r < x) ∨ (t, r) ∈ wordRowInv xs := by
  rw [mem_wordRowInv_iff, mem_wordRowInv_iff]; constructor
  · rintro ⟨i, j, hij, hlt, hi, hj⟩
    rcases Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le i) hij))
      with ⟨j', rfl⟩
    by_cases hi0 : i = 0
    · subst hi0; left
      simp only [Fin.val_zero, List.getElem_cons_zero] at hi
      simp only [Fin.val_succ, List.getElem_cons_succ] at hj
      exact ⟨hi.symm, hj ▸ List.getElem_mem j'.isLt, hi ▸ hlt⟩
    · right; rcases Fin.exists_succ_eq.mpr hi0 with ⟨i', rfl⟩
      simp only [Fin.val_succ, List.getElem_cons_succ] at hi hj
      exact ⟨i', j', Fin.succ_lt_succ_iff.mp hij, hlt, hi, hj⟩
  · rintro (⟨rfl, hr_mem, hlt⟩ | ⟨i', j', hij, hlt, hi, hj⟩)
    · rcases List.mem_iff_getElem.mp hr_mem with ⟨k, hk, hget⟩
      exact ⟨⟨0, Nat.succ_pos _⟩, ⟨k + 1, Nat.succ_lt_succ hk⟩,
        Fin.mk_lt_mk.mpr (Nat.succ_pos k), hlt, rfl, hget⟩
    · exact ⟨i'.succ, j'.succ, Fin.succ_lt_succ_iff.mpr hij, hlt, hi, hj⟩

/-- Per-element row inversion multiplicity at smaller entry $r$. -/
def wordRowInvCount (w : List α) (r : α) : ℕ := ((wordRowInv w).filter (fun p ↦ p.2 = r)).card

/-- Unfolding equation for `wordRowInvCount`. -/
theorem wordRowInvCount_def (w : List α) (r : α) :
    wordRowInvCount w r = ((wordRowInv w).filter (fun p ↦ p.2 = r)).card := by rfl

@[simp] theorem wordRowInvCount_nil (r : α) : wordRowInvCount ([] : List α) r = 0 := by
  simp [wordRowInvCount]

/-- If $r \notin w$, then `wordRowInvCount w r = 0`. -/
theorem wordRowInvCount_eq_zero_of_not_mem {w : List α} {r : α} (hr : r ∉ w) :
    wordRowInvCount w r = 0 := by
  rw [wordRowInvCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp heq; rcases mem_wordRowInv_iff.mp hp with ⟨_, j, _, _, _, hj⟩
  exact hr (heq ▸ hj ▸ List.getElem_mem j.isLt)

/-- Recursive evaluation of `wordRowInvCount` on duplicate-free `x :: xs`. -/
theorem wordRowInvCount_cons_of_nodup {x r : α} {xs : List α} (hnodup : (x :: xs).Nodup) :
    wordRowInvCount (x :: xs) r =
      if r ∈ xs then (if r < x then 1 else 0) + wordRowInvCount xs r else 0 := by
  rcases List.nodup_cons.mp hnodup with ⟨hx_not_mem, _⟩
  split_ifs with hr hlt
  · have hset : (wordRowInv (x :: xs)).filter (fun p ↦ p.2 = r) =
        insert (x, r) ((wordRowInv xs).filter (fun p ↦ p.2 = r)) := by
      ext ⟨t, r'⟩; simp only [Finset.mem_filter, Finset.mem_insert, Prod.mk.injEq,
        mem_wordRowInv_cons]
      exact ⟨fun ⟨h, hr'⟩ ↦
          h.elim (fun ⟨ht, _, _⟩ ↦ Or.inl ⟨ht, hr'⟩) (fun hxs ↦ Or.inr ⟨hxs, hr'⟩),
        fun h ↦ h.elim (fun ⟨ht, hr'⟩ ↦ ⟨Or.inl ⟨ht, hr' ▸ hr, hr' ▸ hlt⟩, hr'⟩)
          (fun ⟨hxs, hr'⟩ ↦ ⟨Or.inr hxs, hr'⟩)⟩
    have hnotmem : (x, r) ∉ (wordRowInv xs).filter (fun p ↦ p.2 = r) := fun hmem ↦ by
      rcases mem_wordRowInv_iff.mp (Finset.mem_filter.mp hmem).1 with ⟨i, _, _, _, hi, _⟩
      have hmem_xs : xs[i.1] ∈ xs := List.getElem_mem i.isLt
      rw [hi] at hmem_xs; exact hx_not_mem hmem_xs
    rw [wordRowInvCount, wordRowInvCount, hset, Finset.card_insert_of_notMem hnotmem]; omega
  · rw [Nat.zero_add, wordRowInvCount, wordRowInvCount]; congr 1; ext ⟨t, r'⟩
    simp only [Finset.mem_filter, mem_wordRowInv_cons]
    exact ⟨fun ⟨h, hr'⟩ ↦ h.elim (fun ⟨_, _, hlt'⟩ ↦ (hlt (hr' ▸ hlt')).elim)
        (fun hxs ↦ ⟨hxs, hr'⟩), fun ⟨hxs, hr'⟩ ↦ ⟨Or.inr hxs, hr'⟩⟩
  · rw [wordRowInvCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨t, r'⟩ hp rfl; rcases mem_wordRowInv_cons.mp hp with ⟨_, hr', _⟩ | hxs
    · exact hr hr'
    · rcases mem_wordRowInv_iff.mp hxs with ⟨_, j, _, _, _, hj⟩
      exact hr (hj ▸ List.getElem_mem j.isLt)

/-- Append decomposition of `wordRowInvCount` on duplicate-free `w₁ ++ w₂`. -/
theorem wordRowInvCount_append_of_nodup {w₁ w₂ : List α} (hnodup : (w₁ ++ w₂).Nodup) (r : α) :
    wordRowInvCount (w₁ ++ w₂) r = if r ∈ w₁ then wordRowInvCount w₁ r
      else if r ∈ w₂ then (w₁.filter (r < ·)).length + wordRowInvCount w₂ r else 0 := by
  induction w₁ with
  | nil =>
    simp only [List.nil_append, List.not_mem_nil, ↓reduceIte, List.filter_nil, List.length_nil,
      Nat.zero_add]
    by_cases hr : r ∈ w₂ <;> simp [hr, wordRowInvCount_eq_zero_of_not_mem]
  | cons x xs ih =>
    simp only [List.cons_append] at hnodup ⊢
    rcases List.nodup_cons.mp hnodup with ⟨hx_not_app, hnodup_rest⟩
    have hx_not_xs : x ∉ xs := fun h ↦ hx_not_app (List.mem_append_left _ h)
    rw [wordRowInvCount_cons_of_nodup hnodup, ih hnodup_rest,
      wordRowInvCount_cons_of_nodup (List.nodup_cons.mpr
        ⟨hx_not_xs, (List.nodup_append.mp hnodup_rest).1⟩)]
    by_cases hrx : r = x
    · subst hrx; simp [hx_not_app, hx_not_xs]
    · by_cases hrxs : r ∈ xs
      · simp [hrx, hrxs,
          show r ∉ w₂ from fun hw₂ ↦ (List.nodup_append.mp hnodup_rest).2.2 r hrxs r hw₂ rfl]
      · by_cases hrw₂ : r ∈ w₂
        · by_cases hlt : r < x <;> simp [hrx, hrxs, hrw₂, hlt]; omega
        · simp [hrx, hrxs, hrw₂]

private theorem wordRowInvCount_armMap_aux {u : α} {w : List α}
    (hnodup : (u :: w).Nodup) (hw : w = [] ∨ IsArmWord u w) (r : α) :
    wordRowInvCount (armMap u w) r = (if r ∈ w ∧ r < u then 1 else 0) + wordRowInvCount w r := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases hw with rfl | hw
    · simp
    · rcases List.nodup_cons.mp hnodup with ⟨hu_not_w, hw_nodup⟩
      rcases List.exists_cons_of_ne_nil hw.ne_nil with ⟨x, xs, rfl⟩
      rcases List.nodup_cons.mp hw_nodup with ⟨hx_not_xs, hxs_nodup⟩
      rcases hw.lt_or_gt_of_mem List.mem_cons_self with hx | hx
      · rcases exists_armBlock_of_head_lt hw hx with
          ⟨ltRun, z, gtTail, rest2, hdecomp, hlt_ne, hltRun, hz_gt, hgtTail, hrest2_head⟩
        let B := ltRun ++ (z :: gtTail); let B' := z :: (ltRun ++ gtTail)
        have hdecompB : x :: xs = B ++ rest2 := hdecomp
        have harm_eq : armMap u (x :: xs) = B' ++ armMap u rest2 :=
          hdecomp ▸ armMap_block_append hlt_ne hltRun (le_of_lt hz_gt)
            (fun g hg ↦ le_of_lt (hgtTail g hg)) hrest2_head
        have hB'_perm : B'.Perm B := by
          simpa [B', B, List.append_assoc] using
            (List.perm_middle (l₁ := ltRun) (a := z) (l₂ := gtTail)).symm
        have hnodup_B_rest2 : (B ++ rest2).Nodup := hdecompB ▸ hw_nodup
        have hnodup_B'_arm : (B' ++ armMap u rest2).Nodup :=
          (hB'_perm.append (armMap_perm u rest2)).nodup_iff.mpr hnodup_B_rest2
        have hnodup_B : B.Nodup := (List.nodup_append.mp hnodup_B_rest2).1
        have hnodup_B' : B'.Nodup := hB'_perm.nodup_iff.mpr hnodup_B
        have hrest2_arm : rest2 = [] ∨ IsArmWord u rest2 :=
          if hr2 : rest2 = [] then Or.inl hr2 else Or.inr (hw.of_suffix hr2 ⟨B, hdecompB.symm⟩)
        have hnodup_u_rest2 : (u :: rest2).Nodup :=
          List.nodup_cons.mpr ⟨fun hu ↦ hu_not_w (hdecompB ▸ List.mem_append_right _ hu),
            (List.nodup_append.mp hnodup_B_rest2).2.1⟩
        have hlen2 : rest2.length < n := by
          have hpos : 0 < (ltRun ++ (z :: gtTail)).length := by simp; omega
          rw [← hlen, hdecomp, List.length_append]; omega
        have hih := ih rest2.length hlen2 hnodup_u_rest2 hrest2_arm rfl
        rw [harm_eq, hdecompB, wordRowInvCount_append_of_nodup hnodup_B'_arm,
          wordRowInvCount_append_of_nodup hnodup_B_rest2]
        by_cases hrB : r ∈ B
        · have hrB' : r ∈ B' := hB'_perm.mem_iff.mpr hrB
          simp only [hrB, hrB', List.mem_append, true_or, ↓reduceIte]
          rw [show B' = z :: (ltRun ++ gtTail) from rfl, show B = ltRun ++ (z :: gtTail) from rfl,
            wordRowInvCount_cons_of_nodup hnodup_B', wordRowInvCount_append_of_nodup hnodup_B,
            wordRowInvCount_append_of_nodup (List.nodup_cons.mp hnodup_B').2]
          rcases List.mem_append.mp hrB with hr_lt | hr_zgt
          · simp [hr_lt, hltRun r hr_lt, lt_trans (hltRun r hr_lt) hz_gt]
          · rcases List.mem_cons.mp hr_zgt with heq_rz | hr_gt
            · rw [heq_rz, wordRowInvCount_cons_of_nodup (List.nodup_append.mp hnodup_B).2.1]
              have hz_nl : z ∉ ltRun :=
                fun h ↦ (List.nodup_cons.mp hnodup_B').1 (List.mem_append_left _ h)
              have hz_ng : z ∉ gtTail :=
                fun h ↦ (List.nodup_cons.mp hnodup_B').1 (List.mem_append_right _ h)
              have hfilt_z : ltRun.filter (z < ·) = [] := List.filter_eq_nil_iff.mpr
                (fun a ha ↦ by simp [not_lt_of_gt (lt_trans (hltRun a ha) hz_gt)])
              simp [hz_nl, hz_ng, not_lt_of_gt hz_gt, hfilt_z]
            · have hz_nodup : (z :: gtTail).Nodup := (List.nodup_append.mp hnodup_B).2.1
              have hr_nl : r ∉ ltRun := fun h ↦ lt_asymm (hltRun r h) (hgtTail r hr_gt)
              have hr_nez : r ≠ z := fun heq ↦ (List.nodup_cons.mp hz_nodup).1 (heq ▸ hr_gt)
              rw [wordRowInvCount_cons_of_nodup hz_nodup]
              by_cases hrz : r < z <;>
                simp [hr_nl, hr_gt, hr_nez, not_lt_of_gt (hgtTail r hr_gt), hrz]; omega
        · have hrB' : r ∉ B' := mt hB'_perm.mem_iff.mp hrB
          by_cases hr2 : r ∈ rest2
          · have hr2' : r ∈ armMap u rest2 := mem_armMap_iff.mpr hr2
            have hfilt_len := (hB'_perm.filter (r < ·)).length_eq
            by_cases hru : r < u <;> simp [hrB, hrB', hr2, hr2', hru, hfilt_len, hih]; omega
          · simp [hrB, hrB', hr2, mt mem_armMap_iff.mp hr2]
      · have hxs_arm : xs = [] ∨ IsArmWord u xs :=
          if hxs_nil : xs = [] then Or.inl hxs_nil else Or.inr (hw.of_suffix hxs_nil ⟨[x], rfl⟩)
        have hnodup_u_xs : (u :: xs).Nodup :=
          List.nodup_cons.mpr ⟨fun hu ↦ hu_not_w (List.mem_cons_of_mem x hu), hxs_nodup⟩
        have hih := ih xs.length (by simp [← hlen]) hnodup_u_xs hxs_arm rfl
        have harm_nodup : (x :: armMap u xs).Nodup :=
          List.nodup_cons.mpr ⟨mt mem_armMap_iff.mp hx_not_xs, nodup_armMap_iff.mpr hxs_nodup⟩
        rw [armMap_cons_of_gt hx, wordRowInvCount_cons_of_nodup harm_nodup,
          wordRowInvCount_cons_of_nodup hw_nodup]
        by_cases hrx : r = x
        · subst hrx; simp [hx_not_xs, not_lt_of_gt hx]
        · by_cases hrxs : r ∈ xs
          · by_cases hru : r < u <;> simp [hrx, hrxs, hru, hih]; omega
          · simp [hrx, hrxs]

/-- Exact effect of $\mathsf{arm}_u$ on per-element row inversion multiplicities. -/
theorem wordRowInvCount_armMap {u : α} {w : List α} (hnodup : (u :: w).Nodup)
    (hw : IsArmWord u w) (r : α) :
    wordRowInvCount (armMap u w) r = (if r ∈ w ∧ r < u then 1 else 0) + wordRowInvCount w r :=
  wordRowInvCount_armMap_aux hnodup (Or.inr hw) r

/-- Row-inversion multiplicity identity for $\mathsf{arm}_u$. -/
theorem wordRowInvCount_armMap_eq_cons {u : α} {w : List α} (hnodup : (u :: w).Nodup)
    (hw : IsArmWord u w) (r : α) : wordRowInvCount (armMap u w) r = wordRowInvCount (u :: w) r := by
  rw [wordRowInvCount_armMap hnodup hw, wordRowInvCount_cons_of_nodup hnodup]
  by_cases hr : r ∈ w <;> simp [hr, wordRowInvCount_eq_zero_of_not_mem]

/-- Support-set corollary of `wordRowInvCount_armMap_eq_cons`. -/
theorem wordRowInv_rightSupport_armMap_eq_cons {u : α} {w : List α} (hnodup : (u :: w).Nodup)
    (hw : IsArmWord u w) :
    (wordRowInv (armMap u w)).image Prod.snd = (wordRowInv (u :: w)).image Prod.snd := by
  ext r; simp only [Finset.mem_image, Prod.exists, exists_eq_right]
  have hpos_iff : ∀ l : List α, (∃ t, (t, r) ∈ wordRowInv l) ↔ 0 < wordRowInvCount l r := by
    intro l; rw [wordRowInvCount, Finset.card_pos, Finset.Nonempty]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨(t, r), Finset.mem_filter.mpr ⟨ht, rfl⟩⟩,
      fun ⟨⟨t, _⟩, hmem⟩ ↦ by rcases Finset.mem_filter.mp hmem with ⟨ht, rfl⟩; exact ⟨t, ht⟩⟩
  rw [hpos_iff, hpos_iff, wordRowInvCount_armMap_eq_cons hnodup hw r]

/-- Column inversions of $w$ (read bottom-to-top): pairs $(d, c)$ with $d > c$ and $d$ above $c$. -/
@[expose] def wordColInv (w : List α) : Finset (α × α) :=
  ((Finset.univ : Finset (Fin w.length × Fin w.length)).filter
    (fun p ↦ p.1 < p.2 ∧ w[p.1.1] < w[p.2.1])).image (fun p ↦ (w[p.2.1], w[p.1.1]))
/-- Unfolding equation for `wordColInv`. -/
theorem wordColInv_def (w : List α) : wordColInv w =
    ((Finset.univ : Finset (Fin w.length × Fin w.length)).filter
      (fun p ↦ p.1 < p.2 ∧ w[p.1.1] < w[p.2.1])).image (fun p ↦ (w[p.2.1], w[p.1.1])) := rfl

@[simp, grind =] theorem mem_wordColInv_iff {w : List α} {p : α × α} :
    p ∈ wordColInv w ↔ ∃ i j : Fin w.length, i < j ∧ p.2 < p.1 ∧ w[i.1] = p.2 ∧ w[j.1] = p.1 := by
  rcases p with ⟨d, c⟩
  simp only [wordColInv, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists, Prod.mk.injEq]
  exact ⟨fun ⟨i, j, ⟨hij, hlt⟩, hj, hi⟩ ↦ ⟨i, j, hij, hi ▸ hj ▸ hlt, hi, hj⟩,
    fun ⟨i, j, hij, hlt, hi, hj⟩ ↦ ⟨i, j, ⟨hij, by rw [hi, hj]; exact hlt⟩, hj, hi⟩⟩
@[simp] theorem wordColInv_nil : wordColInv ([] : List α) = ∅ := by ext p; simp

/-- Order-dual correspondence between column inversions and row inversions. -/
theorem mem_wordColInv_iff_orderDual {w : List α} {d c : α} :
    (d, c) ∈ wordColInv w ↔
      (OrderDual.toDual c, OrderDual.toDual d) ∈ wordRowInv (w.map OrderDual.toDual) := by
  rw [mem_wordColInv_iff, mem_wordRowInv_iff]
  refine ⟨fun ⟨i, j, hij, hlt, hi, hj⟩ ↦ ⟨⟨i.1, by simp [i.isLt]⟩, ⟨j.1, by simp [j.isLt]⟩, hij,
    hlt, by simp [hi], by simp [hj]⟩, fun ⟨i, j, hij, hlt, hi, hj⟩ ↦ ?_⟩
  have hi' : i.1 < w.length := by simpa using i.isLt
  have hj' : j.1 < w.length := by simpa using j.isLt
  simp only [List.getElem_map, OrderDual.toDual.injective.eq_iff] at hi hj
  exact ⟨⟨i.1, hi'⟩, ⟨j.1, hj'⟩, hij, hlt, hi, hj⟩

/-- Per-element column inversion multiplicity at larger (upper) entry $d$. -/
def wordColInvCount (w : List α) (d : α) : ℕ := ((wordColInv w).filter (fun p ↦ p.1 = d)).card
/-- Unfolding equation for `wordColInvCount`. -/
theorem wordColInvCount_def (w : List α) (d : α) :
    wordColInvCount w d = ((wordColInv w).filter (fun p ↦ p.1 = d)).card := by rfl

/-- Order-dual identity expressing `wordColInvCount` in terms of `wordRowInvCount`. -/
theorem wordColInvCount_eq_wordRowInvCount_orderDual (w : List α) (d : α) :
    wordColInvCount w d = wordRowInvCount (w.map OrderDual.toDual) (OrderDual.toDual d) := by
  rw [wordColInvCount, wordRowInvCount]
  refine Finset.card_bij (fun p _ ↦ (OrderDual.toDual p.2, OrderDual.toDual p.1)) ?_ ?_ ?_
  · rintro ⟨d', c⟩ hp; rcases Finset.mem_filter.mp hp with ⟨hmem, rfl⟩
    exact Finset.mem_filter.mpr ⟨mem_wordColInv_iff_orderDual.mp hmem, rfl⟩
  · rintro ⟨d₁, c₁⟩ _ ⟨d₂, c₂⟩ _ heq
    simp only [Prod.mk.injEq, OrderDual.toDual.injective.eq_iff] at heq; exact Prod.ext heq.2 heq.1
  · rintro ⟨c', d'⟩ hq; rcases Finset.mem_filter.mp hq with ⟨hmem, heq⟩
    refine ⟨(OrderDual.ofDual d', OrderDual.ofDual c'), ?_, by simp⟩
    refine Finset.mem_filter.mpr ⟨?_, by simpa using congrArg OrderDual.ofDual heq⟩
    rw [mem_wordColInv_iff_orderDual]; simpa using hmem

@[simp] theorem wordColInvCount_nil (d : α) : wordColInvCount ([] : List α) d = 0 := by
  simp [wordColInvCount]
/-- If $d \notin w$, then `wordColInvCount w d = 0`. -/
theorem wordColInvCount_eq_zero_of_not_mem {w : List α} {d : α} (hd : d ∉ w) :
    wordColInvCount w d = 0 := by
  rw [wordColInvCount_eq_wordRowInvCount_orderDual]
  apply wordRowInvCount_eq_zero_of_not_mem; simp [hd]

/-- Recursive evaluation of `wordColInvCount` on duplicate-free `x :: xs`. -/
theorem wordColInvCount_cons_of_nodup {x d : α} {xs : List α} (hnodup : (x :: xs).Nodup) :
    wordColInvCount (x :: xs) d =
      if d ∈ xs then (if x < d then 1 else 0) + wordColInvCount xs d else 0 := by
  rw [wordColInvCount_eq_wordRowInvCount_orderDual, List.map_cons,
    wordRowInvCount_cons_of_nodup (hnodup.map OrderDual.toDual.injective),
    ← wordColInvCount_eq_wordRowInvCount_orderDual]; simp

/-- Append decomposition of `wordColInvCount` on duplicate-free `w₁ ++ w₂`. -/
theorem wordColInvCount_append_of_nodup {w₁ w₂ : List α} (hnodup : (w₁ ++ w₂).Nodup) (d : α) :
    wordColInvCount (w₁ ++ w₂) d = if d ∈ w₁ then wordColInvCount w₁ d
      else if d ∈ w₂ then (w₁.filter (· < d)).length + wordColInvCount w₂ d else 0 := by
  have hmap_nodup : (w₁.map OrderDual.toDual ++ w₂.map OrderDual.toDual).Nodup := by
    rw [← List.map_append]; exact hnodup.map OrderDual.toDual.injective
  rw [wordColInvCount_eq_wordRowInvCount_orderDual, List.map_append,
    wordRowInvCount_append_of_nodup hmap_nodup, ← wordColInvCount_eq_wordRowInvCount_orderDual,
    ← wordColInvCount_eq_wordRowInvCount_orderDual]
  have hfilt : ((w₁.map OrderDual.toDual).filter (OrderDual.toDual d < ·)).length =
      (w₁.filter (· < d)).length := by rw [List.filter_map, List.length_map]; rfl
  simp [hfilt]

private theorem wordColInvCount_legMap_aux {v : α} {w : List α}
    (hnodup : (v :: w).Nodup) (hw : w = [] ∨ IsLegWord v w) (d : α) :
    wordColInvCount (legMap v w) d + (if d ∈ w ∧ v < d then 1 else 0) = wordColInvCount w d := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases hw with rfl | hw
    · simp
    · rcases List.nodup_cons.mp hnodup with ⟨hv_not_w, hw_nodup⟩
      rcases exists_legBlock_of_isLegWord hw with hw_lt |
        ⟨ltInit, t, gtRun, rest2, hw_B, hinit_lt, ht_lt, hgt_ne, hgtRun, hrest2_head⟩
      · rw [legMap_of_forall_lt hw_lt]
        by_cases hd : d ∈ w
        · simp [hd, not_lt_of_gt (hw_lt d hd)]
        · simp [hd]
      · let B := (ltInit ++ [t]) ++ gtRun; let B' := ltInit ++ gtRun ++ [t]
        have hw_B' : w = B ++ rest2 := hw_B
        have hleg_eq : legMap v w = B' ++ legMap v rest2 :=
          hw_B ▸ legMap_block_append (fun y hy ↦ le_of_lt (hinit_lt y hy)) (le_of_lt ht_lt)
            hgt_ne hgtRun (fun h ↦ le_of_lt (hrest2_head h))
        have hB'_perm : B'.Perm B := by
          simp only [B', B, List.append_assoc]
          exact List.Perm.append_left ltInit (List.perm_append_singleton t gtRun)
        have hnodup_B_rest2 : (B ++ rest2).Nodup := hw_B' ▸ hw_nodup
        have hnodup_B'_leg : (B' ++ legMap v rest2).Nodup :=
          (hB'_perm.append (legMap_perm v rest2)).nodup_iff.mpr hnodup_B_rest2
        have hnodup_B : B.Nodup := (List.nodup_append.mp hnodup_B_rest2).1
        have hnodup_B' : B'.Nodup := hB'_perm.nodup_iff.mpr hnodup_B
        have hrest2_leg : rest2 = [] ∨ IsLegWord v rest2 :=
          if hr2 : rest2 = [] then Or.inl hr2 else
            Or.inr ⟨fun hv ↦ hv_not_w (hw_B' ▸ List.mem_append_right _ hv), hr2, hrest2_head hr2⟩
        have hnodup_v_rest2 : (v :: rest2).Nodup :=
          List.nodup_cons.mpr ⟨fun hv ↦ hv_not_w (hw_B' ▸ List.mem_append_right _ hv),
            (List.nodup_append.mp hnodup_B_rest2).2.1⟩
        have hlen2 : rest2.length < n := by
          have hpos : 0 < ((ltInit ++ [t]) ++ gtRun).length := by simp; omega
          rw [← hlen, hw_B, List.length_append]; omega
        have hih := ih rest2.length hlen2 hnodup_v_rest2 hrest2_leg rfl
        rw [hleg_eq, hw_B', wordColInvCount_append_of_nodup hnodup_B'_leg,
          wordColInvCount_append_of_nodup hnodup_B_rest2]
        by_cases hdB : d ∈ B
        · have hdB' : d ∈ B' := hB'_perm.mem_iff.mpr hdB
          simp only [hdB, hdB', List.mem_append, true_or, ↓reduceIte]
          have hnodup_init_t : (ltInit ++ [t]).Nodup := (List.nodup_append.mp hnodup_B).1
          rw [show B' = (ltInit ++ gtRun) ++ [t] from rfl,
            show B = (ltInit ++ [t]) ++ gtRun from rfl,
            wordColInvCount_append_of_nodup hnodup_B', wordColInvCount_append_of_nodup hnodup_B,
            wordColInvCount_append_of_nodup (List.nodup_append.mp hnodup_B').1,
            wordColInvCount_append_of_nodup hnodup_init_t]
          rcases List.mem_append.mp hdB with hd_lt | hd_gt
          · rcases List.mem_append.mp hd_lt with hd_init | hd_t
            · simp [hd_init, not_lt_of_gt (hinit_lt d hd_init)]
            · rw [List.mem_singleton.mp hd_t]
              have ht_ni : t ∉ ltInit := fun h ↦
                (List.nodup_append.mp hnodup_init_t).2.2 t h t (List.mem_singleton.mpr rfl) rfl
              have ht_ng : t ∉ gtRun := fun h ↦ lt_asymm ht_lt (hgtRun t h)
              have hfilt_gt : gtRun.filter (· < t) = [] := List.filter_eq_nil_iff.mpr
                (fun g hg ↦ by simp [not_lt_of_gt (lt_trans ht_lt (hgtRun g hg))])
              simp [ht_ni, ht_ng, not_lt_of_gt ht_lt, hfilt_gt]
          · have hd_gt_v : v < d := hgtRun d hd_gt
            have hd_ni : d ∉ ltInit := fun h ↦ lt_asymm (hinit_lt d h) hd_gt_v
            have hd_net : d ≠ t := fun heq ↦ lt_asymm (heq ▸ ht_lt) hd_gt_v
            have hft : ([t].filter (· < d)).length = 1 := by simp [lt_trans ht_lt hd_gt_v]
            simp [hd_ni, hd_gt, hd_net, hd_gt_v, hft]; omega
        · have hdB' : d ∉ B' := mt hB'_perm.mem_iff.mp hdB
          by_cases hdr2 : d ∈ rest2
          · have hdr2' : d ∈ legMap v rest2 := mem_legMap_iff.mpr hdr2
            have hfilt_len := (hB'_perm.filter (· < d)).length_eq
            by_cases hvd : v < d <;> simp [hdB, hdB', hdr2, hdr2', hvd, hfilt_len, ← hih]; omega
          · simp [hdB, hdB', hdr2, mt mem_legMap_iff.mp hdr2]

/-- Exact effect of $\mathsf{leg}_v$ on per-element column inversion multiplicities. -/
theorem wordColInvCount_legMap {v : α} {w : List α} (hnodup : (v :: w).Nodup)
    (hw : IsLegWord v w) (d : α) :
    wordColInvCount (legMap v w) d + (if d ∈ w ∧ v < d then 1 else 0) = wordColInvCount w d :=
  wordColInvCount_legMap_aux hnodup (Or.inr hw) d

/-- Column-inversion multiplicity identity for $\mathsf{leg}_v$. -/
theorem wordColInvCount_cons_legMap_eq {v : α} {w : List α} (hnodup : (v :: w).Nodup)
    (hw : IsLegWord v w) (d : α) :
    wordColInvCount (v :: legMap v w) d = wordColInvCount w d := by
  rcases List.nodup_cons.mp hnodup with ⟨hv_not_w, hw_nodup⟩
  have hnodup_leg : (v :: legMap v w).Nodup :=
    List.nodup_cons.mpr ⟨mt mem_legMap_iff.mp hv_not_w, nodup_legMap_iff.mpr hw_nodup⟩
  rw [wordColInvCount_cons_of_nodup hnodup_leg, ← wordColInvCount_legMap hnodup hw d]
  by_cases hd : d ∈ w
  · simp only [mem_legMap_iff, hd, true_and, ↓reduceIte]; omega
  · simp [hd, wordColInvCount_eq_zero_of_not_mem (mt mem_legMap_iff.mp hd)]

/-- Support-set corollary of `wordColInvCount_cons_legMap_eq`. -/
theorem wordColInv_leftSupport_cons_legMap_eq {v : α} {w : List α} (hnodup : (v :: w).Nodup)
    (hw : IsLegWord v w) :
    (wordColInv (v :: legMap v w)).image Prod.fst = (wordColInv w).image Prod.fst := by
  ext d
  have hmem_fst : ∀ l : List α, d ∈ (wordColInv l).image Prod.fst ↔ ∃ c, (d, c) ∈ wordColInv l := by
    intro l; simp only [Finset.mem_image, Prod.exists]
    exact ⟨fun ⟨d', c, h, heq⟩ ↦ heq ▸ ⟨c, h⟩, fun ⟨c, h⟩ ↦ ⟨d, c, h, rfl⟩⟩
  have hpos_iff : ∀ l : List α, (∃ c, (d, c) ∈ wordColInv l) ↔ 0 < wordColInvCount l d := by
    intro l; rw [wordColInvCount, Finset.card_pos, Finset.Nonempty]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨(d, c), Finset.mem_filter.mpr ⟨hc, rfl⟩⟩,
      fun ⟨⟨_, c⟩, hmem⟩ ↦ by rcases Finset.mem_filter.mp hmem with ⟨hc, rfl⟩; exact ⟨c, hc⟩⟩
  rw [hmem_fst, hmem_fst, hpos_iff, hpos_iff, wordColInvCount_cons_legMap_eq hnodup hw d]

end Inversions
end Papers.arxiv_2203_15146
