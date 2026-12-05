module

public import Papers.arxiv_2203_08714.LexOrder

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Dołęga, Jonathan Novak, "Procesi's
   Conjecture on the Formanek-Weingarten Function is False", arXiv:2203.08714,
   https://arxiv.org/abs/2203.08714, DOI: https://doi.org/10.5802/crmath.391. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Bounded-Depth Binary Partition Trees and Concrete Partition Tables

Bounded-depth binary partition enumeration trees `BTree` and `ascPartsTree` for kernel-verified
counting and universal quantification over `d.Partition`, together with concrete partition tables
and interval cardinalities at `d = 6`, `13`, and `20`:
1. **Binary partition trees**: `BTree`, `ascPartsTree`, `card_partition_eq_size_ascPartsTree`,
   `card_filter_eq_countP_ascPartsTree`, and `forall_partition_iff_all_ascPartsTree`.
2. **Concrete partition tables and intervals**: `partitionsSix`, `part6One5`, `part6Two3`,
   `part13One6Seven`, `part13One5Two4`, `part20IntervalLo`, `part20IntervalHi`, `p(20) = 627`, and
   interval counts `151` and `152` on `((1, 2^2, 4, 11), (2, 5, 13)]`.

## Main declarations

- `Papers.arxiv_2203_08714.BTree`, `Papers.arxiv_2203_08714.ascPartsTree`,
  `Papers.arxiv_2203_08714.card_partition_eq_size_ascPartsTree`,
  `Papers.arxiv_2203_08714.card_filter_eq_countP_ascPartsTree`,
  `Papers.arxiv_2203_08714.forall_partition_iff_all_ascPartsTree`.
- `Papers.arxiv_2203_08714.partitionsSix`, `Papers.arxiv_2203_08714.part6One5`,
  `Papers.arxiv_2203_08714.part6Two3`, `Papers.arxiv_2203_08714.part13One6Seven`,
  `Papers.arxiv_2203_08714.part13One5Two4`, `Papers.arxiv_2203_08714.part20IntervalLo`,
  `Papers.arxiv_2203_08714.part20IntervalHi`.

## Source correspondence

`main.tex` (`arXiv:2203.08714`):
- Section 2 dictionary table for `d = 6` (lines 210--229): `partitionsSix`, `mem_partitionsSix`,
  `card_partition_six`, `dictLT_part6One5_part6Two3`, `card_parts_part6One5_lt_part6Two3`.
- Section 3 `d = 13` pair and `d = 20` interval (lines 305--338): `part13One6Seven`,
  `part13One5Two4`, `isDictSucc_part13One6Seven_part13One5Two4`, `part20IntervalLo`,
  `part20IntervalHi`, `card_partition_twenty`, `card_part20_interval_oc`,
  `card_part20_interval_cc`, `card_part20_interval_co`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_08714

/-! ### 1. Bounded-depth binary partition tree and filter-counting bridge -/

/-- Binary leaf tree over `α` supporting bounded-depth counting and filtering. -/
inductive BTree (α : Type*) where
  /-- Empty subtree with zero leaves. -/
  | empty : BTree α
  /-- Single leaf holding `a : α`. -/
  | leaf (a : α) : BTree α
  /-- Concatenation branch of `left` followed by `right` in order. -/
  | branch (left right : BTree α) : BTree α
  deriving DecidableEq, Repr

namespace BTree

/-- Number of leaves in a `BTree`. -/
@[expose] def size {α : Type*} : BTree α → ℕ
  | .empty => 0 | .leaf _ => 1 | .branch l r => l.size + r.size
/-- Count of leaves in a `BTree` satisfying `p`. -/
@[expose] def countP {α : Type*} (p : α → Bool) : BTree α → ℕ
  | .empty => 0 | .leaf a => if p a then 1 else 0 | .branch l r => l.countP p + r.countP p
/-- Boolean universal quantifier over the leaves of a `BTree`. -/
@[expose] def all {α : Type*} (p : α → Bool) : BTree α → Bool
  | .empty => true | .leaf a => p a | .branch l r => l.all p && r.all p
/-- Accumulator-based in-order filtered list extraction with recursion depth bounded by height. -/
@[expose] def filterAcc {α : Type*} (p : α → Bool) : BTree α → List α → List α
  | .empty, acc => acc
  | .leaf a, acc => if p a then a :: acc else acc
  | .branch l r, acc => l.filterAcc p (r.filterAcc p acc)
/-- In-order list of leaves satisfying `p`, computed without `List.append`. -/
@[expose] def filterList {α : Type*} (p : α → Bool) (t : BTree α) : List α := t.filterAcc p []
/-- In-order list of all leaves of a `BTree`. -/
@[expose] def toList {α : Type*} : BTree α → List α
  | .empty => [] | .leaf a => [a] | .branch l r => l.toList ++ r.toList

@[simp] theorem toList_empty {α : Type*} : (.empty : BTree α).toList = [] := rfl
@[simp] theorem toList_leaf {α : Type*} (a : α) : (BTree.leaf a).toList = [a] := rfl
@[simp] theorem toList_branch {α : Type*} (l r : BTree α) :
    (BTree.branch l r).toList = l.toList ++ r.toList := rfl
@[simp] theorem size_eq_length_toList {α : Type*} : ∀ t : BTree α, t.size = t.toList.length
  | .empty | .leaf _ => rfl
  | .branch l r => by simp [size, size_eq_length_toList l, size_eq_length_toList r]
@[simp] theorem countP_eq_countP_toList {α : Type*} (p : α → Bool) :
    ∀ t : BTree α, t.countP p = t.toList.countP p
  | .empty => rfl | .leaf _ => by simp [countP, List.countP_cons]
  | .branch l r => by
    simp [countP, countP_eq_countP_toList p l, countP_eq_countP_toList p r, List.countP_append]
@[simp] theorem all_eq_all_toList {α : Type*} (p : α → Bool) :
    ∀ t : BTree α, t.all p = t.toList.all p
  | .empty => rfl | .leaf _ => by simp [all]
  | .branch l r => by simp [all, all_eq_all_toList p l, all_eq_all_toList p r]
private theorem filterAcc_eq_filter_append {α : Type*} (p : α → Bool) :
    ∀ (t : BTree α) (acc : List α), t.filterAcc p acc = t.toList.filter p ++ acc
  | .empty, _ => rfl
  | .leaf _, _ => by
    simp only [filterAcc, toList_leaf, List.filter_cons, List.filter_nil]; split <;> rfl
  | .branch l r, acc => by
    simp only [filterAcc, toList_branch, List.filter_append, List.append_assoc]
    rw [filterAcc_eq_filter_append p r acc, filterAcc_eq_filter_append p l]
@[simp] theorem filterList_eq_filter_toList {α : Type*} (p : α → Bool) (t : BTree α) :
    t.filterList p = t.toList.filter p := by
  rw [filterList, filterAcc_eq_filter_append, List.append_nil]

end BTree

/-- Recursive binary-tree builder for nondecreasing partitions of `rem` with parts `≥ minP`. -/
@[expose] def ascPartsTreeGo : ℕ → ℕ → ℕ → List ℕ → BTree (List ℕ)
  | 0, _, _, _ => .empty
  | fuel + 1, rem, minP, revPref =>
    if Nat.blt rem (minP + minP) then
      if Nat.ble minP rem then .leaf (revPref.reverseAux [rem]) else .empty
    else
      .branch (ascPartsTreeGo fuel (rem - minP) minP (minP :: revPref))
              (ascPartsTreeGo fuel rem (minP + 1) revPref)
/-- Bounded-depth binary leaf tree of all nondecreasing part lists of `d` in dictionary order. -/
@[expose] def ascPartsTree (d : ℕ) : BTree (List ℕ) :=
  if Nat.beq d 0 then .leaf [] else ascPartsTreeGo (2 * d) d 1 []
/-- Defining formula for `ascPartsTree`. -/
theorem ascPartsTree_def (d : ℕ) :
    ascPartsTree d = if Nat.beq d 0 then .leaf [] else ascPartsTreeGo (2 * d) d 1 [] := by rfl

private def ascPartsSpec : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | fuel + 1, rem, minP =>
    if rem < minP + minP then if minP ≤ rem then [[rem]] else []
    else (ascPartsSpec fuel (rem - minP) minP).map (minP :: ·) ++ ascPartsSpec fuel rem (minP + 1)

private theorem toList_ascPartsTreeGo :
    ∀ (fuel rem minP : ℕ) (revPref : List ℕ),
      (ascPartsTreeGo fuel rem minP revPref).toList =
        (ascPartsSpec fuel rem minP).map (revPref.reverse ++ ·)
  | 0, _, _, _ => rfl
  | fuel + 1, rem, minP, revPref => by
    simp only [ascPartsTreeGo, ascPartsSpec, Nat.blt_eq, Nat.ble_eq]
    split_ifs with hlt hle
    · simp [List.reverseAux_eq]
    · rfl
    · rw [BTree.toList_branch, toList_ascPartsTreeGo fuel (rem - minP) minP (minP :: revPref),
        toList_ascPartsTreeGo fuel rem (minP + 1) revPref, List.map_append, List.map_map]
      exact congrArg (· ++ _) (List.map_congr_left fun xs _ ↦ by simp [List.append_assoc])

private theorem mem_ascPartsSpec_iff :
    ∀ {fuel rem minP : ℕ}, 1 ≤ minP → minP ≤ rem → 2 * rem < fuel + minP →
      ∀ {l : List ℕ},
        l ∈ ascPartsSpec fuel rem minP ↔ (∀ x ∈ l, minP ≤ x) ∧ l.sum = rem ∧ l.Pairwise (· ≤ ·)
  | 0, _, _, _, _, hfuel, _ => by omega
  | fuel + 1, rem, minP, hm, hmr, hfuel, l => by
    simp only [ascPartsSpec]
    split_ifs with h2
    · simp only [List.mem_singleton]
      refine ⟨fun h ↦ h ▸ ⟨fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hmr, by simp,
        List.pairwise_singleton _ _⟩, fun ⟨hl_ge, hl_sum, _⟩ ↦ ?_⟩
      rcases l with _ | ⟨a, _ | ⟨b, _⟩⟩
      · simp only [List.sum_nil] at hl_sum; omega
      · simp only [List.sum_singleton] at hl_sum; rw [hl_sum]
      · have := hl_ge a List.mem_cons_self
        have := hl_ge b (List.mem_cons_of_mem a List.mem_cons_self)
        simp only [List.sum_cons] at hl_sum; omega
    · rw [List.mem_append, List.mem_map]
      have ih1 : ∀ {t : List ℕ}, t ∈ ascPartsSpec fuel (rem - minP) minP ↔
          (∀ x ∈ t, minP ≤ x) ∧ t.sum = rem - minP ∧ t.Pairwise (· ≤ ·) :=
        mem_ascPartsSpec_iff hm (by omega) (by omega)
      have ih2 : ∀ {t : List ℕ}, t ∈ ascPartsSpec fuel rem (minP + 1) ↔
          (∀ x ∈ t, minP + 1 ≤ x) ∧ t.sum = rem ∧ t.Pairwise (· ≤ ·) :=
        mem_ascPartsSpec_iff (by omega) (by omega) (by omega)
      refine ⟨?_, ?_⟩
      · rintro (⟨t, ht, rfl⟩ | hl2)
        · obtain ⟨ht_ge, ht_sum, ht_sort⟩ := ih1.mp ht
          refine ⟨fun x hx ↦ ?_, by simp [ht_sum]; omega, List.pairwise_cons.mpr ⟨ht_ge, ht_sort⟩⟩
          rcases List.mem_cons.mp hx with rfl | hxt; exacts [le_rfl, ht_ge x hxt]
        · obtain ⟨hl_ge, hl_sum, hl_sort⟩ := ih2.mp hl2
          exact ⟨fun x hx ↦ le_trans (Nat.le_succ minP) (hl_ge x hx), hl_sum, hl_sort⟩
      · rintro ⟨hl_ge, hl_sum, hl_sort⟩
        rcases l with _ | ⟨a, t⟩
        · simp only [List.sum_nil] at hl_sum; omega
        · rcases eq_or_lt_of_le (hl_ge a List.mem_cons_self) with rfl | hlt
          · rw [List.pairwise_cons] at hl_sort; simp only [List.sum_cons] at hl_sum
            exact Or.inl ⟨t, ih1.mpr ⟨hl_sort.1, by omega, hl_sort.2⟩, rfl⟩
          · rw [List.pairwise_cons] at hl_sort
            refine Or.inr (ih2.mpr ⟨fun x hx ↦ ?_, hl_sum, List.pairwise_cons.mpr hl_sort⟩)
            rcases List.mem_cons.mp hx with rfl | hxt
            · omega
            · exact le_trans (by omega) (hl_sort.1 x hxt)

private theorem pairwise_ascPartsSpec :
    ∀ {fuel rem minP : ℕ}, 1 ≤ minP → minP ≤ rem → 2 * rem < fuel + minP →
      (ascPartsSpec fuel rem minP).Pairwise (List.Lex (· < ·))
  | 0, _, _, _, _, hfuel => by omega
  | fuel + 1, rem, minP, hm, hmr, hfuel => by
    simp only [ascPartsSpec]
    split_ifs with h2
    · exact List.pairwise_singleton _ _
    · rw [List.pairwise_append]
      have ih1 := pairwise_ascPartsSpec (fuel := fuel) (rem := rem - minP) (minP := minP)
        hm (by omega) (by omega)
      have ih2 := pairwise_ascPartsSpec (fuel := fuel) (rem := rem) (minP := minP + 1)
        (by omega) (by omega) (by omega)
      refine ⟨ih1.map (minP :: ·) (fun _ _ h ↦ List.Lex.cons h), ih2, fun x hx y hy ↦ ?_⟩
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      have hy_mem := (mem_ascPartsSpec_iff (fuel := fuel) (by omega) (by omega) (by omega)).mp hy
      cases y with
      | nil => have hys := hy_mem.2.1; simp only [List.sum_nil] at hys; omega
      | cons b _ => have := hy_mem.1 b List.mem_cons_self; exact List.Lex.rel (by omega)

theorem mem_toList_ascPartsTree_iff {d : ℕ} {l : List ℕ} :
    l ∈ (ascPartsTree d).toList ↔ (∀ x ∈ l, 0 < x) ∧ l.sum = d ∧ l.Pairwise (· ≤ ·) := by
  rw [ascPartsTree_def]; simp only [Nat.beq_eq]
  split_ifs with hd
  · subst hd; simp only [BTree.toList_leaf, List.mem_singleton]
    refine ⟨fun h ↦ h ▸ ⟨by simp, rfl, List.Pairwise.nil⟩, fun ⟨hpos, hsum, _⟩ ↦ ?_⟩
    cases l with
    | nil => rfl
    | cons a _ => have := hpos a List.mem_cons_self; simp only [List.sum_cons] at hsum; omega
  · rw [toList_ascPartsTreeGo, List.reverse_nil]
    have hspec := mem_ascPartsSpec_iff (fuel := 2 * d) (l := l) le_rfl (Nat.pos_of_ne_zero hd)
      (by omega)
    simpa [Nat.pos_iff_ne_zero, Nat.one_le_iff_ne_zero] using hspec

/-- `(ascPartsTree d).toList` is strictly ordered by `List.Lex (· < ·)`. -/
theorem pairwise_toList_ascPartsTree (d : ℕ) :
    (ascPartsTree d).toList.Pairwise (List.Lex (· < ·)) := by
  rw [ascPartsTree_def]; simp only [Nat.beq_eq]
  split_ifs with hd
  · simp
  · rw [toList_ascPartsTreeGo, List.reverse_nil]
    simpa using pairwise_ascPartsSpec (fuel := 2 * d) le_rfl (Nat.pos_of_ne_zero hd) (by omega)
/-- `(ascPartsTree d).toList` contains no duplicate lists. -/
theorem nodup_toList_ascPartsTree (d : ℕ) : (ascPartsTree d).toList.Nodup :=
  (pairwise_toList_ascPartsTree d).imp fun h ↦ List.Lex.to_ne (h.imp fun _ _ hlt ↦ ne_of_lt hlt)
/-- Every partition's ascending part list appears in `(ascPartsTree d).toList`. -/
theorem ascParts_mem_toList_ascPartsTree {d : ℕ} (α : d.Partition) :
    ascParts α ∈ (ascPartsTree d).toList :=
  mem_toList_ascPartsTree_iff.mpr
    ⟨fun _ hx ↦ pos_of_mem_ascParts hx, ascParts_sum α, ascParts_sorted α⟩
/-- Image of `Finset.univ` under `ascParts` equals `(ascPartsTree d).toList.toFinset`. -/
theorem image_ascParts_univ_eq_toFinset_ascPartsTree (d : ℕ) :
    (Finset.univ : Finset d.Partition).image ascParts = (ascPartsTree d).toList.toFinset := by
  ext l
  simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
    mem_toList_ascPartsTree_iff]
  exact ⟨fun ⟨α, h⟩ ↦ h ▸ ⟨fun _ hx ↦ pos_of_mem_ascParts hx, ascParts_sum α, ascParts_sorted α⟩,
    fun ⟨hpos, hsum, hsort⟩ ↦ ⟨ofAscParts d l hpos hsum hsort, ascParts_ofAscParts ..⟩⟩
/-- For every `d : ℕ`, `Fintype.card d.Partition` equals `(ascPartsTree d).size`. -/
theorem card_partition_eq_size_ascPartsTree (d : ℕ) :
    Fintype.card d.Partition = (ascPartsTree d).size := by
  rw [← Finset.card_univ, ← Finset.card_image_of_injective _ ascParts_injective,
    image_ascParts_univ_eq_toFinset_ascPartsTree,
    List.toFinset_card_of_nodup (nodup_toList_ascPartsTree d), BTree.size_eq_length_toList]

theorem mem_filterList_ascPartsTree_iff {d : ℕ} (P : d.Partition → Prop) [DecidablePred P]
    (p : List ℕ → Bool) (hp : ∀ α : d.Partition, p (ascParts α) = decide (P α))
    (α : d.Partition) :
    ascParts α ∈ (ascPartsTree d).filterList p ↔ P α := by
  rw [BTree.filterList_eq_filter_toList, List.mem_filter, hp α, decide_eq_true_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨ascParts_mem_toList_ascPartsTree α, h⟩⟩

/-- Filter-counting bridge: `(Finset.univ.filter P).card = (ascPartsTree d).countP p` whenever `p`
decides `P` on `ascParts`. -/
theorem card_filter_eq_countP_ascPartsTree {d : ℕ} (P : d.Partition → Prop) [DecidablePred P]
    (p : List ℕ → Bool) (hp : ∀ α : d.Partition, p (ascParts α) = decide (P α)) :
    (Finset.univ.filter P).card = (ascPartsTree d).countP p := by
  have himg : (Finset.univ.filter P).image ascParts =
      ((ascPartsTree d).filterList p).toFinset := by
    ext l
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    refine ⟨fun ⟨α, hPα, h⟩ ↦ h ▸ (mem_filterList_ascPartsTree_iff P p hp α).mpr hPα, fun hl ↦ ?_⟩
    have hl' := BTree.filterList_eq_filter_toList p (ascPartsTree d) ▸ hl
    obtain ⟨hpos, hsum, hsort⟩ := mem_toList_ascPartsTree_iff.mp (List.mem_of_mem_filter hl')
    let α := ofAscParts d l hpos hsum hsort
    have hα : ascParts α = l := ascParts_ofAscParts ..
    exact ⟨α, (mem_filterList_ascPartsTree_iff P p hp α).mp (hα.symm ▸ hl), hα⟩
  have hnodup : ((ascPartsTree d).filterList p).Nodup := by
    rw [BTree.filterList_eq_filter_toList]; exact (nodup_toList_ascPartsTree d).filter p
  rw [← Finset.card_image_of_injective _ ascParts_injective, himg,
    List.toFinset_card_of_nodup hnodup, BTree.filterList_eq_filter_toList,
    ← List.countP_eq_length_filter, BTree.countP_eq_countP_toList]

/-- Universal-quantifier bridge: `(∀ α : d.Partition, P α) ↔ (ascPartsTree d).all p = true`. -/
theorem forall_partition_iff_all_ascPartsTree {d : ℕ} (P : d.Partition → Prop) [DecidablePred P]
    (p : List ℕ → Bool) (hp : ∀ α : d.Partition, p (ascParts α) = decide (P α)) :
    (∀ α : d.Partition, P α) ↔ (ascPartsTree d).all p = true := by
  rw [BTree.all_eq_all_toList, List.all_eq_true]
  refine ⟨fun h l hl ↦ ?_, fun h α ↦
    of_decide_eq_true ((hp α).symm.trans (h (ascParts α) (ascParts_mem_toList_ascPartsTree α)))⟩
  obtain ⟨hpos, hsum, hsort⟩ := mem_toList_ascPartsTree_iff.mp hl
  let α := ofAscParts d l hpos hsum hsort
  have hα : ascParts α = l := ascParts_ofAscParts ..
  rw [← hα, hp α, decide_eq_true_iff]; exact h α

/-! ### 2. Concrete partition tables and interval cardinalities at `d = 6`, `13`, `20` -/

/-- The partition `(1, 5)` of `6`. -/
def part6One5 : (6 : ℕ).Partition := ofAscParts 6 [1, 5] (by decide) (by decide) (by decide)
/-- The partition `(2, 2, 2)` of `6`. -/
def part6Two3 : (6 : ℕ).Partition := ofAscParts 6 [2, 2, 2] (by decide) (by decide) (by decide)
@[simp] theorem ascParts_part6One5 : ascParts part6One5 = [1, 5] := by simp [part6One5]
@[simp] theorem ascParts_part6Two3 : ascParts part6Two3 = [2, 2, 2] := by simp [part6Two3]
@[simp] theorem card_parts_part6One5 : part6One5.parts.card = 2 := by simp [part6One5]
@[simp] theorem card_parts_part6Two3 : part6Two3.parts.card = 3 := by simp [part6Two3]
/-- Length-inversion witness at `d = 6`: `(1, 5)` precedes `(2, 2, 2)` in dictionary order. -/
theorem dictLT_part6One5_part6Two3 : DictLT part6One5 part6Two3 := by
  rw [dictLT_def, ascParts_part6One5, ascParts_part6Two3]; exact List.Lex.rel (by decide)
/-- `(1, 5)` has strictly fewer parts (`2`) than `(2, 2, 2)` (`3`). -/
theorem card_parts_part6One5_lt_part6Two3 : part6One5.parts.card < part6Two3.parts.card := by
  rw [card_parts_part6One5, card_parts_part6Two3]; decide

/-- Exhaustive dictionary-ordered list of the `11` partitions of `6`. -/
def partitionsSix : List (6 : ℕ).Partition :=
  [ ofAscParts 6 [1, 1, 1, 1, 1, 1] (by decide) (by decide) (by decide),
    ofAscParts 6 [1, 1, 1, 1, 2] (by decide) (by decide) (by decide),
    ofAscParts 6 [1, 1, 1, 3] (by decide) (by decide) (by decide),
    ofAscParts 6 [1, 1, 2, 2] (by decide) (by decide) (by decide),
    ofAscParts 6 [1, 1, 4] (by decide) (by decide) (by decide),
    ofAscParts 6 [1, 2, 3] (by decide) (by decide) (by decide),
    part6One5, part6Two3,
    ofAscParts 6 [2, 4] (by decide) (by decide) (by decide),
    ofAscParts 6 [3, 3] (by decide) (by decide) (by decide),
    ofAscParts 6 [6] (by decide) (by decide) (by decide) ]
/-- Mapping `ascParts` over `partitionsSix` yields all `11` nondecreasing part lists of `6`. -/
theorem map_ascParts_partitionsSix :
    partitionsSix.map ascParts =
      [[1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 2], [1, 1, 1, 3], [1, 1, 2, 2], [1, 1, 4], [1, 2, 3],
        [1, 5], [2, 2, 2], [2, 4], [3, 3], [6]] := by simp [partitionsSix]
/-- `partitionsSix` is strictly sorted in dictionary order `DictLT`. -/
theorem pairwise_dictLT_partitionsSix : partitionsSix.Pairwise DictLT := by
  have hlex : (partitionsSix.map ascParts).Pairwise (List.Lex (· < ·)) := by
    rw [map_ascParts_partitionsSix]; decide
  exact ((List.pairwise_map (R := List.Lex (· < ·))).mp hlex).imp fun h ↦ (dictLT_def _ _).mpr h
/-- `partitionsSix` has no duplicate partitions. -/
theorem nodup_partitionsSix : partitionsSix.Nodup := pairwise_dictLT_partitionsSix.imp DictLT.ne
/-- Every partition of `6` belongs to `partitionsSix`. -/
theorem mem_partitionsSix (α : (6 : ℕ).Partition) : α ∈ partitionsSix := by
  have hmem : ascParts α ∈ (ascPartsTree 6).toList := ascParts_mem_toList_ascPartsTree α
  have htree : (ascPartsTree 6).toList = partitionsSix.map ascParts := by
    rw [map_ascParts_partitionsSix]; rfl
  rw [htree, List.mem_map] at hmem
  obtain ⟨β, hβ, heq⟩ := hmem
  exact ascParts_injective heq ▸ hβ
/-- There are `11` partitions of `6`. -/
theorem card_partition_six : Fintype.card (6 : ℕ).Partition = 11 := by
  rw [card_partition_eq_size_ascPartsTree]; rfl

/-- The partition `(1^6, 7)` of `13`, the unique consecutive failure at `d = 13`. -/
def part13One6Seven : (13 : ℕ).Partition :=
  ofAscParts 13 [1, 1, 1, 1, 1, 1, 7] (by decide) (by decide) (by decide)
/-- The partition `(1^5, 2^4)` of `13`, immediate dictionary successor of `(1^6, 7)`. -/
def part13One5Two4 : (13 : ℕ).Partition :=
  ofAscParts 13 [1, 1, 1, 1, 1, 2, 2, 2, 2] (by decide) (by decide) (by decide)
@[simp] theorem ascParts_part13One6Seven : ascParts part13One6Seven = [1, 1, 1, 1, 1, 1, 7] := by
  simp [part13One6Seven]
@[simp] theorem ascParts_part13One5Two4 :
    ascParts part13One5Two4 = [1, 1, 1, 1, 1, 2, 2, 2, 2] := by simp [part13One5Two4]
/-- `dictSucc?` maps `(1^6, 7)` to `(1^5, 2^4)`. -/
theorem dictSucc?_part13One6Seven : dictSucc? part13One6Seven = some part13One5Two4 := by
  rw [dictSucc?_eq_some_iff, ascParts_part13One6Seven, ascParts_part13One5Two4]; rfl
/-- `(1^5, 2^4)` is the immediate dictionary successor of `(1^6, 7)` in `13.Partition`. -/
theorem isDictSucc_part13One6Seven_part13One5Two4 : IsDictSucc part13One6Seven part13One5Two4 :=
  isDictSucc_iff_dictSucc?.mpr dictSucc?_part13One6Seven
/-- `(1^6, 7)` strictly precedes `(1^5, 2^4)` in dictionary order. -/
theorem dictLT_part13One6Seven_part13One5Two4 : DictLT part13One6Seven part13One5Two4 :=
  isDictSucc_part13One6Seven_part13One5Two4.dictLT

/-- Lower endpoint `(1, 2^2, 4, 11)` of the long monotone interval at `d = 20`. -/
def part20IntervalLo : (20 : ℕ).Partition :=
  ofAscParts 20 [1, 2, 2, 4, 11] (by decide) (by decide) (by decide)
/-- Upper endpoint `(2, 5, 13)` of the long monotone interval at `d = 20`. -/
def part20IntervalHi : (20 : ℕ).Partition :=
  ofAscParts 20 [2, 5, 13] (by decide) (by decide) (by decide)
@[simp] theorem ascParts_part20IntervalLo : ascParts part20IntervalLo = [1, 2, 2, 4, 11] := by
  simp [part20IntervalLo]
@[simp] theorem ascParts_part20IntervalHi : ascParts part20IntervalHi = [2, 5, 13] := by
  simp [part20IntervalHi]
/-- `(1, 2^2, 4, 11)` strictly precedes `(2, 5, 13)` in dictionary order on `20.Partition`. -/
theorem dictLT_part20IntervalLo_part20IntervalHi : DictLT part20IntervalLo part20IntervalHi := by
  rw [dictLT_def, ascParts_part20IntervalLo, ascParts_part20IntervalHi]
  exact List.Lex.rel (by decide)
/-- The number of partitions of `20` is `627`. -/
theorem card_partition_twenty : Fintype.card (20 : ℕ).Partition = 627 := by
  rw [card_partition_eq_size_ascPartsTree]; rfl
/-- The half-open dictionary interval `((1, 2^2, 4, 11), (2, 5, 13)]` has cardinality `151`. -/
theorem card_part20_interval_oc :
    (Finset.univ.filter fun α : (20 : ℕ).Partition ↦
      DictLT part20IntervalLo α ∧ DictLE α part20IntervalHi).card = 151 := by
  rw [card_filter_eq_countP_ascPartsTree _
    (fun l ↦ lexLtBool [1, 2, 2, 4, 11] l && lexLeBool l [2, 5, 13])]
  · rfl
  · intro α; simp [← ascParts_part20IntervalLo, ← ascParts_part20IntervalHi,
      lexLtBool_ascParts_eq_decide, lexLeBool_ascParts_eq_decide]
/-- The closed dictionary interval `[(1, 2^2, 4, 11), (2, 5, 13)]` has cardinality `152`. -/
theorem card_part20_interval_cc :
    (Finset.univ.filter fun α : (20 : ℕ).Partition ↦
      DictLE part20IntervalLo α ∧ DictLE α part20IntervalHi).card = 152 := by
  rw [card_filter_eq_countP_ascPartsTree _
    (fun l ↦ lexLeBool [1, 2, 2, 4, 11] l && lexLeBool l [2, 5, 13])]
  · rfl
  · intro α; simp [← ascParts_part20IntervalLo, ← ascParts_part20IntervalHi,
      lexLeBool_ascParts_eq_decide]
/-- The half-open dictionary interval `[(1, 2^2, 4, 11), (2, 5, 13))` has cardinality `151`. -/
theorem card_part20_interval_co :
    (Finset.univ.filter fun α : (20 : ℕ).Partition ↦
      DictLE part20IntervalLo α ∧ DictLT α part20IntervalHi).card = 151 := by
  rw [card_filter_eq_countP_ascPartsTree _
    (fun l ↦ lexLeBool [1, 2, 2, 4, 11] l && lexLtBool l [2, 5, 13])]
  · rfl
  · intro α; simp [← ascParts_part20IntervalLo, ← ascParts_part20IntervalHi,
      lexLeBool_ascParts_eq_decide, lexLtBool_ascParts_eq_decide]

end Papers.arxiv_2203_08714
