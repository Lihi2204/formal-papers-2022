module

public import Papers.arxiv_2203_08714.JoinCutCert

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
# Bounded-Depth Binary-Tree Adjacent-Pair Certification

Bounded-depth (`≤ 2 * d`) binary-tree combinators matching `JoinCutCert`'s list-based adjacent
checks (`adjGtCheck`, `adjFailKeys`, `adjFailCount`) without exceeding kernel recursion depth up to
`d = 20`:

1. **Tree filtering (`BTree.filterTree`)**: height-preserving pruning of `BTree α`.
2. **Adjacent-pair folds (`BTree.adjAll`, `BTree.adjCount`, `BTree.adjKeys`)**: equivalence with
   `listAdjAll`, `listAdjCount`, `listAdjKeys`, and `JoinCutCert` checkers.
3. **Partition bridges**: universal decrease (`procesi_lt_of_treeAdjAll`), half-open interval
   decrease (`interval_lt_of_treeAdjAll`), failure count (`card_filter_eq_treeAdjCount`), failure
   keys (`mem_treeAdjKeys_iff`), and global uniqueness (`unique_pair_violation_of_treeAdjAll`).

## Main declarations

- `Papers.arxiv_2203_08714.BTree.filterTree`, `Papers.arxiv_2203_08714.BTree.adjAll`,
  `Papers.arxiv_2203_08714.BTree.adjCount`, `Papers.arxiv_2203_08714.BTree.adjKeys`.
- `Papers.arxiv_2203_08714.procesi_lt_of_treeAdjAll`,
  `Papers.arxiv_2203_08714.interval_lt_of_treeAdjAll`,
  `Papers.arxiv_2203_08714.mem_treeAdjKeys_iff`,
  `Papers.arxiv_2203_08714.card_filter_eq_treeAdjCount`,
  `Papers.arxiv_2203_08714.unique_pair_violation_of_treeAdjAll`.

## Source correspondence

`main.tex` (`arXiv:2203.08714`):
- Section 3 (`d ≤ 20` checks, unique `d = 13` pair, `G_d` counts, and `d = 20` monotone interval,
  lines 305--342).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_08714

/-! ### 1. Bounded-depth tree filtering -/

namespace BTree

/-- Prune empty subtrees when combining filtered branches. -/
@[expose] def smartBranch {α : Type*} : BTree α → BTree α → BTree α
  | .empty, rt => rt
  | lt, .empty => lt
  | lt, rt => .branch lt rt

private lemma toList_smartBranch {α : Type*} (lt rt : BTree α) :
    (smartBranch lt rt).toList = lt.toList ++ rt.toList := by
  cases lt <;> cases rt <;> simp [smartBranch]

/-- Filter the leaves of a `BTree` in tree recursion depth without `List` allocation. -/
@[expose] def filterTree {α : Type*} (p : α → Bool) : BTree α → BTree α
  | .empty => .empty
  | .leaf a => if p a then .leaf a else .empty
  | .branch l r => smartBranch (l.filterTree p) (r.filterTree p)

@[simp] theorem toList_filterTree {α : Type*} (p : α → Bool) :
    ∀ t : BTree α, (t.filterTree p).toList = t.toList.filter p
  | .empty => rfl
  | .leaf a => by
    simp only [filterTree, toList_leaf, List.filter_cons, List.filter_nil]
    split_ifs <;> rfl
  | .branch l r => by
    simp only [filterTree, toList_smartBranch, toList_branch, List.filter_append,
      toList_filterTree p l, toList_filterTree p r]

end BTree

/-! ### 2. List adjacent-pair folds and `append` laws -/

/-- Check whether `r a b = true` for every adjacent pair `a, b` in `l`. -/
@[expose] def listAdjAll {α : Type*} (r : α → α → Bool) : List α → Bool
  | [] | [_] => true
  | a :: b :: rest => r a b && listAdjAll r (b :: rest)

/-- Count adjacent pairs `a, b` in `l` satisfying `r a b = true`. -/
@[expose] def listAdjCount {α : Type*} (r : α → α → Bool) : List α → ℕ
  | [] | [_] => 0
  | a :: b :: rest => (if r a b then 1 else 0) + listAdjCount r (b :: rest)

/-- Collect left elements `a` of adjacent pairs `a, b` in `l` satisfying `r a b = true`. -/
@[expose] def listAdjKeys {α : Type*} (r : α → α → Bool) : List α → List α
  | [] | [_] => []
  | a :: b :: rest =>
    if r a b then a :: listAdjKeys r (b :: rest) else listAdjKeys r (b :: rest)

private lemma listAdjAll_append {α : Type*} (r : α → α → Bool) :
    ∀ {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      listAdjAll r (l₁ ++ l₂) =
        (listAdjAll r l₁ && r (l₁.getLast h₁) (l₂.head h₂) && listAdjAll r l₂)
  | [], _, h₁, _ => absurd rfl h₁
  | _, [], _, h₂ => absurd rfl h₂
  | [x], y :: ys, _, _ => by simp [listAdjAll]
  | x :: x' :: xs, y :: ys, _, h₂ => by
    have ih := listAdjAll_append r (l₁ := x' :: xs) (l₂ := y :: ys) (by simp) h₂
    simp only [List.cons_append, listAdjAll] at ih ⊢
    rw [ih]; simp [Bool.and_assoc]

private lemma listAdjCount_append {α : Type*} (r : α → α → Bool) :
    ∀ {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      listAdjCount r (l₁ ++ l₂) =
        listAdjCount r l₁ + (if r (l₁.getLast h₁) (l₂.head h₂) then 1 else 0) + listAdjCount r l₂
  | [], _, h₁, _ => absurd rfl h₁
  | _, [], _, h₂ => absurd rfl h₂
  | [x], y :: ys, _, _ => by by_cases hxy : r x y = true <;> simp [listAdjCount, hxy]
  | x :: x' :: xs, y :: ys, h₁, h₂ => by
    have h1' : x' :: xs ≠ [] := by simp
    have ih := listAdjCount_append r (l₁ := x' :: xs) (l₂ := y :: ys) h1' h₂
    have hlast : (x :: x' :: xs).getLast h₁ = (x' :: xs).getLast h1' := List.getLast_cons h1'
    simp only [List.cons_append, listAdjCount] at ih ⊢
    rw [hlast]; omega

private lemma listAdjKeys_append {α : Type*} (r : α → α → Bool) :
    ∀ {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      listAdjKeys r (l₁ ++ l₂) =
        (listAdjKeys r l₁ ++ (if r (l₁.getLast h₁) (l₂.head h₂) then [l₁.getLast h₁] else [])) ++
          listAdjKeys r l₂
  | [], _, h₁, _ => absurd rfl h₁
  | _, [], _, h₂ => absurd rfl h₂
  | [x], y :: ys, _, _ => by
    simp only [List.singleton_append, listAdjKeys, List.getLast_singleton, List.head_cons,
      List.nil_append]
    by_cases hxy : r x y = true <;> simp [hxy]
  | x :: x' :: xs, y :: ys, h₁, h₂ => by
    have h1' : x' :: xs ≠ [] := by simp
    have ih := listAdjKeys_append r (l₁ := x' :: xs) (l₂ := y :: ys) h1' h₂
    have hlast : (x :: x' :: xs).getLast h₁ = (x' :: xs).getLast h1' := List.getLast_cons h1'
    simp only [List.cons_append, listAdjKeys] at ih ⊢
    rw [hlast, ih]
    by_cases hx : r x x' = true <;>
      by_cases hl : r ((x' :: xs).getLast h1') ((y :: ys).head h₂) = true <;>
        simp [hx, List.append_assoc]

private lemma listAdjAll_eq_adjGtCheck (t : PartTrie) :
    ∀ l : List (List ℕ), listAdjAll (fun a b ↦ decide (t.getInt b < t.getInt a)) l = adjGtCheck t l
  | [] | [_] => rfl
  | a :: b :: rest => by
    simp only [listAdjAll, adjGtCheck, listAdjAll_eq_adjGtCheck t (b :: rest)]

private lemma listAdjCount_eq_adjFailCount (t : PartTrie) :
    ∀ l : List (List ℕ),
      listAdjCount (fun a b ↦ decide (t.getInt a < t.getInt b)) l = adjFailCount t l
  | [] | [_] => rfl
  | a :: b :: rest => by
    simp only [listAdjCount, adjFailCount, listAdjCount_eq_adjFailCount t (b :: rest)]

private lemma listAdjKeys_eq_adjFailKeys (t : PartTrie) :
    ∀ l : List (List ℕ),
      listAdjKeys (fun a b ↦ decide (t.getInt a < t.getInt b)) l = adjFailKeys t l
  | [] | [_] => rfl
  | a :: b :: rest => by
    simp only [listAdjKeys, adjFailKeys, listAdjKeys_eq_adjFailKeys t (b :: rest)]

/-! ### 3. Bounded-depth `BTree` adjacent-pair combinators -/

namespace BTree

/-- Tree-recursive state `(first, last, allOk)` for checking `r` on adjacent leaves. -/
@[expose] def adjAllState {α : Type*} (r : α → α → Bool) :
    BTree α → Option (α × α × Bool)
  | .empty => none
  | .leaf a => some (a, a, true)
  | .branch l t =>
    match l.adjAllState r, t.adjAllState r with
    | none, s => s
    | s, none => s
    | some (lf, ll, lok), some (rf, rr, rok) => some (lf, rr, lok && r ll rf && rok)

/-- Bounded-depth boolean check that every adjacent pair in `t.toList` satisfies `r`. -/
@[expose] def adjAll {α : Type*} (r : α → α → Bool) (t : BTree α) : Bool :=
  match t.adjAllState r with
  | none => true
  | some (_, _, ok) => ok

/-- Tree-recursive state `(first, last, count)` for counting adjacent pairs satisfying `r`. -/
@[expose] def adjCountState {α : Type*} (r : α → α → Bool) :
    BTree α → Option (α × α × ℕ)
  | .empty => none
  | .leaf a => some (a, a, 0)
  | .branch l t =>
    match l.adjCountState r, t.adjCountState r with
    | none, s => s
    | s, none => s
    | some (lf, ll, lc), some (rf, rr, rc) =>
      some (lf, rr, lc + (if r ll rf then 1 else 0) + rc)

/-- Bounded-depth count of adjacent pairs in `t.toList` satisfying `r`. -/
@[expose] def adjCount {α : Type*} (r : α → α → Bool) (t : BTree α) : ℕ :=
  match t.adjCountState r with
  | none => 0
  | some (_, _, c) => c

/-- Tree-recursive state `(first, last, keyTree)` for collecting left elements of adjacent pairs
satisfying `r`. -/
@[expose] def adjKeysState {α : Type*} (r : α → α → Bool) :
    BTree α → Option (α × α × BTree α)
  | .empty => none
  | .leaf a => some (a, a, .empty)
  | .branch l t =>
    match l.adjKeysState r, t.adjKeysState r with
    | none, s => s
    | s, none => s
    | some (lf, ll, lt), some (rf, rr, rt) =>
      some (lf, rr, .branch (if r ll rf then .branch lt (.leaf ll) else lt) rt)

/-- Bounded-depth list of left elements of adjacent pairs in `t.toList` satisfying `r`. -/
@[expose] def adjKeys {α : Type*} (r : α → α → Bool) (t : BTree α) : List α :=
  match t.adjKeysState r with
  | none => []
  | some (_, _, kt) => kt.toList

private lemma adjAllState_spec {α : Type*} (r : α → α → Bool) :
    ∀ t : BTree α,
      match t.adjAllState r with
      | none => t.toList = []
      | some (f, l, ok) => ∃ h : t.toList ≠ [],
          f = t.toList.head h ∧ l = t.toList.getLast h ∧ ok = listAdjAll r t.toList
  | .empty => rfl
  | .leaf a => ⟨by simp, rfl, rfl, rfl⟩
  | .branch l t => by
    have hl := adjAllState_spec r l
    have ht := adjAllState_spec r t
    simp only [adjAllState]
    cases hls : l.adjAllState r <;> cases hts : t.adjAllState r <;>
      rw [hls] at hl <;> rw [hts] at ht
    · simp [hl, ht]
    · rcases ht with ⟨hne, hf, hlast, hok⟩
      refine ⟨by simp [hl, hne], by simp [hl, hf], by simp [hl, hlast], by simp [hl, hok]⟩
    · rcases hl with ⟨hne, hf, hlast, hok⟩
      refine ⟨by simp [ht, hne], by simp [ht, hf], by simp [ht, hlast], by simp [ht, hok]⟩
    · rcases hl with ⟨hlne, hlf, hll, hlok⟩
      rcases ht with ⟨htne, hrf, hrl, hrok⟩
      refine ⟨by simp [hlne], ?_, ?_, ?_⟩
      · simp [hlf, List.head_append_of_ne_nil hlne]
      · simp [hrl, List.getLast_append_of_ne_nil _ htne]
      · simp [hlok, hrok, hll, hrf, listAdjAll_append r hlne htne]

private lemma adjCountState_spec {α : Type*} (r : α → α → Bool) :
    ∀ t : BTree α,
      match t.adjCountState r with
      | none => t.toList = []
      | some (f, l, c) => ∃ h : t.toList ≠ [],
          f = t.toList.head h ∧ l = t.toList.getLast h ∧ c = listAdjCount r t.toList
  | .empty => rfl
  | .leaf a => ⟨by simp, rfl, rfl, rfl⟩
  | .branch l t => by
    have hl := adjCountState_spec r l
    have ht := adjCountState_spec r t
    simp only [adjCountState]
    cases hls : l.adjCountState r <;> cases hts : t.adjCountState r <;>
      rw [hls] at hl <;> rw [hts] at ht
    · simp [hl, ht]
    · rcases ht with ⟨hne, hf, hlast, hc⟩
      refine ⟨by simp [hl, hne], by simp [hl, hf], by simp [hl, hlast], by simp [hl, hc]⟩
    · rcases hl with ⟨hne, hf, hlast, hc⟩
      refine ⟨by simp [ht, hne], by simp [ht, hf], by simp [ht, hlast], by simp [ht, hc]⟩
    · rcases hl with ⟨hlne, hlf, hll, hlc⟩
      rcases ht with ⟨htne, hrf, hrl, hrc⟩
      refine ⟨by simp [hlne], ?_, ?_, ?_⟩
      · simp [hlf, List.head_append_of_ne_nil hlne]
      · simp [hrl, List.getLast_append_of_ne_nil _ htne]
      · simp [hlc, hrc, hll, hrf, listAdjCount_append r hlne htne]

private lemma adjKeysState_spec {α : Type*} (r : α → α → Bool) :
    ∀ t : BTree α,
      match t.adjKeysState r with
      | none => t.toList = []
      | some (f, l, kt) => ∃ h : t.toList ≠ [],
          f = t.toList.head h ∧ l = t.toList.getLast h ∧ kt.toList = listAdjKeys r t.toList
  | .empty => rfl
  | .leaf a => ⟨by simp, rfl, rfl, rfl⟩
  | .branch l t => by
    have hl := adjKeysState_spec r l
    have ht := adjKeysState_spec r t
    simp only [adjKeysState]
    cases hls : l.adjKeysState r <;> cases hts : t.adjKeysState r <;>
      rw [hls] at hl <;> rw [hts] at ht
    · simp [hl, ht]
    · rcases ht with ⟨hne, hf, hlast, hkt⟩
      refine ⟨by simp [hl, hne], by simp [hl, hf], by simp [hl, hlast], by simp [hl, hkt]⟩
    · rcases hl with ⟨hne, hf, hlast, hkt⟩
      refine ⟨by simp [ht, hne], by simp [ht, hf], by simp [ht, hlast], by simp [ht, hkt]⟩
    · rcases hl with ⟨hlne, hlf, hll, hkl⟩
      rcases ht with ⟨htne, hrf, hrl, hkt⟩
      refine ⟨by simp [hlne], ?_, ?_, ?_⟩
      · simp [hlf, List.head_append_of_ne_nil hlne]
      · simp [hrl, List.getLast_append_of_ne_nil _ htne]
      · simp only [toList_branch]
        rw [listAdjKeys_append r hlne htne, ← hkl, ← hkt, ← hll, ← hrf]
        split_ifs <;> simp

@[simp] theorem adjAll_eq_listAdjAll {α : Type*} (r : α → α → Bool) (t : BTree α) :
    t.adjAll r = listAdjAll r t.toList := by
  have hs := adjAllState_spec r t
  simp only [adjAll]
  cases hst : t.adjAllState r <;> rw [hst] at hs
  · simp [hs, listAdjAll]
  · exact hs.choose_spec.2.2

@[simp] theorem adjCount_eq_listAdjCount {α : Type*} (r : α → α → Bool) (t : BTree α) :
    t.adjCount r = listAdjCount r t.toList := by
  have hs := adjCountState_spec r t
  simp only [adjCount]
  cases hst : t.adjCountState r <;> rw [hst] at hs
  · simp [hs, listAdjCount]
  · exact hs.choose_spec.2.2

@[simp] theorem adjKeys_eq_listAdjKeys {α : Type*} (r : α → α → Bool) (t : BTree α) :
    t.adjKeys r = listAdjKeys r t.toList := by
  have hs := adjKeysState_spec r t
  simp only [adjKeys]
  cases hst : t.adjKeysState r <;> rw [hst] at hs
  · simp [hs, listAdjKeys]
  · exact hs.choose_spec.2.2

end BTree

/-! ### 4. Bounded-depth partition certification bridges -/

/-- Universal dictionary decrease on `d.Partition` from `BTree.adjAll` on `ascPartsTree d`. -/
theorem procesi_lt_of_treeAdjAll {d D : ℕ} (hD : 0 < D) (t : PartTrie)
    (ht : ∀ α : d.Partition,
      ((t.getInt (ascParts α) : ℚ) / (D : ℚ) : ℝ) = α.monotoneWalkSeries (1 / (d : ℝ)))
    (hok : (ascPartsTree d).adjAll (fun a b ↦ decide (t.getInt b < t.getInt a)) = true) :
    ∀ α β : d.Partition, ProcesiGT α β →
      β.monotoneWalkSeries (1 / (d : ℝ)) < α.monotoneWalkSeries (1 / (d : ℝ)) := by
  rw [BTree.adjAll_eq_listAdjAll, listAdjAll_eq_adjGtCheck] at hok
  exact procesi_lt_of_adjGtCheck hD t ht hok

/-- Strict dictionary decrease on `(lo, hi]` from `BTree.adjAll` on `BTree.filterTree`. -/
theorem interval_lt_of_treeAdjAll {d D : ℕ} (hD : 0 < D) (t : PartTrie)
    (ht : ∀ α : d.Partition,
      ((t.getInt (ascParts α) : ℚ) / (D : ℚ) : ℝ) = α.monotoneWalkSeries (1 / (d : ℝ)))
    (lo hi : d.Partition)
    (hok : ((ascPartsTree d).filterTree (fun l ↦
      lexLtBool (ascParts lo) l && lexLeBool l (ascParts hi))).adjAll
        (fun a b ↦ decide (t.getInt b < t.getInt a)) = true) :
    ∀ α β : d.Partition, DictLT lo α → DictLT α β → DictLE β hi →
      β.monotoneWalkSeries (1 / (d : ℝ)) < α.monotoneWalkSeries (1 / (d : ℝ)) := by
  rw [BTree.adjAll_eq_listAdjAll, BTree.toList_filterTree, listAdjAll_eq_adjGtCheck] at hok
  exact interval_lt_of_adjGtCheck hD t ht lo hi hok

/-- Membership equivalence in `BTree.adjKeys` on `ascPartsTree d`. -/
theorem mem_treeAdjKeys_iff {d D : ℕ} (hD : 0 < D) (t : PartTrie)
    (ht : ∀ α : d.Partition,
      ((t.getInt (ascParts α) : ℚ) / (D : ℚ) : ℝ) = α.monotoneWalkSeries (1 / (d : ℝ)))
    (α : d.Partition) :
    ascParts α ∈ (ascPartsTree d).adjKeys (fun a b ↦ decide (t.getInt a < t.getInt b)) ↔
      ∃ β : d.Partition, dictSucc? α = some β ∧
        α.monotoneWalkSeries (1 / (d : ℝ)) < β.monotoneWalkSeries (1 / (d : ℝ)) := by
  rw [BTree.adjKeys_eq_listAdjKeys, listAdjKeys_eq_adjFailKeys]
  exact mem_adjFailKeys_iff hD t ht α

/-- Cardinality of the consecutive failure set via bounded-depth `BTree.adjCount`. -/
theorem card_filter_eq_treeAdjCount {d D : ℕ} (hD : 0 < D) (t : PartTrie)
    (ht : ∀ α : d.Partition,
      ((t.getInt (ascParts α) : ℚ) / (D : ℚ) : ℝ) = α.monotoneWalkSeries (1 / (d : ℝ)))
    (P : d.Partition → Prop) [DecidablePred P]
    (hP : ∀ α : d.Partition, P α ↔
      ∃ β : d.Partition, dictSucc? α = some β ∧
        α.monotoneWalkSeries (1 / (d : ℝ)) < β.monotoneWalkSeries (1 / (d : ℝ))) :
    (Finset.univ.filter P).card =
      (ascPartsTree d).adjCount (fun a b ↦ decide (t.getInt a < t.getInt b)) := by
  rw [BTree.adjCount_eq_listAdjCount, listAdjCount_eq_adjFailCount]
  exact card_filter_eq_adjFailCount hD t ht P hP

/-- Global uniqueness of a single violating pair `(α₀, β₀)` with `IsDictSucc α₀ β₀` via two
punctured bounded-depth `BTree.adjAll` checks. -/
theorem unique_pair_violation_of_treeAdjAll {d D : ℕ} (hD : 0 < D) (t : PartTrie)
    (ht : ∀ α : d.Partition,
      ((t.getInt (ascParts α) : ℚ) / (D : ℚ) : ℝ) = α.monotoneWalkSeries (1 / (d : ℝ)))
    {α₀ β₀ : d.Partition} (hsucc : IsDictSucc α₀ β₀)
    (hok₁ : ((ascPartsTree d).filterTree (fun l ↦ l != ascParts α₀)).adjAll
      (fun a b ↦ decide (t.getInt b < t.getInt a)) = true)
    (hok₂ : ((ascPartsTree d).filterTree (fun l ↦ l != ascParts β₀)).adjAll
      (fun a b ↦ decide (t.getInt b < t.getInt a)) = true) :
    ∀ {α β : d.Partition}, ProcesiGT α β → ¬ (α = α₀ ∧ β = β₀) →
      β.monotoneWalkSeries (1 / (d : ℝ)) < α.monotoneWalkSeries (1 / (d : ℝ)) := by
  have aux : ∀ γ : d.Partition,
      ((ascPartsTree d).filterTree (fun l ↦ l != ascParts γ)).adjAll
        (fun a b ↦ decide (t.getInt b < t.getInt a)) = true →
      ∀ {α β : d.Partition}, DictLT α β → α ≠ γ → β ≠ γ →
        β.monotoneWalkSeries (1 / (d : ℝ)) < α.monotoneWalkSeries (1 / (d : ℝ)) := by
    intro γ hok α β hαβ hαγ hβγ
    rw [BTree.adjAll_eq_listAdjAll, BTree.toList_filterTree, listAdjAll_eq_adjGtCheck] at hok
    have hp := pairwise_gt_of_adjGtCheck t hok
    have hsub := (pairwise_toList_ascPartsTree d).filter (fun l ↦ l != ascParts γ)
    have hmem₁ : ascParts α ∈ (ascPartsTree d).toList.filter (fun l ↦ l != ascParts γ) :=
      List.mem_filter.mpr ⟨ascParts_mem_toList_ascPartsTree α, by simp [hαγ]⟩
    have hmem₂ : ascParts β ∈ (ascPartsTree d).toList.filter (fun l ↦ l != ascParts γ) :=
      List.mem_filter.mpr ⟨ascParts_mem_toList_ascPartsTree β, by simp [hβγ]⟩
    have hlt := lt_of_lex_of_pairwise t hsub hp hmem₁ hmem₂ ((dictLT_def α β).mp hαβ)
    rw [← ht α, ← ht β]
    have hD' : (0 : ℝ) < ((D : ℚ) : ℝ) := by exact_mod_cast hD
    rw [div_lt_div_iff_of_pos_right hD']
    exact_mod_cast hlt
  intro α β hgt hne
  have hlt : DictLT α β := (procesiGT_def α β).mp hgt
  by_cases hα0 : α = α₀
  · have hβ0 : β ≠ β₀ := fun h ↦ hne ⟨hα0, h⟩
    exact aux β₀ hok₂ hlt (fun h ↦ hsucc.dictLT.ne (hα0.symm.trans h)) hβ0
  · by_cases hβ1 : β = α₀
    · have hαb : α ≠ β₀ := fun h ↦ ((hβ1 ▸ hlt) |> fun h' ↦ (h ▸ h').asymm hsucc.dictLT)
      exact aux β₀ hok₂ hlt hαb (fun h ↦ hsucc.dictLT.ne (hβ1.symm.trans h))
    · exact aux α₀ hok₁ hlt hα0 hβ1

end Papers.arxiv_2203_08714
