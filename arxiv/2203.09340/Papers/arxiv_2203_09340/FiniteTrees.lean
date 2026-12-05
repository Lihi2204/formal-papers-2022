module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Fox, "Connecting Slow Solutions to
Nested Recurrences with Linear Recurrent Sequences", arXiv:2203.09340 (v1),
https://arxiv.org/abs/2203.09340. Original paper copyright (c) 2022 Nathan Fox, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.RecursiveTree.LeafHeight
public import Papers.arxiv_2203_09340.Recurrence

/-!
# Finite Auxiliary Trees `T_j` and Ordered-Tree Perfection and Pruning

Lean 4 formalization of perfection, leaf pruning, valid node paths, pre-order path enumeration,
and the finite trees `T_j` (`def:ti`, `prop:tperf`, `prop:tilr`) from Subsection 2.2
(`TreeStuff.tex`, lines 392–471) of Nathan Fox, *Connecting Slow Solutions to Nested Recurrences
with Linear Recurrent Sequences* (`arXiv:2203.09340v1`).

## Main declarations

* `IsPerfectTree`, `pruneTree`, `IsPath`,
  `subtreeAt`, `allPaths`, `compareList`:
  perfection, leaf deletion, valid paths, pre-order path lists, and lexicographic path comparison.
* `finiteSpine`, `finiteTree`,
  `isPerfectTree_finiteTree`, `pruneTree_finiteTree`,
  `children_length_subtreeAt_finiteTree`: finite trees `T_j` and special-node
  subtrees `T_{j,t}`, perfection, leaf-recursivity, and regular node child counts.

## Source correspondence

* Subsection 2.2 (`ss:treerec`, lines 392–471): `IsPerfectTree`,
  `pruneTree`, `finiteSpine`, `finiteTree`
  (`def:ti`), `isPerfectTree_finiteTree` (`prop:tperf`),
  `pruneTree_finiteTree` (`prop:tilr`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_09340

/-! ### 1. Perfection, Leaf Pruning, and Node Paths on `OrderedTree` -/

section OrderedTreeExtras

variable {α : Type*}

/-- An ordered tree is *perfect* if every root-to-leaf path has edge length `t.height`. -/
def IsPerfectTree (t : OrderedTree α) : Prop :=
  ∀ p ∈ t.leafPaths, p.length - 1 = t.height

/-- Definitional characterization of `IsPerfectTree`. -/
theorem isPerfectTree_def (t : OrderedTree α) :
    IsPerfectTree t = ∀ p ∈ t.leafPaths, p.length - 1 = t.height :=
  rfl

/-- Every single-vertex leaf tree is perfect. -/
@[simp]
theorem isPerfectTree_leaf (l : α) : IsPerfectTree (OrderedTree.node l []) := by
  intro p hp
  simp only [OrderedTree.leafPaths_leaf, List.mem_singleton] at hp
  subst hp
  simp

private theorem length_pos_of_mem_leafPaths :
    ∀ (t : OrderedTree α) (p : List α), p ∈ t.leafPaths → 1 ≤ p.length
  | .node l [], p, hp => by
    simp only [OrderedTree.leafPaths_leaf, List.mem_singleton] at hp; subst hp; simp
  | .node l (c :: cs), p, hp => by
    rw [OrderedTree.leafPaths_node_of_ne_nil l (List.cons_ne_nil _ _), List.mem_map] at hp
    rcases hp with ⟨q, _, rfl⟩; simp

/-- A node `OrderedTree.node l cs` is perfect iff every direct child is perfect and has height
one less than the parent node. -/
theorem isPerfectTree_node_iff (l : α) (cs : List (OrderedTree α)) :
    IsPerfectTree (OrderedTree.node l cs) ↔
      ∀ c ∈ cs, IsPerfectTree c ∧ c.height + 1 = (OrderedTree.node l cs).height := by
  cases cs with
  | nil => simp
  | cons c cs =>
    have hne : c :: cs ≠ [] := List.cons_ne_nil _ _
    constructor
    · intro h d hd
      have hlen : ∀ q ∈ d.leafPaths, q.length = (OrderedTree.node l (c :: cs)).height := by
        intro q hq
        have hmem : l :: q ∈ (OrderedTree.node l (c :: cs)).leafPaths := by
          rw [OrderedTree.leafPaths_node_of_ne_nil l hne, List.mem_map]
          exact ⟨q, List.mem_flatten.mpr ⟨d.leafPaths, List.mem_map.mpr ⟨d, hd, rfl⟩, hq⟩, rfl⟩
        simpa using h (l :: q) hmem
      obtain ⟨q₀, hq₀, hq₀_len⟩ := d.exists_mem_leafPaths_length_eq_height_add_one
      have hht : d.height + 1 = (OrderedTree.node l (c :: cs)).height := by
        rw [← hq₀_len, hlen q₀ hq₀]
      refine ⟨fun q hq ↦ ?_, hht⟩
      have hq1 := length_pos_of_mem_leafPaths d q hq
      have hql := hlen q hq
      omega
    · intro h p hp
      rw [OrderedTree.leafPaths_node_of_ne_nil l hne, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      rcases List.mem_flatten.mp hq with ⟨ps, hps, hqps⟩
      rcases List.mem_map.mp hps with ⟨d, hd, rfl⟩
      obtain ⟨hd_perf, hd_ht⟩ := h d hd
      have hq1 := length_pos_of_mem_leafPaths d q hqps
      have hqp := hd_perf q hqps
      simp only [List.length_cons, Nat.add_sub_cancel]; omega

mutual
  /-- Deletes every leaf child subtree from an ordered tree, preserving internal nodes. -/
  def pruneTree : OrderedTree α → OrderedTree α
    | .node l cs => .node l (pruneForest cs)

  /-- Deletes leaves from a list of sibling subtrees and recursively prunes non-leaf subtrees. -/
  def pruneForest : List (OrderedTree α) → List (OrderedTree α)
    | [] => []
    | .node _ [] :: cs => pruneForest cs
    | .node l (d :: ds) :: cs => pruneTree (.node l (d :: ds)) :: pruneForest cs
end

@[simp]
theorem pruneTree_node (l : α) (cs : List (OrderedTree α)) :
    pruneTree (OrderedTree.node l cs) = OrderedTree.node l (pruneForest cs) := rfl

private theorem pruneForest_eq_nil_of_forall_isLeaf {cs : List (OrderedTree α)}
    (h : ∀ c ∈ cs, c.IsLeaf) : pruneForest cs = [] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨l, ds⟩
    have hleaf : ds = [] := (OrderedTree.isLeaf_node l ds).mp (h _ List.mem_cons_self)
    subst hleaf
    exact ih fun d hd ↦ h d (List.mem_cons_of_mem _ hd)

private theorem pruneForest_eq_map_of_forall_not_isLeaf {cs : List (OrderedTree α)}
    (h : ∀ c ∈ cs, ¬ c.IsLeaf) : pruneForest cs = cs.map pruneTree := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨l, ds⟩
    cases ds with
    | nil => exact absurd rfl (h _ List.mem_cons_self)
    | cons d ds => exact congrArg (_ :: ·) (ih fun e he ↦ h e (List.mem_cons_of_mem _ he))

/-- Subtree reached by following child indices `p` from the root of `t`, or `none`. -/
def subtreeAt? : OrderedTree α → List ℕ → Option (OrderedTree α)
  | t, [] => some t
  | .node _ cs, i :: p => cs[i]?.bind (fun c ↦ subtreeAt? c p)

@[simp]
theorem subtreeAt?_nil (t : OrderedTree α) : subtreeAt? t [] = some t := rfl

@[simp]
theorem subtreeAt?_cons (l : α) (cs : List (OrderedTree α)) (i : ℕ) (p : List ℕ) :
    subtreeAt? (OrderedTree.node l cs) (i :: p) = cs[i]?.bind (fun c ↦ subtreeAt? c p) := rfl

/-- Predicate asserting that `p : List ℕ` addresses a valid node in `t`. -/
def IsPath (t : OrderedTree α) (p : List ℕ) : Prop :=
  (subtreeAt? t p).isSome = true

/-- Definitional characterization of `IsPath`. -/
theorem isPath_def (t : OrderedTree α) (p : List ℕ) :
    IsPath t p = ((subtreeAt? t p).isSome = true) := rfl

/-- Computable decidability of `IsPath`. -/
instance instDecidableIsPath (t : OrderedTree α) (p : List ℕ) : Decidable (IsPath t p) :=
  inferInstanceAs (Decidable ((subtreeAt? t p).isSome = true))

/-- The empty path `[]` addresses a valid node (the root) in every ordered tree `t`. -/
theorem isPath_nil (t : OrderedTree α) : IsPath t [] := rfl

/-- Characterization of `IsPath` for a cons path `i :: p` at `OrderedTree.node l cs`. -/
theorem isPath_cons_iff (l : α) (cs : List (OrderedTree α)) (i : ℕ) (p : List ℕ) :
    IsPath (OrderedTree.node l cs) (i :: p) ↔
      ∃ hi : i < cs.length, IsPath (cs[i]'hi) p := by
  simp only [IsPath, subtreeAt?_cons]
  by_cases hi : i < cs.length
  · rw [List.getElem?_eq_getElem hi, Option.bind_some]
    exact ⟨fun h ↦ ⟨hi, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi), Option.bind_none]; simp [hi]

/-- Every nonempty valid path has a valid prefix obtained by dropping its last index. -/
theorem isPath_prefix {t : OrderedTree α} {p : List ℕ} {i : ℕ}
    (hp : IsPath t (p ++ [i])) : IsPath t p := by
  induction p generalizing t with
  | nil => exact isPath_nil t
  | cons a p ih =>
    cases t with
    | node l cs =>
      obtain ⟨ha, hpa⟩ := (isPath_cons_iff l cs a (p ++ [i])).mp (by simpa using hp)
      exact (isPath_cons_iff l cs a p).mpr ⟨ha, ih hpa⟩

/-- Dropping the last index of any valid path preserves `IsPath`. -/
theorem isPath_dropLast {t : OrderedTree α} {p : List ℕ} (hp : IsPath t p) :
    IsPath t p.dropLast := by
  cases p with
  | nil => exact isPath_nil t
  | cons a rest =>
    have hdrop := List.dropLast_append_getLast (List.cons_ne_nil a rest)
    rw [← hdrop] at hp
    exact isPath_prefix hp

/-- The subtree of `t` at valid path `p`. -/
def subtreeAt (t : OrderedTree α) (p : List ℕ) (hp : IsPath t p) : OrderedTree α :=
  (subtreeAt? t p).get hp

@[simp]
theorem subtreeAt_nil (t : OrderedTree α) (hp : IsPath t []) : subtreeAt t [] hp = t := rfl

/-- Extending a valid path `p` by a valid child index `i` produces a valid path `p ++ [i]`. -/
theorem isPath_append_singleton {t : OrderedTree α} {p : List ℕ} (hp : IsPath t p) {i : ℕ}
    (hi : i < (subtreeAt t p hp).children.length) : IsPath t (p ++ [i]) := by
  induction p generalizing t with
  | nil =>
    cases t with
    | node l cs =>
      simp only [List.nil_append, isPath_cons_iff]
      have hsub : subtreeAt (OrderedTree.node l cs) [] hp = OrderedTree.node l cs := rfl
      rw [hsub, OrderedTree.children_node] at hi
      exact ⟨hi, isPath_nil _⟩
  | cons a p ih =>
    cases t with
    | node l cs =>
      obtain ⟨ha, hpa⟩ := (isPath_cons_iff l cs a p).mp hp
      have hsub : subtreeAt (OrderedTree.node l cs) (a :: p) hp = subtreeAt (cs[a]'ha) p hpa := by
        simp only [subtreeAt, subtreeAt?_cons, List.getElem?_eq_getElem ha, Option.bind_some]
      rw [hsub] at hi
      exact (isPath_cons_iff l cs a (p ++ [i])).mpr ⟨ha, ih hpa hi⟩

/-- Extracts the prefix path proof and child bound from `IsPath t (p ++ [i])`. -/
theorem lt_children_length_of_isPath_append_singleton {t : OrderedTree α} {p : List ℕ}
    {i : ℕ} (hp : IsPath t (p ++ [i])) :
    ∃ hpp : IsPath t p, i < (subtreeAt t p hpp).children.length := by
  refine ⟨isPath_prefix hp, ?_⟩
  induction p generalizing t with
  | nil =>
    cases t with
    | node l cs =>
      obtain ⟨hi, _⟩ := (isPath_cons_iff l cs i []).mp (by simpa using hp)
      have hsub : subtreeAt (OrderedTree.node l cs) [] (isPath_prefix hp) =
          OrderedTree.node l cs := rfl
      rw [hsub, OrderedTree.children_node]
      exact hi
  | cons a p ih =>
    cases t with
    | node l cs =>
      obtain ⟨ha, hpa⟩ := (isPath_cons_iff l cs a (p ++ [i])).mp (by simpa using hp)
      have hi := ih hpa
      have hsub : subtreeAt (OrderedTree.node l cs) (a :: p) (isPath_prefix hp) =
          subtreeAt (cs[a]'ha) p (isPath_prefix hpa) := by
        simp only [subtreeAt, subtreeAt?_cons, List.getElem?_eq_getElem ha, Option.bind_some]
      rw [hsub]
      exact hi

/-- `subtreeAt` at `i :: p` descends to the `i`-th child subtree. -/
theorem subtreeAt_cons (l : α) (cs : List (OrderedTree α)) (i : ℕ) (p : List ℕ)
    (hp : IsPath (OrderedTree.node l cs) (i :: p)) :
    ∃ hi : i < cs.length,
      subtreeAt (OrderedTree.node l cs) (i :: p) hp =
        subtreeAt (cs[i]'hi) p (((isPath_cons_iff l cs i p).mp hp).2) := by
  obtain ⟨hi, _⟩ := (isPath_cons_iff l cs i p).mp hp
  exact ⟨hi, by
    simp only [subtreeAt, subtreeAt?_cons, List.getElem?_eq_getElem hi, Option.bind_some]⟩

/-- Every valid path `p` in `t` has length at most `t.height`. -/
theorem length_le_height_of_isPath :
    ∀ {t : OrderedTree α} {p : List ℕ}, IsPath t p → p.length ≤ t.height
  | _, [], _ => Nat.zero_le _
  | .node l cs, i :: p, hp => by
    obtain ⟨hi, hp'⟩ := (isPath_cons_iff l cs i p).mp hp
    have ih := length_le_height_of_isPath hp'
    have hlt := OrderedTree.height_child_lt_of_mem (l := l) (List.getElem_mem hi)
    rw [List.length_cons]; omega

/-- For a valid path `p` in a perfect tree `t`, `subtreeAt` has height `t.height - p.length`. -/
theorem height_subtreeAt_of_isPerfectTree :
    ∀ {t : OrderedTree α}, IsPerfectTree t → ∀ {p : List ℕ} (hp : IsPath t p),
      (subtreeAt t p hp).height = t.height - p.length
  | .node _ _, _, [], _ => by simp
  | .node l cs, hperf, i :: p, hp => by
    obtain ⟨hi, hsub⟩ := subtreeAt_cons l cs i p hp
    rw [hsub]
    obtain ⟨hc_perf, hc_ht⟩ := (isPerfectTree_node_iff l cs).mp hperf _ (List.getElem_mem hi)
    have ih := height_subtreeAt_of_isPerfectTree hc_perf (((isPath_cons_iff l cs i p).mp hp).2)
    rw [ih, List.length_cons]; omega

private theorem not_isPath_cons_of_isLeaf {c : OrderedTree α} (hc : c.IsLeaf) (j : ℕ)
    (q : List ℕ) : ¬ IsPath c (j :: q) := by
  rcases c with ⟨lc, ccs⟩
  rw [OrderedTree.isLeaf_node] at hc; subst hc; rw [isPath_cons_iff]; simp

/-- In a perfect tree of height `≥ 1`, non-leaf paths of `t` coincide with valid paths of
`pruneTree t`. -/
theorem isPath_pruneTree_iff_of_isPerfectTree :
    ∀ {t : OrderedTree α}, IsPerfectTree t → 1 ≤ t.height → ∀ p : List ℕ,
      IsPath (pruneTree t) p ↔ ∃ hp : IsPath t p, ¬ (subtreeAt t p hp).IsLeaf
  | .node l cs, _, ht, [] =>
    ⟨fun _ ↦ ⟨isPath_nil _, by rw [subtreeAt_nil, ← OrderedTree.height_eq_zero_iff_isLeaf]; omega⟩,
      fun _ ↦ isPath_nil _⟩
  | .node l cs, hperf, ht, i :: p => by
    by_cases ht1 : (OrderedTree.node l cs).height = 1
    · have hall : ∀ c ∈ cs, c.IsLeaf := fun c hc ↦ by
        obtain ⟨_, hcht⟩ := (isPerfectTree_node_iff l cs).mp hperf c hc
        rw [← OrderedTree.height_eq_zero_iff_isLeaf]; omega
      rw [pruneTree_node, pruneForest_eq_nil_of_forall_isLeaf hall]
      constructor
      · intro hp; have := (isPath_cons_iff l [] i p).mp hp; simp at this
      · rintro ⟨hp, hnotleaf⟩
        obtain ⟨hi, hsub⟩ := subtreeAt_cons l cs i p hp
        have hc_leaf : (cs[i]'hi).IsLeaf := hall _ (List.getElem_mem hi)
        cases p with
        | nil => rw [hsub, subtreeAt_nil] at hnotleaf; exact absurd hc_leaf hnotleaf
        | cons j q =>
          exact absurd ((isPath_cons_iff l cs i (j :: q)).mp hp).2
            (not_isPath_cons_of_isLeaf hc_leaf j q)
    · have ht2 : 2 ≤ (OrderedTree.node l cs).height := by omega
      have hall_nonleaf : ∀ c ∈ cs, ¬ c.IsLeaf := fun c hc ↦ by
        obtain ⟨_, hcht⟩ := (isPerfectTree_node_iff l cs).mp hperf c hc
        rw [← OrderedTree.height_eq_zero_iff_isLeaf]; omega
      rw [pruneTree_node, pruneForest_eq_map_of_forall_not_isLeaf hall_nonleaf, isPath_cons_iff]
      constructor
      · rintro ⟨hi, hp'⟩
        have hi' : i < cs.length := by simpa using hi
        obtain ⟨hc_perf, hc_ht⟩ := (isPerfectTree_node_iff l cs).mp hperf _ (List.getElem_mem hi')
        obtain ⟨hp_c, hnl_c⟩ := (isPath_pruneTree_iff_of_isPerfectTree hc_perf (by omega) p).mp
          (by simpa using hp')
        have hp_full : IsPath (OrderedTree.node l cs) (i :: p) :=
          (isPath_cons_iff l cs i p).mpr ⟨hi', hp_c⟩
        obtain ⟨_, hsub⟩ := subtreeAt_cons l cs i p hp_full
        exact ⟨hp_full, by simpa [hsub] using hnl_c⟩
      · rintro ⟨hp, hnl⟩
        obtain ⟨hi, hsub⟩ := subtreeAt_cons l cs i p hp
        obtain ⟨hc_perf, hc_ht⟩ := (isPerfectTree_node_iff l cs).mp hperf _ (List.getElem_mem hi)
        have hnl_c : ¬ (subtreeAt (cs[i]'hi) p (((isPath_cons_iff l cs i p).mp hp).2)).IsLeaf := by
          simpa [hsub] using hnl
        have hp' := (isPath_pruneTree_iff_of_isPerfectTree hc_perf (by omega) p).mpr
          ⟨((isPath_cons_iff l cs i p).mp hp).2, hnl_c⟩
        exact ⟨by simpa using hi, by simpa using hp'⟩

mutual
  /-- Depth-first pre-order list of all valid node paths in an ordered tree. -/
  def allPaths : OrderedTree α → List (List ℕ)
    | .node _ cs => [] :: allPathsChildren 0 cs

  /-- Auxiliary depth-first path list across a list of child subtrees starting at index `idx`. -/
  def allPathsChildren (idx : ℕ) : List (OrderedTree α) → List (List ℕ)
    | [] => []
    | c :: cs => (allPaths c).map (idx :: ·) ++ allPathsChildren (idx + 1) cs
end

@[simp]
theorem allPaths_node (l : α) (cs : List (OrderedTree α)) :
    allPaths (OrderedTree.node l cs) = [] :: allPathsChildren 0 cs := rfl

private theorem mem_allPathsChildren_iff :
    ∀ (idx : ℕ) (cs : List (OrderedTree α)) (i : ℕ) (p : List ℕ),
      i :: p ∈ allPathsChildren idx cs ↔
        ∃ h : idx ≤ i ∧ i - idx < cs.length, p ∈ allPaths (cs[i - idx]'h.2)
  | _, [], _, _ => by simp [allPathsChildren]
  | idx, c :: cs, i, p => by
    simp only [allPathsChildren, List.mem_append, List.mem_map, List.cons.injEq]
    constructor
    · rintro (⟨q, hq, hi, rfl⟩ | hmem)
      · subst hi; exact ⟨⟨le_rfl, by simp⟩, by simpa using hq⟩
      · obtain ⟨⟨hidx, hlen⟩, hq⟩ := (mem_allPathsChildren_iff (idx + 1) cs i p).mp hmem
        exact ⟨⟨by omega, by simp; omega⟩, by
          simpa [show i - idx = (i - (idx + 1)) + 1 by omega] using hq⟩
    · rintro ⟨⟨hidx, hlen⟩, hq⟩
      rcases eq_or_lt_of_le hidx with rfl | hlt
      · left; exact ⟨p, by simpa using hq, rfl, rfl⟩
      · right; apply (mem_allPathsChildren_iff (idx + 1) cs i p).mpr
        exact ⟨⟨by omega, by simp at hlen; omega⟩, by
          simpa [show i - idx = (i - (idx + 1)) + 1 by omega] using hq⟩

private theorem head_ge_of_mem_allPathsChildren :
    ∀ (idx : ℕ) (cs : List (OrderedTree α)) (p : List ℕ),
      p ∈ allPathsChildren idx cs → ∃ i q, p = i :: q ∧ idx ≤ i
  | _, [], _, hp => by simp [allPathsChildren] at hp
  | idx, _ :: cs, p, hp => by
    simp only [allPathsChildren, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, _, rfl⟩ | hp'
    · exact ⟨idx, q, rfl, le_rfl⟩
    · obtain ⟨i, q, rfl, hi⟩ := head_ge_of_mem_allPathsChildren (idx + 1) cs p hp'
      exact ⟨i, q, rfl, by omega⟩

/-- A path `p : List ℕ` belongs to `allPaths t` iff `IsPath t p`. -/
theorem mem_allPaths_iff :
    ∀ (t : OrderedTree α) (p : List ℕ), p ∈ allPaths t ↔ IsPath t p
  | .node _ _, [] => by simp [isPath_nil]
  | .node l cs, i :: p => by
    rw [allPaths_node, List.mem_cons, isPath_cons_iff]
    simp only [List.cons_ne_nil, false_or, mem_allPathsChildren_iff, Nat.zero_le, Nat.sub_zero,
      true_and]
    exact ⟨fun ⟨hi, hm⟩ ↦ ⟨hi, (mem_allPaths_iff _ p).mp hm⟩,
      fun ⟨hi, hp⟩ ↦ ⟨hi, (mem_allPaths_iff _ p).mpr hp⟩⟩

/-- Lexicographic comparison on `List ℕ` corresponding to depth-first pre-order traversal. -/
def compareList : List ℕ → List ℕ → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match compare x y with
    | .eq => compareList xs ys
    | o => o

@[simp]
theorem compareList_nil_nil : compareList [] [] = .eq := rfl

@[simp]
theorem compareList_nil_cons (y : ℕ) (ys : List ℕ) : compareList [] (y :: ys) = .lt := rfl

@[simp]
theorem compareList_cons_nil (x : ℕ) (xs : List ℕ) : compareList (x :: xs) [] = .gt := rfl

@[simp]
theorem compareList_cons_cons (x : ℕ) (xs : List ℕ) (y : ℕ) (ys : List ℕ) :
    compareList (x :: xs) (y :: ys) =
      match compare x y with
      | .eq => compareList xs ys
      | o => o := rfl

/-- `compareList p q = .eq` iff `p = q`. -/
theorem compareList_eq_eq_iff : ∀ p q : List ℕ, compareList p q = .eq ↔ p = q
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by
    rw [compareList_cons_cons]
    rcases lt_trichotomy x y with h | rfl | h
    · simp [Nat.compare_eq_lt.mpr h, h.ne]
    · simp only [Nat.compare_eq_eq.mpr rfl, List.cons.injEq, true_and]
      exact compareList_eq_eq_iff xs ys
    · simp [Nat.compare_eq_gt.mpr h, h.ne']

/-- Swapping arguments in `compareList` reverses the `Ordering`. -/
theorem compareList_swap : ∀ p q : List ℕ, (compareList p q).swap = compareList q p
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    rw [compareList_cons_cons, compareList_cons_cons]
    rcases lt_trichotomy x y with h | rfl | h
    · rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_gt.mpr h]; rfl
    · rw [Nat.compare_eq_eq.mpr rfl]; exact compareList_swap xs ys
    · rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_lt.mpr h]; rfl

@[simp]
theorem compareList_refl (p : List ℕ) : compareList p p = .eq :=
  (compareList_eq_eq_iff p p).mpr rfl

/-- Transitivity of `compareList · · = .lt`. -/
theorem compareList_lt_trans :
    ∀ {p q r : List ℕ}, compareList p q = .lt → compareList q r = .lt → compareList p r = .lt
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp at h1
  | _, _ :: _, [], _, h2 => by simp at h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    rw [compareList_cons_cons] at h1 h2 ⊢
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · rcases lt_trichotomy y z with hyz | rfl | hyz
      · rw [Nat.compare_eq_lt.mpr (lt_trans hxy hyz)]
      · rw [Nat.compare_eq_lt.mpr hxy]
      · rw [Nat.compare_eq_gt.mpr hyz] at h2; simp at h2
    · rw [Nat.compare_eq_eq.mpr rfl] at h1
      rcases lt_trichotomy x z with hxz | rfl | hxz
      · rw [Nat.compare_eq_lt.mpr hxz]
      · rw [Nat.compare_eq_eq.mpr rfl] at h2 ⊢; exact compareList_lt_trans h1 h2
      · rw [Nat.compare_eq_gt.mpr hxz] at h2; simp at h2
    · rw [Nat.compare_eq_gt.mpr hxy] at h1; simp at h1

mutual
  /-- `allPaths t` is strictly increasing under `compareList`. -/
  theorem pairwise_compareList_allPaths :
      ∀ t : OrderedTree α, (allPaths t).Pairwise (fun p q ↦ compareList p q = .lt)
    | .node _ cs => by
      rw [allPaths_node, List.pairwise_cons]
      refine ⟨fun q hq ↦ ?_, pairwise_compareList_allPathsChildren 0 cs⟩
      obtain ⟨_, _, rfl, _⟩ := head_ge_of_mem_allPathsChildren 0 cs q hq
      rfl

  private theorem pairwise_compareList_allPathsChildren :
      ∀ (idx : ℕ) (cs : List (OrderedTree α)),
        (allPathsChildren idx cs).Pairwise (fun p q ↦ compareList p q = .lt)
    | _, [] => List.Pairwise.nil
    | idx, c :: cs => by
      rw [allPathsChildren, List.pairwise_append]
      refine ⟨List.pairwise_map.mpr ((pairwise_compareList_allPaths c).imp fun h ↦ by
        simpa [compareList_cons_cons, Nat.compare_eq_eq.mpr rfl] using h),
        pairwise_compareList_allPathsChildren (idx + 1) cs, fun p hp q hq ↦ ?_⟩
      obtain ⟨p', _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨j, q', rfl, hj⟩ := head_ge_of_mem_allPathsChildren (idx + 1) cs q hq
      simp [compareList_cons_cons, Nat.compare_eq_lt.mpr hj]
end

/-- `allPaths t` is duplicate-free. -/
theorem nodup_allPaths (t : OrderedTree α) : (allPaths t).Nodup :=
  (pairwise_compareList_allPaths t).imp fun h heq ↦ by subst heq; simp at h

end OrderedTreeExtras

/-! ### 2. Finite Trees `T_j` and `T_{j,t}` (`def:ti`, `prop:tperf`, `prop:tilr`) -/

section FiniteTrees

/-- Special node at level `t` inside `T_j` (`0 ≤ t ≤ j`): a leaf at `t = 0`, and at `t + 1`
leftmost child `finiteSpine a j t` followed by `Λ_{j - t} - 1` copies of `T_t`. -/
def finiteSpine (a : LinearRecSpec) (j : ℕ) : ℕ → OrderedTree Unit
  | 0 => OrderedTree.node () []
  | t + 1 =>
    OrderedTree.node ()
      (finiteSpine a j t :: List.replicate (a.bigLambda (j - t) - 1) (finiteSpine a t t))

/-- The finite tree `T_j` associated with linear recurrence specification `a`. -/
def finiteTree (a : LinearRecSpec) (j : ℕ) : OrderedTree Unit :=
  finiteSpine a j j

@[simp]
theorem finiteSpine_zero (a : LinearRecSpec) (j : ℕ) :
    finiteSpine a j 0 = OrderedTree.node () [] := rfl

@[simp]
theorem finiteSpine_succ (a : LinearRecSpec) (j t : ℕ) :
    finiteSpine a j (t + 1) =
      OrderedTree.node ()
        (finiteSpine a j t :: List.replicate (a.bigLambda (j - t) - 1) (finiteSpine a t t)) := rfl

/-- Definitional characterization of `finiteTree`. -/
theorem finiteTree_def (a : LinearRecSpec) (j : ℕ) :
    finiteTree a j = finiteSpine a j j := rfl

@[simp]
theorem finiteTree_zero (a : LinearRecSpec) :
    finiteTree a 0 = OrderedTree.node () [] := rfl

/-- For `1 ≤ t ≤ j`, the level-`t` special node of `T_j` has `Λ_{j - t + 1}` children. -/
theorem children_length_finiteSpine (a : LinearRecSpec) {j t : ℕ} (ht : 1 ≤ t) (htj : t ≤ j) :
    (finiteSpine a j t).children.length = a.bigLambda (j - t + 1) := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [finiteSpine_succ, OrderedTree.children_node, List.length_cons, List.length_replicate]
  have hpos := a.bigLambda_pos (j := j - t') (by omega)
  rw [show j - (t' + 1) + 1 = j - t' by omega]; omega

/-- Every finite spine subtree `finiteSpine a j t` has height `t`. -/
@[simp]
theorem height_finiteSpine (a : LinearRecSpec) (j : ℕ) :
    ∀ t : ℕ, (finiteSpine a j t).height = t
  | 0 => rfl
  | t + 1 => by
    rw [finiteSpine_succ, OrderedTree.height_node_of_ne_nil () (List.cons_ne_nil _ _),
      OrderedTree.heightList_cons, height_finiteSpine a j t]
    have hrest :
        OrderedTree.heightList
            (List.replicate (a.bigLambda (j - t) - 1) (finiteSpine a t t)) ≤ t := by
      induction (a.bigLambda (j - t) - 1) with
      | zero => simp
      | succ m ih =>
        rw [List.replicate_succ, OrderedTree.heightList_cons, height_finiteSpine a t t]
        exact max_le le_rfl ih
    omega

/-- Every finite tree `T_j` has height `j` (`def:ti`). -/
@[simp]
theorem height_finiteTree (a : LinearRecSpec) (j : ℕ) : (finiteTree a j).height = j :=
  height_finiteSpine a j j

/-- Every finite spine subtree `finiteSpine a j t` is perfect. -/
theorem isPerfectTree_finiteSpine (a : LinearRecSpec) :
    ∀ t j : ℕ, IsPerfectTree (finiteSpine a j t)
  | 0, _ => isPerfectTree_leaf ()
  | t + 1, j => by
    rw [finiteSpine_succ, isPerfectTree_node_iff]
    intro c hc
    have hht :
        (OrderedTree.node ()
          (finiteSpine a j t ::
            List.replicate (a.bigLambda (j - t) - 1) (finiteSpine a t t))).height = t + 1 := by
      rw [← finiteSpine_succ, height_finiteSpine]
    rw [hht]
    rcases List.mem_cons.mp hc with rfl | hrep
    · exact ⟨isPerfectTree_finiteSpine a t j, by rw [height_finiteSpine]⟩
    · rw [(List.mem_replicate.mp hrep).2]
      exact ⟨isPerfectTree_finiteSpine a t t, by rw [height_finiteSpine]⟩

/-- Every finite tree `T_j` is perfect (`prop:tperf`). -/
theorem isPerfectTree_finiteTree (a : LinearRecSpec) (j : ℕ) :
    IsPerfectTree (finiteTree a j) :=
  isPerfectTree_finiteSpine a j j

/-- Deleting leaves from `finiteSpine a (j + 1) (t + 1)` yields `finiteSpine a j t`. -/
theorem pruneTree_finiteSpine (a : LinearRecSpec) :
    ∀ t j : ℕ, pruneTree (finiteSpine a (j + 1) (t + 1)) = finiteSpine a j t
  | 0, j => by
    rw [finiteSpine_succ, pruneTree_node, pruneForest_eq_nil_of_forall_isLeaf]
    · rfl
    · intro c hc; rcases List.mem_cons.mp hc with rfl | hrep
      · rfl
      · rw [(List.mem_replicate.mp hrep).2]; rfl
  | t + 1, j => by
    rw [finiteSpine_succ, pruneTree_node, pruneForest_eq_map_of_forall_not_isLeaf, List.map_cons,
      List.map_replicate, pruneTree_finiteSpine a t j, pruneTree_finiteSpine a t t,
      Nat.succ_sub_succ_eq_sub, finiteSpine_succ]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hrep
    · rw [← OrderedTree.height_eq_zero_iff_isLeaf, height_finiteSpine]; omega
    · rw [(List.mem_replicate.mp hrep).2, ← OrderedTree.height_eq_zero_iff_isLeaf,
        height_finiteSpine]; omega

/-- For every `j`, deleting leaves from `T_{j + 1}` yields `T_j` (`prop:tilr`). -/
theorem pruneTree_finiteTree (a : LinearRecSpec) (j : ℕ) :
    pruneTree (finiteTree a (j + 1)) = finiteTree a j :=
  pruneTree_finiteSpine a j j

/-- Positive-index version of `prop:tilr`: for `0 < j`, deleting leaves from `T_j` yields
`T_{j - 1}`. -/
theorem pruneTree_finiteTree_of_pos (a : LinearRecSpec) {j : ℕ} (hj : 0 < j) :
    pruneTree (finiteTree a j) = finiteTree a (j - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact pruneTree_finiteTree a m

/-- Valid paths of `T_m` are also valid non-leaf paths of `T_{m + 1}` (`prop:tilr`). -/
theorem isPath_finiteTree_succ {a : LinearRecSpec} {m : ℕ} {p : List ℕ}
    (hp : IsPath (finiteTree a m) p) : IsPath (finiteTree a (m + 1)) p := by
  rw [← pruneTree_finiteTree a m] at hp
  exact ((isPath_pruneTree_iff_of_isPerfectTree (isPerfectTree_finiteTree a (m + 1))
    (by rw [height_finiteTree]; omega) p).mp hp).1

/-- A path `p` in `T_m` addresses a leaf iff `p.length = m`. -/
theorem isLeaf_subtreeAt_finiteTree_iff {a : LinearRecSpec} {m : ℕ} {p : List ℕ}
    (hp : IsPath (finiteTree a m) p) :
    (subtreeAt (finiteTree a m) p hp).IsLeaf ↔ p.length = m := by
  have hle := length_le_height_of_isPath hp
  rw [height_finiteTree] at hle
  rw [← OrderedTree.height_eq_zero_iff_isLeaf,
    height_subtreeAt_of_isPerfectTree (isPerfectTree_finiteTree a m) hp, height_finiteTree]
  omega

/-- Valid paths in `T_m` are exactly non-leaf valid paths in `T_{m + 1}`. -/
theorem isPath_finiteTree_iff_succ_length_lt {a : LinearRecSpec} {m : ℕ} (p : List ℕ) :
    IsPath (finiteTree a m) p ↔ IsPath (finiteTree a (m + 1)) p ∧ p.length < m + 1 := by
  rw [← pruneTree_finiteTree a m, isPath_pruneTree_iff_of_isPerfectTree
    (isPerfectTree_finiteTree a (m + 1)) (by rw [height_finiteTree]; omega)]
  constructor
  · rintro ⟨hp, hnl⟩
    have hne : p.length ≠ m + 1 := fun hlen ↦
      hnl ((isLeaf_subtreeAt_finiteTree_iff hp).mpr hlen)
    have hle := length_le_height_of_isPath hp
    rw [height_finiteTree] at hle
    exact ⟨hp, by omega⟩
  · rintro ⟨hp, hlt⟩
    exact ⟨hp, fun hl ↦ by have := (isLeaf_subtreeAt_finiteTree_iff hp).mp hl; omega⟩

/-- Following `d` leftmost steps from `finiteSpine a j t` (`d ≤ t`) lands at
`finiteSpine a j (t - d)`. -/
theorem subtreeAt?_finiteSpine_replicate_zero (a : LinearRecSpec) (j : ℕ) :
    ∀ {t d : ℕ}, d ≤ t →
      subtreeAt? (finiteSpine a j t) (List.replicate d 0) = some (finiteSpine a j (t - d))
  | _, 0, _ => by simp
  | 0, d + 1, hd => by omega
  | t + 1, d + 1, hd => by
    rw [List.replicate_succ, finiteSpine_succ, subtreeAt?_cons]
    simp only [List.getElem?_cons_zero, Option.bind_some]
    rw [subtreeAt?_finiteSpine_replicate_zero a j (by omega), Nat.succ_sub_succ_eq_sub]

/-- Length of the leading run of `0` entries of a list. -/
def zeroPrefixLen : List ℕ → ℕ
  | 0 :: xs => zeroPrefixLen xs + 1
  | _ => 0

/-- Number of trailing `0` indices at the end of a path `p : List ℕ`. -/
def zeroTailLength (p : List ℕ) : ℕ :=
  zeroPrefixLen p.reverse

@[simp]
theorem zeroTailLength_nil : zeroTailLength [] = 0 := rfl

@[simp]
theorem zeroTailLength_append_zero (p : List ℕ) :
    zeroTailLength (p ++ [0]) = zeroTailLength p + 1 := by
  simp [zeroTailLength, zeroPrefixLen]

@[simp]
theorem zeroTailLength_append_succ (p : List ℕ) (k : ℕ) :
    zeroTailLength (p ++ [k + 1]) = 0 := by
  simp [zeroTailLength, zeroPrefixLen]

private theorem zeroPrefixLen_eq_length_of_all :
    ∀ {r : List ℕ}, r.all (· == 0) = true → zeroPrefixLen r = r.length
  | [], _ => rfl
  | 0 :: r, h => by
    simp only [List.all_cons, beq_self_eq_true, Bool.true_and] at h
    simp [zeroPrefixLen, zeroPrefixLen_eq_length_of_all h]
  | (_ + 1) :: _, h => by simp at h

private theorem zeroPrefixLen_append_of_all :
    ∀ {r : List ℕ} (k : ℕ), r.all (· == 0) = true → zeroPrefixLen (r ++ [k + 1]) = r.length
  | [], _, _ => rfl
  | 0 :: r, k, h => by
    simp only [List.all_cons, beq_self_eq_true, Bool.true_and] at h
    simp [zeroPrefixLen, zeroPrefixLen_append_of_all k h]
  | (_ + 1) :: _, _, h => by simp at h

private theorem zeroTailLength_cons_zero_of_all {p : List ℕ} (h : p.all (· == 0) = true) :
    zeroTailLength p = p.length := by
  have hr : p.reverse.all (· == 0) = true := by simpa [List.all_reverse] using h
  simpa [zeroTailLength, List.length_reverse] using zeroPrefixLen_eq_length_of_all hr

private theorem zeroTailLength_cons_succ_of_all (k : ℕ) {p : List ℕ}
    (h : p.all (· == 0) = true) :
    zeroTailLength ((k + 1) :: p) = p.length := by
  have hr : p.reverse.all (· == 0) = true := by simpa [List.all_reverse] using h
  simpa [zeroTailLength, List.reverse_cons, List.length_reverse] using
    zeroPrefixLen_append_of_all k hr

private theorem zeroTailLength_cons_eq {i : ℕ} {p : List ℕ} (h : p.all (· == 0) = false) :
    zeroTailLength (i :: p) = zeroTailLength p := by
  have hne : ∃ a ∈ p, a ≠ 0 := by
    by_contra hno
    have : p.all (· == 0) = true := List.all_eq_true.mpr fun a ha ↦ by
      by_contra hne0; exact hno ⟨a, ha, by simpa using hne0⟩
    simp [this] at h
  obtain ⟨a, ha, ha0⟩ := hne
  have hpre : ∀ (r q : List ℕ), a ∈ r → zeroPrefixLen (r ++ q) = zeroPrefixLen r := by
    intro r q har
    induction r with
    | nil => simp at har
    | cons x xs ih =>
      rcases List.mem_cons.mp har with rfl | hxs
      · cases a with | zero => exact absurd rfl ha0 | succ => rfl
      · cases x with | zero => simp [zeroPrefixLen, ih hxs] | succ => rfl
  simp only [zeroTailLength, List.reverse_cons]
  exact hpre p.reverse [i] (List.mem_reverse.mpr ha)

private theorem subtreeAt?_finiteSpine_isPath_desc (a : LinearRecSpec) :
    ∀ (p : List ℕ) {j t : ℕ}, t ≤ j → ∀ {s : OrderedTree Unit},
      subtreeAt? (finiteSpine a j t) p = some s → ¬ s.IsLeaf →
        ∃ j' t', t' ≤ j' ∧ 1 ≤ t' ∧ s = finiteSpine a j' t' ∧
          j' - t' = (if p.all (· == 0) then (j - t) + p.length else zeroTailLength p)
  | [], j, t, htj, s, hs, hsl => by
    rw [subtreeAt?_nil] at hs; injection hs with hs'; subst hs'
    rw [← OrderedTree.height_eq_zero_iff_isLeaf, height_finiteSpine] at hsl
    exact ⟨j, t, htj, by omega, rfl, by simp⟩
  | i :: p, j, t, htj, s, hs, hsl => by
    cases t with
    | zero =>
      simp only [finiteSpine_zero, subtreeAt?_cons, List.getElem?_nil, Option.bind_none] at hs
      cases hs
    | succ t' =>
      rw [finiteSpine_succ, subtreeAt?_cons] at hs
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.bind_some] at hs
        obtain ⟨j', t'', ht''j', ht''1, rfl, hdiff⟩ :=
          subtreeAt?_finiteSpine_isPath_desc a p (by omega) hs hsl
        refine ⟨j', t'', ht''j', ht''1, rfl, ?_⟩
        simp only [List.all_cons, beq_self_eq_true, Bool.true_and]
        cases hp : p.all (· == 0)
        · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hdiff ⊢
          rw [hdiff, zeroTailLength_cons_eq hp]
        · simp only [hp, ↓reduceIte, List.length_cons] at hdiff ⊢
          omega
      | succ k =>
        have hlen :
            (finiteSpine a j t' ::
              List.replicate (a.bigLambda (j - t') - 1) (finiteSpine a t' t'))[k + 1]? =
              if k < a.bigLambda (j - t') - 1 then some (finiteSpine a t' t') else none := by
          simp [List.getElem?_replicate]
        rw [hlen] at hs
        split_ifs at hs with hk
        · rw [Option.bind_some] at hs
          obtain ⟨j', t'', ht''j', ht''1, rfl, hdiff⟩ :=
            subtreeAt?_finiteSpine_isPath_desc a p le_rfl hs hsl
          refine ⟨j', t'', ht''j', ht''1, rfl, ?_⟩
          have hall : ((k + 1) :: p).all (· == 0) = false := by simp
          simp only [hall, Bool.false_eq_true, ↓reduceIte]
          cases hp : p.all (· == 0)
          · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hdiff ⊢
            rw [hdiff, zeroTailLength_cons_eq hp]
          · simp only [hp, ↓reduceIte, Nat.sub_self, Nat.zero_add] at hdiff
            rw [hdiff, zeroTailLength_cons_succ_of_all k hp]
        · rw [Option.bind_none] at hs; cases hs

/-- Any non-leaf node at valid path `p` in `T_m` has `Λ_{zeroTailLength p + 1}` children. -/
theorem children_length_subtreeAt_finiteTree (a : LinearRecSpec) (m : ℕ) {p : List ℕ}
    (hp : IsPath (finiteTree a m) p) (hnl : ¬ (subtreeAt (finiteTree a m) p hp).IsLeaf) :
    (subtreeAt (finiteTree a m) p hp).children.length = a.bigLambda (zeroTailLength p + 1) := by
  have hs : subtreeAt? (finiteTree a m) p = some (subtreeAt (finiteTree a m) p hp) :=
    (Option.some_get hp).symm
  obtain ⟨j', t', ht'j', ht'1, heq, hdiff⟩ :=
    subtreeAt?_finiteSpine_isPath_desc a p le_rfl hs hnl
  rw [heq, children_length_finiteSpine a ht'1 ht'j', hdiff]
  cases hall : p.all (· == 0)
  · simp
  · simp [zeroTailLength_cons_zero_of_all hall]

end FiniteTrees

end Papers.arxiv_2203_09340

end
