module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Gudmundsson, Zijin Huang, Sampson
   Wong, "Approximating the lambda-low-density value", arXiv:2211.07039,
   https://arxiv.org/abs/2211.07039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.DataStructure.AVLTree.Basic
public import CslibFrontier.DataStructure.AVLTree.Erase
public import Papers.arxiv_2211_07039.CanonicalSquare
import Mathlib.Tactic.Linarith

/-!
# Dynamic Compressed Quadtree Operations (`arXiv:2211.07039`, Appendix B)

Formalizes Har-Peled Theorem 2.22 (`cthm:quadtree_operations`, `main.tex:750-753`): maintaining a
dynamic compressed quadtree over `CanonicalSquare` in `Z`-order using a height-balanced AVL tree
(`CslibFrontier.DataStructure.AVLTree`), supporting point-location, insertion, and deletion in
`O(log n)` time per operation.

## Main definitions

- `Papers.arxiv_2211_07039.avlPredLT`, `Papers.arxiv_2211_07039.avlPredLE`: logarithmic-time
  strict and non-strict predecessor queries on `Cslib.DataStructure.AVLTree`.
- `Papers.arxiv_2211_07039.DynQuadtree` and `Papers.arxiv_2211_07039.DynQuadtree.Valid`:
  dynamic compressed quadtree backed by an AVL tree in `Z`-order with `O(1)` parent/child links.
- `Papers.arxiv_2211_07039.DynQuadtree.pointLocation`, `insertSquare`, `deleteSquare`:
  `O(log n)` point-location, insertion (returning newly created tree nodes for Algorithm 3), and
  deletion operations.

## Main results

- `Papers.arxiv_2211_07039.DynQuadtree.Valid.card_tree_le`: compressed tree size bound
  `|V| ≤ 2 |stored| + 1`.
- `Papers.arxiv_2211_07039.harPeled_thm_2_22`: Theorem `cthm:quadtree_operations` (Har-Peled
  Theorem 2.22, `main.tex:750-753`): `pointLocation`, `insertSquare`, and `deleteSquare` preserve
  `DynQuadtree.Valid` with exact semantics in `O(log n)` time.
-/

public section

namespace Papers.arxiv_2211_07039

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM
open Cslib.DataStructure
open Cslib.DataStructure.OrderedSet

/-! ### AVL Predecessor Queries and `TimeM` Wrappers -/

/-- Strict predecessor query on an AVL tree (`1` tick per visited node). -/
def avlPredLT {α : Type*} [LinearOrder α] (x : α) : AVLTree α → TimeM ℕ (Option α)
  | .nil => return none
  | .node a _ l r => do
    TimeM.tick 1
    if a < x then
      let res ← avlPredLT x r
      return res.or (some a)
    else
      avlPredLT x l

/-- Non-strict predecessor query (`≤ x`) on an AVL tree (`1` tick per visited node). -/
def avlPredLE {α : Type*} [LinearOrder α] (x : α) : AVLTree α → TimeM ℕ (Option α)
  | .nil => return none
  | .node a _ l r => do
    TimeM.tick 1
    if a ≤ x then
      let res ← avlPredLE x r
      return res.or (some a)
    else
      avlPredLE x l

lemma avlPredLT_time_le {α : Type*} [LinearOrder α] (x : α) {t : AVLTree α}
    (hc : t.HeightConsistent) : (avlPredLT x t).time ≤ t.cachedHeight := by
  induction t with
  | nil => simp [avlPredLT]
  | node a h l r ihl ihr =>
    obtain ⟨hh, hcl, hcr⟩ := hc
    simp only [avlPredLT, time_bind, time_tick, AVLTree.cachedHeight_node]
    split_ifs
    · have := ihr hcr
      simp only [time_bind, time_pure]
      omega
    · have := ihl hcl
      omega

lemma avlPredLE_time_le {α : Type*} [LinearOrder α] (x : α) {t : AVLTree α}
    (hc : t.HeightConsistent) : (avlPredLE x t).time ≤ t.cachedHeight := by
  induction t with
  | nil => simp [avlPredLE]
  | node a h l r ihl ihr =>
    obtain ⟨hh, hcl, hcr⟩ := hc
    simp only [avlPredLE, time_bind, time_tick, AVLTree.cachedHeight_node]
    split_ifs
    · have := ihr hcr
      simp only [time_bind, time_pure]
      omega
    · have := ihl hcl
      omega

lemma avlPredLT_spec {α : Type*} [LinearOrder α] (x : α) {t : AVLTree α}
    (ho : t.Ordered) :
    GreatestResult ((AVLTree.elements t).filter (· < x)) ⟪avlPredLT x t⟫ := by
  induction t with
  | nil =>
    simp [avlPredLT, GreatestResult, AVLTree.elements_nil]
  | node a h l r ihl ihr =>
    obtain ⟨hol, hor, hl_a, ha_r⟩ := ho
    simp only [avlPredLT, ret_bind]
    split_ifs with hax
    · simp only [ret_bind, ret_pure]
      have hspec := ihr hor
      cases hr : ⟪avlPredLT x r⟫ with
      | none =>
        rw [hr] at hspec
        simp only [GreatestResult] at hspec
        simp only [GreatestResult, Finset.mem_filter, AVLTree.mem_elements_node]
        refine ⟨⟨Or.inl rfl, hax⟩, ?_⟩
        intro b hb
        rcases hb.1 with rfl | hbl | hbr
        · exact le_rfl
        · exact (hl_a b hbl).le
        · have : b ∈ (AVLTree.elements r).filter (· < x) := Finset.mem_filter.mpr ⟨hbr, hb.2⟩
          rw [hspec] at this
          exact (Finset.notMem_empty b this).elim
      | some m =>
        rw [hr] at hspec
        simp only [GreatestResult, Finset.mem_filter] at hspec
        simp only [Option.or_some, GreatestResult, Finset.mem_filter, AVLTree.mem_elements_node]
        refine ⟨⟨Or.inr (Or.inr hspec.1.1), hspec.1.2⟩, ?_⟩
        intro b hb
        have ham : a < m := ha_r m hspec.1.1
        rcases hb.1 with rfl | hbl | hbr
        · exact ham.le
        · exact (lt_trans (hl_a b hbl) ham).le
        · exact hspec.2 b ⟨hbr, hb.2⟩
    · have hspec := ihl hol
      have hfilt : (AVLTree.elements (.node a h l r)).filter (· < x) =
          (AVLTree.elements l).filter (· < x) := by
        ext b
        simp only [Finset.mem_filter, AVLTree.mem_elements_node]
        constructor
        · rintro ⟨rfl | hbl | hbr, hbx⟩
          · exact (hax hbx).elim
          · exact ⟨hbl, hbx⟩
          · exact (hax (lt_trans (ha_r b hbr) hbx)).elim
        · rintro ⟨hbl, hbx⟩
          exact ⟨Or.inr (Or.inl hbl), hbx⟩
      rwa [hfilt]

lemma avlPredLE_spec {α : Type*} [LinearOrder α] (x : α) {t : AVLTree α}
    (ho : t.Ordered) :
    GreatestResult ((AVLTree.elements t).filter (· ≤ x)) ⟪avlPredLE x t⟫ := by
  induction t with
  | nil =>
    simp [avlPredLE, GreatestResult, AVLTree.elements_nil]
  | node a h l r ihl ihr =>
    obtain ⟨hol, hor, hl_a, ha_r⟩ := ho
    simp only [avlPredLE, ret_bind]
    split_ifs with hax
    · simp only [ret_bind, ret_pure]
      have hspec := ihr hor
      cases hr : ⟪avlPredLE x r⟫ with
      | none =>
        rw [hr] at hspec
        simp only [GreatestResult] at hspec
        simp only [GreatestResult, Finset.mem_filter, AVLTree.mem_elements_node]
        refine ⟨⟨Or.inl rfl, hax⟩, ?_⟩
        intro b hb
        rcases hb.1 with rfl | hbl | hbr
        · exact le_rfl
        · exact (hl_a b hbl).le
        · have : b ∈ (AVLTree.elements r).filter (· ≤ x) := Finset.mem_filter.mpr ⟨hbr, hb.2⟩
          rw [hspec] at this
          exact (Finset.notMem_empty b this).elim
      | some m =>
        rw [hr] at hspec
        simp only [GreatestResult, Finset.mem_filter] at hspec
        simp only [Option.or_some, GreatestResult, Finset.mem_filter, AVLTree.mem_elements_node]
        refine ⟨⟨Or.inr (Or.inr hspec.1.1), hspec.1.2⟩, ?_⟩
        intro b hb
        have ham : a < m := ha_r m hspec.1.1
        rcases hb.1 with rfl | hbl | hbr
        · exact ham.le
        · exact (lt_trans (hl_a b hbl) ham).le
        · exact hspec.2 b ⟨hbr, hb.2⟩
    · have hspec := ihl hol
      have hfilt : (AVLTree.elements (.node a h l r)).filter (· ≤ x) =
          (AVLTree.elements l).filter (· ≤ x) := by
        ext b
        simp only [Finset.mem_filter, AVLTree.mem_elements_node]
        constructor
        · rintro ⟨rfl | hbl | hbr, hbx⟩
          · exact (hax hbx).elim
          · exact ⟨hbl, hbx⟩
          · exact (hax ((ha_r b hbr).le.trans hbx)).elim
        · rintro ⟨hbl, hbx⟩
          exact ⟨Or.inr (Or.inl hbl), hbx⟩
      rwa [hfilt]

/-- `TimeM`-instrumented AVL membership query charging `searchVisits + 1` steps. -/
def avlContainsTime {α : Type*} [LinearOrder α] (x : α) (t : AVLTree α) : TimeM ℕ Bool := do
  TimeM.tick (AVLTree.searchVisits x t + 1)
  return AVLTree.contains x t

@[simp] lemma avlContainsTime_ret {α : Type*} [LinearOrder α] (x : α) (t : AVLTree α) :
    ⟪avlContainsTime x t⟫ = AVLTree.contains x t := by simp [avlContainsTime]

@[simp] lemma avlContainsTime_time {α : Type*} [LinearOrder α] (x : α) (t : AVLTree α) :
    (avlContainsTime x t).time = AVLTree.searchVisits x t + 1 := by simp [avlContainsTime]

/-- `TimeM`-instrumented AVL strict-successor query charging `successorVisits + 1` steps. -/
def avlSuccTime {α : Type*} [LinearOrder α] (x : α) (t : AVLTree α) : TimeM ℕ (Option α) := do
  TimeM.tick (AVLTree.successorVisits x t + 1)
  return AVLTree.successor x t

@[simp] lemma avlSuccTime_ret {α : Type*} [LinearOrder α] (x : α) (t : AVLTree α) :
    ⟪avlSuccTime x t⟫ = AVLTree.successor x t := by simp [avlSuccTime]

@[simp] lemma avlSuccTime_time {α : Type*} [LinearOrder α] (x : α) (t : AVLTree α) :
    (avlSuccTime x t).time = AVLTree.successorVisits x t + 1 := by simp [avlSuccTime]

/-- `TimeM`-instrumented AVL insertion charging `searchVisits + 1` steps. -/
def avlInsertTime {α : Type*} [LinearOrder α] (x : α) (t : AVLTree α) : TimeM ℕ (AVLTree α) := do
  TimeM.tick (AVLTree.searchVisits x t + 1)
  return AVLTree.insert x t

@[simp] lemma avlInsertTime_ret {α : Type*} [LinearOrder α] (x : α) (t : AVLTree α) :
    ⟪avlInsertTime x t⟫ = AVLTree.insert x t := by simp [avlInsertTime]

@[simp] lemma avlInsertTime_time {α : Type*} [LinearOrder α] (x : α) (t : AVLTree α) :
    (avlInsertTime x t).time = AVLTree.searchVisits x t + 1 := by simp [avlInsertTime]

/-- `TimeM`-instrumented AVL erasure charging `eraseVisits + 1` steps. -/
def avlEraseTime {α : Type*} [LinearOrder α] (x : α) (t : AVLTree α) : TimeM ℕ (AVLTree α) := do
  TimeM.tick (AVLTree.eraseVisits x t + 1)
  return AVLTree.erase x t

@[simp] lemma avlEraseTime_ret {α : Type*} [LinearOrder α] (x : α) (t : AVLTree α) :
    ⟪avlEraseTime x t⟫ = AVLTree.erase x t := by simp [avlEraseTime]

@[simp] lemma avlEraseTime_time {α : Type*} [LinearOrder α] (x : α) (t : AVLTree α) :
    (avlEraseTime x t).time = AVLTree.eraseVisits x t + 1 := by simp [avlEraseTime]

/-! ### Dynamic Compressed Quadtree (`cthm:quadtree_operations`) -/

private lemma prefix_or_prefix {α : Type*} {a b c : List α}
    (ha : a <+: c) (hb : b <+: c) : a <+: b ∨ b <+: a := by
  rcases ha with ⟨ta, rfl⟩
  rcases hb with ⟨tb, htb⟩
  rcases List.append_eq_append_iff.mp htb with ⟨d, rfl, _⟩ | ⟨d, rfl, _⟩
  · exact Or.inr ⟨d, rfl⟩
  · exact Or.inl ⟨d, rfl⟩

/-- Dynamic compressed quadtree (`main.tex:750-753`) storing all active and routing nodes in a
height-balanced AVL tree ordered by `Z`-order, together with `O(1)` parent and child pointers. -/
structure DynQuadtree where
  /-- Height-balanced AVL tree of all compressed quadtree nodes in `Z`-order. -/
  tree : AVLTree CanonicalSquare
  /-- Set of actively stored canonical squares (`stored ⊆ tree.elements`). -/
  stored : Finset CanonicalSquare
  /-- Parent pointer (`none` for `CanonicalSquare.root` and absent squares). -/
  parent : CanonicalSquare → Option CanonicalSquare
  /-- Direct children list of each node (`≤ 4` children per node). -/
  children : CanonicalSquare → List CanonicalSquare

/-- Well-formedness invariants of a dynamic compressed quadtree. -/
structure DynQuadtree.Valid (qt : DynQuadtree) : Prop where
  /-- Underlying AVL tree is ordered, height-consistent, and balanced. -/
  avlValid : qt.tree.Valid
  /-- Root `[0, 1)²` is always present. -/
  root_mem : CanonicalSquare.root ∈ qt.tree.elements
  /-- Every stored square is a node of the tree. -/
  stored_sub : qt.stored ⊆ qt.tree.elements
  /-- Node set is closed under LCA. -/
  lca_closed : ∀ u ∈ qt.tree.elements, ∀ v ∈ qt.tree.elements, u.lca v ∈ qt.tree.elements
  /-- Root has no parent. -/
  parent_root : qt.parent CanonicalSquare.root = none
  /-- Absent squares have no parent. -/
  parent_notMem : ∀ v, v ∉ qt.tree.elements → qt.parent v = none
  /-- Every non-root node has its deepest proper ancestor in `qt.tree` as its parent. -/
  parent_spec : ∀ v ∈ qt.tree.elements, v ≠ CanonicalSquare.root →
    ∃ p ∈ qt.tree.elements, qt.parent v = some p ∧ p < v ∧ p.toPath <+: v.toPath ∧
      ∀ w ∈ qt.tree.elements, w ≠ v → w.toPath <+: v.toPath → w.toPath <+: p.toPath
  /-- Children lists are duplicate-free, match `parent`, and are empty off-tree. -/
  children_nodup : ∀ p, (qt.children p).Nodup
  children_iff : ∀ p ∈ qt.tree.elements, ∀ c,
    c ∈ qt.children p ↔ c ∈ qt.tree.elements ∧ qt.parent c = some p
  children_notMem : ∀ p, p ∉ qt.tree.elements → qt.children p = []
  /-- Every node has at most `4` children. -/
  children_length_le : ∀ p, (qt.children p).length ≤ 4
  /-- Every non-root unstored routing node has at least `2` children (ensuring `|V| ≤ 2|P| + 1`). -/
  nonStored_branching : ∀ v ∈ qt.tree.elements, v ≠ CanonicalSquare.root →
    v ∉ qt.stored → 2 ≤ (qt.children v).length

/-- Empty dynamic compressed quadtree containing only the sentinel root `[0, 1)²`. -/
def DynQuadtree.empty : DynQuadtree where
  tree := AVLTree.insert CanonicalSquare.root .nil
  stored := ∅
  parent := fun _ ↦ none
  children := fun _ ↦ []

@[simp]
theorem DynQuadtree.empty_stored : DynQuadtree.empty.stored = ∅ := by
  rfl

lemma DynQuadtree.empty_valid : DynQuadtree.empty.Valid := by
  have hnil : (AVLTree.nil : AVLTree CanonicalSquare).Valid := by
    refine ⟨?_, trivial, trivial⟩
    simp [AVLTree.Ordered, SearchTree.Ordered]
  have htree : DynQuadtree.empty.tree.Valid := AVLTree.valid_insert hnil CanonicalSquare.root
  have hel : DynQuadtree.empty.tree.elements = {CanonicalSquare.root} := by
    simp [DynQuadtree.empty, AVLTree.elements_insert, AVLTree.elements_nil]
  refine ⟨htree, by rw [hel]; simp, by simp [DynQuadtree.empty], ?_, rfl, fun _ _ ↦ rfl, ?_,
    fun _ ↦ List.nodup_nil, ?_, fun _ _ ↦ rfl, fun _ ↦ by simp [DynQuadtree.empty], ?_⟩
  · intro u hu v hv
    rw [hel, Finset.mem_singleton] at hu hv ⊢
    subst hu hv
    exact CanonicalSquare.lca_self _
  · intro v hv hne
    rw [hel, Finset.mem_singleton] at hv
    exact (hne hv).elim
  · intro p _ c
    simp only [DynQuadtree.empty, List.not_mem_nil, false_iff, not_and]
    intro _ h; cases h
  · intro v hv hne _
    rw [hel, Finset.mem_singleton] at hv
    exact (hne hv).elim

/-- Every valid dynamic compressed quadtree has at most `2 * qt.stored.card + 1` nodes. -/
theorem DynQuadtree.Valid.card_tree_le {qt : DynQuadtree} (hqt : qt.Valid) :
    qt.tree.elements.card ≤ 2 * qt.stored.card + 1 := by
  let V := qt.tree.elements
  let R := V.filter fun v ↦ v ≠ CanonicalSquare.root ∧ v ∉ qt.stored
  have hsum_ch : ∑ v ∈ V, (qt.children v).length = V.card - 1 := by
    have hbij : (∑ v ∈ V, (qt.children v).length) = (V.erase CanonicalSquare.root).card := by
      have h1 : (V.erase CanonicalSquare.root).card =
          ∑ p ∈ V, ((V.erase CanonicalSquare.root).filter fun c ↦ qt.parent c = some p).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext c
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hc0, hcV⟩
            obtain ⟨p, hpV, hpar, _, _, _⟩ := hqt.parent_spec c hcV hc0
            exact ⟨p, hpV, ⟨hc0, hcV⟩, hpar⟩
          · rintro ⟨_, _, hc, _⟩
            exact hc
        · intro p₁ _ p₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro c hc1 hc2
          simp only [Finset.mem_filter] at hc1 hc2
          rw [hc1.2] at hc2
          injection hc2.2 with heq
          exact hne heq
      rw [h1]
      apply Finset.sum_congr rfl
      intro p hp
      have hset : (qt.children p).toFinset =
          (V.erase CanonicalSquare.root).filter fun c ↦ qt.parent c = some p := by
        ext c
        simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_erase, hqt.children_iff p hp]
        constructor
        · rintro ⟨hcV, hpar⟩
          refine ⟨⟨?_, hcV⟩, hpar⟩
          rintro rfl
          rw [hqt.parent_root] at hpar
          cases hpar
        · rintro ⟨⟨_, hcV⟩, hpar⟩
          exact ⟨hcV, hpar⟩
      rw [← hset, List.toFinset_card_of_nodup (hqt.children_nodup p)]
    rw [hbij, Finset.card_erase_of_mem hqt.root_mem]
  have hR_le : 2 * R.card ≤ ∑ v ∈ V, (qt.children v).length := by
    have hsub : R ⊆ V := Finset.filter_subset _ V
    calc 2 * R.card
        = ∑ _v ∈ R, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ R, (qt.children v).length := by
          apply Finset.sum_le_sum
          intro v hv
          simp only [R, Finset.mem_filter] at hv
          exact hqt.nonStored_branching v hv.1 hv.2.1 hv.2.2
      _ ≤ ∑ v ∈ V, (qt.children v).length := Finset.sum_le_sum_of_subset hsub
  have hV_sub : V ⊆ R ∪ insert CanonicalSquare.root qt.stored := by
    intro v hv
    by_cases h0 : v = CanonicalSquare.root
    · subst h0; simp
    · by_cases hs : v ∈ qt.stored
      · simp [hs]
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, h0, hs⟩)
  have hcard_le : V.card ≤ R.card + (qt.stored.card + 1) := by
    calc V.card
        ≤ (R ∪ insert CanonicalSquare.root qt.stored).card := Finset.card_le_card hV_sub
      _ ≤ R.card + (insert CanonicalSquare.root qt.stored).card := Finset.card_union_le _ _
      _ ≤ R.card + (qt.stored.card + 1) := Nat.add_le_add_left (Finset.card_insert_le _ _) _
  have hV_pos : 1 ≤ V.card := Finset.card_pos.mpr ⟨CanonicalSquare.root, hqt.root_mem⟩
  change V.card ≤ 2 * qt.stored.card + 1
  omega

/-- Point-location query (`main.tex:750-753`): finds the smallest (deepest) canonical square in
`qt.tree` containing `q` using `2` AVL predecessor lookups (`O(log n)` time). -/
def DynQuadtree.pointLocation (qt : DynQuadtree) (q : CanonicalSquare) :
    TimeM ℕ CanonicalSquare := do
  let predOpt ← avlPredLE q qt.tree
  match predOpt with
  | none => return CanonicalSquare.root
  | some pred =>
    let w := pred.lca q
    let p1Opt ← avlPredLE w qt.tree
    match p1Opt with
    | none => return CanonicalSquare.root
    | some p1 => return p1.lca w

@[simp] lemma DynQuadtree.pointLocation_with_stored (qt : DynQuadtree)
    (S : Finset CanonicalSquare) (q : CanonicalSquare) :
    ({ qt with stored := S } : DynQuadtree).pointLocation q = qt.pointLocation q := by rfl

/-- Correctness and `O(log n)` time bound of `DynQuadtree.pointLocation`. -/
theorem DynQuadtree.pointLocation_spec {qt : DynQuadtree} (hqt : qt.Valid) (q : CanonicalSquare) :
    let u := ⟪qt.pointLocation q⟫
    u ∈ qt.tree.elements ∧
      u.toPath <+: q.toPath ∧
      (∀ w ∈ qt.tree.elements, w.toPath <+: q.toPath → w.toPath <+: u.toPath) ∧
      (qt.pointLocation q).time ≤ 4 * Nat.log 2 (qt.tree.elements.card + 1) := by
  dsimp only
  have hpred_spec := avlPredLE_spec q hqt.avlValid.ordered
  have hroot_le_q : CanonicalSquare.root ∈ (qt.tree.elements).filter (· ≤ q) :=
    Finset.mem_filter.mpr ⟨hqt.root_mem, CanonicalSquare.root_le q⟩
  cases hpred : ⟪avlPredLE q qt.tree⟫ with
  | none =>
    rw [hpred] at hpred_spec
    simp only [GreatestResult] at hpred_spec
    rw [hpred_spec] at hroot_le_q
    exact (Finset.notMem_empty _ hroot_le_q).elim
  | some pred =>
    rw [hpred] at hpred_spec
    simp only [GreatestResult, Finset.mem_filter] at hpred_spec
    let w := pred.lca q
    have hp1_spec := avlPredLE_spec w hqt.avlValid.ordered
    have hroot_le_w : CanonicalSquare.root ∈ (qt.tree.elements).filter (· ≤ w) :=
      Finset.mem_filter.mpr ⟨hqt.root_mem, CanonicalSquare.root_le w⟩
    cases hp1 : ⟪avlPredLE w qt.tree⟫ with
    | none =>
      rw [hp1] at hp1_spec
      simp only [GreatestResult] at hp1_spec
      rw [hp1_spec] at hroot_le_w
      exact (Finset.notMem_empty _ hroot_le_w).elim
    | some p1 =>
      rw [hp1] at hp1_spec
      simp only [GreatestResult, Finset.mem_filter] at hp1_spec
      have hret : ⟪qt.pointLocation q⟫ = p1.lca w := by
        simp [DynQuadtree.pointLocation, hpred, w, hp1]
      have hmem_u : p1.lca w ∈ qt.tree.elements := by
        by_cases heq : p1 = w
        · rw [heq, CanonicalSquare.lca_self, ← heq]
          exact hp1_spec.1.1
        · have hw_le_pred : w ≤ pred := CanonicalSquare.lca_le_left pred q
          have h1 : (p1.lca w).toPath <+: (p1.lca pred).toPath :=
            CanonicalSquare.isPrefix_lca_iff.mpr
              ⟨CanonicalSquare.lca_isPrefix_left p1 w,
               (CanonicalSquare.lca_isPrefix_right p1 w).trans
                 (CanonicalSquare.lca_isPrefix_left pred q)⟩
          have hw_pre : (p1.lca pred).toPath <+: w.toPath :=
            CanonicalSquare.isPrefix_of_le_of_le hp1_spec.1.2 hw_le_pred
              (CanonicalSquare.lca_isPrefix_left p1 pred)
              (CanonicalSquare.lca_isPrefix_right p1 pred)
          have h2 : (p1.lca pred).toPath <+: (p1.lca w).toPath :=
            CanonicalSquare.isPrefix_lca_iff.mpr
              ⟨CanonicalSquare.lca_isPrefix_left p1 pred, hw_pre⟩
          have hsame : p1.lca w = p1.lca pred := CanonicalSquare.toPath_injective
            (List.IsPrefix.eq_of_length h1 (le_antisymm h1.length_le h2.length_le))
          rw [hsame]
          exact hqt.lca_closed p1 hp1_spec.1.1 pred hpred_spec.1.1
      have hpre_q : (p1.lca w).toPath <+: q.toPath :=
        (CanonicalSquare.lca_isPrefix_right p1 w).trans (CanonicalSquare.lca_isPrefix_right pred q)
      have hmax : ∀ z ∈ qt.tree.elements, z.toPath <+: q.toPath →
          z.toPath <+: (p1.lca w).toPath := by
        intro z hzV hzq
        have hz_le_q : z ≤ q := CanonicalSquare.le_of_isPrefix hzq
        have hz_le_pred : z ≤ pred := hpred_spec.2 z ⟨hzV, hz_le_q⟩
        have hz_pre_pred : z.toPath <+: pred.toPath :=
          CanonicalSquare.isPrefix_of_le_of_le hz_le_pred hpred_spec.1.2 (List.prefix_refl _) hzq
        have hz_pre_w : z.toPath <+: w.toPath :=
          CanonicalSquare.isPrefix_lca_iff.mpr ⟨hz_pre_pred, hzq⟩
        have hz_le_w : z ≤ w := CanonicalSquare.le_of_isPrefix hz_pre_w
        have hz_le_p1 : z ≤ p1 := hp1_spec.2 z ⟨hzV, hz_le_w⟩
        have hz_pre_p1 : z.toPath <+: p1.toPath :=
          CanonicalSquare.isPrefix_of_le_of_le hz_le_p1 hp1_spec.1.2 (List.prefix_refl _) hz_pre_w
        exact CanonicalSquare.isPrefix_lca_iff.mpr ⟨hz_pre_p1, hz_pre_w⟩
      have ht_bound : (qt.pointLocation q).time ≤ 4 * Nat.log 2 (qt.tree.elements.card + 1) := by
        simp only [DynQuadtree.pointLocation, time_bind]
        have ht1 := avlPredLE_time_le q hqt.avlValid.heightConsistent
        have ht2 := avlPredLE_time_le w hqt.avlValid.heightConsistent
        have hh := hqt.avlValid.cachedHeight_le_two_mul_log
        have hmatch : (match ⟪avlPredLE q qt.tree⟫ with
            | none => (return CanonicalSquare.root : TimeM ℕ CanonicalSquare)
            | some pred' => do
              let w' := pred'.lca q
              let p1Opt ← avlPredLE w' qt.tree
              match p1Opt with
              | none => return CanonicalSquare.root
              | some p1' => return p1'.lca w').time = (avlPredLE w qt.tree).time := by
          rw [hpred]
          simp only [time_bind]
          change (avlPredLE w qt.tree).time +
            (match ⟪avlPredLE w qt.tree⟫ with
              | none => (return CanonicalSquare.root : TimeM ℕ CanonicalSquare)
              | some p1' => return p1'.lca w).time = _
          rw [hp1]
          simp
        rw [hmatch]
        omega
      rw [hret]
      exact ⟨hmem_u, hpre_q, hmax, ht_bound⟩

/-- Finds the shallowest strict descendant `c ∈ qt.tree` of `w` on the path to `y`. -/
lemma DynQuadtree.Valid.exists_shallowest_strict_desc {qt : DynQuadtree} (hqt : qt.Valid)
    {w y : CanonicalSquare} (hyV : y ∈ qt.tree.elements)
    (hwy : w.toPath <+: y.toPath) (hne : w ≠ y) :
    ∃ c ∈ qt.tree.elements, w.toPath <+: c.toPath ∧ c.toPath <+: y.toPath ∧ w ≠ c ∧
      ∀ par ∈ qt.tree.elements, qt.parent c = some par → par.toPath <+: w.toPath := by
  let S := qt.tree.elements.filter (fun z ↦ w.toPath <+: z.toPath ∧ z.toPath <+: y.toPath ∧ w ≠ z)
  have hSne : S.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hyV, hwy, List.prefix_refl _, hne⟩⟩
  obtain ⟨c, hcS, hcmin⟩ := Finset.exists_min_image S CanonicalSquare.level hSne
  simp only [S, Finset.mem_filter] at hcS
  refine ⟨c, hcS.1, hcS.2.1, hcS.2.2.1, hcS.2.2.2, ?_⟩
  intro par hparV hparc
  have hc0 : c ≠ CanonicalSquare.root := by
    rintro rfl
    have hlen := hcS.2.1.length_le
    simp only [CanonicalSquare.toPath_root, List.length_nil, CanonicalSquare.toPath_length] at hlen
    exact hcS.2.2.2 (CanonicalSquare.toPath_injective
      (List.IsPrefix.eq_of_length hcS.2.1 (by simp [CanonicalSquare.toPath_length]; omega)))
  obtain ⟨p', _, hp'eq, hp'lt, hp'pre, _⟩ := hqt.parent_spec c hcS.1 hc0
  rw [hparc] at hp'eq; injection hp'eq with heq; subst heq
  rcases prefix_or_prefix hp'pre hcS.2.1 with h | h
  · exact h
  · by_cases hpw : w = par
    · exact hpw ▸ List.prefix_refl _
    · have hparS : par ∈ S := Finset.mem_filter.mpr ⟨hparV, h, hp'pre.trans hcS.2.2.1, hpw⟩
      have hle := hcmin par hparS
      have hlt : par.level < c.level := by
        have := hp'pre.length_le
        simp only [CanonicalSquare.toPath_length] at this
        by_contra hge
        exact hp'lt.ne (CanonicalSquare.toPath_injective
          (List.IsPrefix.eq_of_length hp'pre (by simp [CanonicalSquare.toPath_length]; omega)))
      omega


end Papers.arxiv_2211_07039
