module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Fang, "Bijective proof of a
   conjecture on unit interval posets", arXiv:2212.13040, https://arxiv.org/abs/2212.13040, DOI:
   https://doi.org/10.46298/dmtcs.10837. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option

import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Nodup

/-!
# Plane Trees, Gorn Path Addresses, and Depth-First / Breadth-First Traversals

Formalizes plane trees `PlaneTree n` with `n` non-root nodes (`n + 1` vertices), Gorn path
addresses (`ValidPath`, `TreeNode`, `NonRootNode`), clockwise right-to-left DFS pre-order
(`dfsList`, `dfsEquiv`), and right-to-left BFS order (`bfsList`, `bfsEquiv`) used in Section 3 of
Wenjie Fang, *Bijective proof of a conjecture on unit interval posets* (`arXiv:2212.13040`).

## Main declarations

- `PlaneTree`, `PlaneTree.root`, `planeTree_zero_eq_root`: plane trees with `n` non-root nodes.
- `ValidPath`, `subtreeAt`, `TreeNode`, `NonRootNode`, `card_node`, `card_nonRootNode`,
  `parentPath`, `arityAt`, `maxArity`, `rtlChildIndex`, `pathPrefixRTLIndices`: Gorn path
  addresses, arities, and right-to-left sibling indices.
- `pathsAtDepth`, `bfsList`, `dfsList`, `bfsEquiv`, `dfsEquiv`, `depthCount`, `cumDepthCount`,
  `ltrDepthNodes`, `existsUnique_depth_sub_of_pos_le`, `bfsEquiv_eq_ltrDepthNodes`, `DfsLT`,
  `dfsEquiv_lt_iff_parent_le_lex`: breadth-first and depth-first right-to-left node traversals.

## Source correspondence

- `unit-interval-order.tex`:
  - Section 2: `PlaneTree`, `PlaneTree.root`.
  - Section 3: Gorn path addresses and BFS/DFS traversals underlying
    `\label{constr:posettolac}`, and
    `\label{constr:lactobounce}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2212_13040

public section

/-! ### 1. Plane Trees and Gorn Path Node Addresses -/

/-- A plane tree with `n` non-root nodes (`n + 1` total vertices). -/
@[ext]
structure PlaneTree (n : ℕ) : Type where
  /-- The underlying unlabeled rooted ordered tree. -/
  val : OrderedTree Unit
  /-- Vertex count constraint: `n` non-root nodes plus the root. -/
  nodeCount_eq : val.nodeCount = n + 1
  deriving DecidableEq

/-- The unique plane tree with `0` non-root nodes (a single root vertex). -/
def PlaneTree.root : PlaneTree 0 := ⟨.node () [], rfl⟩

/-- Every plane tree with `0` non-root nodes equals `PlaneTree.root`. -/
lemma planeTree_zero_eq_root (t : PlaneTree 0) : t = PlaneTree.root := by
  ext1
  cases h : t.val with
  | node u cs =>
    cases u
    have hnc := t.nodeCount_eq
    rw [h, OrderedTree.nodeCount_node] at hnc
    have hnil : cs = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc ↦ by
      have hlt := OrderedTree.nodeCount_child_lt (l := ()) hc
      rw [OrderedTree.nodeCount_node] at hlt
      have := OrderedTree.one_le_nodeCount c
      omega
    subst hnil
    rfl

section GornPaths

variable {α : Type*}

/-- Predicate asserting that `p : List ℕ` is a valid Gorn path from the root of `t`. -/
def ValidPath : OrderedTree α → List ℕ → Prop
  | _, [] => True
  | .node _ cs, i :: p => ∃ hi : i < cs.length, ValidPath cs[i] p
termination_by _ p => p.length

@[simp]
theorem validPath_nil (t : OrderedTree α) : ValidPath t [] := by
  cases t
  rw [ValidPath]
  trivial

@[simp, grind =]
theorem validPath_node_cons (l : α) (cs : List (OrderedTree α)) (i : ℕ) (p : List ℕ) :
    ValidPath (.node l cs) (i :: p) ↔ ∃ hi : i < cs.length, ValidPath cs[i] p := by
  rw [ValidPath]

theorem validPath_cons_iff {t : OrderedTree α} {i : ℕ} {p : List ℕ} :
    ValidPath t (i :: p) ↔ ∃ hi : i < t.children.length, ValidPath t.children[i] p := by
  cases t
  simp

/-- Boolean decision function for `ValidPath`. -/
def validPathBool : OrderedTree α → List ℕ → Bool
  | _, [] => true
  | .node _ cs, i :: p => if hi : i < cs.length then validPathBool cs[i] p else false
termination_by _ p => p.length

/-- `validPathBool` coincides with `ValidPath`. -/
theorem validPathBool_eq_true_iff (t : OrderedTree α) (p : List ℕ) :
    validPathBool t p = true ↔ ValidPath t p := by
  induction p generalizing t with
  | nil => simp [validPathBool]
  | cons i p ih =>
    cases t with
    | node l cs =>
      rw [validPathBool, validPath_node_cons]
      split_ifs with hi
      · exact (ih cs[i]).trans ⟨fun h ↦ ⟨hi, h⟩, fun ⟨_, h⟩ ↦ h⟩
      · exact ⟨by simp, fun ⟨h, _⟩ ↦ hi h⟩

/-- Computable decidability of `ValidPath`. -/
instance instDecidableValidPath (t : OrderedTree α) (p : List ℕ) :
    Decidable (ValidPath t p) :=
  decidable_of_bool (validPathBool t p) (validPathBool_eq_true_iff t p)

/-- The subtree of `t` rooted at Gorn path `p`, defaulting to `t` on out-of-bounds paths. -/
def subtreeAt : OrderedTree α → List ℕ → OrderedTree α
  | t, [] => t
  | t@(.node _ cs), i :: p => if _ : i < cs.length then subtreeAt cs[i] p else t
termination_by _ p => p.length

@[simp, grind =]
theorem subtreeAt_nil (t : OrderedTree α) : subtreeAt t [] = t := by
  rw [subtreeAt]

@[simp, grind =]
theorem subtreeAt_node_cons_of_lt (l : α) (cs : List (OrderedTree α)) {i : ℕ}
    (hi : i < cs.length) (p : List ℕ) :
    subtreeAt (.node l cs) (i :: p) = subtreeAt cs[i] p := by
  rw [subtreeAt]
  split_ifs
  rfl

@[simp, grind =]
theorem subtreeAt_node_cons_of_le (l : α) (cs : List (OrderedTree α)) {i : ℕ}
    (hi : cs.length ≤ i) (p : List ℕ) :
    subtreeAt (.node l cs) (i :: p) = .node l cs := by
  rw [subtreeAt]
  split_ifs with h
  · exact absurd h (Nat.not_lt.mpr hi)
  · rfl

theorem validPath_of_append_left {t : OrderedTree α} {p q : List ℕ}
    (h : ValidPath t (p ++ q)) : ValidPath t p := by
  induction p generalizing t with
  | nil => exact validPath_nil t
  | cons i p ih =>
    cases t with
    | node l cs =>
      obtain ⟨hi, hp⟩ := (validPath_node_cons l cs i (p ++ q)).mp h
      exact (validPath_node_cons l cs i p).mpr ⟨hi, ih hp⟩

theorem validPath_take {t : OrderedTree α} {p : List ℕ} (h : ValidPath t p) (k : ℕ) :
    ValidPath t (p.take k) := by
  rw [← List.take_append_drop k p] at h
  exact validPath_of_append_left h

theorem validPath_dropLast {t : OrderedTree α} {p : List ℕ} (h : ValidPath t p) :
    ValidPath t p.dropLast := by
  rw [List.dropLast_eq_take]
  exact validPath_take h (p.length - 1)

theorem validPath_append_iff {t : OrderedTree α} {p q : List ℕ} (hp : ValidPath t p) :
    ValidPath t (p ++ q) ↔ ValidPath (subtreeAt t p) q := by
  induction p generalizing t with
  | nil => simp
  | cons i p ih =>
    cases t with
    | node l cs =>
      obtain ⟨hi, hcp⟩ := (validPath_node_cons l cs i p).mp hp
      simp only [List.cons_append, validPath_node_cons, subtreeAt_node_cons_of_lt _ _ hi]
      exact ⟨fun ⟨_, hq⟩ ↦ (ih hcp).mp hq, fun hq ↦ ⟨hi, (ih hcp).mpr hq⟩⟩

theorem subtreeAt_append {t : OrderedTree α} {p q : List ℕ} (hp : ValidPath t p) :
    subtreeAt t (p ++ q) = subtreeAt (subtreeAt t p) q := by
  induction p generalizing t with
  | nil => simp
  | cons i p ih =>
    cases t with
    | node l cs =>
      obtain ⟨hi, hcp⟩ := (validPath_node_cons l cs i p).mp hp
      simp only [List.cons_append, subtreeAt_node_cons_of_lt _ _ hi]
      exact ih hcp

theorem length_lt_nodeCount_of_validPath {t : OrderedTree α} {p : List ℕ} (hp : ValidPath t p) :
    p.length < t.nodeCount := by
  induction t generalizing p with
  | node l cs ih =>
    cases p with
    | nil => simp only [List.length_nil, OrderedTree.nodeCount_node]; omega
    | cons i q =>
      obtain ⟨hi, hq⟩ := (validPath_node_cons l cs i q).mp hp
      have hsub := ih cs[i] (List.getElem_mem hi) hq
      have hlt := OrderedTree.nodeCount_child_lt (l := l) (List.getElem_mem hi)
      simp only [List.length_cons]
      omega

/-- Valid Gorn path addresses of vertices in `t`. -/
@[expose] def TreeNode (t : OrderedTree α) : Type := { p : List ℕ // ValidPath t p }

/-- Valid non-empty Gorn path addresses of non-root vertices in `t`. -/
@[expose] def NonRootNode (t : OrderedTree α) : Type := { p : List ℕ // p ≠ [] ∧ ValidPath t p }

@[ext]
theorem TreeNode.ext {t : OrderedTree α} {p q : TreeNode t} (h : p.1 = q.1) : p = q :=
  Subtype.ext h

@[ext]
theorem NonRootNode.ext {t : OrderedTree α} {u v : NonRootNode t} (h : u.1 = v.1) : u = v :=
  Subtype.ext h

instance TreeNode.instDecidableEq (t : OrderedTree α) : DecidableEq (TreeNode t) :=
  inferInstanceAs (DecidableEq { p : List ℕ // ValidPath t p })

instance NonRootNode.instDecidableEq (t : OrderedTree α) :
    DecidableEq (NonRootNode t) :=
  inferInstanceAs (DecidableEq { p : List ℕ // p ≠ [] ∧ ValidPath t p })

/-- Non-root valid Gorn paths of `t` in clockwise (right-to-left) DFS pre-order. -/
def dfsList : OrderedTree α → List (List ℕ)
  | .node _ cs =>
    (List.finRange cs.length).reverse.flatMap fun i ↦
      [i.1] :: ((dfsList cs[i.1]).map (i.1 :: ·))
termination_by t => t.nodeCount
decreasing_by exact OrderedTree.nodeCount_child_lt (List.getElem_mem i.2)

@[simp]
theorem dfsList_node (l : α) (cs : List (OrderedTree α)) :
    dfsList (.node l cs) =
      (List.finRange cs.length).reverse.flatMap fun i ↦
        [i.1] :: ((dfsList cs[i.1]).map (i.1 :: ·)) := by
  rw [dfsList]

theorem mem_dfsList_iff {t : OrderedTree α} {p : List ℕ} :
    p ∈ dfsList t ↔ p ≠ [] ∧ ValidPath t p := by
  induction t generalizing p with
  | node l cs ih =>
    rw [dfsList_node, List.mem_flatMap]
    constructor
    · rintro ⟨i, _, hp⟩
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact ⟨List.cons_ne_nil _ _, (validPath_node_cons l cs i.1 []).mpr ⟨i.2, validPath_nil _⟩⟩
      · rcases List.mem_map.mp hmem with ⟨q, hq, rfl⟩
        exact ⟨List.cons_ne_nil _ _, (validPath_node_cons l cs i.1 q).mpr
          ⟨i.2, ((ih cs[i.1] (List.getElem_mem i.2)).mp hq).2⟩⟩
    · rintro ⟨hne, hvalid⟩
      rcases p with _ | ⟨j, q⟩
      · exact absurd rfl hne
      obtain ⟨hj, hq⟩ := (validPath_node_cons l cs j q).mp hvalid
      refine ⟨⟨j, hj⟩, List.mem_reverse.mpr (List.mem_finRange ⟨j, hj⟩), ?_⟩
      rcases eq_or_ne q [] with rfl | hqne
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨q, (ih cs[j] (List.getElem_mem hj)).mpr ⟨hqne, hq⟩, rfl⟩)

theorem dfsList_nodup (t : OrderedTree α) : (dfsList t).Nodup := by
  induction t with
  | node l cs ih =>
    rw [dfsList_node, List.nodup_flatMap]
    refine ⟨fun i _ ↦ List.nodup_cons.mpr ⟨?_,
        (ih cs[i.1] (List.getElem_mem i.2)).map List.cons_injective⟩, ?_⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨q, hq, hqeq⟩
      exact (mem_dfsList_iff.mp hq).1 (List.cons.inj hqeq).2
    · refine ((List.nodup_finRange cs.length).reverse).imp fun {i j} hij p hpi hpj ↦ ?_
      have hhead : ∀ {k : Fin cs.length} {x : List ℕ},
          x ∈ [k.1] :: ((dfsList cs[k.1]).map (k.1 :: ·)) → x.head? = some k.1 := by
        intro k x hx
        rcases List.mem_cons.mp hx with rfl | hxm
        · rfl
        · rcases List.mem_map.mp hxm with ⟨q, _, rfl⟩; rfl
      have h1 := hhead hpi
      have h2 := hhead hpj
      rw [h1, Option.some.injEq] at h2
      exact hij (Fin.ext h2.symm)

theorem dfsList_length (t : OrderedTree α) : (dfsList t).length = t.nodeCount - 1 := by
  induction t with
  | node l cs ih =>
    rw [dfsList_node, OrderedTree.nodeCount_node, Nat.add_sub_cancel_left, List.length_flatMap]
    let f : Fin cs.length → ℕ := fun i ↦ ([i.1] :: ((dfsList cs[i.1]).map (i.1 :: ·))).length
    change ((List.finRange cs.length).reverse.map f).sum = _
    rw [← List.sum_reverse, List.map_reverse, List.reverse_reverse,
      show (List.finRange cs.length).map f =
          (List.finRange cs.length).map fun i : Fin cs.length ↦ cs[i.1].nodeCount from
        List.map_congr_left fun i _ ↦ by
          simp only [f, List.length_cons, List.length_map, ih cs[i.1] (List.getElem_mem i.2)]
          have hpos := OrderedTree.one_le_nodeCount cs[i.1]
          omega]
    conv_rhs => rw [← List.ofFn_getElem (xs := cs), List.ofFn_eq_map, List.map_map]
    rfl

/-- Computable `Fintype` instance on `NonRootNode t`. -/
instance NonRootNode.instFintype (t : OrderedTree α) : Fintype (NonRootNode t) :=
  Fintype.ofEquiv { p : List ℕ // p ∈ (dfsList t).toFinset }
    ⟨fun p ↦ ⟨p.1, mem_dfsList_iff.mp (List.mem_toFinset.mp p.2)⟩,
      fun u ↦ ⟨u.1, List.mem_toFinset.mpr (mem_dfsList_iff.mpr u.2)⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ NonRootNode.ext rfl⟩

/-- Equivalence between `TreeNode t` and `Option (NonRootNode t)` sending `[]` to `none`. -/
@[expose] def nodeEquivOption (t : OrderedTree α) : TreeNode t ≃ Option (NonRootNode t) where
  toFun p := if h : p.1 = [] then none else some ⟨p.1, h, p.2⟩
  invFun
    | none => ⟨[], validPath_nil t⟩
    | some u => ⟨u.1, u.2.2⟩
  left_inv p := by
    by_cases h : p.1 = []
    · simp only [h, ↓reduceDIte]
      exact TreeNode.ext h.symm
    · simp only [h, ↓reduceDIte]
      rfl
  right_inv x := by
    cases x with
    | none => rfl
    | some u => simp [u.2.1]; rfl

/-- Computable `Fintype` instance on `TreeNode t`. -/
instance TreeNode.instFintype (t : OrderedTree α) : Fintype (TreeNode t) :=
  Fintype.ofEquiv (Option (NonRootNode t)) (nodeEquivOption t).symm

/-- Total number of non-root nodes in `t` equals `t.nodeCount - 1`. -/
theorem card_nonRootNode (t : OrderedTree α) : Fintype.card (NonRootNode t) = t.nodeCount - 1 := by
  have heq : Fintype.card (NonRootNode t) = (dfsList t).toFinset.card := by
    rw [← Fintype.card_coe (dfsList t).toFinset]
    exact Fintype.card_congr
      ⟨fun u ↦ ⟨u.1, List.mem_toFinset.mpr (mem_dfsList_iff.mpr u.2)⟩,
        fun p ↦ ⟨p.1, mem_dfsList_iff.mp (List.mem_toFinset.mp p.2)⟩,
        fun _ ↦ NonRootNode.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  rw [heq, List.toFinset_card_of_nodup (dfsList_nodup t), dfsList_length]

/-- Total number of nodes in `t` equals `t.nodeCount`. -/
theorem card_node (t : OrderedTree α) : Fintype.card (TreeNode t) = t.nodeCount := by
  rw [Fintype.card_congr (nodeEquivOption t), Fintype.card_option, card_nonRootNode t]
  have hpos := OrderedTree.one_le_nodeCount t
  omega

/-- Depth (distance from the root) of a node `p : TreeNode t`. -/
def TreeNode.depth {t : OrderedTree α} (p : TreeNode t) : ℕ := p.1.length

theorem TreeNode.depth_def {t : OrderedTree α} (p : TreeNode t) : p.depth = p.1.length := by
  rw [TreeNode.depth]

/-- Depth (distance from the root) of a non-root node `u : NonRootNode t`. -/
def NonRootNode.depth {t : OrderedTree α} (u : NonRootNode t) : ℕ := u.1.length

theorem NonRootNode.depth_def {t : OrderedTree α} (u : NonRootNode t) : u.depth = u.1.length := by
  rw [NonRootNode.depth]

/-- Coercion of a non-root node to `TreeNode t`. -/
def NonRootNode.toNode {t : OrderedTree α} (u : NonRootNode t) : TreeNode t := ⟨u.1, u.2.2⟩

theorem NonRootNode.toNode_val {t : OrderedTree α} (u : NonRootNode t) : u.toNode.1 = u.1 := by
  rw [NonRootNode.toNode]

theorem NonRootNode.one_le_depth {t : OrderedTree α} (u : NonRootNode t) : 1 ≤ u.depth :=
  List.length_pos_iff.mpr u.2.1

/-- Parent node of a non-root node `u : NonRootNode t`. -/
def parentPath {t : OrderedTree α} (u : NonRootNode t) : TreeNode t :=
  ⟨u.1.dropLast, validPath_dropLast u.2.2⟩

@[simp, grind =]
theorem parentPath_val {t : OrderedTree α} (u : NonRootNode t) :
    (parentPath u).1 = u.1.dropLast := by
  rw [parentPath]

theorem depth_parentPath {t : OrderedTree α} (u : NonRootNode t) :
    (parentPath u).depth = u.depth - 1 := by
  rw [TreeNode.depth, parentPath_val, List.length_dropLast, NonRootNode.depth]

/-- Number of direct children of the node at Gorn path `p` in `t`. -/
def arityAt (t : OrderedTree α) (p : List ℕ) : ℕ := (subtreeAt t p).children.length

theorem arityAt_def (t : OrderedTree α) (p : List ℕ) :
    arityAt t p = (subtreeAt t p).children.length := by
  rw [arityAt]

@[simp]
theorem arityAt_nil (t : OrderedTree α) : arityAt t [] = t.children.length := by
  simp [arityAt]

@[simp]
theorem arityAt_node_cons {l : α} {cs : List (OrderedTree α)} {i : ℕ}
    (hi : i < cs.length) (p : List ℕ) :
    arityAt (.node l cs) (i :: p) = arityAt cs[i] p := by
  simp [arityAt, subtreeAt_node_cons_of_lt _ _ hi]

/-- Maximum arity (maximum number of direct children) over all nodes of `t`. -/
def maxArity (t : OrderedTree α) : ℕ :=
  (Finset.univ : Finset (TreeNode t)).sup fun p ↦ arityAt t p.1

theorem arityAt_le_maxArity (t : OrderedTree α) (p : TreeNode t) :
    arityAt t p.1 ≤ maxArity t :=
  Finset.le_sup (f := fun q : TreeNode t ↦ arityAt t q.1) (Finset.mem_univ p)

theorem getLast_lt_arityAt_parent {t : OrderedTree α} (u : NonRootNode t) :
    u.1.getLast u.2.1 < arityAt t (parentPath u).1 := by
  have hpath : u.1 = (parentPath u).1 ++ [u.1.getLast u.2.1] :=
    (List.dropLast_append_getLast u.2.1).symm
  have hv := u.2.2
  rw [hpath, validPath_append_iff (parentPath u).2, validPath_cons_iff] at hv
  exact hv.1

/-- 1-indexed right-to-left child position of `u : NonRootNode t` among its parent's children. -/
def rtlChildIndex (t : OrderedTree α) (u : NonRootNode t) : ℕ :=
  arityAt t (parentPath u).1 - u.1.getLast u.2.1

theorem rtlChildIndex_eq {t : OrderedTree α} (u : NonRootNode t) {parent : List ℕ} {i : ℕ}
    (h : u.1 = parent ++ [i]) : rtlChildIndex t u = arityAt t parent - i := by
  rw [rtlChildIndex, show (parentPath u).1 = parent by simp [parentPath_val, h],
    show u.1.getLast u.2.1 = i by simp [h]]

theorem one_le_rtlChildIndex (t : OrderedTree α) (u : NonRootNode t) : 1 ≤ rtlChildIndex t u := by
  have hlt := getLast_lt_arityAt_parent u
  rw [rtlChildIndex]
  omega

theorem rtlChildIndex_le_arityAt (t : OrderedTree α) (u : NonRootNode t) :
    rtlChildIndex t u ≤ arityAt t (parentPath u).1 :=
  Nat.sub_le _ _

theorem rtlChildIndex_le_maxArity (t : OrderedTree α) (u : NonRootNode t) :
    rtlChildIndex t u ≤ maxArity t :=
  (rtlChildIndex_le_arityAt t u).trans (arityAt_le_maxArity t (parentPath u))

/-- The 1-indexed right-to-left child position of the `(k + 1)`-st prefix of `u` along the
root-to-`u` path. -/
def pathPrefixRTLIndices (t : OrderedTree α) (u : NonRootNode t) (k : Fin u.1.length) : ℕ :=
  rtlChildIndex t ⟨u.1.take (k.1 + 1),
    List.ne_nil_of_length_pos (by
      simp only [List.length_take, lt_min_iff, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ, true_and]
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) k.2),
    validPath_take u.2.2 (k.1 + 1)⟩

theorem pathPrefixRTLIndices_eq (t : OrderedTree α) (u : NonRootNode t) (k : Fin u.1.length) :
    pathPrefixRTLIndices t u k = arityAt t (u.1.take k.1) - u.1[k.1] := by
  rw [pathPrefixRTLIndices]
  exact rtlChildIndex_eq _ (List.take_succ_eq_append_getElem k.2)

end GornPaths

/-! ### 2. Breadth-First and Depth-First Right-to-Left Traversals -/

section Traversals

variable {α : Type*}

/-- Valid Gorn paths of `t` at depth `d`, ordered from right to left. -/
def pathsAtDepth : OrderedTree α → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | .node _ cs, d + 1 =>
    (List.finRange cs.length).reverse.flatMap fun i ↦ (pathsAtDepth cs[i.1] d).map (i.1 :: ·)
termination_by t _ => t.nodeCount
decreasing_by exact OrderedTree.nodeCount_child_lt (List.getElem_mem i.2)

@[simp]
theorem pathsAtDepth_zero (t : OrderedTree α) : pathsAtDepth t 0 = [[]] := by
  cases t
  rw [pathsAtDepth]

@[simp]
theorem pathsAtDepth_node_succ (l : α) (cs : List (OrderedTree α)) (d : ℕ) :
    pathsAtDepth (.node l cs) (d + 1) =
      (List.finRange cs.length).reverse.flatMap fun i ↦
        (pathsAtDepth cs[i.1] d).map (i.1 :: ·) := by
  rw [pathsAtDepth]

theorem mem_pathsAtDepth_iff {t : OrderedTree α} {d : ℕ} {p : List ℕ} :
    p ∈ pathsAtDepth t d ↔ p.length = d ∧ ValidPath t p := by
  induction d generalizing t p with
  | zero =>
    rw [pathsAtDepth_zero, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, h ▸ validPath_nil t⟩, fun h ↦ h.1⟩
  | succ d ih =>
    cases t with
    | node l cs =>
      rw [pathsAtDepth_node_succ, List.mem_flatMap]
      constructor
      · rintro ⟨i, _, hp⟩
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        obtain ⟨hqlen, hqval⟩ := (ih (t := cs[i.1])).mp hq
        exact ⟨by simp [hqlen], (validPath_node_cons l cs i.1 q).mpr ⟨i.2, hqval⟩⟩
      · rintro ⟨hlen, hval⟩
        rcases p with _ | ⟨j, q⟩
        · simp at hlen
        obtain ⟨hj, hqval⟩ := (validPath_node_cons l cs j q).mp hval
        exact ⟨⟨j, hj⟩, List.mem_reverse.mpr (List.mem_finRange ⟨j, hj⟩),
          List.mem_map.mpr ⟨q, (ih (t := cs[j])).mpr ⟨by simp_all, hqval⟩, rfl⟩⟩

theorem pathsAtDepth_nodup (t : OrderedTree α) (d : ℕ) : (pathsAtDepth t d).Nodup := by
  induction d generalizing t with
  | zero =>
    rw [pathsAtDepth_zero]
    exact List.nodup_singleton []
  | succ d ih =>
    cases t with
    | node l cs =>
      rw [pathsAtDepth_node_succ, List.nodup_flatMap]
      refine ⟨fun i _ ↦ (ih cs[i.1]).map List.cons_injective,
        ((List.nodup_finRange cs.length).reverse).imp fun {i j} hij p hpi hpj ↦ ?_⟩
      rcases List.mem_map.mp hpi with ⟨q₁, _, hq₁⟩
      rcases List.mem_map.mp hpj with ⟨q₂, _, hq₂⟩
      rw [← hq₁] at hq₂
      exact hij (Fin.ext (List.cons.inj hq₂).1)

theorem pathsAtDepth_pairwise_revLex (t : OrderedTree α) (d : ℕ) :
    (pathsAtDepth t d).Pairwise fun p q ↦ p.length = q.length ∧ List.Lex (· < ·) q p := by
  induction d generalizing t with
  | zero => simp
  | succ d ih =>
    cases t with
    | node l cs =>
      rw [pathsAtDepth_node_succ, List.pairwise_flatMap]
      refine ⟨fun i _ ↦ ?_, ?_⟩
      · rw [List.pairwise_map]
        exact (ih cs[i.1]).imp fun ⟨hlen, hlex⟩ ↦ ⟨by simp [hlen], List.Lex.cons hlex⟩
      · have hpw : ((List.finRange cs.length).reverse).Pairwise
            fun i j : Fin cs.length ↦ j.1 < i.1 := by
          rw [List.pairwise_reverse, List.pairwise_iff_getElem]
          intro a b ha hb hab
          simpa using hab
        refine hpw.imp fun {i j} hij p hp q hq ↦ ?_
        rcases List.mem_map.mp hp with ⟨p', hp', rfl⟩
        rcases List.mem_map.mp hq with ⟨q', hq', rfl⟩
        exact ⟨by simp [(mem_pathsAtDepth_iff.mp hp').1, (mem_pathsAtDepth_iff.mp hq').1],
          List.Lex.rel hij⟩

theorem pathsAtDepth_eq_nil_of_nodeCount_le {t : OrderedTree α} {d : ℕ}
    (hd : t.nodeCount ≤ d) : pathsAtDepth t d = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro p hp
  obtain ⟨rfl, hval⟩ := mem_pathsAtDepth_iff.mp hp
  exact absurd (length_lt_nodeCount_of_validPath hval) (Nat.not_lt.mpr hd)

/-- Non-root valid Gorn paths of `t` in breadth-first order (increasing depth, then right-to-left
at each depth). -/
def bfsList (t : OrderedTree α) : List (List ℕ) :=
  ((List.range (t.nodeCount - 1)).map (· + 1)).flatMap (pathsAtDepth t)

/-- Definitional expansion of `bfsList`. -/
theorem bfsList_def (t : OrderedTree α) :
    bfsList t = ((List.range (t.nodeCount - 1)).map (· + 1)).flatMap (pathsAtDepth t) := by
  rw [bfsList]

theorem mem_bfsList_iff {t : OrderedTree α} {p : List ℕ} :
    p ∈ bfsList t ↔ p ≠ [] ∧ ValidPath t p := by
  rw [bfsList, List.mem_flatMap]
  constructor
  · rintro ⟨d, hd, hp⟩
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hd
    obtain ⟨hlen, hval⟩ := mem_pathsAtDepth_iff.mp hp
    exact ⟨List.ne_nil_of_length_pos (by omega), hval⟩
  · rintro ⟨hne, hval⟩
    have h1 : 1 ≤ p.length := List.length_pos_iff.mpr hne
    have hlt := length_lt_nodeCount_of_validPath hval
    exact ⟨p.length, List.mem_map.mpr ⟨p.length - 1, List.mem_range.mpr (by omega), by omega⟩,
      mem_pathsAtDepth_iff.mpr ⟨rfl, hval⟩⟩

theorem bfsList_nodup (t : OrderedTree α) : (bfsList t).Nodup := by
  rw [bfsList, List.nodup_flatMap]
  refine ⟨fun d _ ↦ pathsAtDepth_nodup t d,
    ((List.nodup_range (n := t.nodeCount - 1)).map (fun a b h ↦ by omega)).imp ?_⟩
  intro d₁ d₂ hd p hp₁ hp₂
  exact hd ((mem_pathsAtDepth_iff.mp hp₁).1.symm.trans (mem_pathsAtDepth_iff.mp hp₂).1)

theorem bfsList_length (t : OrderedTree α) : (bfsList t).length = t.nodeCount - 1 := by
  have hfin : (bfsList t).toFinset = (dfsList t).toFinset := by
    ext p
    simp [mem_bfsList_iff, mem_dfsList_iff]
  rw [← List.toFinset_card_of_nodup (bfsList_nodup t), hfin,
    List.toFinset_card_of_nodup (dfsList_nodup t), dfsList_length]

theorem bfsList_pairwise_order (t : OrderedTree α) :
    (bfsList t).Pairwise fun p q ↦
      p.length < q.length ∨ (p.length = q.length ∧ List.Lex (· < ·) q p) := by
  rw [bfsList, List.pairwise_flatMap]
  refine ⟨fun d _ ↦ (pathsAtDepth_pairwise_revLex t d).imp fun hpq ↦ Or.inr hpq, ?_⟩
  have hpw : (((List.range (t.nodeCount - 1)).map (· + 1))).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun hab ↦ Nat.add_lt_add_right hab 1
  refine hpw.imp fun {d₁ d₂} hd p hp q hq ↦ Or.inl ?_
  rw [(mem_pathsAtDepth_iff.mp hp).1, (mem_pathsAtDepth_iff.mp hq).1]
  exact hd

/-- Equivalence between `Fin n` and `NonRootNode t.val` induced by a duplicate-free list `L` of
length `n` enumerating all non-root valid paths. -/
def nonRootNodeEquivOfList {n : ℕ} (t : PlaneTree n) (L : List (List ℕ))
    (hlen : L.length = n) (hnodup : L.Nodup)
    (hmem : ∀ p, p ∈ L ↔ p ≠ [] ∧ ValidPath t.val p) : Fin n ≃ NonRootNode t.val where
  toFun i := ⟨L[i.1]'(i.2.trans_eq hlen.symm), (hmem _).mp (List.getElem_mem _)⟩
  invFun u := ⟨L.idxOf u.1, hlen ▸ List.idxOf_lt_length_iff.mpr ((hmem u.1).mpr u.2)⟩
  left_inv i := Fin.ext (hnodup.idxOf_getElem (i := i.1) (i.2.trans_eq hlen.symm))
  right_inv u := NonRootNode.ext (List.getElem_idxOf _)

/-- Equivalence between `Fin n` and non-root nodes of `t : PlaneTree n` via BFS order. -/
def bfsEquiv {n : ℕ} (t : PlaneTree n) : Fin n ≃ NonRootNode t.val :=
  nonRootNodeEquivOfList t (bfsList t.val)
    (by rw [bfsList_length t.val, t.nodeCount_eq, Nat.add_sub_cancel]) (bfsList_nodup t.val)
    (fun _ ↦ mem_bfsList_iff)

/-- Equivalence between `Fin n` and non-root nodes of `t : PlaneTree n` via clockwise DFS. -/
def dfsEquiv {n : ℕ} (t : PlaneTree n) : Fin n ≃ NonRootNode t.val :=
  nonRootNodeEquivOfList t (dfsList t.val)
    (by rw [dfsList_length t.val, t.nodeCount_eq, Nat.add_sub_cancel]) (dfsList_nodup t.val)
    (fun _ ↦ mem_dfsList_iff)

@[simp, grind =]
theorem bfsEquiv_apply_val {n : ℕ} (t : PlaneTree n) (i : Fin n) :
    (bfsEquiv t i).1 = (bfsList t.val)[i.1]'(by
      rw [bfsList_length t.val, t.nodeCount_eq]; exact i.2) := by
  rw [bfsEquiv, nonRootNodeEquivOfList]
  rfl

@[simp, grind =]
theorem dfsEquiv_apply_val {n : ℕ} (t : PlaneTree n) (i : Fin n) :
    (dfsEquiv t i).1 = (dfsList t.val)[i.1]'(by
      rw [dfsList_length t.val, t.nodeCount_eq]; exact i.2) := by
  rw [dfsEquiv, nonRootNodeEquivOfList]
  rfl

/-- Number of nodes of `t` at depth `d` (`α_d`). -/
def depthCount (t : OrderedTree α) (d : ℕ) : ℕ := (pathsAtDepth t d).length

theorem depthCount_def (t : OrderedTree α) (d : ℕ) :
    depthCount t d = (pathsAtDepth t d).length := by
  rw [depthCount]

/-- Cumulative number of non-root nodes of `t` at depths `1, ..., ℓ` (`s_ℓ`). -/
def cumDepthCount (t : OrderedTree α) (ℓ : ℕ) : ℕ :=
  ((List.range ℓ).map fun d ↦ depthCount t (d + 1)).sum

theorem cumDepthCount_def (t : OrderedTree α) (ℓ : ℕ) :
    cumDepthCount t ℓ = ((List.range ℓ).map fun d ↦ depthCount t (d + 1)).sum := by
  rw [cumDepthCount]

/-- Nodes of `t` at depth `d` in left-to-right order (increasing lexicographic order). -/
def ltrDepthNodes (t : OrderedTree α) (d : ℕ) : List (List ℕ) := (pathsAtDepth t d).reverse

theorem ltrDepthNodes_def (t : OrderedTree α) (d : ℕ) :
    ltrDepthNodes t d = (pathsAtDepth t d).reverse := by
  rw [ltrDepthNodes]

theorem ltrDepthNodes_pairwise_lex (t : OrderedTree α) (d : ℕ) :
    (ltrDepthNodes t d).Pairwise fun p q ↦ p.length = q.length ∧ List.Lex (· < ·) p q := by
  rw [ltrDepthNodes, List.pairwise_reverse]
  exact (pathsAtDepth_pairwise_revLex t d).imp fun ⟨hlen, hlex⟩ ↦ ⟨hlen.symm, hlex⟩

@[simp]
theorem cumDepthCount_zero (t : OrderedTree α) : cumDepthCount t 0 = 0 := by
  simp [cumDepthCount]

theorem cumDepthCount_succ (t : OrderedTree α) (ℓ : ℕ) :
    cumDepthCount t (ℓ + 1) = cumDepthCount t ℓ + depthCount t (ℓ + 1) := by
  simp [cumDepthCount, List.range_succ]

theorem cumDepthCount_mono (t : OrderedTree α) {a b : ℕ} (hab : a ≤ b) :
    cumDepthCount t a ≤ cumDepthCount t b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [cumDepthCount_succ]; exact Nat.le_add_right _ _)

theorem cumDepthCount_nodeCount_sub_one (t : OrderedTree α) :
    cumDepthCount t (t.nodeCount - 1) = t.nodeCount - 1 := by
  have hlen := bfsList_length t
  rw [bfsList, List.length_flatMap, List.map_map] at hlen
  exact hlen

private lemma getElem_flatMap_eq {β γ : Type*} (L : List β) (f : β → List γ) (j : Fin L.length)
    (m : ℕ) (hm : m < (f L[j.1]).length) :
    ∃ hlt : ((L.take j.1).map (fun x ↦ (f x).length)).sum + m < (L.flatMap f).length,
      (L.flatMap f)[((L.take j.1).map (fun x ↦ (f x).length)).sum + m] = (f L[j.1])[m] := by
  induction L with
  | nil => exact Fin.elim0 j
  | cons a as ih =>
    rcases j with ⟨_ | j, hj⟩
    · have hm' : m < (f a).length := hm
      have hlen_le : (f a).length ≤ (List.flatMap f (a :: as)).length := by simp [List.flatMap_cons]
      refine ⟨by simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add]; omega, ?_⟩
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatMap_cons]
      exact List.getElem_append_left hm'
    · obtain ⟨hlt, heq⟩ := ih ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (by simpa using hm)
      dsimp only at hlt heq
      have hsum_eq : ((List.take (j + 1) (a :: as)).map fun x ↦ (f x).length).sum + m =
          (f a).length + (((as.take j).map fun x ↦ (f x).length).sum + m) := by simp [Nat.add_assoc]
      refine ⟨by simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
          List.length_append]; omega, ?_⟩
      simp only [List.flatMap_cons, List.getElem_cons_succ, hsum_eq,
        List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact heq

theorem existsUnique_depth_sub_of_pos_le {n : ℕ} (t : PlaneTree n) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃! p : ℕ × ℕ, 1 ≤ p.1 ∧ p.2 < depthCount t.val p.1 ∧ k = cumDepthCount t.val p.1 - p.2 := by
  have htot : cumDepthCount t.val n = n := by
    have h := cumDepthCount_nodeCount_sub_one t.val
    rw [t.nodeCount_eq, Nat.add_sub_cancel] at h
    exact h
  have hex : ∃ ℓ, k ≤ cumDepthCount t.val ℓ := ⟨n, by omega⟩
  set ℓ := Nat.find hex
  have hℓ_le : k ≤ cumDepthCount t.val ℓ := Nat.find_spec hex
  have hℓ_pos : 1 ≤ ℓ := by
    by_contra h0
    rw [show ℓ = 0 by omega, cumDepthCount_zero] at hℓ_le
    omega
  have hprev : cumDepthCount t.val (ℓ - 1) < k := by
    by_contra hge
    exact Nat.find_min hex (by omega : ℓ - 1 < ℓ) (Nat.not_lt.mp hge)
  have hℓ_succ : cumDepthCount t.val ℓ = cumDepthCount t.val (ℓ - 1) + depthCount t.val ℓ := by
    conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega]
    rw [cumDepthCount_succ, show ℓ - 1 + 1 = ℓ by omega]
  refine ⟨(ℓ, cumDepthCount t.val ℓ - k), ⟨hℓ_pos, by dsimp only; omega, by dsimp only; omega⟩,
    ?_⟩
  rintro ⟨ℓ', r'⟩ ⟨hℓ'pos, hr', hk'⟩
  dsimp only at hℓ'pos hr' hk'
  have hsucc' : cumDepthCount t.val ℓ' =
      cumDepthCount t.val (ℓ' - 1) + depthCount t.val ℓ' := by
    conv_lhs => rw [show ℓ' = (ℓ' - 1) + 1 by omega]
    rw [cumDepthCount_succ, show ℓ' - 1 + 1 = ℓ' by omega]
  have hℓeq : ℓ = ℓ' := by
    rcases lt_trichotomy ℓ ℓ' with hlt | heq | hgt
    · have hle := cumDepthCount_mono t.val (by omega : ℓ ≤ ℓ' - 1)
      omega
    · exact heq
    · have hle := cumDepthCount_mono t.val (by omega : ℓ' ≤ ℓ - 1)
      omega
  subst hℓeq
  refine Prod.ext rfl ?_
  dsimp only
  omega

theorem bfsEquiv_eq_ltrDepthNodes {n : ℕ} (t : PlaneTree n) {k ℓ r : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hℓ : 1 ≤ ℓ) (hr : r < depthCount t.val ℓ)
    (hk : k = cumDepthCount t.val ℓ - r) :
    (bfsEquiv t ⟨k - 1, by omega⟩).1 =
      (ltrDepthNodes t.val ℓ)[r]'(by rw [ltrDepthNodes, List.length_reverse]; exact hr) := by
  have hℓ_le : ℓ ≤ n := by
    by_contra hgt
    have hnil := pathsAtDepth_eq_nil_of_nodeCount_le (t := t.val) (d := ℓ)
      (by rw [t.nodeCount_eq]; omega)
    rw [depthCount, hnil, List.length_nil] at hr
    omega
  rw [bfsEquiv_apply_val]
  let L := (List.range n).map (· + 1)
  have hLlen : L.length = n := by simp [L]
  have hLj : L[ℓ - 1]'(by rw [hLlen]; omega) = ℓ := by simp [L]; omega
  have htake : ((L.take (ℓ - 1)).map fun d ↦ (pathsAtDepth t.val d).length).sum =
      cumDepthCount t.val (ℓ - 1) := by
    simp only [L, ← List.map_take, List.take_range, min_eq_left (by omega : ℓ - 1 ≤ n),
      List.map_map, cumDepthCount, depthCount]
    rfl
  have hsucc : cumDepthCount t.val ℓ = cumDepthCount t.val (ℓ - 1) + depthCount t.val ℓ := by
    conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega]
    rw [cumDepthCount_succ, show ℓ - 1 + 1 = ℓ by omega]
  have hm : depthCount t.val ℓ - 1 - r <
      (pathsAtDepth t.val (L[ℓ - 1]'(by rw [hLlen]; omega))).length := by
    rw [hLj]
    change _ < depthCount t.val ℓ
    omega
  obtain ⟨hlt, heq⟩ := getElem_flatMap_eq L (pathsAtDepth t.val) ⟨ℓ - 1, by rw [hLlen]; omega⟩
    (depthCount t.val ℓ - 1 - r) hm
  dsimp only at hlt heq
  have hidx : ((L.take (ℓ - 1)).map fun d ↦ (pathsAtDepth t.val d).length).sum +
      (depthCount t.val ℓ - 1 - r) = k - 1 := by
    rw [htake]
    omega
  have hbfs : bfsList t.val = L.flatMap (pathsAtDepth t.val) := by
    rw [bfsList, t.nodeCount_eq, Nat.add_sub_cancel]
  simp only [hbfs]
  have heq' : (L.flatMap (pathsAtDepth t.val))[k - 1]'(by simp only [← hidx]; exact hlt) =
      (pathsAtDepth t.val ℓ)[depthCount t.val ℓ - 1 - r]'(by
        change _ < depthCount t.val ℓ; omega) := by
    simp only [← hidx, heq, hLj]
  rw [heq']
  simp only [ltrDepthNodes, List.getElem_reverse]
  congr 1

/-- Strict clockwise right-to-left DFS pre-order relation on Gorn paths. -/
def DfsLT : List ℕ → List ℕ → Prop
  | [], _ :: _ => True
  | a :: p, b :: q => b < a ∨ (a = b ∧ DfsLT p q)
  | _, _ => False

private lemma dfsLT_asymm {p q : List ℕ} (h : DfsLT p q) : ¬ DfsLT q p := by
  induction p generalizing q with
  | nil => cases q <;> simp [DfsLT] at h ⊢
  | cons a p ih =>
    cases q with
    | nil => simp [DfsLT] at h
    | cons b q =>
      simp only [DfsLT] at h ⊢
      rintro (hab | ⟨rfl, hqp⟩)
      · rcases h with hba | ⟨rfl, _⟩ <;> omega
      · rcases h with hba | ⟨_, hpq⟩
        · omega
        · exact ih hpq hqp

private lemma dfsList_pairwise_dfsLT (t : OrderedTree α) : (dfsList t).Pairwise DfsLT := by
  induction t with
  | node l cs ih =>
    rw [dfsList_node, List.pairwise_flatMap]
    refine ⟨fun i _ ↦ List.pairwise_cons.mpr ⟨?_, ?_⟩, ?_⟩
    · intro q hq
      rcases List.mem_map.mp hq with ⟨q', hq', rfl⟩
      cases q' with
      | nil => exact absurd rfl (mem_dfsList_iff.mp hq').1
      | cons _ _ => exact Or.inr ⟨rfl, trivial⟩
    · rw [List.pairwise_map]
      exact (ih cs[i.1] (List.getElem_mem i.2)).imp fun h ↦ Or.inr ⟨rfl, h⟩
    · have hpw : ((List.finRange cs.length).reverse).Pairwise
          fun i j : Fin cs.length ↦ j.1 < i.1 := by
        rw [List.pairwise_reverse, List.pairwise_iff_getElem]
        intro a b ha hb hab
        simpa using hab
      refine hpw.imp fun {i j} hij p hp q hq ↦ ?_
      have hhead : ∀ {k : Fin cs.length} {x : List ℕ},
          x ∈ [k.1] :: ((dfsList cs[k.1]).map (k.1 :: ·)) → ∃ s, x = k.1 :: s := by
        intro k x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨[], rfl⟩
        · rcases List.mem_map.mp hx' with ⟨y, _, rfl⟩
          exact ⟨y, rfl⟩
      rcases hhead hp with ⟨sp, rfl⟩
      rcases hhead hq with ⟨sq, rfl⟩
      exact Or.inl hij

private lemma dfsLT_append_singleton_iff {u w : List ℕ} {last : ℕ} (hlen : u.length = w.length) :
    DfsLT u (w ++ [last]) ↔ w = u ∨ List.Lex (· < ·) w u := by
  induction u generalizing w with
  | nil => cases w <;> simp at hlen ⊢; simp [DfsLT]
  | cons a u ih =>
    cases w with
    | nil => simp at hlen
    | cons b w =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.cons_append, DfsLT, ih hlen, List.cons.injEq]
      constructor
      · rintro (hba | ⟨rfl, rfl | hlex⟩)
        · exact Or.inr (List.Lex.rel hba)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (List.Lex.cons hlex)
      · rintro (⟨rfl, rfl⟩ | hlex)
        · exact Or.inr ⟨rfl, Or.inl rfl⟩
        · cases hlex with
          | rel hba => exact Or.inl hba
          | cons hlex' => exact Or.inr ⟨rfl, Or.inr hlex'⟩

theorem dfsEquiv_lt_iff_parent_le_lex {n : ℕ} (t : PlaneTree n) {i j : Fin n}
    (hdepth : (dfsEquiv t j).1.length = (dfsEquiv t i).1.length + 1) :
    i < j ↔ (parentPath (dfsEquiv t j)).1 = (dfsEquiv t i).1 ∨
      List.Lex (· < ·) (parentPath (dfsEquiv t j)).1 (dfsEquiv t i).1 := by
  have hlen : (dfsEquiv t i).1.length = (parentPath (dfsEquiv t j)).1.length := by
    rw [parentPath_val, List.length_dropLast]
    omega
  have hv : (dfsEquiv t j).1 = (parentPath (dfsEquiv t j)).1 ++
      [(dfsEquiv t j).1.getLast (dfsEquiv t j).2.1] :=
    (List.dropLast_append_getLast (dfsEquiv t j).2.1).symm
  have hpw := dfsList_pairwise_dfsLT t.val
  have hlt_dfs : i < j ↔ DfsLT (dfsEquiv t i).1 (dfsEquiv t j).1 := by
    constructor
    · intro hij
      exact (List.pairwise_iff_getElem.mp hpw) i.1 j.1
        (by rw [dfsList_length t.val, t.nodeCount_eq]; exact i.2)
        (by rw [dfsList_length t.val, t.nodeCount_eq]; exact j.2) hij
    · intro hd
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hij
      · exact absurd hd (fun h ↦ dfsLT_asymm h h)
      · exact absurd hd (dfsLT_asymm ((List.pairwise_iff_getElem.mp hpw) j.1 i.1
          (by rw [dfsList_length t.val, t.nodeCount_eq]; exact j.2)
          (by rw [dfsList_length t.val, t.nodeCount_eq]; exact i.2) hji))
  rw [hlt_dfs, hv]
  exact dfsLT_append_singleton_iff hlen

end Traversals

end

end Papers.arxiv_2212_13040
