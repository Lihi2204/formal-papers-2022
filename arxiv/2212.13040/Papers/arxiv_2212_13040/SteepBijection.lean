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

public import PaperLib.Combinatorics.Enumerative.Kupisch
public import Papers.arxiv_2212_13040.PlaneTree

import Mathlib.Data.Fintype.Card

/-!
# Steep Dyck Bijection, Catalan Enumeration of Plane Trees, and DFS Depths

Formalizes the clockwise contour-walk bijection $\Xi_{\mathrm{steep}}$ (`lactosteep`) and its
inverse $\Lambda_{\mathrm{steep}}$ (`steeptolac`) between plane trees `PlaneTree n` and Dyck
words of semilength `n`, together with the resulting Catalan enumeration `card_planeTree` and the
depth/DFS-order correspondence with Dyck area vectors (`depth_dfsEquiv_steeptolac` and
`dfsEquiv_steeptolac_lt_iff`).

## Main declarations

- **Contour walk and inverse**: `toSteepDyck`, `toSteepDyckAux`, `semilength_toSteepDyck`,
  `dyckToOrderedTreeChildren`, `dyckToOrderedTree`, `toSteepDyck_dyckToOrderedTree`,
  `dyckToOrderedTree_toSteepDyck`.
- **Bijection and Catalan count**: `lactosteep`, `steeptolac`, `lactosteep_apply_val`,
  `steeptolac_apply_val`, `lactosteep_symm`, `steeptolac_symm`, `lactosteep_steeptolac`,
  `steeptolac_lactosteep`, `PlaneTree.instFintype`, `card_planeTree`.
- **DFS depth and area-vector correspondence**: `orderedTreeToBinaryTree`,
  `orderedTreeToBinaryTreeAux`, `toSteepDyck_eq_ofTree`, `depth_dfsEquiv_steeptolac`,
  `dfsEquiv_steeptolac_lt_iff`.

## Source correspondence

- `unit-interval-order.tex`:
  - Section 3: `toSteepDyck`, `dyckToOrderedTree`, `lactosteep`,
    `steeptolac`, `card_planeTree`.
  - Section 4 (`\label{prop:latdyck-steep}` proof support): `orderedTreeToBinaryTree`,
    `depth_dfsEquiv_steeptolac`, `dfsEquiv_steeptolac_lt_iff`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2212_13040

public section

open PaperLib
open scoped BinaryTree

/-! ### 1. Clockwise Contour Walk and Inverse Decomposition -/

mutual
  /-- Clockwise (right-to-left) contour walk from `OrderedTree Unit` to `DyckWord`. -/
  def toSteepDyck : OrderedTree Unit → DyckWord
    | .node _ cs => toSteepDyckAux cs 0

  /-- Accumulates reversed child contour walks onto `acc`. -/
  def toSteepDyckAux : List (OrderedTree Unit) → DyckWord → DyckWord
    | [], acc => acc
    | c :: cs, acc => toSteepDyckAux cs ((toSteepDyck c).nest + acc)
end

@[simp]
theorem toSteepDyck_node {l : Unit} (cs : List (OrderedTree Unit)) :
    toSteepDyck (.node l cs) = toSteepDyckAux cs 0 := by
  rw [toSteepDyck]

@[simp]
theorem toSteepDyckAux_nil (acc : DyckWord) : toSteepDyckAux [] acc = acc := by
  rw [toSteepDyckAux]

@[simp]
theorem toSteepDyckAux_cons (c : OrderedTree Unit) (cs : List (OrderedTree Unit))
    (acc : DyckWord) :
    toSteepDyckAux (c :: cs) acc = toSteepDyckAux cs ((toSteepDyck c).nest + acc) := by
  rw [toSteepDyckAux]

private lemma toSteepDyckAux_append (xs ys : List (OrderedTree Unit)) (acc : DyckWord) :
    toSteepDyckAux (xs ++ ys) acc = toSteepDyckAux ys (toSteepDyckAux xs acc) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- The semilength of `toSteepDyck t` plus one equals `t.nodeCount`. -/
theorem semilength_toSteepDyck (t : OrderedTree Unit) :
    (toSteepDyck t).semilength + 1 = t.nodeCount := by
  induction t with
  | node l cs ih =>
    have haux : ∀ rs acc, (∀ c ∈ rs, (toSteepDyck c).semilength + 1 = c.nodeCount) →
        (toSteepDyckAux rs acc).semilength =
          (rs.map OrderedTree.nodeCount).sum + acc.semilength := by
      intro rs
      induction rs with
      | nil => intro acc _; simp
      | cons c rs ihrs =>
        intro acc hrs
        rw [toSteepDyckAux_cons, ihrs _ fun d hd ↦ hrs d (List.mem_cons_of_mem c hd),
          DyckWord.semilength_add, DyckWord.semilength_nest, hrs c List.mem_cons_self]
        simp only [List.map_cons, List.sum_cons]
        omega
    rw [toSteepDyck_node, OrderedTree.nodeCount_node, haux cs 0 ih, DyckWord.semilength_zero,
      Nat.add_zero, Nat.add_comm]

/-- Decomposes a Dyck word into its reversed child list via `insidePart` and `outsidePart`. -/
def dyckToOrderedTreeChildren (d : DyckWord) : List (OrderedTree Unit) :=
  if h : d = 0 then []
  else
    have _ := d.semilength_insidePart_lt h
    have _ := d.semilength_outsidePart_lt h
    .node () (dyckToOrderedTreeChildren d.insidePart).reverse ::
      dyckToOrderedTreeChildren d.outsidePart
termination_by d.semilength

/-- Inverse of `toSteepDyck` via `insidePart` and `outsidePart`. -/
def dyckToOrderedTree (d : DyckWord) : OrderedTree Unit :=
  .node () (dyckToOrderedTreeChildren d).reverse

/-- Definitional expansion of `dyckToOrderedTree`. -/
theorem dyckToOrderedTree_def (d : DyckWord) :
    dyckToOrderedTree d = .node () (dyckToOrderedTreeChildren d).reverse := by
  rw [dyckToOrderedTree]

@[simp]
theorem dyckToOrderedTreeChildren_zero : dyckToOrderedTreeChildren 0 = [] := by
  rw [dyckToOrderedTreeChildren]
  simp

theorem dyckToOrderedTreeChildren_of_ne_zero {d : DyckWord} (h : d ≠ 0) :
    dyckToOrderedTreeChildren d =
      dyckToOrderedTree d.insidePart :: dyckToOrderedTreeChildren d.outsidePart := by
  rw [dyckToOrderedTreeChildren]
  split_ifs with h0
  · exact absurd h0 h
  · rfl

/-- `toSteepDyck` is a left inverse to `dyckToOrderedTree`. -/
theorem toSteepDyck_dyckToOrderedTree (d : DyckWord) :
    toSteepDyck (dyckToOrderedTree d) = d := by
  have haux : ∀ m (w : DyckWord), w.semilength ≤ m →
      toSteepDyckAux (dyckToOrderedTreeChildren w).reverse 0 = w := by
    intro m
    induction m with
    | zero =>
      intro w hw
      have hw0 : w = 0 := by
        rw [← DyckWord.toList_eq_nil, ← List.length_eq_zero_iff,
          ← DyckWord.two_mul_semilength_eq_length]
        omega
      subst hw0
      simp
    | succ m ih =>
      intro w hw
      by_cases h0 : w = 0
      · subst h0
        simp
      have h1 := w.semilength_insidePart_lt h0
      have h2 := w.semilength_outsidePart_lt h0
      rw [dyckToOrderedTreeChildren_of_ne_zero h0, List.reverse_cons, toSteepDyckAux_append,
        toSteepDyckAux_cons, toSteepDyckAux_nil]
      have ih1 : toSteepDyck (dyckToOrderedTree w.insidePart) = w.insidePart := by
        rw [dyckToOrderedTree_def, toSteepDyck_node]
        exact ih w.insidePart (by omega)
      rw [ih1, ih w.outsidePart (by omega), DyckWord.nest_insidePart_add_outsidePart h0]
  rw [dyckToOrderedTree_def, toSteepDyck_node]
  exact haux d.semilength d le_rfl

/-- `dyckToOrderedTree` is a left inverse to `toSteepDyck`. -/
theorem dyckToOrderedTree_toSteepDyck (t : OrderedTree Unit) :
    dyckToOrderedTree (toSteepDyck t) = t := by
  induction t with
  | node l cs ih =>
    have haux : ∀ rs acc, (∀ c ∈ rs, dyckToOrderedTree (toSteepDyck c) = c) →
        dyckToOrderedTreeChildren (toSteepDyckAux rs acc) =
          rs.reverse ++ dyckToOrderedTreeChildren acc := by
      intro rs
      induction rs with
      | nil => intro acc _; simp
      | cons c rs ihrs =>
        intro acc hrs
        have hne : (toSteepDyck c).nest + acc ≠ 0 := fun h0 ↦
          DyckWord.nest_ne_zero (add_eq_zero.mp h0).1
        rw [toSteepDyckAux_cons, ihrs _ fun d hd ↦ hrs d (List.mem_cons_of_mem c hd),
          dyckToOrderedTreeChildren_of_ne_zero hne, DyckWord.insidePart_add DyckWord.nest_ne_zero,
          DyckWord.insidePart_nest, DyckWord.outsidePart_add DyckWord.nest_ne_zero,
          DyckWord.outsidePart_nest, zero_add, hrs c List.mem_cons_self, List.reverse_cons,
          List.append_assoc, List.singleton_append]
    cases l
    rw [dyckToOrderedTree_def, toSteepDyck_node, haux cs 0 ih, dyckToOrderedTreeChildren_zero,
      List.append_nil, List.reverse_reverse]

/-! ### 2. Steep Bijection and Catalan Enumeration -/

/-- Clockwise contour bijection $\Xi_{\mathrm{steep}} : \mathcal{T}_n \simeq \mathcal{D}_n$. -/
def lactosteep (n : ℕ) : PlaneTree n ≃ { d : DyckWord // d.semilength = n } where
  toFun t := ⟨toSteepDyck t.1, by
    have h := semilength_toSteepDyck t.1
    have ht := t.2
    omega⟩
  invFun d := ⟨dyckToOrderedTree d.1, by
    have h := semilength_toSteepDyck (dyckToOrderedTree d.1)
    rw [toSteepDyck_dyckToOrderedTree, d.2] at h
    exact h.symm⟩
  left_inv t := PlaneTree.ext (dyckToOrderedTree_toSteepDyck t.1)
  right_inv d := Subtype.ext (toSteepDyck_dyckToOrderedTree d.1)

/-- Inverse contour bijection $\Lambda_{\mathrm{steep}} : \mathcal{D}_n \simeq \mathcal{T}_n$. -/
def steeptolac (n : ℕ) : { d : DyckWord // d.semilength = n } ≃ PlaneTree n :=
  (lactosteep n).symm

/-- Definitional expansion of `steeptolac`. -/
theorem steeptolac_def (n : ℕ) : steeptolac n = (lactosteep n).symm := by
  rw [steeptolac]

@[simp, grind =]
theorem lactosteep_apply_val (n : ℕ) (t : PlaneTree n) :
    (lactosteep n t).1 = toSteepDyck t.1 := by
  rw [lactosteep]
  rfl

@[simp, grind =]
theorem steeptolac_apply_val (n : ℕ) (d : { d : DyckWord // d.semilength = n }) :
    (steeptolac n d).1 = dyckToOrderedTree d.1 := by
  rw [steeptolac, lactosteep]
  rfl

@[simp]
theorem lactosteep_symm (n : ℕ) : (lactosteep n).symm = steeptolac n := by
  rw [steeptolac]

@[simp]
theorem steeptolac_symm (n : ℕ) : (steeptolac n).symm = lactosteep n := by
  rw [steeptolac, Equiv.symm_symm]

@[simp, grind =]
theorem lactosteep_steeptolac (n : ℕ) (d : { d : DyckWord // d.semilength = n }) :
    lactosteep n (steeptolac n d) = d :=
  (lactosteep n).apply_symm_apply d

@[simp, grind =]
theorem steeptolac_lactosteep (n : ℕ) (t : PlaneTree n) :
    steeptolac n (lactosteep n t) = t :=
  (lactosteep n).symm_apply_apply t

/-- `Fintype` instance on `PlaneTree n`. -/
instance PlaneTree.instFintype (n : ℕ) : Fintype (PlaneTree n) :=
  Fintype.ofEquiv { d : DyckWord // d.semilength = n } (steeptolac n)

/-- There are `catalan n` plane trees with `n` non-root nodes. -/
theorem card_planeTree (n : ℕ) : Fintype.card (PlaneTree n) = catalan n := by
  rw [Fintype.card_congr (lactosteep n), DyckWord.card_dyckWord_semilength_eq_catalan]

/-! ### 3. DFS Depth and Dyck Area Vector Correspondence -/

mutual
  /-- Reversed first-child / next-sibling embedding into `BinaryTree Unit`. -/
  def orderedTreeToBinaryTree : OrderedTree Unit → BinaryTree Unit
    | .node _ cs => orderedTreeToBinaryTreeAux cs .nil

  /-- Accumulates reversed child encodings onto right spine `acc`. -/
  def orderedTreeToBinaryTreeAux :
      List (OrderedTree Unit) → BinaryTree Unit → BinaryTree Unit
    | [], acc => acc
    | c :: cs, acc => orderedTreeToBinaryTreeAux cs ((orderedTreeToBinaryTree c) △ acc)
end

@[simp]
theorem orderedTreeToBinaryTree_node {l : Unit} (cs : List (OrderedTree Unit)) :
    orderedTreeToBinaryTree (.node l cs) = orderedTreeToBinaryTreeAux cs .nil := by
  rw [orderedTreeToBinaryTree]

@[simp]
theorem orderedTreeToBinaryTreeAux_nil (acc : BinaryTree Unit) :
    orderedTreeToBinaryTreeAux [] acc = acc := by
  rw [orderedTreeToBinaryTreeAux]

@[simp]
theorem orderedTreeToBinaryTreeAux_cons (c : OrderedTree Unit) (cs : List (OrderedTree Unit))
    (acc : BinaryTree Unit) :
    orderedTreeToBinaryTreeAux (c :: cs) acc =
      orderedTreeToBinaryTreeAux cs ((orderedTreeToBinaryTree c) △ acc) := by
  rw [orderedTreeToBinaryTreeAux]

/-- `toSteepDyck t` coincides with `DyckWord.ofTree (orderedTreeToBinaryTree t)`. -/
theorem toSteepDyck_eq_ofTree (t : OrderedTree Unit) :
    toSteepDyck t = DyckWord.ofTree (orderedTreeToBinaryTree t) := by
  induction t with
  | node l cs ih =>
    have haux : ∀ rs acc b, acc = DyckWord.ofTree b →
        (∀ c ∈ rs, toSteepDyck c = DyckWord.ofTree (orderedTreeToBinaryTree c)) →
        toSteepDyckAux rs acc = DyckWord.ofTree (orderedTreeToBinaryTreeAux rs b) := by
      intro rs
      induction rs with
      | nil => intro acc b h _; exact h
      | cons c rs ihrs =>
        intro acc b h hrs
        rw [toSteepDyckAux_cons, orderedTreeToBinaryTreeAux_cons]
        exact ihrs _ _ (by rw [h, hrs c List.mem_cons_self, DyckWord.ofTree])
          (fun d hd ↦ hrs d (List.mem_cons_of_mem c hd))
    cases l
    exact haux cs 0 .nil rfl ih

private def binaryTreeAreaList : BinaryTree Unit → List ℕ
  | .nil => []
  | .node _ l r => 0 :: ((binaryTreeAreaList l).map (· + 1) ++ binaryTreeAreaList r)

private lemma binaryTreeAreaList_length (b : BinaryTree Unit) :
    (binaryTreeAreaList b).length = b.numNodes := by
  induction b with
  | nil => rfl
  | node _ l r ihl ihr =>
    simp only [binaryTreeAreaList, List.length_cons, List.length_append, List.length_map, ihl,
      ihr, BinaryTree.numNodes]

private lemma binaryTreeAreaList_getElem (b : BinaryTree Unit) (i : Fin b.numNodes) :
    (binaryTreeAreaList b)[i.1]'(by rw [binaryTreeAreaList_length]; exact i.2) =
      (BinaryTree.toDyckAreaVec b).1 i := by
  induction b with
  | nil => exact Fin.elim0 i
  | node u l r ihl ihr =>
    cases u
    have hnn : l.numNodes + 1 + r.numNodes = (l △ r).numNodes := by
      simp [BinaryTree.numNodes, Nat.add_right_comm]
    let i' : Fin (l.numNodes + 1 + r.numNodes) := i.cast hnn.symm
    rw [show (BinaryTree.toDyckAreaVec (l △ r)).1 i =
        (DyckAreaVec.graft (BinaryTree.toDyckAreaVec l) (BinaryTree.toDyckAreaVec r)).1 i' by
      rw [BinaryTree.toDyckAreaVec_node, DyckAreaVec.val_cast_apply]]
    rcases i with ⟨_ | k, hk⟩
    · rw [show i' = ⟨0, by omega⟩ from Fin.ext rfl, DyckAreaVec.val_graft_zero_fin]
      rfl
    · simp only [binaryTreeAreaList, List.getElem_cons_succ]
      by_cases hle : k < l.numNodes
      · rw [show i' = ⟨k + 1, by omega⟩ from Fin.ext rfl,
          DyckAreaVec.val_graft_left _ _ ⟨k, hle⟩,
          List.getElem_append_left (by simp [binaryTreeAreaList_length, hle]), List.getElem_map,
          ihl ⟨k, hle⟩]
      · have hkge : l.numNodes ≤ k := Nat.not_lt.mp hle
        have hrlt : k - l.numNodes < r.numNodes := by
          simp only [BinaryTree.numNodes] at hk
          omega
        rw [show i' = ⟨l.numNodes + 1 + (k - l.numNodes), by omega⟩ from Fin.ext (by
            change k + 1 = l.numNodes + 1 + (k - l.numNodes)
            omega),
          DyckAreaVec.val_graft_right _ _ ⟨k - l.numNodes, hrlt⟩,
          List.getElem_append_right (by simp [binaryTreeAreaList_length, hkge])]
        simp only [List.length_map, binaryTreeAreaList_length]
        exact ihr ⟨k - l.numNodes, hrlt⟩

private lemma dfsList_map_length_sub_one (t : OrderedTree Unit) :
    (dfsList t).map (fun p ↦ p.length - 1) = binaryTreeAreaList (orderedTreeToBinaryTree t) := by
  induction t with
  | node l cs ih =>
    cases l
    rw [dfsList_node, List.map_flatMap, orderedTreeToBinaryTree_node]
    have haux : ∀ rs b,
        (∀ c ∈ rs, (dfsList c).map (fun p ↦ p.length - 1) =
          binaryTreeAreaList (orderedTreeToBinaryTree c)) →
        binaryTreeAreaList (orderedTreeToBinaryTreeAux rs b) =
          (rs.reverse.flatMap fun c ↦
            0 :: (((dfsList c).map fun p ↦ p.length - 1).map (· + 1))) ++
            binaryTreeAreaList b := by
      intro rs
      induction rs with
      | nil => intro b _; simp
      | cons c rs ihrs =>
        intro b hrs
        rw [orderedTreeToBinaryTreeAux_cons, ihrs _ fun d hd ↦ hrs d (List.mem_cons_of_mem c hd),
          binaryTreeAreaList, ← hrs c List.mem_cons_self, List.reverse_cons, List.flatMap_append,
          List.flatMap_singleton, List.append_assoc, List.cons_append]
    rw [haux cs .nil ih, binaryTreeAreaList, List.append_nil]
    have hcs : ((List.finRange cs.length).reverse.map fun i : Fin cs.length ↦ cs[i.1]) =
        cs.reverse :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp [List.getElem_reverse]
    have hmap_rev : ((List.finRange cs.length).reverse.map fun i : Fin cs.length ↦
        0 :: (((dfsList cs[i.1]).map fun p ↦ p.length - 1).map (· + 1))) =
        cs.reverse.map fun c ↦
          0 :: (((dfsList c).map fun p ↦ p.length - 1).map (· + 1)) := by
      rw [← hcs, List.map_map]
      rfl
    have hblock : ((List.finRange cs.length).reverse.map fun i : Fin cs.length ↦
        ([i.1] :: ((dfsList cs[i.1]).map (i.1 :: ·))).map (fun p ↦ p.length - 1)) =
        (List.finRange cs.length).reverse.map fun i : Fin cs.length ↦
          0 :: (((dfsList cs[i.1]).map fun p ↦ p.length - 1).map (· + 1)) := by
      refine List.map_congr_left fun i _ ↦ ?_
      simp only [List.map_cons, List.map_map, Function.comp_def, List.length_cons,
        Nat.add_sub_cancel]
      congr 1
      refine List.map_congr_left fun p hp ↦ ?_
      have hpos : 1 ≤ p.length := List.length_pos_iff.mpr (mem_dfsList_iff.mp hp).1
      omega
    change ((List.finRange cs.length).reverse.map _).flatten = (cs.reverse.map _).flatten
    rw [hblock, hmap_rev]

/-- Depth of the `i`-th node in clockwise DFS pre-order of `steeptolac n d` equals `a_i + 1`. -/
theorem depth_dfsEquiv_steeptolac (n : ℕ) (d : { d : DyckWord // d.semilength = n }) (i : Fin n) :
    (dfsEquiv (steeptolac n d) i).1.length = (DyckWord.equivDyckAreaVec n d).1 i + 1 := by
  have hst : toSteepDyck (steeptolac n d).1 = d.1 := by
    rw [← lactosteep_apply_val, lactosteep_steeptolac]
  have hbt : orderedTreeToBinaryTree (steeptolac n d).1 = d.1.toTree := by
    apply DyckWord.equivTree.symm.injective
    change DyckWord.ofTree (orderedTreeToBinaryTree (steeptolac n d).1) = DyckWord.ofTree d.1.toTree
    rw [← toSteepDyck_eq_ofTree (steeptolac n d).1, hst, DyckWord.ofTree_toTree]
  have hlen_dfs : (dfsList (steeptolac n d).1).length = n := by
    rw [dfsList_length (steeptolac n d).1, (steeptolac n d).2, Nat.add_sub_cancel]
  have hlen_area : (binaryTreeAreaList d.1.toTree).length = n := by
    rw [binaryTreeAreaList_length, DyckWord.numNodes_toTree, d.2]
  have heq : ((dfsList (steeptolac n d).1).map (fun p ↦ p.length - 1))[i.1]'(by
      rw [List.length_map, hlen_dfs]; exact i.2) =
      (binaryTreeAreaList d.1.toTree)[i.1]'(by rw [hlen_area]; exact i.2) := by
    have hm := dfsList_map_length_sub_one (steeptolac n d).1
    rw [hbt] at hm
    simp only [hm]
  rw [List.getElem_map] at heq
  have harea : (DyckWord.equivDyckAreaVec n d).1 i = (BinaryTree.toDyckAreaVec d.1.toTree).1
      ⟨i.1, by rw [DyckWord.numNodes_toTree, d.2]; exact i.2⟩ := by
    rw [DyckWord.equivDyckAreaVec_apply, BinaryTree.treesEquivDyckAreaVec_apply,
      DyckAreaVec.val_cast_apply]
    rfl
  rw [harea, ← binaryTreeAreaList_getElem d.1.toTree
      ⟨i.1, by rw [DyckWord.numNodes_toTree, d.2]; exact i.2⟩, ← heq, dfsEquiv_apply_val]
  have hpos : 1 ≤ (dfsEquiv (steeptolac n d) i).1.length :=
    List.length_pos_iff.mpr (dfsEquiv (steeptolac n d) i).2.1
  rw [dfsEquiv_apply_val] at hpos
  omega

/-- Specialization of `dfsEquiv_lt_iff_parent_le_lex` to `steeptolac n d`. -/
theorem dfsEquiv_steeptolac_lt_iff (n : ℕ) (d : { d : DyckWord // d.semilength = n })
    {i j : Fin n} (hdepth : (dfsEquiv (steeptolac n d) j).1.length =
      (dfsEquiv (steeptolac n d) i).1.length + 1) :
    i < j ↔ (parentPath (dfsEquiv (steeptolac n d) j)).1 =
      (dfsEquiv (steeptolac n d) i).1 ∨
      List.Lex (· < ·) (parentPath (dfsEquiv (steeptolac n d) j)).1
        (dfsEquiv (steeptolac n d) i).1 :=
  dfsEquiv_lt_iff_parent_le_lex (steeptolac n d) hdepth

end

end Papers.arxiv_2212_13040
