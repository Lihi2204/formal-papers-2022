module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.XSLPMachineCore

/-!
# Dyck-Encoded `OrderedTree` Navigation Primitives & Structural Correspondence

This module provides computable tree-navigation primitives on balanced-parentheses
(`encOrderedTree`) bitstrings `w : List Bool` (`true` = open node, `false` = close node), indexing
each tree node by its opening-parenthesis position `p ∈ [0, w.length)`:

* `dyckIsNode`, `dyckIsLeaf`, `dyckMatchClose`, `dyckParent`, `dyckDegree`, `dyckChildIdx`,
  `dyckIsProperAnc`: computable tree queries on `w = encOrderedTree T`.
* Exact structural correspondence lemmas with `OrderedTree` (child offsets, matching closing
  positions, parent links, degrees, child indices, proper-ancestor characterization, and root
  reachability in `< T.depth` steps).

Logarithmic-space `ComputableInSpace` certificates for all seven queries live in
`XSLPMachineDyckSpace.lean`.
-/

namespace Papers.arxiv_2208_12543

public section

/-! ### Dyck tree navigation primitives -/

/-- `p` is the opening-parenthesis position of a node in `w`. -/
@[expose] def dyckIsNode (w : List Bool) (p : ℕ) : Bool :=
  w[p]? == some true

theorem dyckIsNode_eq (w : List Bool) (p : ℕ) :
    dyckIsNode w p = (w[p]? == some true) := rfl

/-- `p` is the opening-parenthesis position of a leaf in `w` (`true` followed by `false`). -/
@[expose] def dyckIsLeaf (w : List Bool) (p : ℕ) : Bool :=
  (w[p]? == some true) && (w[p + 1]? == some false)

theorem dyckIsLeaf_eq (w : List Bool) (p : ℕ) :
    dyckIsLeaf w p = ((w[p]? == some true) && (w[p + 1]? == some false)) := rfl

/-- Forward Dyck scan from `(j, d)` with fuel `fuel`: returns the index `j'` right after `d` hits
`0` (or `j` when `fuel = 0` or `j ≥ w.length`). -/
@[expose] def dyckMatchCloseAux (w : List Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, j, _ => j
  | fuel + 1, j, d =>
    if d = 0 ∨ w.length ≤ j then j
    else
      let d' := if w[j]? == some true then d + 1 else d - 1
      dyckMatchCloseAux w fuel (j + 1) d'

theorem dyckMatchCloseAux_zero (w : List Bool) (j d : ℕ) :
    dyckMatchCloseAux w 0 j d = j := rfl

theorem dyckMatchCloseAux_succ (w : List Bool) (fuel j d : ℕ) :
    dyckMatchCloseAux w (fuel + 1) j d = (
      if d = 0 ∨ w.length ≤ j then j
      else
        let d' := if w[j]? == some true then d + 1 else d - 1
        dyckMatchCloseAux w fuel (j + 1) d'
    ) := rfl

/-- Closing-parenthesis position matching opening position `p` in `w`. -/
@[expose] def dyckMatchClose (w : List Bool) (p : ℕ) : ℕ :=
  dyckMatchCloseAux w w.length (p + 1) 1 - 1

theorem dyckMatchClose_eq (w : List Bool) (p : ℕ) :
    dyckMatchClose w p = (dyckMatchCloseAux w w.length (p + 1) 1 - 1) := rfl

/-- Backward Dyck scan from `(j, d)` finding the enclosing opening parenthesis of `p`. -/
@[expose] def dyckParentAux (w : List Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, d =>
    if w[j]? == some true then
      if d = 0 then j else dyckParentAux w j (d - 1)
    else dyckParentAux w j (d + 1)

theorem dyckParentAux_zero (w : List Bool) (d : ℕ) : dyckParentAux w 0 d = 0 := rfl

theorem dyckParentAux_succ (w : List Bool) (j d : ℕ) :
    dyckParentAux w (j + 1) d = (
      if w[j]? == some true then
        if d = 0 then j else dyckParentAux w j (d - 1)
      else dyckParentAux w j (d + 1)
    ) := rfl

/-- Opening-parenthesis position of the parent of node `p` in `w` (`0` for the root `p = 0`). -/
@[expose] def dyckParent (w : List Bool) (p : ℕ) : ℕ :=
  if p = 0 then 0 else dyckParentAux w p 0

theorem dyckParent_eq (w : List Bool) (p : ℕ) :
    dyckParent w p = (if p = 0 then 0 else dyckParentAux w p 0) := rfl

/-- Forward scan inside `[u + 1, lim)` counting direct children (depth-`1` opens) before closing
`u` or reaching `lim`. -/
@[expose] def dyckCountChildrenAux (w : List Bool) (lim : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, cnt => cnt
  | fuel + 1, j, d, cnt =>
    if d = 0 ∨ lim ≤ j ∨ w.length ≤ j then cnt
    else if w[j]? == some true then
      dyckCountChildrenAux w lim fuel (j + 1) (d + 1) (if d = 1 then cnt + 1 else cnt)
    else
      dyckCountChildrenAux w lim fuel (j + 1) (d - 1) cnt

theorem dyckCountChildrenAux_zero (w : List Bool) (lim j d cnt : ℕ) :
    dyckCountChildrenAux w lim 0 j d cnt = cnt := rfl

theorem dyckCountChildrenAux_succ (w : List Bool) (lim fuel j d cnt : ℕ) :
    dyckCountChildrenAux w lim (fuel + 1) j d cnt = (
      if d = 0 ∨ lim ≤ j ∨ w.length ≤ j then cnt
      else if w[j]? == some true then
        dyckCountChildrenAux w lim fuel (j + 1) (d + 1) (if d = 1 then cnt + 1 else cnt)
      else
        dyckCountChildrenAux w lim fuel (j + 1) (d - 1) cnt
    ) := rfl

/-- Number of direct children of node `u` in `w`. -/
@[expose] def dyckDegree (w : List Bool) (u : ℕ) : ℕ :=
  dyckCountChildrenAux w w.length w.length (u + 1) 1 0

/-- Zero-based child index of non-root node `v` among the children of `dyckParent w v`. -/
@[expose] def dyckChildIdx (w : List Bool) (v : ℕ) : ℕ :=
  let u := dyckParent w v
  dyckCountChildrenAux w v w.length (u + 1) 1 0

/-- Proper ancestor predicate on opening-parenthesis positions in `w`. -/
@[expose] def dyckIsProperAnc (w : List Bool) (u v : ℕ) : Bool :=
  decide (u < v ∧ v < dyckMatchClose w u)

theorem dyckIsProperAnc_eq (w : List Bool) (u v : ℕ) :
    dyckIsProperAnc w u v = (decide (u < v ∧ v < dyckMatchClose w u)) := rfl

end

/-! ### Exact structural correspondence with `OrderedTree` -/

private theorem encOrderedTreeAux_ne_nil (T : OrderedTree) : encOrderedTreeAux T ≠ [] := by
  cases T with | node cs => simp [encOrderedTreeAux_node]

private theorem two_le_length_encOrderedTreeAux (T : OrderedTree) :
    2 ≤ (encOrderedTreeAux T).length := by
  cases T with | node cs => simp [encOrderedTreeAux_node]

private theorem encOrderedTreeAux_getElem_zero (T : OrderedTree) :
    (encOrderedTreeAux T)[0]? = some true := by
  cases T with | node cs => simp [encOrderedTreeAux_node]

private theorem encOrderedTreeAux_getElem_last (T : OrderedTree) :
    (encOrderedTreeAux T)[(encOrderedTreeAux T).length - 1]? = some false := by
  cases T with
  | node cs =>
    simp only [encOrderedTreeAux_node, List.length_cons, List.length_append, List.length_nil]
    have h1 : (cs.flatMap encOrderedTreeAux).length + 1 + 1 - 1 =
        (cs.flatMap encOrderedTreeAux).length + 1 := by omega
    rw [h1, List.getElem?_cons_succ, List.getElem?_append_right le_rfl]
    simp

private theorem encOrderedTreeAux_node_split (pre suf : List Bool) (cs : List OrderedTree) :
    pre ++ encOrderedTreeAux (.node cs) ++ suf =
      (pre ++ [true]) ++ cs.flatMap encOrderedTreeAux ++ (false :: suf) := by
  simp only [encOrderedTreeAux_node, List.append_assoc, List.cons_append, List.nil_append]

private theorem encOrderedTreeAux_node_length (cs : List OrderedTree) :
    (encOrderedTreeAux (.node cs)).length = 1 + (cs.flatMap encOrderedTreeAux).length + 1 := by
  simp only [encOrderedTreeAux_node, List.length_cons, List.length_append, List.length_nil]
  omega

private theorem encOrderedTreeAux_node_split_at (pre suf : List Bool) (cs : List OrderedTree)
    (i : ℕ) :
    pre ++ encOrderedTreeAux (.node cs) ++ suf =
      (pre ++ [true]) ++ (cs.take i).flatMap encOrderedTreeAux ++
        ((cs.drop i).flatMap encOrderedTreeAux ++ (false :: suf)) := by
  rw [encOrderedTreeAux_node_split]
  conv_lhs => rw [← List.take_append_drop i cs]
  simp only [List.flatMap_append, List.append_assoc]

private theorem encOrderedTreeAux_node_split_child (pre suf : List Bool) (cs : List OrderedTree)
    (i : ℕ) (hi : i < cs.length) :
    pre ++ encOrderedTreeAux (.node cs) ++ suf =
      (pre ++ [true] ++ (cs.take i).flatMap encOrderedTreeAux) ++
        encOrderedTreeAux cs[i] ++
        ((cs.drop (i + 1)).flatMap encOrderedTreeAux ++ (false :: suf)) := by
  rw [encOrderedTreeAux_node_split_at pre suf cs i, List.drop_eq_getElem_cons hi]
  simp only [List.flatMap_cons, List.append_assoc]

private theorem dyck_find_child (p : ℕ) :
    ∀ (l : List OrderedTree) (off : ℕ),
      off ≤ p → p < off + (l.flatMap encOrderedTreeAux).length →
      ∃ (i : ℕ) (hi : i < l.length),
        off + ((l.take i).flatMap encOrderedTreeAux).length ≤ p ∧
        p < off + ((l.take i).flatMap encOrderedTreeAux).length +
          (encOrderedTreeAux l[i]).length := by
  intro l
  induction l with
  | nil => intro off h1 h2; simp at h2; omega
  | cons a as ih =>
    intro off h1 h2
    simp only [List.flatMap_cons, List.length_append] at h2
    by_cases hin : p < off + (encOrderedTreeAux a).length
    · exact ⟨0, Nat.succ_pos _, by simpa using h1, by simpa using hin⟩
    · obtain ⟨j, hj, hlo, hhi⟩ := ih (off + (encOrderedTreeAux a).length) (by omega) (by omega)
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_, ?_⟩
      · simpa [List.take_succ_cons, List.flatMap_cons, List.length_append, Nat.add_assoc] using hlo
      · simpa [List.take_succ_cons, List.flatMap_cons, List.length_append, Nat.add_assoc] using hhi

private theorem dyck_close_bit_eq {w pre suf : List Bool} {cs : List OrderedTree}
    (hw_eq : w = ((pre ++ [true]) ++ cs.flatMap encOrderedTreeAux) ++ (false :: suf)) :
    w[pre.length + 1 + (cs.flatMap encOrderedTreeAux).length]? = some false := by
  rw [hw_eq]
  have hlen1 : ((pre ++ [true]) ++ cs.flatMap encOrderedTreeAux).length =
      pre.length + 1 + (cs.flatMap encOrderedTreeAux).length := by
    simp only [List.length_append, List.length_singleton]
  rw [List.getElem?_append_right (by omega),
    show pre.length + 1 + (cs.flatMap encOrderedTreeAux).length -
      ((pre ++ [true]) ++ cs.flatMap encOrderedTreeAux).length = 0 by omega]
  rfl

/-- Scanning across a complete encoded tree `encOrderedTreeAux T` at depth `d ≥ 1` returns to the
exact same depth `d` at position `off + (encOrderedTreeAux T).length`. -/
private theorem dyckMatchCloseAux_tree (pre suf : List Bool) (T : OrderedTree) :
    ∀ (d fuel : ℕ), 1 ≤ d → (encOrderedTreeAux T).length ≤ fuel →
      dyckMatchCloseAux (pre ++ encOrderedTreeAux T ++ suf) fuel pre.length d =
        dyckMatchCloseAux (pre ++ encOrderedTreeAux T ++ suf)
          (fuel - (encOrderedTreeAux T).length) (pre.length + (encOrderedTreeAux T).length) d := by
  match T with
  | .node cs =>
    have hcs : ∀ c ∈ cs, ∀ (p s : List Bool) (d fuel : ℕ), 1 ≤ d →
        (encOrderedTreeAux c).length ≤ fuel →
        dyckMatchCloseAux (p ++ encOrderedTreeAux c ++ s) fuel p.length d =
          dyckMatchCloseAux (p ++ encOrderedTreeAux c ++ s)
            (fuel - (encOrderedTreeAux c).length) (p.length + (encOrderedTreeAux c).length) d := by
      intro c hc p s d fuel hd hf
      have hdepth : c.depth < (OrderedTree.node cs).depth := OrderedTree.depth_lt_of_mem_children hc
      exact dyckMatchCloseAux_tree p s c d fuel hd hf
    have hflat : ∀ (l : List OrderedTree),
        (∀ c ∈ l, ∀ (p s : List Bool) (d fuel : ℕ), 1 ≤ d →
          (encOrderedTreeAux c).length ≤ fuel →
          dyckMatchCloseAux (p ++ encOrderedTreeAux c ++ s) fuel p.length d =
            dyckMatchCloseAux (p ++ encOrderedTreeAux c ++ s)
              (fuel - (encOrderedTreeAux c).length)
              (p.length + (encOrderedTreeAux c).length) d) →
        ∀ (p s : List Bool) (d fuel : ℕ), 1 ≤ d → (l.flatMap encOrderedTreeAux).length ≤ fuel →
          dyckMatchCloseAux (p ++ l.flatMap encOrderedTreeAux ++ s) fuel p.length d =
            dyckMatchCloseAux (p ++ l.flatMap encOrderedTreeAux ++ s)
              (fuel - (l.flatMap encOrderedTreeAux).length)
              (p.length + (l.flatMap encOrderedTreeAux).length) d := by
      intro l hl
      induction l with
      | nil => intro p s d fuel _ _; simp
      | cons a as ih =>
        intro p s d fuel hd hf
        simp only [List.flatMap_cons, List.length_append] at hf ⊢
        have ha := hl a List.mem_cons_self p (as.flatMap encOrderedTreeAux ++ s) d fuel hd
          (by omega)
        have hrew : p ++ (encOrderedTreeAux a ++ as.flatMap encOrderedTreeAux) ++ s =
            p ++ encOrderedTreeAux a ++ (as.flatMap encOrderedTreeAux ++ s) := by
          simp [List.append_assoc]
        rw [hrew, ha]
        have has := ih (fun c hc => hl c (List.mem_cons_of_mem _ hc))
          (p ++ encOrderedTreeAux a) s d (fuel - (encOrderedTreeAux a).length) hd (by omega)
        have hrew2 : p ++ encOrderedTreeAux a ++ (as.flatMap encOrderedTreeAux ++ s) =
            (p ++ encOrderedTreeAux a) ++ as.flatMap encOrderedTreeAux ++ s := by
          simp [List.append_assoc]
        rw [hrew2, ← List.length_append, has]
        simp only [List.length_append, Nat.sub_sub, Nat.add_assoc]
    intro d fuel hd hf
    set w := pre ++ encOrderedTreeAux (.node cs) ++ suf
    have hlen := encOrderedTreeAux_node_length cs
    obtain ⟨f1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, by omega⟩
    have hlt0 : pre.length < w.length := by
      dsimp only [w]; simp only [List.length_append]; omega
    have hw0 : w[pre.length]? = some true := by
      dsimp only [w]
      rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_append_left (by have := two_le_length_encOrderedTreeAux (.node cs); omega)]
      exact encOrderedTreeAux_getElem_zero (.node cs)
    have hstep0 : dyckMatchCloseAux w (f1 + 1) pre.length d =
        dyckMatchCloseAux w f1 (pre.length + 1) (d + 1) := by
      simp [dyckMatchCloseAux, show ¬ (d = 0 ∨ w.length ≤ pre.length) by omega, hw0]
    rw [hstep0]
    have hw_eq := encOrderedTreeAux_node_split pre suf cs
    change w = _ at hw_eq
    have hmid := hflat cs hcs (pre ++ [true]) (false :: suf) (d + 1) f1 (by omega) (by omega)
    rw [← hw_eq] at hmid
    simp only [List.length_append, List.length_singleton] at hmid
    rw [hmid]
    set f2 := f1 - (cs.flatMap encOrderedTreeAux).length
    obtain ⟨f3, hf2⟩ : ∃ f3, f2 = f3 + 1 := ⟨f2 - 1, by omega⟩
    rw [hf2]
    set posClose := pre.length + 1 + (cs.flatMap encOrderedTreeAux).length
    have hltC : posClose < w.length := by
      dsimp only [w, posClose]; simp only [List.length_append]; omega
    have hwC : w[posClose]? = some false := dyck_close_bit_eq hw_eq
    have hstepC : dyckMatchCloseAux w (f3 + 1) posClose (d + 1) =
        dyckMatchCloseAux w f3 (posClose + 1) d := by
      simp [dyckMatchCloseAux, show ¬ w.length ≤ posClose by omega, hwC]
    rw [hstepC]
    congr 1 <;> omega
termination_by T.depth

/-- Backward scan across `encOrderedTreeAux T` at depth `d ≥ 0` preserves depth `d` and lands at
`pre.length`. -/
private theorem dyckParentAux_tree (pre suf : List Bool) (T : OrderedTree) :
    ∀ d : ℕ, dyckParentAux (pre ++ encOrderedTreeAux T ++ suf)
        (pre.length + (encOrderedTreeAux T).length) d =
      dyckParentAux (pre ++ encOrderedTreeAux T ++ suf) pre.length d := by
  match T with
  | .node cs =>
    have hcs : ∀ c ∈ cs, ∀ (p s : List Bool) (d : ℕ),
        dyckParentAux (p ++ encOrderedTreeAux c ++ s) (p.length + (encOrderedTreeAux c).length) d =
          dyckParentAux (p ++ encOrderedTreeAux c ++ s) p.length d := by
      intro c hc p s d
      have hdepth : c.depth < (OrderedTree.node cs).depth := OrderedTree.depth_lt_of_mem_children hc
      exact dyckParentAux_tree p s c d
    have hflat : ∀ (l : List OrderedTree),
        (∀ c ∈ l, ∀ (p s : List Bool) (d : ℕ),
          dyckParentAux (p ++ encOrderedTreeAux c ++ s)
            (p.length + (encOrderedTreeAux c).length) d =
          dyckParentAux (p ++ encOrderedTreeAux c ++ s) p.length d) →
        ∀ (p s : List Bool) (d : ℕ),
          dyckParentAux (p ++ l.flatMap encOrderedTreeAux ++ s)
            (p.length + (l.flatMap encOrderedTreeAux).length) d =
          dyckParentAux (p ++ l.flatMap encOrderedTreeAux ++ s) p.length d := by
      intro l hl
      induction l with
      | nil => intro p s d; simp
      | cons a as ih =>
        intro p s d
        simp only [List.flatMap_cons, List.length_append]
        have hrew : p ++ (encOrderedTreeAux a ++ as.flatMap encOrderedTreeAux) ++ s =
            (p ++ encOrderedTreeAux a) ++ as.flatMap encOrderedTreeAux ++ s := by
          simp [List.append_assoc]
        rw [hrew, ← Nat.add_assoc, ← List.length_append]
        rw [ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)) (p ++ encOrderedTreeAux a) s d]
        rw [List.length_append]
        have hrew2 : (p ++ encOrderedTreeAux a) ++ as.flatMap encOrderedTreeAux ++ s =
            p ++ encOrderedTreeAux a ++ (as.flatMap encOrderedTreeAux ++ s) := by
          simp [List.append_assoc]
        rw [hrew2]
        exact hl a List.mem_cons_self p (as.flatMap encOrderedTreeAux ++ s) d
    intro d
    set w := pre ++ encOrderedTreeAux (.node cs) ++ suf
    have hw_eq := encOrderedTreeAux_node_split pre suf cs
    change w = _ at hw_eq
    have hlen : pre.length + (encOrderedTreeAux (.node cs)).length =
        (pre.length + 1 + (cs.flatMap encOrderedTreeAux).length) + 1 := by
      have := encOrderedTreeAux_node_length cs; omega
    rw [hlen]
    set posClose := pre.length + 1 + (cs.flatMap encOrderedTreeAux).length
    have hwC : w[posClose]? = some false := dyck_close_bit_eq hw_eq
    have hstepC : dyckParentAux w (posClose + 1) d = dyckParentAux w posClose (d + 1) := by
      simp [dyckParentAux, hwC]
    rw [hstepC]
    have hmid := hflat cs hcs (pre ++ [true]) (false :: suf) (d + 1)
    rw [← hw_eq] at hmid
    simp only [List.length_append, List.length_singleton] at hmid
    rw [hmid]
    have hw0 : w[pre.length]? = some true := by
      rw [hw_eq, List.append_assoc, List.append_assoc, List.getElem?_append_right le_rfl,
        Nat.sub_self]
      rfl
    simp [dyckParentAux, hw0]
termination_by T.depth

/-- Forward child-counting scan across `encOrderedTreeAux T` at depth `d ≥ 1` within `lim`. -/
private theorem dyckCountChildrenAux_tree (pre suf : List Bool) (T : OrderedTree) :
    ∀ (lim d cnt fuel : ℕ), 1 ≤ d → pre.length + (encOrderedTreeAux T).length ≤ lim →
      (encOrderedTreeAux T).length ≤ fuel →
      dyckCountChildrenAux (pre ++ encOrderedTreeAux T ++ suf) lim fuel pre.length d cnt =
        dyckCountChildrenAux (pre ++ encOrderedTreeAux T ++ suf) lim
          (fuel - (encOrderedTreeAux T).length) (pre.length + (encOrderedTreeAux T).length) d
          (if d = 1 then cnt + 1 else cnt) := by
  match T with
  | .node cs =>
    have hcs : ∀ c ∈ cs, ∀ (p s : List Bool) (lim d cnt fuel : ℕ), 1 ≤ d →
        p.length + (encOrderedTreeAux c).length ≤ lim → (encOrderedTreeAux c).length ≤ fuel →
        dyckCountChildrenAux (p ++ encOrderedTreeAux c ++ s) lim fuel p.length d cnt =
          dyckCountChildrenAux (p ++ encOrderedTreeAux c ++ s) lim
            (fuel - (encOrderedTreeAux c).length) (p.length + (encOrderedTreeAux c).length) d
            (if d = 1 then cnt + 1 else cnt) := by
      intro c hc p s lim d cnt fuel hd hlim hf
      have hdepth : c.depth < (OrderedTree.node cs).depth := OrderedTree.depth_lt_of_mem_children hc
      exact dyckCountChildrenAux_tree p s c lim d cnt fuel hd hlim hf
    have hflat : ∀ (l : List OrderedTree),
        (∀ c ∈ l, ∀ (p s : List Bool) (lim d cnt fuel : ℕ), 1 ≤ d →
          p.length + (encOrderedTreeAux c).length ≤ lim → (encOrderedTreeAux c).length ≤ fuel →
          dyckCountChildrenAux (p ++ encOrderedTreeAux c ++ s) lim fuel p.length d cnt =
            dyckCountChildrenAux (p ++ encOrderedTreeAux c ++ s) lim
              (fuel - (encOrderedTreeAux c).length) (p.length + (encOrderedTreeAux c).length) d
              (if d = 1 then cnt + 1 else cnt)) →
        ∀ (p s : List Bool) (lim d cnt fuel : ℕ), 1 ≤ d →
          p.length + (l.flatMap encOrderedTreeAux).length ≤ lim →
          (l.flatMap encOrderedTreeAux).length ≤ fuel →
          dyckCountChildrenAux (p ++ l.flatMap encOrderedTreeAux ++ s) lim fuel p.length d cnt =
            dyckCountChildrenAux (p ++ l.flatMap encOrderedTreeAux ++ s) lim
              (fuel - (l.flatMap encOrderedTreeAux).length)
              (p.length + (l.flatMap encOrderedTreeAux).length) d
              (if d = 1 then cnt + l.length else cnt) := by
      intro l hl
      induction l with
      | nil => intro p s lim d cnt fuel _ _ _; simp
      | cons a as ih =>
        intro p s lim d cnt fuel hd hlim hf
        simp only [List.flatMap_cons, List.length_append, List.length_cons] at hlim hf ⊢
        have ha := hl a List.mem_cons_self p (as.flatMap encOrderedTreeAux ++ s) lim d cnt fuel
          hd (by omega) (by omega)
        have hrew : p ++ (encOrderedTreeAux a ++ as.flatMap encOrderedTreeAux) ++ s =
            p ++ encOrderedTreeAux a ++ (as.flatMap encOrderedTreeAux ++ s) := by
          simp [List.append_assoc]
        rw [hrew, ha]
        have has := ih (fun c hc => hl c (List.mem_cons_of_mem _ hc))
          (p ++ encOrderedTreeAux a) s lim d (if d = 1 then cnt + 1 else cnt)
          (fuel - (encOrderedTreeAux a).length) hd
          (by simp only [List.length_append]; omega) (by omega)
        have hrew2 : p ++ encOrderedTreeAux a ++ (as.flatMap encOrderedTreeAux ++ s) =
            (p ++ encOrderedTreeAux a) ++ as.flatMap encOrderedTreeAux ++ s := by
          simp [List.append_assoc]
        rw [hrew2, ← List.length_append, has]
        simp only [List.length_append, Nat.sub_sub, Nat.add_assoc]
        split_ifs
        · congr 1; omega
        · rfl
    intro lim d cnt fuel hd hlim hf
    set w := pre ++ encOrderedTreeAux (.node cs) ++ suf
    have hlen := encOrderedTreeAux_node_length cs
    obtain ⟨f1, rfl⟩ : ∃ f1, fuel = f1 + 1 := ⟨fuel - 1, by omega⟩
    have hw_eq := encOrderedTreeAux_node_split pre suf cs
    change w = _ at hw_eq
    have hlt0 : pre.length < w.length := by
      dsimp only [w]; simp only [List.length_append]; omega
    have hw0 : w[pre.length]? = some true := by
      rw [hw_eq, List.append_assoc, List.append_assoc, List.getElem?_append_right le_rfl,
        Nat.sub_self]
      rfl
    have hstep0 : dyckCountChildrenAux w lim (f1 + 1) pre.length d cnt =
        dyckCountChildrenAux w lim f1 (pre.length + 1) (d + 1)
          (if d = 1 then cnt + 1 else cnt) := by
      simp [dyckCountChildrenAux,
        show ¬ (d = 0 ∨ lim ≤ pre.length ∨ w.length ≤ pre.length) by omega, hw0]
    rw [hstep0]
    have hmid := hflat cs hcs (pre ++ [true]) (false :: suf) lim (d + 1)
      (if d = 1 then cnt + 1 else cnt) f1 (by omega)
      (by simp only [List.length_append, List.length_singleton]; omega) (by omega)
    rw [← hw_eq] at hmid
    simp only [List.length_append, List.length_singleton, show d + 1 ≠ 1 by omega, ↓reduceIte]
      at hmid
    rw [hmid]
    set f2 := f1 - (cs.flatMap encOrderedTreeAux).length
    obtain ⟨f3, hf2⟩ : ∃ f3, f2 = f3 + 1 := ⟨f2 - 1, by omega⟩
    rw [hf2]
    set posClose := pre.length + 1 + (cs.flatMap encOrderedTreeAux).length
    have hltC : posClose < w.length := by
      dsimp only [w, posClose]; simp only [List.length_append]; omega
    have hwC : w[posClose]? = some false := dyck_close_bit_eq hw_eq
    have hstepC : dyckCountChildrenAux w lim (f3 + 1) posClose (d + 1)
          (if d = 1 then cnt + 1 else cnt) =
        dyckCountChildrenAux w lim f3 (posClose + 1) d (if d = 1 then cnt + 1 else cnt) := by
      simp [dyckCountChildrenAux, show ¬ lim ≤ posClose by omega,
        show ¬ w.length ≤ posClose by omega, hwC]
    rw [hstepC]
    congr 1 <;> omega
termination_by T.depth

public section

/-- Matching close position for any subtree `T` embedded at offset `pre.length`. -/
theorem dyckMatchClose_subtree (pre suf : List Bool) (T : OrderedTree) :
    dyckMatchClose (pre ++ encOrderedTreeAux T ++ suf) pre.length =
      pre.length + (encOrderedTreeAux T).length - 1 := by
  cases T with
  | node cs =>
    set w := pre ++ encOrderedTreeAux (.node cs) ++ suf
    have hw_eq := encOrderedTreeAux_node_split pre suf cs
    change w = _ at hw_eq
    have hlen_node := encOrderedTreeAux_node_length cs
    have hflat : ∀ (l : List OrderedTree) (p s : List Bool) (fuel : ℕ),
        (l.flatMap encOrderedTreeAux).length ≤ fuel →
        dyckMatchCloseAux (p ++ l.flatMap encOrderedTreeAux ++ s) fuel p.length 1 =
          dyckMatchCloseAux (p ++ l.flatMap encOrderedTreeAux ++ s)
            (fuel - (l.flatMap encOrderedTreeAux).length)
            (p.length + (l.flatMap encOrderedTreeAux).length) 1 := by
      intro l
      induction l with
      | nil => intro p s fuel _; simp
      | cons a as ih =>
        intro p s fuel hf
        simp only [List.flatMap_cons, List.length_append] at hf ⊢
        have hrew : p ++ (encOrderedTreeAux a ++ as.flatMap encOrderedTreeAux) ++ s =
            p ++ encOrderedTreeAux a ++ (as.flatMap encOrderedTreeAux ++ s) := by
          simp [List.append_assoc]
        rw [hrew, dyckMatchCloseAux_tree p (as.flatMap encOrderedTreeAux ++ s) a 1 fuel le_rfl
          (by omega)]
        have hrew2 : p ++ encOrderedTreeAux a ++ (as.flatMap encOrderedTreeAux ++ s) =
            (p ++ encOrderedTreeAux a) ++ as.flatMap encOrderedTreeAux ++ s := by
          simp [List.append_assoc]
        rw [hrew2, ← List.length_append, ih (p ++ encOrderedTreeAux a) s _ (by omega)]
        simp only [List.length_append, Nat.sub_sub, Nat.add_assoc]
    unfold dyckMatchClose
    have hw_len : w.length = pre.length + (encOrderedTreeAux (.node cs)).length + suf.length := by
      simp only [w, List.length_append]
    have hmid := hflat cs (pre ++ [true]) (false :: suf) w.length (by omega)
    rw [← hw_eq] at hmid
    simp only [List.length_append, List.length_singleton] at hmid
    rw [hmid]
    set f2 := w.length - (cs.flatMap encOrderedTreeAux).length
    obtain ⟨f3, hf2⟩ : ∃ f3, f2 = f3 + 1 := ⟨f2 - 1, by omega⟩
    rw [hf2]
    set posClose := pre.length + 1 + (cs.flatMap encOrderedTreeAux).length
    have hltC : posClose < w.length := by dsimp only [posClose]; omega
    have hwC : w[posClose]? = some false := dyck_close_bit_eq hw_eq
    have hstepC : dyckMatchCloseAux w (f3 + 1) posClose 1 =
        dyckMatchCloseAux w f3 (posClose + 1) 0 := by
      simp [dyckMatchCloseAux, show ¬ w.length ≤ posClose by omega, hwC]
    rw [hstepC]
    have hstop : dyckMatchCloseAux w f3 (posClose + 1) 0 = posClose + 1 := by
      cases f3 <;> simp [dyckMatchCloseAux]
    rw [hstop]
    dsimp only [posClose]; omega

/-- Direct degree of a subtree root `.node cs` embedded at `pre.length` equals `cs.length`. -/
theorem dyckDegree_subtree (pre suf : List Bool) (cs : List OrderedTree) :
    dyckDegree (pre ++ encOrderedTreeAux (.node cs) ++ suf) pre.length = cs.length := by
  set w := pre ++ encOrderedTreeAux (.node cs) ++ suf
  have hw_eq := encOrderedTreeAux_node_split pre suf cs
  change w = _ at hw_eq
  have hlen_node := encOrderedTreeAux_node_length cs
  have hw_len : w.length = pre.length + (encOrderedTreeAux (.node cs)).length + suf.length := by
    simp only [w, List.length_append]
  have hflat : ∀ (l : List OrderedTree) (p s : List Bool) (lim cnt fuel : ℕ),
      p.length + (l.flatMap encOrderedTreeAux).length ≤ lim →
      (l.flatMap encOrderedTreeAux).length ≤ fuel →
      dyckCountChildrenAux (p ++ l.flatMap encOrderedTreeAux ++ s) lim fuel p.length 1 cnt =
        dyckCountChildrenAux (p ++ l.flatMap encOrderedTreeAux ++ s) lim
          (fuel - (l.flatMap encOrderedTreeAux).length)
          (p.length + (l.flatMap encOrderedTreeAux).length) 1 (cnt + l.length) := by
    intro l
    induction l with
    | nil => intro p s lim cnt fuel _ _; simp
    | cons a as ih =>
      intro p s lim cnt fuel hlim hf
      simp only [List.flatMap_cons, List.length_append, List.length_cons] at hlim hf ⊢
      have hrew : p ++ (encOrderedTreeAux a ++ as.flatMap encOrderedTreeAux) ++ s =
          p ++ encOrderedTreeAux a ++ (as.flatMap encOrderedTreeAux ++ s) := by
        simp [List.append_assoc]
      rw [hrew, dyckCountChildrenAux_tree p (as.flatMap encOrderedTreeAux ++ s) a lim 1 cnt fuel
        le_rfl (by omega) (by omega)]
      simp only [↓reduceIte]
      have hrew2 : p ++ encOrderedTreeAux a ++ (as.flatMap encOrderedTreeAux ++ s) =
          (p ++ encOrderedTreeAux a) ++ as.flatMap encOrderedTreeAux ++ s := by
        simp [List.append_assoc]
      rw [hrew2, ← List.length_append, ih (p ++ encOrderedTreeAux a) s lim (cnt + 1) _
        (by simp only [List.length_append]; omega) (by omega)]
      simp only [List.length_append, Nat.sub_sub, Nat.add_assoc]
      congr 1; omega
  unfold dyckDegree
  have hmid := hflat cs (pre ++ [true]) (false :: suf) w.length 0 w.length
    (by simp only [List.length_append, List.length_singleton]; omega) (by omega)
  rw [← hw_eq] at hmid
  simp only [List.length_append, List.length_singleton, Nat.zero_add] at hmid
  rw [hmid]
  set f2 := w.length - (cs.flatMap encOrderedTreeAux).length
  obtain ⟨f3, hf2⟩ : ∃ f3, f2 = f3 + 1 := ⟨f2 - 1, by omega⟩
  rw [hf2]
  set posClose := pre.length + 1 + (cs.flatMap encOrderedTreeAux).length
  have hwC : w[posClose]? = some false := dyck_close_bit_eq hw_eq
  have hstepC : dyckCountChildrenAux w w.length (f3 + 1) posClose 1 cs.length =
      dyckCountChildrenAux w w.length f3 (posClose + 1) 0 cs.length := by
    simp [dyckCountChildrenAux, show ¬ w.length ≤ posClose by omega, hwC]
  rw [hstepC]
  cases f3 <;> simp [dyckCountChildrenAux]

/-- Parent and child-index of the `i`-th child of `.node cs` embedded at `pre.length`. -/
theorem dyckParent_childIdx_subtree (pre suf : List Bool) (cs : List OrderedTree)
    (i : ℕ) (hi : i < cs.length) :
    let w := pre ++ encOrderedTreeAux (.node cs) ++ suf
    let v := pre.length + 1 + ((cs.take i).flatMap encOrderedTreeAux).length
    dyckParent w v = pre.length ∧ dyckChildIdx w v = i := by
  set w := pre ++ encOrderedTreeAux (.node cs) ++ suf
  set v := pre.length + 1 + ((cs.take i).flatMap encOrderedTreeAux).length
  have hw_eq := encOrderedTreeAux_node_split_at pre suf cs i
  change w = _ at hw_eq
  have hpar : dyckParent w v = pre.length := by
    have hvpos : v ≠ 0 := by dsimp only [v]; omega
    simp only [dyckParent, hvpos, ↓reduceIte]
    have hflat_p : ∀ (l : List OrderedTree) (p s : List Bool),
        dyckParentAux (p ++ l.flatMap encOrderedTreeAux ++ s)
          (p.length + (l.flatMap encOrderedTreeAux).length) 0 =
        dyckParentAux (p ++ l.flatMap encOrderedTreeAux ++ s) p.length 0 := by
      intro l
      induction l with
      | nil => intro p s; simp
      | cons a as ih =>
        intro p s
        simp only [List.flatMap_cons, List.length_append]
        have h1 : p ++ (encOrderedTreeAux a ++ as.flatMap encOrderedTreeAux) ++ s =
            (p ++ encOrderedTreeAux a) ++ as.flatMap encOrderedTreeAux ++ s := by
          simp [List.append_assoc]
        rw [h1, ← Nat.add_assoc, ← List.length_append, ih (p ++ encOrderedTreeAux a) s,
          List.length_append]
        have h2 : (p ++ encOrderedTreeAux a) ++ as.flatMap encOrderedTreeAux ++ s =
            p ++ encOrderedTreeAux a ++ (as.flatMap encOrderedTreeAux ++ s) := by
          simp [List.append_assoc]
        rw [h2]
        exact dyckParentAux_tree p (as.flatMap encOrderedTreeAux ++ s) a 0
    have h1 := hflat_p (cs.take i) (pre ++ [true])
      ((cs.drop i).flatMap encOrderedTreeAux ++ (false :: suf))
    rw [← hw_eq] at h1
    simp only [List.length_append, List.length_singleton] at h1
    change dyckParentAux w v 0 = pre.length
    rw [show v = pre.length + 1 + ((cs.take i).flatMap encOrderedTreeAux).length from rfl, h1]
    have hw0 : w[pre.length]? = some true := by
      rw [hw_eq, List.append_assoc, List.append_assoc, List.getElem?_append_right le_rfl,
        Nat.sub_self]
      rfl
    simp [dyckParentAux, hw0]
  refine ⟨hpar, ?_⟩
  unfold dyckChildIdx
  rw [hpar]
  have hflat_c : ∀ (l : List OrderedTree) (p s : List Bool) (lim cnt fuel : ℕ),
      p.length + (l.flatMap encOrderedTreeAux).length ≤ lim →
      (l.flatMap encOrderedTreeAux).length ≤ fuel →
      dyckCountChildrenAux (p ++ l.flatMap encOrderedTreeAux ++ s) lim fuel p.length 1 cnt =
        dyckCountChildrenAux (p ++ l.flatMap encOrderedTreeAux ++ s) lim
          (fuel - (l.flatMap encOrderedTreeAux).length)
          (p.length + (l.flatMap encOrderedTreeAux).length) 1 (cnt + l.length) := by
    intro l
    induction l with
    | nil => intro p s lim cnt fuel _ _; simp
    | cons a as ih =>
      intro p s lim cnt fuel hlim hf
      simp only [List.flatMap_cons, List.length_append, List.length_cons] at hlim hf ⊢
      have h1 : p ++ (encOrderedTreeAux a ++ as.flatMap encOrderedTreeAux) ++ s =
          p ++ encOrderedTreeAux a ++ (as.flatMap encOrderedTreeAux ++ s) := by
        simp [List.append_assoc]
      rw [h1, dyckCountChildrenAux_tree p (as.flatMap encOrderedTreeAux ++ s) a lim 1 cnt fuel
        le_rfl (by omega) (by omega)]
      simp only [↓reduceIte]
      have h2 : p ++ encOrderedTreeAux a ++ (as.flatMap encOrderedTreeAux ++ s) =
          (p ++ encOrderedTreeAux a) ++ as.flatMap encOrderedTreeAux ++ s := by
        simp [List.append_assoc]
      rw [h2, ← List.length_append, ih (p ++ encOrderedTreeAux a) s lim (cnt + 1) _
        (by simp only [List.length_append]; omega) (by omega)]
      simp only [List.length_append, Nat.sub_sub, Nat.add_assoc]
      congr 1; omega
  have hlen_take : ((cs.take i).flatMap encOrderedTreeAux).length ≤ w.length := by
    rw [hw_eq]; simp only [List.length_append]; omega
  have hmid := hflat_c (cs.take i) (pre ++ [true])
    ((cs.drop i).flatMap encOrderedTreeAux ++ (false :: suf)) v 0 w.length
    (by simp [v]) hlen_take
  rw [← hw_eq] at hmid
  simp only [List.length_append, List.length_singleton, Nat.zero_add] at hmid
  rw [hmid]
  have hlen_ti : (cs.take i).length = i := List.length_take_of_le (le_of_lt hi)
  rw [hlen_ti]
  cases hrem : w.length - ((cs.take i).flatMap encOrderedTreeAux).length <;>
    simp [dyckCountChildrenAux, v]

/-- Node-position decomposition of `encOrderedTreeAux T`: every opening-parenthesis position `p` in
`encOrderedTreeAux T` is either the root `0` or lies strictly inside a unique child subtree `cs[i]`.
This gives a clean structural induction principle over all nodes of `encOrderedTreeAux T`. -/
theorem dyck_node_decomp (T : OrderedTree) :
    ∀ (pre suf : List Bool) (p : ℕ),
      pre.length ≤ p → p < pre.length + (encOrderedTreeAux T).length →
      dyckIsNode (pre ++ encOrderedTreeAux T ++ suf) p = true →
      ∃ (sub : OrderedTree) (pre' suf' : List Bool),
        pre'.length = p ∧
        pre ++ encOrderedTreeAux T ++ suf = pre' ++ encOrderedTreeAux sub ++ suf' ∧
        sub.depth ≤ T.depth ∧
        (p = pre.length ∨
          (pre.length < p ∧ p < pre.length + (encOrderedTreeAux T).length - 1 ∧
            sub.depth < T.depth)) := by
  match T with
  | .node cs =>
    intro pre suf p hge hlt hnode
    set w := pre ++ encOrderedTreeAux (.node cs) ++ suf
    by_cases hp0 : p = pre.length
    · exact ⟨.node cs, pre, suf, hp0.symm, rfl, le_rfl, Or.inl hp0⟩
    · have hlt_close : p < pre.length + (encOrderedTreeAux (.node cs)).length - 1 := by
        by_contra hge_c
        have hpeq : p = pre.length + (encOrderedTreeAux (.node cs)).length - 1 := by omega
        have hw_last : w[p]? = some false := by
          dsimp only [w]
          rw [List.append_assoc, List.getElem?_append_right hge,
            List.getElem?_append_left (by omega)]
          have : p - pre.length = (encOrderedTreeAux (.node cs)).length - 1 := by omega
          rw [this]
          exact encOrderedTreeAux_getElem_last (.node cs)
        dsimp only [dyckIsNode] at hnode; rw [hw_last] at hnode; cases hnode
      have hlist : ∀ (l : List OrderedTree) (p0 s0 : List Bool),
          (∀ c ∈ l, c.depth < (OrderedTree.node cs).depth) →
          p0.length ≤ p → p < p0.length + (l.flatMap encOrderedTreeAux).length →
          dyckIsNode (p0 ++ l.flatMap encOrderedTreeAux ++ s0) p = true →
          ∃ (sub : OrderedTree) (pre' suf' : List Bool),
            pre'.length = p ∧
            p0 ++ l.flatMap encOrderedTreeAux ++ s0 = pre' ++ encOrderedTreeAux sub ++ suf' ∧
            sub.depth < (OrderedTree.node cs).depth := by
        intro l
        induction l with
        | nil => intro p0 s0 _ h1 h2 _; simp at h2; omega
        | cons a as ih =>
          intro p0 s0 hdep h1 h2 hn
          simp only [List.flatMap_cons, List.length_append] at h2 ⊢
          simp only [List.flatMap_cons] at hn
          by_cases hin : p < p0.length + (encOrderedTreeAux a).length
          · have ha_dep : a.depth < (OrderedTree.node cs).depth := hdep a List.mem_cons_self
            have hrew : p0 ++ (encOrderedTreeAux a ++ as.flatMap encOrderedTreeAux) ++ s0 =
                p0 ++ encOrderedTreeAux a ++ (as.flatMap encOrderedTreeAux ++ s0) := by
              simp [List.append_assoc]
            rw [hrew] at hn ⊢
            obtain ⟨sub, pre', suf', hp', heq', hsd, _⟩ :=
              dyck_node_decomp a p0 (as.flatMap encOrderedTreeAux ++ s0) p h1 hin hn
            exact ⟨sub, pre', suf', hp', heq', lt_of_le_of_lt hsd ha_dep⟩
          · have hrew : p0 ++ (encOrderedTreeAux a ++ as.flatMap encOrderedTreeAux) ++ s0 =
                (p0 ++ encOrderedTreeAux a) ++ as.flatMap encOrderedTreeAux ++ s0 := by
              simp [List.append_assoc]
            rw [hrew] at hn ⊢
            exact ih (p0 ++ encOrderedTreeAux a) s0
              (fun c hc => hdep c (List.mem_cons_of_mem _ hc))
              (by simp only [List.length_append]; omega)
              (by simp only [List.length_append]; omega) hn
      have hw_eq := encOrderedTreeAux_node_split pre suf cs
      change w = _ at hw_eq
      rw [hw_eq] at hnode ⊢
      have hlen_flat := encOrderedTreeAux_node_length cs
      obtain ⟨sub, pre', suf', hp', heq', hsd⟩ :=
        hlist cs (pre ++ [true]) (false :: suf)
          (fun c hc => OrderedTree.depth_lt_of_mem_children hc)
          (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega) hnode
      exact ⟨sub, pre', suf', hp', heq', le_of_lt hsd, Or.inr ⟨by omega, hlt_close, hsd⟩⟩
termination_by T.depth

end

private theorem dyckParent_valid_and_depth_aux (S : OrderedTree) :
    ∀ (pre suf : List Bool) (p : ℕ),
      pre.length ≤ p → p < pre.length + (encOrderedTreeAux S).length →
      dyckIsNode (pre ++ encOrderedTreeAux S ++ suf) p = true →
      (p = pre.length ∨
        (pre.length ≤ dyckParent (pre ++ encOrderedTreeAux S ++ suf) p ∧
          dyckParent (pre ++ encOrderedTreeAux S ++ suf) p < p ∧
          dyckIsNode (pre ++ encOrderedTreeAux S ++ suf)
            (dyckParent (pre ++ encOrderedTreeAux S ++ suf) p) = true ∧
          dyckIsProperAnc (pre ++ encOrderedTreeAux S ++ suf)
            (dyckParent (pre ++ encOrderedTreeAux S ++ suf) p) p = true)) ∧
      ∃ m < S.depth, (dyckParent (pre ++ encOrderedTreeAux S ++ suf))^[m] p = pre.length := by
  match S with
  | .node cs =>
    intro pre suf p hge hlt hnode
    set w := pre ++ encOrderedTreeAux (.node cs) ++ suf
    by_cases hp0 : p = pre.length
    · exact ⟨Or.inl hp0, 0, OrderedTree.one_le_depth _, hp0⟩
    · have hlt_close : p < pre.length + (encOrderedTreeAux (.node cs)).length - 1 := by
        by_contra hge_c
        have hpeq : p = pre.length + (encOrderedTreeAux (.node cs)).length - 1 := by omega
        have hw_last : w[p]? = some false := by
          dsimp only [w]
          rw [List.append_assoc, List.getElem?_append_right hge,
            List.getElem?_append_left (by omega)]
          have : p - pre.length = (encOrderedTreeAux (.node cs)).length - 1 := by omega
          rw [this]
          exact encOrderedTreeAux_getElem_last (.node cs)
        dsimp only [dyckIsNode] at hnode; rw [hw_last] at hnode; cases hnode
      have hlen_flat := encOrderedTreeAux_node_length cs
      obtain ⟨i, hi, hlo, hhi⟩ := dyck_find_child p cs (pre.length + 1) (by omega) (by omega)
      set c := cs[i]
      set pre_c := pre ++ [true] ++ (cs.take i).flatMap encOrderedTreeAux
      set suf_c := (cs.drop (i + 1)).flatMap encOrderedTreeAux ++ (false :: suf)
      have hw_c : w = pre_c ++ encOrderedTreeAux c ++ suf_c :=
        encOrderedTreeAux_node_split_child pre suf cs i hi
      have hpre_c_len : pre_c.length =
        pre.length + 1 + ((cs.take i).flatMap encOrderedTreeAux).length := by
        simp only [pre_c, List.length_append, List.length_singleton]
      have hdepth : c.depth < (OrderedTree.node cs).depth :=
        OrderedTree.depth_lt_of_mem_children (List.getElem_mem hi)
      have hrec := dyckParent_valid_and_depth_aux c pre_c suf_c p (by omega) (by omega)
        (by rwa [← hw_c])
      rw [← hw_c] at hrec
      have hpc_par : dyckParent w pre_c.length = pre.length := by
        rw [hpre_c_len]
        exact (dyckParent_childIdx_subtree pre suf cs i hi).1
      have hw_pre : dyckIsNode w pre.length = true := by
        dsimp only [w, dyckIsNode]
        rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_append_left (by have :=
            two_le_length_encOrderedTreeAux (.node cs); omega),
          encOrderedTreeAux_getElem_zero]
        rfl
      have hclose_pre : dyckMatchClose w pre.length =
          pre.length + (encOrderedTreeAux (.node cs)).length - 1 :=
        dyckMatchClose_subtree pre suf (.node cs)
      obtain ⟨hstep, m, hm, hiter⟩ := hrec
      refine ⟨?_, m + 1, by omega, ?_⟩
      · rcases hstep with rfl | ⟨h1, h2, h3, h4⟩
        · refine Or.inr ⟨le_of_eq hpc_par.symm, by omega, by rwa [hpc_par], ?_⟩
          simp [dyckIsProperAnc, hpc_par, hclose_pre]; omega
        · exact Or.inr ⟨by omega, h2, h3, h4⟩
      · rw [Function.iterate_succ_apply', hiter, hpc_par]
termination_by S.depth

private theorem dyckIsProperAnc_reach_aux (S : OrderedTree) :
    ∀ (p0 s0 : List Bool) (x : ℕ),
      p0.length < x → x < p0.length + (encOrderedTreeAux S).length →
      dyckIsNode (p0 ++ encOrderedTreeAux S ++ s0) x = true →
      ∃ m : ℕ, 0 < m ∧ (dyckParent (p0 ++ encOrderedTreeAux S ++ s0))^[m] x = p0.length := by
  match S with
  | .node cs =>
    intro p0 s0 x hgt hlt hnx
    set w0 := p0 ++ encOrderedTreeAux (.node cs) ++ s0
    have hlt_c : x < p0.length + (encOrderedTreeAux (.node cs)).length - 1 := by
      by_contra hge_c
      have hxe : x = p0.length + (encOrderedTreeAux (.node cs)).length - 1 := by omega
      have hwl : w0[x]? = some false := by
        dsimp only [w0]
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          List.getElem?_append_left (by omega)]
        have : x - p0.length = (encOrderedTreeAux (.node cs)).length - 1 := by omega
        rw [this]; exact encOrderedTreeAux_getElem_last (.node cs)
      dsimp only [dyckIsNode] at hnx; rw [hwl] at hnx; cases hnx
    have hlen_flat := encOrderedTreeAux_node_length cs
    obtain ⟨i, hi, hlo, hhi⟩ := dyck_find_child x cs (p0.length + 1) (by omega) (by omega)
    set c := cs[i]
    set pc := p0 ++ [true] ++ (cs.take i).flatMap encOrderedTreeAux
    set sc := (cs.drop (i + 1)).flatMap encOrderedTreeAux ++ (false :: s0)
    have hw_c : w0 = pc ++ encOrderedTreeAux c ++ sc :=
      encOrderedTreeAux_node_split_child p0 s0 cs i hi
    have hpc_len : pc.length =
      p0.length + 1 + ((cs.take i).flatMap encOrderedTreeAux).length := by
      simp only [pc, List.length_append, List.length_singleton]
    have hpc_par : dyckParent w0 pc.length = p0.length := by
      rw [hpc_len]; exact (dyckParent_childIdx_subtree p0 s0 cs i hi).1
    by_cases hxeq : x = pc.length
    · exact ⟨1, Nat.one_pos, by simp [hxeq, hpc_par]⟩
    · have hdepth : c.depth < (OrderedTree.node cs).depth :=
        OrderedTree.depth_lt_of_mem_children (List.getElem_mem hi)
      obtain ⟨m, hm, hiter⟩ := dyckIsProperAnc_reach_aux c pc sc x (by omega) (by omega)
        (by rwa [← hw_c])
      rw [← hw_c] at hiter
      exact ⟨m + 1, Nat.succ_pos _, by rw [Function.iterate_succ_apply', hiter, hpc_par]⟩
termination_by S.depth

public section

/-- Every node `p` of `w = encOrderedTreeAux T` is closed under `dyckParent`, and reaches root `0`
in `< T.depth` parent steps. -/
theorem dyckParent_valid_and_depth (T : OrderedTree) :
    let w := encOrderedTreeAux T
    (∀ p < w.length, dyckIsNode w p = true →
      dyckParent w p < w.length ∧ dyckIsNode w (dyckParent w p) = true ∧
      (p = 0 ∨ dyckIsProperAnc w (dyckParent w p) p = true)) ∧
    (∀ p < w.length, dyckIsNode w p = true →
      ∃ m < T.depth, (dyckParent w)^[m] p = 0) := by
  intro w
  have hnil : ([] ++ encOrderedTreeAux T ++ []) = w := by simp [w]
  refine ⟨fun p hp hn => ?_, fun p hp hn => ?_⟩
  · have h1 := (dyckParent_valid_and_depth_aux T [] [] p (Nat.zero_le _) (by simpa using hp)
      (by simpa using hn)).1
    simp only [hnil, List.length_nil] at h1
    rcases h1 with rfl | ⟨_, h2, h3, h4⟩
    · exact ⟨by simp [dyckParent]; omega, by simpa [dyckParent] using hn, Or.inl rfl⟩
    · exact ⟨by omega, h3, Or.inr h4⟩
  · have h2 := (dyckParent_valid_and_depth_aux T [] [] p (Nat.zero_le _) (by simpa using hp)
      (by simpa using hn)).2
    simpa [hnil] using h2

/-- If `dyckIsProperAnc w u v = true` for nodes `u, v` of `w = encOrderedTreeAux T`, then `u` is
reached from `v` by iterating `dyckParent w` (strictly positively). -/
theorem dyckIsProperAnc_implies_parent_iter (T : OrderedTree) :
    let w := encOrderedTreeAux T
    ∀ u v, u < w.length → v < w.length →
      dyckIsNode w u = true → dyckIsNode w v = true →
      dyckIsProperAnc w u v = true →
      ∃ m : ℕ, 0 < m ∧ (dyckParent w)^[m] v = u := by
  intro w u v hu hv hnu hnv hanc
  simp only [dyckIsProperAnc, decide_eq_true_eq] at hanc
  obtain ⟨sub, pre, suf, hpre, heq, _, _⟩ :=
    dyck_node_decomp T [] [] u (Nat.zero_le _) (by simpa using hu) (by simpa using hnu)
  have hclose : dyckMatchClose w u = u + (encOrderedTreeAux sub).length - 1 := by
    have h1 := dyckMatchClose_subtree pre suf sub
    have hw_eq : w = pre ++ encOrderedTreeAux sub ++ suf := by simpa [w] using heq
    rw [hw_eq, ← hpre]; exact h1
  have hv_lt : v < pre.length + (encOrderedTreeAux sub).length := by omega
  have hw_eq : w = pre ++ encOrderedTreeAux sub ++ suf := by simpa [w] using heq
  obtain ⟨m, hm, hiter⟩ := dyckIsProperAnc_reach_aux sub pre suf v (by omega) hv_lt
    (by rwa [← hw_eq])
  rw [← hw_eq, hpre] at hiter
  exact ⟨m, hm, hiter⟩

end

end Papers.arxiv_2208_12543

