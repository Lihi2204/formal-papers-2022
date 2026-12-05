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

public import Papers.arxiv_2208_12543.XSLPMachineConon
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith

/-!
# Algorithmic Lemma 10 (`lem:conon`) in Logarithmic Space

Proves `edgeLabeling_conon_logSpace : ComputableInLogSpace cononLabeling encOrderedTree
encEdgeLabeledTree`, showing that the compact sibling-distinct edge labeling of **Lemma 10
(`lem:conon`, `arXiv:2208.12543` lines 534–557)** can be computed directly from the Dyck encoding
`encOrderedTree T` in deterministic logarithmic space via `ComputableInLogSpace.emitRangeUnary`.
-/

namespace Papers.arxiv_2208_12543

open Turing Turing.MultiTapeTM
open OrderedTree (EdgeLabeledTree)

private def dyckDepth (w : List Bool) (i : ℕ) : ℕ :=
  ((List.range i).filter fun j => w.getD j false).length -
    ((List.range i).filter fun j => !(w.getD j false)).length

private def isLeafAt (w : List Bool) (j : ℕ) : Bool :=
  w.getD j false && !(w.getD (j + 1) false)

private def leavesBefore (w : List Bool) (i : ℕ) : ℕ :=
  ((List.range i).filter fun j => isLeafAt w j).length

private def endIdx (w : List Bool) (i : ℕ) : ℕ :=
  i + 1 + ((List.range (w.length - (i + 1))).filter fun t =>
    (List.range (t + 1)).all fun s =>
      decide (dyckDepth w i < dyckDepth w (i + 1 + s))).length

private def parIdx (w : List Bool) (i : ℕ) : ℕ :=
  let cands := (List.range i).filter fun k => decide (dyckDepth w k = dyckDepth w i - 1)
  cands.getD (cands.length - 1) 0

private def lcpLenMSB (p a b : ℕ) : ℕ :=
  ((List.range p).filter fun t =>
    (List.range (t + 1)).all fun s =>
      decide (a.testBit (p - 1 - s) = b.testBit (p - 1 - s))).length

private def cononToken (w : List Bool) (i : ℕ) : List Bool :=
  if i = 0 then [true]
  else if w.getD i false then
    let nLeaves := leavesBefore w w.length
    let p := if nLeaves ≤ 1 then 0 else (nLeaves - 1).size
    let a := leavesBefore w i
    let b := a + (leavesBefore w (endIdx w i) - a) - 1
    let par := parIdx w i
    let ap := leavesBefore w par
    let bp := ap + (leavesBefore w (endIdx w par) - ap) - 1
    let lc := lcpLenMSB p a b
    let lp := lcpLenMSB p ap bp
    let lbl := (List.range (lc - lp)).map fun r => a.testBit (p - 1 - (lp + r))
    true :: Turing.MultiTapeTM.frame lbl ++ [true]
  else [false]

private theorem count_bool_append (f : Bool → Bool) (u v : List Bool) :
    ((List.range (u ++ v).length).filter fun j => f ((u ++ v).getD j false)).length =
    ((List.range u.length).filter fun j => f (u.getD j false)).length +
    ((List.range v.length).filter fun j => f (v.getD j false)).length := by
  rw [List.length_append, List.range_add, List.filter_append, List.length_append,
    List.filter_map, List.length_map]
  congr 1
  · congr 1
    refine List.filter_congr fun j hj => ?_
    have hj' : j < u.length := List.mem_range.mp hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj']
  · congr 1
    refine List.filter_congr fun j hj => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right u.length j)]

private theorem count_bool_take (f : Bool → Bool) (w : List Bool) {i : ℕ} (hi : i ≤ w.length) :
    ((List.range i).filter fun j => f (w.getD j false)).length =
      ((List.range (w.take i).length).filter fun j => f ((w.take i).getD j false)).length := by
  rw [List.length_take_of_le hi]
  congr 1
  refine List.filter_congr fun j hj => ?_
  have hj' : j < i := List.mem_range.mp hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj']

private theorem encOrderedTreeAux_head_last (T : OrderedTree) :
    (encOrderedTreeAux T).getD 0 false = true ∧
    (encOrderedTreeAux T).getD ((encOrderedTreeAux T).length - 1) false = false ∧
    2 ≤ (encOrderedTreeAux T).length := by
  cases T with
  | node cs =>
    simp only [encOrderedTreeAux_node, List.getD_cons_zero, true_and]
    constructor
    · rw [List.length_cons, List.length_append, List.length_singleton]
      simp [List.getD_eq_getElem?_getD]
    · simp

private theorem encOrderedTreeAux_dyckDepth_props (T : OrderedTree) :
    let w := encOrderedTreeAux T
    ((List.range w.length).filter fun j => w.getD j false).length =
      ((List.range w.length).filter fun j => !(w.getD j false)).length ∧
    (∀ i, 0 < i → i < w.length →
      ((List.range i).filter fun j => !(w.getD j false)).length <
      ((List.range i).filter fun j => w.getD j false).length) := by
  match T with
  | .node cs =>
    have hcs : ∀ c ∈ cs, let wc := encOrderedTreeAux c
        ((List.range wc.length).filter fun j => wc.getD j false).length =
          ((List.range wc.length).filter fun j => !(wc.getD j false)).length ∧
        (∀ i, 0 < i → i < wc.length →
          ((List.range i).filter fun j => !(wc.getD j false)).length <
          ((List.range i).filter fun j => wc.getD j false).length) := by
      intro c hc
      have hdepth : c.depth < (OrderedTree.node cs).depth := OrderedTree.depth_lt_of_mem_children hc
      exact encOrderedTreeAux_dyckDepth_props c
    have hflat : ∀ (l : List OrderedTree), (∀ c ∈ l, let wc := encOrderedTreeAux c
          ((List.range wc.length).filter fun j => wc.getD j false).length =
            ((List.range wc.length).filter fun j => !(wc.getD j false)).length ∧
          (∀ i, 0 < i → i < wc.length →
            ((List.range i).filter fun j => !(wc.getD j false)).length <
            ((List.range i).filter fun j => wc.getD j false).length)) →
        let wf := l.flatMap encOrderedTreeAux
        ((List.range wf.length).filter fun j => wf.getD j false).length =
          ((List.range wf.length).filter fun j => !(wf.getD j false)).length ∧
        (∀ i, i ≤ wf.length →
          ((List.range i).filter fun j => !(wf.getD j false)).length ≤
          ((List.range i).filter fun j => wf.getD j false).length) := by
      intro l hl
      induction l with
      | nil =>
        refine ⟨rfl, fun i hi => by
          have hi0 : i = 0 := by simp only [List.flatMap_nil, List.length_nil] at hi; omega
          simp [hi0]⟩
      | cons a as ih =>
        have ha := hl a List.mem_cons_self
        have has := ih fun c hc => hl c (List.mem_cons_of_mem _ hc)
        have h1 := count_bool_append id (encOrderedTreeAux a) (as.flatMap encOrderedTreeAux)
        have h2 := count_bool_append (!·) (encOrderedTreeAux a) (as.flatMap encOrderedTreeAux)
        simp only [id_eq] at h1
        refine ⟨by simp only [List.flatMap_cons]; omega, fun i hi => ?_⟩
        simp only [List.flatMap_cons] at hi ⊢
        by_cases hle : i ≤ (encOrderedTreeAux a).length
        · have ht1 := count_bool_take id (encOrderedTreeAux a ++ as.flatMap encOrderedTreeAux) hi
          have ht2 := count_bool_take (!·) (encOrderedTreeAux a ++ as.flatMap encOrderedTreeAux) hi
          have ha1 := count_bool_take id (encOrderedTreeAux a) hle
          have ha2 := count_bool_take (!·) (encOrderedTreeAux a) hle
          rw [List.take_append_of_le_length hle] at ht1 ht2
          simp only [id_eq] at ht1 ha1
          rw [ht1, ht2, ← ha1, ← ha2]
          rcases Nat.eq_zero_or_pos i with rfl | hpos
          · simp
          · rcases lt_or_eq_of_le hle with hlt | rfl
            · exact le_of_lt (ha.2 i hpos hlt)
            · exact le_of_eq ha.1.symm
        · have hgt : (encOrderedTreeAux a).length < i := Nat.lt_of_not_ge hle
          set j := i - (encOrderedTreeAux a).length
          have hj : j ≤ (as.flatMap encOrderedTreeAux).length := by
            rw [List.length_append] at hi; omega
          have htake : (encOrderedTreeAux a ++ as.flatMap encOrderedTreeAux).take i =
              encOrderedTreeAux a ++ (as.flatMap encOrderedTreeAux).take j := by
            rw [List.take_append, List.take_of_length_le (le_of_lt hgt)]
          have ht1 := count_bool_take id (encOrderedTreeAux a ++ as.flatMap encOrderedTreeAux) hi
          have ht2 := count_bool_take (!·) (encOrderedTreeAux a ++ as.flatMap encOrderedTreeAux) hi
          rw [htake] at ht1 ht2
          have happ1 := count_bool_append id (encOrderedTreeAux a)
            ((as.flatMap encOrderedTreeAux).take j)
          have happ2 := count_bool_append (!·) (encOrderedTreeAux a)
            ((as.flatMap encOrderedTreeAux).take j)
          have hb1 := count_bool_take id (as.flatMap encOrderedTreeAux) hj
          have hb2 := count_bool_take (!·) (as.flatMap encOrderedTreeAux) hj
          simp only [id_eq] at ht1 happ1 hb1
          rw [ht1, ht2, happ1, happ2, ← hb1, ← hb2]
          have := has.2 j hj
          omega
    have hf := hflat cs hcs
    set wf := cs.flatMap encOrderedTreeAux
    have hw : encOrderedTreeAux (.node cs) = ([true] ++ wf) ++ [false] := by
      simp [encOrderedTreeAux_node, wf]
    rw [hw]
    have ha1 := count_bool_append id ([true] ++ wf) [false]
    have ha2 := count_bool_append (!·) ([true] ++ wf) [false]
    have hb1 := count_bool_append id [true] wf
    have hb2 := count_bool_append (!·) [true] wf
    simp only [id_eq] at ha1 hb1
    have hc_true1 : ((List.range ([true] : List Bool).length).filter fun j =>
        ([true] : List Bool).getD j false).length = 1 := by decide
    have hc_true2 : ((List.range ([true] : List Bool).length).filter fun j =>
        !(([true] : List Bool).getD j false)).length = 0 := by decide
    have hc_false1 : ((List.range ([false] : List Bool).length).filter fun j =>
        ([false] : List Bool).getD j false).length = 0 := by decide
    have hc_false2 : ((List.range ([false] : List Bool).length).filter fun j =>
        !(([false] : List Bool).getD j false)).length = 1 := by decide
    refine ⟨by omega, fun i hpos hlt => ?_⟩
    have hi_le : i ≤ ([true] ++ wf).length := by
      rw [List.length_append, List.length_singleton] at hlt; omega
    have hsp1 := count_bool_take id (([true] ++ wf) ++ [false]) (le_of_lt hlt)
    have hsp2 := count_bool_take (!·) (([true] ++ wf) ++ [false]) (le_of_lt hlt)
    rw [List.take_append_of_le_length hi_le] at hsp1 hsp2
    have htake : ([true] ++ wf).take i = [true] ++ wf.take (i - 1) := by
      rw [List.take_append, List.take_of_length_le (by simp; omega)]
      simp
    rw [htake] at hsp1 hsp2
    have happ1 := count_bool_append id [true] (wf.take (i - 1))
    have happ2 := count_bool_append (!·) [true] (wf.take (i - 1))
    have hwf_le : i - 1 ≤ wf.length := by simp at hi_le; omega
    have hsp3 := count_bool_take id wf hwf_le
    have hsp4 := count_bool_take (!·) wf hwf_le
    simp only [id_eq] at hsp1 happ1 hsp3
    rw [hsp1, hsp2, happ1, happ2, ← hsp3, ← hsp4]
    have := hf.2 (i - 1) hwf_le
    omega
termination_by T.depth

private theorem dyckDepth_shift (pre mid suf : List Bool) (d : ℕ)
    (hd_le : ((List.range pre.length).filter fun j => !(pre.getD j false)).length ≤
      ((List.range pre.length).filter fun j => pre.getD j false).length)
    (hd_eq : dyckDepth pre pre.length = d)
    (i : ℕ) (hi : i ≤ mid.length)
    (hm_le : ((List.range i).filter fun j => !(mid.getD j false)).length ≤
      ((List.range i).filter fun j => mid.getD j false).length) :
    dyckDepth (pre ++ mid ++ suf) (pre.length + i) = d + dyckDepth mid i := by
  have haux (f : Bool → Bool) :
      ((List.range (pre.length + i)).filter fun j =>
        f ((pre ++ mid ++ suf).getD j false)).length =
      ((List.range pre.length).filter fun j => f (pre.getD j false)).length +
      ((List.range i).filter fun j => f (mid.getD j false)).length := by
    rw [List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
    congr 1
    · congr 1
      refine List.filter_congr fun j hj => ?_
      have hj' : j < pre.length := List.mem_range.mp hj
      rw [List.append_assoc]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj']
    · congr 1
      refine List.filter_congr fun j hj => ?_
      have hj' : j < i := List.mem_range.mp hj
      rw [List.append_assoc]
      simp only [Function.comp_apply, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_right pre.length j),
        Nat.add_sub_cancel_left, List.getElem?_append_left (hj'.trans_le hi)]
  have h1 := haux id; simp only [id_eq] at h1
  have h2 := haux (!·)
  unfold dyckDepth at hd_eq ⊢
  rw [h1, h2]
  omega

private theorem endIdx_of_subtree (pre suf : List Bool) (T : OrderedTree)
    (hd_le : ((List.range pre.length).filter fun j => !(pre.getD j false)).length ≤
      ((List.range pre.length).filter fun j => pre.getD j false).length) :
    endIdx (pre ++ encOrderedTreeAux T ++ suf) pre.length =
      pre.length + (encOrderedTreeAux T).length := by
  set w := pre ++ encOrderedTreeAux T ++ suf
  set m := encOrderedTreeAux T
  set d := dyckDepth pre pre.length
  have hm_props := encOrderedTreeAux_dyckDepth_props T
  have hm_len : 2 ≤ m.length := (encOrderedTreeAux_head_last T).2.2
  have hdi : dyckDepth w pre.length = d := by
    have := dyckDepth_shift pre m suf d hd_le rfl 0 (Nat.zero_le _) (by simp)
    simpa [w, m, dyckDepth] using this
  have hmid : ∀ s, 0 < s → s < m.length → d < dyckDepth w (pre.length + s) := by
    intro s hs1 hs2
    have hlt := hm_props.2 s hs1 hs2
    have hsh := dyckDepth_shift pre m suf d hd_le rfl s (le_of_lt hs2) (le_of_lt hlt)
    have hm_pos : 0 < dyckDepth m s := by unfold dyckDepth; dsimp only [m] at *; omega
    rw [hsh]; omega
  have hend : dyckDepth w (pre.length + m.length) = d := by
    have hsh := dyckDepth_shift pre m suf d hd_le rfl m.length le_rfl (le_of_eq hm_props.1.symm)
    have hm0 : dyckDepth m m.length = 0 := by unfold dyckDepth; dsimp only [m] at *; omega
    rw [hsh, hm0, Nat.add_zero]
  unfold endIdx
  have hrem : w.length - (pre.length + 1) = (m.length - 1) + suf.length := by
    have hwlen : w.length = pre.length + m.length + suf.length := by simp [w, m, Nat.add_assoc]
    omega
  rw [hrem]
  have hfilt : ((List.range ((m.length - 1) + suf.length)).filter fun t =>
      (List.range (t + 1)).all fun s =>
        decide (dyckDepth w pre.length < dyckDepth w (pre.length + 1 + s))).length =
      m.length - 1 := by
    rw [List.range_add, List.filter_append, List.length_append]
    have h1 : ((List.range (m.length - 1)).filter fun t =>
        (List.range (t + 1)).all fun s =>
          decide (dyckDepth w pre.length < dyckDepth w (pre.length + 1 + s))) =
        List.range (m.length - 1) := by
      refine List.filter_eq_self.mpr fun t ht => ?_
      have ht' : t < m.length - 1 := List.mem_range.mp ht
      rw [List.all_eq_true]
      intro s hs
      have hs' : s < t + 1 := List.mem_range.mp hs
      rw [decide_eq_true_eq, hdi, Nat.add_assoc]
      exact hmid (1 + s) (by omega) (by omega)
    have h2 : (((List.range suf.length).map ((m.length - 1) + ·)).filter fun t =>
        (List.range (t + 1)).all fun s =>
          decide (dyckDepth w pre.length < dyckDepth w (pre.length + 1 + s))) = [] := by
      refine List.filter_eq_nil_iff.mpr fun t ht => ?_
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, not_forall]
      refine ⟨m.length - 1, by omega, ?_⟩
      rw [hdi, show pre.length + 1 + (m.length - 1) = pre.length + m.length by omega, hend]
      exact Nat.lt_irrefl d
    rw [h1, h2, List.length_range, List.length_nil, Nat.add_zero]
  rw [hfilt]; omega

private theorem leaves_sub_count (U : OrderedTree) (p s : List Bool) :
    ((List.range (encOrderedTreeAux U).length).filter fun j =>
      isLeafAt (p ++ encOrderedTreeAux U ++ s) (p.length + j)).length = U.numLeaves := by
  match U with
  | .node [] =>
    have heq : encOrderedTreeAux (.node []) = [true, false] := by simp [encOrderedTreeAux_node]
    rw [heq]
    simp [OrderedTree.numLeaves_nil, isLeafAt, List.range_succ, List.getD_eq_getElem?_getD,
      List.append_assoc]
  | .node (c :: cs) =>
    set w := p ++ encOrderedTreeAux (.node (c :: cs)) ++ s
    have hw_eq : encOrderedTreeAux (.node (c :: cs)) =
        [true] ++ (c :: cs).flatMap encOrderedTreeAux ++ [false] := by
      simp [encOrderedTreeAux_node]
    have hc0 := (encOrderedTreeAux_head_last c).1
    have hfirst : isLeafAt w p.length = false := by
      unfold isLeafAt
      have ha : w.getD (p.length + 1) false = true := by
        have hw' : w = (p ++ [true]) ++ (encOrderedTreeAux c ++
            (cs.flatMap encOrderedTreeAux ++ [false] ++ s)) := by
          simp [w, encOrderedTreeAux_node, List.append_assoc]
        rw [hw']
        have hlen : (p ++ [true]).length = p.length + 1 := by simp
        rw [← hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
        have hpos : 0 < (encOrderedTreeAux c).length := by
          have := (encOrderedTreeAux_head_last c).2.2; omega
        rw [List.getElem?_append_left hpos]
        simpa [List.getD_eq_getElem?_getD] using hc0
      rw [ha]; simp
    have hlast : isLeafAt w (p.length + ((encOrderedTreeAux (.node (c :: cs))).length - 1)) =
        false := by
      unfold isLeafAt
      have hb : w.getD (p.length + ((encOrderedTreeAux (.node (c :: cs))).length - 1)) false =
          false := by
        have hlen := (encOrderedTreeAux_head_last (.node (c :: cs))).2.2
        have hls := (encOrderedTreeAux_head_last (.node (c :: cs))).2.1
        rw [show w = p ++ (encOrderedTreeAux (.node (c :: cs)) ++ s) by
          simp [w, List.append_assoc]]
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_add_right p.length _), Nat.add_sub_cancel_left,
          List.getElem?_append_left (by omega : (encOrderedTreeAux (.node (c :: cs))).length - 1 <
            (encOrderedTreeAux (.node (c :: cs))).length)]
        simpa [List.getD_eq_getElem?_getD] using hls
      rw [hb]; simp
    have hflat_leaves : ∀ (l : List OrderedTree) (p' s' : List Bool),
        (∀ t ∈ l, t.depth < (OrderedTree.node (c :: cs)).depth) →
        ((List.range (l.flatMap encOrderedTreeAux).length).filter fun j =>
          isLeafAt (p' ++ l.flatMap encOrderedTreeAux ++ s') (p'.length + j)).length =
          (l.map OrderedTree.numLeaves).sum := by
      intro l
      induction l with
      | nil => intro _ _ _; simp
      | cons t ts ih =>
        intro p' s' hdep
        simp only [List.flatMap_cons, List.length_append, List.range_add, List.filter_append,
          List.length_append, List.filter_map, List.length_map, List.map_cons, List.sum_cons]
        have hdepth : t.depth < (OrderedTree.node (c :: cs)).depth := hdep t List.mem_cons_self
        have h1 := leaves_sub_count t p' (ts.flatMap encOrderedTreeAux ++ s')
        have h2 := ih (p' ++ encOrderedTreeAux t) s'
          (fun u hu => hdep u (List.mem_cons_of_mem _ hu))
        have heq1 : p' ++ (encOrderedTreeAux t ++ ts.flatMap encOrderedTreeAux) ++ s' =
            p' ++ encOrderedTreeAux t ++ (ts.flatMap encOrderedTreeAux ++ s') := by
          simp [List.append_assoc]
        have heq2 : p' ++ (encOrderedTreeAux t ++ ts.flatMap encOrderedTreeAux) ++ s' =
            (p' ++ encOrderedTreeAux t) ++ ts.flatMap encOrderedTreeAux ++ s' := by
          simp [List.append_assoc]
        congr 1
        · rw [heq1]; exact h1
        · rw [heq2]
          simpa only [List.length_append, Nat.add_assoc, Function.comp_def] using h2
    have hrange : (encOrderedTreeAux (.node (c :: cs))).length =
        1 + ((c :: cs).flatMap encOrderedTreeAux).length + 1 := by
      rw [hw_eq]; simp; omega
    rw [hrange, List.range_succ, List.filter_append, List.length_append,
      List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
    have h0 : ((List.range 1).filter fun j => isLeafAt w (p.length + j)).length = 0 := by
      simp [List.range_succ, hfirst]
    have hlast' : ([1 + ((c :: cs).flatMap encOrderedTreeAux).length].filter fun j =>
        isLeafAt w (p.length + j)).length = 0 := by
      have : 1 + ((c :: cs).flatMap encOrderedTreeAux).length =
          (encOrderedTreeAux (.node (c :: cs))).length - 1 := by omega
      rw [this]; simp [hlast]
    rw [h0, hlast', zero_add, Nat.add_zero]
    have hmid := hflat_leaves (c :: cs) (p ++ [true]) ([false] ++ s)
      (fun t ht => OrderedTree.depth_lt_of_mem_children ht)
    have hw2 : (p ++ [true]) ++ (c :: cs).flatMap encOrderedTreeAux ++ ([false] ++ s) = w := by
      simp [w, hw_eq, List.append_assoc]
    rw [hw2] at hmid
    rw [OrderedTree.numLeaves_node_of_ne_nil (List.cons_ne_nil c cs)]
    simpa only [List.length_append, List.length_singleton, Nat.add_assoc, Function.comp_def]
      using hmid
termination_by U.depth

private theorem leavesBefore_append_of_tree (pre suf : List Bool) (T : OrderedTree) :
    leavesBefore (pre ++ encOrderedTreeAux T ++ suf) (pre.length + (encOrderedTreeAux T).length) -
      leavesBefore (pre ++ encOrderedTreeAux T ++ suf) pre.length = T.numLeaves := by
  unfold leavesBefore
  rw [List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map,
    Nat.add_sub_cancel_left]
  exact leaves_sub_count T pre suf

private theorem parIdx_of_child (pre suf : List Bool) (c : OrderedTree)
    (d parPos : ℕ) (hpar_lt : parPos < pre.length)
    (hpar_depth : dyckDepth pre parPos = d)
    (hgt_between : ∀ k, parPos < k → k ≤ pre.length → d < dyckDepth pre k)
    (hpre_depth : dyckDepth pre pre.length = d + 1) :
    parIdx (pre ++ encOrderedTreeAux c ++ suf) pre.length = parPos := by
  set w := pre ++ encOrderedTreeAux c ++ suf
  have hw_dep : ∀ k, k ≤ pre.length → dyckDepth w k = dyckDepth pre k := by
    intro k hk
    unfold dyckDepth
    congr 1 <;> (congr 1; refine List.filter_congr fun j hj => ?_)
    · have hj' : j < pre.length := (List.mem_range.mp hj).trans_le hk
      dsimp only [w]; rw [List.append_assoc]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj']
    · have hj' : j < pre.length := (List.mem_range.mp hj).trans_le hk
      dsimp only [w]; rw [List.append_assoc]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj']
  have hwi : dyckDepth w pre.length = d + 1 := by rw [hw_dep pre.length le_rfl, hpre_depth]
  unfold parIdx
  set cands := (List.range pre.length).filter fun k =>
    decide (dyckDepth w k = dyckDepth w pre.length - 1)
  have hmem : parPos ∈ cands := by
    simp only [cands, List.mem_filter, List.mem_range, decide_eq_true_eq, hwi, Nat.add_sub_cancel]
    exact ⟨hpar_lt, by rw [hw_dep parPos (le_of_lt hpar_lt), hpar_depth]⟩
  have hle_all : ∀ k ∈ cands, k ≤ parPos := by
    intro k hk
    simp only [cands, List.mem_filter, List.mem_range, decide_eq_true_eq, hwi,
      Nat.add_sub_cancel] at hk
    by_contra hgt
    have := hgt_between k (Nat.lt_of_not_ge hgt) (le_of_lt hk.1)
    rw [hw_dep k (le_of_lt hk.1)] at hk
    omega
  have hsorted : cands.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  have hne : 0 < cands.length := List.length_pos_of_mem hmem
  have hlast_le : cands[cands.length - 1]'(by omega) ≤ parPos := hle_all _ (List.getElem_mem _)
  have hpar_le : parPos ≤ cands[cands.length - 1]'(by omega) := by
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    rcases lt_or_eq_of_le (show idx ≤ cands.length - 1 by omega) with hlt | rfl
    · exact le_of_lt (hget ▸ List.pairwise_iff_getElem.mp hsorted idx (cands.length - 1) hidx
        (by omega) hlt)
    · exact le_of_eq hget.symm
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  omega

private theorem lcpLenMSB_eq (p a b : ℕ) :
    lcpLenMSB p a b = (OrderedTree.lcp (OrderedTree.toBitsMSB p a)
      (OrderedTree.toBitsMSB p b)).length := by
  set L := (OrderedTree.lcp (OrderedTree.toBitsMSB p a) (OrderedTree.toBitsMSB p b)).length
  have hL_le : L ≤ p := by
    have := OrderedTree.lcp_length_le_left (OrderedTree.toBitsMSB p a) (OrderedTree.toBitsMSB p b)
    rwa [OrderedTree.length_toBitsMSB] at this
  have hagree : ∀ s < L, a.testBit (p - 1 - s) = b.testBit (p - 1 - s) := by
    intro s hs
    have h1 := (OrderedTree.lcp_prefix_left (OrderedTree.toBitsMSB p a)
      (OrderedTree.toBitsMSB p b)).getElem hs
    have h2 := (OrderedTree.lcp_prefix_right (OrderedTree.toBitsMSB p a)
      (OrderedTree.toBitsMSB p b)).getElem hs
    have h3 := h1.symm.trans h2
    simpa [OrderedTree.getElem_toBitsMSB] using h3
  unfold lcpLenMSB
  have hrng : List.range p = List.range L ++ (List.range (p - L)).map (L + ·) := by
    rw [← List.range_add, show L + (p - L) = p by omega]
  rw [hrng, List.filter_append, List.length_append]
  have h1 : ((List.range L).filter fun t => (List.range (t + 1)).all fun s =>
      decide (a.testBit (p - 1 - s) = b.testBit (p - 1 - s))) = List.range L := by
    refine List.filter_eq_self.mpr fun t ht => ?_
    rw [List.all_eq_true]
    intro s hs
    exact decide_eq_true (hagree s (by
      have := List.mem_range.mp ht; have := List.mem_range.mp hs; omega))
  have h2 : (((List.range (p - L)).map (L + ·)).filter fun t => (List.range (t + 1)).all fun s =>
      decide (a.testBit (p - 1 - s) = b.testBit (p - 1 - s))) = [] := by
    refine List.filter_eq_nil_iff.mpr fun t ht => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have hu' : u < p - L := List.mem_range.mp hu
    have hne : OrderedTree.toBitsMSB p a ≠ OrderedTree.toBitsMSB p b := by
      intro heq
      have : L = p := by
        simp only [L, heq, OrderedTree.lcp_self, OrderedTree.length_toBitsMSB]
      omega
    obtain ⟨_, hdiff⟩ := OrderedTree.lcp_diff_at (u := OrderedTree.toBitsMSB p a)
      (v := OrderedTree.toBitsMSB p b) (by simp [OrderedTree.length_toBitsMSB]) hne
    have hdiff' : a.testBit (p - 1 - L) ≠ b.testBit (p - 1 - L) := by
      simpa [OrderedTree.getElem_toBitsMSB, L] using hdiff
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, not_forall]
    exact ⟨L, by omega, hdiff'⟩
  rw [h1, h2, List.length_range, List.length_nil, Nat.add_zero]

private theorem cononToken_flatten_sub (w : List Bool) (p : ℕ)
    (hp_eq : (if leavesBefore w w.length ≤ 1 then 0 else (leavesBefore w w.length - 1).size) = p)
    (U : OrderedTree) (pre suf : List Bool)
    (hw : w = pre ++ encOrderedTreeAux U ++ suf)
    (hpre_le : ∀ k, k ≤ pre.length →
      ((List.range k).filter fun j => !(pre.getD j false)).length ≤
      ((List.range k).filter fun j => pre.getD j false).length) :
    (∀ (d parPos : ℕ) (parentEta : List Bool),
      pre ≠ [] → parPos < pre.length → dyckDepth pre parPos = d →
      (∀ k, parPos < k → k ≤ pre.length → d < dyckDepth pre k) →
      dyckDepth pre pre.length = d + 1 →
      parentEta = OrderedTree.lcp (OrderedTree.toBitsMSB p (leavesBefore w parPos))
        (OrderedTree.toBitsMSB p (leavesBefore w parPos +
          (leavesBefore w (endIdx w parPos) - leavesBefore w parPos) - 1)) →
      let off := leavesBefore w pre.length
      let uEta := OrderedTree.lcp (OrderedTree.toBitsMSB p off)
        (OrderedTree.toBitsMSB p (off + U.numLeaves - 1))
      true :: Turing.MultiTapeTM.frame (uEta.drop parentEta.length) ++
        encEdgeLabeledTreeAux (cononLabelingAux p off U) =
        ((List.range (encOrderedTreeAux U).length).map fun j =>
          cononToken w (pre.length + j)).flatten) ∧
    (pre = [] → suf = [] →
      encEdgeLabeledTreeAux (cononLabelingAux p 0 U) =
        ((List.range (encOrderedTreeAux U).length).map fun j =>
          cononToken w j).flatten) := by
  match U with
  | .node cs =>
    have hinner : ∀ (ts : List OrderedTree) (offLen : ℕ) (midPre midSuf : List Bool),
        w = pre ++ [true] ++ midPre ++ ts.flatMap encOrderedTreeAux ++ midSuf ++ [false] ++ suf →
        (∀ t ∈ ts, t.depth < (OrderedTree.node cs).depth) →
        (∀ k, k ≤ (pre ++ [true] ++ midPre).length →
          ((List.range k).filter fun j => !((pre ++ [true] ++ midPre).getD j false)).length ≤
          ((List.range k).filter fun j => (pre ++ [true] ++ midPre).getD j false).length) →
        (∀ k, pre.length < k → k ≤ (pre ++ [true] ++ midPre).length →
          dyckDepth pre pre.length < dyckDepth (pre ++ [true] ++ midPre) k) →
        dyckDepth (pre ++ [true] ++ midPre) (pre ++ [true] ++ midPre).length =
          dyckDepth pre pre.length + 1 →
        offLen = (pre ++ [true] ++ midPre).length →
        let parentEta := OrderedTree.lcp (OrderedTree.toBitsMSB p (leavesBefore w pre.length))
          (OrderedTree.toBitsMSB p (leavesBefore w pre.length +
            (OrderedTree.node cs).numLeaves - 1))
        (cononLabelingAux.buildChildren p (leavesBefore w offLen) parentEta ts).flatMap
          (fun q => true :: Turing.MultiTapeTM.frame q.1 ++ encEdgeLabeledTreeAux q.2) =
        ((List.range (ts.flatMap encOrderedTreeAux).length).map fun j =>
          cononToken w (offLen + j)).flatten := by
      intro ts
      induction ts with
      | nil => intro _ _ _ _ _ _ _ _ _; simp [cononLabelingAux.buildChildren]
      | cons t ts ih =>
        intro offLen midPre midSuf hw' hdep hle_m hgt_m hdep_m hoff_eq
        subst hoff_eq
        set pref := pre ++ [true] ++ midPre
        set suff := ts.flatMap encOrderedTreeAux ++ midSuf ++ [false] ++ suf
        have hw_t : w = pref ++ encOrderedTreeAux t ++ suff := by
          simpa [pref, suff, List.flatMap_cons, List.append_assoc] using hw'
        have hdepth : t.depth < (OrderedTree.node cs).depth := hdep t List.mem_cons_self
        have hsub_t := (cononToken_flatten_sub w p hp_eq t pref suff hw_t hle_m).1
        have hpar_lt : pre.length < pref.length := by simp [pref]
        have hpar_dep : dyckDepth pref pre.length = dyckDepth pre pre.length := by
          unfold dyckDepth
          congr 1 <;> (congr 1; refine List.filter_congr fun j hj => ?_)
          · have hj' : j < pre.length := List.mem_range.mp hj
            simp [pref, List.append_assoc, List.getD_eq_getElem?_getD,
              List.getElem?_append_left hj']
          · have hj' : j < pre.length := List.mem_range.mp hj
            simp [pref, List.append_assoc, List.getD_eq_getElem?_getD,
              List.getElem?_append_left hj']
        have hend_par : endIdx w pre.length =
            pre.length + (encOrderedTreeAux (.node cs)).length := by
          rw [hw]; exact endIdx_of_subtree pre suf (.node cs) (hpre_le pre.length le_rfl)
        have hnl_par : leavesBefore w (endIdx w pre.length) - leavesBefore w pre.length =
            (OrderedTree.node cs).numLeaves := by
          rw [hend_par, hw]; exact leavesBefore_append_of_tree pre suf (.node cs)
        have hpart1 := hsub_t (dyckDepth pre pre.length) pre.length
          (OrderedTree.lcp (OrderedTree.toBitsMSB p (leavesBefore w pre.length))
            (OrderedTree.toBitsMSB p (leavesBefore w pre.length +
              (OrderedTree.node cs).numLeaves - 1)))
          (by simp [pref]) hpar_lt hpar_dep hgt_m hdep_m (by rw [hnl_par])
        have hnl_t : leavesBefore w (pref.length + (encOrderedTreeAux t).length) =
            leavesBefore w pref.length + t.numLeaves := by
          have hlt := leavesBefore_append_of_tree pref suff t
          have hmono : leavesBefore w pref.length ≤
              leavesBefore w (pref.length + (encOrderedTreeAux t).length) := by
            simp only [leavesBefore, List.range_add, List.filter_append, List.length_append]
            omega
          rw [← hw_t] at hlt; omega
        have hpref2_le : ∀ k, k ≤ (pref ++ encOrderedTreeAux t).length →
            ((List.range k).filter fun j =>
              !((pref ++ encOrderedTreeAux t).getD j false)).length ≤
            ((List.range k).filter fun j =>
              (pref ++ encOrderedTreeAux t).getD j false).length := by
          intro k hk
          by_cases hk1 : k ≤ pref.length
          · have h1 : ((List.range k).filter fun j =>
                (pref ++ encOrderedTreeAux t).getD j false).length =
              ((List.range k).filter fun j => pref.getD j false).length := by
              congr 1; refine List.filter_congr fun j hj => ?_
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_left ((List.mem_range.mp hj).trans_le hk1)]
            have h2 : ((List.range k).filter fun j =>
                !((pref ++ encOrderedTreeAux t).getD j false)).length =
              ((List.range k).filter fun j => !(pref.getD j false)).length := by
              congr 1; refine List.filter_congr fun j hj => ?_
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_left ((List.mem_range.mp hj).trans_le hk1)]
            rw [h1, h2]; exact hle_m k hk1
          · set r := k - pref.length
            have hr : r ≤ (encOrderedTreeAux t).length := by
              rw [List.length_append] at hk; omega
            have hprops := encOrderedTreeAux_dyckDepth_props t
            have hr_le : ((List.range r).filter fun j =>
                !((encOrderedTreeAux t).getD j false)).length ≤
                ((List.range r).filter fun j => (encOrderedTreeAux t).getD j false).length := by
              rcases Nat.eq_zero_or_pos r with hr0 | hrpos
              · simp [hr0]
              · rcases lt_or_eq_of_le hr with hrlt | hreq
                · exact le_of_lt (hprops.2 r hrpos hrlt)
                · rw [hreq]; exact le_of_eq hprops.1.symm
            have hsp (f : Bool → Bool) :
                ((List.range k).filter fun j =>
                  f ((pref ++ encOrderedTreeAux t).getD j false)).length =
                ((List.range pref.length).filter fun j => f (pref.getD j false)).length +
                ((List.range r).filter fun j => f ((encOrderedTreeAux t).getD j false)).length := by
              rw [show k = pref.length + r by omega, List.range_add, List.filter_append,
                List.length_append, List.filter_map, List.length_map]
              congr 1
              · congr 1; refine List.filter_congr fun j hj => ?_
                simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (List.mem_range.mp hj)]
              · congr 1; refine List.filter_congr fun j hj => ?_
                simp [List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (Nat.le_add_right pref.length j)]
            have hs1 := hsp id; simp only [id_eq] at hs1
            have hs2 := hsp (!·)
            have := hle_m pref.length le_rfl
            omega
        have hpref2_gt : ∀ k, pre.length < k → k ≤ (pref ++ encOrderedTreeAux t).length →
            dyckDepth pre pre.length < dyckDepth (pref ++ encOrderedTreeAux t) k := by
          intro k hk1 hk2
          by_cases hkp : k ≤ pref.length
          · have heq : dyckDepth (pref ++ encOrderedTreeAux t) k = dyckDepth pref k := by
              unfold dyckDepth
              congr 1 <;> (congr 1; refine List.filter_congr fun j hj => ?_)
              · simp [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left ((List.mem_range.mp hj).trans_le hkp)]
              · simp [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left ((List.mem_range.mp hj).trans_le hkp)]
            rw [heq]; exact hgt_m k hk1 hkp
          · set r := k - pref.length
            have hr : r ≤ (encOrderedTreeAux t).length := by
              rw [List.length_append] at hk2; omega
            have hprops := encOrderedTreeAux_dyckDepth_props t
            have hr_le : ((List.range r).filter fun j =>
                !((encOrderedTreeAux t).getD j false)).length ≤
                ((List.range r).filter fun j => (encOrderedTreeAux t).getD j false).length := by
              rcases Nat.eq_zero_or_pos r with hr0 | hrpos
              · simp [hr0]
              · rcases lt_or_eq_of_le hr with hrlt | hreq
                · exact le_of_lt (hprops.2 r hrpos hrlt)
                · rw [hreq]; exact le_of_eq hprops.1.symm
            have hsh := dyckDepth_shift pref (encOrderedTreeAux t) [] (dyckDepth pre pre.length + 1)
              (hle_m pref.length le_rfl) hdep_m r hr hr_le
            simp only [List.append_nil] at hsh
            rw [show k = pref.length + r by omega, hsh]; omega
        have hpref2_dep : dyckDepth (pref ++ encOrderedTreeAux t)
            (pref ++ encOrderedTreeAux t).length = dyckDepth pre pre.length + 1 := by
          have hprops := encOrderedTreeAux_dyckDepth_props t
          have hsh := dyckDepth_shift pref (encOrderedTreeAux t) [] (dyckDepth pre pre.length + 1)
            (hle_m pref.length le_rfl) hdep_m (encOrderedTreeAux t).length le_rfl
            (le_of_eq hprops.1.symm)
          simp only [List.append_nil, List.length_append] at hsh ⊢
          have ht0 : dyckDepth (encOrderedTreeAux t) (encOrderedTreeAux t).length = 0 := by
            unfold dyckDepth; omega
          rw [hsh, ht0, Nat.add_zero]
        have hpart2 := ih (pref.length + (encOrderedTreeAux t).length)
          (midPre ++ encOrderedTreeAux t) midSuf
          (by simpa [pref, List.flatMap_cons, List.append_assoc] using hw')
          (fun u hu => hdep u (List.mem_cons_of_mem _ hu))
          (by simpa [pref, List.append_assoc] using hpref2_le)
          (by simpa [pref, List.append_assoc] using hpref2_gt)
          (by simpa [pref, List.append_assoc] using hpref2_dep)
          (by simp [pref, List.append_assoc]; omega)
        simp only [cononLabelingAux.buildChildren, List.flatMap_cons, List.length_append,
          List.range_add, List.map_append, List.flatten_append, List.map_map, Function.comp_def]
        rw [hpart1, ← hnl_t]
        congr 1
        simpa only [Nat.add_assoc] using hpart2
    have hmid_all :
        let parentEta := OrderedTree.lcp (OrderedTree.toBitsMSB p (leavesBefore w pre.length))
          (OrderedTree.toBitsMSB p (leavesBefore w pre.length +
            (OrderedTree.node cs).numLeaves - 1))
        (cononLabelingAux.buildChildren p (leavesBefore w (pre.length + 1)) parentEta cs).flatMap
          (fun q => true :: Turing.MultiTapeTM.frame q.1 ++ encEdgeLabeledTreeAux q.2) =
        ((List.range (cs.flatMap encOrderedTreeAux).length).map fun j =>
          cononToken w (pre.length + 1 + j)).flatten := by
      have hc1 : ((List.range ([true] : List Bool).length).filter fun j =>
          ([true] : List Bool).getD j false).length = 1 := by decide
      have hc2 : ((List.range ([true] : List Bool).length).filter fun j =>
          !(([true] : List Bool).getD j false)).length = 0 := by decide
      have hpre1_le : ∀ k, k ≤ (pre ++ [true] ++ []).length →
          ((List.range k).filter fun j => !((pre ++ [true] ++ []).getD j false)).length ≤
          ((List.range k).filter fun j => (pre ++ [true] ++ []).getD j false).length := by
        intro k hk
        simp only [List.append_nil, List.length_append, List.length_singleton] at hk ⊢
        rcases lt_or_eq_of_le hk with hlt | rfl
        · have hk' : k ≤ pre.length := by omega
          have h1 : ((List.range k).filter fun j => (pre ++ [true]).getD j false).length =
              ((List.range k).filter fun j => pre.getD j false).length := by
            congr 1; refine List.filter_congr fun j hj => ?_
            simp [List.getD_eq_getElem?_getD,
              List.getElem?_append_left ((List.mem_range.mp hj).trans_le hk')]
          have h2 : ((List.range k).filter fun j => !((pre ++ [true]).getD j false)).length =
              ((List.range k).filter fun j => !(pre.getD j false)).length := by
            congr 1; refine List.filter_congr fun j hj => ?_
            simp [List.getD_eq_getElem?_getD,
              List.getElem?_append_left ((List.mem_range.mp hj).trans_le hk')]
          rw [h1, h2]; exact hpre_le k hk'
        · have ha1 := count_bool_append id pre [true]; simp only [id_eq] at ha1
          have ha2 := count_bool_append (!·) pre [true]
          have hlen : (pre ++ [true]).length = pre.length + 1 := by simp
          rw [← hlen, ha1, ha2]
          have := hpre_le pre.length le_rfl
          omega
      have hpre1_dep : dyckDepth (pre ++ [true] ++ []) (pre ++ [true] ++ []).length =
          dyckDepth pre pre.length + 1 := by
        simp only [List.append_nil]
        have ha1 := count_bool_append id pre [true]; simp only [id_eq] at ha1
        have ha2 := count_bool_append (!·) pre [true]
        unfold dyckDepth
        rw [ha1, ha2]
        have := hpre_le pre.length le_rfl
        omega
      have hpre1_gt : ∀ k, pre.length < k → k ≤ (pre ++ [true] ++ []).length →
          dyckDepth pre pre.length < dyckDepth (pre ++ [true] ++ []) k := by
        intro k hk1 hk2
        have hkeq : k = (pre ++ [true] ++ []).length := by simp at hk2 ⊢; omega
        rw [hkeq, hpre1_dep]; omega
      exact hinner cs (pre.length + 1) [] []
        (by simpa [encOrderedTreeAux_node, List.append_assoc] using hw)
        (fun t ht => OrderedTree.depth_lt_of_mem_children ht)
        hpre1_le hpre1_gt hpre1_dep (by simp)
    have hclose_tok : cononToken w (pre.length + 1 + (cs.flatMap encOrderedTreeAux).length) =
        [false] := by
      have hpos : pre.length + 1 + (cs.flatMap encOrderedTreeAux).length ≠ 0 := by omega
      have hwf : w.getD (pre.length + 1 + (cs.flatMap encOrderedTreeAux).length) false = false := by
        rw [hw]
        have hidx : pre.length + 1 + (cs.flatMap encOrderedTreeAux).length =
            (pre ++ [true] ++ cs.flatMap encOrderedTreeAux).length := by simp; omega
        have hw' : pre ++ encOrderedTreeAux (.node cs) ++ suf =
            (pre ++ [true] ++ cs.flatMap encOrderedTreeAux) ++ (false :: suf) := by
          simp [encOrderedTreeAux_node, List.append_assoc]
        rw [hw', hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      unfold cononToken
      simp only [hpos, ↓reduceIte, hwf, Bool.false_eq_true]
    have hrange_eq : (encOrderedTreeAux (.node cs)).length =
        1 + (cs.flatMap encOrderedTreeAux).length + 1 := by simp [encOrderedTreeAux_node]; omega
    have hleaves_succ : cs ≠ [] → leavesBefore w (pre.length + 1) = leavesBefore w pre.length := by
      intro hne
      cases cs with
      | nil => exact absurd rfl hne
      | cons c' cs' =>
        have hc0 := (encOrderedTreeAux_head_last c').1
        have hnotleaf : isLeafAt w pre.length = false := by
          unfold isLeafAt
          have h1 : w.getD (pre.length + 1) false = true := by
            rw [hw]
            have hw' : pre ++ encOrderedTreeAux (.node (c' :: cs')) ++ suf =
                (pre ++ [true]) ++ (encOrderedTreeAux c' ++
                  (cs'.flatMap encOrderedTreeAux ++ [false] ++ suf)) := by
              simp [encOrderedTreeAux_node, List.append_assoc]
            rw [hw']
            have hlen : (pre ++ [true]).length = pre.length + 1 := by simp
            rw [← hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
            have hpos : 0 < (encOrderedTreeAux c').length := by
              have := (encOrderedTreeAux_head_last c').2.2; omega
            rw [List.getElem?_append_left hpos]
            simpa [List.getD_eq_getElem?_getD] using hc0
          rw [h1]; simp
        simp [leavesBefore, List.range_succ, hnotleaf]
    have htail_eq :
        encEdgeLabeledTreeAux (cononLabelingAux p (leavesBefore w pre.length) (.node cs)) =
        true :: (((List.range (cs.flatMap encOrderedTreeAux).length).map fun j =>
          cononToken w (pre.length + 1 + j)).flatten ++
          cononToken w (pre.length + 1 + (cs.flatMap encOrderedTreeAux).length)) := by
      rw [hclose_tok]
      cases cs with
      | nil =>
        simp [cononLabelingAux_nil, encEdgeLabeledTreeAux_node]
      | cons c' cs' =>
        simp only [cononLabelingAux_cons, encEdgeLabeledTreeAux_node]
        congr 1; congr 1
        rw [hleaves_succ (List.cons_ne_nil c' cs')] at hmid_all
        exact hmid_all
    constructor
    · intro d parPos parentEta hpre_ne hpar_lt hpar_dep hgt_bet hpre_dep hparEta
      have hpos : pre.length ≠ 0 := (List.length_pos_of_ne_nil hpre_ne).ne'
      have hwt : w.getD pre.length false = true := by
        rw [hw, List.append_assoc]
        simp [encOrderedTreeAux_node, List.getD_eq_getElem?_getD]
      have hpar_eq : parIdx w pre.length = parPos := by
        rw [hw]
        exact parIdx_of_child pre suf (.node cs) d parPos hpar_lt hpar_dep hgt_bet hpre_dep
      have hend_u : endIdx w pre.length =
          pre.length + (encOrderedTreeAux (.node cs)).length := by
        rw [hw]; exact endIdx_of_subtree pre suf (.node cs) (hpre_le pre.length le_rfl)
      have hnl_u : leavesBefore w (endIdx w pre.length) - leavesBefore w pre.length =
          (OrderedTree.node cs).numLeaves := by
        rw [hend_u, hw]
        exact leavesBefore_append_of_tree pre suf (.node cs)
      set off := leavesBefore w pre.length
      set uEta := OrderedTree.lcp (OrderedTree.toBitsMSB p off)
        (OrderedTree.toBitsMSB p (off + (OrderedTree.node cs).numLeaves - 1))
      have htok0 : cononToken w pre.length =
          true :: Turing.MultiTapeTM.frame (uEta.drop parentEta.length) ++ [true] := by
        unfold cononToken
        simp only [hpos, ↓reduceIte, hwt]
        rw [hp_eq, hnl_u, hpar_eq, lcpLenMSB_eq, lcpLenMSB_eq]
        have h1 : OrderedTree.lcp (OrderedTree.toBitsMSB p (leavesBefore w pre.length))
            (OrderedTree.toBitsMSB p (leavesBefore w pre.length +
              (OrderedTree.node cs).numLeaves - 1)) = uEta := rfl
        have h2 : OrderedTree.lcp (OrderedTree.toBitsMSB p (leavesBefore w parPos))
            (OrderedTree.toBitsMSB p (leavesBefore w parPos +
              (leavesBefore w (endIdx w parPos) - leavesBefore w parPos) - 1)) = parentEta :=
          hparEta.symm
        rw [h1, h2]
        congr 2; congr 1
        refine List.ext_getElem ?_ fun r hr₁ _ => ?_
        · simp
        · simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
          have hr_lt : parentEta.length + r < uEta.length := by simp at hr₁; omega
          have hpref := (OrderedTree.lcp_prefix_left (OrderedTree.toBitsMSB p off)
            (OrderedTree.toBitsMSB p (off + (OrderedTree.node cs).numLeaves - 1))).getElem hr_lt
          rw [hpref, OrderedTree.getElem_toBitsMSB]
      rw [hrange_eq, List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton, List.range_add, List.map_append, List.flatten_append,
        List.range_one, List.map_singleton, List.flatten_singleton, Nat.add_zero, htok0,
        List.map_map]
      have hmap_eq : ((List.range (cs.flatMap encOrderedTreeAux).length).map
          ((fun j => cononToken w (pre.length + j)) ∘ (1 + ·))) =
          ((List.range (cs.flatMap encOrderedTreeAux).length).map fun j =>
            cononToken w (pre.length + 1 + j)) := by
        congr 1; funext j; simp [Nat.add_assoc]
      rw [hmap_eq, show pre.length + (1 + (cs.flatMap encOrderedTreeAux).length) =
        pre.length + 1 + (cs.flatMap encOrderedTreeAux).length by omega]
      have hres := congrArg
        (fun x => true :: Turing.MultiTapeTM.frame (uEta.drop parentEta.length) ++ x) htail_eq
      simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append,
        off, uEta] using hres
    · intro hpre0 hsuf0
      subst hpre0 hsuf0
      have hoff0 : leavesBefore w 0 = 0 := rfl
      rw [hrange_eq, List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton, List.range_add, List.map_append, List.flatten_append,
        List.range_one, List.map_singleton, List.flatten_singleton, List.map_map]
      have htok0 : cononToken w 0 = [true] := by simp [cononToken]
      rw [htok0]
      have hmap_eq : ((List.range (cs.flatMap encOrderedTreeAux).length).map
          ((fun j => cononToken w j) ∘ (1 + ·))) =
          ((List.range (cs.flatMap encOrderedTreeAux).length).map fun j =>
            cononToken w (1 + j)) := rfl
      rw [hmap_eq]
      simp only [List.length_nil, hoff0, zero_add] at htail_eq ⊢
      simpa only [List.cons_append, List.singleton_append, List.append_assoc,
        List.nil_append] using htail_eq
termination_by U.depth

private theorem encEdgeLabeledTree_conon_eq_flatten (T : OrderedTree) :
    encEdgeLabeledTreeAux (cononLabeling T) =
      ((List.range (encOrderedTreeAux T).length).map fun i =>
        cononToken (encOrderedTreeAux T) i).flatten := by
  set w := encOrderedTreeAux T
  set N := T.numLeaves
  set p := Nat.clog 2 N
  have hN_eq : leavesBefore w w.length = N := by
    have h := leavesBefore_append_of_tree [] [] T
    simpa [w, N, leavesBefore] using h
  have hp_eq : (if leavesBefore w w.length ≤ 1 then 0
      else (leavesBefore w w.length - 1).size) = p := by
    rw [hN_eq]
    dsimp only [p]
    by_cases hle : N ≤ 1
    · simp only [hle, ↓reduceIte]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · simp [h0]
      · simp [h1]
    · simp only [hle, ↓reduceIte]
      apply le_antisymm
      · rw [Nat.size_le]
        have hpow := Nat.le_pow_clog (by norm_num : 1 < 2) N
        omega
      · exact Nat.clog_le_of_le_pow (by have := Nat.lt_size_self (N - 1); omega)
  exact (cononToken_flatten_sub w p hp_eq T [] [] (by simp [w])
    (fun k hk => by
      have hk0 : k = 0 := by rw [List.length_nil] at hk; exact Nat.le_zero.mp hk
      subst hk0; simp)).2 rfl rfl

private theorem computableInLogSpace_dyckDepth :
    ComputableInLogSpace (fun p : ℕ × List Bool => dyckDepth p.2 p.1)
      (encPair encUnary encBits) encUnary := by
  have hi := ComputableInLogSpace.fst encUnary encBits
  have hw := ComputableInLogSpace.snd encUnary encBits
  have hbit : ComputableInLogSpace (fun q : ℕ × (ℕ × List Bool) => q.2.2.getD q.1 false)
      (encPair encUnary (encPair encUnary encBits)) encBool :=
    ComputableInLogSpace.bitsGetD
      (hw.comp (ComputableInLogSpace.snd encUnary (encPair encUnary encBits)))
      (ComputableInLogSpace.fst encUnary (encPair encUnary encBits))
  have hnot : ComputableInLogSpace (fun q : ℕ × (ℕ × List Bool) => !(q.2.2.getD q.1 false))
      (encPair encUnary (encPair encUnary encBits)) encBool :=
    (ComputableInLogSpace.of_finite (encIn := encBool) (encMid := encBool) (!·)).comp hbit
  exact ComputableInLogSpace.unarySub
    (ComputableInLogSpace.unaryCountRange hi hbit)
    (ComputableInLogSpace.unaryCountRange hi hnot)

private theorem computableInLogSpace_leavesBefore :
    ComputableInLogSpace (fun p : ℕ × List Bool => leavesBefore p.2 p.1)
      (encPair encUnary encBits) encUnary := by
  have hi := ComputableInLogSpace.fst encUnary encBits
  have hsw := (ComputableInLogSpace.snd encUnary encBits).comp
    (ComputableInLogSpace.snd encUnary (encPair encUnary encBits))
  have hj := ComputableInLogSpace.fst encUnary (encPair encUnary encBits)
  have hj1 := ComputableInLogSpace.unaryAdd hj (ComputableInLogSpace.const 1)
  have hb0 := ComputableInLogSpace.bitsGetD hsw hj
  have hb1 : ComputableInLogSpace (fun q : ℕ × (ℕ × List Bool) => !(q.2.2.getD (q.1 + 1) false))
      (encPair encUnary (encPair encUnary encBits)) encBool :=
    (ComputableInLogSpace.of_finite (encIn := encBool) (encMid := encBool) (!·)).comp
      (ComputableInLogSpace.bitsGetD hsw hj1)
  have hleaf : ComputableInLogSpace (fun q : ℕ × (ℕ × List Bool) => isLeafAt q.2.2 q.1)
      (encPair encUnary (encPair encUnary encBits)) encBool :=
    (ComputableInLogSpace.ite hb0 hb1 (ComputableInLogSpace.const false)).congr_fun fun q => by
      cases q.2.2.getD q.1 false <;> simp [isLeafAt]
  exact ComputableInLogSpace.unaryCountRange hi hleaf

private theorem computableInLogSpace_endIdx :
    ComputableInLogSpace (fun p : ℕ × List Bool => endIdx p.2 p.1)
      (encPair encUnary encBits) encUnary := by
  have hi := ComputableInLogSpace.fst encUnary encBits
  have hw := ComputableInLogSpace.snd encUnary encBits
  have hlen := ComputableInLogSpace.bitsLength.comp hw
  have hi1 := ComputableInLogSpace.unaryAdd hi (ComputableInLogSpace.const 1)
  have hrem := ComputableInLogSpace.unarySub hlen hi1
  let encTW := encPair encUnary (encPair encUnary encBits)
  have hinner_all : ComputableInLogSpace (fun q : ℕ × (ℕ × List Bool) =>
      (List.range (q.1 + 1)).all fun s =>
        decide (dyckDepth q.2.2 q.2.1 < dyckDepth q.2.2 (q.2.1 + 1 + s))) encTW encBool := by
    have ht1 := ComputableInLogSpace.unaryAdd
      (ComputableInLogSpace.fst encUnary (encPair encUnary encBits))
      (ComputableInLogSpace.const 1)
    have hs := ComputableInLogSpace.fst encUnary encTW
    have htw := ComputableInLogSpace.snd encUnary encTW
    have hiw := (ComputableInLogSpace.snd encUnary (encPair encUnary encBits)).comp htw
    have hi' := (ComputableInLogSpace.fst encUnary encBits).comp hiw
    have hw' := (ComputableInLogSpace.snd encUnary encBits).comp hiw
    have hdi := computableInLogSpace_dyckDepth.comp hiw
    have hidx := ComputableInLogSpace.unaryAdd
      (ComputableInLogSpace.unaryAdd hi' (ComputableInLogSpace.const 1)) hs
    have hds := computableInLogSpace_dyckDepth.comp (ComputableInLogSpace.pair hidx hw')
    exact ComputableInLogSpace.allRangeUnary ht1 (ComputableInLogSpace.unaryLt hdi hds)
  exact ComputableInLogSpace.unaryAdd hi1 (ComputableInLogSpace.unaryCountRange hrem hinner_all)

private theorem computableInLogSpace_parIdx :
    ComputableInLogSpace (fun p : ℕ × List Bool => parIdx p.2 p.1)
      (encPair encUnary encBits) encUnary := by
  have hi := ComputableInLogSpace.fst encUnary encBits
  have hlist : ComputableInLogSpace (fun p : ℕ × List Bool => List.range p.1)
      (encPair encUnary encBits) (encList encUnary) :=
    (ComputableInLogSpace.mapRangeUnary hi
      (ComputableInLogSpace.fst encUnary (encPair encUnary encBits))).congr_fun fun p => by simp
  let encIW := encPair encUnary encBits
  have hpred : ComputableInLogSpace (fun q : (ℕ × List Bool) × ℕ =>
      decide (dyckDepth q.1.2 q.2 = dyckDepth q.1.2 q.1.1 - 1))
      (encPair encIW encUnary) encBool := by
    have hiw := ComputableInLogSpace.fst encIW encUnary
    have hk := ComputableInLogSpace.snd encIW encUnary
    have hw' := (ComputableInLogSpace.snd encUnary encBits).comp hiw
    have hdk := computableInLogSpace_dyckDepth.comp (ComputableInLogSpace.pair hk hw')
    have hdi := ComputableInLogSpace.unarySub (computableInLogSpace_dyckDepth.comp hiw)
      (ComputableInLogSpace.const 1)
    exact ComputableInLogSpace.unaryEq hdk hdi
  have hcands := ComputableInLogSpace.listFilter hlist hpred
  have hidx := ComputableInLogSpace.unarySub (ComputableInLogSpace.listLength.comp hcands)
    (ComputableInLogSpace.const 1)
  exact ((ComputableInLogSpace.optionGetD 0).comp
    ((ComputableInLogSpace.getElem? encUnary).comp
      (ComputableInLogSpace.pair hcands hidx))).congr_fun fun p => by
    simp [parIdx, List.getD_eq_getElem?_getD]

private theorem computableInLogSpace_lcpLenMSB :
    ComputableInLogSpace (fun q : ℕ × (ℕ × ℕ) => lcpLenMSB q.1 q.2.1 q.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  let encQ := encPair encUnary (encPair encUnary encUnary)
  have hp := ComputableInLogSpace.fst encUnary (encPair encUnary encUnary)
  let encTQ := encPair encUnary encQ
  have hall : ComputableInLogSpace (fun r : ℕ × (ℕ × (ℕ × ℕ)) =>
      (List.range (r.1 + 1)).all fun s =>
        decide (r.2.2.1.testBit (r.2.1 - 1 - s) = r.2.2.2.testBit (r.2.1 - 1 - s)))
      encTQ encBool := by
    have ht1 := ComputableInLogSpace.unaryAdd (ComputableInLogSpace.fst encUnary encQ)
      (ComputableInLogSpace.const 1)
    have hs := ComputableInLogSpace.fst encUnary encTQ
    have hq := (ComputableInLogSpace.snd encUnary encQ).comp
      (ComputableInLogSpace.snd encUnary encTQ)
    have hp' := (ComputableInLogSpace.fst encUnary (encPair encUnary encUnary)).comp hq
    have hab := (ComputableInLogSpace.snd encUnary (encPair encUnary encUnary)).comp hq
    have ha := (ComputableInLogSpace.fst encUnary encUnary).comp hab
    have hb := (ComputableInLogSpace.snd encUnary encUnary).comp hab
    have hpos := ComputableInLogSpace.unarySub
      (ComputableInLogSpace.unarySub hp' (ComputableInLogSpace.const 1)) hs
    have hba := ComputableInLogSpace.unaryTestBit ha hpos
    have hbb := ComputableInLogSpace.unaryTestBit hb hpos
    exact ComputableInLogSpace.allRangeUnary ht1 (ComputableInLogSpace.equal hba hbb)
  exact ComputableInLogSpace.unaryCountRange hp hall

private theorem flatten_map_singleton_bool (l : List Bool) :
    (l.map fun b => [b]).flatten = l := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp [ih]

private theorem computableInLogSpace_cononToken :
    ComputableInLogSpace (fun p : ℕ × List Bool => cononToken p.2 p.1)
      (encPair encUnary encBits) encBits := by
  let encIW := encPair encUnary encBits
  have hi := ComputableInLogSpace.fst encUnary encBits
  have hw := ComputableInLogSpace.snd encUnary encBits
  have hlen := ComputableInLogSpace.bitsLength.comp hw
  have hnLeaves := computableInLogSpace_leavesBefore.comp (ComputableInLogSpace.pair hlen hw)
  have hp := ComputableInLogSpace.ite
    (ComputableInLogSpace.unaryLe hnLeaves (ComputableInLogSpace.const 1))
    (ComputableInLogSpace.const (encMid := encUnary) 0)
    (ComputableInLogSpace.unarySize
      (ComputableInLogSpace.unarySub hnLeaves (ComputableInLogSpace.const 1)))
  have ha := computableInLogSpace_leavesBefore
  have hend := computableInLogSpace_endIdx
  have hcnt := ComputableInLogSpace.unarySub
    (computableInLogSpace_leavesBefore.comp (ComputableInLogSpace.pair hend hw)) ha
  have hb := ComputableInLogSpace.unarySub (ComputableInLogSpace.unaryAdd ha hcnt)
    (ComputableInLogSpace.const 1)
  have hpar := computableInLogSpace_parIdx
  have hap := computableInLogSpace_leavesBefore.comp (ComputableInLogSpace.pair hpar hw)
  have hendp := computableInLogSpace_endIdx.comp (ComputableInLogSpace.pair hpar hw)
  have hcntp := ComputableInLogSpace.unarySub
    (computableInLogSpace_leavesBefore.comp (ComputableInLogSpace.pair hendp hw)) hap
  have hbp := ComputableInLogSpace.unarySub (ComputableInLogSpace.unaryAdd hap hcntp)
    (ComputableInLogSpace.const 1)
  have hlc := computableInLogSpace_lcpLenMSB.comp
    (ComputableInLogSpace.pair hp (ComputableInLogSpace.pair ha hb))
  have hlp := computableInLogSpace_lcpLenMSB.comp
    (ComputableInLogSpace.pair hp (ComputableInLogSpace.pair hap hbp))
  have hdiff := ComputableInLogSpace.unarySub hlc hlp
  have hlbl : ComputableInLogSpace (fun p : ℕ × List Bool =>
      let nLeaves := leavesBefore p.2 p.2.length
      let bp_ := if nLeaves ≤ 1 then 0 else (nLeaves - 1).size
      let a := leavesBefore p.2 p.1
      let b := a + (leavesBefore p.2 (endIdx p.2 p.1) - a) - 1
      let par := parIdx p.2 p.1
      let ap := leavesBefore p.2 par
      let bp := ap + (leavesBefore p.2 (endIdx p.2 par) - ap) - 1
      let lc := lcpLenMSB bp_ a b
      let lp := lcpLenMSB bp_ ap bp
      (List.range (lc - lp)).map fun r => a.testBit (bp_ - 1 - (lp + r))) encIW encBits := by
    have hr := ComputableInLogSpace.fst encUnary encIW
    have hq2 := ComputableInLogSpace.snd encUnary encIW
    have hpos := ComputableInLogSpace.unarySub
      (ComputableInLogSpace.unarySub (hp.comp hq2) (ComputableInLogSpace.const 1))
      (ComputableInLogSpace.unaryAdd (hlp.comp hq2) hr)
    have htb := ComputableInLogSpace.unaryTestBit (ha.comp hq2) hpos
    have hbit := (ComputableInLogSpace.of_finite (encIn := encBool) (encMid := encBits)
      fun b => [b]).comp htb
    exact (ComputableInLogSpace.emitRangeUnary hdiff hbit).congr_fun fun p => by
      have h := flatten_map_singleton_bool
        ((List.range (lcpLenMSB (if leavesBefore p.2 p.2.length ≤ 1 then 0
            else (leavesBefore p.2 p.2.length - 1).size)
          (leavesBefore p.2 p.1)
          (leavesBefore p.2 p.1 + (leavesBefore p.2 (endIdx p.2 p.1) -
            leavesBefore p.2 p.1) - 1) -
          lcpLenMSB (if leavesBefore p.2 p.2.length ≤ 1 then 0
            else (leavesBefore p.2 p.2.length - 1).size)
          (leavesBefore p.2 (parIdx p.2 p.1))
          (leavesBefore p.2 (parIdx p.2 p.1) +
            (leavesBefore p.2 (endIdx p.2 (parIdx p.2 p.1)) -
              leavesBefore p.2 (parIdx p.2 p.1)) - 1))).map fun r =>
          (leavesBefore p.2 p.1).testBit
            ((if leavesBefore p.2 p.2.length ≤ 1 then 0
              else (leavesBefore p.2 p.2.length - 1).size) - 1 -
              (lcpLenMSB (if leavesBefore p.2 p.2.length ≤ 1 then 0
                else (leavesBefore p.2 p.2.length - 1).size)
                (leavesBefore p.2 (parIdx p.2 p.1))
                (leavesBefore p.2 (parIdx p.2 p.1) +
                  (leavesBefore p.2 (endIdx p.2 (parIdx p.2 p.1)) -
                    leavesBefore p.2 (parIdx p.2 p.1)) - 1) + r)))
      simpa only [List.map_map, Function.comp_def, decide_eq_true_eq] using h.symm
  have hbranch1 : ComputableInLogSpace (fun p : ℕ × List Bool =>
      [true] ++ Turing.MultiTapeTM.frame (
        let nLeaves := leavesBefore p.2 p.2.length
        let bp_ := if nLeaves ≤ 1 then 0 else (nLeaves - 1).size
        let a := leavesBefore p.2 p.1
        let b := a + (leavesBefore p.2 (endIdx p.2 p.1) - a) - 1
        let par := parIdx p.2 p.1
        let ap := leavesBefore p.2 par
        let bp := ap + (leavesBefore p.2 (endIdx p.2 par) - ap) - 1
        let lc := lcpLenMSB bp_ a b
        let lp := lcpLenMSB bp_ ap bp
        (List.range (lc - lp)).map fun r => a.testBit (bp_ - 1 - (lp + r)))) encIW encBits :=
    (ComputableInLogSpace.const (encIn := encIW) (encMid := encBits) [true]).append
      (ComputableInLogSpace.frame.comp hlbl) fun _ => rfl
  have hbranch : ComputableInLogSpace (fun p : ℕ × List Bool =>
      ([true] ++ Turing.MultiTapeTM.frame (
        let nLeaves := leavesBefore p.2 p.2.length
        let bp_ := if nLeaves ≤ 1 then 0 else (nLeaves - 1).size
        let a := leavesBefore p.2 p.1
        let b := a + (leavesBefore p.2 (endIdx p.2 p.1) - a) - 1
        let par := parIdx p.2 p.1
        let ap := leavesBefore p.2 par
        let bp := ap + (leavesBefore p.2 (endIdx p.2 par) - ap) - 1
        let lc := lcpLenMSB bp_ a b
        let lp := lcpLenMSB bp_ ap bp
        (List.range (lc - lp)).map fun r => a.testBit (bp_ - 1 - (lp + r)))) ++ [true])
      encIW encBits :=
    hbranch1.append (ComputableInLogSpace.const (encIn := encIW) (encMid := encBits) [true])
      fun _ => rfl
  have hmid := ComputableInLogSpace.ite (ComputableInLogSpace.bitsGetD hw hi)
    hbranch (ComputableInLogSpace.const (encMid := encBits) [false])
  exact (ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq hi (ComputableInLogSpace.const 0))
    (ComputableInLogSpace.const (encMid := encBits) [true]) hmid).congr_fun fun p => by
    simp only [cononToken, decide_eq_true_eq]
    split_ifs <;> simp

public section

/-- **Algorithmic Lemma 10 (`lem:conon`, `arXiv:2208.12543` lines 534–557)**:
the compact sibling-distinct edge labeling `cononLabeling` is computable in logarithmic space. -/
theorem edgeLabeling_conon_logSpace :
    ComputableInLogSpace cononLabeling encOrderedTree encEdgeLabeledTree := by
  have hemit : ComputableInLogSpace
      (fun w : List Bool => ((List.range w.length).map fun i => cononToken w i).flatten)
      encBits encBits :=
    ComputableInLogSpace.emitRangeUnary ComputableInLogSpace.bitsLength
      computableInLogSpace_cononToken
  obtain ⟨t, c, k, Q, hfin, tm, htm⟩ := hemit
  refine ⟨fun T => t (encOrderedTree T), c, k, Q, hfin, tm, fun T => ?_⟩
  have h := htm (encOrderedTree T)
  change tm.ComputesInTimeAndSpace (encOrderedTreeAux T)
    (encEdgeLabeledTreeAux (cononLabeling T)) _ _
  rw [encEdgeLabeledTree_conon_eq_flatten]
  exact h

end

end Papers.arxiv_2208_12543
