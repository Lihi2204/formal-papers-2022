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

public import Papers.arxiv_2208_12543.XSLPMachineBlockGenUniv
public import Papers.arxiv_2208_12543.XSLPMachineRedDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Structural Helpers for Lemma `lem:regular-reduction`

Provides Dyck subtree navigation lemmas, the unified root-to-node stack-chunk invariant
`StackChunksOk`, the telescoping stack-length lemma for `guidedEntry`, child-assignment gluing
`glueChildren`, and domain/tree utilities shared by the forward (`XSLPMachineRedFwd.lean`) and
backward (`XSLPMachineRed.lean`) correctness proofs of Lemma `lem:regular-reduction`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity

/-! ### Part 1: Dyck subtree navigation helpers -/

public theorem encOrderedTreeAux_len_ge_two (T : OrderedTree) :
    2 ≤ (encOrderedTreeAux T).length := by
  cases T with
  | node cs => simp [encOrderedTreeAux_node]

public theorem encOrderedTreeAux_head_true (T : OrderedTree) :
    (encOrderedTreeAux T)[0]? = some true := by
  cases T with
  | node cs => simp [encOrderedTreeAux_node]

public theorem dyckIsNode_subtree (pre suf : List Bool) (T : OrderedTree) :
    dyckIsNode (pre ++ encOrderedTreeAux T ++ suf) pre.length = true := by
  simp only [dyckIsNode_eq]
  rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_append_left (by have := encOrderedTreeAux_len_ge_two T; omega),
    encOrderedTreeAux_head_true]
  rfl

private theorem list_split_at {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l = l.take i ++ [l[i]] ++ l.drop (i + 1) := by
  conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi]
  simp

private theorem orderedTree_sizeOf_child {cs : List OrderedTree} {i : ℕ} (hi : i < cs.length) :
    sizeOf cs[i] < sizeOf (OrderedTree.node cs) := by
  have hmem : sizeOf cs[i] < sizeOf cs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
  simp only [OrderedTree.node.sizeOf_spec]
  omega

public theorem encOrderedTree_apply (T : OrderedTree) :
    encOrderedTree T = encOrderedTreeAux T := rfl

public theorem dyckIsLeaf_subtree (pre suf : List Bool) (cs : List OrderedTree) :
    dyckIsLeaf (pre ++ encOrderedTreeAux (.node cs) ++ suf) pre.length = decide (cs = []) := by
  simp only [dyckIsLeaf_eq]
  cases cs with
  | nil =>
    have h0 : (pre ++ encOrderedTreeAux (.node []) ++ suf)[pre.length]? = some true := by
      rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_append_left (by have := encOrderedTreeAux_len_ge_two (.node []); omega),
        encOrderedTreeAux_head_true]
    have h1 : (pre ++ encOrderedTreeAux (.node []) ++ suf)[pre.length + 1]? = some false := by
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_succ _),
        show pre.length + 1 - pre.length = 1 by omega]
      simp [encOrderedTreeAux_node]
    rw [h0, h1]; rfl
  | cons c cs' =>
    have h0 : (pre ++ encOrderedTreeAux (.node (c :: cs')) ++ suf)[pre.length]? = some true := by
      rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_append_left (by
          have := encOrderedTreeAux_len_ge_two (.node (c :: cs')); omega),
        encOrderedTreeAux_head_true]
    have h1 : (pre ++ encOrderedTreeAux (.node (c :: cs')) ++ suf)[pre.length + 1]? =
        some true := by
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_succ _),
        show pre.length + 1 - pre.length = 1 by omega]
      simp only [encOrderedTreeAux_node, List.flatMap_cons, List.cons_append,
        List.getElem?_cons_succ]
      rw [List.append_assoc, List.append_assoc,
        List.getElem?_append_left (by have := encOrderedTreeAux_len_ge_two c; omega),
        encOrderedTreeAux_head_true]
    rw [h0, h1]; rfl

private theorem exists_dyckLeaf_aux : ∀ (T : OrderedTree) (pre suf : List Bool),
    ∃ ℓ, pre.length ≤ ℓ ∧ ℓ < pre.length + (encOrderedTreeAux T).length ∧
      dyckIsNode (pre ++ encOrderedTreeAux T ++ suf) ℓ = true ∧
      dyckIsLeaf (pre ++ encOrderedTreeAux T ++ suf) ℓ = true
  | .node [], pre, suf =>
    ⟨pre.length, le_rfl, by have := encOrderedTreeAux_len_ge_two (.node []); omega,
      dyckIsNode_subtree pre suf (.node []), by rw [dyckIsLeaf_subtree]; rfl⟩
  | .node (c :: cs'), pre, suf => by
    have hrew : pre ++ encOrderedTreeAux (.node (c :: cs')) ++ suf =
        (pre ++ [true]) ++ encOrderedTreeAux c ++ (cs'.flatMap encOrderedTreeAux ++ [false] ++
          suf) := by
      simp [encOrderedTreeAux_node, List.append_assoc]
    obtain ⟨ℓ, hlo, hhi, hn, hl⟩ := exists_dyckLeaf_aux c (pre ++ [true])
      (cs'.flatMap encOrderedTreeAux ++ [false] ++ suf)
    rw [← hrew] at hn hl
    have hlen : (encOrderedTreeAux (.node (c :: cs'))).length =
        (encOrderedTreeAux c).length + (cs'.flatMap encOrderedTreeAux).length + 2 := by
      simp [encOrderedTreeAux_node]; omega
    simp only [List.length_append, List.length_singleton] at hlo hhi
    exact ⟨ℓ, by omega, by omega, hn, hl⟩

public theorem exists_dyckLeaf (T : OrderedTree) :
    ∃ ℓ < (encOrderedTree T).length,
      dyckIsNode (encOrderedTree T) ℓ = true ∧ dyckIsLeaf (encOrderedTree T) ℓ = true := by
  obtain ⟨ℓ, _, hhi, hn, hl⟩ := exists_dyckLeaf_aux T [] []
  refine ⟨ℓ, ?_, ?_, ?_⟩
  · simpa [encOrderedTree_apply] using hhi
  · simpa [encOrderedTree_apply] using hn
  · simpa [encOrderedTree_apply] using hl

public theorem encOrderedTreeAux_split_child (pre suf : List Bool) (cs : List OrderedTree)
    (i : ℕ) (hi : i < cs.length) :
    pre ++ encOrderedTreeAux (.node cs) ++ suf =
      (pre ++ [true] ++ (cs.take i).flatMap encOrderedTreeAux) ++
      encOrderedTreeAux cs[i] ++
      ((cs.drop (i + 1)).flatMap encOrderedTreeAux ++ [false] ++ suf) := by
  have hsp := congrArg (List.flatMap encOrderedTreeAux) (list_split_at cs hi)
  simp only [List.flatMap_append, List.flatMap_singleton] at hsp
  simp only [encOrderedTreeAux_node, hsp]
  simp [List.append_assoc]

public theorem dyck_child_find :
    ∀ (cs : List OrderedTree) (p0 _s0 : List Bool) (p : ℕ),
      p0.length ≤ p → p < p0.length + (cs.flatMap encOrderedTreeAux).length →
      ∃ (i : ℕ) (hi : i < cs.length),
        p0.length + ((cs.take i).flatMap encOrderedTreeAux).length ≤ p ∧
        p < p0.length + ((cs.take i).flatMap encOrderedTreeAux).length +
          (encOrderedTreeAux cs[i]).length
  | [], _, _, _, hlo, hhi => by simp at hhi; omega
  | c :: cs', p0, s0, p, hlo, hhi => by
    simp only [List.flatMap_cons, List.length_append] at hhi
    by_cases hlt : p < p0.length + (encOrderedTreeAux c).length
    · exact ⟨0, Nat.succ_pos _, by simp [hlo], by simpa using hlt⟩
    · obtain ⟨j, hj, h1, h2⟩ := dyck_child_find cs' (p0 ++ encOrderedTreeAux c) s0 p
        (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
      simp only [List.length_append] at h1 h2
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_, ?_⟩
      · simpa [List.take_succ_cons, List.flatMap_cons, List.length_append, Nat.add_assoc] using h1
      · simpa [List.take_succ_cons, List.flatMap_cons, List.length_append, Nat.add_assoc] using h2

private theorem dyckMatchClose_lt_of_inner_node :
    ∀ (T : OrderedTree) (pre suf : List Bool) (p : ℕ),
      pre.length < p → p < pre.length + (encOrderedTreeAux T).length - 1 →
      dyckIsNode (pre ++ encOrderedTreeAux T ++ suf) p = true →
      dyckMatchClose (pre ++ encOrderedTreeAux T ++ suf) p <
        dyckMatchClose (pre ++ encOrderedTreeAux T ++ suf) pre.length
  | .node cs, pre, suf, p, hlo, hhi, hnode => by
    set w := pre ++ encOrderedTreeAux (.node cs) ++ suf
    have hlen : (encOrderedTreeAux (.node cs)).length =
        (cs.flatMap encOrderedTreeAux).length + 2 := by
      simp [encOrderedTreeAux_node]
    obtain ⟨i, hi, h1, h2⟩ := dyck_child_find cs (pre ++ [true]) ([false] ++ suf) p
      (by simp only [List.length_append, List.length_singleton]; omega)
      (by simp only [List.length_append, List.length_singleton]; omega)
    simp only [List.length_append, List.length_singleton] at h1 h2
    set pre_i := pre ++ [true] ++ (cs.take i).flatMap encOrderedTreeAux
    set suf_i := (cs.drop (i + 1)).flatMap encOrderedTreeAux ++ [false] ++ suf
    have hw_i : w = pre_i ++ encOrderedTreeAux cs[i] ++ suf_i :=
      encOrderedTreeAux_split_child pre suf cs i hi
    have hpre_i_len : pre_i.length =
        pre.length + 1 + ((cs.take i).flatMap encOrderedTreeAux).length := by
      simp only [pre_i, List.length_append, List.length_singleton]
    have hclose_v := dyckMatchClose_subtree pre suf (.node cs)
    have hclose_i : dyckMatchClose w pre_i.length =
        pre_i.length + (encOrderedTreeAux cs[i]).length - 1 := by
      rw [hw_i]; exact dyckMatchClose_subtree pre_i suf_i cs[i]
    have hsub_le : ((cs.take i).flatMap encOrderedTreeAux).length +
        (encOrderedTreeAux cs[i]).length ≤ (cs.flatMap encOrderedTreeAux).length := by
      have hsp := congrArg (fun l => (l.flatMap encOrderedTreeAux).length) (list_split_at cs hi)
      simp only [List.flatMap_append, List.flatMap_singleton, List.length_append] at hsp
      omega
    have hlt_outer : dyckMatchClose w pre_i.length < dyckMatchClose w pre.length := by
      rw [hclose_i, hclose_v]; omega
    by_cases hp_eq : p = pre_i.length
    · rwa [hp_eq]
    · have hp_lt_close : p < pre_i.length + (encOrderedTreeAux cs[i]).length - 1 := by
        by_contra hge
        have hpeq : p = pre_i.length + (encOrderedTreeAux cs[i]).length - 1 := by omega
        have hlast : w[p]? = some false := by
          rw [hw_i, List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left (by omega)]
          have hsub : p - pre_i.length = (encOrderedTreeAux cs[i]).length - 1 := by omega
          rw [hsub]
          cases hci : cs[i] with
          | node cs2 =>
            simp only [encOrderedTreeAux_node]
            have h1' : (true :: (cs2.flatMap encOrderedTreeAux ++ [false])).length - 1 =
                (cs2.flatMap encOrderedTreeAux).length + 1 := by simp
            rw [h1', List.getElem?_cons_succ, List.getElem?_append_right le_rfl, Nat.sub_self]
            rfl
        simp only [dyckIsNode_eq] at hnode; rw [hlast] at hnode; cases hnode
      have hrec := dyckMatchClose_lt_of_inner_node cs[i] pre_i suf_i p (by omega) hp_lt_close
        (by rwa [← hw_i])
      rw [← hw_i] at hrec
      exact hrec.trans hlt_outer
termination_by T => sizeOf T
decreasing_by exact orderedTree_sizeOf_child hi

public theorem dyckIsProperAnc_trans {T : OrderedTree} {a b c : ℕ}
    (ha : a < (encOrderedTree T).length) (hna : dyckIsNode (encOrderedTree T) a = true)
    (hnb : dyckIsNode (encOrderedTree T) b = true)
    (hab : dyckIsProperAnc (encOrderedTree T) a b = true)
    (hbc : dyckIsProperAnc (encOrderedTree T) b c = true) :
    dyckIsProperAnc (encOrderedTree T) a c = true := by
  set w := encOrderedTree T
  simp only [dyckIsProperAnc_eq, decide_eq_true_eq] at hab hbc ⊢
  obtain ⟨sub, pre, suf, hpre, hw, _, _⟩ := dyck_node_decomp T [] [] a (Nat.zero_le _)
    (by simpa [w, encOrderedTree_apply] using ha) (by simpa [w, encOrderedTree_apply] using hna)
  have hw' : w = pre ++ encOrderedTreeAux sub ++ suf := by
    simpa [w, encOrderedTree_apply] using hw
  have hmc : dyckMatchClose w a = pre.length + (encOrderedTreeAux sub).length - 1 := by
    rw [← hpre, hw']; exact dyckMatchClose_subtree pre suf sub
  have hlt := dyckMatchClose_lt_of_inner_node sub pre suf b (by omega) (by omega) (by rwa [← hw'])
  rw [← hw', hpre] at hlt
  omega

private theorem dyckParent_properAnc_aux {w : List Bool} :
    ∀ (S : OrderedTree) (pre suf : List Bool) (p : ℕ),
      w = pre ++ encOrderedTreeAux S ++ suf →
      pre.length < p → p < pre.length + (encOrderedTreeAux S).length - 1 →
      dyckIsNode w p = true →
      dyckIsProperAnc w (dyckParent w p) p = true
  | .node cs, pre, suf, p, hw, hlo, hhi, hnp => by
    have hlen : (encOrderedTreeAux (.node cs)).length =
        (cs.flatMap encOrderedTreeAux).length + 2 := by
      simp [encOrderedTreeAux_node]
    obtain ⟨i, hi, h1, h2⟩ := dyck_child_find cs (pre ++ [true]) ([false] ++ suf) p
      (by simp only [List.length_append, List.length_singleton]; omega)
      (by simp only [List.length_append, List.length_singleton]; omega)
    simp only [List.length_append, List.length_singleton] at h1 h2
    set pre_i := pre ++ [true] ++ (cs.take i).flatMap encOrderedTreeAux
    set suf_i := (cs.drop (i + 1)).flatMap encOrderedTreeAux ++ [false] ++ suf
    have hw_i : w = pre_i ++ encOrderedTreeAux cs[i] ++ suf_i := by
      rw [hw]; exact encOrderedTreeAux_split_child pre suf cs i hi
    have hpre_i_len : pre_i.length =
        pre.length + 1 + ((cs.take i).flatMap encOrderedTreeAux).length := by
      simp only [pre_i, List.length_append, List.length_singleton]
    by_cases hp_eq : p = pre_i.length
    · have hpar := (dyckParent_childIdx_subtree pre suf cs i hi).1
      rw [← hw] at hpar
      have hpar' : dyckParent w p = pre.length := by rw [hp_eq, hpre_i_len]; exact hpar
      have hmc : dyckMatchClose w pre.length =
          pre.length + (encOrderedTreeAux (.node cs)).length - 1 := by
        rw [hw]; exact dyckMatchClose_subtree pre suf (.node cs)
      simp only [dyckIsProperAnc_eq, hpar', hmc, decide_eq_true_eq]
      omega
    · have hp_lt_c : p < pre_i.length + (encOrderedTreeAux cs[i]).length - 1 := by
        by_contra hge
        have hpeq : p = pre_i.length + (encOrderedTreeAux cs[i]).length - 1 := by omega
        have hlast : w[p]? = some false := by
          rw [hw_i, List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left (by omega)]
          have hsub : p - pre_i.length = (encOrderedTreeAux cs[i]).length - 1 := by omega
          rw [hsub]
          cases hci : cs[i] with
          | node cs2 =>
            simp only [encOrderedTreeAux_node]
            have h1' : (true :: (cs2.flatMap encOrderedTreeAux ++ [false])).length - 1 =
                (cs2.flatMap encOrderedTreeAux).length + 1 := by simp
            rw [h1', List.getElem?_cons_succ, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        simp only [dyckIsNode_eq] at hnp; rw [hlast] at hnp; cases hnp
      exact dyckParent_properAnc_aux cs[i] pre_i suf_i p hw_i (by omega) hp_lt_c hnp
termination_by S => sizeOf S
decreasing_by exact orderedTree_sizeOf_child hi

public theorem dyckParent_properAnc {T : OrderedTree} {v : ℕ}
    (hv : v < (encOrderedTree T).length) (hn : dyckIsNode (encOrderedTree T) v = true)
    (hne0 : v ≠ 0) :
    dyckIsProperAnc (encOrderedTree T) (dyckParent (encOrderedTree T) v) v = true := by
  set w := encOrderedTree T
  have hw_eq : w = encOrderedTreeAux T := encOrderedTree_apply T
  have hlt_close : v < (encOrderedTreeAux T).length - 1 := by
    by_contra hge
    have hveq : v = (encOrderedTreeAux T).length - 1 := by
      rw [hw_eq] at hv; omega
    have hlast : w[v]? = some false := by
      rw [hw_eq, hveq]
      cases T with
      | node cs =>
        simp only [encOrderedTreeAux_node]
        have h1' : (true :: (cs.flatMap encOrderedTreeAux ++ [false])).length - 1 =
            (cs.flatMap encOrderedTreeAux).length + 1 := by simp
        rw [h1', List.getElem?_cons_succ, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    simp only [dyckIsNode_eq] at hn; rw [hlast] at hn; cases hn
  exact dyckParent_properAnc_aux T [] [] v (by simp [hw_eq]) (by simp; omega)
    (by simp; omega) hn

public theorem dyckIsProperAnc_child_iff {T₀ : OrderedTree} {pre suf : List Bool}
    {cs : List OrderedTree} (hw : encOrderedTree T₀ = pre ++ encOrderedTreeAux (.node cs) ++ suf)
    {i : ℕ} (hi : i < cs.length) {u : ℕ} (hu : u < (encOrderedTree T₀).length)
    (hnu : dyckIsNode (encOrderedTree T₀) u = true) :
    let w := encOrderedTree T₀
    let v := pre.length
    let vi := pre.length + 1 + ((cs.take i).flatMap encOrderedTreeAux).length
    dyckIsProperAnc w u vi = true ↔ u = v ∨ dyckIsProperAnc w u v = true := by
  intro w v vi
  have hlen : (encOrderedTreeAux (.node cs)).length =
      (cs.flatMap encOrderedTreeAux).length + 2 := by
    simp [encOrderedTreeAux_node]
  have hsub_le : ((cs.take i).flatMap encOrderedTreeAux).length +
      (encOrderedTreeAux cs[i]).length ≤ (cs.flatMap encOrderedTreeAux).length := by
    have hsp := congrArg (fun l => (l.flatMap encOrderedTreeAux).length) (list_split_at cs hi)
    simp only [List.flatMap_append, List.flatMap_singleton, List.length_append] at hsp
    omega
  have hci_ge : 2 ≤ (encOrderedTreeAux cs[i]).length := encOrderedTreeAux_len_ge_two cs[i]
  have hmc_v : dyckMatchClose w v = v + (encOrderedTreeAux (.node cs)).length - 1 := by
    dsimp only [w, v]; rw [hw]; exact dyckMatchClose_subtree pre suf (.node cs)
  have hvi_anc : dyckIsProperAnc w v vi = true := by
    simp only [dyckIsProperAnc_eq, hmc_v, decide_eq_true_eq]; dsimp only [v, vi]; omega
  have hnv : dyckIsNode w v = true := by
    dsimp only [w, v]; rw [hw]; exact dyckIsNode_subtree pre suf (.node cs)
  have hv_lt : v < w.length := by
    dsimp only [w, v]; rw [hw]; simp only [List.length_append]; omega
  have hpar_vi : dyckParent w vi = v := by
    have h := (dyckParent_childIdx_subtree pre suf cs i hi).1
    dsimp only [w, v, vi]; rw [hw]; exact h
  have hvi_lt : vi < w.length := by
    dsimp only [w, vi]; rw [hw]; simp only [List.length_append]; omega
  have hnvi : dyckIsNode w vi = true := by
    have hw_i : w = (pre ++ [true] ++ (cs.take i).flatMap encOrderedTreeAux) ++
        encOrderedTreeAux cs[i] ++
        ((cs.drop (i + 1)).flatMap encOrderedTreeAux ++ [false] ++ suf) := by
      dsimp only [w]; rw [hw]; exact encOrderedTreeAux_split_child pre suf cs i hi
    have h := dyckIsNode_subtree (pre ++ [true] ++ (cs.take i).flatMap encOrderedTreeAux)
      ((cs.drop (i + 1)).flatMap encOrderedTreeAux ++ [false] ++ suf) cs[i]
    rw [← hw_i] at h
    have hlen_eq : (pre ++ [true] ++ (cs.take i).flatMap encOrderedTreeAux).length = vi := by
      simp [vi]; omega
    rwa [hlen_eq] at h
  constructor
  · intro hanc
    obtain ⟨m, hm1, hiter⟩ := dyckIsProperAnc_implies_parent_iter T₀ u vi hu hvi_lt hnu hnvi hanc
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Function.iterate_succ_apply] at hiter
    change (dyckParent w)^[m'] (dyckParent w vi) = u at hiter
    rw [hpar_vi] at hiter
    have hiter_anc : ∀ (r x : ℕ), x < w.length → dyckIsNode w x = true →
        (dyckParent w)^[r] x = u → u = x ∨ dyckIsProperAnc w u x = true := by
      intro r; induction r with
      | zero => intro x _ _ hx; exact Or.inl hx.symm
      | succ r ih =>
        intro x hx hnx hstep
        rw [Function.iterate_succ_apply] at hstep
        by_cases hx0 : x = 0
        · subst hx0
          have hp0 : dyckParent w 0 = 0 := by simp [dyckParent_eq]
          rw [hp0] at hstep
          rcases ih 0 hx hnx hstep with rfl | hbad
          · exact Or.inl rfl
          · simp [dyckIsProperAnc_eq] at hbad
        · have hpx_anc := dyckParent_properAnc hx hnx hx0
          have hpx_v := (dyckParent_valid_and_depth T₀).1 x hx hnx
          have hpx_lt : dyckParent w x < w.length := by
            have : dyckParent w x < x := by
              simp only [dyckIsProperAnc_eq, decide_eq_true_eq] at hpx_anc; exact hpx_anc.1
            omega
          rcases ih (dyckParent w x) hpx_lt hpx_v.2.1 hstep with rfl | hrec
          · exact Or.inr hpx_anc
          · exact Or.inr (dyckIsProperAnc_trans hu hnu hpx_v.2.1 hrec hpx_anc)
    exact hiter_anc m' v hv_lt hnv hiter
  · rintro (rfl | hanc)
    · exact hvi_anc
    · exact dyckIsProperAnc_trans hu hnu hnv hanc hvi_anc

/-! ### Part 2: Stack-chunk invariant `StackChunksOk` and `guidedEntry` telescoping -/

/-- Exact root-to-`v` stack-chunk invariant relating the accumulated AROSM stack `stk` to the
`DomTuple` values on `{proper ancestors of (v, 0)} ∪ {(v, 0)}`. -/
@[expose] public def StackChunksOk (w : List Bool) (K : ℕ) (val : ℕ → DomTuple) (v : ℕ)
    (stk : List Bool) : Prop :=
  (∀ u1, redIsVertex w K u1 = true →
    (u1 = redVId K v 0 ∨ (redVNode K u1 = v ∧ 1 ≤ redVSlot K u1) ∨
      dyckIsProperAnc w (redVNode K u1) v = true) →
    (val u1).stackLen ≤ stk.length) ∧
  ∀ p < stk.length,
    stk.getD p false = true ↔
      ∀ u1, redIsVertex w K u1 = true →
        (u1 = redVId K v 0 ∨ (redVNode K u1 = v ∧ 1 ≤ redVSlot K u1) ∨
          dyckIsProperAnc w (redVNode K u1) v = true) →
        let qw := val u1
        let len := pushLen qw.push
        qw.stackLen - len ≤ p → p < qw.stackLen →
        pushBit qw.push (p - (qw.stackLen - len)) = true

public theorem stackChunksOk_root {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {n S K : ℕ} {w : List Bool} {val : ℕ → DomTuple}
    (h0 : val (redVId K 0 0) = redInitDom M n S) :
    StackChunksOk w K val 0 [] := by
  refine ⟨fun u1 hu1 hanc => ?_, fun p hp => by simp at hp⟩
  have h1 := redIsVertex_iff.1 hu1
  rcases hanc with rfl | ⟨hn, hs⟩ | hpa
  · simp [h0, redInitDom_eq]
  · rcases h1.2.2 with hne0 | hs0
    · exact absurd hn hne0
    · omega
  · simp [dyckIsProperAnc_eq] at hpa

/-- Slot ordering along the incoming subdivided path of a non-root node `v_i`:
`1, 2, ..., 3 * K, 0`. -/
@[expose] public def redChildSlot (K : ℕ) (j : Fin (3 * K + 1)) : ℕ :=
  if j.1 < 3 * K then j.1 + 1 else 0

public theorem redChildSlot_eq (K : ℕ) (j : Fin (3 * K + 1)) :
    redChildSlot K j = (if j.1 < 3 * K then j.1 + 1 else 0) := rfl

public theorem redChildSlot_lt (K : ℕ) (j : Fin (3 * K + 1)) :
    redChildSlot K j < redSlotCount K := by
  unfold redChildSlot; simp only [redSlotCount_eq]; split_ifs <;> omega

public theorem redChildSlot_surj (K s : ℕ) (hs : s < redSlotCount K) :
    ∃ j : Fin (3 * K + 1), redChildSlot K j = s := by
  simp only [redSlotCount_eq] at hs
  by_cases hs0 : s = 0
  · exact ⟨⟨3 * K, by omega⟩, by simp [redChildSlot, hs0]⟩
  · exact ⟨⟨s - 1, by omega⟩, by
      simp only [redChildSlot]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; omega⟩

public theorem stackChunksOk_extend_child {T₀ : OrderedTree} {pre suf : List Bool}
    {cs : List OrderedTree} (hw : encOrderedTree T₀ = pre ++ encOrderedTreeAux (.node cs) ++ suf)
    {i : ℕ} (hi : i < cs.length) {K : ℕ} {val : ℕ → DomTuple} {stk : List Bool}
    (hok : StackChunksOk (encOrderedTree T₀) K val pre.length stk)
    (htele : ∀ j : Fin (3 * K + 1),
      let vi := pre.length + 1 + ((cs.take i).flatMap encOrderedTreeAux).length
      (val (redVId K vi (redChildSlot K j))).stackLen =
        (if _h0 : j.1 = 0 then stk.length
         else (val (redVId K vi (redChildSlot K ⟨j.1 - 1, by omega⟩))).stackLen) +
          pushLen (val (redVId K vi (redChildSlot K j))).push) :
    let vi := pre.length + 1 + ((cs.take i).flatMap encOrderedTreeAux).length
    let chunks := List.ofFn fun j : Fin (3 * K + 1) =>
      decPush (val (redVId K vi (redChildSlot K j))).push
    StackChunksOk (encOrderedTree T₀) K val vi (stk ++ chunks.flatten) := by
  intro vi chunks
  set w := encOrderedTree T₀
  have hchunks_len : chunks.length = 3 * K + 1 := List.length_ofFn
  have hchunks_get : ∀ (m : ℕ) (hm : m < chunks.length),
      chunks[m] = decPush (val (redVId K vi (redChildSlot K ⟨m, by omega⟩))).push := by
    intro m hm; simp only [chunks, List.getElem_ofFn]
  have hprefix_len : ∀ m (hm : m ≤ 3 * K + 1),
      stk.length + (chunks.take m).flatten.length =
        if _h0 : m = 0 then stk.length
        else (val (redVId K vi (redChildSlot K ⟨m - 1, by omega⟩))).stackLen := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hmlt : m < chunks.length := by omega
      have htake : chunks.take (m + 1) = chunks.take m ++ [chunks[m]] :=
        List.take_succ_eq_append_getElem hmlt
      rw [htake, List.flatten_append, List.flatten_singleton, List.length_append, ← Nat.add_assoc,
        ih (by omega), hchunks_get m hmlt, decPush_length]
      have ht := htele ⟨m, by omega⟩
      dsimp only [vi] at ht ⊢
      by_cases hm0 : m = 0
      · subst hm0; simpa using ht.symm
      · simp only [hm0, ↓reduceDIte, Nat.add_sub_cancel] at ht ⊢
        exact ht.symm
  have hanc_split : ∀ u1, redIsVertex w K u1 = true →
      ((u1 = redVId K vi 0 ∨ (redVNode K u1 = vi ∧ 1 ≤ redVSlot K u1) ∨
        dyckIsProperAnc w (redVNode K u1) vi = true) ↔
      (u1 = redVId K pre.length 0 ∨ (redVNode K u1 = pre.length ∧ 1 ≤ redVSlot K u1) ∨
        dyckIsProperAnc w (redVNode K u1) pre.length = true) ∨
      ∃ j : Fin (3 * K + 1), u1 = redVId K vi (redChildSlot K j)) := by
    intro u1 hu1
    have hu1' := redIsVertex_iff.1 hu1
    have hu1_lt : redVNode K u1 < w.length := redVNode_lt_of_lt_redMaxV hu1'.1
    have hiff := dyckIsProperAnc_child_iff hw hi hu1_lt hu1'.2.1
    dsimp only [w, vi] at hiff ⊢
    constructor
    · rintro (rfl | ⟨hn, hs⟩ | hpa)
      · exact Or.inr ⟨⟨3 * K, by omega⟩, by simp [redChildSlot]⟩
      · obtain ⟨j, hj⟩ := redChildSlot_surj K (redVSlot K u1) (redVSlot_lt K u1)
        exact Or.inr ⟨j, by rw [hj, ← hn, redVId_decomp]⟩
      · rw [hiff] at hpa
        rcases hpa with heq | hpa'
        · by_cases hs0 : redVSlot K u1 = 0
          · exact Or.inl (Or.inl (by rw [← hs0, ← heq, redVId_decomp]))
          · exact Or.inl (Or.inr (Or.inl ⟨heq, by omega⟩))
        · exact Or.inl (Or.inr (Or.inr hpa'))
    · rintro (hold | ⟨j, rfl⟩)
      · rcases hold with rfl | ⟨hn, _⟩ | hpa
        · refine Or.inr (Or.inr (hiff.mpr (Or.inl ?_)))
          exact redVNode_redVId (redSlotCount_pos K)
        · exact Or.inr (Or.inr (hiff.mpr (Or.inl hn)))
        · exact Or.inr (Or.inr (hiff.mpr (Or.inr hpa)))
      · have hs := redChildSlot_lt K j
        by_cases hj : j.1 < 3 * K
        · refine Or.inr (Or.inl ⟨redVNode_redVId hs, ?_⟩)
          rw [redVSlot_redVId hs]; simp [redChildSlot, hj]
        · exact Or.inl (by simp [redChildSlot, hj])
  refine ⟨fun u1 hu1 hanc => ?_, fun p hp => ?_⟩
  · rw [hanc_split u1 hu1] at hanc
    rcases hanc with hold | ⟨j, rfl⟩
    · have h1 := hok.1 u1 hu1 hold
      simp only [List.length_append]; omega
    · have h1 := hprefix_len (j.1 + 1) (by omega)
      simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta] at h1
      have hle : (chunks.take (j.1 + 1)).flatten.length ≤ chunks.flatten.length := by
        have hsp := congrArg (fun l => l.flatten.length) (List.take_append_drop (j.1 + 1) chunks)
        simp only [List.flatten_append, List.length_append] at hsp
        omega
      simp only [List.length_append]; omega
  · rw [relF_chunks_iff p stk chunks hp]
    constructor
    · rintro ⟨hpre, hall⟩ u1 hu1 hanc
      dsimp only
      intro hlo hhi
      rw [hanc_split u1 hu1] at hanc
      rcases hanc with hold | ⟨j, rfl⟩
      · have hp_stk : p < stk.length := lt_of_lt_of_le hhi (hok.1 u1 hu1 hold)
        exact ((hok.2 p hp_stk).mp (hpre hp_stk)) u1 hu1 hold hlo hhi
      · have hdj := hprefix_len (j.1 + 1) (by omega)
        simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta] at hdj
        have hj_lt : j.1 < chunks.length := by omega
        have hch := hall j.1 hj_lt
        have hch_eq : chunks[j.1] = decPush (val (redVId K vi (redChildSlot K j))).push := by
          simpa [Fin.eta] using hchunks_get j.1 hj_lt
        dsimp only at hch
        rw [hdj, hch_eq, decPush_length] at hch
        have hbit := hch hlo hhi
        have hidx_lt : p - ((val (redVId K vi (redChildSlot K j))).stackLen -
            pushLen (val (redVId K vi (redChildSlot K j))).push) <
            pushLen (val (redVId K vi (redChildSlot K j))).push := by omega
        rw [List.getElem?_eq_getElem (by rw [decPush_length]; exact hidx_lt)] at hbit
        have hbit' := Option.some.inj hbit
        simpa [decPush_eq] using hbit'
    · intro hall
      refine ⟨fun hp_stk => (hok.2 p hp_stk).mpr fun u1 hu1 hold => by
          dsimp only; intro hlo hhi
          exact hall u1 hu1 ((hanc_split u1 hu1).mpr (Or.inl hold)) hlo hhi,
        fun idx hidx => ?_⟩
      dsimp only
      intro hlo hhi
      have hidx_lt : idx < 3 * K + 1 := by omega
      let j : Fin (3 * K + 1) := ⟨idx, hidx_lt⟩
      have hdj := hprefix_len (idx + 1) (by omega)
      simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at hdj
      have hch_eq : chunks[idx] = decPush (val (redVId K vi (redChildSlot K j))).push :=
        hchunks_get idx hidx
      rw [hdj] at hlo hhi ⊢
      rw [hch_eq, decPush_length] at hlo
      rw [hch_eq, decPush_length]
      have hvi_lt : vi < w.length := by
        have hlen : (encOrderedTreeAux (.node cs)).length =
            (cs.flatMap encOrderedTreeAux).length + 2 := by simp [encOrderedTreeAux_node]
        have hsub_le : ((cs.take i).flatMap encOrderedTreeAux).length +
            (encOrderedTreeAux cs[i]).length ≤ (cs.flatMap encOrderedTreeAux).length := by
          have hsp := congrArg (fun l => (l.flatMap encOrderedTreeAux).length) (list_split_at cs hi)
          simp only [List.flatMap_append, List.flatMap_singleton, List.length_append] at hsp
          omega
        have := encOrderedTreeAux_len_ge_two cs[i]
        rw [hw]; dsimp only [vi]; simp only [List.length_append]; omega
      have hnvi : dyckIsNode w vi = true := by
        have hw_i : w = (pre ++ [true] ++ (cs.take i).flatMap encOrderedTreeAux) ++
            encOrderedTreeAux cs[i] ++
            ((cs.drop (i + 1)).flatMap encOrderedTreeAux ++ [false] ++ suf) := by
          rw [hw]; exact encOrderedTreeAux_split_child pre suf cs i hi
        have h := dyckIsNode_subtree (pre ++ [true] ++ (cs.take i).flatMap encOrderedTreeAux)
          ((cs.drop (i + 1)).flatMap encOrderedTreeAux ++ [false] ++ suf) cs[i]
        rw [← hw_i] at h
        have hlen_eq : (pre ++ [true] ++ (cs.take i).flatMap encOrderedTreeAux).length = vi := by
          simp [vi]; omega
        rwa [hlen_eq] at h
      have hv_vert : redIsVertex w K (redVId K vi (redChildSlot K j)) = true :=
        redIsVertex_redVId hvi_lt (redChildSlot_lt K j) hnvi (Or.inl (by dsimp only [vi]; omega))
      have hbit := hall (redVId K vi (redChildSlot K j)) hv_vert
        ((hanc_split _ hv_vert).mpr (Or.inr ⟨j, rfl⟩)) hlo hhi
      have hidx2 : p - ((val (redVId K vi (redChildSlot K j))).stackLen -
          pushLen (val (redVId K vi (redChildSlot K j))).push) <
          (decPush (val (redVId K vi (redChildSlot K j))).push).length := by
        rw [decPush_length]
        change (val (redVId K vi (redChildSlot K j))).stackLen -
          pushLen (val (redVId K vi (redChildSlot K j))).push ≤ p at hlo
        change p < (val (redVId K vi (redChildSlot K j))).stackLen at hhi
        omega
      rw [List.getElem?_eq_getElem hidx2]
      congr 1
      simpa [decPush_eq] using hbit

/-- Exact `guidedStep` stack-length and push-length invariant (independent of `j` on `cur`). -/
private theorem guidedStep_cur_and_snap_inv {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S B Ncfg L j nU0 d0 r : ℕ)
    (q : DomTuple) (_hj : 1 ≤ j) :
    ∀ m,
      let init : GuidedState :=
        ((q.cfg, (0, (0, (0, (q.alt, q.pol))))),
         ((q.cfg, (1, (nU0, (d0, (q.alt, q.pol))))), (false, true)))
      let s := (guidedStep M input S B Ncfg L j nU0 d0 r)^[m] init
      let s0 := (guidedStep M input S B Ncfg L 1 nU0 d0 r)^[m] init
      s.1 = s0.1 ∧ s.2.2 = s0.2.2 ∧
      1 ≤ s.2.1.2.1 ∧
      s.2.1.2.2.2.1 = d0 + min s.1.2.2.2.1 (j * L) ∧
      pushLen s.2.1.2.1 = min s.1.2.2.2.1 (j * L) - min s.1.2.2.2.1 ((j - 1) * L) := by
  intro m; induction m with
  | zero =>
    refine ⟨rfl, rfl, le_rfl, by simp, by simp [pushLen_eq]⟩
  | succ m ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set init : GuidedState :=
      ((q.cfg, (0, (0, (0, (q.alt, q.pol))))),
       ((q.cfg, (1, (nU0, (d0, (q.alt, q.pol))))), (false, true)))
    set s := (guidedStep M input S B Ncfg L j nU0 d0 r)^[m] init
    set s0 := (guidedStep M input S B Ncfg L 1 nU0 d0 r)^[m] init
    obtain ⟨hcur, hfl, hp1, hstk, hplen⟩ := ih
    have hstep_push : ∀ pc,
        let tp' := s.1.2.2.2.1 + if pc = 0 then 0 else 1
        let sp' := if tp' ≤ j * L then
          if pc ≠ 0 ∧ (j - 1) * L < tp' then pushAppend s.2.1.2.1 pc else s.2.1.2.1
          else s.2.1.2.1
        let stk' := if tp' ≤ j * L then d0 + tp' else s.2.1.2.2.2.1
        1 ≤ sp' ∧ stk' = d0 + min tp' (j * L) ∧
        pushLen sp' = min tp' (j * L) - min tp' ((j - 1) * L) := by
      intro pc tp' sp' stk'
      have hj_le : (j - 1) * L ≤ j * L := Nat.mul_le_mul_right L (Nat.sub_le j 1)
      by_cases hpc0 : pc = 0
      · have htp : tp' = s.1.2.2.2.1 := by simp [tp', hpc0]
        refine ⟨by dsimp only [sp']; split_ifs <;>
            [exact one_le_pushAppend hp1 pc; exact hp1; exact hp1],
          ?_, ?_⟩
        · dsimp only [stk']; rw [htp]; split_ifs with hle
          · rw [Nat.min_eq_left hle]
          · rw [hstk, Nat.min_eq_right (le_of_not_ge hle)]
        · dsimp only [sp']; simp only [hpc0, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
            ite_self]
          rw [htp, hplen]
      · have htp : tp' = s.1.2.2.2.1 + 1 := by simp [tp', hpc0]
        have hpa_len : pushLen (pushAppend s.2.1.2.1 pc) = pushLen s.2.1.2.1 + 1 := by
          have h1 := pushLen_pushAppend hp1 (if pc = 1 then some false else some true)
          have hsc : symCode (if pc = 1 then some false else some true) =
              if pc = 1 then 1 else 2 := by split_ifs <;> rfl
          have hpa_eq : pushAppend s.2.1.2.1 pc =
              pushAppend s.2.1.2.1 (symCode (if pc = 1 then some false else some true)) := by
            rw [hsc]; simp only [pushAppend_eq]
            by_cases h1' : pc = 1 <;> simp [hpc0, h1']
          rw [hpa_eq, h1]; split_ifs <;> simp
        by_cases hle : tp' ≤ j * L
        · dsimp only [sp', stk']
          rw [ite_eq_left_of_eq_true _ _ (eq_true hle), ite_eq_left_of_eq_true _ _ (eq_true hle)]
          refine ⟨by split_ifs <;> [exact one_le_pushAppend hp1 pc; exact hp1],
            by rw [Nat.min_eq_left hle], ?_⟩
          by_cases hgt : (j - 1) * L < tp'
          · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hpc0, hgt⟩), hpa_len, hplen]
            omega
          · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hgt h.2), hplen]
            omega
        · dsimp only [sp', stk']
          rw [ite_eq_right_of_eq_false _ _ (eq_false hle),
            ite_eq_right_of_eq_false _ _ (eq_false hle)]
          exact ⟨hp1, by rw [hstk]; omega, by rw [hplen]; omega⟩
    simp only [guidedStep_eq]
    have hst : (!s.2.2.2 || s.2.2.1) = (!s0.2.2.2 || s0.2.2.1) := by rw [hfl]
    by_cases hs1 : (!s.2.2.2 || s.2.2.1) = true
    · have hs1' : (!s0.2.2.2 || s0.2.2.1) = true := hst ▸ hs1
      simp only [hs1, hs1', ↓reduceIte]; exact ⟨hcur, hfl, hp1, hstk, hplen⟩
    · have hs1' : (!s0.2.2.2 || s0.2.2.1) = false := by
        rw [← hst]; exact Bool.eq_false_iff.mpr hs1
      simp only [hs1, hs1', Bool.false_eq_true, ↓reduceIte]
      have hkd_eq : compactStateKind M s.1.1 = compactStateKind M s0.1.1 := by rw [hcur]
      by_cases hs2 : compactStateKind M s.1.1 = 0 ∨ compactStateKind M s.1.1 = 2
      · have hs2' : compactStateKind M s0.1.1 = 0 ∨ compactStateKind M s0.1.1 = 2 := hkd_eq ▸ hs2
        simp only [hs2, hs2', ↓reduceIte]; exact ⟨hcur, trivial, hp1, hstk, hplen⟩
      · have hs2' : ¬ (compactStateKind M s0.1.1 = 0 ∨ compactStateKind M s0.1.1 = 2) :=
          hkd_eq ▸ hs2
        simp only [hs2, hs2', ↓reduceIte]
        by_cases hs3 : compactStateKind M s.1.1 = 1
        · have hs3' : compactStateKind M s0.1.1 = 1 := hkd_eq ▸ hs3
          simp only [hs3, hs3', ↓reduceIte]
          have hdet_eq : s.1.2.1 = s0.1.2.1 := by rw [hcur]
          by_cases hs4 : s.1.2.1 + 1 < Ncfg
          · have hs4' : s0.1.2.1 + 1 < Ncfg := hdet_eq ▸ hs4
            simp only [hs4, hs4', ↓reduceIte]
            have hcs_eq : compactStep M input S s.1.1 false =
                compactStep M input S s0.1.1 false := by rw [hcur]
            rw [← hcs_eq]
            cases hcs : compactStep M input S s.1.1 false with
            | none => exact ⟨hcur, rfl, hp1, hstk, hplen⟩
            | some p =>
              dsimp only
              obtain ⟨ha, hb, hc⟩ := hstep_push p.2
              refine ⟨by simp [hcur], rfl, ?_, ?_, ?_⟩
              · by_cases hle : s.1.2.2.2.1 + (if p.2 = 0 then 0 else 1) ≤ j * L <;>
                  simp only [hle, ↓reduceIte] at ha ⊢ <;> exact ha
              · by_cases hle : s.1.2.2.2.1 + (if p.2 = 0 then 0 else 1) ≤ j * L <;>
                  simp only [hle, ↓reduceIte] at hb ⊢ <;> exact hb
              · by_cases hle : s.1.2.2.2.1 + (if p.2 = 0 then 0 else 1) ≤ j * L <;>
                  simp only [hle, ↓reduceIte] at hc ⊢ <;> exact hc
          · have hs4' : ¬ s0.1.2.1 + 1 < Ncfg := hdet_eq ▸ hs4
            simp only [hs4, hs4', ↓reduceIte]; exact ⟨hcur, trivial, hp1, hstk, hplen⟩
        · have hs3' : compactStateKind M s0.1.1 ≠ 1 := hkd_eq ▸ hs3
          simp only [hs3, hs3', ↓reduceIte]
          have hu_eq : s.1.2.2.1 = s0.1.2.2.1 := by rw [hcur]
          by_cases hs4 : s.1.2.2.1 < B
          · have hs4' : s0.1.2.2.1 < B := hu_eq ▸ hs4
            simp only [hs4, hs4', ↓reduceIte]
            have hcs_eq : compactStep M input S s.1.1 (((r / 2 ^ (B - 1 - s.1.2.2.1)) % 2) == 1) =
                compactStep M input S s0.1.1 (((r / 2 ^ (B - 1 - s0.1.2.2.1)) % 2) == 1) := by
              rw [hcur]
            rw [← hcs_eq]
            cases hcs : compactStep M input S s.1.1
                (((r / 2 ^ (B - 1 - s.1.2.2.1)) % 2) == 1) with
            | none => exact ⟨hcur, rfl, hp1, hstk, hplen⟩
            | some p =>
              dsimp only
              obtain ⟨ha, hb, hc⟩ := hstep_push p.2
              refine ⟨by simp [hcur], rfl, ?_, ?_, ?_⟩
              · by_cases hle : s.1.2.2.2.1 + (if p.2 = 0 then 0 else 1) ≤ j * L <;>
                  simp only [hle, ↓reduceIte] at ha ⊢ <;> exact ha
              · by_cases hle : s.1.2.2.2.1 + (if p.2 = 0 then 0 else 1) ≤ j * L <;>
                  simp only [hle, ↓reduceIte] at hb ⊢ <;> exact hb
              · by_cases hle : s.1.2.2.2.1 + (if p.2 = 0 then 0 else 1) ≤ j * L <;>
                  simp only [hle, ↓reduceIte] at hc ⊢ <;> exact hc
          · have hs4' : ¬ s0.1.2.2.1 < B := hu_eq ▸ hs4
            simp only [hs4, hs4', ↓reduceIte]; exact ⟨hcur, trivial, hp1, hstk, hplen⟩

/-- Telescoping stack-length property of any valid `guidedEntry` sequence `qs : Fin K → DomTuple`.
-/
public theorem guidedEntry_stackLen_telescope {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S B Ncfg L K Alt i : ℕ}
    {q : DomTuple} {qs : Fin K → DomTuple}
    (hguided : ∀ j : Fin K,
      guidedEntry M input S B Ncfg L (K * L) Alt q i (j.1 + 1) = some (qs j)) :
    ∀ j : Fin K,
      1 ≤ (qs j).push ∧
      (qs j).stackLen =
        (if _h0 : j.1 = 0 then q.stackLen else (qs ⟨j.1 - 1, by omega⟩).stackLen) +
          pushLen (qs j).push := by
  intro j
  have hgj := hguided j
  simp only [guidedEntry_eq] at hgj
  cases hith : univBlockIthBranch M input S B Ncfg q.cfg i with
  | none => rw [hith] at hgj; cases hgj
  | some r =>
    rw [hith] at hgj
    dsimp only at hgj
    split_ifs at hgj with hcond
    have hq_eq := Option.some.inj hgj
    have hinv := guidedStep_cur_and_snap_inv M input S B Ncfg L (j.1 + 1) q.nU q.stackLen r q
      (Nat.succ_pos _) ((B + 1) * Ncfg)
    obtain ⟨hcur, _, hp1, hstk, hplen⟩ := hinv
    refine ⟨by rw [← hq_eq]; exact hp1, ?_⟩
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceDIte]
      rw [← hq_eq]; dsimp only; rw [hstk, hplen]; simp [hj0]
    · simp only [hj0, ↓reduceDIte]
      have hg_prev := hguided ⟨j.1 - 1, by omega⟩
      simp only [guidedEntry_eq] at hg_prev
      rw [hith] at hg_prev
      dsimp only at hg_prev
      split_ifs at hg_prev with hcondp
      have hqp_eq := Option.some.inj hg_prev
      have hinvp := guidedStep_cur_and_snap_inv M input S B Ncfg L (j.1 - 1 + 1) q.nU q.stackLen
        r q (Nat.succ_pos _) ((B + 1) * Ncfg)
      obtain ⟨hcurp, _, _, hstkp, _⟩ := hinvp
      rw [← hq_eq, ← hqp_eq]; dsimp only
      rw [hstk, hplen, hstkp, hcur, hcurp]
      have hsub : j.1 - 1 + 1 = j.1 := by omega
      have hsub2 : j.1 + 1 - 1 = j.1 := by omega
      rw [hsub, hsub2]
      have hle : min ((guidedStep M input S B Ncfg L 1 q.nU q.stackLen r)^[(B + 1) * Ncfg]
          ((q.cfg, 0, 0, 0, q.alt, q.pol), (q.cfg, 1, q.nU, q.stackLen, q.alt, q.pol), false,
            true)).1.2.2.2.1 (j.1 * L) ≤
          min ((guidedStep M input S B Ncfg L 1 q.nU q.stackLen r)^[(B + 1) * Ncfg]
          ((q.cfg, 0, 0, 0, q.alt, q.pol), (q.cfg, 1, q.nU, q.stackLen, q.alt, q.pol), false,
            true)).1.2.2.2.1 ((j.1 + 1) * L) :=
        min_le_min_left _ (Nat.mul_le_mul_right L (Nat.le_succ j.1))
      omega

/-! ### Part 3: Gluing disjoint child assignments and domain/tree utilities -/

/-- Recursively glue `d` child-subtree CSP assignments `vals j` (supported on disjoint node
intervals `[lo j, lo j + len j)`) onto a `base` assignment. -/
@[expose] public noncomputable def glueChildren (K : ℕ) (base : ℕ → DomTuple)
    (lo len : ℕ → ℕ) (vals : ℕ → ℕ → DomTuple) : ℕ → ℕ → DomTuple
  | 0, u => base u
  | j + 1, u =>
    if lo j ≤ redVNode K u ∧ redVNode K u < lo j + len j then vals j u
    else glueChildren K base lo len vals j u

public theorem glueChildren_outside (K : ℕ) (base : ℕ → DomTuple)
    (lo len : ℕ → ℕ) (vals : ℕ → ℕ → DomTuple) :
    ∀ d u, (∀ j < d, ¬ (lo j ≤ redVNode K u ∧ redVNode K u < lo j + len j)) →
      glueChildren K base lo len vals d u = base u
  | 0, _, _ => rfl
  | d + 1, u, hout => by
    simp only [glueChildren, hout d (Nat.lt_succ_self d), ↓reduceIte]
    exact glueChildren_outside K base lo len vals d u fun j hj => hout j (Nat.lt_succ_of_lt hj)

public theorem glueChildren_inside (K : ℕ) (base : ℕ → DomTuple)
    (lo len : ℕ → ℕ) (vals : ℕ → ℕ → DomTuple)
    (hdisj : ∀ j₁ j₂, j₁ < j₂ → lo j₁ + len j₁ ≤ lo j₂) :
    ∀ d i, i < d → ∀ u, lo i ≤ redVNode K u ∧ redVNode K u < lo i + len i →
      glueChildren K base lo len vals d u = vals i u
  | 0, _, hi, _, _ => by omega
  | d + 1, i, hi, u, hin => by
    simp only [glueChildren]
    by_cases hid : i = d
    · subst hid; simp only [hin, and_self, ↓reduceIte]
    · have hilt : i < d := by omega
      have hnd : ¬ (lo d ≤ redVNode K u ∧ redVNode K u < lo d + len d) := by
        have := hdisj i d hilt; omega
      simp only [hnd, ↓reduceIte]
      exact glueChildren_inside K base lo len vals hdisj d i hilt u hin

public theorem redInDom_of_isValid {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {n S B L K Alt : ℕ} {w : List Bool} {u : ℕ} {q : DomTuple}
    (hvalid : q.IsValid (cfgCount (Fintype.card State) k n S) L (K * L) B Alt)
    (hroot : redVNode K u = 0 ∧ redVSlot K u = 0 → q = redInitDom M n S)
    (hleaf : redVSlot K u = 0 ∧ dyckIsLeaf w (redVNode K u) = true →
      compactStateKind M q.cfg = 0 ∧
      compactFinalIndex (Fintype.card State) n S q.cfg < q.stackLen ∧
      relF (Fintype.card State) n S q q = true) :
    redInDom M n S B (cfgCount (Fintype.card State) k n S) L (K * L) (K * L) Alt w K u
      (packDom (cfgCount (Fintype.card State) k n S) L (K * L) B Alt q) = true := by
  set Ncfg := cfgCount (Fintype.card State) k n S
  have hlt : packDom Ncfg L (K * L) B Alt q < domCount Ncfg L (K * L) B Alt := packDom_lt hvalid.1
  have hunp : unpackDom Ncfg L (K * L) B Alt (packDom Ncfg L (K * L) B Alt q) = q :=
    unpackDom_packDom hvalid.1
  simp only [redInDom_eq]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), hunp]
  have hbase : (decide (1 ≤ q.push) && decide (pushLen q.push ≤ q.stackLen) &&
      decide (q.stackLen ≤ K * L) && decide (q.nE ≤ K * L)) = true := by
    simp [hvalid.2.1, hvalid.2.2, hvalid.1.2.2.2.2.1, hvalid.1.2.2.1]
  have hr : (if redVNode K u = 0 ∧ redVSlot K u = 0 then decide (q = redInitDom M n S) else true) =
      true := by
    split_ifs with h
    · simp [hroot h]
    · rfl
  have hl : (if redVSlot K u = 0 ∧ dyckIsLeaf w (redVNode K u) = true then
      decide (compactStateKind M q.cfg = 0) &&
        decide (compactFinalIndex (Fintype.card State) n S q.cfg < q.stackLen) &&
        relF (Fintype.card State) n S q q else true) = true := by
    split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := hleaf h
      simp [h1, h2, h3]
    · rfl
  simp [hbase, hr, hl]

public theorem collectFromUnivBlock_ne_nil {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} :
    ∀ {c : M.Config input} (T : ForallCompTree M input c), T.collectFromUnivBlock ≠ []
  | _, .leaf _ => by simp [ForallCompTree.collectFromUnivBlock]
  | _, .det _ _ ch => collectFromUnivBlock_ne_nil ch
  | _, .exist _ _ _ _ => by simp [ForallCompTree.collectFromUnivBlock]
  | _, .univ _ _ l _ => by
    simp [ForallCompTree.collectFromUnivBlock, collectFromUnivBlock_ne_nil l]

public theorem forallCompTree_leaf_of_accepting {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} :
    ∀ {c : M.Config input} (T : ForallCompTree M input c), T.Accepting →
      ∃ c_l : M.Config input,
        c_l.output.length ≤ T.stackSize ∧ c_l.output.getD (M.finalIndex c_l) false = true
  | c, .leaf _, hacc => ⟨c, le_rfl, hacc.2⟩
  | _, .det _ _ ch, hacc => by
    obtain ⟨cl, h1, h2⟩ := forallCompTree_leaf_of_accepting ch hacc
    exact ⟨cl, h1.trans (le_max_right _ _), h2⟩
  | _, .exist _ _ _ ch, hacc => by
    obtain ⟨cl, h1, h2⟩ := forallCompTree_leaf_of_accepting ch hacc
    exact ⟨cl, h1.trans (le_max_right _ _), h2⟩
  | _, .univ _ _ l _, hacc => by
    obtain ⟨cl, h1, h2⟩ := forallCompTree_leaf_of_accepting l hacc.1
    exact ⟨cl, h1.trans ((le_max_left _ _).trans (le_max_right _ _)), h2⟩

public theorem getD_true_imp_lt_length {bs : List Bool} {p : ℕ} (h : bs.getD p false = true) :
    p < bs.length := by
  by_contra hge
  have hnone : bs[p]? = none := List.getElem?_eq_none (by omega)
  simp [List.getD_eq_getElem?_getD, hnone] at h

end Papers.arxiv_2208_12543
