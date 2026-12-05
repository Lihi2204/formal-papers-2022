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

public import Papers.arxiv_2208_12543.XSLPMachineProg
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 10 Constructive Encoding (`cononLabeling`) and Weighted-Median Binary Search

This module provides:

1. Reusable `ComputableInLogSpace` unary combinators (`unaryAdd`, `unarySumRange`,
   `unaryCountRange`, `unaryTestBit`, `bitsGetD`).
2. `encEdgeLabeledTree : OrderedTree.EdgeLabeledTree ↪ List Bool` and the constructive
   **Lemma 10 (`lem:conon`)** labeling `cononLabeling` with `cononLabeling_toOrderedTree`,
   `cononLabeling_siblingDistinct`, and `cononLabeling_maxPathLabelLen`.
3. **Weighted-median binary search** (`rangeWeight`, `weightedMid`, `wsearchDepth`,
   `wsearchDepth_bound`, `wsearchLeaves`, `wsearchLeaves_eq`).
-/

namespace Papers.arxiv_2208_12543

open Turing Turing.MultiTapeTM
open OrderedTree (EdgeLabeledTree)

private theorem bits_getElem_eq_testBit (n i : ℕ) (hi : i < n.bits.length) :
    n.bits[i] = n.testBit i := by
  induction n using Nat.binaryRec generalizing i with
  | zero => simp at hi
  | bit b n ih =>
    by_cases h : b = false ∧ n = 0
    · rcases h with ⟨rfl, rfl⟩; simp at hi
    · have happ : (Nat.bit b n).bits = b :: n.bits :=
        Nat.bits_append_bit n b (fun hn => by cases b <;> simp_all)
      cases i with
      | zero =>
        simp only [List.getElem_eq_iff, happ, List.getElem?_cons_zero, Option.some.injEq]
        simp
      | succ j =>
        have hj : j < n.bits.length := by rw [happ, List.length_cons] at hi; omega
        have h1 : (Nat.bit b n).bits[j + 1] = n.bits[j] := by
          simp [happ]
        rw [h1, ih j hj, Nat.testBit_bit_succ]

/-! ### Reusable `ComputableInLogSpace` unary combinators -/

public section

theorem ComputableInLogSpace.unaryAdd {α : Type} {encA : α ↪ List Bool} {f₁ f₂ : α → ℕ}
    (h₁ : ComputableInLogSpace f₁ encA encUnary) (h₂ : ComputableInLogSpace f₂ encA encUnary) :
    ComputableInLogSpace (fun a => f₁ a + f₂ a) encA encUnary :=
  h₁.append h₂ fun a => by
    simp only [encUnary_apply, List.replicate_add]

theorem ComputableInLogSpace.unarySumRange {α : Type} {encA : α ↪ List Bool}
    {m : α → ℕ} {g : ℕ × α → ℕ}
    (hm : ComputableInLogSpace m encA encUnary)
    (hg : ComputableInLogSpace g (encPair encUnary encA) encUnary) :
    ComputableInLogSpace (fun a => ((List.range (m a)).map fun i => g (i, a)).sum)
      encA encUnary := by
  have hemit := ComputableInLogSpace.emitRangeUnary hm (hg.congr (g := fun p => encUnary (g p))
    fun _ => rfl)
  refine hemit.congr fun a => ?_
  simp only [encBits_apply, encUnary_apply]
  suffices ∀ l : List ℕ, (l.map fun n => List.replicate n true).flatten =
      List.replicate l.sum true by
    have h := (this ((List.range (m a)).map fun i => g (i, a))).symm
    simpa only [List.map_map, Function.comp_def] using h
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.flatten_cons, List.sum_cons, List.replicate_add, ih]

theorem ComputableInLogSpace.unaryCountRange {α : Type} {encA : α ↪ List Bool}
    {m : α → ℕ} {p : ℕ × α → Bool}
    (hm : ComputableInLogSpace m encA encUnary)
    (hp : ComputableInLogSpace p (encPair encUnary encA) encBool) :
    ComputableInLogSpace (fun a => ((List.range (m a)).filter fun i => p (i, a)).length)
      encA encUnary := by
  have hsum := unarySumRange hm
    (ComputableInLogSpace.ite hp (ComputableInLogSpace.const (encMid := encUnary) 1)
      (ComputableInLogSpace.const (encMid := encUnary) 0))
  refine hsum.congr_fun fun a => ?_
  suffices ∀ l : List ℕ, (l.filter fun i => p (i, a)).length =
      (l.map fun i => if p (i, a) then 1 else 0).sum from this _
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hp' : p (x, a) <;> simp [hp', ih, Nat.add_comm]

theorem ComputableInLogSpace.unaryTestBit {α : Type} {encA : α ↪ List Bool}
    {fx fi : α → ℕ}
    (hfx : ComputableInLogSpace fx encA encUnary)
    (hfi : ComputableInLogSpace fi encA encUnary) :
    ComputableInLogSpace (fun a => (fx a).testBit (fi a)) encA encBool := by
  have hbits : ComputableInLogSpace (fun a => encNat (fx a)) encA encBits :=
    (ComputableInLogSpace.unaryToBinary hfx).congr fun _ => rfl
  have hget := (ComputableInLogSpace.optionGetD false).comp
    (computableInLogSpace_bitsGetElem?.comp
      (ComputableInLogSpace.pair hbits (ComputableInLogSpace.unaryToBinary hfi)))
  refine hget.congr_fun fun a => ?_
  simp only [Function.comp_apply, encNat_apply]
  by_cases hi : fi a < (fx a).bits.length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some, bits_getElem_eq_testBit _ _ hi]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
    have hlt : fx a < 2 ^ fi a := by
      have hsz : (fx a).size ≤ fi a := by
        rw [Nat.size_eq_bits_len] at hi; omega
      exact (Nat.lt_size_self (fx a)).trans_le (Nat.pow_le_pow_right (by norm_num) hsz)
    exact Nat.testBit_lt_two_pow hlt

theorem ComputableInLogSpace.bitsGetD {α : Type} {encA : α ↪ List Bool}
    {fw : α → List Bool} {fi : α → ℕ}
    (hfw : ComputableInLogSpace fw encA encBits)
    (hfi : ComputableInLogSpace fi encA encUnary) :
    ComputableInLogSpace (fun a => (fw a).getD (fi a) false) encA encBool :=
  ((ComputableInLogSpace.optionGetD false).comp
    (computableInLogSpace_bitsGetElem?.comp
      (ComputableInLogSpace.pair hfw (ComputableInLogSpace.unaryToBinary hfi)))).congr_fun
    fun a => by simp only [Function.comp_apply, List.getD_eq_getElem?_getD]

end

/-! ### Prefix-free binary encoding of `EdgeLabeledTree` -/

private theorem frame_prefix_inj {u v s₁ s₂ : List Bool}
    (h : Turing.MultiTapeTM.frame u ++ s₁ = Turing.MultiTapeTM.frame v ++ s₂) :
    u = v ∧ s₁ = s₂ := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil =>
      simp only [Turing.MultiTapeTM.frame, List.flatMap_nil, List.nil_append,
        List.singleton_append, List.cons.injEq] at h
      exact ⟨rfl, h.2⟩
    | cons b bs =>
      simp [Turing.MultiTapeTM.frame] at h
  | cons a as ih =>
    cases v with
    | nil => simp [Turing.MultiTapeTM.frame] at h
    | cons b bs =>
      simp only [Turing.MultiTapeTM.frame, List.flatMap_cons, List.cons_append,
        List.nil_append, List.cons.injEq] at h
      obtain ⟨_, rfl, hrest⟩ := h
      have hrest' : Turing.MultiTapeTM.frame as ++ s₁ = Turing.MultiTapeTM.frame bs ++ s₂ := by
        simpa [Turing.MultiTapeTM.frame, List.append_assoc] using hrest
      obtain ⟨rfl, hs⟩ := ih hrest'
      exact ⟨rfl, hs⟩

public section

/-- Prefix-free binary encoding of an edge-labeled ordered tree: each node opens with `true`, lists
each child as `true :: frame lbl ++ encEdgeLabeledTreeAux child`, and closes with `false`. -/
@[expose] def encEdgeLabeledTreeAux : EdgeLabeledTree → List Bool
  | .node cs => true :: (listEnc cs ++ [false])
where
  /-- Encode a list of `(edgeLabel, child)` pairs in prefix-free binary form. -/
  listEnc : List (List Bool × EdgeLabeledTree) → List Bool
    | [] => []
    | p :: ps => (true :: Turing.MultiTapeTM.frame p.1 ++ encEdgeLabeledTreeAux p.2) ++ listEnc ps

theorem encEdgeLabeledTreeAux_node (cs : List (List Bool × EdgeLabeledTree)) :
    encEdgeLabeledTreeAux (.node cs) =
      true :: (cs.flatMap (fun p => true :: Turing.MultiTapeTM.frame p.1 ++
        encEdgeLabeledTreeAux p.2) ++ [false]) := by
  simp only [encEdgeLabeledTreeAux]
  congr 2
  induction cs with
  | nil => rfl
  | cons p ps ih => simp [encEdgeLabeledTreeAux.listEnc, ih]

theorem encEdgeLabeledTreeAux_prefix_inj {L₁ L₂ : EdgeLabeledTree} {s₁ s₂ : List Bool}
    (h : encEdgeLabeledTreeAux L₁ ++ s₁ = encEdgeLabeledTreeAux L₂ ++ s₂) :
    L₁ = L₂ ∧ s₁ = s₂ := by
  match L₁, L₂ with
  | .node cs₁, .node cs₂ =>
    rw [encEdgeLabeledTreeAux_node, encEdgeLabeledTreeAux_node] at h
    simp only [List.cons_append, List.cons.injEq] at h
    have htail := h.2
    suffices hlist : ∀ (l₁ l₂ : List (List Bool × EdgeLabeledTree)),
        (∀ p ∈ l₁, p.2.toOrderedTree.depth < (EdgeLabeledTree.node cs₁).toOrderedTree.depth) →
        l₁.flatMap (fun p => true :: Turing.MultiTapeTM.frame p.1 ++
          encEdgeLabeledTreeAux p.2) ++ (false :: s₁) =
        l₂.flatMap (fun p => true :: Turing.MultiTapeTM.frame p.1 ++
          encEdgeLabeledTreeAux p.2) ++ (false :: s₂) →
        l₁ = l₂ ∧ s₁ = s₂ by
      have hnode_all : ∀ cs : List (List Bool × EdgeLabeledTree),
          (EdgeLabeledTree.node cs).toOrderedTree = .node (cs.map fun q => q.2.toOrderedTree) := by
        intro cs
        simp only [EdgeLabeledTree.toOrderedTree]
        congr 1
        induction cs with
        | nil => rfl
        | cons q qs ih => simp [EdgeLabeledTree.toOrderedTree.listToOrderedTree, ih]
      have hdep : ∀ p ∈ cs₁,
          p.2.toOrderedTree.depth < (EdgeLabeledTree.node cs₁).toOrderedTree.depth := by
        intro p hp
        rw [hnode_all]
        exact OrderedTree.depth_lt_of_mem_children (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have ⟨hcs, hs⟩ := hlist cs₁ cs₂ hdep (by simpa [List.append_assoc] using htail)
      exact ⟨congrArg EdgeLabeledTree.node hcs, hs⟩
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ hl
      cases l₂ with
      | nil =>
        simp only [List.flatMap_nil, List.nil_append, List.cons.injEq] at hl
        exact ⟨rfl, hl.2⟩
      | cons q qs => simp at hl
    | cons p ps ih =>
      intro l₂ hdep hl
      cases l₂ with
      | nil => simp at hl
      | cons q qs =>
        simp only [List.flatMap_cons, List.cons_append, List.append_assoc, List.cons.injEq] at hl
        obtain ⟨hpq1, hrest1⟩ := frame_prefix_inj hl.2
        have hdepth : p.2.toOrderedTree.depth < (EdgeLabeledTree.node cs₁).toOrderedTree.depth :=
          hdep p List.mem_cons_self
        obtain ⟨hpq2, hrest2⟩ := encEdgeLabeledTreeAux_prefix_inj hrest1
        obtain ⟨hps, hs⟩ := ih qs (fun r hr => hdep r (List.mem_cons_of_mem _ hr)) hrest2
        have hpq : p = q := Prod.ext hpq1 hpq2
        exact ⟨congrArg₂ List.cons hpq hps, hs⟩
termination_by L₁.toOrderedTree.depth

/-- Injective prefix-free binary encoding of `EdgeLabeledTree`. -/
@[expose] def encEdgeLabeledTree : EdgeLabeledTree ↪ List Bool where
  toFun := encEdgeLabeledTreeAux
  inj' L₁ L₂ h :=
    (encEdgeLabeledTreeAux_prefix_inj (s₁ := []) (s₂ := []) (by simpa using h)).1

/-! ### Explicit constructive Lemma 10 labeling (`cononLabeling`) -/

/-- Recursive builder for Lemma 10 (`lem:conon`), parameterized by bit-width `p` and preorder leaf
offset `offset`. -/
@[expose] def cononLabelingAux (p offset : ℕ) : OrderedTree → EdgeLabeledTree
  | .node [] => .node []
  | .node cs =>
      let η := OrderedTree.lcp (OrderedTree.toBitsMSB p offset)
        (OrderedTree.toBitsMSB p (offset + (OrderedTree.node cs).numLeaves - 1))
      .node (buildChildren p offset η cs)
where
  /-- Label and recursively transform a list of sibling subtrees starting at leaf offset `off`. -/
  buildChildren (p off : ℕ) (parentEta : List Bool) :
      List OrderedTree → List (List Bool × EdgeLabeledTree)
    | [] => []
    | c :: cs =>
        let cEta := OrderedTree.lcp (OrderedTree.toBitsMSB p off)
          (OrderedTree.toBitsMSB p (off + c.numLeaves - 1))
        let lbl := cEta.drop parentEta.length
        (lbl, cononLabelingAux p off c) :: buildChildren p (off + c.numLeaves) parentEta cs

theorem cononLabelingAux_nil (p offset : ℕ) :
    cononLabelingAux p offset (.node []) = .node [] := rfl

theorem cononLabelingAux_cons (p offset : ℕ) (c : OrderedTree) (cs : List OrderedTree) :
    cononLabelingAux p offset (.node (c :: cs)) = (
      let η := OrderedTree.lcp (OrderedTree.toBitsMSB p offset)
        (OrderedTree.toBitsMSB p (offset + (OrderedTree.node (c :: cs)).numLeaves - 1))
      .node (cononLabelingAux.buildChildren p offset η (c :: cs))
    ) := rfl

/-- Constructive **Lemma 10 (`lem:conon`)** edge labeling of an ordered tree `T`. -/
@[expose] def cononLabeling (T : OrderedTree) : EdgeLabeledTree :=
  cononLabelingAux (Nat.clog 2 T.numLeaves) 0 T

end

private theorem cononLabelingAux_toOrderedTree (p offset : ℕ) (T : OrderedTree) :
    (cononLabelingAux p offset T).toOrderedTree = T := by
  have hnode : ∀ cs : List (List Bool × EdgeLabeledTree),
      (EdgeLabeledTree.node cs).toOrderedTree = .node (cs.map fun q => q.2.toOrderedTree) := by
    intro cs
    simp only [EdgeLabeledTree.toOrderedTree]
    congr 1
    induction cs with
    | nil => rfl
    | cons q qs ih => simp [EdgeLabeledTree.toOrderedTree.listToOrderedTree, ih]
  match T with
  | .node [] => simp [cononLabelingAux, hnode]
  | .node (c :: cs) =>
    simp only [cononLabelingAux, hnode]
    congr 1
    generalize OrderedTree.lcp (OrderedTree.toBitsMSB p offset) _ = parentEta
    suffices h : ∀ (ts : List OrderedTree) (off : ℕ),
        (∀ t ∈ ts, t.depth < (OrderedTree.node (c :: cs)).depth) →
        (cononLabelingAux.buildChildren p off parentEta ts).map (fun x => x.2.toOrderedTree) =
          ts from h (c :: cs) offset (fun t ht => OrderedTree.depth_lt_of_mem_children ht)
    intro ts
    induction ts with
    | nil => intro _ _; rfl
    | cons t ts ih =>
      intro off ht
      simp only [cononLabelingAux.buildChildren, List.map_cons]
      have hdepth : t.depth < (OrderedTree.node (c :: cs)).depth := ht t List.mem_cons_self
      exact congrArg₂ List.cons (cononLabelingAux_toOrderedTree p off t)
        (ih (off + t.numLeaves) fun u hu => ht u (List.mem_cons_of_mem _ hu))
termination_by T.depth

public theorem cononLabeling_toOrderedTree (T : OrderedTree) :
    (cononLabeling T).toOrderedTree = T :=
  cononLabelingAux_toOrderedTree _ _ T

private theorem toBitsMSB_lt_at_first_diff' {p x y : ℕ} (hxy : x < y) (hy : y < 2 ^ p) :
    let k := (OrderedTree.lcp (OrderedTree.toBitsMSB p x) (OrderedTree.toBitsMSB p y)).length
    ∃ (hk : k < p),
      (OrderedTree.toBitsMSB p x)[k]'(by rw [OrderedTree.length_toBitsMSB]; exact hk) = false ∧
      (OrderedTree.toBitsMSB p y)[k]'(by rw [OrderedTree.length_toBitsMSB]; exact hk) = true := by
  have hne : OrderedTree.toBitsMSB p x ≠ OrderedTree.toBitsMSB p y := by
    intro heq
    have hbits : ∀ j : ℕ, x.testBit j = y.testBit j := by
      intro j
      by_cases hj : j < p
      · have h1 : (OrderedTree.toBitsMSB p x)[p - 1 - j]'(by
            rw [OrderedTree.length_toBitsMSB]; omega) =
          (OrderedTree.toBitsMSB p y)[p - 1 - j]'(by
            rw [OrderedTree.length_toBitsMSB]; omega) := by simp [heq]
        simp only [OrderedTree.getElem_toBitsMSB] at h1
        rwa [show p - 1 - (p - 1 - j) = j by omega] at h1
      · rw [Nat.testBit_lt_two_pow (hxy.trans (hy.trans_le
            (Nat.pow_le_pow_right (by norm_num) (by omega)))),
          Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    exact hxy.ne (Nat.eq_of_testBit_eq hbits)
  obtain ⟨hlt, hdiff⟩ := OrderedTree.lcp_diff_at (u := OrderedTree.toBitsMSB p x)
    (v := OrderedTree.toBitsMSB p y) (by simp [OrderedTree.length_toBitsMSB]) hne
  have hk : (OrderedTree.lcp (OrderedTree.toBitsMSB p x)
      (OrderedTree.toBitsMSB p y)).length < p := by
    rwa [OrderedTree.length_toBitsMSB] at hlt
  refine ⟨hk, ?_⟩
  set k := (OrderedTree.lcp (OrderedTree.toBitsMSB p x) (OrderedTree.toBitsMSB p y)).length
  have hagree : ∀ j, p - 1 - k < j → x.testBit j = y.testBit j := by
    intro j hj
    by_cases hjp : j < p
    · have hi : p - 1 - j < k := by omega
      have h1 := (OrderedTree.lcp_prefix_left (OrderedTree.toBitsMSB p x)
        (OrderedTree.toBitsMSB p y)).getElem hi
      have h2 := (OrderedTree.lcp_prefix_right (OrderedTree.toBitsMSB p x)
        (OrderedTree.toBitsMSB p y)).getElem hi
      have h3 := h1.symm.trans h2
      simp only [OrderedTree.getElem_toBitsMSB] at h3
      rwa [show p - 1 - (p - 1 - j) = j by omega] at h3
    · rw [Nat.testBit_lt_two_pow (hxy.trans (hy.trans_le
          (Nat.pow_le_pow_right (by norm_num) (by omega)))),
        Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  set b := p - 1 - k
  have hdiff' : x.testBit b ≠ y.testBit b := by
    simpa [OrderedTree.getElem_toBitsMSB, b] using hdiff
  have hdiv : x / 2 ^ (b + 1) = y / 2 ^ (b + 1) := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    exact hagree (j + (b + 1)) (by omega)
  have hmod : x % 2 ^ (b + 1) < y % 2 ^ (b + 1) := by
    have hx := Nat.div_add_mod x (2 ^ (b + 1))
    have hy' := Nat.div_add_mod y (2 ^ (b + 1))
    rw [hdiv] at hx; omega
  have hbit_eq (z : ℕ) : z.testBit b = decide (2 ^ b ≤ z % 2 ^ (b + 1)) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h1 : (z % 2 ^ (b + 1)) / 2 ^ b = (z / 2 ^ b) % 2 := by
      rw [pow_succ, mul_comm (2 ^ b) 2, Nat.mod_mul_left_div_self]
    have h2 : z % 2 ^ (b + 1) < 2 ^ b * 2 := by
      rw [← pow_succ]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have h3 : (z % 2 ^ (b + 1)) / 2 ^ b < 2 := Nat.div_lt_of_lt_mul (by linarith)
    by_cases hle : 2 ^ b ≤ z % 2 ^ (b + 1)
    · have hq : (z % 2 ^ (b + 1)) / 2 ^ b = 1 := by
        have := Nat.div_le_div_right (c := 2 ^ b) hle
        rw [Nat.div_self (Nat.two_pow_pos b)] at this; omega
      simp [← h1, hq, hle]
    · have hq : (z % 2 ^ (b + 1)) / 2 ^ b = 0 := Nat.div_eq_of_lt (by omega)
      simp [← h1, hq, hle]
  rw [OrderedTree.getElem_toBitsMSB, OrderedTree.getElem_toBitsMSB]
  change x.testBit b = false ∧ y.testBit b = true
  cases hx : x.testBit b <;> cases hy' : y.testBit b
  · exact absurd (hx.trans hy'.symm) hdiff'
  · exact ⟨rfl, rfl⟩
  · rw [hbit_eq, decide_eq_true_iff] at hx
    rw [hbit_eq, decide_eq_false_iff_not] at hy'
    omega
  · exact absurd (hx.trans hy'.symm) hdiff'

private theorem lcp_toBitsMSB_prefix_mid' {p x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : z < 2 ^ p) :
    OrderedTree.lcp (OrderedTree.toBitsMSB p x) (OrderedTree.toBitsMSB p z) <+:
      OrderedTree.toBitsMSB p y := by
  by_cases hxz : x = z
  · have hyx : y = x := by omega
    subst hxz hyx; rw [OrderedTree.lcp_self]
  · set s := OrderedTree.lcp (OrderedTree.toBitsMSB p x) (OrderedTree.toBitsMSB p z)
    have hs_len : s.length ≤ p := by
      have := OrderedTree.lcp_length_le_left (OrderedTree.toBitsMSB p x) (OrderedTree.toBitsMSB p z)
      rwa [OrderedTree.length_toBitsMSB] at this
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem
    · rw [List.length_take, OrderedTree.length_toBitsMSB, Nat.min_eq_left hs_len]
    · intro i hi₁ _
      rw [List.getElem_take,
        (OrderedTree.lcp_prefix_left (OrderedTree.toBitsMSB p x)
          (OrderedTree.toBitsMSB p z)).getElem hi₁,
        OrderedTree.getElem_toBitsMSB, OrderedTree.getElem_toBitsMSB]
      have hdiv_xz : x / 2 ^ (p - s.length) = z / 2 ^ (p - s.length) := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
        by_cases hjp : j + (p - s.length) < p
        · set r := p - 1 - (j + (p - s.length))
          have hr : r < s.length := by omega
          have h1 := (OrderedTree.lcp_prefix_left (OrderedTree.toBitsMSB p x)
            (OrderedTree.toBitsMSB p z)).getElem hr
          have h2 := (OrderedTree.lcp_prefix_right (OrderedTree.toBitsMSB p x)
            (OrderedTree.toBitsMSB p z)).getElem hr
          have h3 := h1.symm.trans h2
          simp only [OrderedTree.getElem_toBitsMSB] at h3
          rwa [show p - 1 - r = j + (p - s.length) by omega] at h3
        · rw [Nat.testBit_lt_two_pow ((hxy.trans hyz).trans_lt (hz.trans_le
              (Nat.pow_le_pow_right (by norm_num) (by omega)))),
            Nat.testBit_lt_two_pow (hz.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      have hdiv_xy : x / 2 ^ (p - s.length) = y / 2 ^ (p - s.length) :=
        le_antisymm (Nat.div_le_div_right hxy) ((Nat.div_le_div_right hyz).trans_eq hdiv_xz.symm)
      have hb := congrArg (·.testBit (s.length - 1 - i)) hdiv_xy
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow,
        show (s.length - 1 - i) + (p - s.length) = p - 1 - i by omega] at hb
      exact hb

private theorem lcp_toBitsMSB_ne_of_disjoint' {p a b c d : ℕ}
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (hd : d < 2 ^ p) :
    OrderedTree.lcp (OrderedTree.toBitsMSB p a) (OrderedTree.toBitsMSB p b) ≠
      OrderedTree.lcp (OrderedTree.toBitsMSB p c) (OrderedTree.toBitsMSB p d) := by
  intro heq
  set s := OrderedTree.lcp (OrderedTree.toBitsMSB p a) (OrderedTree.toBitsMSB p b)
  by_cases hab' : a = b
  · subst hab'
    have hpref : OrderedTree.toBitsMSB p a <+: OrderedTree.toBitsMSB p c := by
      have h1 : s <+: OrderedTree.toBitsMSB p c :=
        heq ▸ OrderedTree.lcp_prefix_left _ _
      simpa [s, OrderedTree.lcp_self] using h1
    have heq_ac := List.IsPrefix.eq_of_length hpref (by simp [OrderedTree.length_toBitsMSB])
    obtain ⟨hk, _, _⟩ := toBitsMSB_lt_at_first_diff' hbc (hcd.trans_lt hd)
    have hlen : (OrderedTree.lcp (OrderedTree.toBitsMSB p a)
        (OrderedTree.toBitsMSB p c)).length = p := by
      rw [heq_ac, OrderedTree.lcp_self, OrderedTree.length_toBitsMSB]
    omega
  · by_cases hcd' : c = d
    · subst hcd'
      have hpref : OrderedTree.toBitsMSB p c <+: OrderedTree.toBitsMSB p b := by
        have h1 : s <+: OrderedTree.toBitsMSB p b := OrderedTree.lcp_prefix_right _ _
        simpa [s, heq, OrderedTree.lcp_self] using h1
      have heq_cb := List.IsPrefix.eq_of_length hpref (by simp [OrderedTree.length_toBitsMSB])
      obtain ⟨hk, _, _⟩ := toBitsMSB_lt_at_first_diff' hbc hd
      have hlen : (OrderedTree.lcp (OrderedTree.toBitsMSB p b)
          (OrderedTree.toBitsMSB p c)).length = p := by
        rw [heq_cb, OrderedTree.lcp_self, OrderedTree.length_toBitsMSB]
      omega
    · obtain ⟨hk₁, _, htb⟩ :=
        toBitsMSB_lt_at_first_diff' (Nat.lt_of_le_of_ne hab hab') ((hbc.trans_le hcd).trans hd)
      obtain ⟨_, hfc, _⟩ := toBitsMSB_lt_at_first_diff' (Nat.lt_of_le_of_ne hcd hcd') hd
      obtain ⟨_, hfb₃, _⟩ := toBitsMSB_lt_at_first_diff' hbc (hcd.trans_lt hd)
      have hs_bc := OrderedTree.prefix_lcp_of_prefix
        (OrderedTree.lcp_prefix_right (OrderedTree.toBitsMSB p a) (OrderedTree.toBitsMSB p b))
        (heq ▸ OrderedTree.lcp_prefix_left (OrderedTree.toBitsMSB p c) (OrderedTree.toBitsMSB p d))
      rcases lt_or_eq_of_le hs_bc.length_le with hlt | hlen_eq
      · have hb_eq := (OrderedTree.lcp_prefix_left (OrderedTree.toBitsMSB p b)
          (OrderedTree.toBitsMSB p c)).getElem hlt
        have hc_eq := (OrderedTree.lcp_prefix_right (OrderedTree.toBitsMSB p b)
          (OrderedTree.toBitsMSB p c)).getElem hlt
        have hbc_eq : (OrderedTree.toBitsMSB p b)[s.length]'(by
            rw [OrderedTree.length_toBitsMSB]; exact hk₁) =
            (OrderedTree.toBitsMSB p c)[s.length]'(by
            rw [OrderedTree.length_toBitsMSB]; exact hk₁) := hb_eq.symm.trans hc_eq
        have hfc' : (OrderedTree.toBitsMSB p c)[s.length]'(by
            rw [OrderedTree.length_toBitsMSB]; exact hk₁) = false := by simpa [s, heq] using hfc
        rw [htb, hfc'] at hbc_eq; exact Bool.noConfusion hbc_eq
      · have hfb' : (OrderedTree.toBitsMSB p b)[s.length]'(by
            rw [OrderedTree.length_toBitsMSB]; exact hk₁) = false := by
          simpa [← hlen_eq] using hfb₃
        rw [htb] at hfb'; exact Bool.noConfusion hfb'

private theorem cononLabelingAux_props (p offset : ℕ) (T : OrderedTree)
    (hbound : offset + T.numLeaves ≤ 2 ^ p) :
    let η := OrderedTree.lcp (OrderedTree.toBitsMSB p offset)
      (OrderedTree.toBitsMSB p (offset + T.numLeaves - 1))
    (cononLabelingAux p offset T).SiblingDistinct ∧
    η.length + (cononLabelingAux p offset T).maxPathLabelLen ≤ p := by
  have hlist_sib : ∀ cs : List (List Bool × EdgeLabeledTree),
      EdgeLabeledTree.SiblingDistinct.listSiblingDistinct cs ↔
        ∀ q ∈ cs, q.2.SiblingDistinct := by
    intro cs
    induction cs with
    | nil => simp [EdgeLabeledTree.SiblingDistinct.listSiblingDistinct]
    | cons q qs ih => simp [EdgeLabeledTree.SiblingDistinct.listSiblingDistinct, ih]
  have hsib_iff : ∀ cs : List (List Bool × EdgeLabeledTree),
      (EdgeLabeledTree.node cs).SiblingDistinct ↔
        (cs.map Prod.fst).Nodup ∧ ∀ q ∈ cs, q.2.SiblingDistinct := by
    intro cs; simp [EdgeLabeledTree.SiblingDistinct, hlist_sib]
  have hmax_iff : ∀ (cs : List (List Bool × EdgeLabeledTree)) (m : ℕ),
      (EdgeLabeledTree.node cs).maxPathLabelLen ≤ m ↔
        ∀ q ∈ cs, q.1.length + q.2.maxPathLabelLen ≤ m := by
    intro cs m
    cases cs with
    | nil => simp [EdgeLabeledTree.maxPathLabelLen]
    | cons q qs =>
      simp only [EdgeLabeledTree.maxPathLabelLen, max_le_iff, List.mem_cons, forall_eq_or_imp]
      refine and_congr_right fun _ => ?_
      induction qs with
      | nil => simp [EdgeLabeledTree.maxPathLabelLen.listMax]
      | cons r rs ih => simp [EdgeLabeledTree.maxPathLabelLen.listMax, max_le_iff, ih]
  match T with
  | .node [] =>
    have hlen : (OrderedTree.lcp (OrderedTree.toBitsMSB p offset)
        (OrderedTree.toBitsMSB p (offset + 1 - 1))).length ≤ p := by
      have := OrderedTree.lcp_length_le_left (OrderedTree.toBitsMSB p offset)
        (OrderedTree.toBitsMSB p (offset + 1 - 1))
      rwa [OrderedTree.length_toBitsMSB] at this
    exact ⟨by simp [cononLabelingAux, hsib_iff], by
      simpa [cononLabelingAux, EdgeLabeledTree.maxPathLabelLen, OrderedTree.numLeaves_nil,
        OrderedTree.numLeaves_cons] using hlen⟩
  | .node (c :: cs) =>
    set T0 : OrderedTree := .node (c :: cs)
    set η := OrderedTree.lcp (OrderedTree.toBitsMSB p offset)
      (OrderedTree.toBitsMSB p (offset + T0.numLeaves - 1))
    have hT0_sum : T0.numLeaves = ((c :: cs).map OrderedTree.numLeaves).sum :=
      OrderedTree.numLeaves_node_of_ne_nil (List.cons_ne_nil c cs)
    have hchildren : ∀ (ts : List OrderedTree) (off : ℕ),
        (∀ t ∈ ts, t.depth < T0.depth) →
        offset ≤ off → off + (ts.map OrderedTree.numLeaves).sum ≤ offset + T0.numLeaves →
        ((cononLabelingAux.buildChildren p off η ts).map Prod.fst).Nodup ∧
        (∀ q ∈ cononLabelingAux.buildChildren p off η ts,
          q.2.SiblingDistinct ∧ η.length + (q.1.length + q.2.maxPathLabelLen) ≤ p) ∧
        (∀ lbl ∈ (cononLabelingAux.buildChildren p off η ts).map Prod.fst,
          ∃ a b, off ≤ a ∧ a ≤ b ∧ b < off + (ts.map OrderedTree.numLeaves).sum ∧
            η ++ lbl = OrderedTree.lcp (OrderedTree.toBitsMSB p a)
              (OrderedTree.toBitsMSB p b)) := by
      intro ts
      induction ts with
      | nil => intro _ _ _ _; simp [cononLabelingAux.buildChildren]
      | cons t ts ih =>
        intro off hdepth hoff hsum
        have ht_pos : 1 ≤ t.numLeaves := OrderedTree.one_le_numLeaves t
        have hts_sum : ((t :: ts).map OrderedTree.numLeaves).sum =
            t.numLeaves + (ts.map OrderedTree.numLeaves).sum := by simp
        have ht_dep : t.depth < T0.depth := hdepth t List.mem_cons_self
        have ⟨ht_dist, ht_len⟩ := cononLabelingAux_props p off t (by omega)
        set tEta := OrderedTree.lcp (OrderedTree.toBitsMSB p off)
          (OrderedTree.toBitsMSB p (off + t.numLeaves - 1))
        set tLbl := tEta.drop η.length
        have hη_pref : η <+: tEta := OrderedTree.prefix_lcp_of_prefix
          (lcp_toBitsMSB_prefix_mid' hoff (by omega) (by omega))
          (lcp_toBitsMSB_prefix_mid' (by omega) (by omega) (by omega))
        have hη_app : η ++ tLbl = tEta := by
          rcases hη_pref with ⟨r, hr⟩; simp [tLbl, ← hr]
        have hlen_add : η.length + tLbl.length = tEta.length := by
          rw [← List.length_append, hη_app]
        have ⟨ih_nodup, ih_rec, ih_rng⟩ := ih (off + t.numLeaves)
          (fun u hu => hdepth u (List.mem_cons_of_mem _ hu)) (by omega) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · simp only [cononLabelingAux.buildChildren, List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => ?_, ih_nodup⟩
          obtain ⟨a, b, ha, hab, hb, hrng⟩ := ih_rng tLbl hmem
          exact lcp_toBitsMSB_ne_of_disjoint' (p := p) (a := off) (b := off + t.numLeaves - 1)
            (c := a) (d := b) (by omega) (by omega) hab (by omega) (hη_app.symm.trans hrng)
        · intro q hq
          simp only [cononLabelingAux.buildChildren, List.mem_cons] at hq
          rcases hq with rfl | hq
          · refine ⟨ht_dist, ?_⟩
            change η.length + (tLbl.length + (cononLabelingAux p off t).maxPathLabelLen) ≤ p
            omega
          · exact ih_rec q hq
        · intro lbl hlbl
          simp only [cononLabelingAux.buildChildren, List.map_cons, List.mem_cons] at hlbl
          rcases hlbl with rfl | hlbl
          · exact ⟨off, off + t.numLeaves - 1, le_rfl, by omega, by omega, hη_app⟩
          · obtain ⟨a, b, ha, hab, hb, hr⟩ := ih_rng lbl hlbl
            exact ⟨a, b, by omega, hab, by omega, hr⟩
    have ⟨hnodup, hrec, _⟩ := hchildren (c :: cs) offset
      (fun t ht => OrderedTree.depth_lt_of_mem_children ht) le_rfl (by omega)
    refine ⟨?_, ?_⟩
    · change (cononLabelingAux p offset (.node (c :: cs))).SiblingDistinct
      simp only [cononLabelingAux, hsib_iff]
      exact ⟨hnodup, fun q hq => (hrec q hq).1⟩
    · have hη_le : η.length ≤ p := by
        have := OrderedTree.lcp_length_le_left (OrderedTree.toBitsMSB p offset)
          (OrderedTree.toBitsMSB p (offset + T0.numLeaves - 1))
        rwa [OrderedTree.length_toBitsMSB] at this
      suffices hmax : (cononLabelingAux p offset (.node (c :: cs))).maxPathLabelLen ≤
          p - η.length by
        change η.length + (cononLabelingAux p offset (.node (c :: cs))).maxPathLabelLen ≤ p
        omega
      simp only [cononLabelingAux, hmax_iff]
      intro q hq
      have := (hrec q hq).2
      omega
termination_by T.depth

public section

theorem cononLabeling_siblingDistinct (T : OrderedTree) :
    (cononLabeling T).SiblingDistinct :=
  (cononLabelingAux_props (Nat.clog 2 T.numLeaves) 0 T
    (by rw [zero_add]; exact Nat.le_pow_clog (by norm_num) T.numLeaves)).1

theorem cononLabeling_maxPathLabelLen (T : OrderedTree) :
    (cononLabeling T).maxPathLabelLen ≤ Nat.clog 2 T.numLeaves :=
  (Nat.le_add_left _ _).trans
    (cononLabelingAux_props (Nat.clog 2 T.numLeaves) 0 T
      (by rw [zero_add]; exact Nat.le_pow_clog (by norm_num) T.numLeaves)).2

/-! ### Weighted-median binary search -/

/-- Total weight of the inclusive integer interval `[lo, hi]` under weight function `w`. -/
@[expose] def rangeWeight (w : ℕ → ℕ) (lo hi : ℕ) : ℕ :=
  ((List.range (hi + 1 - lo)).map fun t => w (lo + t)).sum

theorem rangeWeight_eq (w : ℕ → ℕ) (lo hi : ℕ) :
    rangeWeight w lo hi = (((List.range (hi + 1 - lo)).map fun t => w (lo + t)).sum) := rfl

/-- Weighted median of the inclusive interval `[lo, hi]`: the smallest index `m ∈ [lo, hi]` such
that `2 * rangeWeight w lo m ≥ rangeWeight w lo hi`. -/
@[expose] def weightedMid (w : ℕ → ℕ) (lo hi : ℕ) : ℕ :=
  lo + ((List.range (hi + 1 - lo)).filter fun t =>
    decide (2 * rangeWeight w lo (lo + t) < rangeWeight w lo hi)).length

theorem rangeWeight_self (w : ℕ → ℕ) (i : ℕ) : rangeWeight w i i = w i := by
  simp [rangeWeight]

theorem rangeWeight_split (w : ℕ → ℕ) {lo m hi : ℕ} (h1 : lo ≤ m) (h2 : m < hi) :
    rangeWeight w lo hi = rangeWeight w lo m + rangeWeight w (m + 1) hi := by
  unfold rangeWeight
  rw [show hi + 1 - lo = (m + 1 - lo) + (hi + 1 - (m + 1)) by omega,
    List.range_add, List.map_append, List.sum_append, List.map_map]
  congr 1; congr 1; congr 1; funext t; simp only [Function.comp_apply]; congr 1; omega

theorem rangeWeight_mono_hi (w : ℕ → ℕ) {lo h₁ h₂ : ℕ} (h : h₁ ≤ h₂) :
    rangeWeight w lo h₁ ≤ rangeWeight w lo h₂ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · by_cases hlo : lo ≤ h₁
    · rw [rangeWeight_split w hlo hlt]; omega
    · simp [rangeWeight, show h₁ + 1 - lo = 0 by omega]

theorem rangeWeight_ge_self (w : ℕ → ℕ) {lo hi j : ℕ} (h1 : lo ≤ j) (h2 : j ≤ hi) :
    w j ≤ rangeWeight w lo hi := by
  have hmem : j - lo ∈ List.range (hi + 1 - lo) := List.mem_range.mpr (by omega)
  have hmem' : w j ∈ (List.range (hi + 1 - lo)).map fun t => w (lo + t) :=
    List.mem_map.mpr ⟨j - lo, hmem, by rw [show lo + (j - lo) = j by omega]⟩
  exact List.le_sum_of_mem hmem'

theorem rangeWeight_pos (w : ℕ → ℕ) {lo hi : ℕ} (hle : lo ≤ hi)
    (hw : ∀ j, lo ≤ j → j ≤ hi → 1 ≤ w j) :
    1 ≤ rangeWeight w lo hi :=
  (hw lo le_rfl hle).trans (rangeWeight_ge_self w le_rfl hle)

theorem weightedMid_spec (w : ℕ → ℕ) {lo hi : ℕ} (hle : lo ≤ hi) :
    let m := weightedMid w lo hi
    lo ≤ m ∧ m ≤ hi ∧
    rangeWeight w lo hi ≤ 2 * rangeWeight w lo m ∧
    (lo < m → 2 * rangeWeight w lo (m - 1) < rangeWeight w lo hi) ∧
    (m < hi → 2 * rangeWeight w (m + 1) hi ≤ rangeWeight w lo hi) := by
  set n := hi + 1 - lo
  set W := rangeWeight w lo hi
  set P : ℕ → Bool := fun t => decide (2 * rangeWeight w lo (lo + t) < W)
  have hanti : ∀ t₁ t₂, t₁ ≤ t₂ → P t₂ = true → P t₁ = true := by
    intro t₁ t₂ ht h2
    simp only [P, decide_eq_true_eq] at h2 ⊢
    have := rangeWeight_mono_hi w (lo := lo) (h₁ := lo + t₁) (h₂ := lo + t₂) (by omega)
    omega
  have hlast_false : P (n - 1) = false := by
    simp only [P, decide_eq_false_iff_not, not_lt]
    rw [show lo + (n - 1) = hi by omega]
    omega
  have hprefix : ∀ k, k ≤ n →
      (∀ t < k, P t = true) → (k < n → P k = false) →
      ((List.range n).filter P).length = k := by
    intro k hk hlt hge
    rw [show n = k + (n - k) by omega, List.range_add, List.filter_append, List.length_append]
    have h1 : (List.range k).filter P = List.range k :=
      List.filter_eq_self.mpr fun t ht => hlt t (List.mem_range.mp ht)
    have h2 : ((List.range (n - k)).map (k + ·)).filter P = [] := by
      refine List.filter_eq_nil_iff.mpr fun t ht => ?_
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      have hkn : k < n := by have := List.mem_range.mp hu; omega
      intro htr
      have := hanti k (k + u) (Nat.le_add_right k u) htr
      rw [hge hkn] at this; exact Bool.noConfusion this
    rw [h1, h2, List.length_range, List.length_nil, Nat.add_zero]
  have hex : ∃ k < n, P k = false := ⟨n - 1, by omega, hlast_false⟩
  classical
  set k := Nat.find hex
  have hk_lt : k < n := (Nat.find_spec hex).1
  have hk_false : P k = false := (Nat.find_spec hex).2
  have hk_prev : ∀ t < k, P t = true := fun t ht =>
    Bool.eq_true_of_not_eq_false fun hf => Nat.find_min hex ht ⟨ht.trans hk_lt, hf⟩
  have hlen : ((List.range n).filter P).length = k :=
    hprefix k (le_of_lt hk_lt) hk_prev (fun _ => hk_false)
  have hm_eq : weightedMid w lo hi = lo + k := by simp [weightedMid, n, P, W, hlen]
  rw [hm_eq]
  have hge : W ≤ 2 * rangeWeight w lo (lo + k) := by
    simpa [P, decide_eq_false_iff_not] using hk_false
  refine ⟨Nat.le_add_right lo k, by omega, hge, ?_, ?_⟩
  · intro hlt
    have hk_pos : 0 < k := by omega
    have hp := hk_prev (k - 1) (by omega)
    rw [show lo + k - 1 = lo + (k - 1) by omega]
    simpa [P, decide_eq_true_eq] using hp
  · intro hlt
    have hsp := rangeWeight_split w (lo := lo) (m := lo + k) (hi := hi) (by omega) hlt
    omega

/-- Universal branching depth to leaf `j ∈ [lo, hi]` in the weighted-median search tree. -/
@[expose] def wsearchDepth (w : ℕ → ℕ) (lo hi j : ℕ) : ℕ :=
  if h : lo < hi then
    let m := weightedMid w lo hi
    if m = lo then
      if j = lo then 1 else 1 + wsearchDepth w (lo + 1) hi j
    else if m = hi then
      if j = hi then 1 else 1 + wsearchDepth w lo (hi - 1) j
    else
      if j < m then 1 + wsearchDepth w lo (m - 1) j
      else if j = m then 2
      else 2 + wsearchDepth w (m + 1) hi j
  else 0
termination_by hi - lo
decreasing_by
  · omega
  · omega
  · have := (weightedMid_spec w (le_of_lt h)).2.1; omega
  · have := (weightedMid_spec w (le_of_lt h)).1; omega

/-- Exact telescoping universal-step depth bound for weighted-median binary search:
for every `j ∈ [lo, hi]` with positive weights `w`,
`wsearchDepth w lo hi j + 2 * Nat.log2 (w j) ≤ 2 * Nat.log2 (rangeWeight w lo hi) + 2`. -/
theorem wsearchDepth_bound (w : ℕ → ℕ) {lo hi j : ℕ} (h1 : lo ≤ j) (h2 : j ≤ hi)
    (hw : ∀ t, lo ≤ t → t ≤ hi → 1 ≤ w t) :
    wsearchDepth w lo hi j + 2 * Nat.log2 (w j) ≤ 2 * Nat.log2 (rangeWeight w lo hi) + 2 := by
  have hlog_mono : ∀ {a b : ℕ}, a ≤ b → Nat.log2 a ≤ Nat.log2 b := by
    intro a b hab; rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right hab
  have hlog_half : ∀ {a b : ℕ}, 1 ≤ a → 2 * a ≤ b → Nat.log2 a + 1 ≤ Nat.log2 b := by
    intro a b ha hab
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    have h1' : Nat.log 2 (2 * a) = Nat.log 2 a + 1 := by
      rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    rw [← h1']
    exact Nat.log_mono_right hab
  rw [wsearchDepth]
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceDIte]
    set m := weightedMid w lo hi
    have hspec := weightedMid_spec w (le_of_lt hlt)
    dsimp only at hspec ⊢
    by_cases hml : m = lo
    · simp only [hml, ↓reduceIte]
      by_cases hjlo : j = lo
      · simp only [hjlo, ↓reduceIte]
        have hle := hlog_mono (rangeWeight_ge_self w (lo := lo) (hi := hi) h1 h2)
        rw [hjlo] at hle; omega
      · simp only [hjlo, ↓reduceIte]
        have hr : 2 * rangeWeight w (lo + 1) hi ≤ rangeWeight w lo hi := by
          have := hspec.2.2.2.2 (by omega : weightedMid w lo hi < hi)
          rwa [show weightedMid w lo hi = lo from hml] at this
        have hpos := rangeWeight_pos w (lo := lo + 1) (hi := hi) (by omega)
          (fun t ht1 ht2 => hw t (by omega) ht2)
        have hhl := hlog_half hpos hr
        have ih := wsearchDepth_bound w (lo := lo + 1) (hi := hi) (j := j) (by omega) h2
          (fun t ht1 ht2 => hw t (by omega) ht2)
        omega
    · simp only [hml, ↓reduceIte]
      by_cases hmh : m = hi
      · simp only [hmh, ↓reduceIte]
        by_cases hjhi : j = hi
        · simp only [hjhi, ↓reduceIte]
          have hle := hlog_mono (rangeWeight_ge_self w (lo := lo) (hi := hi) h1 h2)
          rw [hjhi] at hle; omega
        · simp only [hjhi, ↓reduceIte]
          have hl : 2 * rangeWeight w lo (hi - 1) < rangeWeight w lo hi := by
            have := hspec.2.2.2.1 (by omega : lo < weightedMid w lo hi)
            rwa [show weightedMid w lo hi = hi from hmh] at this
          have hpos := rangeWeight_pos w (lo := lo) (hi := hi - 1) (by omega)
            (fun t ht1 ht2 => hw t ht1 (by omega))
          have hhl := hlog_half hpos (le_of_lt hl)
          have ih := wsearchDepth_bound w (lo := lo) (hi := hi - 1) (j := j) h1 (by omega)
            (fun t ht1 ht2 => hw t ht1 (by omega))
          omega
      · simp only [hmh, ↓reduceIte]
        by_cases hjm : j < m
        · simp only [hjm, ↓reduceIte]
          have hl := hspec.2.2.2.1 (by omega)
          have hpos := rangeWeight_pos w (lo := lo) (hi := m - 1) (by omega)
            (fun t ht1 ht2 => hw t ht1 (by omega))
          have hhl := hlog_half hpos (le_of_lt hl)
          have ih := wsearchDepth_bound w (lo := lo) (hi := m - 1) (j := j) h1 (by omega)
            (fun t ht1 ht2 => hw t ht1 (by omega))
          omega
        · simp only [hjm, ↓reduceIte]
          by_cases hjmeq : j = m
          · simp only [hjmeq, ↓reduceIte]
            have := hlog_mono (rangeWeight_ge_self w (lo := lo) (hi := hi) h1 h2)
            rw [← hjmeq]; omega
          · simp only [hjmeq, ↓reduceIte]
            have hr := hspec.2.2.2.2 (by omega)
            have hpos := rangeWeight_pos w (lo := m + 1) (hi := hi) (by omega)
              (fun t ht1 ht2 => hw t (by omega) ht2)
            have hhl := hlog_half hpos hr
            have ih := wsearchDepth_bound w (lo := m + 1) (hi := hi) (j := j) (by omega) h2
              (fun t ht1 ht2 => hw t (by omega) ht2)
            omega
  · simp only [hlt, ↓reduceDIte]
    have hjeq : j = lo := by omega
    have hheq : hi = lo := by omega
    subst hjeq hheq
    rw [rangeWeight_self]; omega
termination_by hi - lo
decreasing_by
  all_goals omega

/-- Leaves visited left-to-right by the weighted-median search tree on `[lo, hi]`. -/
@[expose] def wsearchLeaves (w : ℕ → ℕ) (lo hi : ℕ) : List ℕ :=
  if _h : lo < hi then
    let m := weightedMid w lo hi
    if m = lo then [lo] ++ wsearchLeaves w (lo + 1) hi
    else if m = hi then wsearchLeaves w lo (hi - 1) ++ [hi]
    else wsearchLeaves w lo (m - 1) ++ ([m] ++ wsearchLeaves w (m + 1) hi)
  else [lo]
termination_by hi - lo
decreasing_by
  · omega
  · omega
  · have := (weightedMid_spec w (le_of_lt _h)).2.1; omega
  · have := (weightedMid_spec w (le_of_lt _h)).1; omega

/-- The weighted-median search tree visits `[lo, hi]` in exact left-to-right order `lo, …, hi`. -/
theorem wsearchLeaves_eq (w : ℕ → ℕ) {lo hi : ℕ} (hle : lo ≤ hi) :
    wsearchLeaves w lo hi = (List.range (hi + 1 - lo)).map (lo + ·) := by
  rw [wsearchLeaves]
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceDIte]
    set m := weightedMid w lo hi
    have hspec := weightedMid_spec w (le_of_lt hlt)
    dsimp only at hspec ⊢
    by_cases hml : m = lo
    · simp only [hml, ↓reduceIte]
      have ih := wsearchLeaves_eq w (lo := lo + 1) (hi := hi) (by omega)
      rw [ih, show hi + 1 - lo = 1 + (hi + 1 - (lo + 1)) by omega, List.range_add,
        List.map_append, List.range_one, List.map_singleton, Nat.add_zero, List.map_map]
      congr 1; congr 1; funext t; simp only [Function.comp_apply]; omega
    · simp only [hml, ↓reduceIte]
      by_cases hmh : m = hi
      · simp only [hmh, ↓reduceIte]
        have ih := wsearchLeaves_eq w (lo := lo) (hi := hi - 1) (by omega)
        rw [ih, show hi + 1 - lo = (hi - 1 + 1 - lo) + 1 by omega, List.range_succ,
          List.map_append, List.map_singleton]
        congr 2; omega
      · simp only [hmh, ↓reduceIte]
        have ihL := wsearchLeaves_eq w (lo := lo) (hi := m - 1) (by omega)
        have ihR := wsearchLeaves_eq w (lo := m + 1) (hi := hi) (by omega)
        rw [ihL, ihR, show hi + 1 - lo = (m - 1 + 1 - lo) + (1 + (hi + 1 - (m + 1))) by omega,
          List.range_add, List.map_append, List.map_map]
        congr 1
        rw [List.range_add, List.map_append, List.range_one, List.map_singleton, List.map_map]
        congr 1
        · congr 1; simp; omega
        · congr 1; funext t; simp only [Function.comp_apply]; omega
  · simp only [hlt, ↓reduceDIte]
    have heq : hi = lo := by omega
    subst heq; simp
termination_by hi - lo
decreasing_by
  all_goals omega

end

end Papers.arxiv_2208_12543
