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

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge Labelings and Universal Ordered Trees (Section 4.1)

This module formalizes the combinatorial tree lemmas of Section 4.1 of Bodlaender, Groenland,
and Pilipczuk (`arXiv:2208.12543`):
* `OrderedTree`, `OrderedTree.depth`, `OrderedTree.numLeaves`, `OrderedTree.Embeds`;
* **Lemma 10 (`lem:conon`)**: `exists_edgeLabeling_conon` — every rooted ordered tree `T` with
  `N` leaves admits an edge labeling `λ` with pairwise distinct sibling labels and root-to-leaf
  total label length at most `⌈log₂ N⌉`;
* **Lemma 11 (`lem:universal-tree`)**: `universalTree`, `universalTree_depth`,
  `universalTree_numLeaves_le`, `universalTree_universal` — the Jurdziński–Lazić / Czerwiński et al.
  universal ordered tree `U_{n, k}` of depth `k` and leaf count `≤ 2 n * C(⌈log₂ n⌉ + k + 1, k)`;
* **Lemma 12 (`lem:stronger-embedding`)**: `universalTree_subtrees`,
  `universalTree_stronger_embedding` — subtree isomorphism and greedy child-allocation property
  for positive leaf budgets `n₁ + ... + nₚ ≤ n`, plus `stronger_embedding_zero_counterexample`
  witnessing the necessity of positivity (`nᵢ ≥ 1`).
-/

public section

namespace Papers.arxiv_2208_12543

/-! ### Ordered trees and embeddings -/

/-- A finite rooted ordered tree: each node carries an ordered list of child subtrees. -/
inductive OrderedTree where
  | node (children : List OrderedTree) : OrderedTree
  deriving Repr, Inhabited

namespace OrderedTree

/-- Children of the root of an ordered tree. -/
@[expose] def children : OrderedTree → List OrderedTree
  | .node cs => cs

/-- Depth of an ordered tree (maximum number of vertices on a root-to-leaf path, so a single
vertex has depth `1`, matching `arXiv:2208.12543` Section 2). -/
@[expose] def depth : OrderedTree → ℕ
  | .node [] => 1
  | .node (c :: cs) => 1 + max (depth c) (listMaxDepth cs)
where
  /-- Maximum depth over a list of sibling ordered trees. -/
  listMaxDepth : List OrderedTree → ℕ
    | [] => 0
    | t :: ts => max (depth t) (listMaxDepth ts)

theorem depth_nil : (OrderedTree.node []).depth = 1 := rfl
theorem depth_cons (c : OrderedTree) (cs : List OrderedTree) :
    (OrderedTree.node (c :: cs)).depth = 1 + max c.depth (depth.listMaxDepth cs) := rfl

/-- Every ordered tree has depth at least `1`. -/
theorem one_le_depth (T : OrderedTree) : 1 ≤ T.depth := by
  cases T with
  | node cs =>
    cases cs <;> simp [depth]

private theorem depth_le_listMaxDepth {t : OrderedTree} {ts : List OrderedTree} (ht : t ∈ ts) :
    t.depth ≤ depth.listMaxDepth ts := by
  induction ts with
  | nil => simp at ht
  | cons a as ih =>
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

private theorem listMaxDepth_le_iff {ts : List OrderedTree} {k : ℕ} :
    depth.listMaxDepth ts ≤ k ↔ ∀ t ∈ ts, t.depth ≤ k := by
  induction ts with
  | nil => simp [depth.listMaxDepth]
  | cons a as ih =>
    simp only [depth.listMaxDepth, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- For a non-leaf node, its depth is `1 + max_{c ∈ cs} c.depth`. -/
theorem depth_node_le_iff {cs : List OrderedTree} {k : ℕ} (hk : 1 ≤ k) :
    (OrderedTree.node cs).depth ≤ k ↔ ∀ c ∈ cs, c.depth ≤ k - 1 := by
  cases cs with
  | nil => simp [depth, hk]
  | cons c cs =>
    simp only [depth, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      have h1 : max c.depth (depth.listMaxDepth cs) ≤ k - 1 := by omega
      exact ⟨(le_max_left _ _).trans h1, listMaxDepth_le_iff.mp ((le_max_right _ _).trans h1)⟩
    · rintro ⟨hc, hcs⟩
      have h1 : max c.depth (depth.listMaxDepth cs) ≤ k - 1 :=
        max_le hc (listMaxDepth_le_iff.mpr hcs)
      omega

/-- Every child of a tree has strictly smaller depth. -/
theorem depth_lt_of_mem_children {c : OrderedTree} {cs : List OrderedTree} (hc : c ∈ cs) :
    c.depth < (OrderedTree.node cs).depth := by
  cases cs with
  | nil => simp at hc
  | cons a as =>
    simp only [depth, List.mem_cons] at hc ⊢
    rcases hc with rfl | hc
    · have := le_max_left c.depth (depth.listMaxDepth as); omega
    · have := (depth_le_listMaxDepth hc).trans (le_max_right a.depth (depth.listMaxDepth as))
      omega

/-- Number of leaves of an ordered tree. -/
@[expose] def numLeaves : OrderedTree → ℕ
  | .node [] => 1
  | .node (c :: cs) => numLeaves c + listNumLeaves cs
where
  /-- Sum of leaf counts over a list of sibling ordered trees. -/
  listNumLeaves : List OrderedTree → ℕ
    | [] => 0
    | t :: ts => numLeaves t + listNumLeaves ts

theorem numLeaves_nil : (OrderedTree.node []).numLeaves = 1 := rfl
theorem numLeaves_cons (c : OrderedTree) (cs : List OrderedTree) :
    (OrderedTree.node (c :: cs)).numLeaves = c.numLeaves + numLeaves.listNumLeaves cs := rfl

private theorem listNumLeaves_eq_sum (cs : List OrderedTree) :
    numLeaves.listNumLeaves cs = (cs.map numLeaves).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [numLeaves.listNumLeaves, ih]

private theorem listNumLeaves_append (cs ds : List OrderedTree) :
    numLeaves.listNumLeaves (cs ++ ds) =
      numLeaves.listNumLeaves cs + numLeaves.listNumLeaves ds := by
  simp [listNumLeaves_eq_sum]

/-- For a nonempty child list, `numLeaves (node cs)` is the sum of its children's leaf counts. -/
theorem numLeaves_node_of_ne_nil {cs : List OrderedTree} (h : cs ≠ []) :
    (OrderedTree.node cs).numLeaves = (cs.map numLeaves).sum := by
  cases cs with
  | nil => exact absurd rfl h
  | cons c cs => simp [numLeaves, listNumLeaves_eq_sum]

/-- Every ordered tree has at least `1` leaf. -/
theorem one_le_numLeaves (T : OrderedTree) : 1 ≤ T.numLeaves := by
  match T with
  | .node [] => simp [numLeaves]
  | .node (c :: cs) =>
    have hc := one_le_numLeaves c
    simp only [numLeaves]
    omega

/-- An order-preserving, root-preserving embedding of an ordered tree `S` into an ordered tree `T`
(`arXiv:2208.12543` Section 4.1, lines 561–565). -/
inductive Embeds : OrderedTree → OrderedTree → Prop where
  | node {cs ds : List OrderedTree} (f : Fin cs.length → Fin ds.length)
      (hmono : StrictMono f) (hrec : ∀ i : Fin cs.length, Embeds cs[i.1] ds[(f i).1]) :
      Embeds (.node cs) (.node ds)

/-- Reflexivity of ordered-tree embedding. -/
theorem Embeds.refl (T : OrderedTree) : T.Embeds T := by
  match T with
  | .node cs =>
    refine .node id strictMono_id fun i => ?_
    have hdepth : cs[i.1].depth < (OrderedTree.node cs).depth :=
      depth_lt_of_mem_children (List.getElem_mem _)
    exact Embeds.refl cs[i.1]
termination_by T.depth

/-- Transitivity of ordered-tree embedding. -/
theorem Embeds.trans {R S T : OrderedTree} (h₁ : R.Embeds S) (h₂ : S.Embeds T) : R.Embeds T := by
  cases h₁ with
  | @node cs ds f hf hrec₁ =>
    cases h₂ with
    | @node _ es g hg hrec₂ =>
      refine .node (g ∘ f) (hg.comp hf) fun i => ?_
      have hdepth : cs[i.1].depth < (OrderedTree.node cs).depth :=
        depth_lt_of_mem_children (List.getElem_mem _)
      exact (hrec₁ i).trans (hrec₂ (f i))
termination_by R.depth

/-! ### Lemma 10 (`lem:conon`): compact edge labeling of rooted trees -/

/-- MSB-first `p`-bit binary encoding of a natural number `x`. -/
@[expose] def toBitsMSB (p x : ℕ) : List Bool :=
  (List.range p).map fun i => x.testBit (p - 1 - i)

theorem length_toBitsMSB (p x : ℕ) : (toBitsMSB p x).length = p := by
  simp [toBitsMSB]

theorem getElem_toBitsMSB {p x i : ℕ} (hi : i < (toBitsMSB p x).length) :
    (toBitsMSB p x)[i] = x.testBit (p - 1 - i) := by
  simp [toBitsMSB]

/-- Longest common prefix of two bitstrings. -/
@[expose] def lcp : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => if a = b then a :: lcp as bs else []

theorem lcp_prefix_left (u v : List Bool) : lcp u v <+: u := by
  induction u generalizing v with
  | nil => exact List.nil_prefix
  | cons a as ih =>
    cases v with
    | nil => exact List.nil_prefix
    | cons b bs =>
      unfold lcp
      split_ifs with h
      · exact List.cons_prefix_cons.mpr ⟨rfl, ih bs⟩
      · exact List.nil_prefix

theorem lcp_prefix_right (u v : List Bool) : lcp u v <+: v := by
  induction u generalizing v with
  | nil => exact List.nil_prefix
  | cons a as ih =>
    cases v with
    | nil => exact List.nil_prefix
    | cons b bs =>
      unfold lcp
      split_ifs with h
      · subst h; exact List.cons_prefix_cons.mpr ⟨rfl, ih bs⟩
      · exact List.nil_prefix

theorem lcp_self (u : List Bool) : lcp u u = u := by
  induction u with
  | nil => rfl
  | cons a as ih => simp [lcp, ih]

theorem prefix_lcp_of_prefix {w u v : List Bool} (hu : w <+: u) (hv : w <+: v) :
    w <+: lcp u v := by
  induction w generalizing u v with
  | nil => exact List.nil_prefix
  | cons c cs ih =>
    cases u with
    | nil => cases hu; simp_all
    | cons a as =>
      cases v with
      | nil => cases hv; simp_all
      | cons b bs =>
        obtain ⟨rfl, hu'⟩ := List.cons_prefix_cons.mp hu
        obtain ⟨rfl, hv'⟩ := List.cons_prefix_cons.mp hv
        simp only [lcp, ↓reduceIte]
        exact List.cons_prefix_cons.mpr ⟨rfl, ih hu' hv'⟩

theorem lcp_length_le_left (u v : List Bool) : (lcp u v).length ≤ u.length :=
  (lcp_prefix_left u v).length_le

/-- If `u` and `v` have equal length and `u ≠ v`, they differ at index `(lcp u v).length`. -/
theorem lcp_diff_at {u v : List Bool} (hlen : u.length = v.length) (hne : u ≠ v) :
    ∃ (hlt : (lcp u v).length < u.length),
      u[(lcp u v).length]'hlt ≠ v[(lcp u v).length]'(hlen ▸ hlt) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen
      have hlen' : as.length = bs.length := by omega
      by_cases hab : a = b
      · subst hab
        have hne' : as ≠ bs := fun h => hne (by rw [h])
        obtain ⟨hlt, hdiff⟩ := ih hlen' hne'
        refine ⟨by simp [lcp, hlt], ?_⟩
        simpa [lcp] using hdiff
      · refine ⟨by simp [lcp, hab], ?_⟩
        simp [lcp, hab]

/-- MSB-first binary encoding respects `<` lexicographically: at the first bit where `x < y`
differ, `x` has `false` and `y` has `true`. -/
private theorem toBitsMSB_lt_at_first_diff {p x y : ℕ} (hxy : x < y) (hy : y < 2 ^ p) :
    let k := (lcp (toBitsMSB p x) (toBitsMSB p y)).length
    ∃ (hk : k < p), (toBitsMSB p x)[k]'(by rw [length_toBitsMSB]; exact hk) = false ∧
      (toBitsMSB p y)[k]'(by rw [length_toBitsMSB]; exact hk) = true := by
  have hne : toBitsMSB p x ≠ toBitsMSB p y := by
    intro heq
    have hbits : ∀ j : ℕ, x.testBit j = y.testBit j := by
      intro j
      by_cases hj : j < p
      · have h1 : (toBitsMSB p x)[p - 1 - j]'(by rw [length_toBitsMSB]; omega) =
            (toBitsMSB p y)[p - 1 - j]'(by rw [length_toBitsMSB]; omega) := by
          simp [heq]
        simp only [getElem_toBitsMSB] at h1
        rwa [show p - 1 - (p - 1 - j) = j by omega] at h1
      · have hxj : x.testBit j = false :=
          Nat.testBit_lt_two_pow
            (hxy.trans (hy.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))))
        have hyj : y.testBit j = false :=
          Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [hxj, hyj]
    exact hxy.ne (Nat.eq_of_testBit_eq hbits)
  obtain ⟨hlt, hdiff⟩ := lcp_diff_at (u := toBitsMSB p x) (v := toBitsMSB p y)
    (by simp [length_toBitsMSB]) hne
  have hk : (lcp (toBitsMSB p x) (toBitsMSB p y)).length < p := by
    rwa [length_toBitsMSB] at hlt
  refine ⟨hk, ?_⟩
  set k := (lcp (toBitsMSB p x) (toBitsMSB p y)).length
  have hagree_hi : ∀ j, p - 1 - k < j → x.testBit j = y.testBit j := by
    intro j hj
    by_cases hjp : j < p
    · have hi : p - 1 - j < k := by omega
      have hpl := lcp_prefix_left (toBitsMSB p x) (toBitsMSB p y)
      have hpr := lcp_prefix_right (toBitsMSB p x) (toBitsMSB p y)
      have h1 : (toBitsMSB p x)[p - 1 - j]'(by rw [length_toBitsMSB]; omega) =
          (lcp (toBitsMSB p x) (toBitsMSB p y))[p - 1 - j]'hi := (hpl.getElem hi).symm
      have h2 : (toBitsMSB p y)[p - 1 - j]'(by rw [length_toBitsMSB]; omega) =
          (lcp (toBitsMSB p x) (toBitsMSB p y))[p - 1 - j]'hi := (hpr.getElem hi).symm
      have h3 := h1.trans h2.symm
      simp only [getElem_toBitsMSB] at h3
      rwa [show p - 1 - (p - 1 - j) = j by omega] at h3
    · have hxj : x.testBit j = false :=
        Nat.testBit_lt_two_pow
          (hxy.trans (hy.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))))
      have hyj : y.testBit j = false :=
        Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [hxj, hyj]
  set b := p - 1 - k
  have hdiff' : x.testBit b ≠ y.testBit b := by
    simpa [getElem_toBitsMSB, b] using hdiff
  have hdiv_eq : x / 2 ^ (b + 1) = y / 2 ^ (b + 1) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    exact hagree_hi (j + (b + 1)) (by omega)
  have hmod_lt : x % 2 ^ (b + 1) < y % 2 ^ (b + 1) := by
    have hx := Nat.div_add_mod x (2 ^ (b + 1))
    have hy' := Nat.div_add_mod y (2 ^ (b + 1))
    rw [hdiv_eq] at hx
    omega
  have hxb_eq : x.testBit b = decide (2 ^ b ≤ x % 2 ^ (b + 1)) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h1 : (x % 2 ^ (b + 1)) / 2 ^ b = (x / 2 ^ b) % 2 := by
      rw [pow_succ, mul_comm (2 ^ b) 2, Nat.mod_mul_left_div_self]
    have h2 : x % 2 ^ (b + 1) < 2 ^ b * 2 := by
      rw [← pow_succ]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have h3 : (x % 2 ^ (b + 1)) / 2 ^ b < 2 := Nat.div_lt_of_lt_mul (by linarith)
    by_cases hle : 2 ^ b ≤ x % 2 ^ (b + 1)
    · have hq : (x % 2 ^ (b + 1)) / 2 ^ b = 1 := by
        have := Nat.div_le_div_right (c := 2 ^ b) hle
        rw [Nat.div_self (Nat.two_pow_pos b)] at this; omega
      simp [← h1, hq, hle]
    · have hq : (x % 2 ^ (b + 1)) / 2 ^ b = 0 := Nat.div_eq_of_lt (by omega)
      simp [← h1, hq, hle]
  have hyb_eq : y.testBit b = decide (2 ^ b ≤ y % 2 ^ (b + 1)) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h1 : (y % 2 ^ (b + 1)) / 2 ^ b = (y / 2 ^ b) % 2 := by
      rw [pow_succ, mul_comm (2 ^ b) 2, Nat.mod_mul_left_div_self]
    have h2 : y % 2 ^ (b + 1) < 2 ^ b * 2 := by
      rw [← pow_succ]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have h3 : (y % 2 ^ (b + 1)) / 2 ^ b < 2 := Nat.div_lt_of_lt_mul (by linarith)
    by_cases hle : 2 ^ b ≤ y % 2 ^ (b + 1)
    · have hq : (y % 2 ^ (b + 1)) / 2 ^ b = 1 := by
        have := Nat.div_le_div_right (c := 2 ^ b) hle
        rw [Nat.div_self (Nat.two_pow_pos b)] at this; omega
      simp [← h1, hq, hle]
    · have hq : (y % 2 ^ (b + 1)) / 2 ^ b = 0 := Nat.div_eq_of_lt (by omega)
      simp [← h1, hq, hle]
  rw [getElem_toBitsMSB, getElem_toBitsMSB]
  change x.testBit b = false ∧ y.testBit b = true
  cases hx : x.testBit b <;> cases hy' : y.testBit b
  · exact absurd (hx.trans hy'.symm) hdiff'
  · exact ⟨rfl, rfl⟩
  · rw [hxb_eq, decide_eq_true_iff] at hx
    rw [hyb_eq, decide_eq_false_iff_not] at hy'
    omega
  · exact absurd (hx.trans hy'.symm) hdiff'

/-- If `x ≤ y ≤ z < 2^p`, then `lcp (toBitsMSB p x) (toBitsMSB p z)` is a prefix of
`toBitsMSB p y`. -/
private theorem lcp_toBitsMSB_prefix_mid {p x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : z < 2 ^ p) :
    lcp (toBitsMSB p x) (toBitsMSB p z) <+: toBitsMSB p y := by
  by_cases hxz : x = z
  · have hyx : y = x := by omega
    subst hxz hyx; rw [lcp_self]
  · by_cases hxy' : x = y
    · subst hxy'; exact lcp_prefix_left _ _
    · by_cases hyz' : y = z
      · subst hyz'; exact lcp_prefix_right _ _
      · -- `x < y < z`: compare `k = |lcp(x, z)|` against `|lcp(x, y)|`.
        set s := lcp (toBitsMSB p x) (toBitsMSB p z)
        have hs_len : s.length ≤ p := by
          have h1 := lcp_length_le_left (toBitsMSB p x) (toBitsMSB p z)
          rwa [length_toBitsMSB] at h1
        rw [List.prefix_iff_eq_take]
        apply List.ext_getElem
        · rw [List.length_take, length_toBitsMSB, Nat.min_eq_left hs_len]
        · intro i hi₁ hi₂
          rw [List.getElem_take]
          have hpl := (lcp_prefix_left (toBitsMSB p x) (toBitsMSB p z)).getElem hi₁
          rw [hpl, getElem_toBitsMSB, getElem_toBitsMSB]
          have hdiv_xz : x / 2 ^ (p - s.length) = z / 2 ^ (p - s.length) := by
            apply Nat.eq_of_testBit_eq
            intro j
            rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
            by_cases hjp : j + (p - s.length) < p
            · set r := p - 1 - (j + (p - s.length))
              have hr : r < s.length := by omega
              have h1 := (lcp_prefix_left (toBitsMSB p x) (toBitsMSB p z)).getElem hr
              have h2 := (lcp_prefix_right (toBitsMSB p x) (toBitsMSB p z)).getElem hr
              have h3 := h1.symm.trans h2
              simp only [getElem_toBitsMSB] at h3
              rwa [show p - 1 - r = j + (p - s.length) by omega] at h3
            · have hxj : x.testBit (j + (p - s.length)) = false :=
                Nat.testBit_lt_two_pow ((hxy.trans hyz).trans_lt (hz.trans_le
                  (Nat.pow_le_pow_right (by norm_num) (by omega))))
              have hzj : z.testBit (j + (p - s.length)) = false :=
                Nat.testBit_lt_two_pow (hz.trans_le
                  (Nat.pow_le_pow_right (by norm_num) (by omega)))
              rw [hxj, hzj]
          have hdiv_xy : x / 2 ^ (p - s.length) = y / 2 ^ (p - s.length) :=
            le_antisymm (Nat.div_le_div_right hxy)
              ((Nat.div_le_div_right hyz).trans_eq hdiv_xz.symm)
          have hbit_eq : ∀ j, (x / 2 ^ (p - s.length)).testBit j =
              (y / 2 ^ (p - s.length)).testBit j := fun j => congrArg (·.testBit j) hdiv_xy
          have hb := hbit_eq (s.length - 1 - i)
          rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow,
            show (s.length - 1 - i) + (p - s.length) = p - 1 - i by omega] at hb
          exact hb

/-- If `a ≤ b < c ≤ d < 2^p`, then `lcp (toBitsMSB p a) (toBitsMSB p b)` and
`lcp (toBitsMSB p c) (toBitsMSB p d)` cannot be equal! -/
private theorem lcp_toBitsMSB_ne_of_disjoint {p a b c d : ℕ}
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (hd : d < 2 ^ p) :
    lcp (toBitsMSB p a) (toBitsMSB p b) ≠ lcp (toBitsMSB p c) (toBitsMSB p d) := by
  intro heq
  set s := lcp (toBitsMSB p a) (toBitsMSB p b)
  by_cases hab' : a = b
  · subst hab'
    have hpref : toBitsMSB p a <+: toBitsMSB p c := by
      have h1 : s <+: toBitsMSB p c := heq ▸ lcp_prefix_left (toBitsMSB p c) (toBitsMSB p d)
      simpa [s, lcp_self] using h1
    have heq_ac : toBitsMSB p a = toBitsMSB p c :=
      List.IsPrefix.eq_of_length hpref (by simp [length_toBitsMSB])
    obtain ⟨hk, _, _⟩ := toBitsMSB_lt_at_first_diff hbc (hcd.trans_lt hd)
    have hlen_lcp : (lcp (toBitsMSB p a) (toBitsMSB p c)).length = p := by
      rw [heq_ac, lcp_self, length_toBitsMSB]
    omega
  · by_cases hcd' : c = d
    · subst hcd'
      have hpref : toBitsMSB p c <+: toBitsMSB p b := by
        have h1 : s <+: toBitsMSB p b := lcp_prefix_right (toBitsMSB p a) (toBitsMSB p b)
        simpa [s, heq, lcp_self] using h1
      have heq_cb : toBitsMSB p c = toBitsMSB p b :=
        List.IsPrefix.eq_of_length hpref (by simp [length_toBitsMSB])
      obtain ⟨hk, _, _⟩ := toBitsMSB_lt_at_first_diff hbc hd
      have hlen_lcp : (lcp (toBitsMSB p b) (toBitsMSB p c)).length = p := by
        rw [heq_cb, lcp_self, length_toBitsMSB]
      omega
    · have hab_lt : a < b := Nat.lt_of_le_of_ne hab hab'
      have hcd_lt : c < d := Nat.lt_of_le_of_ne hcd hcd'
      obtain ⟨hk₁, _, htb⟩ := toBitsMSB_lt_at_first_diff hab_lt ((hbc.trans_le hcd).trans hd)
      obtain ⟨hk₂, hfc, _⟩ := toBitsMSB_lt_at_first_diff hcd_lt hd
      have hlt_bc := toBitsMSB_lt_at_first_diff hbc (hcd.trans_lt hd)
      obtain ⟨hk₃, hfb₃, htc₃⟩ := hlt_bc
      have hs_pref_b : s <+: toBitsMSB p b := lcp_prefix_right _ _
      have hs_pref_c : s <+: toBitsMSB p c := heq ▸ lcp_prefix_left _ _
      have hs_pref_bc : s <+: lcp (toBitsMSB p b) (toBitsMSB p c) :=
        prefix_lcp_of_prefix hs_pref_b hs_pref_c
      have hlen_le : s.length ≤ (lcp (toBitsMSB p b) (toBitsMSB p c)).length := hs_pref_bc.length_le
      have hlen_lt : s.length < (lcp (toBitsMSB p b) (toBitsMSB p c)).length ∨
          s.length = (lcp (toBitsMSB p b) (toBitsMSB p c)).length := lt_or_eq_of_le hlen_le
      rcases hlen_lt with hlt | hlen_eq
      · have hb_eq := (lcp_prefix_left (toBitsMSB p b) (toBitsMSB p c)).getElem hlt
        have hc_eq := (lcp_prefix_right (toBitsMSB p b) (toBitsMSB p c)).getElem hlt
        have hbc_eq : (toBitsMSB p b)[s.length]'(by rw [length_toBitsMSB]; exact hk₁) =
            (toBitsMSB p c)[s.length]'(by rw [length_toBitsMSB]; exact hk₁) :=
          hb_eq.symm.trans hc_eq
        have hfc' : (toBitsMSB p c)[s.length]'(by rw [length_toBitsMSB]; exact hk₁) = false := by
          simpa [s, heq] using hfc
        rw [htb, hfc'] at hbc_eq
        exact Bool.noConfusion hbc_eq
      · have hfb' : (toBitsMSB p b)[s.length]'(by rw [length_toBitsMSB]; exact hk₁) = false := by
          simpa [hlen_eq] using hfb₃
        rw [htb] at hfb'
        exact Bool.noConfusion hfb'

/-- An edge-labeled ordered tree: each child edge carries a binary string label `List Bool`. -/
inductive EdgeLabeledTree where
  | node (children : List (List Bool × EdgeLabeledTree)) : EdgeLabeledTree
  deriving Repr, Inhabited

/-- Underlying unlabeled ordered tree obtained by forgetting edge labels. -/
@[expose] def EdgeLabeledTree.toOrderedTree : EdgeLabeledTree → OrderedTree
  | .node cs => .node (listToOrderedTree cs)
where
  /-- Forget edge labels on a list of sibling `(label, child)` pairs. -/
  listToOrderedTree : List (List Bool × EdgeLabeledTree) → List OrderedTree
    | [] => []
    | p :: ps => p.2.toOrderedTree :: listToOrderedTree ps

private theorem EdgeLabeledTree.listToOrderedTree_eq_map (cs : List (List Bool × EdgeLabeledTree)) :
    EdgeLabeledTree.toOrderedTree.listToOrderedTree cs = cs.map (fun p => p.2.toOrderedTree) := by
  induction cs with
  | nil => rfl
  | cons p ps ih => simp [EdgeLabeledTree.toOrderedTree.listToOrderedTree, ih]

private theorem EdgeLabeledTree.toOrderedTree_node (cs : List (List Bool × EdgeLabeledTree)) :
    (EdgeLabeledTree.node cs).toOrderedTree = .node (cs.map fun p => p.2.toOrderedTree) := by
  simp [EdgeLabeledTree.toOrderedTree, EdgeLabeledTree.listToOrderedTree_eq_map]

/-- Sibling-distinctness predicate: at every node, the labels on edges to its children are
pairwise distinct. -/
@[expose] def EdgeLabeledTree.SiblingDistinct : EdgeLabeledTree → Prop
  | .node cs =>
      (cs.map Prod.fst).Nodup ∧ listSiblingDistinct cs
where
  /-- Sibling-distinctness predicate extended over a list of sibling subtrees. -/
  listSiblingDistinct : List (List Bool × EdgeLabeledTree) → Prop
    | [] => True
    | p :: ps => p.2.SiblingDistinct ∧ listSiblingDistinct ps

private theorem EdgeLabeledTree.listSiblingDistinct_iff (cs : List (List Bool × EdgeLabeledTree)) :
    EdgeLabeledTree.SiblingDistinct.listSiblingDistinct cs ↔ ∀ p ∈ cs, p.2.SiblingDistinct := by
  induction cs with
  | nil => simp [EdgeLabeledTree.SiblingDistinct.listSiblingDistinct]
  | cons p ps ih => simp [EdgeLabeledTree.SiblingDistinct.listSiblingDistinct, ih]

private theorem EdgeLabeledTree.siblingDistinct_node_iff (cs : List (List Bool × EdgeLabeledTree)) :
    (EdgeLabeledTree.node cs).SiblingDistinct ↔
      (cs.map Prod.fst).Nodup ∧ ∀ p ∈ cs, p.2.SiblingDistinct := by
  simp [EdgeLabeledTree.SiblingDistinct, EdgeLabeledTree.listSiblingDistinct_iff]

/-- Maximum total bit-length of edge labels along any root-to-leaf path. -/
@[expose] def EdgeLabeledTree.maxPathLabelLen : EdgeLabeledTree → ℕ
  | .node [] => 0
  | .node (p :: cs) => max (p.1.length + p.2.maxPathLabelLen) (listMax cs)
where
  /-- Maximum path label length over a list of sibling `(label, child)` pairs. -/
  listMax : List (List Bool × EdgeLabeledTree) → ℕ
    | [] => 0
    | p :: ps => max (p.1.length + p.2.maxPathLabelLen) (listMax ps)

private theorem maxPathLabelLen_node_le_iff {cs : List (List Bool × EdgeLabeledTree)} {m : ℕ} :
    (EdgeLabeledTree.node cs).maxPathLabelLen ≤ m ↔
      ∀ p ∈ cs, p.1.length + p.2.maxPathLabelLen ≤ m := by
  cases cs with
  | nil => simp [EdgeLabeledTree.maxPathLabelLen]
  | cons p ps =>
    simp only [EdgeLabeledTree.maxPathLabelLen, max_le_iff, List.mem_cons, forall_eq_or_imp]
    refine and_congr_right fun _ => ?_
    induction ps with
    | nil => simp [EdgeLabeledTree.maxPathLabelLen.listMax]
    | cons q qs ih =>
      simp [EdgeLabeledTree.maxPathLabelLen.listMax, max_le_iff, ih]

/-- Recursive builder for Lemma 10 (`lem:conon`), taking bit-width `p` and preorder leaf offset
`offset`, and returning the labeled tree for `T` with parent prefix `_pref`. -/
private def buildConon (p offset : ℕ) (_pref : List Bool) : OrderedTree → EdgeLabeledTree
  | .node [] => .node []
  | .node cs =>
      let η := lcp (toBitsMSB p offset) (toBitsMSB p (offset + (OrderedTree.node cs).numLeaves - 1))
      .node (buildChildren p offset η cs)
where
  buildChildren (p off : ℕ) (parentEta : List Bool) :
      List OrderedTree → List (List Bool × EdgeLabeledTree)
    | [] => []
    | c :: cs =>
        let cEta := lcp (toBitsMSB p off) (toBitsMSB p (off + c.numLeaves - 1))
        let lbl := cEta.drop parentEta.length
        (lbl, buildConon p off cEta c) :: buildChildren p (off + c.numLeaves) parentEta cs

private theorem buildConon_toOrderedTree (p offset : ℕ) (pref : List Bool) (T : OrderedTree) :
    (buildConon p offset pref T).toOrderedTree = T := by
  match T with
  | .node [] => simp [buildConon, EdgeLabeledTree.toOrderedTree_node]
  | .node (c :: cs) =>
    simp only [buildConon, EdgeLabeledTree.toOrderedTree_node]
    congr 1
    generalize lcp (toBitsMSB p offset) _ = parentEta
    have hmem : ∀ t ∈ (c :: cs), t.depth < (OrderedTree.node (c :: cs)).depth :=
      fun t ht => depth_lt_of_mem_children ht
    suffices h : ∀ (ts : List OrderedTree) (off : ℕ),
        (∀ t ∈ ts, t.depth < (OrderedTree.node (c :: cs)).depth) →
        (buildConon.buildChildren p off parentEta ts).map (fun x => x.2.toOrderedTree) = ts by
      exact h (c :: cs) offset hmem
    intro ts
    induction ts with
    | nil => intro _ _; rfl
    | cons t ts ih =>
      intro off ht
      simp only [buildConon.buildChildren, List.map_cons]
      have hdepth : t.depth < (OrderedTree.node (c :: cs)).depth := ht t (List.mem_cons_self ..)
      exact congrArg₂ List.cons (buildConon_toOrderedTree p off _ t)
        (ih (off + t.numLeaves) fun u hu => ht u (List.mem_cons_of_mem t hu))
termination_by T.depth

private theorem buildConon_props (p offset : ℕ) (T : OrderedTree)
    (hbound : offset + T.numLeaves ≤ 2 ^ p) :
    let η := lcp (toBitsMSB p offset) (toBitsMSB p (offset + T.numLeaves - 1))
    (buildConon p offset η T).SiblingDistinct ∧
    η.length + (buildConon p offset η T).maxPathLabelLen ≤ p := by
  match T with
  | .node [] =>
    have hlen : (lcp (toBitsMSB p offset) (toBitsMSB p (offset + 1 - 1))).length ≤ p := by
      have := lcp_length_le_left (toBitsMSB p offset) (toBitsMSB p (offset + 1 - 1))
      rwa [length_toBitsMSB] at this
    refine ⟨?_, ?_⟩
    · simp [buildConon, EdgeLabeledTree.siblingDistinct_node_iff]
    · simpa [buildConon, EdgeLabeledTree.maxPathLabelLen, numLeaves] using hlen
  | .node (c :: cs) =>
    set T0 : OrderedTree := .node (c :: cs)
    set η := lcp (toBitsMSB p offset) (toBitsMSB p (offset + T0.numLeaves - 1))
    have hT0_sum : T0.numLeaves = ((c :: cs).map numLeaves).sum :=
      numLeaves_node_of_ne_nil (List.cons_ne_nil c cs)
    have hchildren : ∀ (ts : List OrderedTree) (off : ℕ),
        (∀ t ∈ ts, t.depth < T0.depth) →
        offset ≤ off → off + (ts.map numLeaves).sum ≤ offset + T0.numLeaves →
        ((buildConon.buildChildren p off η ts).map Prod.fst).Nodup ∧
        (∀ q ∈ buildConon.buildChildren p off η ts,
          q.2.SiblingDistinct ∧ η.length + (q.1.length + q.2.maxPathLabelLen) ≤ p) ∧
        (∀ lbl ∈ (buildConon.buildChildren p off η ts).map Prod.fst,
          ∃ a b, off ≤ a ∧ a ≤ b ∧ b < off + (ts.map numLeaves).sum ∧
            η ++ lbl = lcp (toBitsMSB p a) (toBitsMSB p b)) := by
      intro ts
      induction ts with
      | nil =>
        intro off _ _ _
        simp [buildConon.buildChildren]
      | cons t ts ih =>
        intro off hdepth hoff hsum
        have ht_pos : 1 ≤ t.numLeaves := one_le_numLeaves t
        have hts_sum : ((t :: ts).map numLeaves).sum = t.numLeaves + (ts.map numLeaves).sum := by
          simp
        have ht_bound : off + t.numLeaves ≤ 2 ^ p := by omega
        have ht_depth : t.depth < T0.depth := hdepth t (List.mem_cons_self ..)
        have ⟨ht_dist, ht_len⟩ := buildConon_props p off t ht_bound
        set tEta := lcp (toBitsMSB p off) (toBitsMSB p (off + t.numLeaves - 1))
        set tLbl := tEta.drop η.length
        have hη_pref_t : η <+: tEta := by
          refine prefix_lcp_of_prefix ?_ ?_
          · exact lcp_toBitsMSB_prefix_mid hoff (by omega) (by omega)
          · exact lcp_toBitsMSB_prefix_mid (by omega) (by omega) (by omega)
        have hη_append : η ++ tLbl = tEta := by
          rcases hη_pref_t with ⟨rest, hrest⟩
          simp [tLbl, ← hrest]
        have hlen_add : η.length + tLbl.length = tEta.length := by
          rw [← List.length_append, hη_append]
        have ⟨ih_nodup, ih_rec, ih_ranges⟩ := ih (off + t.numLeaves)
          (fun u hu => hdepth u (List.mem_cons_of_mem t hu))
          (by omega) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · simp only [buildConon.buildChildren, List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => ?_, ih_nodup⟩
          obtain ⟨a, b, ha, hab, hb, hrange⟩ := ih_ranges tLbl hmem
          have hne := lcp_toBitsMSB_ne_of_disjoint (p := p) (a := off)
            (b := off + t.numLeaves - 1) (c := a) (d := b) (by omega) (by omega) hab (by omega)
          exact hne (hη_append.symm.trans hrange)
        · intro q hq
          simp only [buildConon.buildChildren, List.mem_cons] at hq
          rcases hq with rfl | hq
          · refine ⟨ht_dist, ?_⟩
            change η.length + (tLbl.length + (buildConon p off tEta t).maxPathLabelLen) ≤ p
            omega
          · exact ih_rec q hq
        · intro lbl hlbl
          simp only [buildConon.buildChildren, List.map_cons, List.mem_cons] at hlbl
          rcases hlbl with rfl | hlbl
          · exact ⟨off, off + t.numLeaves - 1, le_rfl, by omega, by omega, hη_append⟩
          · obtain ⟨a, b, ha, hab, hb, hr⟩ := ih_ranges lbl hlbl
            exact ⟨a, b, by omega, hab, by omega, hr⟩
    have ⟨hnodup, hrec, _⟩ := hchildren (c :: cs) offset
      (fun t ht => depth_lt_of_mem_children ht) le_rfl (by omega)
    refine ⟨?_, ?_⟩
    · change (buildConon p offset η (.node (c :: cs))).SiblingDistinct
      simp only [buildConon, EdgeLabeledTree.siblingDistinct_node_iff]
      exact ⟨hnodup, fun q hq => (hrec q hq).1⟩
    · have hη_le : η.length ≤ p := by
        have := lcp_length_le_left (toBitsMSB p offset) (toBitsMSB p (offset + T0.numLeaves - 1))
        rwa [length_toBitsMSB] at this
      suffices hmax : (buildConon p offset η (.node (c :: cs))).maxPathLabelLen ≤ p - η.length by
        change η.length + (buildConon p offset η (.node (c :: cs))).maxPathLabelLen ≤ p
        omega
      simp only [buildConon]
      rw [maxPathLabelLen_node_le_iff]
      intro q hq
      have := (hrec q hq).2
      omega
termination_by T.depth

/-- **Lemma 10 (`lem:conon`, `arXiv:2208.12543` lines 534–557)**:
Every rooted ordered tree `T` with `N = T.numLeaves` leaves admits an edge labeling `L`
(with `L.toOrderedTree = T`) such that sibling edge labels are pairwise distinct and every
root-to-leaf path has total label length at most `⌈log₂ N⌉`. -/
theorem exists_edgeLabeling_conon (T : OrderedTree) :
    ∃ L : EdgeLabeledTree, L.toOrderedTree = T ∧ L.SiblingDistinct ∧
      L.maxPathLabelLen ≤ Nat.clog 2 T.numLeaves := by
  set p := Nat.clog 2 T.numLeaves
  have hbound : 0 + T.numLeaves ≤ 2 ^ p := by
    rw [zero_add]
    exact Nat.le_pow_clog (by norm_num) T.numLeaves
  set η := lcp (toBitsMSB p 0) (toBitsMSB p (0 + T.numLeaves - 1))
  have ⟨hdist, hlen⟩ := buildConon_props p 0 T hbound
  exact ⟨buildConon p 0 η T, buildConon_toOrderedTree p 0 η T, hdist,
    (Nat.le_add_left _ _).trans hlen⟩

/-! ### Lemmas 11 & 12 (`lem:universal-tree`, `lem:stronger-embedding`): Universal ordered trees -/

/-- Recursive construction of the `(n, k)`-universal ordered tree `U_{n, k}`
(Jurdziński–Lazić 2017; Czerwiński et al. 2019, Theorem 2.2; `arXiv:2208.12543` Section 4.1).
For `n ≥ 1` and `k ≥ 1`, `universalTree n k` has depth `k` and embeds every ordered tree of
depth `≤ k` and `≤ n` leaves. -/
def universalTreeChildren (n k : ℕ) : List OrderedTree :=
  if k ≤ 1 ∨ n = 0 then []
  else if n = 1 then [.node (universalTreeChildren 1 (k - 1))]
  else
    universalTreeChildren (n / 2) k ++
    [.node (universalTreeChildren n (k - 1))] ++
    universalTreeChildren (n / 2) k
termination_by (k, n)
decreasing_by
  · left; omega
  · right; exact Nat.div_lt_self (by omega) (by norm_num)
  · left; omega

/-- The `(n, k)`-universal ordered tree `U_{n, k}`. -/
@[expose] def universalTree (n k : ℕ) : OrderedTree :=
  .node (universalTreeChildren n k)

theorem universalTree_eq (n k : ℕ) :
    universalTree n k = (.node (universalTreeChildren n k)) := rfl

theorem universalTreeChildren_eq_nil_of_le_one {n k : ℕ} (hk : k ≤ 1) :
    universalTreeChildren n k = [] := by
  conv_lhs => unfold universalTreeChildren
  simp [hk]

theorem universalTreeChildren_eq_nil_of_zero {k : ℕ} :
    universalTreeChildren 0 k = [] := by
  conv_lhs => unfold universalTreeChildren
  simp

theorem universalTreeChildren_one {k : ℕ} (hk : 2 ≤ k) :
    universalTreeChildren 1 k = [universalTree 1 (k - 1)] := by
  conv_lhs => unfold universalTreeChildren
  have h1 : ¬ (k ≤ 1) := by omega
  simp [h1, universalTree]

theorem universalTreeChildren_step {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    universalTreeChildren n k =
      universalTreeChildren (n / 2) k ++ [universalTree n (k - 1)] ++
        universalTreeChildren (n / 2) k := by
  conv_lhs => unfold universalTreeChildren
  have h1 : ¬ (k ≤ 1 ∨ n = 0) := by omega
  have h2 : n ≠ 1 := by omega
  simp [h1, h2, universalTree]

/-- **Lemma 12 (`lem:stronger-embedding`, part 1 — children)**:
For `k ≥ 2` and `n ≥ 1`, every child of the root of `U_{n, k}` is equal to `U_{n', k - 1}` for
some `1 ≤ n' ≤ n`. -/
theorem mem_universalTreeChildren_iff {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ∀ t ∈ universalTreeChildren n k, ∃ n', 1 ≤ n' ∧ n' ≤ n ∧ t = universalTree n' (k - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht
    by_cases hn1 : n = 1
    · subst hn1
      rw [universalTreeChildren_one hk, List.mem_singleton] at ht
      exact ⟨1, le_rfl, le_rfl, ht⟩
    · have hn2 : 2 ≤ n := by omega
      rw [universalTreeChildren_step hn2 hk] at ht
      simp only [List.mem_append, List.mem_singleton] at ht
      rcases ht with (ht | rfl) | ht
      · obtain ⟨n', h1, h2, rfl⟩ := ih (n / 2) (Nat.div_lt_self (by omega) (by norm_num))
          (by omega) t ht
        exact ⟨n', h1, h2.trans (Nat.div_le_self n 2), rfl⟩
      · exact ⟨n, hn, le_rfl, rfl⟩
      · obtain ⟨n', h1, h2, rfl⟩ := ih (n / 2) (Nat.div_lt_self (by omega) (by norm_num))
          (by omega) t ht
        exact ⟨n', h1, h2.trans (Nat.div_le_self n 2), rfl⟩

/-- Subtree relation on ordered trees: `S` is a subtree of `T` (at any depth). -/
inductive IsSubtree : OrderedTree → OrderedTree → Prop where
  | refl (T : OrderedTree) : IsSubtree T T
  | child {S c : OrderedTree} {cs : List OrderedTree} (hc : c ∈ cs) (h : IsSubtree S c) :
      IsSubtree S (.node cs)

/-- **Lemma 12 (`lem:stronger-embedding`, part 1 — all subtrees)**:
Every subtree of `U_{n, k}` (`n ≥ 1, k ≥ 1`) is equal to `U_{n', k'}` for some `1 ≤ n' ≤ n` and
`1 ≤ k' ≤ k`. -/
theorem universalTree_subtrees {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {S : OrderedTree}
    (hS : IsSubtree S (universalTree n k)) :
    ∃ n' k', 1 ≤ n' ∧ n' ≤ n ∧ 1 ≤ k' ∧ k' ≤ k ∧ S = universalTree n' k' := by
  induction k generalizing n S with
  | zero => omega
  | succ k ih =>
    cases hS with
    | refl => exact ⟨n, k + 1, hn, le_rfl, hk, le_rfl, rfl⟩
    | child hc hsub =>
      rename_i c
      by_cases hk0 : k = 0
      · subst hk0
        rw [universalTreeChildren_eq_nil_of_le_one (by omega)] at hc
        simp at hc
      · have hk2 : 2 ≤ k + 1 := by omega
        obtain ⟨m, hm1, hmn, rfl⟩ := mem_universalTreeChildren_iff hn hk2 c hc
        rw [Nat.add_sub_cancel] at hsub
        obtain ⟨n', k', h1, h2, h3, h4, rfl⟩ := ih hm1 (by omega) hsub
        exact ⟨n', k', h1, h2.trans hmn, h3, h4.trans (Nat.le_succ k), rfl⟩

/-- **Lemma 11 (`lem:universal-tree`, depth)**:
For `n ≥ 1` and `k ≥ 1`, `universalTree n k` has depth exactly `k`. -/
theorem universalTree_depth {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (universalTree n k).depth = k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp [universalTree, universalTreeChildren_eq_nil_of_le_one le_rfl, depth]
    · have hk2 : 2 ≤ k + 1 := by omega
      apply le_antisymm
      · rw [universalTree, depth_node_le_iff (by omega)]
        intro c hc
        obtain ⟨n', hn'1, _, rfl⟩ := mem_universalTreeChildren_iff hn hk2 c hc
        rw [Nat.add_sub_cancel, ih hn'1 (by omega)]
      · have hmem : universalTree n k ∈ universalTreeChildren n (k + 1) := by
          by_cases hn1 : n = 1
          · subst hn1; simp [universalTreeChildren_one hk2]
          · rw [universalTreeChildren_step (by omega) hk2]; simp
        have hlt := depth_lt_of_mem_children hmem
        rw [ih hn (by omega)] at hlt
        exact hlt

/-- Leaf-count recurrence for `universalTree n k`. -/
private theorem universalTree_numLeaves_step {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (universalTree n k).numLeaves =
      2 * (universalTree (n / 2) k).numLeaves + (universalTree n (k - 1)).numLeaves := by
  have hne : universalTreeChildren n k ≠ [] := by
    rw [universalTreeChildren_step hn hk]; simp
  have hne_half : universalTreeChildren (n / 2) k ≠ [] := by
    by_cases h1 : n / 2 = 1
    · rw [h1, universalTreeChildren_one hk]; simp
    · rw [universalTreeChildren_step (by omega) hk]; simp
  rw [universalTree, numLeaves_node_of_ne_nil hne, universalTreeChildren_step hn hk]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  have hhalf : (universalTree (n / 2) k).numLeaves =
      ((universalTreeChildren (n / 2) k).map numLeaves).sum :=
    numLeaves_node_of_ne_nil hne_half
  rw [← hhalf]
  ring

/-- Sharp binomial bound on the number of leaves of `U_{n, k}`:
`numLeaves (U_{n, k}) ≤ n * C(⌊log₂ n⌋ + k - 1, k - 1)`. -/
theorem universalTree_numLeaves_le_sharp {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (universalTree n k).numLeaves ≤ n * Nat.choose (Nat.log 2 n + k - 1) (k - 1) := by
  induction k generalizing n with
  | zero => omega
  | succ k ihk =>
    by_cases hk0 : k = 0
    · subst hk0
      simp [universalTree, universalTreeChildren_eq_nil_of_le_one le_rfl, numLeaves, hn]
    · induction n using Nat.strong_induction_on with
      | ind n ihn =>
        by_cases hn1 : n = 1
        · subst hn1
          have hmem : universalTreeChildren 1 (k + 1) = [universalTree 1 k] :=
            universalTreeChildren_one (by omega)
          have hl : (universalTree 1 (k + 1)).numLeaves = (universalTree 1 k).numLeaves := by
            rw [universalTree, numLeaves_node_of_ne_nil (by rw [hmem]; simp), hmem]
            simp
          rw [hl]
          have hih := ihk le_rfl (by omega)
          simpa using hih
        · have hn2 : 2 ≤ n := by omega
          have hk2 : 2 ≤ k + 1 := by omega
          rw [universalTree_numLeaves_step hn2 hk2, Nat.add_sub_cancel]
          have h1 := ihn (n / 2) (Nat.div_lt_self (by omega) (by norm_num)) (by omega)
          have h2 := ihk hn (by omega)
          have hlog : Nat.log 2 (n / 2) + 1 = Nat.log 2 n := by
            have := Nat.log_div_base 2 n
            have hpos : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
            omega
          have hhalf_le : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
          have hA : 2 * (universalTree (n / 2) (k + 1)).numLeaves ≤
              n * Nat.choose (Nat.log 2 n + k - 1) k := by
            have h1' : (universalTree (n / 2) (k + 1)).numLeaves ≤
                (n / 2) * Nat.choose (Nat.log 2 n + k - 1) k := by
              have heq : Nat.log 2 (n / 2) + (k + 1) - 1 = Nat.log 2 n + k - 1 := by omega
              rw [heq, Nat.add_sub_cancel] at h1
              exact h1
            calc 2 * (universalTree (n / 2) (k + 1)).numLeaves
                ≤ 2 * ((n / 2) * Nat.choose (Nat.log 2 n + k - 1) k) := Nat.mul_le_mul_left 2 h1'
              _ = (2 * (n / 2)) * Nat.choose (Nat.log 2 n + k - 1) k := by ring
              _ ≤ n * Nat.choose (Nat.log 2 n + k - 1) k := Nat.mul_le_mul_right _ hhalf_le
          have hB : (universalTree n k).numLeaves ≤
              n * Nat.choose (Nat.log 2 n + k - 1) (k - 1) := h2
          have hpascal : Nat.choose (Nat.log 2 n + k - 1) k +
              Nat.choose (Nat.log 2 n + k - 1) (k - 1) =
              Nat.choose (Nat.log 2 n + k) k := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
            have heq : Nat.log 2 n + (m + 1) - 1 = Nat.log 2 n + m := by omega
            have hm1 : (m + 1) - 1 = m := by omega
            rw [heq, hm1, add_comm, ← Nat.choose_succ_succ]
            rfl
          have heq2 : Nat.log 2 n + (k + 1) - 1 = Nat.log 2 n + k := by omega
          rw [heq2]
          calc 2 * (universalTree (n / 2) (k + 1)).numLeaves + (universalTree n k).numLeaves
              ≤ n * Nat.choose (Nat.log 2 n + k - 1) k +
                  n * Nat.choose (Nat.log 2 n + k - 1) (k - 1) := Nat.add_le_add hA hB
            _ = n * (Nat.choose (Nat.log 2 n + k - 1) k +
                  Nat.choose (Nat.log 2 n + k - 1) (k - 1)) := by rw [← Nat.mul_add]
            _ = n * Nat.choose (Nat.log 2 n + k) k := by rw [hpascal]

/-- **Lemma 11 (`lem:universal-tree`, leaf count bound)**:
`U_{n, k}` has at most `2 * n * C(⌈log₂ n⌉ + k + 1, k)` leaves. -/
theorem universalTree_numLeaves_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (universalTree n k).numLeaves ≤ 2 * n * Nat.choose (Nat.clog 2 n + k + 1) k := by
  have hsharp := universalTree_numLeaves_le_sharp hn hk
  have hlog : Nat.log 2 n ≤ Nat.clog 2 n := Nat.log_le_clog 2 n
  have hch1 : Nat.choose (Nat.log 2 n + k - 1) (k - 1) ≤
      Nat.choose (Nat.clog 2 n + k) (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  have hch2 : Nat.choose (Nat.clog 2 n + k) (k - 1) ≤
      Nat.choose (Nat.clog 2 n + k + 1) k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    change Nat.choose (Nat.clog 2 n + (m + 1)) m ≤
      Nat.choose (Nat.clog 2 n + (m + 1) + 1) (m + 1)
    rw [Nat.choose_succ_succ]
    exact Nat.le_add_right _ _
  calc (universalTree n k).numLeaves
      ≤ n * Nat.choose (Nat.log 2 n + k - 1) (k - 1) := hsharp
    _ ≤ n * Nat.choose (Nat.clog 2 n + k + 1) k := Nat.mul_le_mul_left n (hch1.trans hch2)
    _ ≤ 2 * n * Nat.choose (Nat.clog 2 n + k + 1) k := by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)

/-- **Asymptotic leaf bound** (`arXiv:2208.12543` line 585):
`U_{n, k}` has at most `8 * 2 ^ k * n ^ 2` leaves (`O(2^k * n^2)`). -/
theorem universalTree_numLeaves_le_two_pow_mul_sq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (universalTree n k).numLeaves ≤ 8 * 2 ^ k * n ^ 2 := by
  have h1 := universalTree_numLeaves_le hn hk
  have hch : Nat.choose (Nat.clog 2 n + k + 1) k ≤ 2 ^ (Nat.clog 2 n + k + 1) := by
    rw [← Nat.sum_range_choose]
    exact Finset.single_le_sum (f := fun j => (Nat.clog 2 n + k + 1).choose j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hclog : 2 ^ Nat.clog 2 n ≤ 2 * n := by
    by_cases hn1 : n = 1
    · subst hn1; simp
    · have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
      have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
        Nat.pow_pred_clog_lt_self (b := 2) (by omega)
      have heq : 2 ^ Nat.clog 2 n = 2 ^ (Nat.clog 2 n - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hpos]
      omega
  have hpow : 2 ^ (Nat.clog 2 n + k + 1) ≤ 4 * 2 ^ k * n := by
    rw [pow_add, pow_add, pow_one]
    calc 2 ^ Nat.clog 2 n * 2 ^ k * 2
        ≤ (2 * n) * 2 ^ k * 2 := by gcongr
      _ = 4 * 2 ^ k * n := by ring
  calc (universalTree n k).numLeaves
      ≤ 2 * n * Nat.choose (Nat.clog 2 n + k + 1) k := h1
    _ ≤ 2 * n * 2 ^ (Nat.clog 2 n + k + 1) := Nat.mul_le_mul_left _ hch
    _ ≤ 2 * n * (4 * 2 ^ k * n) := Nat.mul_le_mul_left _ hpow
    _ = 8 * 2 ^ k * n ^ 2 := by ring

/-- Helper for splitting a list of positive integers summing to `≤ n` around `n / 2`. -/
private theorem split_list_around_half {n : ℕ} {ns : List ℕ}
    (hsum : ns.sum ≤ n) :
    ns.sum ≤ n / 2 ∨
    ∃ (l r : List ℕ) (m : ℕ), ns = l ++ [m] ++ r ∧
      l.sum ≤ n / 2 ∧ m ≤ n ∧ r.sum ≤ n / 2 := by
  by_cases hle : ns.sum ≤ n / 2
  · exact Or.inl hle
  · right
    suffices hgen : ∀ (ys : List ℕ) (acc : ℕ), acc ≤ n / 2 → acc + ys.sum > n / 2 →
        acc + ys.sum ≤ n →
        ∃ (l r : List ℕ) (m : ℕ), ys = l ++ [m] ++ r ∧
          acc + l.sum ≤ n / 2 ∧ m ≤ n ∧ r.sum ≤ n / 2 by
      obtain ⟨l, r, m, heq, hl, hm, hr⟩ := hgen ns 0 (Nat.zero_le _)
        (by omega) (by simpa using hsum)
      exact ⟨l, r, m, heq, by simpa using hl, hm, hr⟩
    intro ys
    induction ys with
    | nil => intro acc h1 h2 _; simp at h2; omega
    | cons y ys' ihy =>
      intro acc hacc hgt hle'
      by_cases hstep : acc + y ≤ n / 2
      · obtain ⟨l, r, m, heq, hl, hm, hr⟩ := ihy (acc + y) hstep
          (by simp only [List.sum_cons] at hgt; omega)
          (by simp only [List.sum_cons] at hle'; omega)
        refine ⟨y :: l, r, m, by simp [heq], ?_, hm, hr⟩
        simp only [List.sum_cons]; omega
      · refine ⟨[], ys', y, by simp, by simpa using hacc, ?_, ?_⟩
        · simp only [List.sum_cons] at hle'; omega
        · simp only [List.sum_cons] at hle'; omega

/-- **Lemma 12 (`lem:stronger-embedding`, part 2 — child allocation)**:
For `n ≥ 1`, `k ≥ 2`, and any list of positive integers `ns` with `ns.sum ≤ n`, there exists a
strictly monotone index map `f : Fin ns.length → Fin (universalTreeChildren n k).length` such
that for every `i`, the `(f i)`-th child of `U_{n, k}` is `U_{n'_i, k - 1}` for some
`n'_i ≥ ns[i]`. -/
theorem universalTree_stronger_embedding {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (ns : List ℕ) (hpos : ∀ x ∈ ns, 1 ≤ x) (hsum : ns.sum ≤ n) :
    ∃ (f : Fin ns.length → Fin (universalTreeChildren n k).length),
      StrictMono f ∧
      ∀ i : Fin ns.length, ∃ n' : ℕ, ns[i.1] ≤ n' ∧ n' ≤ n ∧
        (universalTreeChildren n k)[(f i).1] = universalTree n' (k - 1) := by
  induction n using Nat.strong_induction_on generalizing ns with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      have hch1 : universalTreeChildren 1 k = [universalTree 1 (k - 1)] :=
        universalTreeChildren_one hk
      have hlen1 : (universalTreeChildren 1 k).length = 1 := by rw [hch1]; rfl
      cases ns with
      | nil => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      | cons x xs =>
        have hx1 : 1 ≤ x := hpos x (List.mem_cons_self ..)
        cases xs with
        | nil =>
          refine ⟨fun _ => ⟨0, by omega⟩, fun i j hij => ?_, fun i => ⟨1, ?_, le_rfl, ?_⟩⟩
          · have hi : i.1 < 1 := i.2
            have hj : j.1 < 1 := j.2
            have hlt : i.1 < j.1 := hij
            omega
          · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
            have hi : i.1 = 0 := by have := i.2; change i.1 < 1 at this; omega
            simp only [hi, List.getElem_cons_zero]
            exact hsum
          · simp [hch1]
        | cons y ys =>
          have hy1 : 1 ≤ y := hpos y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          simp only [List.sum_cons] at hsum
          omega
    · have hn2 : 2 ≤ n := by omega
      have hdiv_lt : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
      have hdiv_pos : 1 ≤ n / 2 := by omega
      have hstep := universalTreeChildren_step hn2 hk
      set L := universalTreeChildren (n / 2) k
      set M := universalTree n (k - 1)
      have hlen_step : (universalTreeChildren n k).length = L.length + 1 + L.length := by
        rw [hstep]; simp only [L, List.length_append, List.length_singleton]
      rcases split_list_around_half hsum with hle | ⟨l, r, m, hns_eq, hl, hm, hr⟩
      · obtain ⟨f, hmono, hf⟩ := ih (n / 2) hdiv_lt hdiv_pos ns hpos hle
        refine ⟨fun i => ⟨(f i).1, by
            rw [hlen_step]; have hlt : (f i).1 < L.length := (f i).2; omega⟩,
          fun i j hij => hmono hij, fun i => ?_⟩
        obtain ⟨n', h1, h2, h3⟩ := hf i
        refine ⟨n', h1, h2.trans (Nat.div_le_self n 2), ?_⟩
        have hidx : (universalTreeChildren n k)[(f i).1]'(by
              rw [hlen_step]; have hlt : (f i).1 < L.length := (f i).2; omega) =
            L[(f i).1]'(f i).2 := by
          simp only [hstep, L, List.append_assoc]
          exact List.getElem_append_left (f i).2
        exact hidx.trans h3
      · have hl_pos : ∀ x ∈ l, 1 ≤ x := fun x hx =>
          hpos x (by rw [hns_eq]; simp [hx])
        have hr_pos : ∀ x ∈ r, 1 ≤ x := fun x hx =>
          hpos x (by rw [hns_eq]; simp [hx])
        obtain ⟨fl, hmonol, hfl⟩ := ih (n / 2) hdiv_lt hdiv_pos l hl_pos hl
        obtain ⟨fr, hmonor, hfr⟩ := ih (n / 2) hdiv_lt hdiv_pos r hr_pos hr
        have hns_len : ns.length = l.length + 1 + r.length := by
          rw [hns_eq]; simp only [List.length_append, List.length_singleton]
        let f : Fin ns.length → Fin (universalTreeChildren n k).length := fun i =>
          if h1 : i.1 < l.length then
            ⟨(fl ⟨i.1, h1⟩).1, by
              rw [hlen_step]; have hlt : (fl ⟨i.1, h1⟩).1 < L.length := (fl ⟨i.1, h1⟩).2; omega⟩
          else if h2 : i.1 = l.length then
            ⟨L.length, by rw [hlen_step]; omega⟩
          else
            ⟨L.length + 1 + (fr ⟨i.1 - (l.length + 1), by omega⟩).1, by
              rw [hlen_step]
              have hlt : (fr ⟨i.1 - (l.length + 1), by omega⟩).1 < L.length :=
                (fr ⟨i.1 - (l.length + 1), by omega⟩).2
              omega⟩
        refine ⟨f, ?_, ?_⟩
        · intro i j hij
          dsimp only [f]
          split_ifs with hi1 hj1 hj2 hj1' hj2' hj1'' hj2''
          · exact hmonol (show (⟨i.1, hi1⟩ : Fin l.length) < ⟨j.1, hj1⟩ from hij)
          · exact (fl ⟨i.1, hi1⟩).2
          · change (fl ⟨i.1, hi1⟩).1 < L.length + 1 + (fr _).1
            have hlt : (fl ⟨i.1, hi1⟩).1 < L.length := (fl ⟨i.1, hi1⟩).2
            omega
          · omega
          · omega
          · change L.length < L.length + 1 + (fr _).1; omega
          · omega
          · omega
          · have hlt : (⟨i.1 - (l.length + 1), by omega⟩ : Fin r.length) <
                ⟨j.1 - (l.length + 1), by omega⟩ := by
              change i.1 - (l.length + 1) < j.1 - (l.length + 1); omega
            have := hmonor hlt
            change L.length + 1 + (fr _).1 < L.length + 1 + (fr _).1
            omega
        · intro i
          dsimp only [f]
          split_ifs with h1 h2
          · obtain ⟨n', hn1', hn2', h3⟩ := hfl ⟨i.1, h1⟩
            refine ⟨n', ?_, hn2'.trans (Nat.div_le_self n 2), ?_⟩
            · have hns_i : ns[i.1] = l[i.1]'h1 := by
                simp only [hns_eq, List.append_assoc]
                exact List.getElem_append_left h1
              rw [hns_i]; exact hn1'
            · have hidx : (universalTreeChildren n k)[(fl ⟨i.1, h1⟩).1]'(by
                  rw [hlen_step]; have hlt : (fl ⟨i.1, h1⟩).1 < L.length := (fl ⟨i.1, h1⟩).2
                  omega) =
                  L[(fl ⟨i.1, h1⟩).1]'(fl ⟨i.1, h1⟩).2 := by
                simp only [hstep, L, List.append_assoc]
                exact List.getElem_append_left (fl ⟨i.1, h1⟩).2
              exact hidx.trans h3
          · refine ⟨n, ?_, le_rfl, ?_⟩
            · have hns_i : ns[i.1] = m := by
                simp only [hns_eq, List.append_assoc]
                rw [List.getElem_append_right (by omega : l.length ≤ i.1)]
                simp [h2]
              rw [hns_i]; exact hm
            · simp only [hstep, L, M, List.append_assoc]
              rw [List.getElem_append_right le_rfl]
              simp
          · set j : Fin r.length := ⟨i.1 - (l.length + 1), by omega⟩
            obtain ⟨n', hn1', hn2', h3⟩ := hfr j
            refine ⟨n', ?_, hn2'.trans (Nat.div_le_self n 2), ?_⟩
            · have hns_i : ns[i.1] = r[j.1]'j.2 := by
                simp only [hns_eq]
                rw [List.getElem_append_right
                  (by simp only [List.length_append, List.length_singleton]; omega)]
                simp [j]
              rw [hns_i]; exact hn1'
            · simp only [hstep, L]
              rw [List.getElem_append_right
                (by simp only [List.length_append, List.length_singleton]; omega)]
              have heq_idx : L.length + 1 + (fr j).1 - (L ++ [M]).length = (fr j).1 := by
                simp only [List.length_append, List.length_singleton]; omega
              simpa [heq_idx] using h3

/-- **Boundary witness for Lemma 12 (`lem:stronger-embedding`, line 581)**:
Allowing `n_i = 0` (`nonnegative` instead of `positive`) fails: for `n = 1, k = 2`,
`ns = [0, 0]` has `ns.sum = 0 ≤ 1`, yet `U_{1, 2}` has only `1` child, so no injective
mapping from `Fin 2` into `Fin (universalTreeChildren 1 2).length` exists. -/
theorem stronger_embedding_zero_counterexample :
    [0, 0].sum ≤ 1 ∧
    ¬ ∃ f : Fin ([0, 0] : List ℕ).length → Fin (universalTreeChildren 1 2).length,
      Function.Injective f := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f, hf⟩
  have hlen : (universalTreeChildren 1 2).length = 1 := by
    rw [universalTreeChildren_one (by omega)]; rfl
  have h01 : f ⟨0, by decide⟩ = f ⟨1, by decide⟩ := by
    apply Fin.ext
    have h0 := (f ⟨0, by decide⟩).2
    have h1 := (f ⟨1, by decide⟩).2
    omega
  have := hf h01
  simp at this

/-- **Lemma 11 (`lem:universal-tree`, universality)**:
For every `n ≥ 1`, `k ≥ 1`, and every ordered tree `T` of depth `≤ k` with `≤ n` leaves,
there exists an ordered-tree embedding of `T` into `universalTree n k`. -/
theorem universalTree_universal {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {T : OrderedTree} (hd : T.depth ≤ k) (hl : T.numLeaves ≤ n) :
    T.Embeds (universalTree n k) := by
  induction k generalizing n T with
  | zero => omega
  | succ k ih =>
    cases T with
    | node cs =>
      cases cs with
      | nil =>
        exact .node Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      | cons c cs' =>
        by_cases hk0 : k = 0
        · subst hk0
          have hc_pos := one_le_depth c
          have hlt := depth_lt_of_mem_children (c := c) (cs := c :: cs') (List.mem_cons_self ..)
          omega
        · have hk2 : 2 ≤ k + 1 := by omega
          let ns : List ℕ := (c :: cs').map numLeaves
          have hpos : ∀ x ∈ ns, 1 ≤ x := by
            intro x hx
            obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
            exact one_le_numLeaves t
          have hsum : ns.sum ≤ n := by
            rwa [← numLeaves_node_of_ne_nil (List.cons_ne_nil c cs')]
          obtain ⟨f, hmono, hf⟩ := universalTree_stronger_embedding hn hk2 ns hpos hsum
          have hlen_ns : ns.length = (c :: cs').length := List.length_map _
          refine .node (fun i => f (i.cast hlen_ns.symm)) (fun i j hij => hmono hij) fun i => ?_
          obtain ⟨n', hn'le, _, hchild⟩ := hf (i.cast hlen_ns.symm)
          rw [hchild, Nat.add_sub_cancel]
          have hci_pos : 1 ≤ ((c :: cs')[i.1]).numLeaves := one_le_numLeaves _
          have hci_le : ((c :: cs')[i.1]).numLeaves ≤ n' := by
            have hget : ns[(i.cast hlen_ns.symm).1] = ((c :: cs')[i.1]).numLeaves := by
              exact List.getElem_map numLeaves
            rw [← hget]
            exact hn'le
          have hci_depth : ((c :: cs')[i.1]).depth ≤ k := by
            have := (depth_node_le_iff (by omega)).mp hd ((c :: cs')[i.1]) (List.getElem_mem _)
            simpa using this
          exact ih (hci_pos.trans hci_le) (by omega) hci_depth hci_le

end OrderedTree

end Papers.arxiv_2208_12543
