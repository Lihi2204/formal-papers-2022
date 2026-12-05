/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Usman A.
   Khan, Alireza Aghasi, Themistoklis Charalambous, "Distributed Constraint-Coupled Optimization
   over Lossy Networks", arXiv:2208.14116, https://arxiv.org/abs/2208.14116. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Mohammadreza Doostmohammadian, Usman A. Khan, Alireza Aghasi,
  and Themistoklis Charalambous
Title: Distributed Constraint-Coupled Optimization over Lossy Networks
Source: arXiv:2208.14116 (v1), https://arxiv.org/abs/2208.14116
Copyright: Copyright (c) 2022 The Author(s).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode).
The source work is provided without warranties (see Section 5 of the CC BY 4.0 license).
Modifications: Adapted (AI-generated Lean 4 formalization) from arXiv:2208.14116 (v1).
Notice of non-endorsement: Neither the authors nor the licensor endorse this formalization.
-/

public import «Papers».arxiv_2208_14116.Percolation

import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Binary Tree Percolation Threshold and Literal Corollary 1 Counterexample

This module computes the exact bond percolation critical probability of the infinite rooted binary
tree `binaryTree : SimpleGraph (List Bool)` (`binaryTree_bondCritProb_eq_half` and
`binaryTree_bondRemovalCritProb_eq_half`, both equal to `1 / 2`) and constructs a complete
counterexample (`literal_corollary_1_counterexample`) showing that the literal horizon bound
$B \ge B_0 B^*$ in Corollary 1 of `arXiv:2208.14116v1` (Section 4) is insufficient: for the
$2$-periodic alternating binary tree ($B_0 = 2$), link removal rate $p_l = 7/10 > 1/2$, and
$B^* = 1$ ($p_l^2 = 49/100 < 1/2$), the union network at $B = B_0 B^* = 2$ has an infinite
connected component with probability `0` rather than `1`.
-/

@[expose] public section

namespace Papers.arxiv_2208_14116

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-- Adjacency predicate of the infinite binary tree on `List Bool`: `u` and `v` are adjacent iff
one is obtained from the other by prepending a single Boolean bit (`true :: u` or `false :: u`). -/
def binaryTreeAdj (u v : List Bool) : Prop :=
  v = true :: u ∨ v = false :: u ∨ u = true :: v ∨ u = false :: v

/-- The infinite rooted binary tree `binaryTree : SimpleGraph (List Bool)` with root `[]`. -/
def binaryTree : SimpleGraph (List Bool) where
  Adj := binaryTreeAdj
  symm := ⟨fun _ _ h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp [binaryTreeAdj]⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | h | h | h <;> have hlen := congrArg List.length h <;> simp at hlen⟩

@[simp]
theorem binaryTree_adj (u v : List Bool) :
    binaryTree.Adj u v ↔ v = true :: u ∨ v = false :: u ∨ u = true :: v ∨ u = false :: v :=
  Iff.rfl

/-- Every vertex in `binaryTree` reaches the root `[]`, so `binaryTree` is connected. -/
theorem binaryTree_connected : binaryTree.Connected := by
  suffices hroot : ∀ u : List Bool, binaryTree.Reachable u [] from
      SimpleGraph.Connected.mk fun u v ↦ (hroot u).trans (hroot v).symm
  intro u
  induction u with
  | nil => exact .refl []
  | cons b t ih =>
    have hadj : binaryTree.Adj (b :: t) t := by cases b <;> simp
    exact hadj.reachable.trans ih

private def subtreeEmbed (b : Bool) : binaryTree ↪g binaryTree where
  toFun u := u ++ [b]
  inj' := fun _ _ h ↦ List.append_cancel_right h
  map_rel_iff' := by
    intro u v
    change binaryTree.Adj (u ++ [b]) (v ++ [b]) ↔ binaryTree.Adj u v
    simp only [binaryTree_adj]
    constructor
    · rintro (h | h | h | h)
      · left; exact List.append_cancel_right (by simpa [List.cons_append] using h)
      · right; left; exact List.append_cancel_right (by simpa [List.cons_append] using h)
      · right; right; left; exact List.append_cancel_right (by simpa [List.cons_append] using h)
      · right; right; right; exact List.append_cancel_right (by simpa [List.cons_append] using h)
    · rintro (rfl | rfl | rfl | rfl) <;> simp [List.cons_append]

private lemma binaryTree_adj_length {x y : List Bool} (h : binaryTree.Adj x y) :
    y.length = x.length + 1 ∨ x.length = y.length + 1 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

private lemma exists_vert_length_of_walk {H : SimpleGraph (List Bool)} (hH : H ≤ binaryTree) :
    ∀ {u w : List Bool}, H.Walk u w → ∀ k : ℕ, u.length ≤ k → k ≤ w.length →
      ∃ v : List Bool, v.length = k ∧ H.Reachable u v
  | u, _, .nil, k, huk, hkw => ⟨u, le_antisymm huk hkw, .refl u⟩
  | u, w, @SimpleGraph.Walk.cons _ _ _ v₁ _ hadj q, k, huk, hkw => by
    by_cases hkeq : k = u.length
    · exact ⟨u, hkeq.symm, .refl u⟩
    · have hlt : u.length < k := lt_of_le_of_ne huk (Ne.symm hkeq)
      have hstep : v₁.length ≤ u.length + 1 := by
        rcases binaryTree_adj_length (hH hadj) with h1 | h2 <;> omega
      obtain ⟨v, hvk, hvq⟩ := exists_vert_length_of_walk hH q k (by omega) hkw
      exact ⟨v, hvk, hadj.reachable.trans hvq⟩

private lemma finite_length_lt (n : ℕ) : {v : List Bool | v.length < n}.Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : {v : List Bool | v.length < n + 1} ⊆
        insert [] ((List.cons true '' {v : List Bool | v.length < n}) ∪
          (List.cons false '' {v : List Bool | v.length < n})) := by
      intro v hv
      cases v with
      | nil => exact Set.mem_insert [] _
      | cons b t =>
        have ht : t ∈ {v : List Bool | v.length < n} := by simpa using hv
        cases b
        · exact Set.mem_insert_of_mem [] (Or.inr ⟨t, ht, rfl⟩)
        · exact Set.mem_insert_of_mem [] (Or.inl ⟨t, ht, rfl⟩)
    exact ((ih.image _).union (ih.image _)).insert [] |>.subset hsub

private def endsWithSuffix (t u : List Bool) : Prop :=
  ∃ p : List Bool, u = p ++ t

private lemma not_endsWithSuffix_of_length_lt {t u : List Bool} (h : u.length < t.length) :
    ¬ endsWithSuffix t u := by
  rintro ⟨p, rfl⟩
  simp only [List.length_append] at h
  omega

private lemma endsWithSuffix_cut_edge {x y t : List Bool} {b : Bool} (hxy : binaryTree.Adj x y)
    (hx : endsWithSuffix (b :: t) x) (hy : ¬ endsWithSuffix (b :: t) y) :
    s(x, y) = s(b :: t, t) := by
  rcases hx with ⟨p, rfl⟩
  rcases hxy with rfl | rfl | h1 | h2
  · exact False.elim (hy ⟨true :: p, by simp [List.cons_append]⟩)
  · exact False.elim (hy ⟨false :: p, by simp [List.cons_append]⟩)
  · cases p with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      rfl
    | cons d p' =>
      simp only [List.cons_append, List.cons.injEq] at h1
      exact False.elim (hy ⟨p', h1.2.symm⟩)
  · cases p with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h2
      rcases h2 with ⟨rfl, rfl⟩
      rfl
    | cons d p' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact False.elim (hy ⟨p', h2.2.symm⟩)

private lemma exists_adj_of_walk_cut {H : SimpleGraph (List Bool)} (hH : H ≤ binaryTree)
    (t : List Bool) (b : Bool) :
    ∀ {u v : List Bool}, H.Walk u v → ¬ endsWithSuffix (b :: t) u → endsWithSuffix (b :: t) v →
      ∃ x y, H.Adj x y ∧ s(x, y) = s(b :: t, t)
  | _, _, .nil, hu, hv => False.elim (hu hv)
  | u, v, @SimpleGraph.Walk.cons _ _ _ w _ hadj q, hu, hv => by
    by_cases hw : endsWithSuffix (b :: t) w
    · have hcut := endsWithSuffix_cut_edge (hH hadj).symm hw hu
      rw [Sym2.eq_swap] at hcut
      exact ⟨u, w, hadj, hcut⟩
    · exact exists_adj_of_walk_cut hH t b q hw hv

private lemma binaryTree_adj_cons (b : Bool) (t : List Bool) : binaryTree.Adj (b :: t) t := by
  cases b <;> simp

private def ancEdge (v : List Bool) (i : Fin v.length) : binaryTree.edgeSet :=
  have hi : i.val < v.length := i.isLt
  have hcons : v[i.val] :: v.drop (i.val + 1) = v.drop i.val := List.getElem_cons_drop hi
  ⟨s(v.drop i.val, v.drop (i.val + 1)),
    binaryTree.mem_edgeSet.mpr (hcons ▸ binaryTree_adj_cons v[i.val] (v.drop (i.val + 1)))⟩

private lemma ancEdge_injective (v : List Bool) : Function.Injective (ancEdge v) := by
  intro i j hij
  have hval : s(v.drop i.val, v.drop (i.val + 1)) = s(v.drop j.val, v.drop (j.val + 1)) :=
    congrArg Subtype.val hij
  have hlen : min (v.drop i.val).length (v.drop (i.val + 1)).length =
      min (v.drop j.val).length (v.drop (j.val + 1)).length := by
    rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    rw [min_comm]
  simp only [List.length_drop] at hlen
  have hi : i.val < v.length := i.isLt
  have hj : j.val < v.length := j.isLt
  exact Fin.ext (by omega)

private lemma ancEdge_open_of_reachable {ω : binaryTree.edgeSet → Bool} {u v : List Bool}
    (huv : (binaryTree.bondOpenGraph ω).Reachable u v) (i : Fin v.length)
    (hiu : u.length < v.length - i.val) : ω (ancEdge v i) = true := by
  obtain ⟨p⟩ := huv
  have hi : i.val < v.length := i.isLt
  have hcons : v[i.val] :: v.drop (i.val + 1) = v.drop i.val := List.getElem_cons_drop hi
  have hu_not : ¬ endsWithSuffix (v[i.val] :: v.drop (i.val + 1)) u := by
    rw [hcons]
    exact not_endsWithSuffix_of_length_lt (by simp [List.length_drop]; omega)
  have hv_yes : endsWithSuffix (v[i.val] :: v.drop (i.val + 1)) v := by
    rw [hcons]
    exact ⟨v.take i.val, (List.take_append_drop i.val v).symm⟩
  obtain ⟨x, y, hadj, hcut⟩ := exists_adj_of_walk_cut (binaryTree.bondOpenGraph_le ω)
    (v.drop (i.val + 1)) v[i.val] p hu_not hv_yes
  obtain ⟨_, hω⟩ := (binaryTree.bondOpenGraph_adj ω x y).mp hadj
  have hsub : (⟨s(x, y), binaryTree.mem_edgeSet.mpr (binaryTree.bondOpenGraph_le ω hadj)⟩ :
      binaryTree.edgeSet) = ancEdge v i := by
    apply Subtype.ext
    change s(x, y) = s(v.drop i.val, v.drop (i.val + 1))
    rw [hcut, hcons]
  rwa [hsub] at hω

private lemma bernoulliProdMeasure_reach_level_le (q_edge : binaryTree.edgeSet → unitInterval)
    (v : List Bool) (n : ℕ) (hvn : v.length ≤ n) (c_w : ℝ)
    (hcw : ∀ (w : List Bool) (hwn : w.length = n),
      (∏ j : Fin (n - v.length),
        (q_edge (ancEdge w ⟨j.val,
          hwn.symm ▸ Nat.lt_of_lt_of_le j.isLt (Nat.sub_le n v.length)⟩) : ℝ)) ≤ c_w) :
    (bernoulliProdMeasure q_edge).real
        {ω | ∃ w : List Bool, w.length = n ∧ (binaryTree.bondOpenGraph ω).Reachable v w} ≤
      (2 : ℝ) ^ n * c_w := by
  have hsub :
      {ω | ∃ w : List Bool, w.length = n ∧ (binaryTree.bondOpenGraph ω).Reachable v w} ⊆
        ⋃ f : Fin n → Bool, binaryTree.bondConnEvent v (List.ofFn f) := by
    rintro ω ⟨w, rfl, hw⟩
    refine Set.mem_iUnion.mpr ⟨fun i ↦ w[i.val], ?_⟩
    simpa [List.ofFn_getElem] using hw
  have hle1 :
      (bernoulliProdMeasure q_edge).real
          {ω | ∃ w : List Bool, w.length = n ∧ (binaryTree.bondOpenGraph ω).Reachable v w} ≤
        ∑ f : Fin n → Bool, (bernoulliProdMeasure q_edge).real
          (binaryTree.bondConnEvent v (List.ofFn f)) :=
    (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
  have hle2 : ∀ f : Fin n → Bool,
      (bernoulliProdMeasure q_edge).real (binaryTree.bondConnEvent v (List.ofFn f)) ≤ c_w := by
    intro f
    let w := List.ofFn f
    have hwn : w.length = n := List.length_ofFn
    let g : Fin (n - v.length) → binaryTree.edgeSet :=
      fun j ↦ ancEdge w ⟨j.val, hwn.symm ▸ Nat.lt_of_lt_of_le j.isLt (Nat.sub_le n v.length)⟩
    have hg : Function.Injective g := fun j₁ j₂ h ↦ by
      have := congrArg Fin.val (ancEdge_injective w h)
      exact Fin.ext this
    have hconn_sub : binaryTree.bondConnEvent v w ⊆ {ω | ∀ j, ω (g j) = true} := by
      intro ω hω j
      have hlt : v.length < w.length - j.val := by rw [hwn]; omega
      exact ancEdge_open_of_reachable hω
        ⟨j.val, hwn.symm ▸ Nat.lt_of_lt_of_le j.isLt (Nat.sub_le n v.length)⟩ hlt
    have hm_pull : Measurable (fun ω : binaryTree.edgeSet → Bool ↦ fun j ↦ ω (g j)) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply (g j)
    have hpre_eq : {ω : binaryTree.edgeSet → Bool | ∀ j, ω (g j) = true} =
        (fun ω j ↦ ω (g j)) ⁻¹' ({fun _ ↦ true} : Set (Fin (n - v.length) → Bool)) := by
      ext ω; simp [funext_iff]
    refine (measureReal_mono hconn_sub).trans ?_
    rw [hpre_eq, ← map_measureReal_apply hm_pull (measurableSet_singleton _),
      map_precomp_bernoulliProdMeasure hg q_edge, bernoulliProdMeasure_real_singleton]
    simpa [g] using hcw w hwn
  calc (bernoulliProdMeasure q_edge).real
          {ω | ∃ w : List Bool, w.length = n ∧ (binaryTree.bondOpenGraph ω).Reachable v w}
        ≤ ∑ _f : Fin n → Bool, c_w := hle1.trans (Finset.sum_le_sum fun f _ ↦ hle2 f)
    _ = (2 : ℝ) ^ n * c_w := by simp [mul_comm]

private lemma half_le_binaryTree_bondCritProb : 1 / 2 ≤ binaryTree.bondCritProb [] := by
  have hzero : ∀ q : unitInterval, (q : ℝ) < 1 / 2 → binaryTree.bondTheta q [] = 0 := by
    intro q hq
    refine le_antisymm ?_ measureReal_nonneg
    have htend : Filter.Tendsto (fun n : ℕ ↦ (2 * (q : ℝ)) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg zero_le_two q.2.1) (by linarith)
    refine ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
    have hinf_sub : binaryTree.bondInfClusterEvent [] ⊆
        {ω | ∃ w : List Bool, w.length = n ∧ (binaryTree.bondOpenGraph ω).Reachable [] w} := by
      intro ω hω
      have hnot_sub : ¬ (binaryTree.bondCluster ω [] ⊆ {u : List Bool | u.length < n}) :=
        fun hsub ↦ hω ((finite_length_lt n).subset hsub)
      obtain ⟨w, hw_mem, hw_len⟩ := Set.not_subset.mp hnot_sub
      obtain ⟨p⟩ := (binaryTree.mem_bondCluster ω [] w).mp hw_mem
      exact exists_vert_length_of_walk (binaryTree.bondOpenGraph_le ω) p n (Nat.zero_le n)
        (not_lt.mp hw_len)
    have hreach := bernoulliProdMeasure_reach_level_le (fun _ ↦ q) [] n (Nat.zero_le n)
      ((q : ℝ) ^ n) (fun w hwn ↦ by simp)
    rw [binaryTree.bondTheta_def, binaryTree.bondMeasure_def, bernoulliHomMeasure_def]
    calc (bernoulliProdMeasure (fun _ ↦ q)).real (binaryTree.bondInfClusterEvent [])
          ≤ (bernoulliProdMeasure (fun _ ↦ q)).real
              {ω | ∃ w : List Bool, w.length = n ∧ (binaryTree.bondOpenGraph ω).Reachable [] w} :=
            measureReal_mono hinf_sub
      _ ≤ (2 : ℝ) ^ n * (q : ℝ) ^ n := hreach
      _ = (2 * (q : ℝ)) ^ n := by rw [← mul_pow]
  by_contra! hlt
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hlt
  have hr_nn : 0 ≤ r := (binaryTree.bondCritProb_mem_Icc []).1.trans hr_gt.le
  have hr_le : r ≤ 1 := hr_lt.le.trans (by norm_num)
  let qr : unitInterval := ⟨r, hr_nn, hr_le⟩
  have hqr : binaryTree.bondTheta qr [] = 0 := hzero qr hr_lt
  rw [binaryTree.bondCritProb_def] at hr_gt
  have hle_sup := le_csSup (binaryTree.bddAbove_image_bondTheta_eq_zero []) ⟨qr, hqr, rfl⟩
  linarith

private def levelReach (n : ℕ) : Set (binaryTree.edgeSet → Bool) :=
  {ω | ∃ v : List Bool, v.length = n ∧ (binaryTree.bondOpenGraph ω).Reachable [] v}

private lemma measurableSet_levelReach (n : ℕ) : MeasurableSet (levelReach n) := by
  have heq : levelReach n =
      ⋃ f : Fin n → Bool, binaryTree.bondConnEvent [] (List.ofFn f) := by
    ext ω
    simp only [levelReach, Set.mem_ofPred_eq, Set.mem_iUnion, binaryTree.mem_bondConnEvent]
    refine ⟨fun ⟨v, hvlen, hv⟩ ↦ ⟨fun i ↦ v[i.val]'(hvlen ▸ i.isLt), ?_⟩,
      fun ⟨f, hf⟩ ↦ ⟨List.ofFn f, List.length_ofFn, hf⟩⟩
    have hof : List.ofFn (fun i : Fin n ↦ v[i.val]'(hvlen ▸ i.isLt)) = v :=
      List.ext_getElem (by simp [hvlen]) fun i hi1 hi2 ↦ by simp
    rwa [hof]
  rw [heq]
  exact MeasurableSet.iUnion fun f ↦ binaryTree.measurableSet_bondConnEvent [] (List.ofFn f)

private def eRootChild (b : Bool) : binaryTree.edgeSet :=
  ⟨s([], [b]), binaryTree.mem_edgeSet.mpr (by cases b <;> simp)⟩

private lemma eRootChild_true_ne_false : eRootChild true ≠ eRootChild false := by
  intro h
  have hval := congrArg Subtype.val h
  simp [eRootChild] at hval

private lemma eRootChild_notMem_range_subtree (b c : Bool) :
    eRootChild b ∉ Set.range (subtreeEmbed c).mapEdgeSet := by
  rintro ⟨⟨e_val, he_mem⟩, he⟩
  rcases Quot.exists_rep e_val with ⟨⟨u, v⟩, rfl⟩
  have hval : s(u ++ [c], v ++ [c]) = s([], [b]) := congrArg Subtype.val he
  rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil c []) h1
  · exact List.append_ne_nil_of_right_ne_nil v (List.cons_ne_nil c []) h2

private lemma disjoint_range_subtree_mapEdgeSet :
    Disjoint (Set.range (subtreeEmbed true).mapEdgeSet)
      (Set.range (subtreeEmbed false).mapEdgeSet) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨e₁_val, he₁_mem⟩, rfl⟩ ⟨⟨e₂_val, he₂_mem⟩, he₂⟩
  rcases Quot.exists_rep e₁_val with ⟨⟨u₁, v₁⟩, rfl⟩
  rcases Quot.exists_rep e₂_val with ⟨⟨u₂, v₂⟩, rfl⟩
  have hval : s(u₂ ++ [false], v₂ ++ [false]) = s(u₁ ++ [true], v₁ ++ [true]) :=
    congrArg Subtype.val he₂
  rcases Sym2.eq_iff.mp hval with ⟨h, _⟩ | ⟨h, _⟩
  · have := congrArg List.getLast? h
    simp at this
  · have := congrArg List.getLast? h
    simp at this

private lemma subtree_bondOpenGraph_reachable {ω : binaryTree.edgeSet → Bool} (b : Bool)
    {x y : List Bool}
    (hxy : (binaryTree.bondOpenGraph (fun e ↦ ω ((subtreeEmbed b).mapEdgeSet e))).Reachable x y) :
    (binaryTree.bondOpenGraph ω).Reachable (x ++ [b]) (y ++ [b]) :=
  hxy.map ⟨subtreeEmbed b, fun {u v} huv ↦ by
    obtain ⟨hadj, hω⟩ := (binaryTree.bondOpenGraph_adj _ u v).mp huv
    have hadj' : binaryTree.Adj (u ++ [b]) (v ++ [b]) := (subtreeEmbed b).map_rel_iff.mpr hadj
    have hω' : ω ⟨s(u ++ [b], v ++ [b]), binaryTree.mem_edgeSet.mpr hadj'⟩ = true := hω
    exact (binaryTree.bondOpenGraph_adj ω (u ++ [b]) (v ++ [b])).mpr ⟨hadj', hω'⟩⟩

private lemma walk_append_singleton_cases_aux (ω : binaryTree.edgeSet → Bool) (b : Bool)
    (u : List Bool) :
    ∀ {x y : List Bool}, (binaryTree.bondOpenGraph ω).Walk x y → y = u ++ [b] →
      (∃ x', x = x' ++ [b] ∧
        (binaryTree.bondOpenGraph (fun e ↦ ω ((subtreeEmbed b).mapEdgeSet e))).Reachable x' u) ∨
      (ω (eRootChild b) = true ∧
        (binaryTree.bondOpenGraph (fun e ↦ ω ((subtreeEmbed b).mapEdgeSet e))).Reachable [] u)
  | _, _, .nil, h => Or.inl ⟨u, h, .refl u⟩
  | x, z, @SimpleGraph.Walk.cons _ _ _ y _ hadj q, hz => by
    rcases walk_append_singleton_cases_aux ω b u q hz with ⟨y', hy_eq, hy_reach⟩ | ⟨hroot, hreach⟩
    · subst hy_eq
      induction x using List.reverseRecOn with
      | nil =>
        obtain ⟨hadj_bt, hω⟩ := (binaryTree.bondOpenGraph_adj ω [] (y' ++ [b])).mp hadj
        have hy'_nil : y' = [] := by
          rcases hadj_bt with h | h | h | h <;>
            cases y' with
            | nil => rfl
            | cons _ _ => simp at h
        subst hy'_nil
        have he : (⟨s([], [b]), binaryTree.mem_edgeSet.mpr hadj_bt⟩ : binaryTree.edgeSet) =
            eRootChild b := rfl
        exact Or.inr ⟨he ▸ hω, hy_reach⟩
      | append_singleton x' c _ =>
        by_cases hcb : c = b
        · subst hcb
          obtain ⟨hadj_bt, hω⟩ := (binaryTree.bondOpenGraph_adj ω (x' ++ [c]) (y' ++ [c])).mp hadj
          have hω' : ω ((subtreeEmbed c).mapEdgeSet
              ⟨s(x', y'), binaryTree.mem_edgeSet.mpr ((subtreeEmbed c).map_rel_iff.mp hadj_bt)⟩) =
              true := hω
          have hadj_sub : (binaryTree.bondOpenGraph
              (fun e ↦ ω ((subtreeEmbed c).mapEdgeSet e))).Adj x' y' :=
            ⟨(subtreeEmbed c).map_rel_iff.mp hadj_bt, hω'⟩
          exact Or.inl ⟨x', rfl, hadj_sub.reachable.trans hy_reach⟩
        · obtain ⟨hadj_bt, _⟩ := (binaryTree.bondOpenGraph_adj ω (x' ++ [c]) (y' ++ [b])).mp hadj
          exfalso
          have hlast_eq : ∀ xs ys : List Bool, xs ++ [c] = ys ++ [b] → False := by
            intro xs ys heq
            have hl := congrArg List.getLast? heq
            rw [List.getLast?_append_of_ne_nil xs (List.cons_ne_nil c []),
              List.getLast?_append_of_ne_nil ys (List.cons_ne_nil b [])] at hl
            simp only [List.getLast?_singleton, Option.some.injEq] at hl
            exact hcb hl
          rcases hadj_bt with h | h | h | h
          · exact hlast_eq (true :: x') y' (by simpa [List.cons_append] using h.symm)
          · exact hlast_eq (false :: x') y' (by simpa [List.cons_append] using h.symm)
          · exact hlast_eq x' (true :: y') (by simpa [List.cons_append] using h)
          · exact hlast_eq x' (false :: y') (by simpa [List.cons_append] using h)
    · exact Or.inr ⟨hroot, hreach⟩

private lemma walk_append_singleton_cases (ω : binaryTree.edgeSet → Bool) (b : Bool)
    (u : List Bool) {x : List Bool} (p : (binaryTree.bondOpenGraph ω).Walk x (u ++ [b])) :
    (∃ x', x = x' ++ [b] ∧
      (binaryTree.bondOpenGraph (fun e ↦ ω ((subtreeEmbed b).mapEdgeSet e))).Reachable x' u) ∨
    (ω (eRootChild b) = true ∧
      (binaryTree.bondOpenGraph (fun e ↦ ω ((subtreeEmbed b).mapEdgeSet e))).Reachable [] u) :=
  walk_append_singleton_cases_aux ω b u p rfl

private lemma mem_levelReach_succ_iff (n : ℕ) (ω : binaryTree.edgeSet → Bool) :
    ω ∈ levelReach (n + 1) ↔
      (ω (eRootChild true) = true ∧
        (fun e ↦ ω ((subtreeEmbed true).mapEdgeSet e)) ∈ levelReach n) ∨
      (ω (eRootChild false) = true ∧
        (fun e ↦ ω ((subtreeEmbed false).mapEdgeSet e)) ∈ levelReach n) := by
  constructor
  · rintro ⟨v, hvlen, ⟨p⟩⟩
    obtain ⟨u, b, rfl⟩ := List.eq_nil_or_concat v |>.resolve_left (by
      rintro rfl; simp at hvlen)
    have hun : u.length = n := by simpa using hvlen
    rw [List.concat_eq_append] at p
    rcases walk_append_singleton_cases ω b u p with ⟨_, hnil, _⟩ | ⟨hroot, hreach⟩
    · exact False.elim (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil b []) hnil.symm)
    · cases b
      · exact Or.inr ⟨hroot, u, hun, hreach⟩
      · exact Or.inl ⟨hroot, u, hun, hreach⟩
  · rintro (⟨hroot, u, hun, hreach⟩ | ⟨hroot, u, hun, hreach⟩)
    · have hadj : (binaryTree.bondOpenGraph ω).Adj [] [true] := ⟨by simp, hroot⟩
      exact ⟨u ++ [true], by simpa using hun,
        hadj.reachable.trans (subtree_bondOpenGraph_reachable true hreach)⟩
    · have hadj : (binaryTree.bondOpenGraph ω).Adj [] [false] := ⟨by simp, hroot⟩
      exact ⟨u ++ [false], by simpa using hun,
        hadj.reachable.trans (subtree_bondOpenGraph_reachable false hreach)⟩

private lemma bernoulliHomMeasure_real_inter_of_disjoint {ι : Type*}
    (q : unitInterval) {S T : Set ι} (hST : Disjoint S T)
    {A₀ : Set (S → Bool)} {B₀ : Set (T → Bool)}
    (hmA₀ : MeasurableSet A₀) (hmB₀ : MeasurableSet B₀) :
    (bernoulliHomMeasure ι q).real ((S.domRestrict ⁻¹' A₀) ∩ (T.domRestrict ⁻¹' B₀)) =
      (bernoulliHomMeasure ι q).real (S.domRestrict ⁻¹' A₀) *
        (bernoulliHomMeasure ι q).real (T.domRestrict ⁻¹' B₀) := by
  have hind : IndepSet (S.domRestrict ⁻¹' A₀) (T.domRestrict ⁻¹' B₀) (bernoulliHomMeasure ι q) := by
    rw [bernoulliHomMeasure_def]
    exact (indep_comap_domRestrict_bernoulliProdMeasure (fun _ : ι ↦ q)
      hST).indepSet_of_measurableSet ⟨A₀, hmA₀, rfl⟩ ⟨B₀, hmB₀, rfl⟩
  rw [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul]
  rfl

private lemma levelReach_prob_succ (q : unitInterval) (n : ℕ) :
    (binaryTree.bondMeasure q).real (levelReach (n + 1)) =
      2 * (q : ℝ) * (binaryTree.bondMeasure q).real (levelReach n) -
        (q : ℝ) ^ 2 * ((binaryTree.bondMeasure q).real (levelReach n)) ^ 2 := by
  let S_L : Set binaryTree.edgeSet := Set.range (subtreeEmbed true).mapEdgeSet
  let S_R : Set binaryTree.edgeSet := Set.range (subtreeEmbed false).mapEdgeSet
  let eL := eRootChild true
  let eR := eRootChild false
  let E_L : Set (binaryTree.edgeSet → Bool) := {ω | ω eL = true}
  let E_R : Set (binaryTree.edgeSet → Bool) := {ω | ω eR = true}
  let F_L : Set (binaryTree.edgeSet → Bool) :=
    {ω | (fun e ↦ ω ((subtreeEmbed true).mapEdgeSet e)) ∈ levelReach n}
  let F_R : Set (binaryTree.edgeSet → Bool) :=
    {ω | (fun e ↦ ω ((subtreeEmbed false).mapEdgeSet e)) ∈ levelReach n}
  have heq : levelReach (n + 1) = (E_L ∩ F_L) ∪ (E_R ∩ F_R) := by
    ext ω; exact mem_levelReach_succ_iff n ω
  have hmE_L : MeasurableSet E_L := (measurableSet_singleton true).preimage (measurable_pi_apply eL)
  have hmE_R : MeasurableSet E_R := (measurableSet_singleton true).preimage (measurable_pi_apply eR)
  have hmF_L : MeasurableSet F_L := (measurableSet_levelReach n).preimage
    (Measurable.of_eval fun e ↦ measurable_pi_apply ((subtreeEmbed true).mapEdgeSet e))
  have hmF_R : MeasurableSet F_R := (measurableSet_levelReach n).preimage
    (Measurable.of_eval fun e ↦ measurable_pi_apply ((subtreeEmbed false).mapEdgeSet e))
  have hEL_prob : (binaryTree.bondMeasure q).real E_L = (q : ℝ) := by
    rw [binaryTree.bondMeasure_def, bernoulliHomMeasure_def]
    exact bernoulliProdMeasure_real_eval_true (fun _ ↦ q) eL
  have hER_prob : (binaryTree.bondMeasure q).real E_R = (q : ℝ) := by
    rw [binaryTree.bondMeasure_def, bernoulliHomMeasure_def]
    exact bernoulliProdMeasure_real_eval_true (fun _ ↦ q) eR
  have hFL_prob : (binaryTree.bondMeasure q).real F_L =
      (binaryTree.bondMeasure q).real (levelReach n) := by
    change (binaryTree.bondMeasure q).real
      ((fun ω : binaryTree.edgeSet → Bool ↦
        fun e ↦ ω ((subtreeEmbed true).mapEdgeSet e)) ⁻¹' levelReach n) = _
    have hinjL :
        Function.Injective (fun e : binaryTree.edgeSet ↦ (subtreeEmbed true).mapEdgeSet e) :=
      SimpleGraph.Hom.mapEdgeSet.injective (subtreeEmbed true).toHom (subtreeEmbed true).injective
    rw [binaryTree.bondMeasure_def, ← map_measureReal_apply
      (Measurable.of_eval fun e ↦ measurable_pi_apply ((subtreeEmbed true).mapEdgeSet e))
      (measurableSet_levelReach n),
      SimpleGraph.map_precomp_bernoulliHomMeasure hinjL q]
  have hFR_prob : (binaryTree.bondMeasure q).real F_R =
      (binaryTree.bondMeasure q).real (levelReach n) := by
    change (binaryTree.bondMeasure q).real
      ((fun ω : binaryTree.edgeSet → Bool ↦
        fun e ↦ ω ((subtreeEmbed false).mapEdgeSet e)) ⁻¹' levelReach n) = _
    have hinjR :
        Function.Injective (fun e : binaryTree.edgeSet ↦ (subtreeEmbed false).mapEdgeSet e) :=
      SimpleGraph.Hom.mapEdgeSet.injective (subtreeEmbed false).toHom (subtreeEmbed false).injective
    rw [binaryTree.bondMeasure_def, ← map_measureReal_apply
      (Measurable.of_eval fun e ↦ measurable_pi_apply ((subtreeEmbed false).mapEdgeSet e))
      (measurableSet_levelReach n),
      SimpleGraph.map_precomp_bernoulliHomMeasure hinjR q]
  have hdisj_L : Disjoint ({eL} : Set binaryTree.edgeSet) S_L :=
    Set.disjoint_singleton_left.mpr (eRootChild_notMem_range_subtree true true)
  have hdisj_R : Disjoint ({eR} : Set binaryTree.edgeSet) S_R :=
    Set.disjoint_singleton_left.mpr (eRootChild_notMem_range_subtree false false)
  have hdisj_LR : Disjoint (insert eL S_L) (insert eR S_R) := by
    rw [Set.disjoint_insert_left, Set.disjoint_insert_right, Set.mem_insert_iff, not_or]
    exact ⟨⟨eRootChild_true_ne_false, eRootChild_notMem_range_subtree true false⟩,
      eRootChild_notMem_range_subtree false true, disjoint_range_subtree_mapEdgeSet⟩
  let A_EL : Set (({eL} : Set binaryTree.edgeSet) → Bool) := {c | c ⟨eL, rfl⟩ = true}
  let A_ER : Set (({eR} : Set binaryTree.edgeSet) → Bool) := {c | c ⟨eR, rfl⟩ = true}
  let A_FL : Set (S_L → Bool) :=
    {c | (fun e ↦ c ⟨(subtreeEmbed true).mapEdgeSet e, e, rfl⟩) ∈ levelReach n}
  let A_FR : Set (S_R → Bool) :=
    {c | (fun e ↦ c ⟨(subtreeEmbed false).mapEdgeSet e, e, rfl⟩) ∈ levelReach n}
  have hmAEL : MeasurableSet A_EL := (measurableSet_singleton true).preimage (measurable_pi_apply _)
  have hmAER : MeasurableSet A_ER := (measurableSet_singleton true).preimage (measurable_pi_apply _)
  have hmAFL : MeasurableSet A_FL := (measurableSet_levelReach n).preimage
    (Measurable.of_eval fun e ↦ measurable_pi_apply _)
  have hmAFR : MeasurableSet A_FR := (measurableSet_levelReach n).preimage
    (Measurable.of_eval fun e ↦ measurable_pi_apply _)
  have hL_inter : (binaryTree.bondMeasure q).real (E_L ∩ F_L) =
      (q : ℝ) * (binaryTree.bondMeasure q).real (levelReach n) := by
    have h1 : E_L = ({eL} : Set binaryTree.edgeSet).domRestrict ⁻¹' A_EL := rfl
    have h2 : F_L = S_L.domRestrict ⁻¹' A_FL := rfl
    rw [binaryTree.bondMeasure_def, h1, h2,
      bernoulliHomMeasure_real_inter_of_disjoint q hdisj_L hmAEL hmAFL,
      ← binaryTree.bondMeasure_def]
    exact congrArg₂ (· * ·) hEL_prob hFL_prob
  have hR_inter : (binaryTree.bondMeasure q).real (E_R ∩ F_R) =
      (q : ℝ) * (binaryTree.bondMeasure q).real (levelReach n) := by
    have h1 : E_R = ({eR} : Set binaryTree.edgeSet).domRestrict ⁻¹' A_ER := rfl
    have h2 : F_R = S_R.domRestrict ⁻¹' A_FR := rfl
    rw [binaryTree.bondMeasure_def, h1, h2,
      bernoulliHomMeasure_real_inter_of_disjoint q hdisj_R hmAER hmAFR,
      ← binaryTree.bondMeasure_def]
    exact congrArg₂ (· * ·) hER_prob hFR_prob
  let B_L : Set (↥(insert eL S_L) → Bool) :=
    {c : ↥(insert eL S_L) → Bool | c ⟨eL, Set.mem_insert eL S_L⟩ = true ∧
      (fun e : binaryTree.edgeSet ↦ c ⟨(subtreeEmbed true).mapEdgeSet e,
        Set.mem_insert_of_mem eL ⟨e, rfl⟩⟩) ∈ levelReach n}
  let B_R : Set (↥(insert eR S_R) → Bool) :=
    {c : ↥(insert eR S_R) → Bool | c ⟨eR, Set.mem_insert eR S_R⟩ = true ∧
      (fun e : binaryTree.edgeSet ↦ c ⟨(subtreeEmbed false).mapEdgeSet e,
        Set.mem_insert_of_mem eR ⟨e, rfl⟩⟩) ∈ levelReach n}
  have hmBL : MeasurableSet B_L :=
    ((measurableSet_singleton true).preimage (measurable_pi_apply _)).inter
      ((measurableSet_levelReach n).preimage (Measurable.of_eval fun e ↦ measurable_pi_apply _))
  have hmBR : MeasurableSet B_R :=
    ((measurableSet_singleton true).preimage (measurable_pi_apply _)).inter
      ((measurableSet_levelReach n).preimage (Measurable.of_eval fun e ↦ measurable_pi_apply _))
  have hLR_inter : (binaryTree.bondMeasure q).real ((E_L ∩ F_L) ∩ (E_R ∩ F_R)) =
      ((q : ℝ) * (binaryTree.bondMeasure q).real (levelReach n)) ^ 2 := by
    have h1 : E_L ∩ F_L = (insert eL S_L).domRestrict ⁻¹' B_L := rfl
    have h2 : E_R ∩ F_R = (insert eR S_R).domRestrict ⁻¹' B_R := rfl
    rw [binaryTree.bondMeasure_def, h1, h2,
      bernoulliHomMeasure_real_inter_of_disjoint q hdisj_LR hmBL hmBR,
      ← binaryTree.bondMeasure_def]
    change (binaryTree.bondMeasure q).real (E_L ∩ F_L) *
        (binaryTree.bondMeasure q).real (E_R ∩ F_R) = _
    rw [hL_inter, hR_inter, sq]
  have hunion_enn := @measure_union_add_inter _ _ (binaryTree.bondMeasure q)
    (E_R ∩ F_R) (E_L ∩ F_L) (hmE_R.inter hmF_R)
  have hunion :
      (binaryTree.bondMeasure q).real ((E_L ∩ F_L) ∪ (E_R ∩ F_R)) +
        (binaryTree.bondMeasure q).real ((E_L ∩ F_L) ∩ (E_R ∩ F_R)) =
      (binaryTree.bondMeasure q).real (E_L ∩ F_L) +
        (binaryTree.bondMeasure q).real (E_R ∩ F_R) := by
    simp only [measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact congrArg ENNReal.toReal hunion_enn
  rw [heq]
  linarith

private lemma binaryTree_bondCritProb_le_half : binaryTree.bondCritProb [] ≤ 1 / 2 := by
  rw [binaryTree.bondCritProb_def]
  refine csSup_le ((binaryTree.nonempty_bondTheta_eq_zero []).image _) ?_
  rintro _ ⟨q, hq0, rfl⟩
  change binaryTree.bondTheta q [] = 0 at hq0
  by_contra! hgt
  set c : ℝ := (2 * (q : ℝ) - 1) / (q : ℝ) ^ 2
  have hq_pos : 0 < (q : ℝ) := by linarith
  have hq_le : (q : ℝ) ≤ 1 := q.2.2
  have hc_pos : 0 < c := div_pos (by linarith) (sq_pos_of_pos hq_pos)
  have hc_le : ∀ n : ℕ, c ≤ (binaryTree.bondMeasure q).real (levelReach n) := by
    intro n
    induction n with
    | zero =>
      have h0 : levelReach 0 = Set.univ := by
        ext ω; simp [levelReach]
      rw [h0, probReal_univ, div_le_one (sq_pos_of_pos hq_pos)]
      nlinarith [sq_nonneg ((q : ℝ) - 1)]
    | succ n ih =>
      rw [levelReach_prob_succ q n]
      set s := (binaryTree.bondMeasure q).real (levelReach n)
      have hs_le : s ≤ 1 := measureReal_le_one
      have hq2 : (q : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos hq_pos).ne'
      have hdiff : 2 * (q : ℝ) * s - (q : ℝ) ^ 2 * s ^ 2 - c =
          (s - c) * (2 * (q : ℝ) - (q : ℝ) ^ 2 * (s + c)) := by
        dsimp [c]; field_simp; ring
      have hfac2 : 0 ≤ 2 * (q : ℝ) - (q : ℝ) ^ 2 * (s + c) := by
        have heq : 2 * (q : ℝ) - (q : ℝ) ^ 2 * (s + c) = 1 - (q : ℝ) ^ 2 * s := by
          dsimp [c]; field_simp; ring
        rw [heq]
        nlinarith [sq_nonneg (q : ℝ)]
      linarith [mul_nonneg (sub_nonneg.mpr ih) hfac2]
  have hanti : Antitone levelReach := by
    intro m n hmn ω ⟨v, hvn, hv⟩
    obtain ⟨p⟩ := hv
    exact exists_vert_length_of_walk (binaryTree.bondOpenGraph_le ω) p m (Nat.zero_le m)
      (hvn ▸ hmn)
  have hinter_sub : (⋂ n : ℕ, levelReach n) ⊆ binaryTree.bondInfClusterEvent [] := by
    intro ω hω
    have hex : ∀ n : ℕ, ∃ v : List Bool, v.length = n ∧ v ∈ binaryTree.bondCluster ω [] := by
      intro n
      obtain ⟨v, hvn, hv⟩ := Set.mem_iInter.mp hω n
      exact ⟨v, hvn, hv⟩
    choose f hf_len hf_mem using hex
    have hinj : Function.Injective f := fun m n hmn ↦ by
      rw [← hf_len m, ← hf_len n, hmn]
    exact Set.infinite_of_injective_forall_mem hinj hf_mem
  have htend_inter : Filter.Tendsto (fun n : ℕ ↦ (binaryTree.bondMeasure q).real (levelReach n))
      Filter.atTop (nhds ((binaryTree.bondMeasure q).real (⋂ n : ℕ, levelReach n))) := by
    have hmeas : ∀ n : ℕ, NullMeasurableSet (levelReach n) (binaryTree.bondMeasure q) :=
      fun n ↦ (measurableSet_levelReach n).nullMeasurableSet
    simpa [Function.comp_def, measureReal_def] using
      ENNReal.tendsto_toReal (measure_ne_top (binaryTree.bondMeasure q) _)
        |>.comp (tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩)
  have hc_ev : ∀ᶠ n in Filter.atTop, c ≤ (binaryTree.bondMeasure q).real (levelReach n) :=
    Filter.Eventually.of_forall hc_le
  have hc_le_inter : c ≤ (binaryTree.bondMeasure q).real (⋂ n : ℕ, levelReach n) :=
    ge_of_tendsto htend_inter hc_ev
  have hpos_theta : 0 < binaryTree.bondTheta q [] := by
    rw [binaryTree.bondTheta_def]
    exact hc_pos.trans_le (hc_le_inter.trans (measureReal_mono hinter_sub))
  linarith

/-- **Exact bond percolation critical probability of the infinite binary tree**:
$p_c^{\mathrm{bond}}(\mathrm{binaryTree}, []) = 1 / 2$ (and hence critical link-removal
probability $p_c = 1 - 1 / 2 = 1 / 2$). -/
theorem binaryTree_bondCritProb_eq_half : binaryTree.bondCritProb [] = 1 / 2 :=
  le_antisymm binaryTree_bondCritProb_le_half half_le_binaryTree_bondCritProb

/-- Critical link-removal probability of the infinite binary tree equals `1 / 2`. -/
theorem binaryTree_bondRemovalCritProb_eq_half :
    bondRemovalCritProb binaryTree [] = 1 / 2 := by
  rw [bondRemovalCritProb_def, binaryTree_bondCritProb_eq_half]
  norm_num

/-- Dynamic graph sequence `alternatingBinaryTree t` on `List Bool` activating even-depth edges of
`binaryTree` at even steps `t` and odd-depth edges at odd steps `t`. -/
def alternatingBinaryTree (t : ℕ) : SimpleGraph (List Bool) where
  Adj u v := binaryTree.Adj u v ∧ min u.length v.length % 2 = t % 2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [min_comm] using h.2⟩⟩
  loopless := ⟨fun u h ↦ binaryTree.loopless.irrefl u h.1⟩

/-- For every $t \in \mathbb{N}$, `alternatingBinaryTree t` is disconnected. -/
theorem alternatingBinaryTree_not_connected (t : ℕ) :
    ¬ (alternatingBinaryTree t).Connected := by
  intro hconn
  rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1
  · have hlen_ge_two : ∀ {x y : List Bool}, (alternatingBinaryTree t).Walk x y →
        2 ≤ x.length → 2 ≤ y.length := by
      intro x y p
      induction p with
      | nil => exact fun h ↦ h
      | @cons a b c hadj _ ih =>
        intro ha
        have hab : 2 ≤ b.length := by
          rcases hadj with ⟨hbt, hmod⟩
          rcases binaryTree_adj a b |>.mp hbt with rfl | rfl | h1 | h2
          · simp; omega
          · simp; omega
          · rw [h1] at ha hmod
            simp only [List.length_cons] at ha hmod
            omega
          · rw [h2] at ha hmod
            simp only [List.length_cons] at ha hmod
            omega
        exact ih hab
    obtain ⟨p⟩ := hconn [true, true] []
    have h0 := hlen_ge_two p (by simp)
    simp at h0
  · have hno : ∀ w : List Bool, ¬ (alternatingBinaryTree t).Adj [] w := by
      intro w ⟨_, hw_mod⟩
      simp [ht1] at hw_mod
    obtain ⟨p⟩ := hconn [] [true]
    cases p with
    | cons hadj _ => exact hno _ hadj

/-- Every $2$-step union `alternatingBinaryTree k ⊔ alternatingBinaryTree (k + 1)` equals the
connected graph `binaryTree` ($B_0 = 2$). -/
theorem alternatingBinaryTree_two_step_sup (k : ℕ) :
    alternatingBinaryTree k ⊔ alternatingBinaryTree (k + 1) = binaryTree := by
  ext u v
  simp only [SimpleGraph.sup_adj, alternatingBinaryTree]
  refine ⟨fun h ↦ h.elim And.left And.left, fun huv ↦ ?_⟩
  rcases Nat.mod_two_eq_zero_or_one (min u.length v.length) with h0 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
  · exact Or.inl ⟨huv, by omega⟩
  · exact Or.inr ⟨huv, by omega⟩
  · exact Or.inr ⟨huv, by omega⟩
  · exact Or.inl ⟨huv, by omega⟩

/-- Every $3$-step union `alternatingBinaryTree k ⊔ alternatingBinaryTree (k + 1) ⊔
alternatingBinaryTree (k + 2)` also equals `binaryTree` ($B_0 = 2$ in the $(B_0 + 1)$-step union
notation $\mathcal{G}_{B_0}(k) = \bigcup_{s=k}^{k+B_0} \mathcal{G}(s)$). -/
theorem alternatingBinaryTree_three_step_sup (k : ℕ) :
    alternatingBinaryTree k ⊔ alternatingBinaryTree (k + 1) ⊔ alternatingBinaryTree (k + 2) =
      binaryTree := by
  rw [alternatingBinaryTree_two_step_sup k, sup_eq_left]
  exact fun _ _ h ↦ h.1

private noncomputable def edgeDepth (e : binaryTree.edgeSet) : ℕ :=
  Sym2.lift ⟨fun u v : List Bool ↦ min u.length v.length,
    fun u v ↦ min_comm u.length v.length⟩ (e : Sym2 (List Bool))

private lemma edgeDepth_ancEdge (w : List Bool) (j : Fin w.length) :
    edgeDepth (ancEdge w j) = w.length - (j.val + 1) := by
  simp only [edgeDepth, ancEdge, Sym2.lift_mk, List.length_drop]
  have hj : j.val < w.length := j.isLt
  omega

private lemma prod_range_two_mul (g : ℕ → ℝ) :
    ∀ r : ℕ, (∏ idx ∈ Finset.range (2 * r), g idx) =
      ∏ s ∈ Finset.range r, g (2 * s) * g (2 * s + 1)
  | 0 => by simp
  | r + 1 => by
    rw [Nat.mul_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      prod_range_two_mul g r, Finset.prod_range_succ, mul_assoc]

/-- **Counterexample to literal Corollary 1 (`literal_corollary_1_counterexample`)**:
On `V = List Bool`, the $2$-periodic dynamic sparse network `alternatingBinaryTree` is
disconnected at every step (`alternatingBinaryTree_not_connected`), while its $2$-step and
$3$-step unions equal `binaryTree`, which has critical link-removal probability $p_c = 1 / 2$
(`binaryTree_bondRemovalCritProb_eq_half`). Taking packet drop rate $p_d = 1 - \sqrt{3/10}$
(so $p_l = 2 p_d - p_d^2 = 7/10 \in (1/2, 1)$) and $B^* = 1 \ge 1$ gives
$p_l^{1 + B^*} = 49/100 < 1/2 = p_c$. Yet for $B = B_0 B^* = 2$, in **both** the $2$-step union
($t \in \{0, 1\}$) and the $3$-step union ($t \in \{0, 1, 2\}$), the random union graph
`dynamicUnionGraph alternatingBinaryTree 0 _ ω` has an infinite connected component with
probability **`0`** (not `1`). -/
theorem literal_corollary_1_counterexample :
    let B₀ : ℕ := 2
    let p_c : ℝ := bondRemovalCritProb binaryTree []
    ∃ (p_d : unitInterval) (B_star : ℕ),
      (∀ t : ℕ, ¬ (alternatingBinaryTree t).Connected) ∧
      binaryTree.Connected ∧
      (∀ k : ℕ, alternatingBinaryTree k ⊔ alternatingBinaryTree (k + 1) = binaryTree) ∧
      (∀ k : ℕ, alternatingBinaryTree k ⊔ alternatingBinaryTree (k + 1) ⊔
        alternatingBinaryTree (k + 2) = binaryTree) ∧
      p_c = 1 / 2 ∧
      (1 - Real.sqrt (1 - p_c) < (p_d : ℝ) ∧ (p_d : ℝ) < 1) ∧
      1 ≤ B_star ∧
      (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ (1 + B_star) < p_c ∧
      let B : ℕ := B₀ * B_star
      (bernoulliHomMeasure (Sym2 (List Bool) × Fin B × Bool) (σ p_d)).real
          {ω | ∃ v : List Bool,
            {u | (dynamicUnionGraph alternatingBinaryTree 0 B ω).Reachable v u}.Infinite} = 0 ∧
      (bernoulliHomMeasure (Sym2 (List Bool) × Fin (B + 1) × Bool) (σ p_d)).real
          {ω | ∃ v : List Bool,
            {u | (dynamicUnionGraph alternatingBinaryTree 0 (B + 1) ω).Reachable v u}.Infinite} =
        0 := by
  classical
  intro B₀ p_c
  have hpc_eq : p_c = 1 / 2 := binaryTree_bondRemovalCritProb_eq_half
  let q_d : unitInterval := ⟨Real.sqrt (3 / 10), Real.sqrt_nonneg _,
    Real.sqrt_le_one.mpr (by norm_num)⟩
  let p_d : unitInterval := σ q_d
  have hpd_val : (p_d : ℝ) = 1 - Real.sqrt (3 / 10) := unitInterval.coe_symm_eq q_d
  have hpl_val : 2 * (p_d : ℝ) - (p_d : ℝ) ^ 2 = 7 / 10 := by
    rw [hpd_val]
    have hsq : Real.sqrt (3 / 10) ^ 2 = 3 / 10 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hpd_range : 1 - Real.sqrt (1 - p_c) < (p_d : ℝ) ∧ (p_d : ℝ) < 1 := by
    rw [hpc_eq, hpd_val]
    refine ⟨?_, by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3 / 10)]⟩
    have hsqrt_lt : Real.sqrt (3 / 10) < Real.sqrt (1 - 1 / 2) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  refine ⟨p_d, 1, alternatingBinaryTree_not_connected, binaryTree_connected,
    alternatingBinaryTree_two_step_sup, alternatingBinaryTree_three_step_sup,
    hpc_eq, hpd_range, le_rfl, ?_, ?_, ?_⟩
  · rw [hpc_eq, hpl_val]; norm_num
  · -- 2-step union (B = 2, t ∈ Fin 2): every edge is active at most once, open prob ≤ 3 / 10
    let Φ₂ : (Sym2 (List Bool) × Fin 2 × Bool → Bool) → (binaryTree.edgeSet → Bool) :=
      fun ω e ↦ decide (∃ t : Fin 2, (alternatingBinaryTree t.val).Adj e.val.out.1 e.val.out.2 ∧
        ω (e.val, t, true) = true ∧ ω (e.val, t, false) = true)
    have hsub2 :
        {ω : Sym2 (List Bool) × Fin 2 × Bool → Bool |
          ∃ v : List Bool,
            {u | (dynamicUnionGraph alternatingBinaryTree 0 2 ω).Reachable v u}.Infinite} ⊆
        Φ₂ ⁻¹' binaryTree.bondGlobalInfEvent := by
      intro ω ⟨v, hv⟩
      refine ⟨v, hv.mono fun u hu ↦ SimpleGraph.Reachable.mono (fun x y hxy ↦ ?_) hu⟩
      rcases hxy with ⟨t, hadj, h1, h2⟩
      rw [Nat.zero_add] at hadj
      refine (binaryTree.bondOpenGraph_adj _ x y).mpr ⟨hadj.1, decide_eq_true ⟨t, ?_⟩⟩
      have hout : s((⟨s(x, y), binaryTree.mem_edgeSet.mpr hadj.1⟩ : binaryTree.edgeSet).val.out.1,
          (⟨s(x, y), binaryTree.mem_edgeSet.mpr hadj.1⟩ : binaryTree.edgeSet).val.out.2) =
          s(x, y) := Quot.out_eq s(x, y)
      rcases Sym2.eq_iff.mp hout with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]; exact ⟨hadj, h1, h2⟩
      · rw [hx, hy]
        exact ⟨hadj.symm, by simpa only [Sym2.eq_swap] using h1,
          by simpa only [Sym2.eq_swap] using h2⟩
    have hmΦ₂ : Measurable Φ₂ := by
      refine Measurable.of_eval fun e ↦ ?_
      change Measurable ((fun b : Fin 2 × Bool → Bool ↦
        decide (∃ t : Fin 2, (alternatingBinaryTree t.val).Adj e.val.out.1 e.val.out.2 ∧
          b (t, true) = true ∧ b (t, false) = true)) ∘
        fun ω : Sym2 (List Bool) × Fin 2 × Bool → Bool ↦ fun x ↦ ω (e.val, x))
      exact (measurable_of_countable _).comp
        (Measurable.of_eval fun x ↦ measurable_pi_apply (e.val, x))
    let p_edge₂ : binaryTree.edgeSet → unitInterval := fun e ↦
      ⟨((bernoulliHomMeasure (Fin 2 × Bool) (σ p_d)).map
        (fun b : Fin 2 × Bool → Bool ↦
          decide (∃ t : Fin 2, (alternatingBinaryTree t.val).Adj e.val.out.1 e.val.out.2 ∧
            b (t, true) = true ∧ b (t, false) = true))).real {true},
        ⟨measureReal_nonneg, measureReal_le_one⟩⟩
    have hmap₂ : (bernoulliHomMeasure (Sym2 (List Bool) × Fin 2 × Bool) (σ p_d)).map Φ₂ =
        bernoulliProdMeasure p_edge₂ := by
      let outer₂ : (binaryTree.edgeSet → (Fin 2 × Bool → Bool)) → (binaryTree.edgeSet → Bool) :=
        fun η e ↦ decide (∃ t : Fin 2, (alternatingBinaryTree t.val).Adj e.val.out.1 e.val.out.2 ∧
          η e (t, true) = true ∧ η e (t, false) = true)
      let pull₂ : (Sym2 (List Bool) × Fin 2 × Bool → Bool) →
          (binaryTree.edgeSet × (Fin 2 × Bool) → Bool) := fun ω x ↦ ω (x.1.val, x.2)
      have hfactor : Φ₂ =
          outer₂ ∘ (MeasurableEquiv.curry binaryTree.edgeSet (Fin 2 × Bool) Bool) ∘ pull₂ := rfl
      have hinj_prod : Function.Injective
          (fun x : binaryTree.edgeSet × (Fin 2 × Bool) ↦ (x.1.val, x.2)) :=
        fun a b h ↦ Prod.ext (Subtype.ext (congrArg (fun p ↦ p.1) h))
          (congrArg (fun p ↦ p.2) h)
      have hm_e : Measurable outer₂ := by
        refine Measurable.of_eval fun e ↦ ?_
        change Measurable ((fun b : Fin 2 × Bool → Bool ↦
          decide (∃ t : Fin 2, (alternatingBinaryTree t.val).Adj e.val.out.1 e.val.out.2 ∧
            b (t, true) = true ∧ b (t, false) = true)) ∘
          fun (η : binaryTree.edgeSet → (Fin 2 × Bool → Bool)) ↦ η e)
        exact (measurable_of_countable _).comp (measurable_pi_apply e)
      have hmpull₂ : Measurable pull₂ :=
        Measurable.of_eval fun x ↦ measurable_pi_apply (x.1.val, x.2)
      rw [hfactor,
        ← Measure.map_map hm_e ((MeasurableEquiv.curry _ _ _).measurable.comp hmpull₂),
        ← Measure.map_map (MeasurableEquiv.curry _ _ _).measurable hmpull₂,
        SimpleGraph.map_precomp_bernoulliHomMeasure hinj_prod (σ p_d),
        bernoulliHomMeasure_def, bernoulliProdMeasure_def,
        Measure.infinitePi_map_curry (μ := fun (_ : binaryTree.edgeSet) (_ : Fin 2 × Bool) ↦
          bernoulliMeasure true false (σ p_d))]
      let pred₂ : binaryTree.edgeSet → (Fin 2 × Bool → Bool) → Bool := fun e b ↦
        decide (∃ t : Fin 2, (alternatingBinaryTree t.val).Adj e.val.out.1 e.val.out.2 ∧
          b (t, true) = true ∧ b (t, false) = true)
      change Measure.map (fun (η : binaryTree.edgeSet → (Fin 2 × Bool → Bool)) e ↦
        pred₂ e (η e)) _ = _
      rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_countable _)]
      refine congrArg Measure.infinitePi (funext fun e ↦ ?_)
      exact measure_bool_eq_bernoulliMeasure _ (p_edge₂ e) rfl
    have hp_edge₂_le : ∀ e : binaryTree.edgeSet, (p_edge₂ e : ℝ) ≤ 3 / 10 := by
      intro e
      rcases e with ⟨e_val, he_mem⟩
      refine Sym2.ind (fun u v huv ↦ ?_) e_val he_mem
      have hsub_ev :
          {b : Fin 2 × Bool → Bool |
            ∃ t : Fin 2, (alternatingBinaryTree t.val).Adj
              (⟨s(u, v), huv⟩ : binaryTree.edgeSet).val.out.1
              (⟨s(u, v), huv⟩ : binaryTree.edgeSet).val.out.2 ∧
              b (t, true) = true ∧ b (t, false) = true} ⊆
          (if min u.length v.length % 2 = 0 then
            {b : Fin 2 × Bool → Bool | b (0, true) = true ∧ b (0, false) = true}
          else
            {b : Fin 2 × Bool → Bool | b (1, true) = true ∧ b (1, false) = true}) := by
        intro b ⟨t, hadj, h1, h2⟩
        have hmin_eq : min (⟨s(u, v), huv⟩ : binaryTree.edgeSet).val.out.1.length
            (⟨s(u, v), huv⟩ : binaryTree.edgeSet).val.out.2.length = min u.length v.length := by
          have hout : s(s(u, v).out.1, s(u, v).out.2) = s(u, v) := Quot.out_eq s(u, v)
          rcases Sym2.eq_iff.mp hout with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · change min s(u, v).out.1.length s(u, v).out.2.length = min u.length v.length
            rw [h1', h2']
          · change min s(u, v).out.1.length s(u, v).out.2.length = min u.length v.length
            rw [h1', h2', min_comm]
        have ht_mod : min u.length v.length % 2 = t.val % 2 := hmin_eq ▸ hadj.2
        fin_cases t <;> split_ifs with hm0
        · exact ⟨h1, h2⟩
        · change min u.length v.length % 2 = 0 at ht_mod; exact False.elim (by omega)
        · change min u.length v.length % 2 = 1 at ht_mod; exact False.elim (by omega)
        · exact ⟨h1, h2⟩
      rw [show (p_edge₂ ⟨s(u, v), huv⟩ : ℝ) =
        ((bernoulliHomMeasure (Fin 2 × Bool) (σ p_d)).map
          (fun b : Fin 2 × Bool → Bool ↦
            decide (∃ t : Fin 2, (alternatingBinaryTree t.val).Adj
              (⟨s(u, v), huv⟩ : binaryTree.edgeSet).val.out.1
              (⟨s(u, v), huv⟩ : binaryTree.edgeSet).val.out.2 ∧
              b (t, true) = true ∧ b (t, false) = true))).real {true} from rfl,
        map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton true)]
      have hpre_ev :
          (fun b : Fin 2 × Bool → Bool ↦
            decide (∃ t : Fin 2, (alternatingBinaryTree t.val).Adj
              (⟨s(u, v), huv⟩ : binaryTree.edgeSet).val.out.1
              (⟨s(u, v), huv⟩ : binaryTree.edgeSet).val.out.2 ∧
              b (t, true) = true ∧ b (t, false) = true)) ⁻¹' {true} ⊆
          (if min u.length v.length % 2 = 0 then
            {b : Fin 2 × Bool → Bool | b (0, true) = true ∧ b (0, false) = true}
          else
            {b : Fin 2 × Bool → Bool | b (1, true) = true ∧ b (1, false) = true}) := by
        intro b hb
        simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq] at hb
        exact hsub_ev hb
      refine le_trans (measureReal_mono hpre_ev) ?_
      have hsingle : ∀ t₀ : Fin 2,
          (bernoulliHomMeasure (Fin 2 × Bool) (σ p_d)).real
            {b : Fin 2 × Bool → Bool | b (t₀, true) = true ∧ b (t₀, false) = true} = 3 / 10 := by
        intro t₀
        let g₀ : Bool → Fin 2 × Bool := fun dir ↦ (t₀, dir)
        have hg₀ : Function.Injective g₀ := fun d₁ d₂ h ↦ by simpa [g₀] using h
        have hpre0 : {b : Fin 2 × Bool → Bool | b (t₀, true) = true ∧ b (t₀, false) = true} =
            (fun b dir ↦ b (g₀ dir)) ⁻¹' ({fun _ : Bool ↦ true} : Set (Bool → Bool)) := by
          ext b; simp [g₀, funext_iff, Bool.forall_bool, and_comm]
        rw [hpre0, ← map_measureReal_apply (Measurable.of_eval fun d ↦ measurable_pi_apply (g₀ d))
          (measurableSet_singleton _), SimpleGraph.map_precomp_bernoulliHomMeasure hg₀ (σ p_d),
          bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
        simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_bool,
          unitInterval.coe_symm_eq, hpd_val]
        have hsq : Real.sqrt (3 / 10) ^ 2 = 3 / 10 := Real.sq_sqrt (by norm_num)
        nlinarith
      split_ifs <;> simp [hsingle]
    have hdom₂ : (bernoulliProdMeasure p_edge₂).real binaryTree.bondGlobalInfEvent ≤
        (binaryTree.bondMeasure ⟨3 / 10, by norm_num, by norm_num⟩).real
          binaryTree.bondGlobalInfEvent := by
      rw [binaryTree.bondMeasure_def, bernoulliHomMeasure_def]
      exact bernoulliProdMeasure_real_mono_of_isUpperSet hp_edge₂_le
        binaryTree.isUpperSet_bondGlobalInfEvent binaryTree.measurableSet_bondGlobalInfEvent
    have hcrit_lt : (3 / 10 : ℝ) < binaryTree.bondCritProb [] := by
      rw [binaryTree_bondCritProb_eq_half]; norm_num
    have hzero2 : (binaryTree.bondMeasure ⟨3 / 10, by norm_num, by norm_num⟩).real
        binaryTree.bondGlobalInfEvent = 0 :=
      binaryTree.bondMeasure_real_bondGlobalInfEvent_eq_zero_of_lt_bondCritProb
        binaryTree_connected hcrit_lt
    refine le_antisymm ?_ measureReal_nonneg
    calc (bernoulliHomMeasure (Sym2 (List Bool) × Fin 2 × Bool) (σ p_d)).real
            {ω | ∃ v : List Bool,
              {u | (dynamicUnionGraph alternatingBinaryTree 0 2 ω).Reachable v u}.Infinite}
          ≤ (bernoulliHomMeasure (Sym2 (List Bool) × Fin 2 × Bool) (σ p_d)).real
              (Φ₂ ⁻¹' binaryTree.bondGlobalInfEvent) := measureReal_mono hsub2
      _ = (bernoulliProdMeasure p_edge₂).real binaryTree.bondGlobalInfEvent := by
            rw [← map_measureReal_apply hmΦ₂ binaryTree.measurableSet_bondGlobalInfEvent, hmap₂]
      _ ≤ 0 := hzero2 ▸ hdom₂
  · -- 3-step union (B + 1 = 3, t ∈ Fin 3): even depths open prob 51/100, odd depths open prob 3/10
    let Φ₃ : (Sym2 (List Bool) × Fin 3 × Bool → Bool) → (binaryTree.edgeSet → Bool) :=
      fun ω e ↦ decide (∃ t : Fin 3, (alternatingBinaryTree t.val).Adj e.val.out.1 e.val.out.2 ∧
        ω (e.val, t, true) = true ∧ ω (e.val, t, false) = true)
    have hsub3 :
        {ω : Sym2 (List Bool) × Fin 3 × Bool → Bool |
          ∃ v : List Bool,
            {u | (dynamicUnionGraph alternatingBinaryTree 0 3 ω).Reachable v u}.Infinite} ⊆
        Φ₃ ⁻¹' binaryTree.bondGlobalInfEvent := by
      intro ω ⟨v, hv⟩
      refine ⟨v, hv.mono fun u hu ↦ SimpleGraph.Reachable.mono (fun x y hxy ↦ ?_) hu⟩
      rcases hxy with ⟨t, hadj, h1, h2⟩
      rw [Nat.zero_add] at hadj
      refine (binaryTree.bondOpenGraph_adj _ x y).mpr ⟨hadj.1, decide_eq_true ⟨t, ?_⟩⟩
      have hout : s((⟨s(x, y), binaryTree.mem_edgeSet.mpr hadj.1⟩ : binaryTree.edgeSet).val.out.1,
          (⟨s(x, y), binaryTree.mem_edgeSet.mpr hadj.1⟩ : binaryTree.edgeSet).val.out.2) =
          s(x, y) := Quot.out_eq s(x, y)
      rcases Sym2.eq_iff.mp hout with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]; exact ⟨hadj, h1, h2⟩
      · rw [hx, hy]
        exact ⟨hadj.symm, by simpa only [Sym2.eq_swap] using h1,
          by simpa only [Sym2.eq_swap] using h2⟩
    have hmΦ₃ : Measurable Φ₃ := by
      refine Measurable.of_eval fun e ↦ ?_
      change Measurable ((fun b : Fin 3 × Bool → Bool ↦
        decide (∃ t : Fin 3, (alternatingBinaryTree t.val).Adj e.val.out.1 e.val.out.2 ∧
          b (t, true) = true ∧ b (t, false) = true)) ∘
        fun ω : Sym2 (List Bool) × Fin 3 × Bool → Bool ↦ fun x ↦ ω (e.val, x))
      exact (measurable_of_countable _).comp
        (Measurable.of_eval fun x ↦ measurable_pi_apply (e.val, x))
    let q_even : unitInterval := ⟨51 / 100, by norm_num, by norm_num⟩
    let q_odd : unitInterval := ⟨3 / 10, by norm_num, by norm_num⟩
    let p_edge₃ : binaryTree.edgeSet → unitInterval := fun e ↦
      if edgeDepth e % 2 = 0 then q_even else q_odd
    have hmap₃_le : ∀ e : binaryTree.edgeSet,
        ((bernoulliHomMeasure (Fin 3 × Bool) (σ p_d)).map
          (fun b : Fin 3 × Bool → Bool ↦
            decide (∃ t : Fin 3, (alternatingBinaryTree t.val).Adj e.val.out.1 e.val.out.2 ∧
              b (t, true) = true ∧ b (t, false) = true))).real {true} ≤ (p_edge₃ e : ℝ) := by
      intro e
      rcases e with ⟨e_val, he_mem⟩
      refine Sym2.ind (fun u v huv ↦ ?_) e_val he_mem
      have hdepth_eq : edgeDepth ⟨s(u, v), huv⟩ = min u.length v.length := rfl
      have hmin_out : min (⟨s(u, v), huv⟩ : binaryTree.edgeSet).val.out.1.length
          (⟨s(u, v), huv⟩ : binaryTree.edgeSet).val.out.2.length = min u.length v.length := by
        have hout : s(s(u, v).out.1, s(u, v).out.2) = s(u, v) := Quot.out_eq s(u, v)
        rcases Sym2.eq_iff.mp hout with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · change min s(u, v).out.1.length s(u, v).out.2.length = min u.length v.length
          rw [h1', h2']
        · change min s(u, v).out.1.length s(u, v).out.2.length = min u.length v.length
          rw [h1', h2', min_comm]
      rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton true)]
      by_cases heven : min u.length v.length % 2 = 0
      · have hpeq : (p_edge₃ ⟨s(u, v), huv⟩ : ℝ) = 51 / 100 := by
          simp [p_edge₃, hdepth_eq, heven, q_even]
        rw [hpeq]
        have hsub_ev :
            {b : Fin 3 × Bool → Bool |
              ∃ t : Fin 3, (alternatingBinaryTree t.val).Adj
                (⟨s(u, v), huv⟩ : binaryTree.edgeSet).val.out.1
                (⟨s(u, v), huv⟩ : binaryTree.edgeSet).val.out.2 ∧
                b (t, true) = true ∧ b (t, false) = true} ⊆
            {b : Fin 3 × Bool → Bool |
              (b (0, true) = true ∧ b (0, false) = true) ∨
              (b (2, true) = true ∧ b (2, false) = true)} := by
          intro b ⟨t, hadj, h1, h2⟩
          have ht_mod : min u.length v.length % 2 = t.val % 2 := hmin_out ▸ hadj.2
          fin_cases t
          · exact Or.inl ⟨h1, h2⟩
          · simp [heven] at ht_mod
          · exact Or.inr ⟨h1, h2⟩
        have hpre_ev :
            (fun b : Fin 3 × Bool → Bool ↦
              decide (∃ t : Fin 3, (alternatingBinaryTree t.val).Adj
                (⟨s(u, v), huv⟩ : binaryTree.edgeSet).val.out.1
                (⟨s(u, v), huv⟩ : binaryTree.edgeSet).val.out.2 ∧
                b (t, true) = true ∧ b (t, false) = true)) ⁻¹' {true} ⊆
            {b : Fin 3 × Bool → Bool |
              (b (0, true) = true ∧ b (0, false) = true) ∨
              (b (2, true) = true ∧ b (2, false) = true)} := by
          intro b hb
          simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq] at hb
          exact hsub_ev hb
        refine le_trans (measureReal_mono hpre_ev) ?_
        have hcompl :
            ({b : Fin 3 × Bool → Bool |
              (b (0, true) = true ∧ b (0, false) = true) ∨
              (b (2, true) = true ∧ b (2, false) = true)}) =
            ({b : Fin 3 × Bool → Bool |
              ¬(b (0, true) = true ∧ b (0, false) = true) ∧
              ¬(b (2, true) = true ∧ b (2, false) = true)})ᶜ := by
          ext b
          rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_and_or, not_and_or]
          tauto
        rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
        let g₂ : Fin 2 × Bool → Fin 3 × Bool := fun x ↦
          (if x.1 = 0 then 0 else 2, x.2)
        have hg₂ : Function.Injective g₂ := by
          intro x y h
          fin_cases x <;> fin_cases y <;> simp_all [g₂]
        have hpre2 :
            {b : Fin 3 × Bool → Bool |
              ¬(b (0, true) = true ∧ b (0, false) = true) ∧
              ¬(b (2, true) = true ∧ b (2, false) = true)} =
            (fun b x ↦ b (g₂ x)) ⁻¹'
              {c : Fin 2 × Bool → Bool |
                ¬(c (0, true) = true ∧ c (0, false) = true) ∧
                ¬(c (1, true) = true ∧ c (1, false) = true)} := by
          ext b; simp [g₂]
        rw [hpre2, ← map_measureReal_apply (Measurable.of_eval fun x ↦ measurable_pi_apply (g₂ x))
          MeasurableSet.of_discrete, SimpleGraph.map_precomp_bernoulliHomMeasure hg₂ (σ p_d)]
        have hfactor2 :
            (bernoulliHomMeasure (Fin 2 × Bool) (σ p_d)).real
              {c : Fin 2 × Bool → Bool |
                ¬(c (0, true) = true ∧ c (0, false) = true) ∧
                ¬(c (1, true) = true ∧ c (1, false) = true)} =
            ((bernoulliHomMeasure (Fin 2 × Bool) (σ p_d)).map
              (fun b : Fin 2 × Bool → Bool ↦
                decide (∃ t : Fin 2, b (t, true) = true ∧ b (t, false) = true))).real {false} := by
          rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton false)]
          congr 1; ext c; simp [Fin.exists_fin_two]
        have hfalse2 :
            ((bernoulliHomMeasure (Fin 2 × Bool) (σ p_d)).map
              (fun b : Fin 2 × Bool → Bool ↦
                decide (∃ t : Fin 2, b (t, true) = true ∧ b (t, false) = true))).real {false} =
            (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ 2 := by
          have hcomp2 : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by
            ext b; cases b <;> simp
          rw [hcomp2, probReal_compl_eq_one_sub (measurableSet_singleton true)]
          have hmap_u :
              ((bernoulliHomMeasure (Fin 2 × Bool) (σ p_d)).map
                (fun b : Fin 2 × Bool → Bool ↦
                  decide (∃ t : Fin 2, b (t, true) = true ∧ b (t, false) = true))).real {true} =
              1 - (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ 2 := by
            have h1 := map_unionBidirectionalLink_bernoulliHomMeasure
              (⊤ : SimpleGraph (Fin 2)) p_d 1
            let e₀ : (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨s(0, 1), by decide⟩
            have heval := congrArg (fun ν : Measure ((⊤ : SimpleGraph (Fin 2)).edgeSet → Bool) ↦
              (ν.map (fun η ↦ η e₀)).real {true}) h1
            have hleft :
                (((bernoulliHomMeasure ((⊤ : SimpleGraph (Fin 2)).edgeSet × Fin 2 × Bool)
                  (σ p_d)).map (unionBidirectionalLink (⊤ : SimpleGraph (Fin 2)) 1)).map
                  (fun η ↦ η e₀)).real {true} =
                ((bernoulliHomMeasure (Fin 2 × Bool) (σ p_d)).map
                  (fun b : Fin 2 × Bool → Bool ↦
                    decide (∃ t : Fin 2, b (t, true) = true ∧ b (t, false) = true))).real
                  {true} := by
              have hmu : Measurable (unionBidirectionalLink (⊤ : SimpleGraph (Fin 2)) 1) := by
                refine Measurable.of_eval fun e ↦ ?_
                change Measurable ((fun b : Fin 2 × Bool → Bool ↦
                  decide (∃ t : Fin 2, b (t, true) = true ∧ b (t, false) = true)) ∘
                  fun (ω : (⊤ : SimpleGraph (Fin 2)).edgeSet × Fin 2 × Bool → Bool)
                    (x : Fin 2 × Bool) ↦ ω (e, x))
                exact (measurable_of_countable _).comp
                  (Measurable.of_eval fun x ↦ measurable_pi_apply (e, x))
              rw [Measure.map_map (measurable_pi_apply e₀) hmu]
              let g_e₀ : Fin 2 × Bool → (⊤ : SimpleGraph (Fin 2)).edgeSet × Fin 2 × Bool :=
                fun x ↦ (e₀, x)
              have hg_e₀ : Function.Injective g_e₀ := fun x y h ↦ by simpa [g_e₀] using h
              have hcomp_e : (fun η ↦ η e₀) ∘ unionBidirectionalLink (⊤ : SimpleGraph (Fin 2)) 1 =
                  (fun b : Fin 2 × Bool → Bool ↦
                    decide (∃ t : Fin 2, b (t, true) = true ∧ b (t, false) = true)) ∘
                  (fun ω x ↦ ω (g_e₀ x)) := rfl
              have hmpull_e : Measurable (fun (ω : (⊤ : SimpleGraph (Fin 2)).edgeSet ×
                  Fin 2 × Bool → Bool) (x : Fin 2 × Bool) ↦ ω (g_e₀ x)) :=
                Measurable.of_eval fun x ↦ measurable_pi_apply (g_e₀ x)
              rw [hcomp_e, ← Measure.map_map (measurable_of_countable _) hmpull_e,
                SimpleGraph.map_precomp_bernoulliHomMeasure hg_e₀ (σ p_d)]
            rw [hleft, (⊤ : SimpleGraph (Fin 2)).bondMeasure_def, bernoulliHomMeasure_def,
              bernoulliHomMeasure_def,
              map_eval_bernoulliProdMeasure (fun _ ↦ σ (unionLinkRemovalUnit p_d 1)) e₀] at heval
            have hber : (bernoulliMeasure true false (σ (unionLinkRemovalUnit p_d 1))).real
                {true} = 1 - (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ 2 := by
              rw [measureReal_def, bernoulliMeasure_apply_of_mem_of_notMem _
                (measurableSet_singleton true) rfl (by simp)]
              simp [coe_unionLinkRemovalUnit]
            exact heval.trans hber
          linarith
        rw [hfactor2, hfalse2, hpl_val]
        norm_num
      · have hpeq : (p_edge₃ ⟨s(u, v), huv⟩ : ℝ) = 3 / 10 := by
          simp [p_edge₃, hdepth_eq, heven, q_odd]
        rw [hpeq]
        have hsub_od :
            {b : Fin 3 × Bool → Bool |
              ∃ t : Fin 3, (alternatingBinaryTree t.val).Adj
                (⟨s(u, v), huv⟩ : binaryTree.edgeSet).val.out.1
                (⟨s(u, v), huv⟩ : binaryTree.edgeSet).val.out.2 ∧
                b (t, true) = true ∧ b (t, false) = true} ⊆
            {b : Fin 3 × Bool → Bool | b (1, true) = true ∧ b (1, false) = true} := by
          intro b ⟨t, hadj, h1, h2⟩
          have ht_mod : min u.length v.length % 2 = t.val % 2 := hmin_out ▸ hadj.2
          fin_cases t
          · change min u.length v.length % 2 = 0 at ht_mod; exact False.elim (by omega)
          · exact ⟨h1, h2⟩
          · change min u.length v.length % 2 = 0 at ht_mod; exact False.elim (by omega)
        have hpre_od :
            (fun b : Fin 3 × Bool → Bool ↦
              decide (∃ t : Fin 3, (alternatingBinaryTree t.val).Adj
                (⟨s(u, v), huv⟩ : binaryTree.edgeSet).val.out.1
                (⟨s(u, v), huv⟩ : binaryTree.edgeSet).val.out.2 ∧
                b (t, true) = true ∧ b (t, false) = true)) ⁻¹' {true} ⊆
            {b : Fin 3 × Bool → Bool | b (1, true) = true ∧ b (1, false) = true} := by
          intro b hb
          simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq] at hb
          exact hsub_od hb
        refine le_trans (measureReal_mono hpre_od) ?_
        let g₁ : Bool → Fin 3 × Bool := fun dir ↦ (1, dir)
        have hg₁ : Function.Injective g₁ := fun d₁ d₂ h ↦ by simpa [g₁] using h
        have hpre1 : {b : Fin 3 × Bool → Bool | b (1, true) = true ∧ b (1, false) = true} =
            (fun b dir ↦ b (g₁ dir)) ⁻¹' ({fun _ : Bool ↦ true} : Set (Bool → Bool)) := by
          ext b; simp [g₁, funext_iff, Bool.forall_bool, and_comm]
        rw [hpre1, ← map_measureReal_apply (Measurable.of_eval fun d ↦ measurable_pi_apply (g₁ d))
          (measurableSet_singleton _), SimpleGraph.map_precomp_bernoulliHomMeasure hg₁ (σ p_d),
          bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
        simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_bool,
          unitInterval.coe_symm_eq, hpd_val]
        have hsq : Real.sqrt (3 / 10) ^ 2 = 3 / 10 := Real.sq_sqrt (by norm_num)
        nlinarith
    let q_real₃ : binaryTree.edgeSet → unitInterval := fun e ↦
      ⟨((bernoulliHomMeasure (Fin 3 × Bool) (σ p_d)).map
        (fun b : Fin 3 × Bool → Bool ↦
          decide (∃ t : Fin 3, (alternatingBinaryTree t.val).Adj e.val.out.1 e.val.out.2 ∧
            b (t, true) = true ∧ b (t, false) = true))).real {true},
        ⟨measureReal_nonneg, measureReal_le_one⟩⟩
    have hmap₃ : (bernoulliHomMeasure (Sym2 (List Bool) × Fin 3 × Bool) (σ p_d)).map Φ₃ =
        bernoulliProdMeasure q_real₃ := by
      let outer₃ : (binaryTree.edgeSet → (Fin 3 × Bool → Bool)) → (binaryTree.edgeSet → Bool) :=
        fun η e ↦ decide (∃ t : Fin 3, (alternatingBinaryTree t.val).Adj e.val.out.1 e.val.out.2 ∧
          η e (t, true) = true ∧ η e (t, false) = true)
      let pull₃ : (Sym2 (List Bool) × Fin 3 × Bool → Bool) →
          (binaryTree.edgeSet × (Fin 3 × Bool) → Bool) := fun ω x ↦ ω (x.1.val, x.2)
      have hfactor : Φ₃ =
          outer₃ ∘ (MeasurableEquiv.curry binaryTree.edgeSet (Fin 3 × Bool) Bool) ∘ pull₃ := rfl
      have hinj_prod : Function.Injective
          (fun x : binaryTree.edgeSet × (Fin 3 × Bool) ↦ (x.1.val, x.2)) :=
        fun a b h ↦ Prod.ext (Subtype.ext (congrArg (fun p ↦ p.1) h))
          (congrArg (fun p ↦ p.2) h)
      have hm_e : Measurable outer₃ := by
        refine Measurable.of_eval fun e ↦ ?_
        change Measurable ((fun b : Fin 3 × Bool → Bool ↦
          decide (∃ t : Fin 3, (alternatingBinaryTree t.val).Adj e.val.out.1 e.val.out.2 ∧
            b (t, true) = true ∧ b (t, false) = true)) ∘
          fun (η : binaryTree.edgeSet → (Fin 3 × Bool → Bool)) ↦ η e)
        exact (measurable_of_countable _).comp (measurable_pi_apply e)
      have hmpull₃ : Measurable pull₃ :=
        Measurable.of_eval fun x ↦ measurable_pi_apply (x.1.val, x.2)
      rw [hfactor,
        ← Measure.map_map hm_e ((MeasurableEquiv.curry _ _ _).measurable.comp hmpull₃),
        ← Measure.map_map (MeasurableEquiv.curry _ _ _).measurable hmpull₃,
        SimpleGraph.map_precomp_bernoulliHomMeasure hinj_prod (σ p_d),
        bernoulliHomMeasure_def, bernoulliProdMeasure_def,
        Measure.infinitePi_map_curry (μ := fun (_ : binaryTree.edgeSet) (_ : Fin 3 × Bool) ↦
          bernoulliMeasure true false (σ p_d))]
      let pred₃ : binaryTree.edgeSet → (Fin 3 × Bool → Bool) → Bool := fun e b ↦
        decide (∃ t : Fin 3, (alternatingBinaryTree t.val).Adj e.val.out.1 e.val.out.2 ∧
          b (t, true) = true ∧ b (t, false) = true)
      change Measure.map (fun (η : binaryTree.edgeSet → (Fin 3 × Bool → Bool)) e ↦
        pred₃ e (η e)) _ = _
      rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_countable _)]
      refine congrArg Measure.infinitePi (funext fun e ↦ ?_)
      exact measure_bool_eq_bernoulliMeasure _ (q_real₃ e) rfl
    have hdom₃ : (bernoulliProdMeasure q_real₃).real binaryTree.bondGlobalInfEvent ≤
        (bernoulliProdMeasure p_edge₃).real binaryTree.bondGlobalInfEvent :=
      bernoulliProdMeasure_real_mono_of_isUpperSet hmap₃_le
        binaryTree.isUpperSet_bondGlobalInfEvent binaryTree.measurableSet_bondGlobalInfEvent
    have hp_edge₃_zero : (bernoulliProdMeasure p_edge₃).real binaryTree.bondGlobalInfEvent = 0 := by
      rw [show binaryTree.bondGlobalInfEvent = ⋃ v : List Bool, binaryTree.bondInfClusterEvent v
        by ext; simp, measureReal_def, ENNReal.toReal_eq_zero_iff]
      refine Or.inl (measure_iUnion_null fun v ↦ ?_)
      have hzero_v :
          (bernoulliProdMeasure p_edge₃).real (binaryTree.bondInfClusterEvent v) = 0 := by
        refine le_antisymm ?_ measureReal_nonneg
        set k := v.length
        have htend : Filter.Tendsto (fun r : ℕ ↦ (4 : ℝ) ^ k * (612 / 1000 : ℝ) ^ r)
            Filter.atTop (nhds 0) := by
          simpa using tendsto_const_nhds.mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one
              (by norm_num) (by norm_num : (612 / 1000 : ℝ) < 1))
        refine ge_of_tendsto htend (Filter.Eventually.of_forall fun r ↦ ?_)
        let m := k + r
        have hkm : k ≤ 2 * m := by omega
        have hinf_sub : binaryTree.bondInfClusterEvent v ⊆
            {ω | ∃ w : List Bool, w.length = 2 * m ∧
              (binaryTree.bondOpenGraph ω).Reachable v w} := by
          intro ω hω
          have hnot_sub : ¬ (binaryTree.bondCluster ω v ⊆ {u : List Bool | u.length < 2 * m}) :=
            fun hsub ↦ hω ((finite_length_lt (2 * m)).subset hsub)
          obtain ⟨w, hw_mem, hw_len⟩ := Set.not_subset.mp hnot_sub
          obtain ⟨p⟩ := (binaryTree.mem_bondCluster ω v w).mp hw_mem
          exact exists_vert_length_of_walk (binaryTree.bondOpenGraph_le ω) p (2 * m) hkm
            (not_lt.mp hw_len)
        have hprod_le : ∀ (w : List Bool) (hwn : w.length = 2 * m),
            (∏ j : Fin (2 * m - k),
              (p_edge₃ (ancEdge w ⟨j.val, hwn.symm ▸ Nat.lt_of_lt_of_le j.isLt
                (Nat.sub_le (2 * m) k)⟩) : ℝ)) ≤ (153 / 1000 : ℝ) ^ r := by
          intro w hwn
          let f : ℕ → ℝ := fun idx ↦
            if h : idx < 2 * m then (p_edge₃ (ancEdge w ⟨idx, hwn.symm ▸ h⟩) : ℝ) else 1
          have hf_eq : ∀ (idx : ℕ) (h : idx < 2 * m),
              f idx = (p_edge₃ (ancEdge w ⟨idx, hwn.symm ▸ h⟩) : ℝ) :=
            fun idx h ↦ dite_eq_left h
          have hle_split :
              (∏ j : Fin (2 * m - k),
                (p_edge₃ (ancEdge w ⟨j.val, hwn.symm ▸ Nat.lt_of_lt_of_le j.isLt
                  (Nat.sub_le (2 * m) k)⟩) : ℝ)) ≤
                ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * m - k) ↦ j.val < 2 * r),
                  f j.val := by
            rw [Finset.prod_filter]
            gcongr with j _
            · intro j _; exact (p_edge₃ _).2.1
            · have hj_lt : j.val < 2 * m := Nat.lt_of_lt_of_le j.isLt (Nat.sub_le (2 * m) k)
              rw [hf_eq j.val hj_lt]
              split_ifs
              · exact le_rfl
              · exact (p_edge₃ _).2.2
          have hpair :
              (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * m - k) ↦ j.val < 2 * r),
                f j.val) = (153 / 1000 : ℝ) ^ r := by
            have hbij :
                (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * m - k) ↦ j.val < 2 * r), f j.val) =
                  ∏ idx ∈ Finset.range (2 * r), f idx := by
              refine Finset.prod_bij' (fun j _ ↦ j.val)
                (fun idx hidx ↦ ⟨idx, by have := Finset.mem_range.mp hidx; omega⟩)
                ?_ ?_ ?_ ?_ ?_
              · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
              · intro idx hidx
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hidx⟩
              · intro _ _; rfl
              · intro _ _; rfl
              · intro _ _; rfl
            rw [hbij, prod_range_two_mul]
            have hpair_eq : ∀ s ∈ Finset.range r, f (2 * s) * f (2 * s + 1) = 153 / 1000 := by
              intro s hs
              have hs_lt : s < r := Finset.mem_range.mp hs
              have hlt1 : 2 * s < 2 * m := by omega
              have hlt2 : 2 * s + 1 < 2 * m := by omega
              rw [hf_eq (2 * s) hlt1, hf_eq (2 * s + 1) hlt2]
              have hd1 : edgeDepth (ancEdge w ⟨2 * s, hwn.symm ▸ hlt1⟩) =
                  2 * m - (2 * s + 1) := by
                simpa [hwn] using edgeDepth_ancEdge w ⟨2 * s, hwn.symm ▸ hlt1⟩
              have hd2 : edgeDepth (ancEdge w ⟨2 * s + 1, hwn.symm ▸ hlt2⟩) =
                  2 * m - (2 * s + 2) := by
                simpa [hwn] using edgeDepth_ancEdge w ⟨2 * s + 1, hwn.symm ▸ hlt2⟩
              simp only [p_edge₃, hd1, hd2]
              rcases Nat.mod_two_eq_zero_or_one (2 * m - (2 * s + 1)) with h0 | h1
              · have h2 : (2 * m - (2 * s + 2)) % 2 = 1 := by omega
                simp [h0, h2, q_even, q_odd]; norm_num
              · have h2 : (2 * m - (2 * s + 2)) % 2 = 0 := by omega
                simp [h1, h2, q_even, q_odd]; norm_num
            rw [Finset.prod_congr rfl hpair_eq, Finset.prod_const, Finset.card_range]
          exact hle_split.trans_eq hpair
        have hreach := bernoulliProdMeasure_reach_level_le p_edge₃ v (2 * m) hkm
          ((153 / 1000 : ℝ) ^ r) hprod_le
        calc (bernoulliProdMeasure p_edge₃).real (binaryTree.bondInfClusterEvent v)
              ≤ (bernoulliProdMeasure p_edge₃).real
                  {ω | ∃ w : List Bool, w.length = 2 * m ∧
                    (binaryTree.bondOpenGraph ω).Reachable v w} := measureReal_mono hinf_sub
          _ ≤ (2 : ℝ) ^ (2 * m) * (153 / 1000 : ℝ) ^ r := hreach
          _ = (4 : ℝ) ^ k * (612 / 1000 : ℝ) ^ r := by
                have h2m : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ k * (4 : ℝ) ^ r := by
                  rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, ← pow_add]
                rw [h2m, mul_assoc, ← mul_pow]
                norm_num
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hzero_v
      exact hzero_v.resolve_right (measure_ne_top _ _)
    refine le_antisymm ?_ measureReal_nonneg
    calc (bernoulliHomMeasure (Sym2 (List Bool) × Fin 3 × Bool) (σ p_d)).real
            {ω | ∃ v : List Bool,
              {u | (dynamicUnionGraph alternatingBinaryTree 0 3 ω).Reachable v u}.Infinite}
          ≤ (bernoulliHomMeasure (Sym2 (List Bool) × Fin 3 × Bool) (σ p_d)).real
              (Φ₃ ⁻¹' binaryTree.bondGlobalInfEvent) := measureReal_mono hsub3
      _ = (bernoulliProdMeasure q_real₃).real binaryTree.bondGlobalInfEvent := by
            rw [← map_measureReal_apply hmΦ₃ binaryTree.measurableSet_bondGlobalInfEvent, hmap₃]
      _ ≤ 0 := hp_edge₃_zero ▸ hdom₃

end Papers.arxiv_2208_14116
