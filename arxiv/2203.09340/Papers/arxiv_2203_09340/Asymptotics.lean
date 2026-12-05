module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Fox, "Connecting Slow Solutions to
Nested Recurrences with Linear Recurrent Sequences", arXiv:2203.09340 (v1),
https://arxiv.org/abs/2203.09340. Original paper copyright (c) 2022 Nathan Fox, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2203_09340.LeafCounting
public import Papers.arxiv_2203_09340.ZeckendorfTree

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Combinatorial Node Counts and Asymptotic Limit Theorem

Lean 4 formalization of Section 5 (, `TreeStuff.tex`, lines 1315–1396) of
Nathan Fox, *Connecting Slow Solutions to Nested Recurrences with Linear Recurrent Sequences*
(`arXiv:2203.09340v1`), under standard Lean axioms.

## Main declarations

* `nodeCount_finiteSpine`, `nodeCount_finiteTree`, `length_subskeletonNodes`,
  `length_prefixNodes`: exact vertex counts of the finite spine subtrees `T_{j,t}`, the finite
  trees `T_j`, individual sub-skeletons, and finite sub-skeleton prefixes.
* `nodeCountFormula`, `nodeCountFormula_def`, `nodeCountFormula_eq_subtreeLeafSums`,
  `erratum_nodeCountFormula_counterexample`, `card_nodesBelow_nthSkeletonLeaf`: Fox's Section 5
  node-count formula `N^*`, counterexample witness at `a = LinearRecSpec.conolly`, `N = 3`, and
  the exact formula `((nthSkeletonLeaf a (N - 1)).nodesBelow a).card = nodeCountFormula a
  w.digits + (w.digits.length + 1)` (`w = aZeckRep a (N - 1)`).
* `card_supernodes_below_nthSkeletonLeaf`, `firstLeafLabel_int_eq_card_nodesBelow`,
  `firstLeafLabel_le_and_le_add`: exact supernode count, exact relation between `n_N`
  (`firstLeafLabel a s N`) and `N^*`, and fiber bounds
  `n_N ≤ n ≤ n_N + (aZeckRep a N).digits.length + s`.
* `asymDenom`, `asymNumer`, `finiteSubtreeLeafCount_asymptotics`,
  `asymNumer_div_asymDenom_tendsto`, `card_nodesBelow_div_tendsto`,
  `firstLeafLabel_div_tendsto`, `leafCount_div_tendsto`, `main_asymptotics_theorem`:
  uniform ratio asymptotics `N^* / N → κ / (κ - 1)`, `n_N / N → κ / (κ - 1)`, and the main
  asymptotic theorem `L_{T,s}(n) / n → 1 - 1 / κ`.

## Source correspondence

* Section 5 (`TreeStuff.tex`, lines 1345–1356): `nodeCount_finiteSpine`, `nodeCount_finiteTree`,
  `length_subskeletonNodes`, `length_prefixNodes`, `nodeCountFormula`,
  `card_nodesBelow_nthSkeletonLeaf`.
* Section 5 (`TreeStuff.tex`, lines 1358 and 1373): `card_supernodes_below_nthSkeletonLeaf`,
  `firstLeafLabel_int_eq_card_nodesBelow`, `firstLeafLabel_le_and_le_add`.
* Section 5 (, `TreeStuff.tex`, lines 1316–1396):
  `card_nodesBelow_div_tendsto`, `firstLeafLabel_div_tendsto`, `leafCount_div_tendsto`,
  `main_asymptotics_theorem`.

## Formalization Notes

* Section 5 (`TreeStuff.tex`, lines 1345–1356, `arXiv:2203.09340v1`): writes the node count `N^*`
  up to the `N`-th leaf as `nodeCountFormula` evaluated on the representation of `N`, omitting
  `supernode M` and the `M + 1` nodes along the path to the leaf (totaling `w.digits.length + 1`
  nodes for `w = aZeckRep a (N - 1)`). Witnessed in `erratum_nodeCountFormula_counterexample` and
  repaired in `card_nodesBelow_nthSkeletonLeaf`.
* Section 5 (`TreeStuff.tex`, line 1358, `arXiv:2203.09340v1`): writes `n_N + z + s = n_N + m + s`
  with lowercase `m` for `M` in the `N = a_M` case; `firstLeafLabel_le_and_le_add` uses the clean
  bound `n ≤ firstLeafLabel a s N + (aZeckRep a N).digits.length + s`.
-/

public section

namespace Papers.arxiv_2203_09340

open Filter Polynomial SkeletonNode Topology

/-! ### 1. Exact Combinatorial Node Counts and Section 5 Erratum -/

section ExactNodeCounts

private theorem sum_replicate_nat' (n c : ℕ) : (List.replicate n c).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- Exact vertex count of the finite spine subtree `finiteSpine a j t` for `t ≤ j`. -/
theorem nodeCount_finiteSpine (a : LinearRecSpec) :
    ∀ {j t : ℕ}, t ≤ j →
      (finiteSpine a j t).nodeCount =
        ∑ r ∈ Finset.Icc 0 t, finiteSubtreeLeafCount a (j - r) (t - r)
  | _, 0, _ => by simp
  | j, t + 1, htj => by
    have hlt : t < j := Nat.lt_of_succ_le htj
    have ih_jt := nodeCount_finiteSpine a hlt.le
    have ih_tt := nodeCount_finiteSpine a (le_rfl : t ≤ t)
    rw [finiteSpine_succ, OrderedTree.nodeCount_node, List.map_cons, List.sum_cons,
      List.map_replicate, sum_replicate_nat', ih_jt, ih_tt]
    rw [Finset.sum_Icc_succ_top (Nat.zero_le (t + 1)), Nat.sub_self,
      finiteSubtreeLeafCount_zero_right]
    have hstep :
        ∑ r ∈ Finset.Icc 0 t, finiteSubtreeLeafCount a (j - r) (t + 1 - r) =
          ∑ r ∈ Finset.Icc 0 t,
            (finiteSubtreeLeafCount a (j - r) (t - r) +
              (a.bigLambda (j - t) - 1) * finiteSubtreeLeafCount a (t - r) (t - r)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrt : r ≤ t := (Finset.mem_Icc.mp hr).2
      rw [show t + 1 - r = (t - r) + 1 by omega, finiteSubtreeLeafCount_succ,
        show (j - r) - (t - r) = j - t by omega]
    rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    omega

private theorem sum_Icc_rev' {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ r ∈ Finset.Icc 0 n, f (n - r) = ∑ r ∈ Finset.Icc 0 n, f r :=
  Finset.sum_bij' (fun r _ ↦ n - r) (fun r _ ↦ n - r)
    (fun _ _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le _ _⟩)
    (fun _ _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le _ _⟩)
    (fun _ hr ↦ Nat.sub_sub_self (Finset.mem_Icc.mp hr).2)
    (fun _ hr ↦ Nat.sub_sub_self (Finset.mem_Icc.mp hr).2)
    (fun _ _ ↦ rfl)

/-- Exact vertex count of `finiteTree a j`: `∑ r ∈ Icc 0 j, L(r, r)`. -/
theorem nodeCount_finiteTree (a : LinearRecSpec) (j : ℕ) :
    (finiteTree a j).nodeCount = ∑ r ∈ Finset.Icc 0 j, finiteSubtreeLeafCount a r r := by
  rw [finiteTree_def, nodeCount_finiteSpine a le_rfl]
  exact sum_Icc_rev' j (fun r ↦ finiteSubtreeLeafCount a r r)

private theorem length_allPathsChildren_of {α : Type*} :
    ∀ (idx : ℕ) (cs : List (OrderedTree α)),
      (∀ c ∈ cs, (allPaths c).length = c.nodeCount) →
      (allPathsChildren idx cs).length = (cs.map OrderedTree.nodeCount).sum
  | _, [], _ => rfl
  | idx, c :: cs, h => by
    simp only [allPathsChildren, List.length_append, List.length_map, List.map_cons,
      List.sum_cons]
    rw [h c List.mem_cons_self,
      length_allPathsChildren_of (idx + 1) cs (fun d hd ↦ h d (List.mem_cons_of_mem _ hd))]

private theorem length_allPaths {α : Type*} (t : OrderedTree α) :
    (allPaths t).length = t.nodeCount := by
  induction t with
  | node l cs ih =>
    rw [allPaths_node, List.length_cons, OrderedTree.nodeCount_node,
      length_allPathsChildren_of 0 cs ih]
    omega

private theorem length_copyNodes (a : LinearRecSpec) (m : ℕ) (r : Fin (a.totalLambda - 1)) :
    (copyNodes a m r).length = (finiteTree a m).nodeCount := by
  rw [copyNodes, List.length_pmap, length_allPaths]

/-- The `i`-th sub-skeleton has exactly `a.seq i` vertices. -/
theorem length_subskeletonNodes (a : LinearRecSpec) (i : ℕ) :
    (subskeletonNodes a i).length = a.seq i := by
  cases i with
  | zero => simp [subskeletonNodes, a.seq_le_zero le_rfl]
  | succ m =>
    rw [subskeletonNodes, List.length_cons, List.length_flatten, List.map_map]
    have hmap :
        (List.finRange (a.totalLambda - 1)).map (List.length ∘ copyNodes a m) =
          List.replicate (a.totalLambda - 1) (finiteTree a m).nodeCount := by
      refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
      simp [length_copyNodes]
    rw [hmap, sum_replicate_nat', nodeCount_finiteTree, Finset.mul_sum]
    have hterm :
        ∑ r ∈ Finset.Icc 0 m, (a.totalLambda - 1) * finiteSubtreeLeafCount a r r =
          ∑ r ∈ Finset.Icc 0 m, (a.seq (r + 1 : ℕ) - a.seq r) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [finiteSubtreeLeafCount_self]
      exact Nat.mul_div_cancel' (totalLambda_sub_one_dvd_seq_succ_sub_seq a r)
    rw [hterm]
    clear hmap hterm
    induction m with
    | zero =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.zero_add]
      have h0 : a.seq (0 : ℕ) = 1 := by rw [Nat.cast_zero, a.seq_le_zero le_rfl]
      have hle : a.seq (0 : ℕ) ≤ a.seq (1 : ℕ) :=
        a.seq_strictMono_nat.monotone (Nat.zero_le 1)
      omega
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.zero_le (k + 1))]
      have hle : a.seq (k + 1 : ℕ) ≤ a.seq (k + 1 + 1 : ℕ) :=
        a.seq_strictMono_nat.monotone (Nat.le_add_right (k + 1) 1)
      omega

/-- The prefix of sub-skeletons `0` through `M` has `∑ r ∈ Icc 0 M, a.seq r` vertices. -/
theorem length_prefixNodes (a : LinearRecSpec) (M : ℕ) :
    (prefixNodes a M).length = ∑ r ∈ Finset.Icc 0 M, a.seq r := by
  rw [prefixNodes, List.length_flatten, List.map_map]
  induction M with
  | zero => simp [subskeletonNodes, a.seq_le_zero le_rfl]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Function.comp_apply, length_subskeletonNodes, ih,
      Finset.sum_Icc_succ_top (Nat.zero_le (m + 1))]

/-- Literal Section 5 node-count formula (`TreeStuff.tex:1355`) for a digit list `d`
(`M = d.length - 1`). -/
def nodeCountFormula (a : LinearRecSpec) (d : List ℕ) : ℕ :=
  (∑ r ∈ Finset.Icc 0 (d.length - 1), a.seq r) +
    (∑ i ∈ (Finset.Icc 0 (d.length - 1)).filter (fun i ↦ msdDigit d i ≠ 0),
      (msdDigit d i - 1) * (finiteTree a i).nodeCount) +
    ∑ p ∈ successiveNonzeroPairs d, (finiteSpine a p.2 p.1).nodeCount

/-- Definitional characterization of `nodeCountFormula`. -/
theorem nodeCountFormula_def (a : LinearRecSpec) (d : List ℕ) :
    nodeCountFormula a d =
      (∑ r ∈ Finset.Icc 0 (d.length - 1), a.seq r) +
        (∑ i ∈ (Finset.Icc 0 (d.length - 1)).filter (fun i ↦ msdDigit d i ≠ 0),
          (msdDigit d i - 1) * (finiteTree a i).nodeCount) +
        ∑ p ∈ successiveNonzeroPairs d, (finiteSpine a p.2 p.1).nodeCount := by rfl

/-- Triple-sum expansion of `nodeCountFormula` matching `TreeStuff.tex:1355`. -/
theorem nodeCountFormula_eq_subtreeLeafSums (a : LinearRecSpec) (d : List ℕ) :
    nodeCountFormula a d =
      (∑ r ∈ Finset.Icc 0 (d.length - 1), a.seq r) +
        (∑ i ∈ (Finset.Icc 0 (d.length - 1)).filter (fun i ↦ msdDigit d i ≠ 0),
          (msdDigit d i - 1) *
            ∑ r ∈ Finset.Icc 0 i, finiteSubtreeLeafCount a (i - r) (i - r)) +
        ∑ p ∈ successiveNonzeroPairs d,
          ∑ r ∈ Finset.Icc 0 p.1, finiteSubtreeLeafCount a (p.2 - r) (p.1 - r) := by
  rw [nodeCountFormula_def]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [finiteTree_def, nodeCount_finiteSpine a le_rfl]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    exact nodeCount_finiteSpine a (mem_successiveNonzeroPairs.mp hp).1.le

private def pathsLeCount {α : Type*} (t : OrderedTree α) (q : List ℕ) : ℕ :=
  ((allPaths t).filter (fun p ↦ decide (compareList p q ≠ .gt))).length

private def allPathsChildrenLeCount {α : Type*} (idx : ℕ) (cs : List (OrderedTree α))
    (q : List ℕ) : ℕ :=
  ((allPathsChildren idx cs).filter (fun p ↦ decide (compareList p q ≠ .gt))).length

private theorem head_ge_of_mem_allPathsChildren' {α : Type*} :
    ∀ (idx : ℕ) (cs : List (OrderedTree α)) (p : List ℕ),
      p ∈ allPathsChildren idx cs → ∃ i q, p = i :: q ∧ idx ≤ i
  | _, [], _, hp => by simp [allPathsChildren] at hp
  | idx, _ :: cs, p, hp => by
    simp only [allPathsChildren, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, _, rfl⟩ | hp'
    · exact ⟨idx, q, rfl, le_rfl⟩
    · obtain ⟨i, q, rfl, hi⟩ := head_ge_of_mem_allPathsChildren' (idx + 1) cs p hp'
      exact ⟨i, q, rfl, by omega⟩

private theorem pathsLeCount_nil {α : Type*} (l : α) (cs : List (OrderedTree α)) :
    pathsLeCount (OrderedTree.node l cs) [] = 1 := by
  rw [pathsLeCount, allPaths_node, List.filter_cons]
  have hnil : decide (compareList [] [] ≠ .gt) = true := rfl
  have hrest :
      (allPathsChildren 0 cs).filter (fun p ↦ decide (compareList p [] ≠ .gt)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    obtain ⟨i, q, rfl, _⟩ := head_ge_of_mem_allPathsChildren' 0 cs p hp
    simp
  rw [hnil, hrest]; simp

private theorem allPathsChildrenLeCount_eq {α : Type*} :
    ∀ (idx : ℕ) (cs : List (OrderedTree α)) {c : ℕ} (hc : c < cs.length) (q' : List ℕ),
      allPathsChildrenLeCount idx cs ((idx + c) :: q') =
        ((cs.take c).map OrderedTree.nodeCount).sum + pathsLeCount (cs[c]'hc) q'
  | _, [], _, hc, _ => absurd hc (Nat.not_lt_zero _)
  | idx, d :: ds, 0, _, q' => by
    rw [allPathsChildrenLeCount, allPathsChildren, List.filter_append, List.length_append]
    have hfirst :
        (((allPaths d).map (idx :: ·)).filter
            (fun p ↦ decide (compareList p ((idx + 0) :: q') ≠ .gt))).length =
          pathsLeCount d q' := by
      rw [Nat.add_zero, List.filter_map, List.length_map, pathsLeCount]
      congr 2
      ext p
      simp
    have hsecond :
        ((allPathsChildren (idx + 1) ds).filter
            (fun p ↦ decide (compareList p ((idx + 0) :: q') ≠ .gt))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp
      obtain ⟨i, r, rfl, hi⟩ := head_ge_of_mem_allPathsChildren' (idx + 1) ds p hp
      simp [Nat.compare_eq_gt.mpr (by omega : idx < i)]
    rw [hfirst, hsecond, add_zero]; simp
  | idx, d :: ds, c' + 1, hc, q' => by
    rw [allPathsChildrenLeCount, allPathsChildren, List.filter_append, List.length_append]
    have hfirst :
        (((allPaths d).map (idx :: ·)).filter
            (fun p ↦ decide (compareList p ((idx + (c' + 1)) :: q') ≠ .gt))).length =
          d.nodeCount := by
      rw [List.filter_eq_self.mpr]
      · rw [List.length_map, length_allPaths]
      · intro p hp
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
        simp [Nat.compare_eq_lt.mpr (by omega : idx < idx + (c' + 1))]
    have hsecond :=
      allPathsChildrenLeCount_eq (idx + 1) ds (by simp at hc; omega : c' < ds.length) q'
    have hidx : idx + (c' + 1) = (idx + 1) + c' := by omega
    rw [hfirst, hidx]
    change d.nodeCount + allPathsChildrenLeCount (idx + 1) ds ((idx + 1 + c') :: q') = _
    rw [hsecond]
    simp [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem pathsLeCount_cons {α : Type*} (l : α) (cs : List (OrderedTree α))
    {c : ℕ} (hc : c < cs.length) (q' : List ℕ) :
    pathsLeCount (OrderedTree.node l cs) (c :: q') =
      1 + ((cs.take c).map OrderedTree.nodeCount).sum + pathsLeCount (cs[c]'hc) q' := by
  rw [pathsLeCount, allPaths_node, List.filter_cons]
  have hnil : decide (compareList [] (c :: q') ≠ .gt) = true := rfl
  simp only [hnil, ↓reduceIte, List.length_cons]
  have hchildren := allPathsChildrenLeCount_eq 0 cs hc q'
  rw [Nat.zero_add] at hchildren
  change allPathsChildrenLeCount 0 cs (c :: q') + 1 = _
  rw [hchildren]
  omega

private theorem drop_sub_succ_eq_msdDigit_cons {d : List ℕ} {t : ℕ} (ht : t < d.length) :
    d.drop (d.length - (t + 1)) = msdDigit d t :: d.drop (d.length - t) := by
  have hlt : d.length - (t + 1) < d.length := by omega
  rw [List.drop_eq_getElem_cons hlt, msdDigit_of_lt ht]
  have aux : ∀ k (hk : k < d.length), k = d.length - 1 - t →
      d[k]'hk = d[d.length - 1 - t] := by rintro _ _ rfl; rfl
  rw [aux _ hlt (by omega), show d.length - (t + 1) + 1 = d.length - t by omega]

private theorem filter_range_succ_of_ne_zero {d : List ℕ} {t : ℕ} (hnz : msdDigit d t ≠ 0) :
    (Finset.range (t + 1)).filter (fun i ↦ msdDigit d i ≠ 0) =
      insert t ((Finset.range t).filter (fun i ↦ msdDigit d i ≠ 0)) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  exact ⟨fun ⟨hi, h⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (fun hlt ↦ Or.inr ⟨hlt, h⟩) Or.inl,
    fun h ↦ h.elim (fun hit ↦ ⟨hit ▸ Nat.lt_succ_self t, hit ▸ hnz⟩)
      fun ⟨hlt, h'⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, h'⟩⟩

private theorem filter_pairs_lt_succ_of_ne_zero {d : List ℕ} {t j : ℕ}
    (htj : t < j) (ht_nz : msdDigit d t ≠ 0) (hj_nz : msdDigit d j ≠ 0)
    (hzero : ∀ q, t < q → q < j → msdDigit d q = 0) :
    (successiveNonzeroPairs d).filter (fun p ↦ p.1 < t + 1) =
      insert (t, j) ((successiveNonzeroPairs d).filter (fun p ↦ p.1 < t)) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, mem_successiveNonzeroPairs, Finset.mem_insert, Prod.mk.injEq]
  refine ⟨fun ⟨hp, hx⟩ ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨hp, hlt⟩); exacts
    [⟨⟨htj, ht_nz, hj_nz, hzero⟩, Nat.lt_succ_self _⟩, ⟨hp, Nat.lt_succ_of_lt hlt⟩]⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
  · exact Or.inr ⟨hp, hlt⟩
  · refine Or.inl ⟨rfl, ?_⟩; rcases lt_trichotomy y j with hyj | rfl | hjy
    · exact absurd (hzero y hp.1 hyj) hp.2.2.1
    · rfl
    · exact absurd (hp.2.2.2 j htj hjy) hj_nz

private theorem getElem_cons_replicate {α : Type*} (x y : α) (n : ℕ) {i : ℕ}
    (hi1 : 1 ≤ i) (hi : i < (x :: List.replicate n y).length) :
    (x :: List.replicate n y)[i]'hi = y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [List.getElem_cons_succ, List.getElem_replicate]

private theorem take_cons_replicate {α : Type*} (x y : α) (n i : ℕ) (hi1 : 1 ≤ i)
    (hi : i ≤ n + 1) :
    (x :: List.replicate n y).take i = x :: List.replicate (i - 1) y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp only [List.take_succ_cons, List.take_replicate]
  congr 2
  omega

private theorem pathsLeCount_finiteSpine (a : LinearRecSpec) (d : List ℕ) :
    ∀ (t : ℕ) {j : ℕ}, t ≤ j → j < d.length →
      IsPath (finiteSpine a j t) (d.drop (d.length - t)) →
      msdDigit d j ≠ 0 → (∀ q, t ≤ q → q < j → msdDigit d q = 0) →
      pathsLeCount (finiteSpine a j t) (d.drop (d.length - t)) =
        (t + 1) +
          (∑ i ∈ (Finset.range t).filter (fun i ↦ msdDigit d i ≠ 0),
            (msdDigit d i - 1) * (finiteTree a i).nodeCount) +
          ∑ p ∈ (successiveNonzeroPairs d).filter (fun p ↦ p.1 < t),
            (finiteSpine a p.2 p.1).nodeCount
  | 0, _, _, _, _, _, _ => by
    rw [Nat.sub_zero, List.drop_length, finiteSpine_zero, pathsLeCount_nil]; simp
  | t + 1, j, htj, hjd, hp, hj_nz, hzero => by
    have htd : t < d.length := by omega
    rw [drop_sub_succ_eq_msdDigit_cons htd] at hp ⊢
    set l := msdDigit d t; set q' := d.drop (d.length - t)
    set cs := finiteSpine a j t ::
      List.replicate (a.bigLambda (j - t) - 1) (finiteSpine a t t)
    have hsp_eq : finiteSpine a j (t + 1) = OrderedTree.node () cs := finiteSpine_succ a j t
    rw [hsp_eq] at hp ⊢
    obtain ⟨hl_lt, hq'⟩ := (isPath_cons_iff () cs l q').mp hp
    rw [pathsLeCount_cons () cs hl_lt q']
    rcases eq_or_ne l 0 with hl0 | hl_nz
    · have hcs0 : cs[l]'hl_lt = finiteSpine a j t := by simp [cs, hl0]
      have htake0 : cs.take l = [] := by simp [hl0]
      rw [hcs0] at hq'
      rw [hcs0, htake0]
      dsimp only [q']
      have hzero' : ∀ q, t ≤ q → q < j → msdDigit d q = 0 := fun q hqt hqj ↦
        (eq_or_lt_of_le hqt).elim (fun h ↦ h ▸ hl0) fun hgt ↦ hzero q hgt hqj
      have hfilt0 : (Finset.range (t + 1)).filter (fun i ↦ msdDigit d i ≠ 0) =
          (Finset.range t).filter (fun i ↦ msdDigit d i ≠ 0) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨hi, h⟩ ↦ ⟨(Nat.lt_succ_iff_lt_or_eq.mp hi).elim id
          fun he ↦ absurd (he ▸ hl0) h, h⟩, fun ⟨hi, h⟩ ↦ ⟨Nat.lt_succ_of_lt hi, h⟩⟩
      have hpairs0 : (successiveNonzeroPairs d).filter (fun p ↦ p.1 < t + 1) =
          (successiveNonzeroPairs d).filter (fun p ↦ p.1 < t) := by
        ext p; simp only [Finset.mem_filter, mem_successiveNonzeroPairs]
        exact and_congr_right fun hp' ↦ ⟨fun hlt ↦ (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim id
          fun he ↦ absurd (he ▸ hl0) hp'.2.1, Nat.lt_succ_of_lt⟩
      have ih := pathsLeCount_finiteSpine a d t (Nat.le_of_succ_le htj) hjd hq' hj_nz hzero'
      rw [ih, hfilt0, hpairs0]; simp; omega
    · have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl_nz
      have hlen_cs : cs.length = 1 + (a.bigLambda (j - t) - 1) := by simp [cs]; omega
      have hcsl : cs[l]'hl_lt = finiteSpine a t t :=
        getElem_cons_replicate _ _ _ hl1 hl_lt
      have htakel : cs.take l =
          finiteSpine a j t :: List.replicate (l - 1) (finiteSpine a t t) :=
        take_cons_replicate _ _ _ l hl1 (by omega)
      rw [hcsl] at hq'
      rw [hcsl, htakel]
      dsimp only [q']
      rw [List.map_cons, List.sum_cons, List.map_replicate, sum_replicate_nat',
        ← finiteTree_def]
      have ih := pathsLeCount_finiteSpine a d t le_rfl htd hq' hl_nz (fun _ _ _ ↦ by omega)
      rw [← finiteTree_def] at ih
      rw [ih, filter_range_succ_of_ne_zero hl_nz, Finset.sum_insert (by simp),
        filter_pairs_lt_succ_of_ne_zero (Nat.lt_of_succ_le htj) hl_nz hj_nz hzero,
        Finset.sum_insert (by simp)]
      dsimp only [l]; omega

private theorem leafToDigitsWalk_copy (a : LinearRecSpec) (m : ℕ) (r : Fin (a.totalLambda - 1)) :
    ∀ (p : List ℕ) (hp : IsPath (finiteTree a m) p),
      leafToDigitsWalk a (.copy m r p hp) = (r.1 + 1) :: p := by
  intro p
  induction p using List.reverseRecOn with
  | nil =>
    intro hp
    rw [leafToDigitsWalk_step a (by simp) (by simp), parent_copy_nil, nodeType_copy_nil,
      leafToDigitsWalk_of_isSupernode a (isSupernode_supernode m |>.mpr trivial), List.nil_append]
  | append_singleton q idx ih =>
    intro hp
    rw [leafToDigitsWalk_step a (by simp) (by simp), parent_copy_append, nodeType_copy_append,
      ih (isPath_prefix hp), List.cons_append]

private theorem exists_copy_eq_digitsToLeaf (a : LinearRecSpec) (w : AZeckWord a) :
    ∃ (r : Fin (a.totalLambda - 1))
      (hp : IsPath (finiteTree a (w.digits.length - 1)) w.digits.tail),
      digitsToLeaf a w = .copy (w.digits.length - 1) r w.digits.tail hp ∧
        r.1 + 1 = msdDigit w.digits (w.digits.length - 1) := by
  have hne : digitsToLeaf a w ≠ .leaf0 := digitsToLeaf_ne_leaf0 a w
  have hns : ¬ (digitsToLeaf a w).isSupernode := not_isSupernode_digitsToLeaf a w
  have hidx : (digitsToLeaf a w).subskeletonIndex = w.digits.length :=
    subskeletonIndex_digitsToLeaf a w
  have hwalk := leafToDigitsWalk_digitsToLeaf a w
  cases hv : digitsToLeaf a w with
  | leaf0 => exact absurd hv hne
  | supernode m => simp [hv] at hns
  | copy m r p hp =>
    rw [hv, subskeletonIndex_copy] at hidx
    have hm : m = w.digits.length - 1 := by omega
    subst hm
    rw [hv, leafToDigitsWalk_copy] at hwalk
    have htail : p = w.digits.tail := by rw [← hwalk, List.tail_cons]
    subst htail
    have hmsd : msdDigit w.digits (w.digits.length - 1) = r.1 + 1 := by
      have hlen_tail : w.digits.tail.length = w.digits.length - 1 := List.length_tail
      rw [← hlen_tail]
      conv_lhs => arg 1; rw [← hwalk]
      exact msdDigit_cons_length (r.1 + 1) w.digits.tail
    exact ⟨r, hp, rfl, hmsd.symm⟩

private theorem card_nodesBelow_copy_eq (a : LinearRecSpec) (w : AZeckWord a)
    {r₀ : Fin (a.totalLambda - 1)}
    {hp_tail : IsPath (finiteTree a (w.digits.length - 1)) w.digits.tail}
    (hr₀_eq : r₀.1 + 1 = msdDigit w.digits (w.digits.length - 1)) :
    ((SkeletonNode.copy (w.digits.length - 1) r₀ w.digits.tail hp_tail).nodesBelow a).card =
      nodeCountFormula a w.digits + (w.digits.length + 1) := by
  classical
  set M := w.digits.length - 1
  have hlen : w.digits.length = M + 1 := (Nat.sub_add_cancel w.isAZeck.length_pos).symm
  set v : SkeletonNode a := .copy M r₀ w.digits.tail hp_tail
  have hsub_mem : ∀ u : SkeletonNode a, u ∈ v.nodesBelow a ↔
      u.subskeletonIndex ≤ M ∨ u = .supernode M ∨
      (∃ (r : Fin (a.totalLambda - 1)) (q : List ℕ) (hq : IsPath (finiteTree a M) q),
        r < r₀ ∧ u = .copy M r q hq) ∨
      (∃ (q : List ℕ) (hq : IsPath (finiteTree a M) q),
        compareList q w.digits.tail ≠ .gt ∧ u = .copy M r₀ q hq) := by
    intro u
    rw [mem_nodesBelow]
    constructor
    · intro hle
      have hidx := subskeletonIndex_le_of_le hle
      simp only [v, subskeletonIndex_copy] at hidx
      rcases lt_or_eq_of_le hidx with hlt | heq
      · exact Or.inl (Nat.lt_succ_iff.mp hlt)
      · right
        cases u with
        | leaf0 => simp only [subskeletonIndex_leaf0] at heq; omega
        | supernode m =>
          simp only [subskeletonIndex_supernode, Nat.succ.injEq] at heq
          subst heq; exact Or.inl rfl
        | copy m r q hq =>
          simp only [subskeletonIndex_copy, Nat.succ.injEq] at heq
          subst heq
          rcases lt_trichotomy r r₀ with hr_lt | rfl | hr_gt
          · exact Or.inr (Or.inl ⟨r, q, hq, hr_lt, rfl⟩)
          · refine Or.inr (Or.inr ⟨q, hq, ?_, rfl⟩)
            intro hgt
            have hlt : v < .copy M r q hq := by
              rw [lt_copy_iff_of_eq]; right; refine ⟨rfl, ?_⟩
              rw [← compareList_swap, hgt]; rfl
            exact not_le_of_gt hlt hle
          · exact absurd (lt_copy_iff_of_eq.mpr (Or.inl hr_gt)) (not_lt_of_ge hle)
    · rintro (hsub | rfl | ⟨r, q, hq, hr, rfl⟩ | ⟨q, hq, hcmp, rfl⟩)
      · exact (lt_of_subskeletonIndex_lt
          (by simp only [v, subskeletonIndex_copy]; exact Nat.lt_succ_of_le hsub)).le
      · exact (supernode_lt_copy M r₀ w.digits.tail hp_tail).le
      · exact (lt_copy_iff_of_eq.mpr (Or.inl hr)).le
      · by_contra hgt
        rcases lt_copy_iff_of_eq.mp (not_le.mp hgt) with hr_lt | ⟨_, hlt_cmp⟩
        · exact lt_irrefl r₀ hr_lt
        · rw [← compareList_swap] at hlt_cmp
          exact hcmp (by cases hc : compareList q w.digits.tail <;> simp_all)
  let A₁ := (v.nodesBelow a).filter (fun u ↦ u.subskeletonIndex ≤ M)
  let A₂ := (v.nodesBelow a).filter (fun u ↦ u = .supernode M)
  let A₃ := (v.nodesBelow a).filter (fun u ↦
    ∃ (r : Fin (a.totalLambda - 1)) (q : List ℕ) (hq : IsPath (finiteTree a M) q),
      r < r₀ ∧ u = .copy M r q hq)
  let A₄ := (v.nodesBelow a).filter (fun u ↦
    ∃ (q : List ℕ) (hq : IsPath (finiteTree a M) q),
      compareList q w.digits.tail ≠ .gt ∧ u = .copy M r₀ q hq)
  have hunion : v.nodesBelow a = A₁ ∪ A₂ ∪ A₃ ∪ A₄ := by
    ext u
    simp only [A₁, A₂, A₃, A₄, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hu
      rcases (hsub_mem u).mp hu with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inl (Or.inl ⟨hu, h1⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hu, h2⟩))
      · exact Or.inl (Or.inr ⟨hu, h3⟩)
      · exact Or.inr ⟨hu, h4⟩
    · rintro (((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
  have hdisj12 : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    have h1 := (Finset.mem_filter.mp hu1).2
    rw [(Finset.mem_filter.mp hu2).2, subskeletonIndex_supernode] at h1; omega
  have hdisj123 : Disjoint (A₁ ∪ A₂) A₃ := by
    rw [Finset.disjoint_left]; intro u hu12 hu3
    obtain ⟨r, q, hq, _, rfl⟩ := (Finset.mem_filter.mp hu3).2
    rcases Finset.mem_union.mp hu12 with hu1 | hu2
    · have h1 := (Finset.mem_filter.mp hu1).2
      rw [subskeletonIndex_copy] at h1; omega
    · cases (Finset.mem_filter.mp hu2).2
  have hdisj1234 : Disjoint (A₁ ∪ A₂ ∪ A₃) A₄ := by
    rw [Finset.disjoint_left]; intro u hu123 hu4
    obtain ⟨q, hq, _, rfl⟩ := (Finset.mem_filter.mp hu4).2
    rcases Finset.mem_union.mp hu123 with hu12 | hu3
    · rcases Finset.mem_union.mp hu12 with hu1 | hu2
      · have h1 := (Finset.mem_filter.mp hu1).2
        rw [subskeletonIndex_copy] at h1; omega
      · cases (Finset.mem_filter.mp hu2).2
    · obtain ⟨r, _, _, hr, heq⟩ := (Finset.mem_filter.mp hu3).2
      cases heq; exact lt_irrefl r₀ hr
  have hA₁_card : A₁.card = ∑ r ∈ Finset.Icc 0 M, a.seq r := by
    have hA₁_eq : A₁ = (prefixNodes a M).toFinset := by
      ext u; simp only [A₁, Finset.mem_filter, List.mem_toFinset, mem_prefixNodes_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hsub_mem u).mpr (Or.inl h), h⟩⟩
    rw [hA₁_eq, List.toFinset_card_of_nodup (nodup_prefixNodes a M), length_prefixNodes]
  have hA₂_card : A₂.card = 1 := by
    have hA₂_eq : A₂ = {.supernode M} := by
      ext u; simp only [A₂, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hsub_mem u).mpr (Or.inr (Or.inl h)), h⟩⟩
    rw [hA₂_eq, Finset.card_singleton]
  have hA₃_card : A₃.card = r₀.1 * (finiteTree a M).nodeCount := by
    let S := (Finset.Iio r₀) ×ˢ ((allPaths (finiteTree a M)).toFinset)
    have hcard : S.card = A₃.card := by
      refine Finset.card_bij (fun rq hrq ↦
        .copy M rq.1 rq.2 ((mem_allPaths_iff _ _).mp
          (List.mem_toFinset.mp (Finset.mem_product.mp hrq).2))) ?_ ?_ ?_
      · intro ⟨r, q⟩ hrq
        obtain ⟨hr, hq⟩ := Finset.mem_product.mp hrq
        have hq' : IsPath (finiteTree a M) q := (mem_allPaths_iff _ _).mp (List.mem_toFinset.mp hq)
        exact Finset.mem_filter.mpr ⟨(hsub_mem _).mpr
          (Or.inr (Or.inr (Or.inl ⟨r, q, hq', Finset.mem_Iio.mp hr, rfl⟩))),
          ⟨r, q, hq', Finset.mem_Iio.mp hr, rfl⟩⟩
      · intro ⟨r₁, q₁⟩ _ ⟨r₂, q₂⟩ _ heq
        simp only [copy.injEq, true_and] at heq; exact Prod.ext heq.1 heq.2
      · intro u hu
        obtain ⟨r, q, hq, hr, rfl⟩ := (Finset.mem_filter.mp hu).2
        exact ⟨(r, q), Finset.mem_product.mpr ⟨Finset.mem_Iio.mpr hr,
          List.mem_toFinset.mpr ((mem_allPaths_iff _ _).mpr hq)⟩, rfl⟩
    rw [← hcard, Finset.card_product, Fin.card_Iio,
      List.toFinset_card_of_nodup (nodup_allPaths (finiteTree a M)), length_allPaths]
  have hA₄_card : A₄.card = pathsLeCount (finiteTree a M) w.digits.tail := by
    let F := ((allPaths (finiteTree a M)).filter
      (fun q ↦ decide (compareList q w.digits.tail ≠ .gt))).toFinset
    have hcard : F.card = A₄.card := by
      refine Finset.card_bij (fun q hq ↦
        .copy M r₀ q ((mem_allPaths_iff _ _).mp
          (List.mem_filter.mp (List.mem_toFinset.mp hq)).1)) ?_ ?_ ?_
      · intro q hq
        have hmem := List.mem_filter.mp (List.mem_toFinset.mp hq)
        have hq' : IsPath (finiteTree a M) q := (mem_allPaths_iff _ _).mp hmem.1
        have hcmp : compareList q w.digits.tail ≠ .gt := by
          simpa only [decide_eq_true_eq, ne_eq] using hmem.2
        exact Finset.mem_filter.mpr ⟨(hsub_mem _).mpr
          (Or.inr (Or.inr (Or.inr ⟨q, hq', hcmp, rfl⟩))), ⟨q, hq', hcmp, rfl⟩⟩
      · intro q₁ _ q₂ _ heq
        simp only [copy.injEq, true_and] at heq; exact heq
      · intro u hu
        obtain ⟨q, hq, hcmp, rfl⟩ := (Finset.mem_filter.mp hu).2
        exact ⟨q, List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨(mem_allPaths_iff _ _).mpr hq, by simp only [decide_eq_true_eq, ne_eq]; exact hcmp⟩),
          rfl⟩
    rw [← hcard, List.toFinset_card_of_nodup ((nodup_allPaths (finiteTree a M)).filter _),
      pathsLeCount]
  have hdrop_eq : w.digits.drop (w.digits.length - M) = w.digits.tail := by
    rw [hlen, Nat.add_sub_cancel_left]
    cases h : w.digits with
    | nil => exact absurd h w.isAZeck.ne_nil
    | cons _ _ => rfl
  have hmsd_nz : msdDigit w.digits M ≠ 0 := by
    rw [show M = w.digits.length - 1 from rfl, msdDigit_length_sub_one w.isAZeck.length_pos]
    exact w.isAZeck.head_pos.ne'
  have hpairs_all :
      (successiveNonzeroPairs w.digits).filter (fun p ↦ p.1 < M) =
        successiveNonzeroPairs w.digits := by
    ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hp
    obtain ⟨_, _, hp2_nz, _⟩ := mem_successiveNonzeroPairs.mp hp
    have : p.2 < M + 1 := by
      by_contra hge; exact hp2_nz (msdDigit_of_length_le (by rw [hlen]; omega))
    omega
  have hpaths := pathsLeCount_finiteSpine a w.digits M le_rfl (by omega)
    (by rw [hdrop_eq, ← finiteTree_def]; exact hp_tail) hmsd_nz (fun _ _ _ ↦ by omega)
  rw [hdrop_eq, ← finiteTree_def, hpairs_all] at hpaths
  rw [hunion, Finset.card_union_of_disjoint hdisj1234, Finset.card_union_of_disjoint hdisj123,
    Finset.card_union_of_disjoint hdisj12, hA₁_card, hA₂_card, hA₃_card, hA₄_card, hpaths,
    nodeCountFormula_def]
  have hIcc : Finset.Icc 0 M = Finset.range (M + 1) := by
    ext i; simp only [Finset.mem_Icc, Nat.zero_le, true_and, Finset.mem_range]; omega
  rw [show w.digits.length - 1 = M from rfl, hIcc,
    filter_range_succ_of_ne_zero hmsd_nz, Finset.sum_insert (by simp)]
  have hr₀_sub : r₀.1 = msdDigit w.digits M - 1 := by dsimp only [M] at *; omega
  rw [hr₀_sub, hlen]
  omega

/-- Exact node count `((nthSkeletonLeaf a (N - 1)).nodesBelow a).card` for `N ≥ 2`. -/
theorem card_nodesBelow_nthSkeletonLeaf (a : LinearRecSpec) {N : ℕ} (hN : 2 ≤ N) :
    let w := aZeckRep a (N - 1)
    ((nthSkeletonLeaf a (N - 1)).nodesBelow a).card =
      nodeCountFormula a w.digits + (w.digits.length + 1) := by
  intro w
  obtain ⟨r₀, hp_tail, hv_eq, hr₀_eq⟩ := exists_copy_eq_digitsToLeaf a w
  rw [nthSkeletonLeaf_of_pos a (by omega), hv_eq]
  exact card_nodesBelow_copy_eq a w hr₀_eq

/-- Counterexample witnessing Fox's Section 5 `N^*` discrepancy (`TreeStuff.tex:1345–1356`) on
`a = LinearRecSpec.conolly` at `N = 3`. -/
theorem erratum_nodeCountFormula_counterexample :
    let a := LinearRecSpec.conolly
    ((nthSkeletonLeaf a (3 - 1)).nodesBelow a).card = 6 ∧
      nodeCountFormula a (aZeckRep a 3).digits = 4 ∧
      nodeCountFormula a (aZeckRep a (3 - 1)).digits = 3 ∧
      ((nthSkeletonLeaf a (3 - 1)).nodesBelow a).card ≠
        nodeCountFormula a (aZeckRep a 3).digits ∧
      ((nthSkeletonLeaf a (3 - 1)).nodesBelow a).card ≠
        nodeCountFormula a (aZeckRep a (3 - 1)).digits := by
  intro a
  have ha0 : a.seq (0 : ℕ) = 1 := by rw [Nat.cast_zero, a.seq_le_zero le_rfl]
  have htot : a.totalLambda = 2 := by decide
  have ha1 : a.seq (1 : ℕ) = 2 := by rw [Nat.cast_one, a.seq_one_eq_totalLambda, htot]
  have hw2 : (aZeckRep a (3 - 1)).digits = [1, 0] := by
    rw [show (3 - 1 : ℕ) = a.seq (1 : ℕ) by rw [ha1], digits_aZeckRep_seq]; rfl
  have hv11 : IsAZeckWord a [1, 1] := by decide
  let w3 : AZeckWord a := ⟨[1, 1], hv11⟩
  have hm10_0 : msdDigit [1, 0] 0 = 0 := by rw [msdDigit_of_lt (by simp)]; rfl
  have hm10_1 : msdDigit [1, 0] 1 = 1 := msdDigit_cons_length 1 [0]
  have hm11_0 : msdDigit [1, 1] 0 = 1 := by rw [msdDigit_of_lt (by simp)]; rfl
  have hm11_1 : msdDigit [1, 1] 1 = 1 := msdDigit_cons_length 1 [1]
  have hpairs10 : successiveNonzeroPairs [1, 0] = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨i, j⟩ hij; rw [mem_successiveNonzeroPairs] at hij
    have hj_lt : j < 2 := by
      by_contra hge; exact hij.2.2.1 (msdDigit_of_length_le (by simp; omega))
    have hi0 : i = 0 := by omega
    subst hi0; exact hij.2.1 hm10_0
  have hpairs11 : successiveNonzeroPairs [1, 1] = {(0, 1)} := by
    ext ⟨i, j⟩; rw [mem_successiveNonzeroPairs, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨hij, _, hj_nz, _⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hj_lt : j < 2 := by
        by_contra hge; exact hj_nz (msdDigit_of_length_le (by simp; omega))
      omega
    · rw [h.1, h.2]
      exact ⟨by omega, by rw [hm11_0]; exact Nat.one_ne_zero,
        by rw [hm11_1]; exact Nat.one_ne_zero, fun _ _ _ ↦ by omega⟩
  have hIcc_range : Finset.Icc 0 1 = Finset.range 2 := by decide
  have hfilt11_range :
      (Finset.range 2).filter (fun i ↦ msdDigit [1, 1] i ≠ 0) = {0, 1} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hi, _⟩ ↦ by omega, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨by omega, by rw [hm11_0]; exact Nat.one_ne_zero⟩
    · exact ⟨by omega, by rw [hm11_1]; exact Nat.one_ne_zero⟩
  have hfilt11_Icc : (Finset.Icc 0 1).filter (fun i ↦ msdDigit [1, 1] i ≠ 0) = {0, 1} := by
    rw [hIcc_range]; exact hfilt11_range
  have hfilt10_Icc : (Finset.Icc 0 1).filter (fun i ↦ msdDigit [1, 0] i ≠ 0) = {1} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    refine ⟨fun ⟨⟨_, hi1⟩, hnz⟩ ↦ ?_, fun hi ↦ ?_⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi1 with rfl | rfl
      · exact absurd hm10_0 hnz
      · rfl
    · rw [hi]; exact ⟨⟨by omega, by omega⟩, by rw [hm10_1]; exact Nat.one_ne_zero⟩
  have hrank3 : aZeckRank a w3 = 3 - 1 := by
    have hval := aZeckRank_add_one_eq_zeckValueFormula a w3
    rw [zeckValueFormula_def] at hval
    have hdig : w3.digits = [1, 1] := rfl
    have hlen2 : ([1, 1] : List ℕ).length = 2 := rfl
    rw [hdig, hlen2, show (2 : ℕ) - 1 = 1 from rfl, ha1, hfilt11_range,
      Finset.sum_pair (by omega), hm11_0, hm11_1, hpairs11, Finset.sum_singleton] at hval
    dsimp only at hval
    simp only [finiteSubtreeLeafCount_zero_right, Nat.sub_self, zero_mul, add_zero] at hval
    exact Nat.add_right_cancel hval
  have hw3 : (aZeckRep a 3).digits = [1, 1] :=
    congrArg AZeckWord.digits (aZeckRep_eq_iff.mpr hrank3)
  have hsum01 : ∑ r ∈ Finset.Icc (0 : ℕ) 1, a.seq (r : ℕ) = 3 := by
    rw [Finset.sum_Icc_succ_top (Nat.zero_le 1), Finset.Icc_self, Finset.sum_singleton, ha0, ha1]
  have hnf10 : nodeCountFormula a [1, 0] = 3 := by
    rw [nodeCountFormula_def]
    have hlen : ([1, 0] : List ℕ).length - 1 = 1 := rfl
    rw [hlen, hsum01, hfilt10_Icc, Finset.sum_singleton, hm10_1, hpairs10, Finset.sum_empty]
    simp only [Nat.sub_self, zero_mul, add_zero]
  have hnf11 : nodeCountFormula a [1, 1] = 4 := by
    rw [nodeCountFormula_def]
    have hlen : ([1, 1] : List ℕ).length - 1 = 1 := rfl
    rw [hlen, hsum01, hfilt11_Icc, Finset.sum_pair (by omega), hm11_0, hm11_1, hpairs11,
      Finset.sum_singleton]
    dsimp only
    rw [nodeCount_finiteSpine a (by omega : 0 ≤ 1), Finset.Icc_self, Finset.sum_singleton,
      Nat.sub_zero, finiteSubtreeLeafCount_zero_right]
    simp only [Nat.sub_self, zero_mul, add_zero]
  have hcard : ((nthSkeletonLeaf a (3 - 1)).nodesBelow a).card = 6 := by
    have hc := card_nodesBelow_nthSkeletonLeaf a (by omega : 2 ≤ 3)
    dsimp only at hc; rw [hw2, hnf10] at hc; exact hc
  rw [hw2, hw3, hnf10, hnf11, hcard]
  exact ⟨rfl, rfl, rfl, by decide, by decide⟩

private theorem add_one_le_seq_nat (a : LinearRecSpec) (n : ℕ) : n + 1 ≤ a.seq n := by
  induction n with
  | zero => rw [Nat.cast_zero, a.seq_le_zero le_rfl]
  | succ n ih =>
    have hlt := a.seq_strictMono_nat (Nat.lt_succ_self n)
    change a.seq (n : ℕ) < a.seq (n + 1 : ℕ) at hlt
    omega

private theorem exists_seq_interval (a : LinearRecSpec) {N : ℕ} (hN : 1 ≤ N) :
    ∃ t : ℕ, a.seq t ≤ N ∧ N < a.seq (t + 1 : ℕ) := by
  have hex : ∃ u : ℕ, N < a.seq u :=
    ⟨N, lt_of_lt_of_le (Nat.lt_succ_self N) (add_one_le_seq_nat a N)⟩
  set u := Nat.find hex
  have hu_lt : N < a.seq u := Nat.find_spec hex
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, Nat.cast_zero, a.seq_le_zero le_rfl] at hu_lt; omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hu0
  refine ⟨t, ?_, by simpa [ht] using hu_lt⟩
  exact le_of_not_gt (Nat.find_min hex (by omega : t < u))

/-- Exact count of supernodes preceding `nthSkeletonLeaf a (N - 1)` for `1 ≤ N`
(`TreeStuff.tex:1373`). -/
theorem card_supernodes_below_nthSkeletonLeaf (a : LinearRecSpec) {N : ℕ} (hN : 1 ≤ N) :
    ((nthSkeletonLeaf a (N - 1)).nodesBelow a |>.filter (·.isSupernode)).card =
      if ∃ i : ℕ, N = a.seq i then (aZeckRep a N).digits.length - 1
      else (aZeckRep a N).digits.length := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have hex : ∃ i : ℕ, (1 : ℕ) = a.seq i :=
      ⟨0, by rw [Nat.cast_zero, a.seq_le_zero le_rfl]⟩
    simp only [Nat.sub_self, nthSkeletonLeaf_zero, hex, ↓reduceIte, digits_aZeckRep_one,
      List.length_singleton]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu hs
    rw [mem_nodesBelow] at hu
    have h0 := le_antisymm hu (leaf0_le u)
    subst h0; simp at hs
  · have hlen_eq :
        (aZeckRep a (N - 1)).digits.length =
          if ∃ i : ℕ, N = a.seq i then (aZeckRep a N).digits.length - 1
          else (aZeckRep a N).digits.length := by
      split_ifs with hex
      · obtain ⟨i, hi⟩ := hex
        have hi0 : i ≠ 0 := by
          intro h0; rw [h0, Nat.cast_zero, a.seq_le_zero le_rfl] at hi; omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        rw [Nat.succ_eq_add_one] at hk
        subst hk
        have hlenN : (aZeckRep a N).digits.length = k + 2 := by
          rw [hi, digits_aZeckRep_seq]; simp
        have hlt : a.seq k < N := hi ▸ a.seq_strictMono_nat (Nat.lt_succ_self k)
        have h1 : 1 ≤ a.seq k := a.one_le_seq k
        have hlt1 : a.seq k ≤ N - 1 := by omega
        have hlt2 : N - 1 < a.seq (k + 1 : ℕ) := by rw [← hi]; omega
        have hlen_pred := length_aZeckRep_of_seq_le_lt a hlt1 hlt2
        omega
      · obtain ⟨t, ht1, ht2⟩ := exists_seq_interval a hN
        have hne : N ≠ a.seq t := fun heq ↦ hex ⟨t, heq⟩
        have hlen_pred := length_aZeckRep_of_seq_le_lt a (N := N - 1) (t := t)
          (by omega) (by omega)
        have hlen_N := length_aZeckRep_of_seq_le_lt a (N := N) (t := t) ht1 ht2
        omega
    rw [← hlen_eq]
    set w := aZeckRep a (N - 1)
    set K := w.digits.length
    have hK : 1 ≤ K := w.isAZeck.length_pos
    obtain ⟨r₀, hp_tail, hv_eq, _⟩ := exists_copy_eq_digitsToLeaf a w
    have hv_leaf : nthSkeletonLeaf a (N - 1) = .copy (K - 1) r₀ w.digits.tail hp_tail := by
      rw [nthSkeletonLeaf_of_pos a (by omega), hv_eq]
    set v : SkeletonNode a := .copy (K - 1) r₀ w.digits.tail hp_tail
    rw [hv_leaf]
    have hset :
        (v.nodesBelow a).filter (·.isSupernode) =
          (Finset.range K).image SkeletonNode.supernode := by
      ext u
      simp only [Finset.mem_filter, mem_nodesBelow, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hle, hs⟩
        have hidx := subskeletonIndex_le_of_le hle
        simp only [v, subskeletonIndex_copy] at hidx
        cases u with
        | leaf0 => simp at hs
        | supernode m => exact ⟨m, by simp at hidx; omega, rfl⟩
        | copy => simp at hs
      · rintro ⟨m, hm, rfl⟩
        refine ⟨?_, by simp⟩
        rcases lt_or_eq_of_le (Nat.le_pred_of_lt hm) with hlt | heq
        · exact (lt_of_subskeletonIndex_lt (by simp [v]; omega)).le
        · rw [heq]; exact (supernode_lt_copy (K - 1) r₀ w.digits.tail hp_tail).le
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_range]

/-- Exact integer relation between `firstLeafLabel a s N` (`n_N`) and the node count
`((nthSkeletonLeaf a (N - 1)).nodesBelow a).card` (`N^*`) for `1 ≤ N` (`TreeStuff.tex:1373`). -/
theorem firstLeafLabel_int_eq_card_nodesBelow (a : LinearRecSpec) (s : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (firstLeafLabel a s N : ℤ) =
      (((nthSkeletonLeaf a (N - 1)).nodesBelow a).card : ℤ) +
        ((s : ℤ) - 1) *
          ((if ∃ i : ℕ, N = a.seq i then (aZeckRep a N).digits.length - 1
            else (aZeckRep a N).digits.length : ℕ) : ℤ) := by
  have hcw_eq :
      (nthSkeletonLeaf a (N - 1)).cumWeight a s =
        ∑ x ∈ (nthSkeletonLeaf a (N - 1)).nodesBelow a, x.nodeWeight s := rfl
  rw [firstLeafLabel_eq_cumWeight_nthSkeletonLeaf a s hN, hcw_eq,
    ← card_supernodes_below_nthSkeletonLeaf a hN]
  set B := (nthSkeletonLeaf a (N - 1)).nodesBelow a
  set S := B.filter (·.isSupernode)
  set R := B.filter (¬ ·.isSupernode)
  have hsplit := Finset.sum_filter_add_sum_filter_not B (·.isSupernode) (SkeletonNode.nodeWeight s)
  have hcard := Finset.card_filter_add_card_filter_not (s := B) (·.isSupernode)
  have hS : ∑ x ∈ S, x.nodeWeight s = S.card * s := by
    have : ∑ x ∈ S, x.nodeWeight s = ∑ _ ∈ S, s := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_s := (Finset.mem_filter.mp hx).2
      cases x with
      | leaf0 => simp at hx_s
      | supernode => exact nodeWeight_supernode s _
      | copy => simp at hx_s
    rw [this]; simp
  have hR : ∑ x ∈ R, x.nodeWeight s = R.card := by
    have : ∑ x ∈ R, x.nodeWeight s = ∑ _ ∈ R, 1 := by
      refine Finset.sum_congr rfl fun x hx ↦
        nodeWeight_of_not_isSupernode s (Finset.mem_filter.mp hx).2
    rw [this]; simp
  change ∑ x ∈ S, x.nodeWeight s + ∑ x ∈ R, x.nodeWeight s = ∑ x ∈ B, x.nodeWeight s at hsplit
  change S.card + R.card = B.card at hcard
  have hR_int : (R.card : ℤ) = (B.card : ℤ) - (S.card : ℤ) := by omega
  have hsum_int : ((∑ x ∈ B, x.nodeWeight s : ℕ) : ℤ) = ((S.card * s + R.card : ℕ) : ℤ) := by
    exact_mod_cast (by rw [← hsplit, hS, hR] : ∑ x ∈ B, x.nodeWeight s = S.card * s + R.card)
  rw [hsum_int]; push_cast; rw [hR_int]; ring

/-- Fiber bounds (`TreeStuff.tex:1358 and 1370`): whenever `leafCount a s n = N` (`1 ≤ N, n`),
`firstLeafLabel a s N ≤ n ≤ firstLeafLabel a s N + (aZeckRep a N).digits.length + s`. -/
theorem firstLeafLabel_le_and_le_add (a : LinearRecSpec) (s : ℕ) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) (hln : leafCount a s n = N) :
    firstLeafLabel a s N ≤ n ∧
      n ≤ firstLeafLabel a s N + (aZeckRep a N).digits.length + s := by
  obtain ⟨hle, hlt⟩ := (mem_fiber_leafCount_iff a s hN).mp ⟨hn, hln⟩
  rw [seqFreq_leafCount_eq_nat a s hN] at hlt
  have htz_lt : trailingZeros (aZeckRep a N).digits < (aZeckRep a N).digits.length := by
    refine trailingZeros_lt_length ⟨(aZeckRep a N).digits[0]'(aZeckRep a N).isAZeck.length_pos,
      List.getElem_mem _, (aZeckRep a N).isAZeck.head_ne_zero⟩
  refine ⟨hle, ?_⟩
  split_ifs at hlt <;> omega

end ExactNodeCounts

/-! ### 2. Asymptotic Limit Theorem (`thm:asympt`) -/

section AsymptoticLimit

/-- Unified denominator sequence `a_i` (for `c ≥ k`) or `L(i + c, i)` (for `c < k`). -/
def asymDenom (a : LinearRecSpec) (c i : ℕ) : ℕ :=
  if a.order ≤ c then a.seq i else finiteSubtreeLeafCount a (i + c) i

/-- Definitional characterization of `asymDenom`. -/
theorem asymDenom_def (a : LinearRecSpec) (c i : ℕ) :
    asymDenom a c i =
      if a.order ≤ c then a.seq i else finiteSubtreeLeafCount a (i + c) i := by rfl

/-- Unified partial-sum numerator sequence `∑_{r ≤ i} a_r` (`c ≥ k`) or `∑_{r ≤ i} L(r + c, r)`
(`c < k`). -/
def asymNumer (a : LinearRecSpec) (c i : ℕ) : ℕ :=
  if a.order ≤ c then ∑ r ∈ Finset.Icc 0 i, a.seq r
  else ∑ r ∈ Finset.Icc 0 i, finiteSubtreeLeafCount a (r + c) r

/-- Definitional characterization of `asymNumer`. -/
theorem asymNumer_def (a : LinearRecSpec) (c i : ℕ) :
    asymNumer a c i =
      if a.order ≤ c then ∑ r ∈ Finset.Icc 0 i, a.seq r
      else ∑ r ∈ Finset.Icc 0 i, finiteSubtreeLeafCount a (r + c) r := by rfl

/-- Combinatorial leaf-count asymptotics:
`(finiteSubtreeLeafCount a (t + c) t : ℝ) / (specDomRoot a) ^ t → leafAsymCoeff a c`. -/
theorem finiteSubtreeLeafCount_asymptotics (a : LinearRecSpec) (c : ℕ) :
    Tendsto (fun t : ℕ ↦ (finiteSubtreeLeafCount a (t + c) t : ℝ) / (specDomRoot a) ^ t)
      atTop (nhds (leafAsymCoeff a c)) := by
  have hfn :
      (fun t : ℕ ↦ (finiteSubtreeLeafCount a (t + c) t : ℝ) / (specDomRoot a) ^ t) =
        fun t : ℕ ↦ (subtreeCountFormula a (t + c) t : ℝ) / (specDomRoot a) ^ t := by
    ext t; rw [finiteSubtreeLeafCount_eq_subtreeCountFormula a (Nat.le_add_right t c)]
  rw [hfn]
  exact subtreeCountFormula_asymptotics a c

private theorem one_le_asymDenom (a : LinearRecSpec) (c i : ℕ) : 1 ≤ asymDenom a c i := by
  rw [asymDenom_def]; split_ifs
  exacts [a.one_le_seq i, one_le_finiteSubtreeLeafCount a (i + c) i]

private theorem asymDenom_pos_real (a : LinearRecSpec) (c i : ℕ) :
    (0 : ℝ) < (asymDenom a c i : ℝ) := by exact_mod_cast one_le_asymDenom a c i

/-- For every fixed offset `c : ℕ`, `(asymNumer a c i : ℝ) / (asymDenom a c i : ℝ)` converges to
`κ / (κ - 1)` where `κ = specDomRoot a`. -/
theorem asymNumer_div_asymDenom_tendsto (a : LinearRecSpec) (c : ℕ) :
    Tendsto (fun i : ℕ ↦ (asymNumer a c i : ℝ) / (asymDenom a c i : ℝ))
      atTop (nhds (specDomRoot a / (specDomRoot a - 1))) := by
  set κ := specDomRoot a
  have hκ0 : κ ≠ 0 := (specDomRoot_pos a).ne'
  by_cases hc : a.order ≤ c
  · have hfn :
        (fun i : ℕ ↦ (asymNumer a c i : ℝ) / (asymDenom a c i : ℝ)) =
          fun i : ℕ ↦
            ((∑ r ∈ Finset.Icc 0 i, (a.seq r : ℝ)) / κ ^ i) /
              ((a.seq i : ℝ) / κ ^ i) := by
      ext i
      simp only [asymNumer_def, asymDenom_def, hc, ↓reduceIte, Nat.cast_sum]
      have hκi : κ ^ i ≠ 0 := pow_ne_zero i hκ0
      rw [div_div_div_cancel_right₀ hκi]
    rw [hfn]
    have hB : LinearRecurrence.dominantCoeff a.seqRat (specDomRoot a) ≠ 0 :=
      (dominantCoeff_seqRat_pos a).ne'
    have hlim := (seq_partialSum_asymptotics a).div (seq_binet_asymptotics a) hB
    rw [mul_div_cancel_left₀ _ hB] at hlim
    exact hlim.congr fun _ ↦ rfl
  · have hfn :
        (fun i : ℕ ↦ (asymNumer a c i : ℝ) / (asymDenom a c i : ℝ)) =
          fun i : ℕ ↦
            ((∑ r ∈ Finset.Icc 0 i, (subtreeCountFormula a (r + c) r : ℝ)) / κ ^ i) /
              ((subtreeCountFormula a (i + c) i : ℝ) / κ ^ i) := by
      ext i
      simp only [asymNumer_def, asymDenom_def, hc, ↓reduceIte, Nat.cast_sum]
      have hκi : κ ^ i ≠ 0 := pow_ne_zero i hκ0
      have hden_eq :
          finiteSubtreeLeafCount a (i + c) i = subtreeCountFormula a (i + c) i :=
        finiteSubtreeLeafCount_eq_subtreeCountFormula a (Nat.le_add_right i c)
      have hnum_eq :
          ∑ r ∈ Finset.Icc 0 i, (finiteSubtreeLeafCount a (r + c) r : ℝ) =
            ∑ r ∈ Finset.Icc 0 i, (subtreeCountFormula a (r + c) r : ℝ) :=
        Finset.sum_congr rfl fun r _ ↦ congrArg Nat.cast
          (finiteSubtreeLeafCount_eq_subtreeCountFormula a (Nat.le_add_right r c))
      rw [hden_eq, hnum_eq, div_div_div_cancel_right₀ hκi]
    rw [hfn]
    have hBc : leafAsymCoeff a c ≠ 0 := (leafAsymCoeff_pos a c).ne'
    have hlim :=
      (subtreeCountFormula_partialSum_asymptotics a c).div
        (subtreeCountFormula_asymptotics a c) hBc
    rw [mul_div_cancel_left₀ _ hBc] at hlim
    exact hlim.congr fun _ ↦ rfl

private theorem tendsto_length_aZeckRep_div (a : LinearRecSpec) :
    Tendsto (fun N : ℕ ↦ ((aZeckRep a N).digits.length : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  set κ := specDomRoot a
  have hκ1 : 1 < κ := one_lt_specDomRoot a
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ1
  have hinv_nonneg : 0 ≤ κ⁻¹ := inv_nonneg.mpr hκ_pos.le
  have hinv_lt : κ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hκ1
  have hpow_lim : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / κ ^ m) atTop (nhds 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hinv_nonneg hinv_lt
    have h0 := tendsto_pow_const_mul_const_pow_of_lt_one 0 hinv_nonneg hinv_lt
    have hsum := h1.add h0
    simp only [pow_one, pow_zero, one_mul, add_zero] at hsum
    refine hsum.congr fun m ↦ ?_
    rw [inv_pow, div_eq_mul_inv]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hpow_lim.eventually (gt_mem_nhds hε))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((M₀ + 1 : ℝ) / ε)
  refine ⟨max 1 N₁, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left 1 N₁).trans hN
  have hNN₁ : N₁ ≤ N := (le_max_right 1 N₁).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  set w := aZeckRep a N; set M := w.digits.length - 1
  have hlen : w.digits.length = M + 1 := (Nat.sub_add_cancel w.isAZeck.length_pos).symm
  have hseq_le : a.seq M ≤ N := by
    have hval := aZeckRep_eq_zeckValueFormula a hN1
    dsimp only at hval; change N = a.seq M + _ + _ at hval; omega
  have hpow_le : κ ^ M ≤ (N : ℝ) :=
    (specDomRoot_pow_le_seq a M).trans (by exact_mod_cast hseq_le)
  have hbound : ((w.digits.length : ℝ) / (N : ℝ)) < ε := by
    rw [hlen, Nat.cast_add, Nat.cast_one]
    by_cases hM : M < M₀
    · have h1 : ((M : ℝ) + 1) / (N : ℝ) ≤ ((M₀ : ℝ) + 1) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : M + 1 ≤ M₀ + 1)) hN_pos.le
      have h2 : ((M₀ : ℝ) + 1) / (N : ℝ) < ε := by
        rw [div_lt_iff₀ hN_pos]
        exact ((div_lt_iff₀ hε).mp (hN₁.trans_le (by exact_mod_cast hNN₁))).trans_eq
          (mul_comm (N : ℝ) ε)
      exact h1.trans_lt h2
    · exact (div_le_div_of_nonneg_left (by positivity) (pow_pos hκ_pos M) hpow_le).trans_lt
        (hM₀ M (le_of_not_gt hM))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; exact hbound

private theorem msdDigit_lt_totalLambda_of_valid (a : LinearRecSpec) (w : AZeckWord a) (i : ℕ) :
    msdDigit w.digits i < a.totalLambda := by
  by_cases hi : i < w.digits.length
  · rw [msdDigit_of_lt hi]; exact w.isAZeck.lt_totalLambda (List.getElem_mem _)
  · rw [msdDigit_of_length_le (le_of_not_gt hi)]
    exact lt_of_lt_of_le zero_lt_two a.two_le_totalLambda

private theorem prod_fst_injOn_successiveNonzeroPairs (d : List ℕ) :
    Set.InjOn Prod.fst (successiveNonzeroPairs d : Set (ℕ × ℕ)) := by
  rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ (rfl : i₁ = i₂)
  rw [Finset.mem_coe, mem_successiveNonzeroPairs] at h₁ h₂
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact absurd (h₂.2.2.2 j₁ h₁.1 hlt) h₁.2.2.1
  · rfl
  · exact absurd (h₁.2.2.2 j₂ h₂.1 hgt) h₂.2.2.1

private theorem card_filter_fst_lt_successiveNonzeroPairs (d : List ℕ) (I₀ : ℕ) :
    ((successiveNonzeroPairs d).filter (fun p ↦ p.1 < I₀)).card ≤ I₀ := by
  have himg :
      ((successiveNonzeroPairs d).filter (fun p ↦ p.1 < I₀)).image Prod.fst ⊆
        Finset.range I₀ := fun i hi ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hinj :
      Set.InjOn Prod.fst ↑((successiveNonzeroPairs d).filter (fun p ↦ p.1 < I₀)) :=
    (prod_fst_injOn_successiveNonzeroPairs d).mono
      (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card himg).trans_eq (Finset.card_range I₀)

private theorem exists_cutoff_nat {P : ℕ → ℕ → Prop}
    (h : ∀ c : ℕ, ∃ I, ∀ i ≥ I, P c i) (M : ℕ) :
    ∃ I₀ : ℕ, ∀ c ≤ M, ∀ i ≥ I₀, P c i := by
  choose f hf using h
  exact ⟨(Finset.Icc 0 M).sup f, fun c hc i hi ↦
    hf c i ((Finset.le_sup (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hc⟩)).trans hi)⟩

private noncomputable def asymErr (a : LinearRecSpec) (c i : ℕ) : ℝ :=
  (asymNumer a c i : ℝ) - (specDomRoot a / (specDomRoot a - 1)) * (asymDenom a c i : ℝ)

private theorem asymErr_def (a : LinearRecSpec) (c i : ℕ) :
    asymErr a c i = (asymNumer a c i : ℝ) -
      (specDomRoot a / (specDomRoot a - 1)) * (asymDenom a c i : ℝ) := by rfl

private theorem exists_uniform_asymErr_bound (a : LinearRecSpec) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (I₀ : ℕ) (K₀ : ℝ), 0 ≤ K₀ ∧
      ∀ c ≤ a.order, ∀ i : ℕ,
        |asymErr a c i| ≤ δ * (asymDenom a c i : ℝ) + if i < I₀ then K₀ else 0 := by
  set R : ℝ := specDomRoot a / (specDomRoot a - 1)
  have hcut : ∀ c : ℕ, ∃ I_c : ℕ, ∀ i ≥ I_c, |asymErr a c i| ≤ δ * (asymDenom a c i : ℝ) := by
    intro c
    obtain ⟨I_c, hI_c⟩ := Metric.tendsto_atTop.mp (asymNumer_div_asymDenom_tendsto a c) δ hδ
    refine ⟨I_c, fun i hi ↦ ?_⟩
    have hden_pos : (0 : ℝ) < (asymDenom a c i : ℝ) := asymDenom_pos_real a c i
    have hdist : |(asymNumer a c i : ℝ) / (asymDenom a c i : ℝ) - R| < δ := by
      simpa only [Real.dist_eq] using hI_c i hi
    have hnum_eq :
        asymErr a c i =
          ((asymNumer a c i : ℝ) / (asymDenom a c i : ℝ) - R) * (asymDenom a c i : ℝ) := by
      rw [asymErr_def, sub_mul, div_mul_cancel₀ _ hden_pos.ne']
    rw [hnum_eq, abs_mul, abs_of_pos hden_pos]
    exact mul_le_mul_of_nonneg_right hdist.le hden_pos.le
  obtain ⟨I₀, hI₀⟩ := exists_cutoff_nat hcut a.order
  let K₀ : ℝ := ∑ c' ∈ Finset.Icc 0 a.order, ∑ i' ∈ Finset.range I₀, |asymErr a c' i'|
  have hK₀ : 0 ≤ K₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨I₀, K₀, hK₀, fun c hc i ↦ ?_⟩
  by_cases hi : i < I₀
  · simp only [hi, ↓reduceIte]
    have h1 : |asymErr a c i| ≤ ∑ i' ∈ Finset.range I₀, |asymErr a c i'| :=
      Finset.single_le_sum (f := fun i' ↦ |asymErr a c i'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hi)
    have h2 : ∑ i' ∈ Finset.range I₀, |asymErr a c i'| ≤ K₀ :=
      Finset.single_le_sum (f := fun c' ↦ ∑ i' ∈ Finset.range I₀, |asymErr a c' i'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le c, hc⟩)
    exact le_add_of_nonneg_of_le (mul_nonneg hδ.le (Nat.cast_nonneg _)) (h1.trans h2)
  · simp only [hi, ↓reduceIte, add_zero]
    exact hI₀ c hc i (le_of_not_gt hi)

private theorem zeckValue_pred_eq_asymDenom (a : LinearRecSpec) {N : ℕ} (hN : 2 ≤ N) :
    let d := (aZeckRep a (N - 1)).digits
    let M := d.length - 1
    let Inz := (Finset.Icc 0 M).filter (fun i ↦ msdDigit d i ≠ 0)
    (N - 1 : ℕ) =
      asymDenom a a.order M +
        (∑ i ∈ Inz, (msdDigit d i - 1) * asymDenom a 0 i) +
        ∑ p ∈ successiveNonzeroPairs d, asymDenom a (min a.order (p.2 - p.1)) p.1 := by
  intro d M Inz
  dsimp only [d, M, Inz]
  have hN_val := aZeckRep_eq_zeckValueFormula a (by omega : 1 ≤ N - 1)
  dsimp only at hN_val
  conv_lhs => rw [hN_val]
  congr 1
  · congr 1
    · simp [asymDenom_def]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [asymDenom_def, not_le.mpr a.order_pos]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp12 : p.1 < p.2 := (mem_successiveNonzeroPairs.mp hp).1
    rw [asymDenom_def]
    split_ifs with hord
    · exact finiteSubtreeLeafCount_eq_seq_of_order_le a hp12.le (by omega)
    · rw [min_eq_right (by omega : p.2 - p.1 ≤ a.order), show p.1 + (p.2 - p.1) = p.2 by omega]

private theorem nodeCountFormula_eq_asymNumer (a : LinearRecSpec) (d : List ℕ) :
    let M := d.length - 1
    let Inz := (Finset.Icc 0 M).filter (fun i ↦ msdDigit d i ≠ 0)
    nodeCountFormula a d =
      asymNumer a a.order M +
        (∑ i ∈ Inz, (msdDigit d i - 1) * asymNumer a 0 i) +
        ∑ p ∈ successiveNonzeroPairs d, asymNumer a (min a.order (p.2 - p.1)) p.1 := by
  intro M Inz
  dsimp only [M, Inz]
  rw [nodeCountFormula_eq_subtreeLeafSums]
  congr 1
  · congr 1
    · simp [asymNumer_def]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [asymNumer_def]; simp only [not_le.mpr a.order_pos, ↓reduceIte, add_zero]
      exact sum_Icc_rev' i (fun r ↦ finiteSubtreeLeafCount a r r)
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp12 : p.1 < p.2 := (mem_successiveNonzeroPairs.mp hp).1
    rw [asymNumer_def]
    split_ifs with hord
    · have hord' : a.order ≤ p.2 - p.1 := by omega
      have hcong :
          ∑ r ∈ Finset.Icc 0 p.1, finiteSubtreeLeafCount a (p.2 - r) (p.1 - r) =
            ∑ r ∈ Finset.Icc 0 p.1, a.seq ((p.1 - r : ℕ) : ℤ) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr1 : r ≤ p.1 := (Finset.mem_Icc.mp hr).2
        exact finiteSubtreeLeafCount_eq_seq_of_order_le a (by omega)
          (by rw [show (p.2 - r) - (p.1 - r) = p.2 - p.1 by omega]; exact hord')
      rw [hcong]
      exact sum_Icc_rev' p.1 (fun r ↦ a.seq (r : ℤ))
    · rw [min_eq_right (by omega : p.2 - p.1 ≤ a.order)]
      have hcong :
          ∑ r ∈ Finset.Icc 0 p.1, finiteSubtreeLeafCount a (p.2 - r) (p.1 - r) =
            ∑ r ∈ Finset.Icc 0 p.1, finiteSubtreeLeafCount a ((p.1 - r) + (p.2 - p.1)) (p.1 - r) :=
        Finset.sum_congr rfl fun r hr ↦ by
          have hr1 : r ≤ p.1 := (Finset.mem_Icc.mp hr).2
          rw [show p.2 - r = (p.1 - r) + (p.2 - p.1) by omega]
      rw [hcong]
      exact sum_Icc_rev' p.1 (fun r ↦ finiteSubtreeLeafCount a (r + (p.2 - p.1)) r)

private theorem nodeCountFormula_error_bound (a : LinearRecSpec) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ N : ℕ, 2 ≤ N →
      let w := aZeckRep a (N - 1)
      |(nodeCountFormula a w.digits : ℝ) -
          (specDomRoot a / (specDomRoot a - 1)) * ((N - 1 : ℕ) : ℝ)| ≤
        δ * ((N - 1 : ℕ) : ℝ) + C₀ := by
  set R : ℝ := specDomRoot a / (specDomRoot a - 1)
  obtain ⟨I₀, K₀, hK₀_nonneg, herr_all⟩ := exists_uniform_asymErr_bound a hδ
  refine ⟨K₀ + (I₀ : ℝ) * (a.totalLambda : ℝ) * K₀ + (I₀ : ℝ) * K₀, by positivity, fun N hN ↦ ?_⟩
  set w := aZeckRep a (N - 1); set d := w.digits; set M := d.length - 1
  set Inz := (Finset.Icc 0 M).filter (fun i ↦ msdDigit d i ≠ 0)
  set P := successiveNonzeroPairs d
  have hN_asym := zeckValue_pred_eq_asymDenom a hN
  have hnode_asym := nodeCountFormula_eq_asymNumer a d
  dsimp only at hN_asym hnode_asym
  have hdiff :
      (nodeCountFormula a d : ℝ) - R * ((N - 1 : ℕ) : ℝ) =
        asymErr a a.order M +
          (∑ i ∈ Inz, ((msdDigit d i - 1 : ℕ) : ℝ) * asymErr a 0 i) +
          ∑ p ∈ P, asymErr a (min a.order (p.2 - p.1)) p.1 := by
    rw [hnode_asym, hN_asym]; push_cast
    simp only [asymErr_def, R, mul_add, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    have hmul_inz :
        ∑ i ∈ Inz, ((msdDigit d i - 1 : ℕ) : ℝ) * (R * (asymDenom a 0 i : ℝ)) =
          ∑ i ∈ Inz, R * (((msdDigit d i - 1 : ℕ) : ℝ) * (asymDenom a 0 i : ℝ)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul_inz]; ring
  have h1 : |asymErr a a.order M| ≤ δ * (asymDenom a a.order M : ℝ) + K₀ := by
    have htail : (if M < I₀ then K₀ else 0) ≤ K₀ := by
      split_ifs <;> [exact le_rfl; exact hK₀_nonneg]
    exact (herr_all a.order le_rfl M).trans (add_le_add le_rfl htail)
  have h2 :
      |∑ i ∈ Inz, ((msdDigit d i - 1 : ℕ) : ℝ) * asymErr a 0 i| ≤
        δ * (∑ i ∈ Inz, ((msdDigit d i - 1 : ℕ) : ℝ) * (asymDenom a 0 i : ℝ)) +
          (I₀ : ℝ) * (a.totalLambda : ℝ) * K₀ := by
    have habs :
        |∑ i ∈ Inz, ((msdDigit d i - 1 : ℕ) : ℝ) * asymErr a 0 i| ≤
          ∑ i ∈ Inz, ((msdDigit d i - 1 : ℕ) : ℝ) * |asymErr a 0 i| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)])
    have hsum_le :
        ∑ i ∈ Inz, ((msdDigit d i - 1 : ℕ) : ℝ) * |asymErr a 0 i| ≤
          ∑ i ∈ Inz, ((msdDigit d i - 1 : ℕ) : ℝ) *
            (δ * (asymDenom a 0 i : ℝ) + if i < I₀ then K₀ else 0) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (herr_all 0 (Nat.zero_le _) i) (Nat.cast_nonneg _)
    have hsplit :
        ∑ i ∈ Inz, ((msdDigit d i - 1 : ℕ) : ℝ) *
            (δ * (asymDenom a 0 i : ℝ) + if i < I₀ then K₀ else 0) =
          δ * (∑ i ∈ Inz, ((msdDigit d i - 1 : ℕ) : ℝ) * (asymDenom a 0 i : ℝ)) +
            ∑ i ∈ Inz, (if i < I₀ then ((msdDigit d i - 1 : ℕ) : ℝ) * K₀ else 0) := by
      simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have htail :
        ∑ i ∈ Inz, (if i < I₀ then ((msdDigit d i - 1 : ℕ) : ℝ) * K₀ else 0) ≤
          (I₀ : ℝ) * (a.totalLambda : ℝ) * K₀ := by
      rw [← Finset.sum_filter]
      have hle_tot : ∀ i ∈ Inz.filter (· < I₀),
          ((msdDigit d i - 1 : ℕ) : ℝ) * K₀ ≤ (a.totalLambda : ℝ) * K₀ := fun i _ ↦
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.sub_le _ 1).trans (msdDigit_lt_totalLambda_of_valid a w i).le)
          hK₀_nonneg
      have hcard_le : (Inz.filter (· < I₀)).card ≤ I₀ :=
        (Finset.card_le_card fun i hi ↦
          Finset.mem_range.mpr (Finset.mem_filter.mp hi).2).trans_eq (Finset.card_range I₀)
      refine (Finset.sum_le_sum hle_tot).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg _))
        hK₀_nonneg
    exact habs.trans ((hsum_le.trans_eq hsplit).trans (add_le_add le_rfl htail))
  have h3 :
      |∑ p ∈ P, asymErr a (min a.order (p.2 - p.1)) p.1| ≤
        δ * (∑ p ∈ P, (asymDenom a (min a.order (p.2 - p.1)) p.1 : ℝ)) + (I₀ : ℝ) * K₀ := by
    have hsum_le :
        ∑ p ∈ P, |asymErr a (min a.order (p.2 - p.1)) p.1| ≤
          ∑ p ∈ P, (δ * (asymDenom a (min a.order (p.2 - p.1)) p.1 : ℝ) +
            if p.1 < I₀ then K₀ else 0) :=
      Finset.sum_le_sum fun p _ ↦ herr_all (min a.order (p.2 - p.1)) (min_le_left _ _) p.1
    have hsplit :
        ∑ p ∈ P, (δ * (asymDenom a (min a.order (p.2 - p.1)) p.1 : ℝ) +
            if p.1 < I₀ then K₀ else 0) =
          δ * (∑ p ∈ P, (asymDenom a (min a.order (p.2 - p.1)) p.1 : ℝ)) +
            ∑ p ∈ P, (if p.1 < I₀ then K₀ else 0) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    have htail : ∑ p ∈ P, (if p.1 < I₀ then K₀ else 0) ≤ (I₀ : ℝ) * K₀ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_filter_fst_lt_successiveNonzeroPairs d I₀) hK₀_nonneg
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((hsum_le.trans_eq hsplit).trans (add_le_add le_rfl htail))
  have hsum_N :
      δ * ((N - 1 : ℕ) : ℝ) =
        δ * (asymDenom a a.order M : ℝ) +
          δ * (∑ i ∈ Inz, ((msdDigit d i - 1 : ℕ) : ℝ) * (asymDenom a 0 i : ℝ)) +
          δ * (∑ p ∈ P, (asymDenom a (min a.order (p.2 - p.1)) p.1 : ℝ)) := by
    rw [hN_asym]; push_cast; ring
  calc |(nodeCountFormula a d : ℝ) - R * ((N - 1 : ℕ) : ℝ)|
      ≤ |asymErr a a.order M| +
          |∑ i ∈ Inz, ((msdDigit d i - 1 : ℕ) : ℝ) * asymErr a 0 i| +
          |∑ p ∈ P, asymErr a (min a.order (p.2 - p.1)) p.1| := by
        rw [hdiff]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (δ * (asymDenom a a.order M : ℝ) + K₀) +
          (δ * (∑ i ∈ Inz, ((msdDigit d i - 1 : ℕ) : ℝ) * (asymDenom a 0 i : ℝ)) +
            (I₀ : ℝ) * (a.totalLambda : ℝ) * K₀) +
          (δ * (∑ p ∈ P, (asymDenom a (min a.order (p.2 - p.1)) p.1 : ℝ)) + (I₀ : ℝ) * K₀) :=
        add_le_add (add_le_add h1 h2) h3
    _ = δ * ((N - 1 : ℕ) : ℝ) + (K₀ + (I₀ : ℝ) * (a.totalLambda : ℝ) * K₀ + (I₀ : ℝ) * K₀) := by
        rw [hsum_N]; ring

/-- Node-count ratio limit (`TreeStuff.tex:1368`):
`(((nthSkeletonLeaf a (N - 1)).nodesBelow a).card : ℝ) / (N : ℝ) → κ / (κ - 1)`. -/
theorem card_nodesBelow_div_tendsto (a : LinearRecSpec) :
    Tendsto
      (fun N : ℕ ↦ (((nthSkeletonLeaf a (N - 1)).nodesBelow a).card : ℝ) / (N : ℝ))
      atTop (nhds (specDomRoot a / (specDomRoot a - 1))) := by
  set R : ℝ := specDomRoot a / (specDomRoot a - 1)
  have hlen_pred :
      Tendsto (fun N : ℕ ↦ (((aZeckRep a (N - 1)).digits.length : ℝ) + 1) / (N : ℝ))
        atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ ((aZeckRep a (N - 1)).digits.length : ℝ) / ((N - 1 : ℕ) : ℝ))
        atTop (nhds 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      simpa using tendsto_length_aZeckRep_div a
    have h2 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hle : ∀ᶠ N : ℕ in atTop,
        (((aZeckRep a (N - 1)).digits.length : ℝ) + 1) / (N : ℝ) ≤
          ((aZeckRep a (N - 1)).digits.length : ℝ) / ((N - 1 : ℕ) : ℝ) + (1 : ℝ) / (N : ℝ) := by
      refine eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩
      rw [add_div]
      exact add_le_add
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          (by exact_mod_cast (by omega : 0 < N - 1)) (by exact_mod_cast (by omega : N - 1 ≤ N)))
        le_rfl
    have hsum := h1.add h2; rw [add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ by positivity) hle
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C₀, hC₀_nonneg, hbound⟩ := nodeCountFormula_error_bound a (by positivity : 0 < ε / 3)
  have hC_lim : Tendsto (fun N : ℕ ↦ (C₀ + |R|) / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp (hC_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp (hlen_pred.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))
  refine ⟨max 2 (max N₁ N₂), fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left 2 _).trans hN
  have hNN₁ : N₁ ≤ N := ((le_max_left N₁ N₂).trans (le_max_right 2 _)).trans hN
  have hNN₂ : N₂ ≤ N := ((le_max_right N₁ N₂).trans (le_max_right 2 _)).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hcard := card_nodesBelow_nthSkeletonLeaf a hN2
  dsimp only at hcard
  set w := aZeckRep a (N - 1)
  have hN_eq : (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ N)).symm
  have hnum_eq :
      (((nthSkeletonLeaf a (N - 1)).nodesBelow a).card : ℝ) - R * (N : ℝ) =
        ((nodeCountFormula a w.digits : ℝ) - R * ((N - 1 : ℕ) : ℝ)) +
          (((w.digits.length : ℝ) + 1) - R) := by
    rw [hcard, hN_eq]; push_cast; ring
  have herr := hbound N hN2; dsimp only at herr
  have hnum_abs :
      |(((nthSkeletonLeaf a (N - 1)).nodesBelow a).card : ℝ) - R * (N : ℝ)| ≤
        (ε / 3) * (N : ℝ) + (C₀ + |R|) + ((w.digits.length : ℝ) + 1) := by
    rw [hnum_eq]
    have hsub : |((w.digits.length : ℝ) + 1) - R| ≤ |(w.digits.length : ℝ) + 1| + |R| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((w.digits.length : ℝ) + 1) (-R)
    have htri :=
      (abs_add_le ((nodeCountFormula a w.digits : ℝ) - R * ((N - 1 : ℕ) : ℝ))
        (((w.digits.length : ℝ) + 1) - R)).trans (add_le_add le_rfl hsub)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (w.digits.length : ℝ) + 1)] at htri
    have hεN : (ε / 3) * ((N - 1 : ℕ) : ℝ) ≤ (ε / 3) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le N 1) (by positivity)
    linarith
  have h1 : (C₀ + |R|) / (N : ℝ) < ε / 3 := by
    have hnn : 0 ≤ (C₀ + |R|) / (N : ℝ) := by positivity
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hN₁ N hNN₁
  have h2 : ((w.digits.length : ℝ) + 1) / (N : ℝ) < ε / 3 := by
    have hnn : 0 ≤ ((w.digits.length : ℝ) + 1) / (N : ℝ) := by positivity
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hN₂ N hNN₂
  rw [Real.dist_eq, show (((nthSkeletonLeaf a (N - 1)).nodesBelow a).card : ℝ) / (N : ℝ) - R =
      ((((nthSkeletonLeaf a (N - 1)).nodesBelow a).card : ℝ) - R * (N : ℝ)) / (N : ℝ) by
    field_simp [hN_pos.ne'], abs_div, abs_of_pos hN_pos]
  calc
    |(((nthSkeletonLeaf a (N - 1)).nodesBelow a).card : ℝ) - R * (N : ℝ)| / (N : ℝ)
        ≤ ((ε / 3) * (N : ℝ) + (C₀ + |R|) + ((w.digits.length : ℝ) + 1)) / (N : ℝ) :=
          div_le_div_of_nonneg_right hnum_abs hN_pos.le
    _ = ε / 3 + (C₀ + |R|) / (N : ℝ) + ((w.digits.length : ℝ) + 1) / (N : ℝ) := by
          field_simp [hN_pos.ne']
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- First-leaf-label ratio limit (`TreeStuff.tex:1375`):
`(firstLeafLabel a s N : ℝ) / (N : ℝ) → κ / (κ - 1)` where `κ = specDomRoot a`. -/
theorem firstLeafLabel_div_tendsto (a : LinearRecSpec) (s : ℕ) :
    Tendsto (fun N : ℕ ↦ (firstLeafLabel a s N : ℝ) / (N : ℝ))
      atTop (nhds (specDomRoot a / (specDomRoot a - 1))) := by
  have hdiff :
      Tendsto
        (fun N : ℕ ↦
          (firstLeafLabel a s N : ℝ) / (N : ℝ) -
            (((nthSkeletonLeaf a (N - 1)).nodesBelow a).card : ℝ) / (N : ℝ))
        atTop (nhds 0) := by
    have hbound :
        Tendsto (fun N : ℕ ↦ |(s : ℝ) - 1| * (((aZeckRep a N).digits.length : ℝ) / (N : ℝ)))
          atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_length_aZeckRep_div a).const_mul |(s : ℝ) - 1|
    have hneg :
        Tendsto (fun N : ℕ ↦ -(|(s : ℝ) - 1| * (((aZeckRep a N).digits.length : ℝ) / (N : ℝ))))
          atTop (nhds 0) := by
      simpa only [neg_zero] using hbound.neg
    have habs : ∀ᶠ N : ℕ in atTop,
        |(firstLeafLabel a s N : ℝ) / (N : ℝ) -
            (((nthSkeletonLeaf a (N - 1)).nodesBelow a).card : ℝ) / (N : ℝ)| ≤
          |(s : ℝ) - 1| * (((aZeckRep a N).digits.length : ℝ) / (N : ℝ)) := by
      refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hint := congrArg (Int.cast (R := ℝ)) (firstLeafLabel_int_eq_card_nodesBelow a s hN)
      push_cast at hint
      have heq :
          (firstLeafLabel a s N : ℝ) / (N : ℝ) -
              (((nthSkeletonLeaf a (N - 1)).nodesBelow a).card : ℝ) / (N : ℝ) =
            ((s : ℝ) - 1) *
              ((if ∃ i : ℕ, N = a.seq i then (((aZeckRep a N).digits.length - 1 : ℕ) : ℝ)
                else ((aZeckRep a N).digits.length : ℝ)) / (N : ℝ)) := by
        rw [← sub_div, hint]; field_simp [hN_pos.ne']; ring
      have hite_nn :
          0 ≤ if ∃ i : ℕ, N = a.seq i then (((aZeckRep a N).digits.length - 1 : ℕ) : ℝ)
            else ((aZeckRep a N).digits.length : ℝ) := by
        split_ifs <;> positivity
      rw [heq, abs_mul, abs_div, abs_of_pos hN_pos, abs_of_nonneg hite_nn]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hN_pos.le) (abs_nonneg _)
      split_ifs
      · exact_mod_cast Nat.sub_le _ _
      · exact le_rfl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hbound
      (habs.mono fun _ h ↦ (abs_le.mp h).1) (habs.mono fun _ h ↦ (abs_le.mp h).2)
  have hsum := (card_nodesBelow_div_tendsto a).add hdiff
  rw [add_zero] at hsum; exact hsum.congr fun N ↦ by ring

private theorem tendsto_leafCount_atTop (a : LinearRecSpec) (s : ℕ) :
    Tendsto (leafCount a s) atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦
    ⟨firstLeafLabel a s M, fun n hn ↦ (firstLeafLabel_le_iff a s M n).mp hn⟩

/-- Asymptotic limit of the leaf-counting sequence:
`(leafCount a s n : ℝ) / (n : ℝ) → 1 - 1 / specDomRoot a`. -/
theorem leafCount_div_tendsto (a : LinearRecSpec) (s : ℕ) :
    Tendsto (fun n : ℕ ↦ (leafCount a s n : ℝ) / (n : ℝ))
      atTop (nhds (1 - 1 / specDomRoot a)) := by
  set κ := specDomRoot a
  have hκ1 : 1 < κ := one_lt_specDomRoot a
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ1
  have hR_ne : κ / (κ - 1) ≠ 0 := by positivity
  have htop := tendsto_leafCount_atTop a s
  have hlow :
      Tendsto (fun n : ℕ ↦ (firstLeafLabel a s (leafCount a s n) : ℝ) / (leafCount a s n : ℝ))
        atTop (nhds (κ / (κ - 1))) :=
    (firstLeafLabel_div_tendsto a s).comp htop
  have herr1 :
      Tendsto
        (fun n : ℕ ↦ ((aZeckRep a (leafCount a s n)).digits.length : ℝ) / (leafCount a s n : ℝ))
        atTop (nhds 0) :=
    (tendsto_length_aZeckRep_div a).comp htop
  have herr2 : Tendsto (fun n : ℕ ↦ (s : ℝ) / (leafCount a s n : ℝ)) atTop (nhds 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp htop
  have hhigh :
      Tendsto
        (fun n : ℕ ↦
          (firstLeafLabel a s (leafCount a s n) : ℝ) / (leafCount a s n : ℝ) +
            ((aZeckRep a (leafCount a s n)).digits.length : ℝ) / (leafCount a s n : ℝ) +
            (s : ℝ) / (leafCount a s n : ℝ))
        atTop (nhds (κ / (κ - 1))) := by
    simpa only [add_zero] using (hlow.add herr1).add herr2
  have hratio :
      Tendsto (fun n : ℕ ↦ (n : ℝ) / (leafCount a s n : ℝ)) atTop (nhds (κ / (κ - 1))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hN : 1 ≤ leafCount a s n := (leafCount_isSlowSeq a s).one_le hn
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (firstLeafLabel_le_and_le_add a s hN hn rfl).1)
        (by exact_mod_cast (by omega : 0 ≤ leafCount a s n))
    · refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hN : 1 ≤ leafCount a s n := (leafCount_isSlowSeq a s).one_le hn
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (firstLeafLabel_le_and_le_add a s hN hn rfl).2)
        (by exact_mod_cast (by omega : 0 ≤ leafCount a s n))
  have hinv := hratio.inv₀ hR_ne
  have hlim_eq : (κ / (κ - 1))⁻¹ = 1 - 1 / κ := by
    field_simp [hκ_pos.ne', (sub_pos.mpr hκ1).ne']
  rw [hlim_eq] at hinv
  exact hinv.congr fun n ↦ by rw [inv_div]

/-- **Theorem  (Main Asymptotic Theorem):**
The characteristic polynomial `specCharPolyReal a` has a unique positive real root `κ`, which
satisfies `κ > 1` and is the unique simple dominant complex root of `specCharPolyReal a`, and for
every shift `s : ℕ`, `L_{T,s}(n) / n → 1 - 1 / κ` as `n → ∞`. -/
theorem main_asymptotics_theorem (a : LinearRecSpec) (s : ℕ) :
    ∃! κ : ℝ, 0 < κ ∧ (specCharPolyReal a).IsRoot κ ∧ 1 < κ ∧
      ((specCharPolyReal a).map (algebraMap ℝ ℂ)).IsUniqueSimpleDominantRoot (κ : ℂ) ∧
      Tendsto (fun n : ℕ ↦ (leafCount a s n : ℝ) / (n : ℝ)) atTop (nhds (1 - 1 / κ)) := by
  refine ⟨specDomRoot a, ⟨specDomRoot_pos a, isRoot_specDomRoot a, one_lt_specDomRoot a,
    isUniqueSimpleDominantRoot_specCharPolyReal a, leafCount_div_tendsto a s⟩, ?_⟩
  rintro κ' ⟨hpos, hroot, _⟩
  exact eq_specDomRoot_of_isRoot a hpos hroot

end AsymptoticLimit

end Papers.arxiv_2203_09340

end
