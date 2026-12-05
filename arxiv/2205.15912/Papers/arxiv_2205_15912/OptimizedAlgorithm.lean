module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Roychoudhury, Jatin Yadav,
   "Efficient Algorithms for Sorting in Trees", arXiv:2205.15912,
   https://arxiv.org/abs/2205.15912. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15912.PseudoCentroid
public import Papers.arxiv_2205_15912.Representation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 3 & 5 (Part 2): `GET-EDGES-OPTIMIZED` and Theorem 1 (`O(dn log n)`)

This module formalizes the optimized randomized tree-sorting algorithm of
*Efficient Algorithms for Sorting in Trees* (`arXiv:2205.15912`), unconditionally under standard
Lean axioms:

- **`getEdgesOptimizedProg`** and **Lemma (Section 5, L484–L491)** (`getEdgesOptimizedProg_spec`):
  replaces `GET-CENTROID` with `GET-PSEUDO-CENTROID` inside the separator divide-and-conquer
  framework (`SeparatorDNC.lean`), reducing the worst-case expected time and query complexity from
  `O(dn log n + n log² n)` to `O(dn log n)`.
- **`randSortTreeProg`** and **Theorem 1 (Section 3, L157–L159)**
  (`theorem_randomized_tree_sorting`): combines `GET-EDGES-OPTIMIZED` with `bucketAdj`,
  `constructRepresentation`, and `comparisonQueryRepaired` to build a valid `O(1)`-query
  comparison data structure `CompDataStructure α` in `O(dn log n)` worst-case expected query and
  time complexity.
-/

public section

namespace Papers.arxiv_2205_15912

open scoped ENNReal
open Cslib

/-! ## 1. Algorithm `GET-EDGES-OPTIMIZED` (Section 5, L484–L519) -/

section GetEdgesOptimized

/-- **Algorithm `GET-EDGES-OPTIMIZED` (Section 5, L493–L519)**: randomized tree edge-finding
algorithm using `GET-PSEUDO-CENTROID` as the `3/4`-balanced separator. -/
noncomputable def getEdgesOptimizedProg {α : Type} [DecidableEq α] (xs : List α) :
    RandProg α (List (α × α)) :=
  getEdgesWithSepProg getPseudoCentroidProg xs.length xs

/-- **Lemma (Section 5, L484–L491)**: `GET-EDGES-OPTIMIZED(H)` terminates with probability 1,
outputs the exact `|H| - 1` edges of `H`, and runs in worst-case expected time and query
complexity at most `455 * d * n * (1 + log n / log (4 / 3))` (`O(dn log n)`). -/
theorem getEdgesOptimizedProg_spec {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (hT : IsTreePoset α) {H : Finset α} (hSR : SingleRooted H)
    {xs : List α} (hnd : xs.Nodup) (hxs : xs.toFinset = H) :
    evalDist compOracleFn (getEdgesOptimizedProg xs) none = 0 ∧
    (∀ E q t, some (E, q, t) ∈ (evalDist compOracleFn (getEdgesOptimizedProg xs)).support →
      E.Nodup ∧ E.toFinset = treeEdges H ∧ E.length = H.card - 1) ∧
    expectedTime compOracleFn (getEdgesOptimizedProg xs) ≤
      ENNReal.ofReal (455 * (maxTreeDeg H : ℝ) * H.card *
        (1 + Real.log H.card / Real.log (4 / 3))) := by
  have hcorr := getEdgesWithSepProg_correct hT getPseudoCentroidProg
    (fun H' xs' hne' hSR' _ hnd' hxs' ↦ by
      obtain ⟨h0, hsup, _⟩ := getPseudoCentroidProg_spec hT hSR' hnd' hxs' hne'
      exact ⟨h0, hsup⟩)
    xs.length xs hnd (hxs.symm ▸ hSR) le_rfl
  set d := maxTreeDeg H
  have hd_pos : 1 ≤ d := hSR.maxTreeDeg_pos
  have hf_super : ∀ (u v : ℕ), 1 ≤ u → 1 ≤ v →
      (d : ℝ) * (u : ℝ) + (d : ℝ) * (v : ℝ) ≤ (d : ℝ) * ((u + v : ℕ) : ℝ) := by
    intro u v _ _
    push_cast
    linarith
  have htime := getEdgesWithSepProg_time_le hT getPseudoCentroidProg (d := d) (shrink := 3 / 4)
    (C := 455) (f := fun n ↦ (d : ℝ) * n)
    (by norm_num) (by norm_num) (by norm_num)
    (fun n ↦ by positivity)
    hf_super
    (fun H' xs' hne' hSR' hdeg' hge2' hnd' hxs' ↦ by
      obtain ⟨h0, hsup, hET⟩ := getPseudoCentroidProg_spec hT hSR' hnd' hxs' hne'
      refine ⟨h0, fun c q t hc ↦ ?_, ?_⟩
      · have hcPC := hsup c q t hc
        refine ⟨hcPC.1, ?_, fun x hxch ↦ ?_⟩
        · have hsdiff := Finset.card_sdiff_add_card_eq_card (subtree_subset (H := H') (t := c))
          have h1 : 4 * (H' \ subtree H' c).card ≤ 3 * H'.card := by
            have := hcPC.2.1; omega
          have h1r : (4 : ℝ) * ((H' \ subtree H' c).card : ℝ) ≤ 3 * (H'.card : ℝ) := by
            exact_mod_cast h1
          linarith
        · have hlt := hcPC.2.2 x hxch
          have hlr : (2 : ℝ) * ((subtree H' x).card : ℝ) ≤ (H'.card : ℝ) := by
            exact_mod_cast hlt.le
          have hHpos : (0 : ℝ) ≤ (H'.card : ℝ) := Nat.cast_nonneg _
          linarith
      · have hd'le : (maxTreeDeg H' : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdeg'
        have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        have hH'pos : (0 : ℝ) ≤ (H'.card : ℝ) := Nat.cast_nonneg _
        calc expectedTime compOracleFn (getPseudoCentroidProg xs' hne') +
              ENNReal.ofReal ((2 * (d : ℝ) + 5) * (H'.card : ℝ))
            ≤ ENNReal.ofReal (448 * (maxTreeDeg H' : ℝ) * H'.card) +
                ENNReal.ofReal ((2 * (d : ℝ) + 5) * (H'.card : ℝ)) := add_le_add hET le_rfl
          _ = ENNReal.ofReal (448 * (maxTreeDeg H' : ℝ) * H'.card +
                (2 * (d : ℝ) + 5) * (H'.card : ℝ)) :=
              (ENNReal.ofReal_add (by positivity) (by positivity)).symm
          _ ≤ ENNReal.ofReal (455 * ((d : ℝ) * H'.card)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              nlinarith)
    xs xs.length hnd (hxs.symm ▸ hSR) (hxs.symm ▸ le_rfl) le_rfl
  rw [hxs] at hcorr htime
  have h1div : (1 : ℝ) / (3 / 4 : ℝ) = 4 / 3 := by norm_num
  rw [h1div] at htime
  have hmul_assoc : 455 * ((d : ℝ) * (H.card : ℝ)) = 455 * (d : ℝ) * (H.card : ℝ) := by ring
  rw [hmul_assoc] at htime
  exact ⟨hcorr.1, hcorr.2, htime⟩

end GetEdgesOptimized

/-! ## 2. Full Randomized Tree Sorting and Theorem 1 (Section 3, L157–L159) -/

section MainRandomizedResults

/-- Full two-stage randomized tree sorting algorithm (Sections 2, 3, and 5): finds the `n - 1`
edges via `GET-EDGES-OPTIMIZED`, then runs `bucketAdj` + `constructRepresentation` (DFS) in
`O(n)` deterministic time to construct a valid `O(1)`-query `CompDataStructure α`. -/
noncomputable def randSortTreeProg {α : Type} [DecidableEq α] (xs : List α) :
    RandProg α (CompDataStructure α) :=
  (getEdgesOptimizedProg xs).bind fun edges ↦
    (RandProg.ofFreeM (getRootProg xs)).bind fun oroot ↦
      Option.elim oroot (.pure ⟨fun _ _ ↦ .incomp⟩) fun r ↦
        let adjTM := bucketAdj edges
        let repTM := constructRepresentation xs.toFinset r adjTM.ret
        (RandProg.ofFreeM (TimedCompQuery.ticks (adjTM.time + repTM.time))).bind fun _ ↦
          .pure (comparisonQueryRepaired repTM.ret.1 repTM.ret.2)

/-- **Theorem 1 (Section 3, L157–L159)**: There is a randomized Las Vegas algorithm
(`randSortTreeProg`) which sorts any single-rooted finite tree poset `T` of `n` elements and
maximum degree `d`—terminating with probability 1 and always producing a valid `O(1)`-query
comparison data structure `CompDataStructure α`—in worst-case expected query and time complexity
at most `460 * d * n * (1 + log n / log (4 / 3))` (`O(dn log n)`). -/
theorem theorem_randomized_tree_sorting {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (hT : IsTreePoset α) {T : Finset α} (hSR : SingleRooted T)
    {xs : List α} (hnd : xs.Nodup) (hxs : xs.toFinset = T) :
    evalDist compOracleFn (randSortTreeProg xs) none = 0 ∧
    (∀ ds q t, some (ds, q, t) ∈ (evalDist compOracleFn (randSortTreeProg xs)).support →
      ds.ValidOn T) ∧
    expectedQueries compOracleFn (randSortTreeProg xs) ≤
      ENNReal.ofReal (460 * (maxTreeDeg T : ℝ) * T.card *
        (1 + Real.log T.card / Real.log (4 / 3))) ∧
    expectedTime compOracleFn (randSortTreeProg xs) ≤
      ENNReal.ofReal (460 * (maxTreeDeg T : ℝ) * T.card *
        (1 + Real.log T.card / Real.log (4 / 3))) := by
  have hlen : xs.length = T.card := (List.toFinset_card_of_nodup hnd).symm.trans (by rw [hxs])
  have hTpos : 1 ≤ T.card := Finset.card_pos.mpr hSR.nonempty
  have hdpos : 1 ≤ maxTreeDeg T := hSR.maxTreeDeg_pos
  have hne : xs ≠ [] := by
    intro hnil
    simp [hnil] at hlen
    omega
  obtain ⟨hEdNone, hEdSup, hEdTime⟩ := getEdgesOptimizedProg_spec hT hSR hnd hxs
  obtain ⟨r, hrEq, _, hrMax⟩ := eval_getRootProg_spec hne
  have hrMaxT : IsMaximalIn T r := hxs ▸ hrMax
  have hNone : evalDist compOracleFn (randSortTreeProg xs) none = 0 := by
    refine evalDist_bind_none_eq_zero _ _ _ hEdNone fun edges _ _ _ ↦ ?_
    refine evalDist_bind_none_eq_zero _ _ _ (evalDist_ofFreeM_none_eq_zero _ _) fun oroot _ _ _ ↦ ?_
    cases oroot with
    | none => exact evalDist_pure_none_eq_zero _ _
    | some r' =>
      refine evalDist_bind_none_eq_zero _ _ _ (evalDist_ofFreeM_none_eq_zero _ _) fun _ _ _ _ ↦ ?_
      exact evalDist_pure_none_eq_zero _ _
  have hValid : ∀ ds q t, some (ds, q, t) ∈ (evalDist compOracleFn (randSortTreeProg xs)).support →
      ds.ValidOn T := by
    intro ds q t hsup
    obtain ⟨edges, _, _, _, _, hEsup, h1, _, _⟩ := mem_support_evalDist_bind _ _ _ hsup
    obtain ⟨hEdNd, hEdSet, _⟩ := hEdSup _ _ _ hEsup
    obtain ⟨oroot, _, _, _, _, hRsup, h2, _, _⟩ := mem_support_evalDist_bind _ _ _ h1
    obtain ⟨hReq, _, _⟩ := mem_support_evalDist_ofFreeM _ _ hRsup
    rw [hrEq] at hReq
    subst hReq
    simp only [Option.elim_some] at h2
    obtain ⟨_, _, _, _, _, _, h3, _, _⟩ := mem_support_evalDist_bind _ _ _ h2
    rw [evalDist_pure, PMF.mem_support_pure_iff] at h3
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    rcases h3 with ⟨rfl, _, _⟩
    have hAdjValid : IsChildrenAdj T (bucketAdj edges).ret :=
      isChildrenAdj_bucketAdj hEdNd fun e ↦ by rw [← List.mem_toFinset, hEdSet]
    rw [hxs]
    exact comparisonQueryRepaired_valid hT hrMaxT hSR hAdjValid
  have hTime : expectedTime compOracleFn (randSortTreeProg xs) ≤
      ENNReal.ofReal (460 * (maxTreeDeg T : ℝ) * T.card *
        (1 + Real.log T.card / Real.log (4 / 3))) := by
    have hstage2 : ∀ edges q t,
        some (edges, q, t) ∈ (evalDist compOracleFn (getEdgesOptimizedProg xs)).support →
        expectedTime compOracleFn
          ((RandProg.ofFreeM (getRootProg xs)).bind fun oroot ↦
            Option.elim oroot (.pure ⟨fun _ _ ↦ .incomp⟩) fun r' ↦
              let adjTM := bucketAdj edges
              let repTM := constructRepresentation xs.toFinset r' adjTM.ret
              (RandProg.ofFreeM (TimedCompQuery.ticks (adjTM.time + repTM.time))).bind fun _ ↦
                .pure (comparisonQueryRepaired repTM.ret.1 repTM.ret.2)) ≤
          ENNReal.ofReal (5 * (T.card : ℝ)) := by
      intro edges q t hEsup
      obtain ⟨hEdNd, hEdSet, hEdLen⟩ := hEdSup _ _ _ hEsup
      have hAdjValid : IsChildrenAdj T (bucketAdj edges).ret :=
        isChildrenAdj_bucketAdj hEdNd fun e ↦ by rw [← List.mem_toFinset, hEdSet]
      have hrootCost : expectedTime compOracleFn (.ofFreeM (getRootProg xs)) ≤ (T.card : ℝ≥0∞) := by
        rw [expectedTime_ofFreeM]
        have h1 := timedTimeCost_getRootProg_le compOracleFn xs
        rw [hlen] at h1
        exact_mod_cast h1
      have hbound := expectedTime_bind_le compOracleFn (.ofFreeM (getRootProg xs))
        (fun oroot ↦ Option.elim oroot (.pure ⟨fun _ _ ↦ .incomp⟩) fun r' ↦
          let adjTM := bucketAdj edges
          let repTM := constructRepresentation xs.toFinset r' adjTM.ret
          (RandProg.ofFreeM (TimedCompQuery.ticks (adjTM.time + repTM.time))).bind fun _ ↦
            .pure (comparisonQueryRepaired repTM.ret.1 repTM.ret.2))
        (B₁ := (T.card : ℝ≥0∞)) (B₂ := ((4 * T.card : ℕ) : ℝ≥0∞))
        (evalDist_ofFreeM_none_eq_zero _ _) hrootCost fun oroot _ _ hRsup ↦ by
          obtain ⟨hReq, _, _⟩ := mem_support_evalDist_ofFreeM _ _ hRsup
          rw [hrEq] at hReq
          subst hReq
          simp only [Option.elim_some]
          have hRepTime : (constructRepresentation xs.toFinset r (bucketAdj edges).ret).time ≤
              3 * T.card := by
            rw [hxs]
            exact (constructRepresentation_spec hT hrMaxT hSR hAdjValid).1
          have hAdjTime : (bucketAdj edges).time ≤ T.card := by
            rw [bucketAdj_time]; omega
          have hticks := expectedTime_bind_le compOracleFn
            (.ofFreeM (TimedCompQuery.ticks (α := α)
              ((bucketAdj edges).time +
                (constructRepresentation xs.toFinset r (bucketAdj edges).ret).time)))
            (fun _ ↦ .pure (comparisonQueryRepaired
              (constructRepresentation xs.toFinset r (bucketAdj edges).ret).ret.1
              (constructRepresentation xs.toFinset r (bucketAdj edges).ret).ret.2))
            (B₁ := ((4 * T.card : ℕ) : ℝ≥0∞)) (B₂ := 0)
            (evalDist_ofFreeM_none_eq_zero _ _)
            (by
              rw [expectedTime_ofFreeM, timedTimeCost_ticks]
              exact_mod_cast (show (bucketAdj edges).time +
                (constructRepresentation xs.toFinset r (bucketAdj edges).ret).time ≤ 4 * T.card by
                  omega))
            (fun _ _ _ _ ↦ by simp)
          simpa using hticks
      refine hbound.trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast; linarith
    have htotal := expectedTime_bind_le compOracleFn (getEdgesOptimizedProg xs) _ hEdNone hEdTime
      hstage2
    refine htotal.trans ?_
    have hlog_nonneg : 0 ≤ Real.log (T.card : ℝ) / Real.log (4 / 3) := by
      have h1 : 0 ≤ Real.log (T.card : ℝ) := Real.log_nonneg (by exact_mod_cast hTpos)
      have h2 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
      positivity
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd_r : (1 : ℝ) ≤ (maxTreeDeg T : ℝ) := by exact_mod_cast hdpos
    have hT_r : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hTpos
    have hdn : (T.card : ℝ) ≤ (maxTreeDeg T : ℝ) * (T.card : ℝ) := by nlinarith
    have h1 : (T.card : ℝ) ≤
        (maxTreeDeg T : ℝ) * (T.card : ℝ) * (1 + Real.log (T.card : ℝ) / Real.log (4 / 3)) := by
      nlinarith
    linarith
  exact ⟨hNone, hValid, (expectedQueries_le_expectedTime compOracleFn _).trans hTime, hTime⟩

end MainRandomizedResults

end Papers.arxiv_2205_15912
