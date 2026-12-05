module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Y. Chen, "An Improved A* Search
   Algorithm for Road Networks Using New Heuristic Estimation", arXiv:2208.00312,
   https://arxiv.org/abs/2208.00312. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00312.Counterexamples

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/-!
# Exact Straight-Line Euclidean Disproof and Joint Non-Vacuity Witness

Strengthens the Algorithm 2 + Algorithm 3 optimality disproof of `arXiv:2208.00312`
(`main.tex:201-232, 255-288, 290`) to a 7-vertex connected undirected *exact straight-line*
Euclidean graph in `EuclideanSpace ℝ (Fin 2)` (every edge weight equals the exact Euclidean
distance between its endpoints), and provides a non-collinear 2D Euclidean road-network witness
jointly inhabiting all hypotheses of the positive theorems.

## Main definitions

* `exactEuclidGraph`, `exactEuclidPos`: 7-vertex exact straight-line Euclidean network.

## Main results

* `astar_twoStepLookAhead_suboptimal_exact_euclidean`: every valid terminal execution of
  Algorithm 2 with Algorithm 3 (`twoStepLookAhead`) on `exactEuclidGraph` terminates at target `6`
  with cost `524 > 504 = optDist 0 6`.
* `nonvacuity_euclidean_road_network`: non-degenerate 4-vertex non-collinear 2D Euclidean road
  network jointly inhabiting all standing hypotheses of the positive theorems.
-/

open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2208_00312

/-! ### Disproof 5: Algorithm 2 + Algorithm 3 Fails on an Exact Straight-Line Euclidean Graph -/

/-- 7-vertex connected undirected *exact straight-line Euclidean* graph (`0=s, 1=a, 2=b, 3=u,
4=r, 5=w, 6=t`) with 2D coordinates `(0,0), (1,0), (2,0), (-10,0), (99,0), (-200,0), (100,0)`
and every edge weight equal to the exact Euclidean distance between its endpoints. -/
@[expose]
def exactEuclidGraph : WeightedDigraph (Fin 7) where
  weight u v :=
    match u.val, v.val with
    | 0, 1 | 1, 0 => some 1
    | 1, 2 | 2, 1 => some 1
    | 0, 3 | 3, 0 => some 10
    | 3, 2 | 2, 3 => some 12
    | 1, 4 | 4, 1 => some 98
    | 2, 5 | 5, 2 => some 202
    | 5, 6 | 6, 5 => some 300
    | _, _ => none

/-- Exact 2D Euclidean coordinates for `exactEuclidGraph`. -/
@[expose]
def exactEuclidPos : Fin 7 → EuclideanSpace ℝ (Fin 2) := fun i =>
  euclid2
    (if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 2
      else if i.val = 3 then -10 else if i.val = 4 then 99
      else if i.val = 5 then -200 else 100)
    0

private theorem fin7_cases {P : Fin 7 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (i : Fin 7) :
    P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

private theorem exactEuclid_dist_vals :
    WeightedDigraph.euclideanHeuristic exactEuclidPos 6 0 = 100 ∧
    WeightedDigraph.euclideanHeuristic exactEuclidPos 6 1 = 99 ∧
    WeightedDigraph.euclideanHeuristic exactEuclidPos 6 2 = 98 ∧
    WeightedDigraph.euclideanHeuristic exactEuclidPos 6 3 = 110 ∧
    WeightedDigraph.euclideanHeuristic exactEuclidPos 6 4 = 1 ∧
    WeightedDigraph.euclideanHeuristic exactEuclidPos 6 5 = 300 ∧
    WeightedDigraph.euclideanHeuristic exactEuclidPos 6 6 = 0 := by
  refine ⟨WeightedDigraph.euclideanHeuristic_eq_of_dist_eq _ (d := 100) ?_,
    WeightedDigraph.euclideanHeuristic_eq_of_dist_eq _ (d := 99) ?_,
    WeightedDigraph.euclideanHeuristic_eq_of_dist_eq _ (d := 98) ?_,
    WeightedDigraph.euclideanHeuristic_eq_of_dist_eq _ (d := 110) ?_,
    WeightedDigraph.euclideanHeuristic_eq_of_dist_eq _ (d := 1) ?_,
    WeightedDigraph.euclideanHeuristic_eq_of_dist_eq _ (d := 300) ?_,
    WeightedDigraph.euclideanHeuristic_self _ 6⟩ <;>
    (dsimp only [exactEuclidPos]; rw [dist_euclid2_zero]; norm_num)

private theorem exactEuclid_standing :
    exactEuclidGraph.IsUndirected ∧
    exactEuclidGraph.IsExactMetric exactEuclidPos ∧
    (∀ u v c, exactEuclidGraph.weight u v = some c → 0 < c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v; fin_cases u <;> fin_cases v <;> rfl
  · intro u v c hw
    fin_cases u <;> fin_cases v <;> cases hw <;>
      (dsimp only [exactEuclidPos]; rw [dist_euclid2_zero]; norm_num)
  · intro u v c hw
    fin_cases u <;> fin_cases v <;> cases hw <;> norm_num

private theorem exactEuclid_optDist : exactEuclidGraph.optDist 0 6 = 504 := by
  let G := exactEuclidGraph
  apply le_antisymm
  · let e01 : (⟨0⟩ : G.Vertex) ⟶ ⟨1⟩ := ⟨1, rfl⟩
    let e12 : (⟨1⟩ : G.Vertex) ⟶ ⟨2⟩ := ⟨1, rfl⟩
    let e25 : (⟨2⟩ : G.Vertex) ⟶ ⟨5⟩ := ⟨202, rfl⟩
    let e56 : (⟨5⟩ : G.Vertex) ⟶ ⟨6⟩ := ⟨300, rfl⟩
    have hle := G.optDist_le_pathCost (((e01.toPath.cons e12).cons e25).cons e56)
    simp only [G.pathCost_cons_coe, G.pathCost_toPath, e01, e12, e25, e56] at hle
    exact hle.trans_eq (by norm_num)
  · let φ : Fin 7 → ℝ≥0∞ := fun i =>
      if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 2
      else if i.val = 3 then 10 else if i.val = 4 then 99
      else if i.val = 5 then 204 else 504
    have hpot : ∀ (u v : Fin 7) (c : ℝ≥0), G.weight u v = some c → φ v ≤ φ u + (c : ℝ≥0∞) := by
      intro u v c hw
      fin_cases u <;> fin_cases v <;> cases hw <;> (dsimp only [φ]; norm_num)
    have hpath : ∀ {v : G.Vertex} (p : Quiver.Path (⟨0⟩ : G.Vertex) v), φ v.val ≤ G.pathCost p := by
      intro v p
      induction p with
      | nil => simp [φ]
      | @cons x y p' e ih =>
        rw [G.pathCost_cons]
        exact (hpot x.val y.val e.1 e.2).trans (add_le_add_left ih _)
    exact G.le_optDist fun p => hpath p

private theorem exactEuclid_h2_vals :
    let h₀ := WeightedDigraph.euclideanHeuristic exactEuclidPos 6
    twoStepLookAhead exactEuclidGraph h₀ ∅ 6 0 = 100 ∧
    twoStepLookAhead exactEuclidGraph h₀ ({0} : Set (Fin 7)) 6 1 = 123 ∧
    twoStepLookAhead exactEuclidGraph h₀ ({0} : Set (Fin 7)) 6 3 = 112 ∧
    twoStepLookAhead exactEuclidGraph h₀ ({0, 3} : Set (Fin 7)) 6 2 = 100 ∧
    twoStepLookAhead exactEuclidGraph h₀ ({0, 3, 2} : Set (Fin 7)) 6 5 = 300 ∧
    twoStepLookAhead exactEuclidGraph h₀ ({0, 3, 2, 1} : Set (Fin 7)) 6 4 = ⊤ ∧
    twoStepLookAhead exactEuclidGraph h₀ ({0, 3, 2, 1, 5} : Set (Fin 7)) 6 6 = 0 := by
  intro h₀
  have hvals :
      h₀ 0 = 100 ∧ h₀ 1 = 99 ∧ h₀ 2 = 98 ∧ h₀ 3 = 110 ∧ h₀ 4 = 1 ∧ h₀ 5 = 300 ∧ h₀ 6 = 0 :=
    exactEuclid_dist_vals
  rcases hvals with ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, twoStepLookAhead_self _ _ _ _⟩
  · -- `h₂(∅, 0) = 100`
    apply le_antisymm
    · have hle := twoStepLookAhead_le_two_step exactEuclidGraph h₀ (X := ∅) (t := 6)
        (n := 0) (n₁ := 1) (n₂ := 2) (by decide) (by decide) (by decide) (Set.notMem_empty _)
        (rfl : exactEuclidGraph.weight 0 1 = some 1) (by decide) (by decide)
        (Set.notMem_empty _) (rfl : exactEuclidGraph.weight 1 2 = some 1)
      rw [hd2] at hle
      exact hle.trans (by norm_num)
    · rw [twoStepLookAhead_eq_lookAhead_two _ 6 hd6]
      simpa [h₀, hd0] using euclidean_le_lookAhead exactEuclid_standing.2.1.isMetricLowerBound
        ∅ 2 6 0
  · -- `h₂({0}, 1) = 123`
    apply le_antisymm
    · have hle := twoStepLookAhead_le_two_step exactEuclidGraph h₀
        (X := ({0} : Set (Fin 7))) (t := 6) (n := 1) (n₁ := 2) (n₂ := 3)
        (by decide) (by decide) (by decide) (by simp)
        (rfl : exactEuclidGraph.weight 1 2 = some 1) (by decide) (by decide) (by simp)
        (rfl : exactEuclidGraph.weight 2 3 = some 12)
      rw [hd3] at hle
      exact hle.trans (by norm_num)
    · refine le_twoStepLookAhead exactEuclidGraph h₀ (by decide)
        (fun _ _ hw => by cases hw) ?_
      intro n₁ _ _ hX₁ c₁ hw₁ n₂ hn₂1 _ _ c₂ hw₂
      fin_cases n₁ <;> cases hw₁
      · exact (hX₁ rfl).elim
      · fin_cases n₂ <;> cases hw₂
        · exact (hn₂1 rfl).elim
        · change (123 : ℝ≥0∞) ≤ (1 : ℝ≥0∞) + 12 + h₀ 3; rw [hd3]; norm_num
        · change (123 : ℝ≥0∞) ≤ (1 : ℝ≥0∞) + 202 + h₀ 5; rw [hd5]; norm_num
      · fin_cases n₂ <;> cases hw₂
        exact (hn₂1 rfl).elim
  · -- `h₂({0}, 3) = 112`
    apply le_antisymm
    · have hle := twoStepLookAhead_le_two_step exactEuclidGraph h₀
        (X := ({0} : Set (Fin 7))) (t := 6) (n := 3) (n₁ := 2) (n₂ := 1)
        (by decide) (by decide) (by decide) (by simp)
        (rfl : exactEuclidGraph.weight 3 2 = some 12) (by decide) (by decide) (by simp)
        (rfl : exactEuclidGraph.weight 2 1 = some 1)
      rw [hd1] at hle
      exact hle.trans (by norm_num)
    · refine le_twoStepLookAhead exactEuclidGraph h₀ (by decide)
        (fun _ _ hw => by cases hw) ?_
      intro n₁ _ _ hX₁ c₁ hw₁ n₂ hn₂3 _ _ c₂ hw₂
      fin_cases n₁ <;> cases hw₁
      · exact (hX₁ rfl).elim
      · fin_cases n₂ <;> cases hw₂
        · change (112 : ℝ≥0∞) ≤ (12 : ℝ≥0∞) + 1 + h₀ 1; rw [hd1]; norm_num
        · exact (hn₂3 rfl).elim
        · change (112 : ℝ≥0∞) ≤ (12 : ℝ≥0∞) + 202 + h₀ 5; rw [hd5]; norm_num
  · -- `h₂({0, 3}, 2) = 100`
    apply le_antisymm
    · have hle := twoStepLookAhead_le_two_step exactEuclidGraph h₀
        (X := ({0, 3} : Set (Fin 7))) (t := 6) (n := 2) (n₁ := 1) (n₂ := 4)
        (by decide) (by decide) (by decide) (by simp)
        (rfl : exactEuclidGraph.weight 2 1 = some 1) (by decide) (by decide) (by simp)
        (rfl : exactEuclidGraph.weight 1 4 = some 98)
      rw [hd4] at hle
      exact hle.trans (by norm_num)
    · refine le_twoStepLookAhead exactEuclidGraph h₀ (by decide)
        (fun _ _ hw => by cases hw) ?_
      intro n₁ _ _ hX₁ c₁ hw₁ n₂ hn₂2 _ hX₂ c₂ hw₂
      fin_cases n₁ <;> cases hw₁
      · fin_cases n₂ <;> cases hw₂
        · exact (hX₂ (by simp)).elim
        · exact (hn₂2 rfl).elim
        · change (100 : ℝ≥0∞) ≤ (1 : ℝ≥0∞) + 98 + h₀ 4; rw [hd4]; norm_num
      · exact (hX₁ (by simp)).elim
      · calc
          (100 : ℝ≥0∞) ≤ 202 := by norm_num
          _ ≤ (202 : ℝ≥0∞) + (c₂ : ℝ≥0∞) + h₀ n₂ := le_self_add.trans le_self_add
  · -- `h₂({0, 3, 2}, 5) = 300`
    apply le_antisymm
    · exact (twoStepLookAhead_le_direct exactEuclidGraph h₀ (X := ({0, 3, 2} : Set (Fin 7)))
        (t := 6) (n := 5) (by decide) (by simp)
        (rfl : exactEuclidGraph.weight 5 6 = some 300)).trans (by norm_num)
    · refine le_twoStepLookAhead exactEuclidGraph h₀ (by decide)
        (fun c₁ _ hw => by cases hw; norm_num) ?_
      intro n₁ _ hn₁t hX₁ c₁ hw₁
      fin_cases n₁ <;> cases hw₁
      · exact (hX₁ (by simp)).elim
      · exact (hn₁t rfl).elim
  · -- `h₂({0, 3, 2, 1}, 4) = ⊤`
    refine top_le_iff.mp (le_twoStepLookAhead exactEuclidGraph h₀ (by decide)
      (fun _ _ hw => by cases hw) ?_)
    intro n₁ _ _ hX₁ c₁ hw₁
    fin_cases n₁ <;> cases hw₁
    exact (hX₁ (by simp)).elim

/-- **Disproof 5 (`main.tex:201-232, 255-288, 290`)**: even on a connected undirected *exact
straight-line* Euclidean graph in `EuclideanSpace ℝ (Fin 2)` (where every edge weight equals the
exact Euclidean distance `dist (pos u) (pos v)`), every valid terminal execution of Algorithm 2
using Algorithm 3 (`twoStepLookAhead`) returns cost `524 > 504 = optDist 0 6`. -/
theorem astar_twoStepLookAhead_suboptimal_exact_euclidean :
    let G := exactEuclidGraph
    let pos := exactEuclidPos
    let h₂ : Set (Fin 7) → Fin 7 → ℝ≥0∞ :=
      fun X => twoStepLookAhead G (WeightedDigraph.euclideanHeuristic pos 6) X 6
    G.IsUndirected ∧
    G.IsExactMetric pos ∧
    (∀ u v c, G.weight u v = some c → 0 < c) ∧
    G.optDist 0 6 = 504 ∧
    (∃ st, AStarTrace G h₂ 6 (AStarState.init h₂ 0) st ∧ AStarTerminal 6 st) ∧
    (∀ st, AStarTrace G h₂ 6 (AStarState.init h₂ 0) st → AStarTerminal 6 st →
      6 ∈ st.visited ∧ st.gVal 6 = 524 ∧ G.optDist 0 6 < st.gVal 6) := by
  intro G pos h₂
  obtain ⟨hundir, hexact, hpos⟩ := exactEuclid_standing
  obtain ⟨hh0, hh1, hh3, hh2, hh5, hh4, hh6⟩ := exactEuclid_h2_vals
  let st₀ := AStarState.init h₂ 0
  let st₁ := relaxAStar G h₂ st₀ 0
  let st₂ := relaxAStar G h₂ st₁ 3
  let st₃ := relaxAStar G h₂ st₂ 2
  let st₄ := relaxAStar G h₂ st₃ 1
  let st₅ := relaxAStar G h₂ st₄ 5
  let st₆ := relaxAStar G h₂ st₅ 6
  have hst₀_f0 : st₀.fVal 0 = 100 := by simpa [st₀, h₂] using hh0
  have hstep0 : AStarStep G h₂ 6 st₀ st₁ := by
    refine ⟨by simp [st₀], 0, by simp [st₀], by rw [hst₀_f0]; simp, ?_, rfl⟩
    intro v _
    by_cases hv : v = 0
    · subst hv; exact le_rfl
    · rw [AStarState.init_fVal_of_ne _ hv]; exact le_top
  have hstep0_uniq : ∀ st', AStarStep G h₂ 6 st₀ st' → st' = st₁ := by
    rintro st' ⟨_, i, _, hi_fin, _, rfl⟩
    by_cases hi : i = 0
    · subst hi; rfl
    · exact absurd (AStarState.init_fVal_of_ne _ hi) hi_fin
  have hst₁_vis : (st₁.visited : Set (Fin 7)) = {0} := by
    ext x
    simp only [Finset.mem_coe, Set.mem_singleton_iff, st₁, mem_visited_relaxAStar, st₀,
      AStarState.init_visited, Finset.notMem_empty, or_false]
  have hst₁_g1 : st₁.gVal 1 = 1 := by
    have hr := relaxAStar_of_improve G h₂ st₀ (show G.weight 0 1 = some 1 from rfl)
      (by simp [mem_visited_relaxAStar, st₀])
      (by rw [AStarState.init_gVal_self, AStarState.init_gVal_of_ne _ (by decide)]; simp)
    simpa [st₁, st₀] using hr.1
  have hst₁_f1 : st₁.fVal 1 = 124 := by
    have hr := relaxAStar_of_improve G h₂ st₀ (show G.weight 0 1 = some 1 from rfl)
      (by simp [mem_visited_relaxAStar, st₀])
      (by rw [AStarState.init_gVal_self, AStarState.init_gVal_of_ne _ (by decide)]; simp)
    change (relaxAStar G h₂ st₀ 0).fVal 1 = 124
    rw [hr.2.1, AStarState.init_gVal_self, zero_add]
    change (1 : ℝ≥0∞) + h₂ (st₁.visited : Set (Fin 7)) 1 = 124
    rw [hst₁_vis]; dsimp only [h₂, G, pos]; rw [hh1]; norm_num
  have hst₁_g3 : st₁.gVal 3 = 10 := by
    have hr := relaxAStar_of_improve G h₂ st₀ (show G.weight 0 3 = some 10 from rfl)
      (by simp [mem_visited_relaxAStar, st₀])
      (by rw [AStarState.init_gVal_self, AStarState.init_gVal_of_ne _ (by decide)]; simp)
    simpa [st₁, st₀] using hr.1
  have hst₁_f3 : st₁.fVal 3 = 122 := by
    have hr := relaxAStar_of_improve G h₂ st₀ (show G.weight 0 3 = some 10 from rfl)
      (by simp [mem_visited_relaxAStar, st₀])
      (by rw [AStarState.init_gVal_self, AStarState.init_gVal_of_ne _ (by decide)]; simp)
    change (relaxAStar G h₂ st₀ 0).fVal 3 = 122
    rw [hr.2.1, AStarState.init_gVal_self, zero_add]
    change (10 : ℝ≥0∞) + h₂ (st₁.visited : Set (Fin 7)) 3 = 122
    rw [hst₁_vis]; dsimp only [h₂, G, pos]; rw [hh3]; norm_num
  have hst₁_other : ∀ v ∈ ({2, 4, 5, 6} : Finset (Fin 7)), st₁.gVal v = ⊤ ∧ st₁.fVal v = ⊤ := by
    intro v hv
    have hr := relaxAStar_of_not_improve G h₂ st₀ (i := 0) (j := v) (fun _ hw => by
      fin_cases v <;> simp at hv <;> cases hw)
    have hv0 : v ≠ 0 := by fin_cases v <;> simp at hv ⊢
    exact ⟨hr.1.trans (AStarState.init_gVal_of_ne _ hv0),
      hr.2.1.trans (AStarState.init_fVal_of_ne _ hv0)⟩
  have hstep1 : AStarStep G h₂ 6 st₁ st₂ := by
    refine ⟨by simp [st₁, mem_visited_relaxAStar, st₀], 3,
      by simp [st₁, mem_visited_relaxAStar, st₀], by rw [hst₁_f3]; simp, ?_, rfl⟩
    refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hv
    · exact (hv (by simp [st₁, mem_visited_relaxAStar])).elim
    · rw [hst₁_f3, hst₁_f1]; norm_num
    · rw [(hst₁_other 2 (by decide)).2]; exact le_top
    · exact le_rfl
    · rw [(hst₁_other 4 (by decide)).2]; exact le_top
    · rw [(hst₁_other 5 (by decide)).2]; exact le_top
    · rw [(hst₁_other 6 (by decide)).2]; exact le_top
  have hstep1_uniq : ∀ st', AStarStep G h₂ 6 st₁ st' → st' = st₂ := by
    rintro st' ⟨_, i, hi_vis, hi_fin, hi_min, hst'⟩
    subst hst'
    revert hi_vis hi_fin hi_min
    revert i
    refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hi_vis hi_fin hi_min
    · exact (hi_vis (by simp [st₁, mem_visited_relaxAStar])).elim
    · have hle := hi_min 3 (by simp [st₁, mem_visited_relaxAStar, st₀])
      rw [hst₁_f1, hst₁_f3] at hle; exact absurd hle (by norm_num)
    · exact (hi_fin (hst₁_other 2 (by decide)).2).elim
    · rfl
    · exact (hi_fin (hst₁_other 4 (by decide)).2).elim
    · exact (hi_fin (hst₁_other 5 (by decide)).2).elim
    · exact (hi_fin (hst₁_other 6 (by decide)).2).elim
  have hst₂_vis : (st₂.visited : Set (Fin 7)) = {0, 3} := by
    ext x
    simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff, st₂,
      mem_visited_relaxAStar, st₁, st₀, AStarState.init_visited, Finset.notMem_empty, or_false]
    tauto
  have hst₂_g2 : st₂.gVal 2 = 22 := by
    have hr := relaxAStar_of_improve G h₂ st₁ (show G.weight 3 2 = some 12 from rfl)
      (by simp [mem_visited_relaxAStar, st₁, st₀])
      (by rw [hst₁_g3, (hst₁_other 2 (by decide)).1]; simp)
    rw [show st₂.gVal 2 = _ from hr.1, hst₁_g3]; norm_num
  have hst₂_f2 : st₂.fVal 2 = 122 := by
    have hr := relaxAStar_of_improve G h₂ st₁ (show G.weight 3 2 = some 12 from rfl)
      (by simp [mem_visited_relaxAStar, st₁, st₀])
      (by rw [hst₁_g3, (hst₁_other 2 (by decide)).1]; simp)
    have hf := hr.2.1
    change st₂.fVal 2 = st₁.gVal 3 + (12 : ℝ≥0∞) + h₂ (st₂.visited : Set (Fin 7)) 2 at hf
    rw [hf, hst₁_g3, hst₂_vis]; dsimp only [h₂, G, pos]; rw [hh2]; norm_num
  have hst₂_unchanged : ∀ v ∈ ({1, 4, 5, 6} : Finset (Fin 7)),
      st₂.gVal v = st₁.gVal v ∧ st₂.fVal v = st₁.fVal v := by
    intro v hv
    have h := relaxAStar_of_not_improve G h₂ st₁ (i := 3) (j := v) (fun _ hw => by
      fin_cases v <;> simp at hv <;> cases hw)
    exact ⟨h.1, h.2.1⟩
  have hstep2 : AStarStep G h₂ 6 st₂ st₃ := by
    refine ⟨by simp [st₂, mem_visited_relaxAStar, st₁, st₀], 2,
      by simp [st₂, mem_visited_relaxAStar, st₁, st₀], by rw [hst₂_f2]; simp, ?_, rfl⟩
    refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hv
    · exact (hv (by simp [st₂, mem_visited_relaxAStar, st₁])).elim
    · rw [hst₂_f2, (hst₂_unchanged 1 (by decide)).2, hst₁_f1]; norm_num
    · exact le_rfl
    · exact (hv (by simp [st₂, mem_visited_relaxAStar])).elim
    · rw [(hst₂_unchanged 4 (by decide)).2, (hst₁_other 4 (by decide)).2]; exact le_top
    · rw [(hst₂_unchanged 5 (by decide)).2, (hst₁_other 5 (by decide)).2]; exact le_top
    · rw [(hst₂_unchanged 6 (by decide)).2, (hst₁_other 6 (by decide)).2]; exact le_top
  have hstep2_uniq : ∀ st', AStarStep G h₂ 6 st₂ st' → st' = st₃ := by
    rintro st' ⟨_, i, hi_vis, hi_fin, hi_min, hst'⟩
    subst hst'
    revert hi_vis hi_fin hi_min
    revert i
    refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hi_vis hi_fin hi_min
    · exact (hi_vis (by simp [st₂, mem_visited_relaxAStar, st₁])).elim
    · have hle := hi_min 2 (by simp [st₂, mem_visited_relaxAStar, st₁, st₀])
      rw [(hst₂_unchanged 1 (by decide)).2, hst₁_f1, hst₂_f2] at hle; exact absurd hle (by norm_num)
    · rfl
    · exact (hi_vis (by simp [st₂, mem_visited_relaxAStar])).elim
    · exact (hi_fin ((hst₂_unchanged 4 (by decide)).2.trans (hst₁_other 4 (by decide)).2)).elim
    · exact (hi_fin ((hst₂_unchanged 5 (by decide)).2.trans (hst₁_other 5 (by decide)).2)).elim
    · exact (hi_fin ((hst₂_unchanged 6 (by decide)).2.trans (hst₁_other 6 (by decide)).2)).elim
  have hst₃_vis : (st₃.visited : Set (Fin 7)) = {0, 3, 2} := by
    ext x
    simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff, st₃,
      mem_visited_relaxAStar, st₂, st₁, st₀, AStarState.init_visited, Finset.notMem_empty, or_false]
    tauto
  have hst₃_g1 : st₃.gVal 1 = 1 := by
    have hr := relaxAStar_of_not_improve G h₂ st₂ (i := 2) (j := 1) (fun _ hw => by
      cases hw; right; rw [(hst₂_unchanged 1 (by decide)).1, hst₁_g1, hst₂_g2]; norm_num)
    rw [hr.1, (hst₂_unchanged 1 (by decide)).1, hst₁_g1]
  have hst₃_f1 : st₃.fVal 1 = 124 := by
    have hr := relaxAStar_of_not_improve G h₂ st₂ (i := 2) (j := 1) (fun _ hw => by
      cases hw; right; rw [(hst₂_unchanged 1 (by decide)).1, hst₁_g1, hst₂_g2]; norm_num)
    rw [hr.2.1, (hst₂_unchanged 1 (by decide)).2, hst₁_f1]
  have hst₃_g5 : st₃.gVal 5 = 224 := by
    have hr := relaxAStar_of_improve G h₂ st₂ (show G.weight 2 5 = some 202 from rfl)
      (by simp [mem_visited_relaxAStar, st₂, st₁, st₀])
      (by rw [hst₂_g2, (hst₂_unchanged 5 (by decide)).1, (hst₁_other 5 (by decide)).1]; simp)
    rw [show st₃.gVal 5 = _ from hr.1, hst₂_g2]; norm_num
  have hst₃_f5 : st₃.fVal 5 = 524 := by
    have hr := relaxAStar_of_improve G h₂ st₂ (show G.weight 2 5 = some 202 from rfl)
      (by simp [mem_visited_relaxAStar, st₂, st₁, st₀])
      (by rw [hst₂_g2, (hst₂_unchanged 5 (by decide)).1, (hst₁_other 5 (by decide)).1]; simp)
    have hf := hr.2.1
    change st₃.fVal 5 = st₂.gVal 2 + (202 : ℝ≥0∞) + h₂ (st₃.visited : Set (Fin 7)) 5 at hf
    rw [hf, hst₂_g2, hst₃_vis]; dsimp only [h₂, G, pos]; rw [hh5]; norm_num
  have hst₃_46 : ∀ v ∈ ({4, 6} : Finset (Fin 7)), st₃.gVal v = ⊤ ∧ st₃.fVal v = ⊤ := by
    intro v hv
    have hr := relaxAStar_of_not_improve G h₂ st₂ (i := 2) (j := v) (fun _ hw => by
      fin_cases v <;> simp at hv <;> cases hw)
    have hv1 : v ∈ ({1, 4, 5, 6} : Finset (Fin 7)) := by fin_cases v <;> simp at hv ⊢
    have hv2 : v ∈ ({2, 4, 5, 6} : Finset (Fin 7)) := by fin_cases v <;> simp at hv ⊢
    exact ⟨hr.1.trans ((hst₂_unchanged v hv1).1.trans (hst₁_other v hv2).1),
      hr.2.1.trans ((hst₂_unchanged v hv1).2.trans (hst₁_other v hv2).2)⟩
  have hstep3 : AStarStep G h₂ 6 st₃ st₄ := by
    refine ⟨by simp [st₃, mem_visited_relaxAStar, st₂, st₁, st₀], 1,
      by simp [st₃, mem_visited_relaxAStar, st₂, st₁, st₀], by rw [hst₃_f1]; simp, ?_, rfl⟩
    refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hv
    · exact (hv (by simp [st₃, mem_visited_relaxAStar, st₂, st₁])).elim
    · exact le_rfl
    · exact (hv (by simp [st₃, mem_visited_relaxAStar])).elim
    · exact (hv (by simp [st₃, mem_visited_relaxAStar, st₂])).elim
    · rw [(hst₃_46 4 (by decide)).2]; exact le_top
    · rw [hst₃_f1, hst₃_f5]; norm_num
    · rw [(hst₃_46 6 (by decide)).2]; exact le_top
  have hstep3_uniq : ∀ st', AStarStep G h₂ 6 st₃ st' → st' = st₄ := by
    rintro st' ⟨_, i, hi_vis, hi_fin, hi_min, hst'⟩
    subst hst'
    revert hi_vis hi_fin hi_min
    revert i
    refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hi_vis hi_fin hi_min
    · exact (hi_vis (by simp [st₃, mem_visited_relaxAStar, st₂, st₁])).elim
    · rfl
    · exact (hi_vis (by simp [st₃, mem_visited_relaxAStar])).elim
    · exact (hi_vis (by simp [st₃, mem_visited_relaxAStar, st₂])).elim
    · exact (hi_fin (hst₃_46 4 (by decide)).2).elim
    · have hle := hi_min 1 (by simp [st₃, mem_visited_relaxAStar, st₂, st₁, st₀])
      rw [hst₃_f5, hst₃_f1] at hle; exact absurd hle (by norm_num)
    · exact (hi_fin (hst₃_46 6 (by decide)).2).elim
  have hst₄_vis : (st₄.visited : Set (Fin 7)) = {0, 3, 2, 1} := by
    ext x
    simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff, st₄,
      mem_visited_relaxAStar, st₃, st₂, st₁, st₀, AStarState.init_visited, Finset.notMem_empty,
      or_false]
    tauto
  have hst₄_f4 : st₄.fVal 4 = ⊤ := by
    have hr := relaxAStar_of_improve G h₂ st₃ (show G.weight 1 4 = some 98 from rfl)
      (by simp [mem_visited_relaxAStar, st₃, st₂, st₁, st₀])
      (by rw [hst₃_g1, (hst₃_46 4 (by decide)).1]; simp)
    have hf := hr.2.1
    change st₄.fVal 4 = st₃.gVal 1 + (98 : ℝ≥0∞) + h₂ (st₄.visited : Set (Fin 7)) 4 at hf
    rw [hf, hst₄_vis]; dsimp only [h₂, G, pos]; rw [hh4, add_top]
  have hst₄_g5 : st₄.gVal 5 = 224 := by
    have hr := relaxAStar_of_not_improve G h₂ st₃ (i := 1) (j := 5) (fun _ hw => by cases hw)
    rw [hr.1, hst₃_g5]
  have hst₄_f5 : st₄.fVal 5 = 524 := by
    have hr := relaxAStar_of_not_improve G h₂ st₃ (i := 1) (j := 5) (fun _ hw => by cases hw)
    rw [hr.2.1, hst₃_f5]
  have hst₄_g6 : st₄.gVal 6 = ⊤ := by
    have hr := relaxAStar_of_not_improve G h₂ st₃ (i := 1) (j := 6) (fun _ hw => by cases hw)
    rw [hr.1, (hst₃_46 6 (by decide)).1]
  have hst₄_f6 : st₄.fVal 6 = ⊤ := by
    have hr := relaxAStar_of_not_improve G h₂ st₃ (i := 1) (j := 6) (fun _ hw => by cases hw)
    rw [hr.2.1, (hst₃_46 6 (by decide)).2]
  have hstep4 : AStarStep G h₂ 6 st₄ st₅ := by
    refine ⟨by simp [st₄, mem_visited_relaxAStar, st₃, st₂, st₁, st₀], 5,
      by simp [st₄, mem_visited_relaxAStar, st₃, st₂, st₁, st₀], by rw [hst₄_f5]; simp, ?_, rfl⟩
    refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hv
    · exact (hv (by simp [st₄, mem_visited_relaxAStar, st₃, st₂, st₁])).elim
    · exact (hv (by simp [st₄, mem_visited_relaxAStar])).elim
    · exact (hv (by simp [st₄, mem_visited_relaxAStar, st₃])).elim
    · exact (hv (by simp [st₄, mem_visited_relaxAStar, st₃, st₂])).elim
    · rw [hst₄_f4]; exact le_top
    · exact le_rfl
    · rw [hst₄_f6]; exact le_top
  have hstep4_uniq : ∀ st', AStarStep G h₂ 6 st₄ st' → st' = st₅ := by
    rintro st' ⟨_, i, hi_vis, hi_fin, hi_min, hst'⟩
    subst hst'
    revert hi_vis hi_fin hi_min
    revert i
    refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hi_vis hi_fin _
    · exact (hi_vis (by simp [st₄, mem_visited_relaxAStar, st₃, st₂, st₁])).elim
    · exact (hi_vis (by simp [st₄, mem_visited_relaxAStar])).elim
    · exact (hi_vis (by simp [st₄, mem_visited_relaxAStar, st₃])).elim
    · exact (hi_vis (by simp [st₄, mem_visited_relaxAStar, st₃, st₂])).elim
    · exact (hi_fin hst₄_f4).elim
    · rfl
    · exact (hi_fin hst₄_f6).elim
  have hst₅_vis : (st₅.visited : Set (Fin 7)) = {0, 3, 2, 1, 5} := by
    ext x
    simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff, st₅,
      mem_visited_relaxAStar, st₄, st₃, st₂, st₁, st₀, AStarState.init_visited,
      Finset.notMem_empty, or_false]
    tauto
  have hst₅_f4 : st₅.fVal 4 = ⊤ := by
    have hr := relaxAStar_of_not_improve G h₂ st₄ (i := 5) (j := 4) (fun _ hw => by cases hw)
    rw [hr.2.1, hst₄_f4]
  have hst₅_g6 : st₅.gVal 6 = 524 := by
    have hr := relaxAStar_of_improve G h₂ st₄ (show G.weight 5 6 = some 300 from rfl)
      (by simp [mem_visited_relaxAStar, st₄, st₃, st₂, st₁, st₀])
      (by rw [hst₄_g5, hst₄_g6]; simp)
    rw [show st₅.gVal 6 = _ from hr.1, hst₄_g5]; norm_num
  have hst₅_f6 : st₅.fVal 6 = 524 := by
    have hr := relaxAStar_of_improve G h₂ st₄ (show G.weight 5 6 = some 300 from rfl)
      (by simp [mem_visited_relaxAStar, st₄, st₃, st₂, st₁, st₀])
      (by rw [hst₄_g5, hst₄_g6]; simp)
    have hf := hr.2.1
    change st₅.fVal 6 = st₄.gVal 5 + (300 : ℝ≥0∞) + h₂ (st₅.visited : Set (Fin 7)) 6 at hf
    rw [hf, hst₄_g5, hst₅_vis]; dsimp only [h₂, G, pos]; rw [hh6]; norm_num
  have hstep5 : AStarStep G h₂ 6 st₅ st₆ := by
    refine ⟨by simp [st₅, mem_visited_relaxAStar, st₄, st₃, st₂, st₁, st₀], 6,
      by simp [st₅, mem_visited_relaxAStar, st₄, st₃, st₂, st₁, st₀], by rw [hst₅_f6]; simp,
      ?_, rfl⟩
    refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hv
    · exact (hv (by simp [st₅, mem_visited_relaxAStar, st₄, st₃, st₂, st₁])).elim
    · exact (hv (by simp [st₅, mem_visited_relaxAStar, st₄])).elim
    · exact (hv (by simp [st₅, mem_visited_relaxAStar, st₄, st₃])).elim
    · exact (hv (by simp [st₅, mem_visited_relaxAStar, st₄, st₃, st₂])).elim
    · rw [hst₅_f4]; exact le_top
    · exact (hv (by simp [st₅, mem_visited_relaxAStar])).elim
    · exact le_rfl
  have hstep5_uniq : ∀ st', AStarStep G h₂ 6 st₅ st' → st' = st₆ := by
    rintro st' ⟨_, i, hi_vis, hi_fin, hi_min, hst'⟩
    subst hst'
    revert hi_vis hi_fin hi_min
    revert i
    refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hi_vis hi_fin _
    · exact (hi_vis (by simp [st₅, mem_visited_relaxAStar, st₄, st₃, st₂, st₁])).elim
    · exact (hi_vis (by simp [st₅, mem_visited_relaxAStar, st₄])).elim
    · exact (hi_vis (by simp [st₅, mem_visited_relaxAStar, st₄, st₃])).elim
    · exact (hi_vis (by simp [st₅, mem_visited_relaxAStar, st₄, st₃, st₂])).elim
    · exact (hi_fin hst₅_f4).elim
    · exact (hi_vis (by simp [st₅, mem_visited_relaxAStar])).elim
    · rfl
  have hst₆_vis6 : (6 : Fin 7) ∈ st₆.visited := by simp [st₆, mem_visited_relaxAStar]
  have hst₆_g6 : st₆.gVal 6 = 524 := by
    rw [relaxAStar_gVal_of_mem_visited G h₂ st₅ 6 6 (Or.inl rfl), hst₅_g6]
  have htrace_full : AStarTrace G h₂ 6 st₀ st₆ :=
    (((((Relation.ReflTransGen.refl.tail hstep0).tail hstep1).tail hstep2).tail
      hstep3).tail hstep4).tail hstep5
  refine ⟨hundir, hexact, hpos, exactEuclid_optDist, ⟨st₆, htrace_full, Or.inl hst₆_vis6⟩, ?_⟩
  intro st htr hterm
  have hnot0 : ¬ AStarTerminal 6 st₀ := by
    rintro (h6 | htop)
    · simp [st₀] at h6
    · exact (by rw [hst₀_f0]; simp : st₀.fVal 0 ≠ ⊤) (htop 0 (by simp [st₀]))
  have hnot1 : ¬ AStarTerminal 6 st₁ := by
    rintro (h6 | htop)
    · simp [st₁, mem_visited_relaxAStar, st₀] at h6
    · exact (by rw [hst₁_f3]; simp : st₁.fVal 3 ≠ ⊤)
        (htop 3 (by simp [st₁, mem_visited_relaxAStar, st₀]))
  have hnot2 : ¬ AStarTerminal 6 st₂ := by
    rintro (h6 | htop)
    · simp [st₂, mem_visited_relaxAStar, st₁, st₀] at h6
    · exact (by rw [hst₂_f2]; simp : st₂.fVal 2 ≠ ⊤)
        (htop 2 (by simp [st₂, mem_visited_relaxAStar, st₁, st₀]))
  have hnot3 : ¬ AStarTerminal 6 st₃ := by
    rintro (h6 | htop)
    · simp [st₃, mem_visited_relaxAStar, st₂, st₁, st₀] at h6
    · exact (by rw [hst₃_f1]; simp : st₃.fVal 1 ≠ ⊤)
        (htop 1 (by simp [st₃, mem_visited_relaxAStar, st₂, st₁, st₀]))
  have hnot4 : ¬ AStarTerminal 6 st₄ := by
    rintro (h6 | htop)
    · simp [st₄, mem_visited_relaxAStar, st₃, st₂, st₁, st₀] at h6
    · exact (by rw [hst₄_f5]; simp : st₄.fVal 5 ≠ ⊤)
        (htop 5 (by simp [st₄, mem_visited_relaxAStar, st₃, st₂, st₁, st₀]))
  have hnot5 : ¬ AStarTerminal 6 st₅ := by
    rintro (h6 | htop)
    · simp [st₅, mem_visited_relaxAStar, st₄, st₃, st₂, st₁, st₀] at h6
    · exact (by rw [hst₅_f6]; simp : st₅.fVal 6 ≠ ⊤)
        (htop 6 (by simp [st₅, mem_visited_relaxAStar, st₄, st₃, st₂, st₁, st₀]))
  have hst_eq : st = st₆ := by
    cases htr using Relation.ReflTransGen.head_induction_on with
    | refl => exact (hnot0 hterm).elim
    | @head _ b h0b htr1 =>
      rw [hstep0_uniq b h0b] at htr1
      cases htr1 using Relation.ReflTransGen.head_induction_on with
      | refl => exact (hnot1 hterm).elim
      | @head _ c h1c htr2 =>
        rw [hstep1_uniq c h1c] at htr2
        cases htr2 using Relation.ReflTransGen.head_induction_on with
        | refl => exact (hnot2 hterm).elim
        | @head _ d h2d htr3 =>
          rw [hstep2_uniq d h2d] at htr3
          cases htr3 using Relation.ReflTransGen.head_induction_on with
          | refl => exact (hnot3 hterm).elim
          | @head _ e h3e htr4 =>
            rw [hstep3_uniq e h3e] at htr4
            cases htr4 using Relation.ReflTransGen.head_induction_on with
            | refl => exact (hnot4 hterm).elim
            | @head _ f h4f htr5 =>
              rw [hstep4_uniq f h4f] at htr5
              exact deterministic_terminal_of_steps hstep5_uniq hnot5 (Or.inl hst₆_vis6) st
                htr5 hterm
  subst hst_eq
  refine ⟨hst₆_vis6, hst₆_g6, ?_⟩
  rw [exactEuclid_optDist, hst₆_g6]
  norm_num

/-! ### Joint Non-Vacuity Witness on a Non-Collinear 2D Euclidean Road Network -/

/-- Joint non-vacuity witness: a 4-vertex non-collinear connected undirected 2D Euclidean road
network (`(0,0), (3,0), (0,4), (3,4)` with road lengths `3, 4` and diagonal shortcut `5`)
simultaneously satisfying all standing hypotheses of our positive theorems (`IsUndirected`,
`IsMetricLowerBound`, strictly positive weights, reachability, repaired admissibility for all `k`,
and consistency for `k = 1`). -/
theorem nonvacuity_euclidean_road_network :
    ∃ (G : WeightedDigraph (Fin 4)) (pos : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      G.IsUndirected ∧
      G.IsMetricLowerBound pos ∧
      (∀ u v c, G.weight u v = some c → 0 < c) ∧
      G.optDist 0 3 = 5 ∧
      (∀ k : ℕ, G.IsAdmissible 3 (G.lookAhead (WeightedDigraph.euclideanHeuristic pos 3) ∅ k 3)) ∧
      G.IsConsistent 3 (G.lookAhead (WeightedDigraph.euclideanHeuristic pos 3) ∅ 1 3) := by
  let G : WeightedDigraph (Fin 4) :=
    { weight := fun u v =>
        match u.val, v.val with
        | 0, 1 | 1, 0 | 2, 3 | 3, 2 => some 3
        | 0, 2 | 2, 0 | 1, 3 | 3, 1 => some 4
        | 0, 3 | 3, 0 => some 5
        | _, _ => none }
  let pos : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i =>
    euclid2
      (if i.val = 0 then 0 else if i.val = 1 then 3 else if i.val = 2 then 0 else 3)
      (if i.val = 0 then 0 else if i.val = 1 then 0 else if i.val = 2 then 4 else 4)
  have hundir : G.IsUndirected := by
    intro u v; fin_cases u <;> fin_cases v <;> rfl
  have hmet : G.IsMetricLowerBound pos := by
    intro u v c hw
    have hle_of_sq : ∀ {x₁ y₁ x₂ y₂ : ℝ} {d : ℝ≥0},
        (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 ≤ (d : ℝ) ^ 2 →
        ENNReal.ofReal (dist (euclid2 x₁ y₁) (euclid2 x₂ y₂)) ≤ (d : ℝ≥0∞) := by
      intro x₁ y₁ x₂ y₂ d hsq
      rw [dist_euclid2]
      exact (ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨d.coe_nonneg, hsq⟩)).trans_eq
        ENNReal.ofReal_coe_nnreal
    fin_cases u <;> fin_cases v <;> cases hw <;>
      (dsimp only [pos]; exact hle_of_sq (by norm_num))
  have hpos : ∀ u v c, G.weight u v = some c → 0 < c := by
    intro u v c hw
    fin_cases u <;> fin_cases v <;> cases hw <;> norm_num
  have hdist : G.optDist 0 3 = 5 := by
    apply le_antisymm
    · let e03 : (⟨0⟩ : G.Vertex) ⟶ ⟨3⟩ := ⟨5, rfl⟩
      have hle := G.optDist_le_pathCost e03.toPath
      rw [G.pathCost_toPath] at hle
      simpa [e03] using hle
    · have hadm := isAdmissible_euclidean hmet 3 0
      have hd : WeightedDigraph.euclideanHeuristic pos 3 0 = 5 := by
        refine WeightedDigraph.euclideanHeuristic_eq_of_dist_eq pos (d := 5) ?_
        have hp0 : pos 0 = euclid2 0 0 := by simp [pos]
        have hp3 : pos 3 = euclid2 3 4 := by simp [pos]
        rw [hp0, hp3, dist_euclid2, show ((0 : ℝ) - 3) ^ 2 + (0 - 4) ^ 2 = 5 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        norm_num
      rwa [hd] at hadm
  exact ⟨G, pos, hundir, hmet, hpos, hdist,
    fun k => isAdmissible_lookAhead_empty_euclidean hmet k 3,
    isConsistent_lookAhead_one_empty (isConsistent_euclidean hmet 3)⟩

end Papers.arxiv_2208_00312
