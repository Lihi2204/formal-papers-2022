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

public import Papers.arxiv_2208_00312.LookAhead
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formal Disproofs for Section 4.4 Claims and Joint Non-Vacuity Witnesses

Constructs concrete Euclidean networks in `EuclideanSpace ℝ (Fin 2)` refuting the unqualified
Section 4.4 claims of `arXiv:2208.00312` (`main.tex:242, 255-288, 290`) under all standing
hypotheses (connected, finite, undirected, strictly positive edge weights, metric/Euclidean
embedding), alongside joint non-vacuity witnesses for the positive theorems.

## Main results

* `literalLookAhead_not_admissible`: the literal exact-length formula (`main.tex:242`) fails
  admissibility for `k = 2`, `X = ∅` on a 2-vertex exact-Euclidean edge.
* `lookAhead_visited_not_admissible`: Algorithm 3 / `lookAhead` fails admissibility for `k = 1`
  and `k = 2` with `X = {s}` on a 3-vertex exact-Euclidean path graph.
* `lookAhead_two_empty_not_consistent`: even with `X = ∅`, `2`-step look-ahead fails consistency
  on a 4-vertex connected Euclidean road network.
* `astar_twoStepLookAhead_suboptimal_road_network`: every terminal execution of Algorithm 2
  (`main.tex:201-232`) with Algorithm 3 (`main.tex:255-288`) on a 5-vertex connected undirected
  Euclidean road network returns cost `1012` instead of the shortest-path cost `1011`
  (refuting `main.tex:290`).
* `astar_twoStepLookAhead_static_suboptimal_road_network`: the same 5-vertex road network remains
  suboptimal for Algorithm 2 even when `X = ∅` (showing node reopening is also necessary).
-/

open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2208_00312

/-! ### 2D Euclidean Coordinate Helpers -/

/-- Point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def euclid2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Exact Euclidean distance between two points `(x₁, 0)` and `(x₂, 0)` on the horizontal axis in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem dist_euclid2_zero (x₁ x₂ : ℝ) :
    dist (euclid2 x₁ 0) (euclid2 x₂ 0) = |x₁ - x₂| := by
  rw [EuclideanSpace.dist_eq]
  simp [euclid2, Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- Exact Euclidean distance between arbitrary points `(x₁, y₁)` and `(x₂, y₂)` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem dist_euclid2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (euclid2 x₁ y₁) (euclid2 x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [euclid2, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem fin5_cases {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (i : Fin 5) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private theorem horizontal_dist_eq {x₁ x₂ : ℝ} {d : ℝ≥0} (h : |x₁ - x₂| = (d : ℝ)) :
    (d : ℝ≥0∞) = ENNReal.ofReal (dist (euclid2 x₁ 0) (euclid2 x₂ 0)) := by
  rw [dist_euclid2_zero, h, ENNReal.ofReal_coe_nnreal]

private theorem horizontal_dist_le {x₁ x₂ : ℝ} {d : ℝ≥0} (h : |x₁ - x₂| ≤ (d : ℝ)) :
    ENNReal.ofReal (dist (euclid2 x₁ 0) (euclid2 x₂ 0)) ≤ (d : ℝ≥0∞) := by
  rw [dist_euclid2_zero]
  exact (ENNReal.ofReal_le_ofReal h).trans_eq ENNReal.ofReal_coe_nnreal

/-- If a non-terminal state `st₀` can only step to a terminal state `st_end`, then any terminal
state reachable from `st₀` equals `st_end`. -/
theorem deterministic_terminal_of_steps {V : Type*} {G : WeightedDigraph V}
    {h : Set V → V → ℝ≥0∞} {t : V} {st₀ st_end : AStarState V}
    (hstep_uniq : ∀ st', AStarStep G h t st₀ st' → st' = st_end)
    (hnoterm : ¬ AStarTerminal t st₀)
    (hterm_end : AStarTerminal t st_end) :
    ∀ st, AStarTrace G h t st₀ st → AStarTerminal t st → st = st_end := by
  intro st htr hterm
  cases htr using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hnoterm hterm).elim
  | @head a b hab hbc =>
    have hb : b = st_end := hstep_uniq b hab
    subst hb
    cases hbc using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep' _ =>
      rcases hterm_end with ht | htop
      · exact (hstep'.1 ht).elim
      · obtain ⟨_, i, hi_vis, hi_fin, _, _⟩ := hstep'
        exact (hi_fin (htop i hi_vis)).elim

/-! ### Disproof 1: Literal Formula (`main.tex:242`) Fails Admissibility Even for `X = ∅` -/

/-- **Disproof 1 (`main.tex:242, 290`)**: on a 2-vertex connected undirected exact-Euclidean graph
in `EuclideanSpace ℝ (Fin 2)` with `k = 2` and `X = ∅`, no acyclic path of length `2` exists, so
the literal formula `literalLookAhead` evaluates to `⊤ > 1 = optDist 0 1`, refuting admissibility
of `main.tex:242`. -/
theorem literalLookAhead_not_admissible :
    ∃ (G : WeightedDigraph (Fin 2)) (pos : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      G.IsUndirected ∧
      G.IsExactMetric pos ∧
      (∀ u v c, G.weight u v = some c → 0 < c) ∧
      G.optDist 0 1 = 1 ∧
      G.literalLookAhead (WeightedDigraph.euclideanHeuristic pos 1) ∅ 2 1 0 = ⊤ ∧
      ¬ G.IsAdmissible 1 (G.literalLookAhead (WeightedDigraph.euclideanHeuristic pos 1) ∅ 2 1) := by
  let G : WeightedDigraph (Fin 2) :=
    { weight := fun u v =>
        match u.val, v.val with
        | 0, 1 | 1, 0 => some 1
        | _, _ => none }
  let pos : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i =>
    euclid2 (if i.val = 0 then 0 else 1) 0
  have hundir : G.IsUndirected := fun u v => by fin_cases u <;> fin_cases v <;> rfl
  have hexact : G.IsExactMetric pos := fun u v c hw => by
    fin_cases u <;> fin_cases v <;> cases hw <;>
      (dsimp only [pos]; refine horizontal_dist_eq ?_; norm_num)
  have hpos : ∀ u v c, G.weight u v = some c → 0 < c := fun u v c hw => by
    fin_cases u <;> fin_cases v <;> cases hw <;> exact zero_lt_one
  have hdist : G.optDist 0 1 = 1 := by
    apply le_antisymm
    · let e : (⟨0⟩ : G.Vertex) ⟶ ⟨1⟩ := ⟨1, rfl⟩
      have hle := G.optDist_le_pathCost e.toPath
      rw [G.pathCost_toPath] at hle
      simpa [e] using hle
    · refine G.le_optDist fun p => ?_
      cases p with
      | @cons mid _ p' e =>
        rcases mid with ⟨m⟩
        rcases e with ⟨c, hw⟩
        fin_cases m <;> cases hw
        rw [G.pathCost_cons_coe]
        exact le_add_self
  have htop : G.literalLookAhead (WeightedDigraph.euclideanHeuristic pos 1) ∅ 2 1 0 = ⊤ := by
    refine top_le_iff.mp (G.le_literalLookAhead _ fun v p hnodup hlen _ => ?_)
    have hlt : p.length < Fintype.card (Fin 2) := G.acyclic_length_lt_card hnodup
    rw [Fintype.card_fin, hlen] at hlt
    exact absurd hlt (by omega)
  refine ⟨G, pos, hundir, hexact, hpos, hdist, htop, ?_⟩
  intro hadm
  have hle := hadm 0
  rw [htop, hdist] at hle
  exact absurd (top_le_iff.mp hle) (by simp)

/-! ### Disproof 2: Algorithm 3 / `lookAhead` Fails Admissibility When `X ≠ ∅` -/

/-- **Disproof 2 (`main.tex:242, 255-288, 290`)**: on the 3-vertex connected undirected
exact-Euclidean path `0 — 1 — 2` (`pos = (-1,0), (0,0), (1,0)`), once source `1` is marked
visited (`X = {1}`), both `1`-step and `2`-step look-ahead (including Algorithm 3) return
`⊤ > 2 = optDist 0 2` at node `0`, refuting admissibility when `X ≠ ∅`. -/
theorem lookAhead_visited_not_admissible :
    ∃ (G : WeightedDigraph (Fin 3)) (pos : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      G.IsUndirected ∧
      G.IsExactMetric pos ∧
      (∀ u v c, G.weight u v = some c → 0 < c) ∧
      G.optDist 0 2 = 2 ∧
      G.lookAhead (WeightedDigraph.euclideanHeuristic pos 2) {1} 1 2 0 = ⊤ ∧
      twoStepLookAhead G (WeightedDigraph.euclideanHeuristic pos 2) {1} 2 0 = ⊤ ∧
      ¬ G.IsAdmissible 2 (twoStepLookAhead G (WeightedDigraph.euclideanHeuristic pos 2) {1} 2) := by
  let G : WeightedDigraph (Fin 3) :=
    { weight := fun u v =>
        match u.val, v.val with
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => some 1
        | _, _ => none }
  let pos : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i =>
    euclid2 (if i.val = 0 then -1 else if i.val = 1 then 0 else 1) 0
  have hundir : G.IsUndirected := fun u v => by fin_cases u <;> fin_cases v <;> rfl
  have hexact : G.IsExactMetric pos := fun u v c hw => by
    fin_cases u <;> fin_cases v <;> cases hw <;>
      (dsimp only [pos]; refine horizontal_dist_eq ?_; norm_num)
  have hpos : ∀ u v c, G.weight u v = some c → 0 < c := by
    intro u v c hw
    fin_cases u <;> fin_cases v <;> cases hw <;> norm_num
  have hdist : G.optDist 0 2 = 2 := by
    apply le_antisymm
    · let e01 : (⟨0⟩ : G.Vertex) ⟶ ⟨1⟩ := ⟨1, rfl⟩
      let e12 : (⟨1⟩ : G.Vertex) ⟶ ⟨2⟩ := ⟨1, rfl⟩
      have hle := G.optDist_le_pathCost (e01.toPath.cons e12)
      rw [G.pathCost_cons_coe, G.pathCost_toPath] at hle
      simpa [e01, e12, one_add_one_eq_two] using hle
    · refine G.le_optDist fun p => ?_
      cases p with
      | @cons mid _ p' e =>
        rcases mid with ⟨m⟩
        rcases e with ⟨c₁, hw⟩
        fin_cases m <;> cases hw
        cases p' with
        | @cons mid₂ _ p'' e₂ =>
          rcases mid₂ with ⟨m₂⟩
          rcases e₂ with ⟨c₂, hw₂⟩
          fin_cases m₂ <;> cases hw₂
          all_goals
            rw [G.pathCost_cons_coe, G.pathCost_cons_coe]
            change (2 : ℝ≥0∞) ≤ G.pathCost p'' + (1 : ℝ≥0∞) + (1 : ℝ≥0∞)
            have htwo : (2 : ℝ≥0∞) = 0 + 1 + 1 := by norm_num
            rw [htwo]
            exact add_le_add_left (add_le_add_left zero_le _) _
  have hno_edge : ∀ n₁ : Fin 3, n₁ ≠ 0 → n₁ ∉ ({1} : Set (Fin 3)) →
      ∀ c : ℝ≥0, G.weight 0 n₁ ≠ some c := by
    intro n₁ hn0 hn1 c hw
    fin_cases n₁
    · exact hn0 rfl
    · exact hn1 rfl
    · cases hw
  have h1_top : G.lookAhead (WeightedDigraph.euclideanHeuristic pos 2) {1} 1 2 0 = ⊤ := by
    rw [lookAhead_one_eq G {1} (by decide)]
    refine top_le_iff.mp (le_iInf fun n₁ => le_iInf fun hn0 => le_iInf fun hn1 =>
      le_iInf fun c => le_iInf fun hw => (hno_edge n₁ hn0 hn1 c hw).elim)
  have h2_top : twoStepLookAhead G (WeightedDigraph.euclideanHeuristic pos 2) {1} 2 0 = ⊤ :=
    top_le_iff.mp (le_twoStepLookAhead G _ (by decide)
      (fun _ _ hw => by cases hw)
      (fun n₁ hn0 _ hX₁ c₁ hw₁ => (hno_edge n₁ hn0 hX₁ c₁ hw₁).elim))
  refine ⟨G, pos, hundir, hexact, hpos, hdist, h1_top, h2_top, ?_⟩
  intro hadm
  have hle := hadm 0
  rw [h2_top, hdist] at hle
  exact absurd (top_le_iff.mp hle) (by simp)

/-! ### Disproof 3: `2`-Step Look-Ahead Fails Consistency Even When `X = ∅` -/

/-- **Disproof 3 (`main.tex:255-288, 290`)**: even with `X = ∅`, `2`-step look-ahead fails
consistency on a 4-vertex connected undirected Euclidean road network (`p=(7,0), n=(8,0),
r=(9,0), t=(10,0)` with edges `{p,n}:1`, `{n,r}:1`, `{p,t}:100`):
`h₂(n) = 101 > 4 = c(n, p) + h₂(p)`. -/
theorem lookAhead_two_empty_not_consistent :
    ∃ (G : WeightedDigraph (Fin 4)) (pos : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      G.IsUndirected ∧
      G.IsMetricLowerBound pos ∧
      (∀ u v c, G.weight u v = some c → 0 < c) ∧
      ¬ G.IsConsistent 3 (G.lookAhead (WeightedDigraph.euclideanHeuristic pos 3) ∅ 2 3) := by
  let G : WeightedDigraph (Fin 4) :=
    { weight := fun u v =>
        match u.val, v.val with
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => some 1
        | 0, 3 | 3, 0 => some 100
        | _, _ => none }
  let pos : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i =>
    euclid2 (if i.val = 0 then 7 else if i.val = 1 then 8 else if i.val = 2 then 9 else 10) 0
  have hundir : G.IsUndirected := fun u v => by fin_cases u <;> fin_cases v <;> rfl
  have hmet : G.IsMetricLowerBound pos := fun u v c hw => by
    fin_cases u <;> fin_cases v <;> cases hw <;>
      (dsimp only [pos]; refine horizontal_dist_le ?_; norm_num)
  have hpos : ∀ u v c, G.weight u v = some c → 0 < c := by
    intro u v c hw
    fin_cases u <;> fin_cases v <;> cases hw <;> positivity
  refine ⟨G, pos, hundir, hmet, hpos, ?_⟩
  intro hc
  have hcon := hc.2 1 0 1 rfl
  rw [← twoStepLookAhead_eq_lookAhead_two G 3 (WeightedDigraph.euclideanHeuristic_self pos 3) ∅ 1,
      ← twoStepLookAhead_eq_lookAhead_two G 3 (WeightedDigraph.euclideanHeuristic_self pos 3) ∅ 0]
    at hcon
  have h0_le : twoStepLookAhead G (WeightedDigraph.euclideanHeuristic pos 3) ∅ 3 0 ≤ 3 := by
    have hle := twoStepLookAhead_le_two_step G (WeightedDigraph.euclideanHeuristic pos 3)
      (X := ∅) (t := 3) (n := 0) (n₁ := 1) (n₂ := 2) (by decide) (by decide) (by decide)
      (Set.notMem_empty _) (rfl : G.weight 0 1 = some 1) (by decide) (by decide)
      (Set.notMem_empty _) (rfl : G.weight 1 2 = some 1)
    have hd : WeightedDigraph.euclideanHeuristic pos 3 2 = 1 :=
      WeightedDigraph.euclideanHeuristic_eq_of_dist_eq pos (d := 1)
        (by dsimp only [pos]; rw [dist_euclid2_zero]; norm_num)
    rw [hd] at hle
    exact hle.trans (by norm_num)
  have h1_ge : (101 : ℝ≥0∞) ≤
      twoStepLookAhead G (WeightedDigraph.euclideanHeuristic pos 3) ∅ 3 1 := by
    refine le_twoStepLookAhead G _ (by decide) (fun _ _ hw => by cases hw) ?_
    intro n₁ _ _ _ c₁ hw₁ n₂ hn₂1 _ _ c₂ hw₂
    fin_cases n₁ <;> cases hw₁
    · fin_cases n₂ <;> cases hw₂
      · exact (hn₂1 rfl).elim
      · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, WeightedDigraph.euclideanHeuristic_self]
        norm_num
    · fin_cases n₂ <;> cases hw₂
      exact (hn₂1 rfl).elim
  have hbad : (101 : ℝ≥0∞) ≤ 4 := by
    calc
      (101 : ℝ≥0∞) ≤ twoStepLookAhead G (WeightedDigraph.euclideanHeuristic pos 3) ∅ 3 1 := h1_ge
      _ ≤ (1 : ℝ≥0∞) + twoStepLookAhead G (WeightedDigraph.euclideanHeuristic pos 3) ∅ 3 0 := by
        simpa using hcon
      _ ≤ 1 + 3 := add_le_add_right h0_le 1
      _ = 4 := by norm_num
  exact absurd hbad (by norm_num)

/-! ### Disproof 4: Algorithm 2 + Algorithm 3 Fails on a 5-Vertex Euclidean Road Network -/

/-- 5-vertex connected undirected Euclidean road network (`0=s, 1=a, 2=b, 3=r, 4=t`) with
`pos = (0,0), (10,0), (11,0), (99,0), (100,0)` and undirected edges
`{0,1}:10, {1,2}:1, {0,2}:12, {1,3}:89, {2,4}:1000`. -/
@[expose]
def roadCounterexampleGraph : WeightedDigraph (Fin 5) where
  weight u v :=
    match u.val, v.val with
    | 0, 1 | 1, 0 => some 10
    | 1, 2 | 2, 1 => some 1
    | 0, 2 | 2, 0 => some 12
    | 1, 3 | 3, 1 => some 89
    | 2, 4 | 4, 2 => some 1000
    | _, _ => none

/-- 2D Euclidean coordinates for `roadCounterexampleGraph`. -/
@[expose]
def roadCounterexamplePos : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun i =>
  euclid2
    (if i.val = 0 then 0 else if i.val = 1 then 10 else if i.val = 2 then 11
      else if i.val = 3 then 99 else 100)
    0

private theorem road_euclid_val :
    WeightedDigraph.euclideanHeuristic roadCounterexamplePos 4 0 = 100 ∧
    WeightedDigraph.euclideanHeuristic roadCounterexamplePos 4 1 = 90 ∧
    WeightedDigraph.euclideanHeuristic roadCounterexamplePos 4 2 = 89 ∧
    WeightedDigraph.euclideanHeuristic roadCounterexamplePos 4 3 = 1 ∧
    WeightedDigraph.euclideanHeuristic roadCounterexamplePos 4 4 = 0 := by
  refine ⟨WeightedDigraph.euclideanHeuristic_eq_of_dist_eq _ (d := 100) ?_,
    WeightedDigraph.euclideanHeuristic_eq_of_dist_eq _ (d := 90) ?_,
    WeightedDigraph.euclideanHeuristic_eq_of_dist_eq _ (d := 89) ?_,
    WeightedDigraph.euclideanHeuristic_eq_of_dist_eq _ (d := 1) ?_,
    WeightedDigraph.euclideanHeuristic_self _ 4⟩ <;>
    (dsimp only [roadCounterexamplePos]; rw [dist_euclid2_zero]; norm_num)

private theorem road_standing :
    roadCounterexampleGraph.IsUndirected ∧
    roadCounterexampleGraph.IsMetricLowerBound roadCounterexamplePos ∧
    (∀ u v c, roadCounterexampleGraph.weight u v = some c → 0 < c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v; fin_cases u <;> fin_cases v <;> rfl
  · intro u v c hw
    fin_cases u <;> fin_cases v <;> cases hw <;>
      (dsimp only [roadCounterexamplePos]; refine horizontal_dist_le ?_; norm_num)
  · intro u v c hw
    fin_cases u <;> fin_cases v <;> cases hw <;> norm_num

private theorem road_optDist : roadCounterexampleGraph.optDist 0 4 = 1011 := by
  let G := roadCounterexampleGraph
  apply le_antisymm
  · let e01 : (⟨0⟩ : G.Vertex) ⟶ ⟨1⟩ := ⟨10, rfl⟩
    let e12 : (⟨1⟩ : G.Vertex) ⟶ ⟨2⟩ := ⟨1, rfl⟩
    let e24 : (⟨2⟩ : G.Vertex) ⟶ ⟨4⟩ := ⟨1000, rfl⟩
    have hle := G.optDist_le_pathCost ((e01.toPath.cons e12).cons e24)
    simp only [G.pathCost_cons_coe, G.pathCost_toPath, e01, e12, e24] at hle
    exact hle.trans_eq (by norm_num)
  · let φ : Fin 5 → ℝ≥0∞ := fun i =>
      if i.val = 0 then 0 else if i.val = 1 then 10 else if i.val = 2 then 11
      else if i.val = 3 then 99 else 1011
    have hpot : ∀ (u v : Fin 5) (c : ℝ≥0), G.weight u v = some c → φ v ≤ φ u + (c : ℝ≥0∞) := by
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

private theorem road_h2_vals :
    let h₀ := WeightedDigraph.euclideanHeuristic roadCounterexamplePos 4
    twoStepLookAhead roadCounterexampleGraph h₀ ∅ 4 0 = 100 ∧
    twoStepLookAhead roadCounterexampleGraph h₀ ({0} : Set (Fin 5)) 4 1 = 1001 ∧
    twoStepLookAhead roadCounterexampleGraph h₀ ({0} : Set (Fin 5)) 4 2 = 91 ∧
    twoStepLookAhead roadCounterexampleGraph h₀ ({0, 2} : Set (Fin 5)) 4 4 = 0 ∧
    twoStepLookAhead roadCounterexampleGraph h₀ ({0, 2, 1} : Set (Fin 5)) 4 3 = ⊤ := by
  intro h₀
  have hvals : h₀ 0 = 100 ∧ h₀ 1 = 90 ∧ h₀ 2 = 89 ∧ h₀ 3 = 1 ∧ h₀ 4 = 0 := road_euclid_val
  rcases hvals with ⟨hd0, hd1, hd2, hd3, hd4⟩
  refine ⟨?_, ?_, ?_, twoStepLookAhead_self _ _ _ _, ?_⟩
  · -- `h₂(∅, 0) = 100`
    apply le_antisymm
    · have hle := twoStepLookAhead_le_two_step roadCounterexampleGraph h₀ (X := ∅) (t := 4)
        (n := 0) (n₁ := 1) (n₂ := 2) (by decide) (by decide) (by decide) (Set.notMem_empty _)
        (rfl : roadCounterexampleGraph.weight 0 1 = some 10) (by decide) (by decide)
        (Set.notMem_empty _) (rfl : roadCounterexampleGraph.weight 1 2 = some 1)
      rw [hd2] at hle
      exact hle.trans (by norm_num)
    · rw [twoStepLookAhead_eq_lookAhead_two _ 4 hd4]
      simpa [h₀, hd0] using euclidean_le_lookAhead road_standing.2.1 ∅ 2 4 0
  · -- `h₂({0}, 1) = 1001`
    apply le_antisymm
    · have hle := twoStepLookAhead_le_two_step roadCounterexampleGraph h₀
        (X := ({0} : Set (Fin 5))) (t := 4) (n := 1) (n₁ := 2) (n₂ := 4)
        (by decide) (by decide) (by decide) (by simp)
        (rfl : roadCounterexampleGraph.weight 1 2 = some 1) (by decide) (by decide) (by simp)
        (rfl : roadCounterexampleGraph.weight 2 4 = some 1000)
      rw [hd4] at hle
      exact hle.trans (by norm_num)
    · refine le_twoStepLookAhead roadCounterexampleGraph h₀ (by decide)
        (fun _ _ hw => by cases hw) ?_
      intro n₁ _ _ hX₁ c₁ hw₁ n₂ hn₂1 _ hX₂ c₂ hw₂
      fin_cases n₁ <;> cases hw₁
      · exact (hX₁ rfl).elim
      · fin_cases n₂ <;> cases hw₂
        · exact (hX₂ rfl).elim
        · exact (hn₂1 rfl).elim
        · change (1001 : ℝ≥0∞) ≤ (1 : ℝ≥0∞) + 1000 + h₀ 4
          rw [hd4]; norm_num
      · fin_cases n₂ <;> cases hw₂
        exact (hn₂1 rfl).elim
  · -- `h₂({0}, 2) = 91`
    apply le_antisymm
    · have hle := twoStepLookAhead_le_two_step roadCounterexampleGraph h₀
        (X := ({0} : Set (Fin 5))) (t := 4) (n := 2) (n₁ := 1) (n₂ := 3)
        (by decide) (by decide) (by decide) (by simp)
        (rfl : roadCounterexampleGraph.weight 2 1 = some 1) (by decide) (by decide) (by simp)
        (rfl : roadCounterexampleGraph.weight 1 3 = some 89)
      rw [hd3] at hle
      exact hle.trans (by norm_num)
    · refine le_twoStepLookAhead roadCounterexampleGraph h₀ (by decide)
        (fun c₁ _ hw => by cases hw; norm_num) ?_
      intro n₁ _ hn₁t hX₁ c₁ hw₁ n₂ hn₂2 _ hX₂ c₂ hw₂
      fin_cases n₁ <;> cases hw₁
      · exact (hX₁ rfl).elim
      · fin_cases n₂ <;> cases hw₂
        · exact (hX₂ rfl).elim
        · exact (hn₂2 rfl).elim
        · change (91 : ℝ≥0∞) ≤ (1 : ℝ≥0∞) + 89 + h₀ 3
          rw [hd3]; norm_num
      · exact (hn₁t rfl).elim
  · -- `h₂({0, 2, 1}, 3) = ⊤`
    refine top_le_iff.mp (le_twoStepLookAhead roadCounterexampleGraph h₀ (by decide)
      (fun _ _ hw => by cases hw) ?_)
    intro n₁ _ _ hX₁ c₁ hw₁
    fin_cases n₁ <;> cases hw₁
    exact (hX₁ (by simp)).elim

/-- **Disproof 4 (`main.tex:201-232, 255-288, 290`)**: on the 5-vertex connected undirected
Euclidean road network `roadCounterexampleGraph` (`roadCounterexamplePos` in
`EuclideanSpace ℝ (Fin 2)`), every valid terminal execution of Algorithm 2 using Algorithm 3
(`twoStepLookAhead` with the dynamic visited set `X = st.visited`) terminates with
`g(4) = 1012 > 1011 = optDist 0 4`, refuting the optimality guarantee of `main.tex:290`. -/
theorem astar_twoStepLookAhead_suboptimal_road_network :
    let G := roadCounterexampleGraph
    let pos := roadCounterexamplePos
    let h₂ : Set (Fin 5) → Fin 5 → ℝ≥0∞ :=
      fun X => twoStepLookAhead G (WeightedDigraph.euclideanHeuristic pos 4) X 4
    G.IsUndirected ∧
    G.IsMetricLowerBound pos ∧
    (∀ u v c, G.weight u v = some c → 0 < c) ∧
    G.optDist 0 4 = 1011 ∧
    (∃ st, AStarTrace G h₂ 4 (AStarState.init h₂ 0) st ∧ AStarTerminal 4 st) ∧
    (∀ st, AStarTrace G h₂ 4 (AStarState.init h₂ 0) st → AStarTerminal 4 st →
      4 ∈ st.visited ∧ st.gVal 4 = 1012 ∧ G.optDist 0 4 < st.gVal 4) := by
  intro G pos h₂
  obtain ⟨hundir, hmet, hpos⟩ := road_standing
  obtain ⟨hh0, hh1, hh2, hh4, hh3⟩ := road_h2_vals
  let st₀ := AStarState.init h₂ 0
  let st₁ := relaxAStar G h₂ st₀ 0
  let st₂ := relaxAStar G h₂ st₁ 2
  let st₃ := relaxAStar G h₂ st₂ 1
  let st₄ := relaxAStar G h₂ st₃ 4
  have hst₀_f0 : st₀.fVal 0 = 100 := by simpa [st₀, h₂] using hh0
  have hstep0 : AStarStep G h₂ 4 st₀ st₁ := by
    refine ⟨by simp [st₀], 0, by simp [st₀], by rw [hst₀_f0]; simp, ?_, rfl⟩
    intro v _
    by_cases hv : v = 0
    · subst hv; exact le_rfl
    · rw [AStarState.init_fVal_of_ne _ hv]; exact le_top
  have hstep0_uniq : ∀ st', AStarStep G h₂ 4 st₀ st' → st' = st₁ := by
    rintro st' ⟨_, i, _, hi_fin, _, rfl⟩
    by_cases hi : i = 0
    · subst hi; rfl
    · exact absurd (AStarState.init_fVal_of_ne _ hi) hi_fin
  have hst₁_vis : (st₁.visited : Set (Fin 5)) = {0} := by
    ext x
    simp only [Finset.mem_coe, Set.mem_singleton_iff, st₁, mem_visited_relaxAStar, st₀,
      AStarState.init_visited, Finset.notMem_empty, or_false]
  have hst₁_g1 : st₁.gVal 1 = 10 := by
    have hr := relaxAStar_of_improve G h₂ st₀ (show G.weight 0 1 = some 10 from rfl)
      (by simp [mem_visited_relaxAStar, st₀])
      (by rw [AStarState.init_gVal_self, AStarState.init_gVal_of_ne _ (by decide)]; simp)
    simpa [st₁, st₀] using hr.1
  have hst₁_f1 : st₁.fVal 1 = 1011 := by
    have hr := relaxAStar_of_improve G h₂ st₀ (show G.weight 0 1 = some 10 from rfl)
      (by simp [mem_visited_relaxAStar, st₀])
      (by rw [AStarState.init_gVal_self, AStarState.init_gVal_of_ne _ (by decide)]; simp)
    change (relaxAStar G h₂ st₀ 0).fVal 1 = 1011
    rw [hr.2.1, AStarState.init_gVal_self, zero_add]
    change (10 : ℝ≥0∞) + h₂ (st₁.visited : Set (Fin 5)) 1 = 1011
    rw [hst₁_vis]
    dsimp only [h₂, G, pos]
    rw [hh1]; norm_num
  have hst₁_g2 : st₁.gVal 2 = 12 := by
    have hr := relaxAStar_of_improve G h₂ st₀ (show G.weight 0 2 = some 12 from rfl)
      (by simp [mem_visited_relaxAStar, st₀])
      (by rw [AStarState.init_gVal_self, AStarState.init_gVal_of_ne _ (by decide)]; simp)
    simpa [st₁, st₀] using hr.1
  have hst₁_f2 : st₁.fVal 2 = 103 := by
    have hr := relaxAStar_of_improve G h₂ st₀ (show G.weight 0 2 = some 12 from rfl)
      (by simp [mem_visited_relaxAStar, st₀])
      (by rw [AStarState.init_gVal_self, AStarState.init_gVal_of_ne _ (by decide)]; simp)
    change (relaxAStar G h₂ st₀ 0).fVal 2 = 103
    rw [hr.2.1, AStarState.init_gVal_self, zero_add]
    change (12 : ℝ≥0∞) + h₂ (st₁.visited : Set (Fin 5)) 2 = 103
    rw [hst₁_vis]
    dsimp only [h₂, G, pos]
    rw [hh2]; norm_num
  have hst₁_g3 : st₁.gVal 3 = ⊤ := by
    have hr := relaxAStar_of_not_improve G h₂ st₀ (i := 0) (j := 3) (fun _ hw => by cases hw)
    rw [hr.1]; exact AStarState.init_gVal_of_ne _ (by decide)
  have hst₁_f3 : st₁.fVal 3 = ⊤ := by
    have hr := relaxAStar_of_not_improve G h₂ st₀ (i := 0) (j := 3) (fun _ hw => by cases hw)
    rw [hr.2.1]; exact AStarState.init_fVal_of_ne _ (by decide)
  have hst₁_g4 : st₁.gVal 4 = ⊤ := by
    have hr := relaxAStar_of_not_improve G h₂ st₀ (i := 0) (j := 4) (fun _ hw => by cases hw)
    rw [hr.1]; exact AStarState.init_gVal_of_ne _ (by decide)
  have hst₁_f4 : st₁.fVal 4 = ⊤ := by
    have hr := relaxAStar_of_not_improve G h₂ st₀ (i := 0) (j := 4) (fun _ hw => by cases hw)
    rw [hr.2.1]; exact AStarState.init_fVal_of_ne _ (by decide)
  have hstep1 : AStarStep G h₂ 4 st₁ st₂ := by
    refine ⟨by simp [st₁, mem_visited_relaxAStar, st₀], 2,
      by simp [st₁, mem_visited_relaxAStar, st₀], by rw [hst₁_f2]; simp, ?_, rfl⟩
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> intro hv
    · exact (hv (by simp [st₁, mem_visited_relaxAStar])).elim
    · rw [hst₁_f2, hst₁_f1]; norm_num
    · exact le_rfl
    · rw [hst₁_f3]; exact le_top
    · rw [hst₁_f4]; exact le_top
  have hstep1_uniq : ∀ st', AStarStep G h₂ 4 st₁ st' → st' = st₂ := by
    rintro st' ⟨_, i, hi_vis, hi_fin, hi_min, hst'⟩
    subst hst'
    revert hi_vis hi_fin hi_min
    revert i
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> intro hi_vis hi_fin hi_min
    · exact (hi_vis (by simp [st₁, mem_visited_relaxAStar])).elim
    · have hle := hi_min 2 (by simp [st₁, mem_visited_relaxAStar, st₀])
      rw [hst₁_f1, hst₁_f2] at hle
      exact absurd hle (by norm_num)
    · rfl
    · exact (hi_fin hst₁_f3).elim
    · exact (hi_fin hst₁_f4).elim
  have hst₂_vis : (st₂.visited : Set (Fin 5)) = {0, 2} := by
    ext x
    simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff, st₂,
      mem_visited_relaxAStar, st₁, st₀, AStarState.init_visited, Finset.notMem_empty, or_false]
    tauto
  have hst₂_g1 : st₂.gVal 1 = 10 := by
    have hr := relaxAStar_of_not_improve G h₂ st₁ (i := 2) (j := 1) (fun c hw => by
      cases hw; right; rw [hst₁_g1, hst₁_g2]; norm_num)
    rw [hr.1, hst₁_g1]
  have hst₂_f1 : st₂.fVal 1 = 1011 := by
    have hr := relaxAStar_of_not_improve G h₂ st₁ (i := 2) (j := 1) (fun c hw => by
      cases hw; right; rw [hst₁_g1, hst₁_g2]; norm_num)
    rw [hr.2.1, hst₁_f1]
  have hst₂_g3 : st₂.gVal 3 = ⊤ := by
    have hr := relaxAStar_of_not_improve G h₂ st₁ (i := 2) (j := 3) (fun _ hw => by cases hw)
    rw [hr.1, hst₁_g3]
  have hst₂_f3 : st₂.fVal 3 = ⊤ := by
    have hr := relaxAStar_of_not_improve G h₂ st₁ (i := 2) (j := 3) (fun _ hw => by cases hw)
    rw [hr.2.1, hst₁_f3]
  have hst₂_g4 : st₂.gVal 4 = 1012 := by
    have hr := relaxAStar_of_improve G h₂ st₁ (show G.weight 2 4 = some 1000 from rfl)
      (by simp [mem_visited_relaxAStar, st₁, st₀])
      (by rw [hst₁_g2, hst₁_g4]; simp)
    rw [show st₂.gVal 4 = _ from hr.1, hst₁_g2]
    norm_num
  have hst₂_f4 : st₂.fVal 4 = 1012 := by
    have hr := relaxAStar_of_improve G h₂ st₁ (show G.weight 2 4 = some 1000 from rfl)
      (by simp [mem_visited_relaxAStar, st₁, st₀])
      (by rw [hst₁_g2, hst₁_g4]; simp)
    have hf := hr.2.1
    change st₂.fVal 4 = st₁.gVal 2 + (1000 : ℝ≥0∞) + h₂ (st₂.visited : Set (Fin 5)) 4 at hf
    rw [hf, hst₁_g2, hst₂_vis]
    dsimp only [h₂, G, pos]
    rw [hh4]; norm_num
  have hstep2 : AStarStep G h₂ 4 st₂ st₃ := by
    refine ⟨by simp [st₂, mem_visited_relaxAStar, st₁, st₀], 1,
      by simp [st₂, mem_visited_relaxAStar, st₁, st₀], by rw [hst₂_f1]; simp, ?_, rfl⟩
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> intro hv
    · exact (hv (by simp [st₂, mem_visited_relaxAStar, st₁])).elim
    · exact le_rfl
    · exact (hv (by simp [st₂, mem_visited_relaxAStar])).elim
    · rw [hst₂_f3]; exact le_top
    · rw [hst₂_f1, hst₂_f4]; norm_num
  have hstep2_uniq : ∀ st', AStarStep G h₂ 4 st₂ st' → st' = st₃ := by
    rintro st' ⟨_, i, hi_vis, hi_fin, hi_min, hst'⟩
    subst hst'
    revert hi_vis hi_fin hi_min
    revert i
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> intro hi_vis hi_fin hi_min
    · exact (hi_vis (by simp [st₂, mem_visited_relaxAStar, st₁])).elim
    · rfl
    · exact (hi_vis (by simp [st₂, mem_visited_relaxAStar])).elim
    · exact (hi_fin hst₂_f3).elim
    · have hle := hi_min 1 (by simp [st₂, mem_visited_relaxAStar, st₁, st₀])
      rw [hst₂_f4, hst₂_f1] at hle
      exact absurd hle (by norm_num)
  have hst₃_vis : (st₃.visited : Set (Fin 5)) = {0, 2, 1} := by
    ext x
    simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff, st₃,
      mem_visited_relaxAStar, st₂, st₁, st₀, AStarState.init_visited, Finset.notMem_empty, or_false]
    tauto
  have hst₃_f3 : st₃.fVal 3 = ⊤ := by
    have hr := relaxAStar_of_improve G h₂ st₂ (show G.weight 1 3 = some 89 from rfl)
      (by simp [mem_visited_relaxAStar, st₂, st₁, st₀])
      (by rw [hst₂_g1, hst₂_g3]; simp)
    have hf := hr.2.1
    change st₃.fVal 3 = st₂.gVal 1 + (89 : ℝ≥0∞) + h₂ (st₃.visited : Set (Fin 5)) 3 at hf
    rw [hf, hst₃_vis]
    dsimp only [h₂, G, pos]
    rw [hh3, add_top]
  have hst₃_g4 : st₃.gVal 4 = 1012 := by
    have hr := relaxAStar_of_not_improve G h₂ st₂ (i := 1) (j := 4) (fun _ hw => by cases hw)
    rw [hr.1, hst₂_g4]
  have hst₃_f4 : st₃.fVal 4 = 1012 := by
    have hr := relaxAStar_of_not_improve G h₂ st₂ (i := 1) (j := 4) (fun _ hw => by cases hw)
    rw [hr.2.1, hst₂_f4]
  have hstep3 : AStarStep G h₂ 4 st₃ st₄ := by
    refine ⟨by simp [st₃, mem_visited_relaxAStar, st₂, st₁, st₀], 4,
      by simp [st₃, mem_visited_relaxAStar, st₂, st₁, st₀], by rw [hst₃_f4]; simp, ?_, rfl⟩
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> intro hv
    · exact (hv (by simp [st₃, mem_visited_relaxAStar, st₂, st₁])).elim
    · exact (hv (by simp [st₃, mem_visited_relaxAStar])).elim
    · exact (hv (by simp [st₃, mem_visited_relaxAStar, st₂])).elim
    · rw [hst₃_f3]; exact le_top
    · exact le_rfl
  have hstep3_uniq : ∀ st', AStarStep G h₂ 4 st₃ st' → st' = st₄ := by
    rintro st' ⟨_, i, hi_vis, hi_fin, hi_min, hst'⟩
    subst hst'
    revert hi_vis hi_fin hi_min
    revert i
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> intro hi_vis hi_fin _
    · exact (hi_vis (by simp [st₃, mem_visited_relaxAStar, st₂, st₁])).elim
    · exact (hi_vis (by simp [st₃, mem_visited_relaxAStar])).elim
    · exact (hi_vis (by simp [st₃, mem_visited_relaxAStar, st₂])).elim
    · exact (hi_fin hst₃_f3).elim
    · rfl
  have hst₄_vis4 : (4 : Fin 5) ∈ st₄.visited := by simp [st₄, mem_visited_relaxAStar]
  have hst₄_g4 : st₄.gVal 4 = 1012 := by
    rw [relaxAStar_gVal_of_mem_visited G h₂ st₃ 4 4 (Or.inl rfl), hst₃_g4]
  have htrace_full : AStarTrace G h₂ 4 st₀ st₄ :=
    (((Relation.ReflTransGen.refl.tail hstep0).tail hstep1).tail hstep2).tail hstep3
  refine ⟨hundir, hmet, hpos, road_optDist, ⟨st₄, htrace_full, Or.inl hst₄_vis4⟩, ?_⟩
  intro st htr hterm
  have hnot0 : ¬ AStarTerminal 4 st₀ := by
    rintro (h4 | htop)
    · simp [st₀] at h4
    · exact (by rw [hst₀_f0]; simp : st₀.fVal 0 ≠ ⊤) (htop 0 (by simp [st₀]))
  have hnot1 : ¬ AStarTerminal 4 st₁ := by
    rintro (h4 | htop)
    · simp [st₁, mem_visited_relaxAStar, st₀] at h4
    · exact (by rw [hst₁_f2]; simp : st₁.fVal 2 ≠ ⊤)
        (htop 2 (by simp [st₁, mem_visited_relaxAStar, st₀]))
  have hnot2 : ¬ AStarTerminal 4 st₂ := by
    rintro (h4 | htop)
    · simp [st₂, mem_visited_relaxAStar, st₁, st₀] at h4
    · exact (by rw [hst₂_f1]; simp : st₂.fVal 1 ≠ ⊤)
        (htop 1 (by simp [st₂, mem_visited_relaxAStar, st₁, st₀]))
  have hnot3 : ¬ AStarTerminal 4 st₃ := by
    rintro (h4 | htop)
    · simp [st₃, mem_visited_relaxAStar, st₂, st₁, st₀] at h4
    · exact (by rw [hst₃_f4]; simp : st₃.fVal 4 ≠ ⊤)
        (htop 4 (by simp [st₃, mem_visited_relaxAStar, st₂, st₁, st₀]))
  have hst_eq : st = st₄ := by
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
          exact deterministic_terminal_of_steps hstep3_uniq hnot3 (Or.inl hst₄_vis4) st htr3 hterm
  subst hst_eq
  refine ⟨hst₄_vis4, hst₄_g4, ?_⟩
  rw [road_optDist, hst₄_g4]
  norm_num

/-! ### Disproof 4b: Even Static `X = ∅` Still Fails Algorithm 2 Without Reopening -/

private theorem road_h2_static_vals :
    let h₀ := WeightedDigraph.euclideanHeuristic roadCounterexamplePos 4
    twoStepLookAhead roadCounterexampleGraph h₀ ∅ 4 0 = 100 ∧
    twoStepLookAhead roadCounterexampleGraph h₀ ∅ 4 1 = 111 ∧
    twoStepLookAhead roadCounterexampleGraph h₀ ∅ 4 2 = 91 ∧
    twoStepLookAhead roadCounterexampleGraph h₀ ∅ 4 3 = 179 ∧
    twoStepLookAhead roadCounterexampleGraph h₀ ∅ 4 4 = 0 := by
  intro h₀
  have hvals : h₀ 0 = 100 ∧ h₀ 1 = 90 ∧ h₀ 2 = 89 ∧ h₀ 3 = 1 ∧ h₀ 4 = 0 := road_euclid_val
  rcases hvals with ⟨hd0, hd1, hd2, hd3, hd4⟩
  refine ⟨road_h2_vals.1, ?_, ?_, ?_, twoStepLookAhead_self _ _ _ _⟩
  · -- `h₂(∅, 1) = 111` (`1 → 0 → 2`: `10 + 12 + 89 = 111`)
    apply le_antisymm
    · have hle := twoStepLookAhead_le_two_step roadCounterexampleGraph h₀ (X := ∅) (t := 4)
        (n := 1) (n₁ := 0) (n₂ := 2) (by decide) (by decide) (by decide) (Set.notMem_empty _)
        (rfl : roadCounterexampleGraph.weight 1 0 = some 10) (by decide) (by decide)
        (Set.notMem_empty _) (rfl : roadCounterexampleGraph.weight 0 2 = some 12)
      rw [hd2] at hle
      exact hle.trans (by norm_num)
    · refine le_twoStepLookAhead roadCounterexampleGraph h₀ (by decide)
        (fun _ _ hw => by cases hw) ?_
      intro n₁ _ _ _ c₁ hw₁ n₂ hn₂1 _ _ c₂ hw₂
      fin_cases n₁ <;> cases hw₁
      · fin_cases n₂ <;> cases hw₂
        · exact (hn₂1 rfl).elim
        · change (111 : ℝ≥0∞) ≤ (10 : ℝ≥0∞) + 12 + h₀ 2; rw [hd2]; norm_num
      · fin_cases n₂ <;> cases hw₂
        · change (111 : ℝ≥0∞) ≤ (1 : ℝ≥0∞) + 12 + h₀ 0; rw [hd0]; norm_num
        · exact (hn₂1 rfl).elim
        · change (111 : ℝ≥0∞) ≤ (1 : ℝ≥0∞) + 1000 + h₀ 4; rw [hd4]; norm_num
      · fin_cases n₂ <;> cases hw₂
        exact (hn₂1 rfl).elim
  · -- `h₂(∅, 2) = 91` (`2 → 1 → 3`: `1 + 89 + 1 = 91`)
    apply le_antisymm
    · rw [twoStepLookAhead_eq_lookAhead_two _ 4 hd4, ← road_h2_vals.2.2.1,
        twoStepLookAhead_eq_lookAhead_two _ 4 hd4]
      exact lookAhead_mono_visited _ _ (Set.empty_subset _) 2 4 2
    · refine le_twoStepLookAhead roadCounterexampleGraph h₀ (by decide)
        (fun c₁ _ hw => by cases hw; norm_num) ?_
      intro n₁ _ hn₁t _ c₁ hw₁ n₂ hn₂2 _ _ c₂ hw₂
      fin_cases n₁ <;> cases hw₁
      · fin_cases n₂ <;> cases hw₂
        · change (91 : ℝ≥0∞) ≤ (12 : ℝ≥0∞) + 10 + h₀ 1; rw [hd1]; norm_num
        · exact (hn₂2 rfl).elim
      · fin_cases n₂ <;> cases hw₂
        · change (91 : ℝ≥0∞) ≤ (1 : ℝ≥0∞) + 10 + h₀ 0; rw [hd0]; norm_num
        · exact (hn₂2 rfl).elim
        · change (91 : ℝ≥0∞) ≤ (1 : ℝ≥0∞) + 89 + h₀ 3; rw [hd3]; norm_num
      · exact (hn₁t rfl).elim
  · -- `h₂(∅, 3) = 179` (`3 → 1 → 2`: `89 + 1 + 89 = 179`)
    apply le_antisymm
    · have hle := twoStepLookAhead_le_two_step roadCounterexampleGraph h₀ (X := ∅) (t := 4)
        (n := 3) (n₁ := 1) (n₂ := 2) (by decide) (by decide) (by decide) (Set.notMem_empty _)
        (rfl : roadCounterexampleGraph.weight 3 1 = some 89) (by decide) (by decide)
        (Set.notMem_empty _) (rfl : roadCounterexampleGraph.weight 1 2 = some 1)
      rw [hd2] at hle
      exact hle.trans (by norm_num)
    · refine le_twoStepLookAhead roadCounterexampleGraph h₀ (by decide)
        (fun _ _ hw => by cases hw) ?_
      intro n₁ _ _ _ c₁ hw₁ n₂ hn₂3 _ _ c₂ hw₂
      fin_cases n₁ <;> cases hw₁
      fin_cases n₂ <;> cases hw₂
      · change (179 : ℝ≥0∞) ≤ (89 : ℝ≥0∞) + 10 + h₀ 0; rw [hd0]; norm_num
      · change (179 : ℝ≥0∞) ≤ (89 : ℝ≥0∞) + 1 + h₀ 2; rw [hd2]; norm_num
      · exact (hn₂3 rfl).elim

/-- **Disproof 4b**: even when the visited exclusion set is dropped (`X = ∅`, restoring full
admissibility of `h₂`), Algorithm 2 (without node reopening) on `roadCounterexampleGraph` still
terminates with `g(4) = 1012 > 1011 = optDist 0 4`, demonstrating that node reopening is also
necessary for `k ≥ 2`. -/
theorem astar_twoStepLookAhead_static_suboptimal_road_network :
    let G := roadCounterexampleGraph
    let pos := roadCounterexamplePos
    let h₂s : Set (Fin 5) → Fin 5 → ℝ≥0∞ :=
      fun _ => twoStepLookAhead G (WeightedDigraph.euclideanHeuristic pos 4) ∅ 4
    G.IsAdmissible 4 (h₂s ∅) ∧
    (∃ st, AStarTrace G h₂s 4 (AStarState.init h₂s 0) st ∧ AStarTerminal 4 st) ∧
    (∀ st, AStarTrace G h₂s 4 (AStarState.init h₂s 0) st → AStarTerminal 4 st →
      4 ∈ st.visited ∧ st.gVal 4 = 1012 ∧ G.optDist 0 4 < st.gVal 4) := by
  intro G pos h₂s
  have hadm : G.IsAdmissible 4 (h₂s ∅) := by
    intro n
    dsimp only [h₂s]
    rw [twoStepLookAhead_eq_lookAhead_two G 4 (WeightedDigraph.euclideanHeuristic_self pos 4)]
    exact isAdmissible_lookAhead_empty_euclidean road_standing.2.1 2 4 n
  obtain ⟨hh0, hh1, hh2, hh3, hh4⟩ := road_h2_static_vals
  -- Deterministic 5-step execution: `0 → 2 → 1 → 3 → 4`.
  let st₀ := AStarState.init h₂s 0
  let st₁ := relaxAStar G h₂s st₀ 0
  let st₂ := relaxAStar G h₂s st₁ 2
  let st₃ := relaxAStar G h₂s st₂ 1
  let st₄ := relaxAStar G h₂s st₃ 3
  let st₅ := relaxAStar G h₂s st₄ 4
  have hst₀_f0 : st₀.fVal 0 = 100 := by simpa [st₀, h₂s] using hh0
  have hstep0 : AStarStep G h₂s 4 st₀ st₁ := by
    refine ⟨by simp [st₀], 0, by simp [st₀], by rw [hst₀_f0]; simp, ?_, rfl⟩
    intro v _
    by_cases hv : v = 0
    · subst hv; exact le_rfl
    · rw [AStarState.init_fVal_of_ne _ hv]; exact le_top
  have hstep0_uniq : ∀ st', AStarStep G h₂s 4 st₀ st' → st' = st₁ := by
    rintro st' ⟨_, i, _, hi_fin, _, rfl⟩
    by_cases hi : i = 0
    · subst hi; rfl
    · exact absurd (AStarState.init_fVal_of_ne _ hi) hi_fin
  have hst₁_g1 : st₁.gVal 1 = 10 := by
    have hr := relaxAStar_of_improve G h₂s st₀ (show G.weight 0 1 = some 10 from rfl)
      (by simp [mem_visited_relaxAStar, st₀])
      (by rw [AStarState.init_gVal_self, AStarState.init_gVal_of_ne _ (by decide)]; simp)
    simpa [st₁, st₀] using hr.1
  have hst₁_f1 : st₁.fVal 1 = 121 := by
    have hr := relaxAStar_of_improve G h₂s st₀ (show G.weight 0 1 = some 10 from rfl)
      (by simp [mem_visited_relaxAStar, st₀])
      (by rw [AStarState.init_gVal_self, AStarState.init_gVal_of_ne _ (by decide)]; simp)
    change (relaxAStar G h₂s st₀ 0).fVal 1 = 121
    rw [hr.2.1, AStarState.init_gVal_self, zero_add]
    dsimp only [h₂s, G, pos]
    rw [hh1]; norm_num
  have hst₁_g2 : st₁.gVal 2 = 12 := by
    have hr := relaxAStar_of_improve G h₂s st₀ (show G.weight 0 2 = some 12 from rfl)
      (by simp [mem_visited_relaxAStar, st₀])
      (by rw [AStarState.init_gVal_self, AStarState.init_gVal_of_ne _ (by decide)]; simp)
    simpa [st₁, st₀] using hr.1
  have hst₁_f2 : st₁.fVal 2 = 103 := by
    have hr := relaxAStar_of_improve G h₂s st₀ (show G.weight 0 2 = some 12 from rfl)
      (by simp [mem_visited_relaxAStar, st₀])
      (by rw [AStarState.init_gVal_self, AStarState.init_gVal_of_ne _ (by decide)]; simp)
    change (relaxAStar G h₂s st₀ 0).fVal 2 = 103
    rw [hr.2.1, AStarState.init_gVal_self, zero_add]
    dsimp only [h₂s, G, pos]
    rw [hh2]; norm_num
  have hst₁_g3 : st₁.gVal 3 = ⊤ := by
    have hr := relaxAStar_of_not_improve G h₂s st₀ (i := 0) (j := 3) (fun _ hw => by cases hw)
    rw [hr.1]; exact AStarState.init_gVal_of_ne _ (by decide)
  have hst₁_f3 : st₁.fVal 3 = ⊤ := by
    have hr := relaxAStar_of_not_improve G h₂s st₀ (i := 0) (j := 3) (fun _ hw => by cases hw)
    rw [hr.2.1]; exact AStarState.init_fVal_of_ne _ (by decide)
  have hst₁_g4 : st₁.gVal 4 = ⊤ := by
    have hr := relaxAStar_of_not_improve G h₂s st₀ (i := 0) (j := 4) (fun _ hw => by cases hw)
    rw [hr.1]; exact AStarState.init_gVal_of_ne _ (by decide)
  have hst₁_f4 : st₁.fVal 4 = ⊤ := by
    have hr := relaxAStar_of_not_improve G h₂s st₀ (i := 0) (j := 4) (fun _ hw => by cases hw)
    rw [hr.2.1]; exact AStarState.init_fVal_of_ne _ (by decide)
  have hstep1 : AStarStep G h₂s 4 st₁ st₂ := by
    refine ⟨by simp [st₁, mem_visited_relaxAStar, st₀], 2,
      by simp [st₁, mem_visited_relaxAStar, st₀], by rw [hst₁_f2]; simp, ?_, rfl⟩
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> intro hv
    · exact (hv (by simp [st₁, mem_visited_relaxAStar])).elim
    · rw [hst₁_f2, hst₁_f1]; norm_num
    · exact le_rfl
    · rw [hst₁_f3]; exact le_top
    · rw [hst₁_f4]; exact le_top
  have hstep1_uniq : ∀ st', AStarStep G h₂s 4 st₁ st' → st' = st₂ := by
    rintro st' ⟨_, i, hi_vis, hi_fin, hi_min, hst'⟩
    subst hst'
    revert hi_vis hi_fin hi_min
    revert i
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> intro hi_vis hi_fin hi_min
    · exact (hi_vis (by simp [st₁, mem_visited_relaxAStar])).elim
    · have hle := hi_min 2 (by simp [st₁, mem_visited_relaxAStar, st₀])
      rw [hst₁_f1, hst₁_f2] at hle; exact absurd hle (by norm_num)
    · rfl
    · exact (hi_fin hst₁_f3).elim
    · exact (hi_fin hst₁_f4).elim
  have hst₂_g1 : st₂.gVal 1 = 10 := by
    have hr := relaxAStar_of_not_improve G h₂s st₁ (i := 2) (j := 1) (fun _ hw => by
      cases hw; right; rw [hst₁_g1, hst₁_g2]; norm_num)
    rw [hr.1, hst₁_g1]
  have hst₂_f1 : st₂.fVal 1 = 121 := by
    have hr := relaxAStar_of_not_improve G h₂s st₁ (i := 2) (j := 1) (fun _ hw => by
      cases hw; right; rw [hst₁_g1, hst₁_g2]; norm_num)
    rw [hr.2.1, hst₁_f1]
  have hst₂_g3 : st₂.gVal 3 = ⊤ := by
    have hr := relaxAStar_of_not_improve G h₂s st₁ (i := 2) (j := 3) (fun _ hw => by cases hw)
    rw [hr.1, hst₁_g3]
  have hst₂_f3 : st₂.fVal 3 = ⊤ := by
    have hr := relaxAStar_of_not_improve G h₂s st₁ (i := 2) (j := 3) (fun _ hw => by cases hw)
    rw [hr.2.1, hst₁_f3]
  have hst₂_g4 : st₂.gVal 4 = 1012 := by
    have hr := relaxAStar_of_improve G h₂s st₁ (show G.weight 2 4 = some 1000 from rfl)
      (by simp [mem_visited_relaxAStar, st₁, st₀]) (by rw [hst₁_g2, hst₁_g4]; simp)
    rw [show st₂.gVal 4 = _ from hr.1, hst₁_g2]; norm_num
  have hst₂_f4 : st₂.fVal 4 = 1012 := by
    have hr := relaxAStar_of_improve G h₂s st₁ (show G.weight 2 4 = some 1000 from rfl)
      (by simp [mem_visited_relaxAStar, st₁, st₀]) (by rw [hst₁_g2, hst₁_g4]; simp)
    have hf := hr.2.1
    change st₂.fVal 4 = st₁.gVal 2 + (1000 : ℝ≥0∞) + h₂s (st₂.visited : Set (Fin 5)) 4 at hf
    rw [hf, hst₁_g2]; dsimp only [h₂s, G, pos]; rw [hh4]; norm_num
  have hstep2 : AStarStep G h₂s 4 st₂ st₃ := by
    refine ⟨by simp [st₂, mem_visited_relaxAStar, st₁, st₀], 1,
      by simp [st₂, mem_visited_relaxAStar, st₁, st₀], by rw [hst₂_f1]; simp, ?_, rfl⟩
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> intro hv
    · exact (hv (by simp [st₂, mem_visited_relaxAStar, st₁])).elim
    · exact le_rfl
    · exact (hv (by simp [st₂, mem_visited_relaxAStar])).elim
    · rw [hst₂_f3]; exact le_top
    · rw [hst₂_f1, hst₂_f4]; norm_num
  have hstep2_uniq : ∀ st', AStarStep G h₂s 4 st₂ st' → st' = st₃ := by
    rintro st' ⟨_, i, hi_vis, hi_fin, hi_min, hst'⟩
    subst hst'
    revert hi_vis hi_fin hi_min
    revert i
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> intro hi_vis hi_fin hi_min
    · exact (hi_vis (by simp [st₂, mem_visited_relaxAStar, st₁])).elim
    · rfl
    · exact (hi_vis (by simp [st₂, mem_visited_relaxAStar])).elim
    · exact (hi_fin hst₂_f3).elim
    · have hle := hi_min 1 (by simp [st₂, mem_visited_relaxAStar, st₁, st₀])
      rw [hst₂_f4, hst₂_f1] at hle; exact absurd hle (by norm_num)
  have hst₃_f3 : st₃.fVal 3 = 278 := by
    have hr := relaxAStar_of_improve G h₂s st₂ (show G.weight 1 3 = some 89 from rfl)
      (by simp [mem_visited_relaxAStar, st₂, st₁, st₀]) (by rw [hst₂_g1, hst₂_g3]; simp)
    have hf := hr.2.1
    change st₃.fVal 3 = st₂.gVal 1 + (89 : ℝ≥0∞) + h₂s (st₃.visited : Set (Fin 5)) 3 at hf
    rw [hf, hst₂_g1]; dsimp only [h₂s, G, pos]; rw [hh3]; norm_num
  have hst₃_g4 : st₃.gVal 4 = 1012 := by
    have hr := relaxAStar_of_not_improve G h₂s st₂ (i := 1) (j := 4) (fun _ hw => by cases hw)
    rw [hr.1, hst₂_g4]
  have hst₃_f4 : st₃.fVal 4 = 1012 := by
    have hr := relaxAStar_of_not_improve G h₂s st₂ (i := 1) (j := 4) (fun _ hw => by cases hw)
    rw [hr.2.1, hst₂_f4]
  have hstep3 : AStarStep G h₂s 4 st₃ st₄ := by
    refine ⟨by simp [st₃, mem_visited_relaxAStar, st₂, st₁, st₀], 3,
      by simp [st₃, mem_visited_relaxAStar, st₂, st₁, st₀], by rw [hst₃_f3]; simp, ?_, rfl⟩
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> intro hv
    · exact (hv (by simp [st₃, mem_visited_relaxAStar, st₂, st₁])).elim
    · exact (hv (by simp [st₃, mem_visited_relaxAStar])).elim
    · exact (hv (by simp [st₃, mem_visited_relaxAStar, st₂])).elim
    · exact le_rfl
    · rw [hst₃_f3, hst₃_f4]; norm_num
  have hstep3_uniq : ∀ st', AStarStep G h₂s 4 st₃ st' → st' = st₄ := by
    rintro st' ⟨_, i, hi_vis, hi_fin, hi_min, hst'⟩
    subst hst'
    revert hi_vis hi_fin hi_min
    revert i
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> intro hi_vis _ hi_min
    · exact (hi_vis (by simp [st₃, mem_visited_relaxAStar, st₂, st₁])).elim
    · exact (hi_vis (by simp [st₃, mem_visited_relaxAStar])).elim
    · exact (hi_vis (by simp [st₃, mem_visited_relaxAStar, st₂])).elim
    · rfl
    · have hle := hi_min 3 (by simp [st₃, mem_visited_relaxAStar, st₂, st₁, st₀])
      rw [hst₃_f4, hst₃_f3] at hle; exact absurd hle (by norm_num)
  have hst₄_g4 : st₄.gVal 4 = 1012 := by
    have hr := relaxAStar_of_not_improve G h₂s st₃ (i := 3) (j := 4) (fun _ hw => by cases hw)
    rw [hr.1, hst₃_g4]
  have hst₄_f4 : st₄.fVal 4 = 1012 := by
    have hr := relaxAStar_of_not_improve G h₂s st₃ (i := 3) (j := 4) (fun _ hw => by cases hw)
    rw [hr.2.1, hst₃_f4]
  have hstep4 : AStarStep G h₂s 4 st₄ st₅ := by
    refine ⟨by simp [st₄, mem_visited_relaxAStar, st₃, st₂, st₁, st₀], 4,
      by simp [st₄, mem_visited_relaxAStar, st₃, st₂, st₁, st₀], by rw [hst₄_f4]; simp, ?_, rfl⟩
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> intro hv
    · exact (hv (by simp [st₄, mem_visited_relaxAStar, st₃, st₂, st₁])).elim
    · exact (hv (by simp [st₄, mem_visited_relaxAStar, st₃])).elim
    · exact (hv (by simp [st₄, mem_visited_relaxAStar, st₃, st₂])).elim
    · exact (hv (by simp [st₄, mem_visited_relaxAStar])).elim
    · exact le_rfl
  have hstep4_uniq : ∀ st', AStarStep G h₂s 4 st₄ st' → st' = st₅ := by
    rintro st' ⟨_, i, hi_vis, hi_fin, hi_min, hst'⟩
    subst hst'
    revert hi_vis hi_fin hi_min
    revert i
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> intro hi_vis _ _
    · exact (hi_vis (by simp [st₄, mem_visited_relaxAStar, st₃, st₂, st₁])).elim
    · exact (hi_vis (by simp [st₄, mem_visited_relaxAStar, st₃])).elim
    · exact (hi_vis (by simp [st₄, mem_visited_relaxAStar, st₃, st₂])).elim
    · exact (hi_vis (by simp [st₄, mem_visited_relaxAStar])).elim
    · rfl
  have hst₅_vis4 : (4 : Fin 5) ∈ st₅.visited := by simp [st₅, mem_visited_relaxAStar]
  have hst₅_g4 : st₅.gVal 4 = 1012 := by
    rw [relaxAStar_gVal_of_mem_visited G h₂s st₄ 4 4 (Or.inl rfl), hst₄_g4]
  have htrace_full : AStarTrace G h₂s 4 st₀ st₅ :=
    ((((Relation.ReflTransGen.refl.tail hstep0).tail hstep1).tail hstep2).tail hstep3).tail hstep4
  refine ⟨hadm, ⟨st₅, htrace_full, Or.inl hst₅_vis4⟩, ?_⟩
  intro st htr hterm
  have hnot0 : ¬ AStarTerminal 4 st₀ := by
    rintro (h4 | htop)
    · simp [st₀] at h4
    · exact (by rw [hst₀_f0]; simp : st₀.fVal 0 ≠ ⊤) (htop 0 (by simp [st₀]))
  have hnot1 : ¬ AStarTerminal 4 st₁ := by
    rintro (h4 | htop)
    · simp [st₁, mem_visited_relaxAStar, st₀] at h4
    · exact (by rw [hst₁_f2]; simp : st₁.fVal 2 ≠ ⊤)
        (htop 2 (by simp [st₁, mem_visited_relaxAStar, st₀]))
  have hnot2 : ¬ AStarTerminal 4 st₂ := by
    rintro (h4 | htop)
    · simp [st₂, mem_visited_relaxAStar, st₁, st₀] at h4
    · exact (by rw [hst₂_f1]; simp : st₂.fVal 1 ≠ ⊤)
        (htop 1 (by simp [st₂, mem_visited_relaxAStar, st₁, st₀]))
  have hnot3 : ¬ AStarTerminal 4 st₃ := by
    rintro (h4 | htop)
    · simp [st₃, mem_visited_relaxAStar, st₂, st₁, st₀] at h4
    · exact (by rw [hst₃_f3]; simp : st₃.fVal 3 ≠ ⊤)
        (htop 3 (by simp [st₃, mem_visited_relaxAStar, st₂, st₁, st₀]))
  have hnot4 : ¬ AStarTerminal 4 st₄ := by
    rintro (h4 | htop)
    · simp [st₄, mem_visited_relaxAStar, st₃, st₂, st₁, st₀] at h4
    · exact (by rw [hst₄_f4]; simp : st₄.fVal 4 ≠ ⊤)
        (htop 4 (by simp [st₄, mem_visited_relaxAStar, st₃, st₂, st₁, st₀]))
  have hst_eq : st = st₅ := by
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
            exact deterministic_terminal_of_steps hstep4_uniq hnot4 (Or.inl hst₅_vis4) st htr4 hterm
  subst hst_eq
  refine ⟨hst₅_vis4, hst₅_g4, ?_⟩
  rw [road_optDist, hst₅_g4]
  norm_num

end Papers.arxiv_2208_00312
