module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayank Singhal, Suman Banerjee,
   "Envy\mbox{-}free Trip Planning in Group Trip Planning Query Problem", arXiv:2207.07836,
   https://arxiv.org/abs/2207.07836. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07836.ExhaustiveSearch
public import Papers.arxiv_2207_07836.GNNApprox
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Witnesses (`arXiv:2207.07836`)

This module constructs concrete, non-degenerate intended-domain witnesses inhabiting the joint
hypotheses of every headline theorem of the formalization:

* `roadNet5`: a connected 5-vertex cyclic road network on `Fin 5` with strictly positive,
  non-uniform edge weights (`1, 2, 3, 4` along the spine `0-1-2-3-4` and `11` on the cycle chord
  `0-4`), whose exact shortest-path distances satisfy `shortestPathDist roadNet5 u v =
  |coord5 u - coord5 v|`.
* `witness_feasible_theorem2`: a feasible `k = 2, b = 2` instance on `roadNet5` with threshold
  `D = 5` where the unconstrained GTP optimum `(0, 1)` (aggregated distance `17`, envy gap `15`)
  fails envy-freeness while `(2, 4)` (aggregated distance `37`, envy gap `1`) is strictly optimal
  among feasible trips (`(0, 4)` has aggregated distance `43`, envy gap `5`), witnessing
  `exhaustiveSearch_correct` (Theorem 2).
* `witness_infeasible_surrogate`: the same instance with threshold `D = 0`, where the feasible
  set is empty and `minMaxEnvyDiff = 1`, witnessing `exhaustiveSearch_infeasible_minAdditionalDist`
  (Eq. `Eq:3`) with strictly positive `ε = 1`.
* `witness_gnn_theorem3`: a `k = 3, b = 2` instance on `roadNet5` with disjoint nonempty
  categories `{0, 1}`, `{2}`, `{3, 4}` witnessing `gnnApproxM_countQueries_eq`, `gnnApproxM_spec`,
  and `gnnApprox_time_le` / `gnnApprox_space_le` (Theorem 3), plus `FinEnvyFreeGTPInstance` and
  `FinGNNInstance` inhabitation.
* `witness_lemma1_repaired`: a concrete `k = 3, n = 6` witness for `lemma_product_le_div_pow` and
  `lemma_product_attained` (repaired Lemma 1).
-/

public section

namespace Papers.arxiv_2207_07836

open Cslib.FreeM

/-! ### Non-Degenerate 5-Vertex Cyclic Road Network -/

/-- One-dimensional coordinate embedding `0, 1, 3, 6, 10` for the 5-vertex cyclic road network. -/
def coord5 (v : Fin 5) : ℝ :=
  match v with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 6
  | ⟨4, _⟩ => 10

private def adj5 (u v : Fin 5) : Prop :=
  (u.1 + 1 = v.1) ∨ (v.1 + 1 = u.1) ∨ (u.1 = 0 ∧ v.1 = 4) ∨ (u.1 = 4 ∧ v.1 = 0)

private def graph5 : SimpleGraph (Fin 5) where
  Adj := adj5
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

private def weight5Pair (u v : Fin 5) : ℝ :=
  if (u.1 = 0 ∧ v.1 = 4) ∨ (u.1 = 4 ∧ v.1 = 0) then 11 else |coord5 u - coord5 v|

private theorem weight5Pair_symm (u v : Fin 5) : weight5Pair u v = weight5Pair v u := by
  unfold weight5Pair
  by_cases h : (u.1 = 0 ∧ v.1 = 4) ∨ (u.1 = 4 ∧ v.1 = 0)
  · have h' : (v.1 = 0 ∧ u.1 = 4) ∨ (v.1 = 4 ∧ u.1 = 0) := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ ((v.1 = 0 ∧ u.1 = 4) ∨ (v.1 = 4 ∧ u.1 = 0)) := by
      intro h0
      apply h
      rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    simp only [h, h', ↓reduceIte, abs_sub_comm]

private def weight5 : Sym2 (Fin 5) → ℝ :=
  Sym2.lift ⟨weight5Pair, weight5Pair_symm⟩

private theorem coord5_strictMono : ∀ u v : Fin 5, u < v → coord5 u < coord5 v := by
  intro u v h
  fin_cases u <;> fin_cases v <;> simp_all [coord5] <;> norm_num

private theorem abs_coord5_le_weight5 (u v : Fin 5) :
    |coord5 u - coord5 v| ≤ weight5 s(u, v) := by
  change |coord5 u - coord5 v| ≤ weight5Pair u v
  unfold weight5Pair
  split_ifs with h
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hu : u = 0 := Fin.ext h1
      have hv : v = 4 := Fin.ext h2
      rw [hu, hv]
      norm_num [coord5]
    · have hu : u = 4 := Fin.ext h1
      have hv : v = 0 := Fin.ext h2
      rw [hu, hv]
      norm_num [coord5]
  · exact le_rfl

private theorem weight5_pos {u v : Fin 5} (hadj : graph5.Adj u v) : 0 < weight5 s(u, v) := by
  have hne : u ≠ v := graph5.ne_of_adj hadj
  have hlt : 0 < |coord5 u - coord5 v| := by
    rw [abs_pos, sub_ne_zero]
    rcases lt_or_gt_of_ne hne with h | h
    · exact (coord5_strictMono u v h).ne
    · exact (coord5_strictMono v u h).ne'
  exact lt_of_lt_of_le hlt (abs_coord5_le_weight5 u v)

private theorem walkLength_copy {u v u' v' : Fin 5} (p : graph5.Walk u v)
    (hu : u = u') (hv : v = v') :
    SimpleGraph.walkLength weight5 (p.copy hu hv) = SimpleGraph.walkLength weight5 p := by
  subst hu
  subst hv
  rfl

private def spineWalkUp : (a d : ℕ) → (h : a + d < 5) →
    graph5.Walk ⟨a, by omega⟩ ⟨a + d, h⟩
  | _, 0, _ => SimpleGraph.Walk.nil
  | a, d + 1, h =>
    SimpleGraph.Walk.cons (show graph5.Adj ⟨a, by omega⟩ ⟨a + 1, by omega⟩ from Or.inl rfl) <|
      (spineWalkUp (a + 1) d (by omega)).copy rfl (by ext; simp; omega)

private theorem walkLength_spineWalkUp :
    ∀ (a d : ℕ) (h : a + d < 5),
      SimpleGraph.walkLength weight5 (spineWalkUp a d h) =
        coord5 ⟨a + d, h⟩ - coord5 ⟨a, by omega⟩
  | a, 0, h => by simp [spineWalkUp]
  | a, d + 1, h => by
    dsimp only [spineWalkUp]
    rw [SimpleGraph.walkLength_cons, walkLength_copy, walkLength_spineWalkUp (a + 1) d (by omega)]
    have hstep : weight5 s(⟨a, by omega⟩, ⟨a + 1, by omega⟩) =
        coord5 ⟨a + 1, by omega⟩ - coord5 ⟨a, by omega⟩ := by
      change weight5Pair ⟨a, by omega⟩ ⟨a + 1, by omega⟩ = _
      unfold weight5Pair
      have hnot : ¬ ((a = 0 ∧ a + 1 = 4) ∨ (a = 4 ∧ a + 1 = 0)) := by omega
      simp only [hnot, ↓reduceIte]
      have hlt : coord5 ⟨a, by omega⟩ < coord5 ⟨a + 1, by omega⟩ :=
        coord5_strictMono ⟨a, by omega⟩ ⟨a + 1, by omega⟩ (by simp [Fin.lt_def])
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    rw [hstep]
    have heq : (⟨a + 1 + d, by omega⟩ : Fin 5) = ⟨a + (d + 1), h⟩ := by ext; simp; omega
    rw [heq]
    ring

private theorem graph5_connected : graph5.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  rcases le_total u.1 v.1 with hle | hle
  · have h : graph5.Walk u v :=
      (spineWalkUp u.1 (v.1 - u.1) (by omega)).copy (by ext; rfl) (by ext; simp; omega)
    exact ⟨h⟩
  · have h : graph5.Walk u v :=
      ((spineWalkUp v.1 (u.1 - v.1) (by omega)).reverse).copy (by ext; simp; omega) (by ext; rfl)
    exact ⟨h⟩

/-- Concrete connected 5-vertex cyclic road network (`0-1-2-3-4-0`, weights `1, 2, 3, 4, 11`). -/
def roadNet5 : RoadNetwork (Fin 5) where
  graph := graph5
  weight := weight5
  weight_pos _ _ h := weight5_pos h
  connected := graph5_connected

/-- Closed-form shortest-path distance on `roadNet5`: `dist(u, v) = |coord5 u - coord5 v|`. -/
theorem shortestPathDist_roadNet5 (u v : Fin 5) :
    shortestPathDist roadNet5 u v = |coord5 u - coord5 v| := by
  apply le_antisymm
  · rcases le_total u.1 v.1 with hle | hle
    · let p : graph5.Walk u v := (spineWalkUp u.1 (v.1 - u.1) (by omega)).copy
        (by ext; rfl) (by ext; simp; omega)
      have hle_p : shortestPathDist roadNet5 u v ≤ SimpleGraph.walkLength weight5 p :=
        shortestPathDist_le_walkLength roadNet5 p
      have hp_len : SimpleGraph.walkLength weight5 p = coord5 v - coord5 u := by
        dsimp only [p]
        rw [walkLength_copy, walkLength_spineWalkUp u.1 (v.1 - u.1) (by omega)]
        have hu : (⟨u.1, by omega⟩ : Fin 5) = u := by ext; rfl
        have hv : (⟨u.1 + (v.1 - u.1), by omega⟩ : Fin 5) = v := by ext; simp; omega
        rw [hu, hv]
      have hcoord : coord5 u ≤ coord5 v := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [Fin.ext heq]
        · exact (coord5_strictMono u v hlt).le
      rw [hp_len] at hle_p
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hcoord)]
    · let p : graph5.Walk u v := ((spineWalkUp v.1 (u.1 - v.1) (by omega)).reverse).copy
        (by ext; simp; omega) (by ext; rfl)
      have hle_p : shortestPathDist roadNet5 u v ≤ SimpleGraph.walkLength weight5 p :=
        shortestPathDist_le_walkLength roadNet5 p
      have hp_len : SimpleGraph.walkLength weight5 p = coord5 u - coord5 v := by
        dsimp only [p]
        rw [walkLength_copy, SimpleGraph.walkLength_reverse,
          walkLength_spineWalkUp v.1 (u.1 - v.1) (by omega)]
        have hv : (⟨v.1, by omega⟩ : Fin 5) = v := by ext; rfl
        have hu : (⟨v.1 + (u.1 - v.1), by omega⟩ : Fin 5) = u := by ext; simp; omega
        rw [hu, hv]
      have hcoord : coord5 v ≤ coord5 u := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [Fin.ext heq]
        · exact (coord5_strictMono v u hlt).le
      rw [hp_len] at hle_p
      rwa [abs_of_nonneg (sub_nonneg.mpr hcoord)]
  · obtain ⟨p, -, hp⟩ := exists_shortest_path roadNet5 u v
    rw [← hp]
    have hlb : ∀ {a b : Fin 5} (q : graph5.Walk a b),
        |coord5 a - coord5 b| ≤ SimpleGraph.walkLength weight5 q := by
      intro a b q
      induction q with
      | nil => simp
      | @cons x y z _ rest ih =>
        rw [SimpleGraph.walkLength_cons]
        have hstep := abs_coord5_le_weight5 x y
        have htri : |coord5 x - coord5 z| ≤ |coord5 x - coord5 y| + |coord5 y - coord5 z| := by
          simpa only [sub_add_sub_cancel] using
            abs_add_le (coord5 x - coord5 y) (coord5 y - coord5 z)
        linarith
    exact hlb p

/-! ### Witness 1 & 2: Feasible (Theorem 2) and Infeasible (Surrogate Eq. `Eq:3`) Instances -/

/-- Base `k = 2, b = 2` GTP instance on `roadNet5`: categories `V₀ = {0, 2}`, `V₁ = {1, 4}`,
sources `(0, 4)`, destinations `(1, 3)`. -/
def gtpWitness2 : GTPInstance (Fin 5) 2 2 where
  roadNetwork := roadNet5
  categories := fun i ↦ if i.1 = 0 then {0, 2} else {1, 4}
  categories_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · decide
    · decide
    · exact absurd rfl hij
  sources := fun u ↦ if u.1 = 0 then 0 else 4
  destinations := fun u ↦ if u.1 = 0 then 1 else 3

/-- Feasible Envy-Free GTP witness with threshold `D = 5`: `(2, 4)` is optimal envy-free
(`aggr = 37, gap = 1`), whereas the unconstrained GTP optimum `(0, 1)` (`aggr = 17, gap = 15`)
violates envy-freeness. -/
def envyFreeWitnessFeasible : EnvyFreeGTPInstance (Fin 5) 2 2 where
  toGTPInstance := gtpWitness2
  threshold := 5
  threshold_nonneg := by norm_num

/-- Infeasible Envy-Free GTP witness with threshold `D = 0`: `minMaxEnvyDiff = 1`, so `ε = 1 > 0`
is the exact minimum additional threshold distance. -/
def envyFreeWitnessInfeasible : EnvyFreeGTPInstance (Fin 5) 2 2 where
  toGTPInstance := gtpWitness2
  threshold := 0
  threshold_nonneg := le_rfl

private def trip01 : Fin 2 → Fin 5 := fun i ↦ if i.1 = 0 then 0 else 1
private def trip24 : Fin 2 → Fin 5 := fun i ↦ if i.1 = 0 then 2 else 4

private theorem indDist_trip24_0 :
    gtpWitness2.individualDist (by omega) trip24 0 = 19 := by
  rw [gtpWitness2.individualDist_eq, gtpWitness2.sharedPOIDist_eq]
  simp only [gtpWitness2, trip24, shortestPathDist_roadNet5]
  norm_num [coord5]

private theorem indDist_trip24_1 :
    gtpWitness2.individualDist (by omega) trip24 1 = 18 := by
  rw [gtpWitness2.individualDist_eq, gtpWitness2.sharedPOIDist_eq]
  simp only [gtpWitness2, trip24, shortestPathDist_roadNet5]
  norm_num [coord5]

private theorem indDist_trip01_0 :
    gtpWitness2.individualDist (by omega) trip01 0 = 1 := by
  rw [gtpWitness2.individualDist_eq, gtpWitness2.sharedPOIDist_eq]
  simp only [gtpWitness2, trip01, shortestPathDist_roadNet5]
  norm_num [coord5]

private theorem indDist_trip01_1 :
    gtpWitness2.individualDist (by omega) trip01 1 = 16 := by
  rw [gtpWitness2.individualDist_eq, gtpWitness2.sharedPOIDist_eq]
  simp only [gtpWitness2, trip01, shortestPathDist_roadNet5]
  norm_num [coord5]

/-- Joint non-vacuity witness for **Theorem 2 (`exhaustiveSearch_correct`)** and **Theorem 1**:
on the 5-vertex cyclic road network `roadNet5`, `envyFreeWitnessFeasible` has a nonempty feasible
set, contains a valid POI combination (`trip01`) that violates envy-freeness (`gap = 15 > 5`), and
Algorithm 1 returns an optimal feasible solution. -/
theorem witness_feasible_theorem2 :
    (envyFreeWitnessFeasible.feasibleSet (by omega)).Nonempty ∧
    (∃ ρ₀ ∈ envyFreeWitnessFeasible.poiCombinations,
      ¬ envyFreeWitnessFeasible.IsEnvyFree (by omega) ρ₀) ∧
    ∃ ρ : Fin 2 → Fin 5,
      (exhaustiveSearch envyFreeWitnessFeasible (by omega)).ret = .optimal ρ ∧
      envyFreeWitnessFeasible.IsOptimalEnvyFree (by omega) ρ := by
  have hfeas : (envyFreeWitnessFeasible.feasibleSet (by omega)).Nonempty := by
    refine ⟨trip24, (envyFreeWitnessFeasible.mem_feasibleSet (by omega)).mpr ⟨?_, ?_⟩⟩
    · rw [envyFreeWitnessFeasible.mem_poiCombinations]
      intro i
      fin_cases i <;> simp [envyFreeWitnessFeasible, gtpWitness2, trip24]
    · rw [envyFreeWitnessFeasible.isEnvyFree_iff]
      intro u₁ u₂
      fin_cases u₁ <;> fin_cases u₂ <;>
        simp [envyFreeWitnessFeasible, indDist_trip24_0, indDist_trip24_1] <;> norm_num
  have hnot : ∃ ρ₀ ∈ envyFreeWitnessFeasible.poiCombinations,
      ¬ envyFreeWitnessFeasible.IsEnvyFree (by omega) ρ₀ := by
    refine ⟨trip01, (envyFreeWitnessFeasible.mem_poiCombinations).mpr fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [envyFreeWitnessFeasible, gtpWitness2, trip01]
    · rw [envyFreeWitnessFeasible.isEnvyFree_iff]
      intro h
      have h01 := h 0 1
      simp only [envyFreeWitnessFeasible, indDist_trip01_0, indDist_trip01_1] at h01
      norm_num at h01
  exact ⟨hfeas, hnot, exhaustiveSearch_correct envyFreeWitnessFeasible (by omega) hfeas⟩

/-- Joint non-vacuity witness for the **Surrogate Minimum Additional Distance Theorem
(`exhaustiveSearch_infeasible_minAdditionalDist`, Eq. `Eq:3`)**: on `roadNet5` with threshold
`D = 0`, `poiCombinations` is nonempty, `feasibleSet` is empty, and Algorithm 1 returns
`.infeasible ε` with `0 < ε`. -/
theorem witness_infeasible_surrogate :
    ∃ (hne : envyFreeWitnessInfeasible.poiCombinations.Nonempty),
      envyFreeWitnessInfeasible.feasibleSet (by omega) = ∅ ∧
      (exhaustiveSearch envyFreeWitnessInfeasible (by omega)).ret =
        .infeasible (envyFreeWitnessInfeasible.minAdditionalDist (by omega) hne) ∧
      0 < envyFreeWitnessInfeasible.minAdditionalDist (by omega) hne := by
  have hne : envyFreeWitnessInfeasible.poiCombinations.Nonempty := by
    refine ⟨trip24, envyFreeWitnessInfeasible.mem_poiCombinations.mpr fun i ↦ ?_⟩
    fin_cases i <;> simp [envyFreeWitnessInfeasible, gtpWitness2, trip24]
  have hempty : envyFreeWitnessInfeasible.feasibleSet (by omega) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ρ hρ
    obtain ⟨hQ, hef⟩ := (envyFreeWitnessInfeasible.mem_feasibleSet (by omega)).mp hρ
    rw [envyFreeWitnessInfeasible.mem_poiCombinations] at hQ
    rw [envyFreeWitnessInfeasible.isEnvyFree_iff] at hef
    have h01 := hef 0 1
    have h0 : ρ 0 ∈ ({0, 2} : Finset (Fin 5)) := by
      simpa [envyFreeWitnessInfeasible, gtpWitness2] using hQ 0
    have h1 : ρ 1 ∈ ({1, 4} : Finset (Fin 5)) := by
      simpa [envyFreeWitnessInfeasible, gtpWitness2] using hQ 1
    rw [envyFreeWitnessInfeasible.toGTPInstance.individualDist_sub_eq] at h01
    have h01' :
        |(|coord5 0 - coord5 (ρ 0)| + |coord5 (ρ 1) - coord5 1|) -
          (|coord5 4 - coord5 (ρ 0)| + |coord5 (ρ 1) - coord5 3|)| ≤ 0 := by
      have hz : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
      have ho : (⟨2 - 1, by omega⟩ : Fin 2) = 1 := rfl
      simpa only [envyFreeWitnessInfeasible, gtpWitness2, Fin.val_zero, Fin.val_one, ↓reduceIte,
        show ¬ (1 : ℕ) = 0 by omega, shortestPathDist_roadNet5, hz, ho] using h01
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      rw [h0, h1] at h01' <;> norm_num [coord5] at h01'
  obtain ⟨hret, hpos, _, _⟩ :=
    exhaustiveSearch_infeasible_minAdditionalDist envyFreeWitnessInfeasible (by omega) hne hempty
  exact ⟨hne, hempty, hret, hpos⟩

/-! ### Witness 3: Non-Degenerate `k = 3, b = 2` Instance for Theorem 3 (GNN Approach) -/

/-- Non-degenerate `k = 3, b = 2` GTP instance on `roadNet5` with 3 disjoint nonempty categories
`V₀ = {0, 1}`, `V₁ = {2}`, `V₂ = {3, 4}`. -/
def gtpWitness3 : GTPInstance (Fin 5) 3 2 where
  roadNetwork := roadNet5
  categories := fun i ↦
    match i with
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {2}
    | ⟨2, _⟩ => {3, 4}
  categories_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  sources := fun u ↦ if u.1 = 0 then 0 else 4
  destinations := fun u ↦ if u.1 = 0 then 1 else 3

/-- Every category of `gtpWitness3` is nonempty. -/
theorem gtpWitness3_categories_nonempty :
    ∀ i : Fin 3, (gtpWitness3.categories i).Nonempty := by
  intro i
  fin_cases i <;> simp [gtpWitness3]

/-- Joint non-vacuity witness for **Theorem 3 (`gnnApproxM_countQueries_eq`, `gnnApprox_time_le`,
`gnnApprox_space_le`)**: on `gtpWitness3` (`k = 3, b = 2, n = 5, n_1 = 2, n_2 = 1, n_3 = 2`),
`gnnApproxM` executes exactly `9 = 2·2 + 1 + 2·2` distance-table lookups (`≤ 2·(2 + 2) + 5 = 13`)
and `gnnApprox` uses at most `5` working cells. -/
theorem witness_gnn_theorem3 :
    (gnnApproxM gtpWitness3 (by omega) gtpWitness3_categories_nonempty).countQueries
      (distOracle roadNet5) = 9 ∧
    (gnnApprox gtpWitness3 (by omega) gtpWitness3_categories_nonempty).time.peakSpace ≤ 5 ∧
    Nonempty (FinEnvyFreeGTPInstance 2) ∧
    Nonempty FinGNNInstance := by
  refine ⟨?_, gnnApprox_space_le gtpWitness3 (by omega) gtpWitness3_categories_nonempty,
    ⟨⟨5, 2, envyFreeWitnessFeasible⟩⟩,
    ⟨⟨3, by omega, 5, 2, gtpWitness3, gtpWitness3_categories_nonempty⟩⟩⟩
  rw [gnnApproxM_countQueries_eq]
  decide

/-! ### Witness 4: Non-Degenerate Witness for Repaired Lemma 1 (`k = 3, n = 6`) -/

/-- Non-degenerate `k = 3, n = 6` witness for repaired Lemma 1 (`lemma_product_le_div_pow` and
`lemma_product_attained`): `(1, 2, 3)` has sum `6` and product `6 ≤ (6 / 3)^3 = 8`, attained at
`(2, 2, 2)`. -/
theorem witness_lemma1_repaired :
    (∀ i : Fin 3, (0 : ℝ) ≤ (![1, 2, 3] : Fin 3 → ℝ) i) ∧
    (∑ i : Fin 3, (![1, 2, 3] : Fin 3 → ℝ) i ≤ 6) ∧
    (∏ i : Fin 3, (![1, 2, 3] : Fin 3 → ℝ) i ≤ ((6 : ℝ) / 3) ^ 3) ∧
    (∏ _i : Fin 3, ((6 : ℝ) / 3) = ((6 : ℝ) / 3) ^ 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · exact lemma_product_le_div_pow (by omega) (fun i ↦ by fin_cases i <;> norm_num)
      (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]; norm_num)
  · exact (lemma_product_attained (k := 3) (by omega) (by norm_num : (0 : ℝ) ≤ 6)).2.2

end Papers.arxiv_2207_07836
