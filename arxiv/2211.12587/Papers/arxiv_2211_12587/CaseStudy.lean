module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kaan Kurbanzade, Julia Gaudio, "Joint
   Facility and Demand Location Problem", arXiv:2211.12587, https://arxiv.org/abs/2211.12587.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.VariableNeighborhoodSearch
public import Papers.arxiv_2211_12587.FixedFacilityOptima
public import Papers.arxiv_2211_12587.RegionalGrid

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hurricane Case Study, Dyadic Grid Refinement, and Evaluation Metrics

Lean 4 formalization of the Florida hurricane shelter-and-warehouse case study (Section 4) and
computational evaluation metrics (Section 5) from Ali Kaan Kurbanzade and Julia Gaudio, *Joint
Facility and Demand Location Problem* (`arXiv:2211.12587`, 2022-11-22).

## Main declarations

- **Population threshold filtering**:
  `Papers.arxiv_2211_12587.filterPopNodes`,
  `Papers.arxiv_2211_12587.filterPopNodes_def`,
  `Papers.arxiv_2211_12587.mem_filterPopNodes_iff`,
  `Papers.arxiv_2211_12587.card_filterPopNodes_le`,
  `Papers.arxiv_2211_12587.card_filterPopNodes_add_eq`,
  `Papers.arxiv_2211_12587.card_filterPopNodes_add_le`,
  `Papers.arxiv_2211_12587.zip_filter_count`,
  `Papers.arxiv_2211_12587.zip_filter_witness`.
- **Dyadic grid hierarchy and search-space monotonicity**:
  `Papers.arxiv_2211_12587.gridCell_card_values`,
  `Papers.arxiv_2211_12587.gridCell_card_pair_values`,
  `Papers.arxiv_2211_12587.gridAxisCoord_succ_div_two`,
  `Papers.arxiv_2211_12587.gridCell_succ_refines`,
  `Papers.arxiv_2211_12587.gridCellBox_succ_subset`,
  `Papers.arxiv_2211_12587.gridRegionFinset_zero_eq_univ`,
  `Papers.arxiv_2211_12587.grid_zero_regional_constraint_redundant`,
  `Papers.arxiv_2211_12587.regional_feasible_antitone`,
  `Papers.arxiv_2211_12587.regionalLower_feasible_antitone`.
- **Combined non-colocated regional JFDLP feasibility**:
  `Papers.arxiv_2211_12587.exists_jfdlpFeasible_nonColocated_regional_iff`,
  `Papers.arxiv_2211_12587.exists_jfdlpFeasible_nonColocated_propRegional_iff`,
  `Papers.arxiv_2211_12587.exists_jfdlpFeasible_nonColocated_grid_zero`,
  `Papers.arxiv_2211_12587.table2_city_zip_propRegional_feasible`,
  `Papers.arxiv_2211_12587.table2_city_zip_grid_zero_feasible`,
  `Papers.arxiv_2211_12587.caseStudy_grid_nonColocated_witness`.
- **Computational evaluation metrics and optimality bounds**:
  `Papers.arxiv_2211_12587.percentDiff`,
  `Papers.arxiv_2211_12587.mipGap`,
  `Papers.arxiv_2211_12587.percentDiff_def`,
  `Papers.arxiv_2211_12587.mipGap_def`,
  `Papers.arxiv_2211_12587.percentDiff_self`,
  `Papers.arxiv_2211_12587.mipGap_self`,
  `Papers.arxiv_2211_12587.percentDiff_eq_hundred_mul_optimalityGap`,
  `Papers.arxiv_2211_12587.mipGap_eq_hundred_mul_optimalityGap`,
  `Papers.arxiv_2211_12587.mipGap_eq_hundred_mul_neg_optimalityGap`,
  `Papers.arxiv_2211_12587.mipGap_eq_hundred_mul_abs_optimalityGap`,
  `Papers.arxiv_2211_12587.percentDiff_nonneg_of_optimal`,
  `Papers.arxiv_2211_12587.percentDiff_neg_iff`,
  `Papers.arxiv_2211_12587.percentDiff_eq_zero_iff`,
  `Papers.arxiv_2211_12587.percentDiff_comp`,
  `Papers.arxiv_2211_12587.mipGap_eq_zero_iff`,
  `Papers.arxiv_2211_12587.mipGap_eq_hundred_iff`,
  `Papers.arxiv_2211_12587.optimality_sandwich_of_mipGap`,
  `Papers.arxiv_2211_12587.optimality_sandwich_of_mipGap_le`,
  `Papers.arxiv_2211_12587.jfdlpMedian_percentDiff_nonneg`,
  `Papers.arxiv_2211_12587.jfdlpMedian_optimality_sandwich_of_mipGap`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2211.12587`, 2022-11-22):
- Section 2.1 (, line 210): regional constraint search-space reduction
  (`regional_feasible_antitone`).
- Section 4 (, , lines 364–407): ZIP code
  population threshold filtering (`filterPopNodes`, `zip_filter_count`), seven-level dyadic
  grid partition (`gridCell_card_values`, `gridAxisCoord_succ_div_two`, `gridCell_succ_refines`,
  `gridCellBox_succ_subset`, `grid_zero_regional_constraint_redundant`), non-colocation and 70%
  proportional regional lower-bound feasibility (`exists_jfdlpFeasible_nonColocated_regional_iff`,
  `exists_jfdlpFeasible_nonColocated_propRegional_iff`, `table2_city_zip_propRegional_feasible`).
- Section 5 (, –
  , lines 408–728): percentage difference (`percentDiff`) and MIP
  optimality gap (`mipGap`) evaluation metrics and dual-bound optimality sandwich inequalities.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_12587

open Finset

/-! ### Section 4: Population threshold filtering -/

section PopulationFiltering

/-- Subset of candidate nodes `i : I` whose population strictly exceeds `thresh`. -/
def filterPopNodes {I : Type*} [Fintype I] (pop : I → ℕ) (thresh : ℕ) : Finset I :=
  Finset.univ.filter (fun i ↦ thresh < pop i)

theorem filterPopNodes_def {I : Type*} [Fintype I] (pop : I → ℕ) (thresh : ℕ) :
    filterPopNodes pop thresh = Finset.univ.filter (fun i ↦ thresh < pop i) :=
  rfl

@[simp, grind =]
theorem mem_filterPopNodes_iff {I : Type*} [Fintype I] {pop : I → ℕ} {thresh : ℕ} {i : I} :
    i ∈ filterPopNodes pop thresh ↔ thresh < pop i := by
  simp [filterPopNodes_def]

/-- Threshold filtering never increases the candidate node count. -/
theorem card_filterPopNodes_le {I : Type*} [Fintype I] (pop : I → ℕ) (thresh : ℕ) :
    (filterPopNodes pop thresh).card ≤ Fintype.card I := by
  simpa [filterPopNodes_def] using
    Finset.card_filter_le (Finset.univ : Finset I) (fun i ↦ thresh < pop i)

/-- Partition identity: nodes with population strictly exceeding `thresh` and nodes with
population at most `thresh` partition all candidate nodes. -/
theorem card_filterPopNodes_add_eq {I : Type*} [Fintype I] (pop : I → ℕ) (thresh : ℕ) :
    (filterPopNodes pop thresh).card + (Finset.univ.filter (fun i ↦ pop i ≤ thresh)).card =
      Fintype.card I := by
  classical
  have hdisj : Disjoint (filterPopNodes pop thresh)
      (Finset.univ.filter (fun i ↦ pop i ≤ thresh)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [mem_filterPopNodes_iff, Finset.mem_filter] at hi1 hi2
    omega
  have hunion : filterPopNodes pop thresh ∪
      Finset.univ.filter (fun i ↦ pop i ≤ thresh) = Finset.univ := by
    ext i
    simp only [mem_filterPopNodes_iff, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    omega
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

/-- Any finset `excluded` of nodes with population at most `thresh` satisfies
`(filterPopNodes pop thresh).card + excluded.card ≤ Fintype.card I`. -/
theorem card_filterPopNodes_add_le {I : Type*} [Fintype I] (pop : I → ℕ) (thresh : ℕ)
    {excluded : Finset I} (hexcl : ∀ i ∈ excluded, pop i ≤ thresh) :
    (filterPopNodes pop thresh).card + excluded.card ≤ Fintype.card I := by
  have hsub : excluded ⊆ Finset.univ.filter (fun i ↦ pop i ≤ thresh) :=
    fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hexcl i hi⟩
  have hle := Finset.card_le_card hsub
  have heq := card_filterPopNodes_add_eq pop thresh
  omega

/-- Florida ZIP code threshold count: out of `1044` ZIP code centers, excluding the `111` centers
with population at most `250` leaves `933` centers with population strictly greater than `250`. -/
theorem zip_filter_count {I : Type*} [Fintype I] (pop : I → ℕ)
    (htotal : Fintype.card I = 1044)
    (hexcl : (Finset.univ.filter (fun i ↦ pop i ≤ 250)).card = 111) :
    (filterPopNodes pop 250).card = 933 := by
  have heq := card_filterPopNodes_add_eq pop 250
  omega

/-- Concrete non-vacuity witness on `Fin 1044` realizing the `1044 - 111 = 933` ZIP code filter
at population threshold `250`. -/
theorem zip_filter_witness :
    let pop : Fin 1044 → ℕ := fun i ↦ if i.val < 933 then 251 else 250
    Fintype.card (Fin 1044) = 1044 ∧
      (Finset.univ.filter (fun i ↦ pop i ≤ 250)).card = 111 ∧
      (filterPopNodes pop 250).card = 933 := by
  intro pop
  have hfilt : (filterPopNodes pop 250).card = 933 := by
    rw [filterPopNodes_def, ← Fintype.card_fin 933]
    refine (Finset.card_bij
      (fun (j : Fin 933) (_ : j ∈ Finset.univ) ↦ (⟨j.val, by omega⟩ : Fin 1044))
      ?_ ?_ ?_).symm
    · intro j _
      simp [pop, j.isLt]
    · intro j₁ _ j₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro i hi
      simp only [Finset.mem_univ, Finset.mem_filter, true_and, pop] at hi
      have hilt : i.val < 933 := by
        by_contra hge
        simp [hge] at hi
      exact ⟨⟨i.val, hilt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have heq := card_filterPopNodes_add_eq pop 250
  rw [hfilt, Fintype.card_fin] at heq
  exact ⟨Fintype.card_fin 1044, by omega, hfilt⟩

end PopulationFiltering

/-! ### Section 4 & Section 2.1: Dyadic grid hierarchy and search-space monotonicity -/

section GridHierarchy

/-- Number of dyadic grid cells `2 ^ (2 * g)` across the seven case-study grid levels
`g ∈ [0, 1, 2, 3, 4, 5, 6]`. -/
theorem gridCell_card_values :
    ([0, 1, 2, 3, 4, 5, 6] : List ℕ).map
      (fun g ↦ Fintype.card (Fin (2 ^ g) × Fin (2 ^ g))) =
      [1, 4, 16, 64, 256, 1024, 4096] := by
  simp only [gridCell_card, List.map_cons, List.map_nil]
  norm_num

/-- Pairwise verification of `(g, 2 ^ (2 * g))` for each level `g ∈ [0, 1, 2, 3, 4, 5, 6]`. -/
theorem gridCell_card_pair_values :
    ∀ p ∈ ([(0, 1), (1, 4), (2, 16), (3, 64), (4, 256), (5, 1024), (6, 4096)] : List (ℕ × ℕ)),
      Fintype.card (Fin (2 ^ p.1) × Fin (2 ^ p.1)) = p.2 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [gridCell_card]
      norm_num

/-- Halving a level-`(g + 1)` dyadic axis coordinate recovers the level-`g` axis coordinate for
every point in `[x0, x0 + side)`. -/
theorem gridAxisCoord_succ_div_two {x0 side : ℝ} (hside : 0 < side) (g : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico x0 (x0 + side)) :
    (gridAxisCoord x0 side (g + 1) x).val / 2 = (gridAxisCoord x0 side g x).val := by
  have h2g_pos : (0 : ℝ) < (2 ^ g : ℝ) := by positivity
  have h2g1_pos : (0 : ℝ) < (2 ^ (g + 1) : ℝ) := by positivity
  have hu_nonneg : 0 ≤ ((x - x0) / side) * (2 ^ g : ℝ) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hside.le) h2g_pos.le
  have hdiv_lt : (x - x0) / side < 1 := (div_lt_one hside).mpr (by linarith [hx.2])
  have hu_lt : ((x - x0) / side) * (2 ^ g : ℝ) < ((2 ^ g : ℕ) : ℝ) := by
    calc ((x - x0) / side) * (2 ^ g : ℝ) < 1 * (2 ^ g : ℝ) :=
          mul_lt_mul_of_pos_right hdiv_lt h2g_pos
      _ = ((2 ^ g : ℕ) : ℝ) := by norm_num
  have hu1_eq : ((x - x0) / side) * (2 ^ (g + 1) : ℝ) =
      2 * (((x - x0) / side) * (2 ^ g : ℝ)) := by
    rw [pow_succ']
    ring
  have hu1_nonneg : 0 ≤ ((x - x0) / side) * (2 ^ (g + 1) : ℝ) := by
    rw [hu1_eq]
    linarith
  have hu1_lt : ((x - x0) / side) * (2 ^ (g + 1) : ℝ) < ((2 ^ (g + 1) : ℕ) : ℝ) := by
    calc ((x - x0) / side) * (2 ^ (g + 1) : ℝ) < 1 * (2 ^ (g + 1) : ℝ) :=
          mul_lt_mul_of_pos_right hdiv_lt h2g1_pos
      _ = ((2 ^ (g + 1) : ℕ) : ℝ) := by norm_num
  have hfl_lt : Nat.floor (((x - x0) / side) * (2 ^ g : ℝ)) < 2 ^ g :=
    (Nat.floor_lt hu_nonneg).mpr hu_lt
  have hfl1_lt : Nat.floor (((x - x0) / side) * (2 ^ (g + 1) : ℝ)) < 2 ^ (g + 1) :=
    (Nat.floor_lt hu1_nonneg).mpr hu1_lt
  rw [gridAxisCoord_val, gridAxisCoord_val,
    min_eq_left (Nat.le_sub_one_of_lt hfl1_lt), min_eq_left (Nat.le_sub_one_of_lt hfl_lt)]
  set n : ℕ := Nat.floor (((x - x0) / side) * (2 ^ g : ℝ))
  have hn_le : (n : ℝ) ≤ ((x - x0) / side) * (2 ^ g : ℝ) := Nat.floor_le hu_nonneg
  have hn_gt : ((x - x0) / side) * (2 ^ g : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  by_cases hhalf : 2 * (((x - x0) / side) * (2 ^ g : ℝ)) < (2 * n : ℝ) + 1
  · have hfl1_eq : Nat.floor (((x - x0) / side) * (2 ^ (g + 1) : ℝ)) = 2 * n := by
      rw [hu1_eq, Nat.floor_eq_iff (by linarith)]
      push_cast
      exact ⟨by linarith, by linarith⟩
    rw [hfl1_eq]
    omega
  · push Not at hhalf
    have hfl1_eq : Nat.floor (((x - x0) / side) * (2 ^ (g + 1) : ℝ)) = 2 * n + 1 := by
      rw [hu1_eq, Nat.floor_eq_iff (by linarith)]
      push_cast
      exact ⟨by linarith, by linarith⟩
    rw [hfl1_eq]
    omega

/-- Coordinatewise refinement of dyadic grid cells: for any point `p` in
`[x0, x0 + side) × [y0, y0 + side)`, halving the level-`(g + 1)` grid cell coordinates yields
its level-`g` grid cell index. -/
theorem gridCell_succ_refines {x0 y0 side : ℝ} (hside : 0 < side) (g : ℕ) {p : ℝ × ℝ}
    (hx : p.1 ∈ Set.Ico x0 (x0 + side)) (hy : p.2 ∈ Set.Ico y0 (y0 + side)) :
    gridCell x0 y0 side g p =
      (⟨(gridCell x0 y0 side (g + 1) p).1.val / 2,
          by have hlt : (gridCell x0 y0 side (g + 1) p).1.val < 2 ^ g * 2 := by
               simp [pow_succ]
             omega⟩,
       ⟨(gridCell x0 y0 side (g + 1) p).2.val / 2,
          by have hlt : (gridCell x0 y0 side (g + 1) p).2.val < 2 ^ g * 2 := by
               simp [pow_succ]
             omega⟩) := by
  apply Prod.ext
  · apply Fin.ext
    exact (gridAxisCoord_succ_div_two hside g hx).symm
  · apply Fin.ext
    exact (gridAxisCoord_succ_div_two hside g hy).symm

/-- Every level-`(g + 1)` dyadic grid box is contained in its parent level-`g` grid box. -/
theorem gridCellBox_succ_subset {x0 y0 side : ℝ} (hside : 0 < side) (g : ℕ)
    (q' : Fin (2 ^ (g + 1)) × Fin (2 ^ (g + 1))) :
    gridCellBox x0 y0 side (g + 1) q' ⊆
      gridCellBox x0 y0 side g
        (⟨q'.1.val / 2,
            by have hlt : q'.1.val < 2 ^ g * 2 := by simpa [pow_succ] using q'.1.isLt
               omega⟩,
         ⟨q'.2.val / 2,
            by have hlt : q'.2.val < 2 ^ g * 2 := by simpa [pow_succ] using q'.2.isLt
               omega⟩) := by
  intro p hp
  rw [mem_gridCellBox] at hp ⊢
  have hstep_pos : 0 < side / (2 ^ (g + 1) : ℝ) := by positivity
  have hstep_rel : side / (2 ^ g : ℝ) = 2 * (side / (2 ^ (g + 1) : ℝ)) := by
    rw [pow_succ']
    ring
  have h1_lo : 2 * (q'.1.val / 2) ≤ q'.1.val := Nat.mul_div_le q'.1.val 2
  have h1_hi : q'.1.val + 1 ≤ 2 * (q'.1.val / 2 + 1) := by omega
  have h2_lo : 2 * (q'.2.val / 2) ≤ q'.2.val := Nat.mul_div_le q'.2.val 2
  have h2_hi : q'.2.val + 1 ≤ 2 * (q'.2.val / 2 + 1) := by omega
  have h1_loR : ((2 * (q'.1.val / 2) : ℕ) : ℝ) ≤ (q'.1.val : ℝ) := by exact_mod_cast h1_lo
  have h1_hiR : ((q'.1.val + 1 : ℕ) : ℝ) ≤ ((2 * (q'.1.val / 2 + 1) : ℕ) : ℝ) := by
    exact_mod_cast h1_hi
  have h2_loR : ((2 * (q'.2.val / 2) : ℕ) : ℝ) ≤ (q'.2.val : ℝ) := by exact_mod_cast h2_lo
  have h2_hiR : ((q'.2.val + 1 : ℕ) : ℝ) ≤ ((2 * (q'.2.val / 2 + 1) : ℕ) : ℝ) := by
    exact_mod_cast h2_hi
  push_cast at h1_loR h1_hiR h2_loR h2_hiR
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp only
    calc x0 + ((q'.1.val / 2 : ℕ) : ℝ) * (side / (2 ^ g : ℝ))
        = x0 + (2 * ((q'.1.val / 2 : ℕ) : ℝ)) * (side / (2 ^ (g + 1) : ℝ)) := by
          rw [hstep_rel]; ring
      _ ≤ x0 + (q'.1.val : ℝ) * (side / (2 ^ (g + 1) : ℝ)) := by gcongr
      _ ≤ p.1 := hp.1.1
  · dsimp only
    calc p.1 < x0 + ((q'.1.val : ℝ) + 1) * (side / (2 ^ (g + 1) : ℝ)) := hp.1.2
      _ ≤ x0 + (2 * (((q'.1.val / 2 : ℕ) : ℝ) + 1)) * (side / (2 ^ (g + 1) : ℝ)) := by gcongr
      _ = x0 + (((q'.1.val / 2 : ℕ) : ℝ) + 1) * (side / (2 ^ g : ℝ)) := by
          rw [hstep_rel]; ring
  · dsimp only
    calc y0 + ((q'.2.val / 2 : ℕ) : ℝ) * (side / (2 ^ g : ℝ))
        = y0 + (2 * ((q'.2.val / 2 : ℕ) : ℝ)) * (side / (2 ^ (g + 1) : ℝ)) := by
          rw [hstep_rel]; ring
      _ ≤ y0 + (q'.2.val : ℝ) * (side / (2 ^ (g + 1) : ℝ)) := by gcongr
      _ ≤ p.2 := hp.2.1
  · dsimp only
    calc p.2 < y0 + ((q'.2.val : ℝ) + 1) * (side / (2 ^ (g + 1) : ℝ)) := hp.2.2
      _ ≤ y0 + (2 * (((q'.2.val / 2 : ℕ) : ℝ) + 1)) * (side / (2 ^ (g + 1) : ℝ)) := by gcongr
      _ = y0 + (((q'.2.val / 2 : ℕ) : ℝ) + 1) * (side / (2 ^ g : ℝ)) := by
          rw [hstep_rel]; ring

private lemma grid_zero_eq_zero (q : Fin (2 ^ 0) × Fin (2 ^ 0)) : q = (0, 0) := by
  rcases q with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  simp only [pow_zero, Nat.lt_one_iff] at ha hb
  subst ha hb
  rfl

/-- At grid level `g = 0`, when all candidate nodes lie in `[x0, x0 + side) × [y0, y0 + side)`,
the unique cell's candidate subset equals `Finset.univ`. -/
theorem gridRegionFinset_zero_eq_univ {I : Type*} [Fintype I]
    (coords : I → ℝ × ℝ) {x0 y0 side : ℝ} (hside : 0 < side)
    (hcoords : ∀ i, coords i ∈ Set.Ico x0 (x0 + side) ×ˢ Set.Ico y0 (y0 + side))
    (q : Fin (2 ^ 0) × Fin (2 ^ 0)) :
    gridRegionFinset coords x0 y0 side 0 q = Finset.univ := by
  have hq : q = (0, 0) := grid_zero_eq_zero q
  ext i
  simp only [mem_gridRegionFinset, Finset.mem_univ, iff_true]
  rw [← mem_gridCellBox_iff_gridCell_eq hside 0 (hcoords i).1 (hcoords i).2 q,
    hq, mem_gridCellBox]
  simpa using hcoords i

/-- Redundancy of the `g = 0` regional lower-bound constraint: when all candidate nodes lie in
`[x0, x0 + side) × [y0, y0 + side)`, every demand vector `z` of total demand `d` with
`μ (0, 0) ≤ d` automatically satisfies `SatisfiesRegionalLowerBounds`. -/
theorem grid_zero_regional_constraint_redundant {I : Type*} [Fintype I]
    (coords : I → ℝ × ℝ) {x0 y0 side : ℝ} (hside : 0 < side)
    (hcoords : ∀ i, coords i ∈ Set.Ico x0 (x0 + side) ×ˢ Set.Ico y0 (y0 + side))
    {d : ℕ} {μ : Fin (2 ^ 0) × Fin (2 ^ 0) → ℕ} {z : I → ℝ}
    (hz : ∑ i : I, z i = (d : ℝ)) (hμ : μ (0, 0) ≤ d) :
    SatisfiesRegionalLowerBounds (gridRegionFinset coords x0 y0 side 0) μ z := by
  rw [satisfiesRegionalLowerBounds_iff]
  intro q
  have hq : q = (0, 0) := grid_zero_eq_zero q
  rw [gridRegionFinset_zero_eq_univ coords hside hcoords q, hz, hq]
  exact Nat.cast_le.mpr hμ

/-- Search-space monotonicity under tightened two-sided regional bounds (`lb₁ ≤ lb₂` and
`ub₂ ≤ ub₁`): tighter regional bounds shrink the feasible JFDLP set. -/
theorem regional_feasible_antitone {I J Q : Type*} [Fintype I] [Fintype J]
    (d k C : ℕ) (R : Q → Finset I) {lb₁ lb₂ ub₁ ub₂ : Q → ℕ}
    (hlb : ∀ q, lb₁ q ≤ lb₂ q) (hub : ∀ q, ub₂ q ≤ ub₁ q) :
    {p : (I → J → ℝ) × (J → ℝ) × (I → ℝ) |
        IsJfdlpFeasible d k C p.1 p.2.1 p.2.2 ∧ SatisfiesRegionalBounds R lb₂ ub₂ p.2.2} ⊆
      {p : (I → J → ℝ) × (J → ℝ) × (I → ℝ) |
        IsJfdlpFeasible d k C p.1 p.2.1 p.2.2 ∧ SatisfiesRegionalBounds R lb₁ ub₁ p.2.2} := by
  rintro ⟨x, y, z⟩ ⟨hfeas, hreg⟩
  refine ⟨hfeas, (satisfiesRegionalBounds_iff R lb₁ ub₁ z).mpr fun q ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := (satisfiesRegionalBounds_iff R lb₂ ub₂ z).mp hreg q
  exact ⟨le_trans (Nat.cast_le.mpr (hlb q)) hlo, le_trans hhi (Nat.cast_le.mpr (hub q))⟩

/-- Search-space monotonicity under increased regional lower bounds (`μ₁ ≤ μ₂`). -/
theorem regionalLower_feasible_antitone {I J Q : Type*} [Fintype I] [Fintype J]
    (d k C : ℕ) (R : Q → Finset I) {μ₁ μ₂ : Q → ℕ} (hμ : ∀ q, μ₁ q ≤ μ₂ q) :
    {p : (I → J → ℝ) × (J → ℝ) × (I → ℝ) |
        IsJfdlpFeasible d k C p.1 p.2.1 p.2.2 ∧ SatisfiesRegionalLowerBounds R μ₂ p.2.2} ⊆
      {p : (I → J → ℝ) × (J → ℝ) × (I → ℝ) |
        IsJfdlpFeasible d k C p.1 p.2.1 p.2.2 ∧ SatisfiesRegionalLowerBounds R μ₁ p.2.2} := by
  rintro ⟨x, y, z⟩ ⟨hfeas, hreg⟩
  refine ⟨hfeas, (satisfiesRegionalLowerBounds_iff R μ₁ z).mpr fun q ↦ ?_⟩
  exact le_trans (Nat.cast_le.mpr (hμ q)) ((satisfiesRegionalLowerBounds_iff R μ₂ z).mp hreg q)

end GridHierarchy

/-! ### Section 4: Combined feasibility of non-colocated regional JFDLP -/

section RegionalNonColocatedFeasibility

private lemma exists_disjoint_demand_facility_of_regional {J Q : Type*}
    [Fintype J] [DecidableEq J] [Fintype Q]
    (d k : ℕ) (R : Q → Finset J) (μ : Q → ℕ)
    (hdisj : (Set.univ : Set Q).PairwiseDisjoint R)
    (hdk : d + k ≤ Fintype.card J) (hsum : ∑ q : Q, μ q ≤ d) (hcard : ∀ q : Q, μ q ≤ (R q).card) :
    ∃ F D : Finset J, F.card = k ∧ D.card = d ∧ Disjoint D F ∧
      ∀ q : Q, μ q ≤ (D ∩ R q).card := by
  classical
  choose Dq hDqSub hDqCard using fun q : Q ↦ Finset.exists_subset_card_eq (hcard q)
  have hDqDisj : ((Finset.univ : Finset Q) : Set Q).PairwiseDisjoint Dq := by
    intro q₁ _ q₂ _ hne
    exact Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
      Finset.disjoint_left.mp (hdisj (Set.mem_univ q₁) (Set.mem_univ q₂) hne)
        (hDqSub q₁ hj₁) (hDqSub q₂ hj₂)
  let D₀ : Finset J := Finset.univ.biUnion Dq
  have hD₀Card : D₀.card = ∑ q : Q, μ q := by
    rw [Finset.card_biUnion hDqDisj]
    exact Finset.sum_congr rfl fun q _ ↦ hDqCard q
  have hD₀LeD : D₀.card ≤ d := hD₀Card ▸ hsum
  have hD₀LeUniv : D₀.card ≤ Fintype.card J := Finset.card_le_univ D₀
  have hRemD : d - D₀.card ≤ (Finset.univ \ D₀).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  obtain ⟨D₁, hD₁Sub, hD₁Card⟩ := Finset.exists_subset_card_eq hRemD
  let D : Finset J := D₀ ∪ D₁
  have hDisj₀₁ : Disjoint D₀ D₁ :=
    (Finset.disjoint_of_subset_left hD₁Sub Finset.sdiff_disjoint).symm
  have hDCard : D.card = d := by
    rw [Finset.card_union_of_disjoint hDisj₀₁, hD₁Card]
    omega
  have hDReg : ∀ q : Q, μ q ≤ (D ∩ R q).card := by
    intro q
    have hsub : Dq q ⊆ D ∩ R q := by
      intro j hj
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, hj⟩), hDqSub q hj⟩
    simpa [hDqCard q] using Finset.card_le_card hsub
  have hRemF : k ≤ (Finset.univ \ D).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hDCard]
    omega
  obtain ⟨F, hFSub, hFCard⟩ := Finset.exists_subset_card_eq hRemF
  exact ⟨F, D, hFCard, hDCard,
    (Finset.disjoint_of_subset_left hFSub Finset.sdiff_disjoint).symm, hDReg⟩

private lemma exists_jfdlpFeasible_of_card_sets {I J : Type*} [Fintype I] [Fintype J]
    {d k C : ℕ} (F : Finset J) (D : Finset I) (hF : F.card = k) (hD : D.card = d)
    (hCap : d ≤ C * k) :
    ∃ x : I → J → ℝ, IsJfdlpFeasible d k C x (combToBinaryY F) (combToBinaryZ D) := by
  classical
  have hLP : ∃ x : I → J → ℝ, IsFixedFacMedianLPFeasible d C F x (combToBinaryZ D) := by
    rcases Nat.eq_zero_or_pos d with rfl | hdPos
    · have hD0 : D = ∅ := Finset.card_eq_zero.mp hD
      subst hD0
      refine ⟨0, isFixedFacMedianLPFeasible_iff.mpr ?_⟩
      refine ⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, (isBinaryVec_combToBinaryZ ∅).isUnitIntervalVec,
        fun i ↦ by rw [combToBinaryZ_eq_zero_iff.mpr (Finset.notMem_empty i)]; simp,
        fun j _ ↦ by simp, fun j _ ↦ by simp, by simp [sum_combToBinaryZ]⟩
    · have hkPos : 0 < k := Nat.pos_of_mul_pos_left (lt_of_lt_of_le hdPos hCap)
      have hFPos : 0 < F.card := hF ▸ hkPos
      have hFPosR : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hFPos
      let x₀ : I → J → ℝ := fun i j ↦ if i ∈ D ∧ j ∈ F then (1 : ℝ) / (F.card : ℝ) else 0
      refine ⟨x₀, isFixedFacMedianLPFeasible_iff.mpr ?_⟩
      refine ⟨fun i j ↦ ?_, (isBinaryVec_combToBinaryZ D).isUnitIntervalVec,
        fun i ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
      · dsimp only [x₀]
        split_ifs
        · exact ⟨by positivity, (div_le_one hFPosR).mpr (by exact_mod_cast hFPos)⟩
        · exact ⟨le_rfl, zero_le_one⟩
      · dsimp only [x₀]
        rw [combToBinaryZ_eq_ite]
        by_cases hi : i ∈ D
        · simp only [hi, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hFPosR.ne']
        · simp only [hi, false_and, ↓reduceIte, Finset.sum_const_zero]
      · dsimp only [x₀]
        simp only [hj, and_true, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hD, ← div_eq_mul_one_div]
        rw [div_le_iff₀ hFPosR, hF]
        exact_mod_cast hCap
      · dsimp only [x₀]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [hj]
      · rw [sum_combToBinaryZ, hD]
  obtain ⟨x_star, hIP, _⟩ := fig2a_fixed_demand_fixed_fac_integrality (fun _ _ ↦ (0 : ℝ)) hLP
  have hJfdlp :=
    (isFixedFacMedianIPFeasible_iff_isJfdlpFeasible d C F x_star (combToBinaryZ D)).mp hIP
  rw [hF] at hJfdlp
  exact ⟨x_star, hJfdlp⟩

private lemma sum_combToBinaryZ_region {J : Type*} [DecidableEq J] (D R : Finset J) :
    ∑ j ∈ R, combToBinaryZ D j = ((D ∩ R).card : ℝ) := by
  have hcongr : ∑ j ∈ R, combToBinaryZ D j = ∑ j ∈ R, if j ∈ D then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ combToBinaryZ_eq_ite D j
  rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext j
  simp [and_comm]

/-- Exact combined feasibility criterion for the non-colocated JFDLP with regional lower bounds
`μ` on pairwise disjoint regions `R`: a joint binary solution exists if and only if
`d + k ≤ |J|`, `d ≤ C * k`, `∑ q, μ q ≤ d`, and `μ q ≤ |R q|` for every region `q`. -/
theorem exists_jfdlpFeasible_nonColocated_regional_iff {J Q : Type*} [Fintype J] [Fintype Q]
    (d k C : ℕ) (R : Q → Finset J) (μ : Q → ℕ)
    (hdisj : (Set.univ : Set Q).PairwiseDisjoint R) :
    (∃ x y z, IsJfdlpFeasible (I := J) (J := J) d k C x y z ∧ IsNonColocated y z ∧
      SatisfiesRegionalLowerBounds R μ z) ↔
      d + k ≤ Fintype.card J ∧ d ≤ C * k ∧ ∑ q : Q, μ q ≤ d ∧ ∀ q : Q, μ q ≤ (R q).card := by
  classical
  constructor
  · rintro ⟨x, y, z, hfeas, hnc, hreg⟩
    obtain ⟨hdk, hCap⟩ := hfeas.isJfdlpLPFeasible.nonColocated_bounds hnc
    obtain ⟨_, _, hzBin, _, _, _, hzSum⟩ := isJfdlpFeasible_iff.mp hfeas
    have hreg' := (satisfiesRegionalLowerBounds_iff R μ z).mp hreg
    have hzUnit := Optimization.isBinaryVec_iff.mp hzBin
    have hdisj' : ((Finset.univ : Finset Q) : Set Q).PairwiseDisjoint R := by simpa using hdisj
    have hsumR : ∑ q : Q, (μ q : ℝ) ≤ (d : ℝ) := by
      calc ∑ q : Q, (μ q : ℝ)
          ≤ ∑ q : Q, ∑ j ∈ R q, z j := Finset.sum_le_sum fun q _ ↦ hreg' q
        _ = ∑ j ∈ Finset.univ.biUnion R, z j := (Finset.sum_biUnion hdisj').symm
        _ ≤ ∑ j : J, z j := Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hzUnit j).nonneg
        _ = (d : ℝ) := hzSum
    refine ⟨hdk, hCap, Nat.cast_le.mp (by rw [Nat.cast_sum (R := ℝ)]; exact hsumR), fun q ↦ ?_⟩
    have hcardR : (μ q : ℝ) ≤ ((R q).card : ℝ) := by
      calc (μ q : ℝ) ≤ ∑ j ∈ R q, z j := hreg' q
        _ ≤ ∑ _j ∈ R q, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (hzUnit j).le_one
        _ = ((R q).card : ℝ) := by simp
    exact Nat.cast_le.mp hcardR
  · rintro ⟨hdk, hCap, hsum, hcard⟩
    obtain ⟨F, D, hF, hD, hDisj, hDReg⟩ :=
      exists_disjoint_demand_facility_of_regional d k R μ hdisj hdk hsum hcard
    obtain ⟨x, hfeas⟩ := exists_jfdlpFeasible_of_card_sets F D hF hD hCap
    refine ⟨x, combToBinaryY F, combToBinaryZ D, hfeas,
      (isNonColocated_combToBinary_iff_disjoint F D).mpr hDisj,
      (satisfiesRegionalLowerBounds_iff R μ (combToBinaryZ D)).mpr fun q ↦ ?_⟩
    rw [sum_combToBinaryZ_region]
    exact Nat.cast_le.mpr (hDReg q)

/-- Exact combined feasibility criterion for the non-colocated JFDLP with 70%
population-proportional regional lower bounds `μ := propRegionalLowerBound d pop` on pairwise
disjoint regions `R`: since `∑ q, propRegionalLowerBound d pop q ≤ d` holds automatically,
joint feasibility holds if and only if `d + k ≤ |J|`, `d ≤ C * k`, and
`propRegionalLowerBound d pop q ≤ |R q|` for all `q`. -/
theorem exists_jfdlpFeasible_nonColocated_propRegional_iff {J Q : Type*} [Fintype J] [Fintype Q]
    (d k C : ℕ) (R : Q → Finset J) (pop : Q → ℕ)
    (hdisj : (Set.univ : Set Q).PairwiseDisjoint R) :
    (∃ x y z, IsJfdlpFeasible (I := J) (J := J) d k C x y z ∧ IsNonColocated y z ∧
      SatisfiesRegionalLowerBounds R (propRegionalLowerBound d pop) z) ↔
      d + k ≤ Fintype.card J ∧ d ≤ C * k ∧
        ∀ q : Q, propRegionalLowerBound d pop q ≤ (R q).card := by
  rw [exists_jfdlpFeasible_nonColocated_regional_iff d k C R (propRegionalLowerBound d pop) hdisj]
  exact ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, h4⟩,
    fun ⟨h1, h2, h4⟩ ↦ ⟨h1, h2, sum_propRegionalLowerBound_le d pop, h4⟩⟩

/-- Unconditional non-colocated regional JFDLP feasibility at grid level `g = 0` (`1 × 1` grid):
when all candidate nodes lie in `[x0, x0 + side) × [y0, y0 + side)`, `d + k ≤ |J|`, and
`d ≤ C * k`, feasibility with 70% proportional lower bounds holds for every population vector. -/
theorem exists_jfdlpFeasible_nonColocated_grid_zero {J : Type*} [Fintype J]
    (coords : J → ℝ × ℝ) {x0 y0 side : ℝ} (hside : 0 < side)
    (hcoords : ∀ j, coords j ∈ Set.Ico x0 (x0 + side) ×ˢ Set.Ico y0 (y0 + side))
    {d k C : ℕ} (hdk : d + k ≤ Fintype.card J) (hCap : d ≤ C * k)
    (pop : Fin (2 ^ 0) × Fin (2 ^ 0) → ℕ) :
    ∃ x y z, IsJfdlpFeasible (I := J) (J := J) d k C x y z ∧ IsNonColocated y z ∧
      SatisfiesRegionalLowerBounds
        (gridRegionFinset coords x0 y0 side 0) (propRegionalLowerBound d pop) z := by
  rw [exists_jfdlpFeasible_nonColocated_propRegional_iff d k C
    (gridRegionFinset coords x0 y0 side 0) pop
    (gridRegionFinset_pairwiseDisjoint coords x0 y0 side 0)]
  refine ⟨hdk, hCap, fun q ↦ ?_⟩
  rw [gridRegionFinset_zero_eq_univ coords hside hcoords q, Finset.card_univ]
  have hle_sum : propRegionalLowerBound d pop q ≤ ∑ r, propRegionalLowerBound d pop r :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)
  have hsum_le : ∑ r, propRegionalLowerBound d pop r ≤ d := sum_propRegionalLowerBound_le d pop
  omega

/-- Non-colocated regional JFDLP feasibility for all Table 2 parameter triples
`(d, k, C) ∈ [(50, 3, 20), (100, 6, 20), (150, 9, 20)]` on the Florida City (`Fin 309`) and
ZIP (`Fin 933`) instances under 70% population-proportional lower bounds whenever each region
contains at least `propRegionalLowerBound d pop q` candidate sites. -/
theorem table2_city_zip_propRegional_feasible {Q : Type*} [Fintype Q]
    (R_city : Q → Finset (Fin 309)) (R_zip : Q → Finset (Fin 933))
    (pop_city pop_zip : Q → ℕ)
    (hdisj_city : (Set.univ : Set Q).PairwiseDisjoint R_city)
    (hdisj_zip : (Set.univ : Set Q).PairwiseDisjoint R_zip) :
    ∀ p ∈ ([(50, 3, 20), (100, 6, 20), (150, 9, 20)] : List (ℕ × ℕ × ℕ)),
      ((∀ q, propRegionalLowerBound p.1 pop_city q ≤ (R_city q).card) →
        ∃ x y z, IsJfdlpFeasible (I := Fin 309) (J := Fin 309) p.1 p.2.1 p.2.2 x y z ∧
          IsNonColocated y z ∧
          SatisfiesRegionalLowerBounds R_city (propRegionalLowerBound p.1 pop_city) z) ∧
      ((∀ q, propRegionalLowerBound p.1 pop_zip q ≤ (R_zip q).card) →
        ∃ x y z, IsJfdlpFeasible (I := Fin 933) (J := Fin 933) p.1 p.2.1 p.2.2 x y z ∧
          IsNonColocated y z ∧
          SatisfiesRegionalLowerBounds R_zip (propRegionalLowerBound p.1 pop_zip) z) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    refine ⟨fun hcap ↦ (exists_jfdlpFeasible_nonColocated_propRegional_iff
        (J := Fin 309) _ _ _ R_city pop_city hdisj_city).mpr ⟨by simp, by norm_num, hcap⟩,
      fun hcap ↦ (exists_jfdlpFeasible_nonColocated_propRegional_iff
        (J := Fin 933) _ _ _ R_zip pop_zip hdisj_zip).mpr ⟨by simp, by norm_num, hcap⟩⟩

/-- Unconditional non-colocated regional JFDLP feasibility at grid level `g = 0` for all Table 2
parameter triples on the Florida City (`Fin 309`) and ZIP (`Fin 933`) instances when all nodes
lie in `[x0, x0 + side) × [y0, y0 + side)`. -/
theorem table2_city_zip_grid_zero_feasible
    (coords_city : Fin 309 → ℝ × ℝ) (coords_zip : Fin 933 → ℝ × ℝ)
    {x0 y0 side : ℝ} (hside : 0 < side)
    (hcoords_city : ∀ j, coords_city j ∈ Set.Ico x0 (x0 + side) ×ˢ Set.Ico y0 (y0 + side))
    (hcoords_zip : ∀ j, coords_zip j ∈ Set.Ico x0 (x0 + side) ×ˢ Set.Ico y0 (y0 + side))
    (pop_city pop_zip : Fin (2 ^ 0) × Fin (2 ^ 0) → ℕ) :
    ∀ p ∈ ([(50, 3, 20), (100, 6, 20), (150, 9, 20)] : List (ℕ × ℕ × ℕ)),
      (∃ x y z, IsJfdlpFeasible (I := Fin 309) (J := Fin 309) p.1 p.2.1 p.2.2 x y z ∧
        IsNonColocated y z ∧
        SatisfiesRegionalLowerBounds
          (gridRegionFinset coords_city x0 y0 side 0)
          (propRegionalLowerBound p.1 pop_city) z) ∧
      (∃ x y z, IsJfdlpFeasible (I := Fin 933) (J := Fin 933) p.1 p.2.1 p.2.2 x y z ∧
        IsNonColocated y z ∧
        SatisfiesRegionalLowerBounds
          (gridRegionFinset coords_zip x0 y0 side 0)
          (propRegionalLowerBound p.1 pop_zip) z) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    refine ⟨exists_jfdlpFeasible_nonColocated_grid_zero coords_city hside hcoords_city
        (by simp) (by norm_num) pop_city,
      exists_jfdlpFeasible_nonColocated_grid_zero coords_zip hside hcoords_zip
        (by simp) (by norm_num) pop_zip⟩

/-- Concrete non-vacuity witness on a `g = 1` dyadic grid (`2 × 2` cells) over `Fin 6` with
`(d, k, C) = (4, 2, 2)`: three points in cell `(0, 0)` and three points in cell `(1, 0)` satisfy
the 70% proportional lower-bound capacity condition (`μ (0, 0) = 1`, `μ (1, 0) = 1`) and admit a
non-colocated regional JFDLP solution. -/
theorem caseStudy_grid_nonColocated_witness :
    let coords : Fin 6 → ℝ × ℝ := fun j ↦
      if j.val < 3 then (1 / 2, 1 / 2) else (3 / 2, 1 / 2)
    let pop : Fin (2 ^ 1) × Fin (2 ^ 1) → ℕ := fun q ↦
      if q.2.val = 0 then 100 else 0
    ∃ x y z, IsJfdlpFeasible (I := Fin 6) (J := Fin 6) 4 2 2 x y z ∧ IsNonColocated y z ∧
      SatisfiesRegionalLowerBounds
        (gridRegionFinset coords 0 0 2 1) (propRegionalLowerBound 4 pop) z := by
  intro coords pop
  rw [exists_jfdlpFeasible_nonColocated_propRegional_iff 4 2 2
    (gridRegionFinset coords 0 0 2 1) pop
    (gridRegionFinset_pairwiseDisjoint coords 0 0 2 1)]
  refine ⟨by simp, by norm_num, fun q ↦ ?_⟩
  have hsum : ∑ r : Fin (2 ^ 1) × Fin (2 ^ 1), pop r = 200 := by
    decide
  fin_cases q <;> dsimp only
  · have hmem : (0 : Fin 6) ∈ gridRegionFinset coords 0 0 2 1 (0, 0) := by
      rw [mem_gridRegionFinset, ← mem_gridCellBox_iff_gridCell_eq (by norm_num) 1
        (by dsimp only [coords]; norm_num) (by dsimp only [coords]; norm_num) (0, 0),
        mem_gridCellBox]
      dsimp only [coords]
      norm_num
    have hcard : 1 ≤ (gridRegionFinset coords 0 0 2 1 (0, 0)).card := Finset.card_pos.mpr ⟨0, hmem⟩
    have hlb : propRegionalLowerBound 4 pop (0, 0) = 1 := by
      rw [propRegionalLowerBound_def, hsum]
      dsimp only [pop]
      norm_num
    exact (show propRegionalLowerBound 4 pop (0, 0) ≤
      (gridRegionFinset coords 0 0 2 1 (0, 0)).card by rw [hlb]; exact hcard)
  · have hlb : propRegionalLowerBound 4 pop (0, 1) = 0 := by
      rw [propRegionalLowerBound_def, hsum]
      dsimp only [pop]
      norm_num
    exact (show propRegionalLowerBound 4 pop (0, 1) ≤
      (gridRegionFinset coords 0 0 2 1 (0, 1)).card by rw [hlb]; exact Nat.zero_le _)
  · have hmem : (3 : Fin 6) ∈ gridRegionFinset coords 0 0 2 1 (1, 0) := by
      rw [mem_gridRegionFinset, ← mem_gridCellBox_iff_gridCell_eq (by norm_num) 1
        (by dsimp only [coords]; norm_num) (by dsimp only [coords]; norm_num) (1, 0),
        mem_gridCellBox]
      dsimp only [coords]
      norm_num
    have hcard : 1 ≤ (gridRegionFinset coords 0 0 2 1 (1, 0)).card := Finset.card_pos.mpr ⟨3, hmem⟩
    have hlb : propRegionalLowerBound 4 pop (1, 0) = 1 := by
      rw [propRegionalLowerBound_def, hsum]
      dsimp only [pop]
      norm_num
    exact (show propRegionalLowerBound 4 pop (1, 0) ≤
      (gridRegionFinset coords 0 0 2 1 (1, 0)).card by rw [hlb]; exact hcard)
  · have hlb : propRegionalLowerBound 4 pop (1, 1) = 0 := by
      rw [propRegionalLowerBound_def, hsum]
      dsimp only [pop]
      norm_num
    exact (show propRegionalLowerBound 4 pop (1, 1) ≤
      (gridRegionFinset coords 0 0 2 1 (1, 1)).card by rw [hlb]; exact Nat.zero_le _)

end RegionalNonColocatedFeasibility

/-! ### Section 5: Computational evaluation metrics and optimality bounds -/

end Papers.arxiv_2211_12587

namespace Optimization

/-- Relative optimality gap `(a - b) / b`. -/
noncomputable def optimalityGap (a b : ℝ) : ℝ := (a - b) / b

private lemma optimalityGap_def (a b : ℝ) : optimalityGap a b = (a - b) / b := rfl

private lemma optimalityGap_nonneg {a b : ℝ} (hb : 0 < b) (hle : b ≤ a) :
    0 ≤ optimalityGap a b :=
  div_nonneg (sub_nonneg.mpr hle) hb.le

end Optimization

namespace Papers.arxiv_2211_12587

section EvaluationMetrics

/-- Percentage difference `((heurObj - exactObj) / exactObj) * 100` between a heuristic (or
updated) objective value and an exact (or baseline) objective value. -/
noncomputable def percentDiff (heurObj exactObj : ℝ) : ℝ :=
  ((heurObj - exactObj) / exactObj) * 100

theorem percentDiff_def (heurObj exactObj : ℝ) :
    percentDiff heurObj exactObj = ((heurObj - exactObj) / exactObj) * 100 :=
  rfl

/-- Relative MIP optimality gap `(|incumbent - dualBound| / incumbent) * 100` reported by a
mixed-integer solver. -/
noncomputable def mipGap (incumbent dualBound : ℝ) : ℝ :=
  (|incumbent - dualBound| / incumbent) * 100

theorem mipGap_def (incumbent dualBound : ℝ) :
    mipGap incumbent dualBound = (|incumbent - dualBound| / incumbent) * 100 :=
  rfl

@[simp, grind =]
theorem percentDiff_self (obj : ℝ) : percentDiff obj obj = 0 := by
  simp [percentDiff_def]

@[simp, grind =]
theorem mipGap_self (obj : ℝ) : mipGap obj obj = 0 := by
  simp [mipGap_def]

/-- Exact bridge between `percentDiff` and `Optimization.optimalityGap`:
`percentDiff heurObj exactObj = 100 * Optimization.optimalityGap heurObj exactObj`. -/
theorem percentDiff_eq_hundred_mul_optimalityGap (heurObj exactObj : ℝ) :
    percentDiff heurObj exactObj = 100 * Optimization.optimalityGap heurObj exactObj := by
  rw [percentDiff_def, Optimization.optimalityGap_def]
  ring

/-- Bridge between `mipGap` (which normalizes by `incumbent`) and `Optimization.optimalityGap`
(which normalizes by `dualBound`): for nonzero `incumbent`, nonzero `dualBound`, and
`dualBound ≤ incumbent`, `mipGap incumbent dualBound = 100 * (g / (1 + g))` where
`g = Optimization.optimalityGap incumbent dualBound`. -/
theorem mipGap_eq_hundred_mul_optimalityGap {incumbent dualBound : ℝ}
    (hinc : incumbent ≠ 0) (hdual : dualBound ≠ 0) (hbound : dualBound ≤ incumbent) :
    mipGap incumbent dualBound =
      100 * (Optimization.optimalityGap incumbent dualBound /
        (1 + Optimization.optimalityGap incumbent dualBound)) := by
  rw [mipGap_def, Optimization.optimalityGap_def, abs_of_nonneg (sub_nonneg.mpr hbound)]
  field_simp [hinc, hdual]
  ring

/-- Direct bridge between `mipGap` and `Optimization.optimalityGap dualBound incumbent` when
`dualBound ≤ incumbent`:
`mipGap incumbent dualBound = 100 * (-Optimization.optimalityGap dualBound incumbent)`. -/
theorem mipGap_eq_hundred_mul_neg_optimalityGap {incumbent dualBound : ℝ}
    (hbound : dualBound ≤ incumbent) :
    mipGap incumbent dualBound =
      100 * (-Optimization.optimalityGap dualBound incumbent) := by
  rw [mipGap_def, Optimization.optimalityGap_def, abs_of_nonneg (sub_nonneg.mpr hbound)]
  ring

/-- General bridge between `mipGap` and `|Optimization.optimalityGap dualBound incumbent|` for
`0 ≤ incumbent`. -/
theorem mipGap_eq_hundred_mul_abs_optimalityGap {incumbent dualBound : ℝ}
    (hinc : 0 ≤ incumbent) :
    mipGap incumbent dualBound =
      100 * |Optimization.optimalityGap dualBound incumbent| := by
  rw [mipGap_def, Optimization.optimalityGap_def, abs_div, abs_sub_comm, abs_of_nonneg hinc]
  ring

/-- When `exactObj` is globally optimal (`0 < exactObj` and `exactObj ≤ heurObj`), the percentage
difference is nonnegative. -/
theorem percentDiff_nonneg_of_optimal {heurObj exactObj : ℝ}
    (hexact : 0 < exactObj) (hopt : exactObj ≤ heurObj) :
    0 ≤ percentDiff heurObj exactObj := by
  rw [percentDiff_eq_hundred_mul_optimalityGap]
  exact mul_nonneg (by norm_num) (Optimization.optimalityGap_nonneg hexact hopt)

/-- For a positive baseline objective `0 < exactObj`, `percentDiff heurObj exactObj < 0` holds
if and only if `heurObj < exactObj`. -/
theorem percentDiff_neg_iff {heurObj exactObj : ℝ} (hexact : 0 < exactObj) :
    percentDiff heurObj exactObj < 0 ↔ heurObj < exactObj := by
  rw [percentDiff_def]
  have h100 : (0 : ℝ) < 100 := by norm_num
  constructor
  · intro h
    have hdiv : (heurObj - exactObj) / exactObj < 0 := by linarith
    exact sub_neg.mp (by rwa [div_lt_iff₀ hexact, zero_mul] at hdiv)
  · intro h
    have hdiv : (heurObj - exactObj) / exactObj < 0 := by
      rw [div_lt_iff₀ hexact, zero_mul]
      exact sub_neg.mpr h
    linarith

/-- For a nonzero baseline objective `exactObj ≠ 0`, `percentDiff heurObj exactObj = 0` holds
if and only if `heurObj = exactObj`. -/
theorem percentDiff_eq_zero_iff {heurObj exactObj : ℝ} (hexact : exactObj ≠ 0) :
    percentDiff heurObj exactObj = 0 ↔ heurObj = exactObj := by
  rw [percentDiff_def]
  simp [hexact, sub_eq_zero]

/-- Two-stage percentage-difference composition law: if `obj₀ ≠ 0` and `obj₁ ≠ 0`, then
`percentDiff obj₂ obj₀ = p₁ + p₂ + (p₁ * p₂) / 100` where `p₁ = percentDiff obj₁ obj₀` and
`p₂ = percentDiff obj₂ obj₁`. -/
theorem percentDiff_comp {obj₀ obj₁ obj₂ : ℝ} (h₀ : obj₀ ≠ 0) (h₁ : obj₁ ≠ 0) :
    percentDiff obj₂ obj₀ =
      percentDiff obj₁ obj₀ + percentDiff obj₂ obj₁ +
        (percentDiff obj₁ obj₀ * percentDiff obj₂ obj₁) / 100 := by
  simp only [percentDiff_def]
  field_simp
  ring

/-- For a nonzero incumbent objective `incumbent ≠ 0`, `mipGap incumbent dualBound = 0` holds
if and only if `incumbent = dualBound`. -/
theorem mipGap_eq_zero_iff {incumbent dualBound : ℝ} (hinc : incumbent ≠ 0) :
    mipGap incumbent dualBound = 0 ↔ incumbent = dualBound := by
  rw [mipGap_def]
  simp [hinc, sub_eq_zero]

/-- For a nonzero incumbent objective `incumbent ≠ 0` and valid dual lower bound
`dualBound ≤ incumbent`, `mipGap incumbent dualBound = 100` holds if and only if
`dualBound = 0`. -/
theorem mipGap_eq_hundred_iff {incumbent dualBound : ℝ}
    (hinc : incumbent ≠ 0) (hbound : dualBound ≤ incumbent) :
    mipGap incumbent dualBound = 100 ↔ dualBound = 0 := by
  rw [mipGap_def, abs_of_nonneg (sub_nonneg.mpr hbound)]
  constructor
  · intro h
    have hdiv : (incumbent - dualBound) / incumbent = 1 := by linarith
    have hsub : incumbent - dualBound = incumbent := (div_eq_one_iff_eq hinc).mp hdiv
    linarith
  · rintro rfl
    rw [sub_zero, div_self hinc, one_mul]

/-- Optimality sandwich from MIP gap: if `0 < incumbent` and `dualBound ≤ optVal ≤ incumbent`,
then `optVal` lies in `[incumbent * (1 - mipGap incumbent dualBound / 100), incumbent]`. -/
theorem optimality_sandwich_of_mipGap {incumbent optVal dualBound : ℝ}
    (hinc : 0 < incumbent) (hdual : dualBound ≤ optVal) (hopt : optVal ≤ incumbent) :
    incumbent * (1 - mipGap incumbent dualBound / 100) ≤ optVal ∧ optVal ≤ incumbent := by
  have hbound : dualBound ≤ incumbent := le_trans hdual hopt
  have hid : incumbent * (1 - mipGap incumbent dualBound / 100) = dualBound := by
    rw [mipGap_def, abs_of_nonneg (sub_nonneg.mpr hbound)]
    field_simp [hinc.ne']
    ring
  exact ⟨hid.symm ▸ hdual, hopt⟩

/-- Optimality sandwich from a MIP gap threshold `mipGap incumbent dualBound ≤ gap`. -/
theorem optimality_sandwich_of_mipGap_le {incumbent optVal dualBound gap : ℝ}
    (hinc : 0 < incumbent) (hdual : dualBound ≤ optVal) (hopt : optVal ≤ incumbent)
    (hgap : mipGap incumbent dualBound ≤ gap) :
    incumbent * (1 - gap / 100) ≤ optVal ∧ optVal ≤ incumbent := by
  obtain ⟨hlo, hhi⟩ := optimality_sandwich_of_mipGap hinc hdual hopt
  refine ⟨le_trans ?_ hlo, hhi⟩
  have hle : 1 - gap / 100 ≤ 1 - mipGap incumbent dualBound / 100 := by linarith
  exact mul_le_mul_of_nonneg_left hle hinc.le

/-- Any feasible JFDLP solution `(x_heur, y_heur, z_heur)` has nonnegative percentage difference
relative to an optimal JFDLP $k$-median solution `x_opt` of positive cost. -/
theorem jfdlpMedian_percentDiff_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) {d k C : ℕ}
    {x_heur : I → J → ℝ} {y_heur : J → ℝ} {z_heur : I → ℝ} {x_opt : I → J → ℝ}
    (hheur : IsJfdlpFeasible d k C x_heur y_heur z_heur)
    (hopt : ∀ x' y' z', IsJfdlpFeasible d k C x' y' z' → medianObj c x_opt ≤ medianObj c x')
    (hpos : 0 < medianObj c x_opt) :
    0 ≤ percentDiff (medianObj c x_heur) (medianObj c x_opt) :=
  percentDiff_nonneg_of_optimal hpos (hopt x_heur y_heur z_heur hheur)

/-- Optimality sandwich for the global JFDLP $k$-median optimum `medianObj c x_opt` given any
feasible incumbent `x_heur` of positive objective and valid dual lower bound `dualBound`. -/
theorem jfdlpMedian_optimality_sandwich_of_mipGap {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) {d k C : ℕ}
    {x_heur : I → J → ℝ} {y_heur : J → ℝ} {z_heur : I → ℝ} {x_opt : I → J → ℝ}
    {dualBound : ℝ}
    (hheur : IsJfdlpFeasible d k C x_heur y_heur z_heur)
    (hopt : ∀ x' y' z', IsJfdlpFeasible d k C x' y' z' → medianObj c x_opt ≤ medianObj c x')
    (hdual : dualBound ≤ medianObj c x_opt)
    (hpos : 0 < medianObj c x_heur) :
    medianObj c x_heur * (1 - mipGap (medianObj c x_heur) dualBound / 100) ≤ medianObj c x_opt ∧
      medianObj c x_opt ≤ medianObj c x_heur :=
  optimality_sandwich_of_mipGap hpos hdual (hopt x_heur y_heur z_heur hheur)

end EvaluationMetrics

end Papers.arxiv_2211_12587
