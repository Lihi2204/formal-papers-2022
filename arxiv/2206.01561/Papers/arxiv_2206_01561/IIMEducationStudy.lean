module

/- Source paper attribution (adapted work): Awadh Pratap Singh and Shiv Prasad Yadav, "A Two-stage
Network Data Envelopment Analysis: An Education Sector Application", arXiv:2206.01561
(https://arxiv.org/abs/2206.01561), Copyright © 2022 Awadh Pratap Singh and Shiv Prasad Yadav,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode); see Section 5 for disclaimer of
warranties. This Lean 4 formalization is an AI-generated adaptation of the source preprint and
does not imply endorsement by the authors or licensor. -/

public import Papers.arxiv_2206_01561.IIMDataset
public import Papers.arxiv_2206_01561.RankCorrelation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Empirical Evaluation of 13 Indian Institutes of Management (Section 3.2, Tables 2–3)

This module proves the empirical findings of Section 3.2 and Section 4 of `arXiv:2206.01561v1`
for the 13 Indian Institutes of Management: stage-efficiency classifications, strict dominance
$E_k < E_k^{\mathrm{CCR}}$, exact descending rankings (`Table 3`), Spearman's rank correlation
$\rho = 167/182 \approx 0.91758$, positive-$\varepsilon$ feasibility witnesses for `iimNetwork`
and `Theorem 1`, and compiling Lean witnesses for printed Table 2--3 discrepancies.

## Main declarations

- `Papers.«arxiv-2206.01561».iim_no_both_stages_efficient`,
  `Papers.«arxiv-2206.01561».iim_stage1_efficient_iff`,
  `Papers.«arxiv-2206.01561».iim_stage2_efficient_iff`,
  `Papers.«arxiv-2206.01561».iim_stage2_lt_stage1_of_ne_zero`,
  `Papers.«arxiv-2206.01561».iim_stage1_lt_stage2_iff`,
  `Papers.«arxiv-2206.01561».iim_d1_max_overallRel`,
  `Papers.«arxiv-2206.01561».iim_d13_min_overallRel`,
  `Papers.«arxiv-2206.01561».iim_overallRel_le_stages`,
  `Papers.«arxiv-2206.01561».iim_relational_lt_overallCcr`,
  `Papers.«arxiv-2206.01561».iim_stage1_dense_ranks_eq_table2`,
  `Papers.«arxiv-2206.01561».iim_stage2_ranks_eq_table2`,
  `Papers.«arxiv-2206.01561».iim_relational_ranks_eq_table3`,
  `Papers.«arxiv-2206.01561».iim_ccr_ranks_eq_table3`,
  `Papers.«arxiv-2206.01561».iim_spearmanRankCorr`,
  `Papers.«arxiv-2206.01561».iim_spearmanRankCorr_approx`: structural conclusions reported in
  Section 3.2 and Section 4.
- `Papers.«arxiv-2206.01561».iim_relationalLinear_positive_eps_feasible`,
  `Papers.«arxiv-2206.01561».twoStageTheorem1_positive_eps_witness`,
  `Papers.«arxiv-2206.01561».twoStageTheorem1_multidim_witness`: non-vacuity witnesses with
  $\varepsilon > 0$.
- `Papers.«arxiv-2206.01561».iim_d5_stage2_ne_table2`,
  `Papers.«arxiv-2206.01561».iim_d5_stage2_rounding_erratum`,
  `Papers.«arxiv-2206.01561».iim_d13_ccr_ne_table3`,
  `Papers.«arxiv-2206.01561».iim_d13_ccr_rounding_erratum`,
  `Papers.«arxiv-2206.01561».iim_between_count_eq_eleven_ne_ten`: compiling witnesses for printed
  Table 2--3 discrepancies.

## Source correspondence

- Table 2 (`\label{tab:Table-2}`, `Network_DEA_Crisp.tex:390-437`) and Section 3.2 prose
  (lines 442--446): efficiency classifications, ranks, extrema, and stage comparisons.
- Table 3 (`\label{tab:Table-3}`, lines 450--497) and Section 3.2/4 prose (lines 448, 503):
  strict dominance $E_k < E_k^{\mathrm{CCR}}$, rankings, and Spearman's $\rho$.
-/

@[expose] public section

namespace Papers.arxiv_2206_01561

open Finset

section EmpiricalAnalysis

/-- Stage 1 efficient IIMs (`E_k^1 = 1`) are precisely `{D7, D11, D13}` (IIM Udaipur, IIM Shillong,
and IIM Ranchi; `Section 3.2`, line 444). -/
theorem iim_stage1_efficient_iff (k : Fin 13) :
    iimStage1Value k = 1 ↔ k = 6 ∨ k = 10 ∨ k = 12 := by
  have hdenR : (0 : ℝ) < natStage1Den k := by exact_mod_cast natStage1Den_pos k
  have hq : ∀ k : Fin 13, natStage1Num k = natStage1Den k ↔ k = 6 ∨ k = 10 ∨ k = 12 := by decide
  rw [iimStage1Value_eq, div_eq_one_iff_eq hdenR.ne', Nat.cast_inj]
  exact hq k

/-- Stage 2 efficient IIM (`E_k^2 = 1`) is uniquely `D1` (IIM Bangalore; `Section 3.2`,
line 444). -/
theorem iim_stage2_efficient_iff (k : Fin 13) : iimStage2Value k = 1 ↔ k = 0 := by
  have hdenR : (0 : ℝ) < natStage2Den k := by exact_mod_cast natStage2Den_pos k
  have hq : ∀ k : Fin 13, natStage2Num k = natStage2Den k ↔ k = 0 := by decide
  rw [iimStage2Value_eq, div_eq_one_iff_eq hdenR.ne', Nat.cast_inj]
  exact hq k

/-- None of the 13 IIMs performs efficiently in both stages simultaneously (`Section 3.2`,
line 444). -/
theorem iim_no_both_stages_efficient :
    ¬ ∃ k : Fin 13, iimStage1Value k = 1 ∧ iimStage2Value k = 1 := by
  rintro ⟨k, h1, h2⟩
  rw [iim_stage2_efficient_iff] at h2
  subst h2
  rw [iim_stage1_efficient_iff] at h1
  omega

/-- Every IIM other than `D1` (`k ≠ 0`) has strictly higher Stage 1 efficiency than Stage 2
efficiency (`Section 3.2`, line 444). -/
theorem iim_stage2_lt_stage1_of_ne_zero {k : Fin 13} (hk : k ≠ 0) :
    iimStage2Value k < iimStage1Value k := by
  have hd2 : (0 : ℝ) < natStage2Den k := by exact_mod_cast natStage2Den_pos k
  have hd1 : (0 : ℝ) < natStage1Den k := by exact_mod_cast natStage1Den_pos k
  have hnat : ∀ k : Fin 13, k ≠ 0 →
      natStage2Num k * natStage1Den k < natStage1Num k * natStage2Den k := by decide
  rw [iimStage2Value_eq, iimStage1Value_eq, div_lt_div_iff₀ hd2 hd1]
  exact_mod_cast hnat k hk

/-- IIM Bangalore (`D1`, `k = 0`) is the unique IIM whose Stage 2 efficiency strictly exceeds its
Stage 1 efficiency (`Section 3.2`, line 444). -/
theorem iim_stage1_lt_stage2_iff (k : Fin 13) :
    iimStage1Value k < iimStage2Value k ↔ k = 0 := by
  constructor
  · intro hlt
    by_contra hk
    exact lt_asymm hlt (iim_stage2_lt_stage1_of_ne_zero hk)
  · rintro rfl
    rw [iimStage1Value_eq, iimStage2Value_eq]
    have hnum1 : natStage1Num 0 = 46413 := by decide
    have hden1 : natStage1Den 0 = 93322 := by decide
    have hnum2 : natStage2Num 0 = 105479695908 := by decide
    have hden2 : natStage2Den 0 = 105479695908 := by decide
    rw [hnum1, hden1, hnum2, hden2]
    norm_num

/-- IIM Bangalore (`D1`, `k = 0`) achieves the highest overall relational efficiency score among
all 13 IIMs (`Section 3.2`, line 444). -/
theorem iim_d1_max_overallRel (k : Fin 13) :
    iimOverallRelValue k ≤ iimOverallRelValue 0 := by
  have hdk : (0 : ℝ) < natRelDen k := by exact_mod_cast natRelDen_pos k
  have hd0 : (0 : ℝ) < natRelDen 0 := by exact_mod_cast natRelDen_pos 0
  have hnat : ∀ k : Fin 13, natRelNum k * natRelDen 0 ≤ natRelNum 0 * natRelDen k := by decide
  rw [iimOverallRelValue_eq, iimOverallRelValue_eq, div_le_div_iff₀ hdk hd0]
  exact_mod_cast hnat k

/-- IIM Ranchi (`D_{13}`, `k = 12`) achieves the lowest overall relational efficiency score among
all 13 IIMs (`Section 3.2`, line 444). -/
theorem iim_d13_min_overallRel (k : Fin 13) :
    iimOverallRelValue 12 ≤ iimOverallRelValue k := by
  have hd12 : (0 : ℝ) < natRelDen 12 := by exact_mod_cast natRelDen_pos 12
  have hdk : (0 : ℝ) < natRelDen k := by exact_mod_cast natRelDen_pos k
  have hnat : ∀ k : Fin 13, natRelNum 12 * natRelDen k ≤ natRelNum k * natRelDen 12 := by decide
  rw [iimOverallRelValue_eq, iimOverallRelValue_eq, div_le_div_iff₀ hd12 hdk]
  exact_mod_cast hnat k

/-- For every IIM `k`, the overall relational efficiency $E_k = E_k^1 \times E_k^2$ is at most
both its Stage 1 efficiency $E_k^1$ and its Stage 2 efficiency $E_k^2$ (`Section 3.2`,
line 444). -/
theorem iim_overallRel_le_stages (k : Fin 13) :
    iimOverallRelValue k ≤ iimStage1Value k ∧ iimOverallRelValue k ≤ iimStage2Value k := by
  have h1_nonneg : 0 ≤ iimStage1Value k := by
    rw [iimStage1Value_eq]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h2_nonneg : 0 ≤ iimStage2Value k := by
    rw [iimStage2Value_eq]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1_le : iimStage1Value k ≤ 1 := by
    have hd : (0 : ℝ) < natStage1Den k := by exact_mod_cast natStage1Den_pos k
    have hn : ∀ k : Fin 13, natStage1Num k ≤ natStage1Den k := by decide
    rw [iimStage1Value_eq, div_le_one hd]
    exact_mod_cast hn k
  have h2_le : iimStage2Value k ≤ 1 := by
    have hd : (0 : ℝ) < natStage2Den k := by exact_mod_cast natStage2Den_pos k
    have hn : ∀ k : Fin 13, natStage2Num k ≤ natStage2Den k := by decide
    rw [iimStage2Value_eq, div_le_one hd]
    exact_mod_cast hn k
  rw [iimOverallRelValue_def]
  exact ⟨mul_le_of_le_one_right h1_nonneg h2_le, mul_le_of_le_one_left h2_nonneg h1_le⟩

/-- For every IIM `k`, the two-stage relational efficiency $E_k$ is strictly less than the
conventional CCR DEA efficiency $E_k^{\mathrm{CCR}}$ (`Section 3.2`, line 448; `Table 3`). -/
theorem iim_relational_lt_overallCcr (k : Fin 13) :
    iimNetwork.relationalLinearEfficiency k 0 < iimNetwork.overallCcrLinearEfficiency k 0 := by
  rw [iim_relational_eq, iim_overallCcr_eq, iimOverallRelValue_eq, iimOverallCcrValue_eq]
  have hd1 : (0 : ℝ) < natRelDen k := by exact_mod_cast natRelDen_pos k
  have hd2 : (0 : ℝ) < natCcrDen k := by exact_mod_cast natCcrDen_pos k
  have hnat : ∀ k : Fin 13, natRelNum k * natCcrDen k < natCcrNum k * natRelDen k := by decide
  rw [div_lt_div_iff₀ hd1 hd2]
  exact_mod_cast hnat k

/-- Exact Stage 2 efficiency scores are pairwise distinct (no ties in `E_k^2`). -/
theorem iimStage2Value_injective : Function.Injective iimStage2Value := by
  have hnat : ∀ a b : Fin 13, a ≠ b →
      natStage2Num a * natStage2Den b ≠ natStage2Num b * natStage2Den a := by decide
  intro a b hab
  by_contra hne
  have ha : (0 : ℝ) < natStage2Den a := by exact_mod_cast natStage2Den_pos a
  have hb : (0 : ℝ) < natStage2Den b := by exact_mod_cast natStage2Den_pos b
  rw [iimStage2Value_eq, iimStage2Value_eq, div_eq_div_iff ha.ne' hb.ne'] at hab
  have hnat_eq : natStage2Num a * natStage2Den b = natStage2Num b * natStage2Den a := by
    exact_mod_cast hab
  exact hnat a b hne hnat_eq

/-- Exact overall relational efficiency scores are pairwise distinct (no ties in `E_k`). -/
theorem iimOverallRelValue_injective : Function.Injective iimOverallRelValue := by
  have hnat : ∀ a b : Fin 13, a ≠ b →
      natRelNum a * natRelDen b ≠ natRelNum b * natRelDen a := by decide
  intro a b hab
  by_contra hne
  have ha : (0 : ℝ) < natRelDen a := by exact_mod_cast natRelDen_pos a
  have hb : (0 : ℝ) < natRelDen b := by exact_mod_cast natRelDen_pos b
  rw [iimOverallRelValue_eq, iimOverallRelValue_eq, div_eq_div_iff ha.ne' hb.ne'] at hab
  have hnat_eq : natRelNum a * natRelDen b = natRelNum b * natRelDen a := by exact_mod_cast hab
  exact hnat a b hne hnat_eq

/-- Every IIM other than `D1` (`k ≠ 0`) has strictly lower overall relational efficiency than
`D1` (`Section 3.2`, line 444). -/
theorem iim_overallRel_lt_d1_of_ne_zero {k : Fin 13} (hk : k ≠ 0) :
    iimOverallRelValue k < iimOverallRelValue 0 :=
  lt_of_le_of_ne (iim_d1_max_overallRel k) (iimOverallRelValue_injective.ne hk)

/-- Every IIM other than `D_{13}` (`k ≠ 12`) has strictly higher overall relational efficiency
than `D_{13}` (`Section 3.2`, line 444). -/
theorem iim_d13_lt_overallRel_of_ne_twelve {k : Fin 13} (hk : k ≠ 12) :
    iimOverallRelValue 12 < iimOverallRelValue k :=
  lt_of_le_of_ne (iim_d13_min_overallRel k) (iimOverallRelValue_injective.ne hk.symm)

/-- Exact conventional CCR efficiency scores are pairwise distinct (no ties in `E_k^{CCR}`). -/
theorem iimOverallCcrValue_injective : Function.Injective iimOverallCcrValue := by
  have hnat : ∀ a b : Fin 13, a ≠ b →
      natCcrNum a * natCcrDen b ≠ natCcrNum b * natCcrDen a := by decide
  intro a b hab
  by_contra hne
  have ha : (0 : ℝ) < natCcrDen a := by exact_mod_cast natCcrDen_pos a
  have hb : (0 : ℝ) < natCcrDen b := by exact_mod_cast natCcrDen_pos b
  rw [iimOverallCcrValue_eq, iimOverallCcrValue_eq, div_eq_div_iff ha.ne' hb.ne'] at hab
  have hnat_eq : natCcrNum a * natCcrDen b = natCcrNum b * natCcrDen a := by exact_mod_cast hab
  exact hnat a b hne hnat_eq

/-- Table 2 printed dense Stage 1 ranks (`[9, 11, 4, 7, 5, 10, 1, 6, 2, 3, 1, 8, 1]`). -/
def iimTable2DenseRankE1 : Fin 13 → ℕ
  | 0 => 9 | 1 => 11 | 2 => 4 | 3 => 7 | 4 => 5 | 5 => 10 | 6 => 1
  | 7 => 6 | 8 => 2 | 9 => 3 | 10 => 1 | 11 => 8 | 12 => 1

/-- Table 2 printed Stage 2 ranks (`[1, 5, 2, 11, 4, 3, 12, 8, 9, 6, 10, 7, 13]`). -/
def iimTable2RankE2 : Fin 13 → ℕ
  | 0 => 1 | 1 => 5 | 2 => 2 | 3 => 11 | 4 => 4 | 5 => 3 | 6 => 12
  | 7 => 8 | 8 => 9 | 9 => 6 | 10 => 10 | 11 => 7 | 12 => 13

/-- Table 3 printed descending ranks for `E_k` (`[1, 7, 2, 11, 3, 4, 12, 8, 6, 5, 9, 10, 13]`). -/
def iimTable3RelRank : Fin 13 → ℕ
  | 0 => 1
  | 1 => 7
  | 2 => 2
  | 3 => 11
  | 4 => 3
  | 5 => 4
  | 6 => 12
  | 7 => 8
  | 8 => 6
  | 9 => 5
  | 10 => 9
  | 11 => 10
  | 12 => 13

/-- Table 3 printed descending ranks for `E_k^{CCR}`
(`[1, 10, 2, 11, 3, 4, 12, 7, 8, 5, 9, 6, 13]`). -/
def iimTable3CcrRank : Fin 13 → ℕ
  | 0 => 1
  | 1 => 10
  | 2 => 2
  | 3 => 11
  | 4 => 3
  | 5 => 4
  | 6 => 12
  | 7 => 7
  | 8 => 8
  | 9 => 5
  | 10 => 9
  | 11 => 6
  | 12 => 13

private noncomputable def denseRankDesc {n : ℕ} (f : Fin n → ℝ) (k : Fin n) : ℕ :=
  1 + ((Finset.univ.image f).filter fun v ↦ f k < v).card

private lemma denseRankDesc_eq_pair {n : ℕ} (p : Fin n → ℕ × ℕ) (hpos : ∀ j, 0 < (p j).2)
    (hinj : ∀ a b, (p a).1 * (p b).2 = (p b).1 * (p a).2 → p a = p b) (k : Fin n) :
    denseRankDesc (fun j ↦ ((p j).1 : ℝ) / ((p j).2 : ℝ)) k =
      1 + ((Finset.univ.image p).filter fun q ↦ (p k).1 * q.2 < q.1 * (p k).2).card := by
  classical
  let φ : ℕ × ℕ → ℝ := fun q ↦ (q.1 : ℝ) / (q.2 : ℝ)
  have hφ_inj : Set.InjOn φ (Finset.univ.image p : Set (ℕ × ℕ)) := by
    intro a ha b hb hab
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
    rcases ha with ⟨ja, rfl⟩
    rcases hb with ⟨jb, rfl⟩
    have hda : (0 : ℝ) < (p ja).2 := by exact_mod_cast hpos ja
    have hdb : (0 : ℝ) < (p jb).2 := by exact_mod_cast hpos jb
    dsimp only [φ] at hab
    rw [div_eq_div_iff hda.ne' hdb.ne'] at hab
    have hnat : (p ja).1 * (p jb).2 = (p jb).1 * (p ja).2 := by exact_mod_cast hab
    exact hinj ja jb hnat
  have himg : (Finset.univ.image fun j ↦ φ (p j)) = (Finset.univ.image p).image φ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨p j, ⟨j, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
  have hfilt : ((Finset.univ.image fun j ↦ φ (p j)).filter fun v ↦ φ (p k) < v) =
      ((Finset.univ.image p).filter fun q ↦ (p k).1 * q.2 < q.1 * (p k).2).image φ := by
    rw [himg, Finset.filter_image]
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, hlt⟩
      refine ⟨⟨j, rfl⟩, ?_⟩
      have hdk : (0 : ℝ) < (p k).2 := by exact_mod_cast hpos k
      have hdj : (0 : ℝ) < (p j).2 := by exact_mod_cast hpos j
      dsimp only [φ] at hlt
      rw [div_lt_div_iff₀ hdk hdj] at hlt
      exact_mod_cast hlt
    · rintro ⟨⟨j, rfl⟩, hlt⟩
      refine ⟨⟨j, rfl⟩, ?_⟩
      have hdk : (0 : ℝ) < (p k).2 := by exact_mod_cast hpos k
      have hdj : (0 : ℝ) < (p j).2 := by exact_mod_cast hpos j
      dsimp only [φ]
      rw [div_lt_div_iff₀ hdk hdj]
      exact_mod_cast hlt
  have hcard :
      (((Finset.univ.image p).filter fun q ↦ (p k).1 * q.2 < q.1 * (p k).2).image φ).card =
        ((Finset.univ.image p).filter fun q ↦ (p k).1 * q.2 < q.1 * (p k).2).card :=
    Finset.card_image_of_injOn (hφ_inj.mono (Finset.filter_subset _ _))
  simpa only [denseRankDesc, φ, hfilt] using congrArg (1 + ·) hcard

/-- Exact descending dense ranks of Stage 1 efficiency `E_k^1` match Table 2 parentheses
verbatim. -/
theorem iim_stage1_dense_ranks_eq_table2 (k : Fin 13) :
    1 + ((Finset.univ.image fun j ↦
      iimNetwork.model7Stage1Efficiency j (iimNetwork.relationalLinearEfficiency j 0) 0).filter
      fun v ↦
        iimNetwork.model7Stage1Efficiency k (iimNetwork.relationalLinearEfficiency k 0) 0 <
          v).card = iimTable2DenseRankE1 k := by
  have hfun :
      (fun j ↦ iimNetwork.model7Stage1Efficiency j (iimNetwork.relationalLinearEfficiency j 0) 0) =
        fun j ↦ ((iimStage1Pair j).1 : ℝ) / ((iimStage1Pair j).2 : ℝ) := by
    ext j
    rw [iim_model7_eq j, iimStage1Value_eq, natStage1Num_def, natStage1Den_def]
  change denseRankDesc
    (fun j ↦ iimNetwork.model7Stage1Efficiency j (iimNetwork.relationalLinearEfficiency j 0) 0) k =
    iimTable2DenseRankE1 k
  rw [hfun]
  have hpos : ∀ j : Fin 13, 0 < (iimStage1Pair j).2 := by decide
  have hinj : ∀ a b : Fin 13,
      (iimStage1Pair a).1 * (iimStage1Pair b).2 = (iimStage1Pair b).1 * (iimStage1Pair a).2 →
        iimStage1Pair a = iimStage1Pair b := by decide
  rw [denseRankDesc_eq_pair iimStage1Pair hpos hinj k]
  have hq : ∀ k : Fin 13,
      1 + ((Finset.univ.image iimStage1Pair).filter fun q ↦
        (iimStage1Pair k).1 * q.2 < q.1 * (iimStage1Pair k).2).card =
        iimTable2DenseRankE1 k := by decide
  exact hq k

/-- Exact descending ranks of Stage 2 efficiency `E_k^2` match Table 2 parentheses verbatim. -/
theorem iim_stage2_ranks_eq_table2 (k : Fin 13) :
    midrankDesc
      (fun j ↦ iimNetwork.model8Stage2Efficiency j (iimNetwork.relationalLinearEfficiency j 0) 0)
      k = (iimTable2RankE2 k : ℝ) := by
  have hfun :
      (fun j ↦ iimNetwork.model8Stage2Efficiency j (iimNetwork.relationalLinearEfficiency j 0) 0) =
        iimStage2Value := by
    ext j; exact iim_model8_eq j
  rw [hfun, midrankDesc_eq_rankDesc_of_injective iimStage2Value_injective, rankDesc_def]
  have hf : (Finset.univ.filter fun j ↦ iimStage2Value k < iimStage2Value j) =
      Finset.univ.filter fun j ↦
        natStage2Num k * natStage2Den j < natStage2Num j * natStage2Den k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iimStage2Value_eq]
    have hk : (0 : ℝ) < natStage2Den k := by exact_mod_cast natStage2Den_pos k
    have hj : (0 : ℝ) < natStage2Den j := by exact_mod_cast natStage2Den_pos j
    rw [div_lt_div_iff₀ hk hj]
    exact_mod_cast Iff.rfl
  rw [hf]
  have hq : ∀ k : Fin 13,
      1 + (Finset.univ.filter fun j ↦ natStage2Num k * natStage2Den j <
        natStage2Num j * natStage2Den k).card = iimTable2RankE2 k := by decide
  have hcast : ((1 + (Finset.univ.filter fun j ↦
      natStage2Num k * natStage2Den j < natStage2Num j * natStage2Den k).card : ℕ) : ℝ) =
      (iimTable2RankE2 k : ℝ) := by exact_mod_cast hq k
  simpa using hcast

/-- Exact descending ranks of `E_k` match Table 3 parentheses verbatim. -/
theorem iim_relational_ranks_eq_table3 (k : Fin 13) :
    midrankDesc (fun j ↦ iimNetwork.relationalLinearEfficiency j 0) k =
      (iimTable3RelRank k : ℝ) := by
  have hfun : (fun j ↦ iimNetwork.relationalLinearEfficiency j 0) = iimOverallRelValue := by
    ext j; exact iim_relational_eq j
  rw [hfun, midrankDesc_eq_rankDesc_of_injective iimOverallRelValue_injective, rankDesc_def]
  have hf : (Finset.univ.filter fun j ↦ iimOverallRelValue k < iimOverallRelValue j) =
      Finset.univ.filter fun j ↦ natRelNum k * natRelDen j < natRelNum j * natRelDen k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iimOverallRelValue_eq]
    have hk : (0 : ℝ) < natRelDen k := by exact_mod_cast natRelDen_pos k
    have hj : (0 : ℝ) < natRelDen j := by exact_mod_cast natRelDen_pos j
    rw [div_lt_div_iff₀ hk hj]
    exact_mod_cast Iff.rfl
  rw [hf]
  have hq : ∀ k : Fin 13,
      1 + (Finset.univ.filter fun j ↦ natRelNum k * natRelDen j <
        natRelNum j * natRelDen k).card = iimTable3RelRank k := by decide
  have hcast : ((1 + (Finset.univ.filter fun j ↦
      natRelNum k * natRelDen j < natRelNum j * natRelDen k).card : ℕ) : ℝ) =
      (iimTable3RelRank k : ℝ) := by exact_mod_cast hq k
  simpa using hcast

/-- Exact descending ranks of `E_k^{CCR}` match Table 3 parentheses verbatim. -/
theorem iim_ccr_ranks_eq_table3 (k : Fin 13) :
    midrankDesc (fun j ↦ iimNetwork.overallCcrLinearEfficiency j 0) k =
      (iimTable3CcrRank k : ℝ) := by
  have hfun : (fun j ↦ iimNetwork.overallCcrLinearEfficiency j 0) = iimOverallCcrValue := by
    ext j; exact iim_overallCcr_eq j
  rw [hfun, midrankDesc_eq_rankDesc_of_injective iimOverallCcrValue_injective, rankDesc_def]
  have hf : (Finset.univ.filter fun j ↦ iimOverallCcrValue k < iimOverallCcrValue j) =
      Finset.univ.filter fun j ↦ natCcrNum k * natCcrDen j < natCcrNum j * natCcrDen k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iimOverallCcrValue_eq]
    have hk : (0 : ℝ) < natCcrDen k := by exact_mod_cast natCcrDen_pos k
    have hj : (0 : ℝ) < natCcrDen j := by exact_mod_cast natCcrDen_pos j
    rw [div_lt_div_iff₀ hk hj]
    exact_mod_cast Iff.rfl
  rw [hf]
  have hq : ∀ k : Fin 13,
      1 + (Finset.univ.filter fun j ↦ natCcrNum k * natCcrDen j <
        natCcrNum j * natCcrDen k).card = iimTable3CcrRank k := by decide
  have hcast : ((1 + (Finset.univ.filter fun j ↦
      natCcrNum k * natCcrDen j < natCcrNum j * natCcrDen k).card : ℕ) : ℝ) =
      (iimTable3CcrRank k : ℝ) := by exact_mod_cast hq k
  simpa using hcast

/-- Spearman's rank correlation between exact relational network DEA efficiencies (`E_k`) and
conventional CCR efficiencies (`E_k^{CCR}`) across the 13 IIMs equals `167 / 182`
($\approx 0.9175824$, reported as `0.91758` in `Section 3.2`, line 448 and `Section 4`,
line 503). -/
theorem iim_spearmanRankCorr :
    spearmanRankCorr (fun j ↦ iimNetwork.relationalLinearEfficiency j 0)
      (fun j ↦ iimNetwork.overallCcrLinearEfficiency j 0) = 167 / 182 := by
  rw [spearmanRankCorr_def, spearmanRhoFromRanks_def]
  have hr1 : midrankDesc (fun j ↦ iimNetwork.relationalLinearEfficiency j 0) =
      fun k ↦ (iimTable3RelRank k : ℝ) := funext iim_relational_ranks_eq_table3
  have hr2 : midrankDesc (fun j ↦ iimNetwork.overallCcrLinearEfficiency j 0) =
      fun k ↦ (iimTable3CcrRank k : ℝ) := funext iim_ccr_ranks_eq_table3
  rw [hr1, hr2]
  have hsq : ∑ j : Fin 13,
      (((iimTable3RelRank j : ℤ) - (iimTable3CcrRank j : ℤ)) ^ 2) = 30 := by decide
  have hsqR : ∑ j : Fin 13, ((iimTable3RelRank j : ℝ) - (iimTable3CcrRank j : ℝ)) ^ 2 = 30 := by
    exact_mod_cast hsq
  rw [hsqR]
  norm_num

/-- Confirmation of the 5-decimal Spearman's rank correlation `0.91758` reported in
`Section 3.2` (line 448) and `Section 4` (line 503). -/
theorem iim_spearmanRankCorr_approx :
    |spearmanRankCorr (fun j ↦ iimNetwork.relationalLinearEfficiency j 0)
      (fun j ↦ iimNetwork.overallCcrLinearEfficiency j 0) - 91758 / 100000| <
      5 / 1000000 := by
  rw [iim_spearmanRankCorr]
  norm_num

end EmpiricalAnalysis

section NonVacuityAndErrata

private lemma iim_positive_eps_stage1_le (k j : Fin 13) :
    iimNetwork.intermediates j ⬝ᵥ (fun _ ↦ (1 : ℝ) / 1000) ≤
      iimNetwork.inputs j ⬝ᵥ (fun _ ↦ (1 : ℝ) / ((∑ i, iimInputNat k i : ℕ) : ℝ)) := by
  have hS_pos : 0 < ∑ i, iimInputNat k i := by
    have hnat : ∀ k : Fin 13, 0 < ∑ i, iimInputNat k i := by decide
    exact hnat k
  have hprimal1 : ∀ k j : Fin 13,
      iimInterNat j * ∑ i, iimInputNat k i ≤ 1000 * ∑ i, iimInputNat j i := by decide
  have hnat : (iimInterNat j : ℝ) * ((∑ i, iimInputNat k i : ℕ) : ℝ) ≤
      (1000 : ℝ) * (∑ i, (iimInputNat j i : ℝ)) := by
    simpa [Nat.cast_sum] using (by exact_mod_cast hprimal1 k j :
      ((iimInterNat j : ℕ) : ℝ) * ((∑ i, iimInputNat k i : ℕ) : ℝ) ≤
        ((1000 : ℕ) : ℝ) * ((∑ i, iimInputNat j i : ℕ) : ℝ))
  have hSR : (0 : ℝ) < ((∑ i, iimInputNat k i : ℕ) : ℝ) := by exact_mod_cast hS_pos
  have hdiv := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 1000) hSR).mpr (by
    simpa [mul_comm (1000 : ℝ)] using hnat)
  have hdotW : iimNetwork.intermediates j ⬝ᵥ (fun _ ↦ (1 : ℝ) / 1000) =
      (iimInterNat j : ℝ) / 1000 := by
    simp only [dotProduct, Fin.sum_univ_one, iimNetwork_intermediates_apply]
    ring
  have hdotU : iimNetwork.inputs j ⬝ᵥ (fun _ ↦ (1 : ℝ) / ((∑ i, iimInputNat k i : ℕ) : ℝ)) =
      (∑ i, (iimInputNat j i : ℝ)) / ((∑ i, iimInputNat k i : ℕ) : ℝ) := by
    simp only [dotProduct, iimNetwork_inputs_apply, div_eq_mul_inv, ← Finset.sum_mul, one_mul]
  linarith

private lemma iim_positive_eps_stage2_le (j : Fin 13) :
    iimNetwork.outputs j ⬝ᵥ (fun _ ↦ (1 : ℝ) / (10 : ℝ) ^ 11) ≤
      iimNetwork.intermediates j ⬝ᵥ (fun _ ↦ (1 : ℝ) / 1000) := by
  have hprimal2 : ∀ j : Fin 13, iimOutputNat j ≤ 10 ^ 8 * iimInterNat j := by decide
  have hnat : (iimOutputNat j : ℝ) ≤ (10 : ℝ) ^ 8 * (iimInterNat j : ℝ) := by
    exact_mod_cast hprimal2 j
  have hdotV : iimNetwork.outputs j ⬝ᵥ (fun _ ↦ (1 : ℝ) / (10 : ℝ) ^ 11) =
      (iimOutputNat j : ℝ) / (10 : ℝ) ^ 11 := by
    simp only [dotProduct, Fin.sum_univ_one, iimNetwork_outputs_apply]
    ring
  have hdotW : iimNetwork.intermediates j ⬝ᵥ (fun _ ↦ (1 : ℝ) / 1000) =
      (iimInterNat j : ℝ) / 1000 := by
    simp only [dotProduct, Fin.sum_univ_one, iimNetwork_intermediates_apply]
    ring
  linarith

/-- Strict positive-`ε` feasibility on `iimNetwork`: for every IIM `k : Fin 13`, setting
`ε = 10⁻¹²` yields a strictly positive Model 6 feasible multiplier triple `(u, v, w)` (and hence
feasible for Models 1, 2, 4, and 5 as well). -/
theorem iim_relationalLinear_positive_eps_feasible (k : Fin 13) :
    let ε : ℝ := (10 : ℝ)⁻¹ ^ 12
    0 < ε ∧ ∃ u v w, iimNetwork.IsRelationalLinearFeasible k ε u v w := by
  intro ε
  refine ⟨by norm_num [ε], ?_⟩
  let S : ℕ := ∑ i, iimInputNat k i
  have hS_pos : 0 < S := by
    have hnat : ∀ k : Fin 13, 0 < ∑ i, iimInputNat k i := by decide
    exact hnat k
  have hS_bound : ∀ k : Fin 13, ∑ i, iimInputNat k i ≤ 10 ^ 10 := by decide
  let u : Fin 3 → ℝ := fun _ ↦ 1 / (S : ℝ)
  let w : Fin 1 → ℝ := fun _ ↦ 1 / 1000
  let v : Fin 1 → ℝ := fun _ ↦ 1 / (10 : ℝ) ^ 11
  refine ⟨u, v, w, ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have hdot : iimNetwork.inputs k ⬝ᵥ u = (S : ℝ) / (S : ℝ) := by
      simp only [dotProduct, iimNetwork_inputs_apply, u, S]
      rw [← Finset.sum_mul, one_div, div_eq_mul_inv, Nat.cast_sum]
    have hSR : (S : ℝ) ≠ 0 := by exact_mod_cast hS_pos.ne'
    rw [hdot, div_self hSR]
  · exact sub_nonpos.mpr ((iim_positive_eps_stage2_le j).trans (iim_positive_eps_stage1_le k j))
  · exact sub_nonpos.mpr (iim_positive_eps_stage1_le k j)
  · exact sub_nonpos.mpr (iim_positive_eps_stage2_le j)
  · have hSR : (S : ℝ) ≤ (10 : ℝ) ^ 10 := by exact_mod_cast hS_bound k
    have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
    have h1 : (10 : ℝ)⁻¹ ^ 10 ≤ 1 / (S : ℝ) := by
      rw [one_div, inv_pow]
      exact inv_anti₀ hS_posR hSR
    have h2 : ε ≤ (10 : ℝ)⁻¹ ^ 10 := by norm_num [ε]
    exact h2.trans h1
  · norm_num [ε, v]
  · norm_num [ε, w]

/-- Joint intended-domain non-vacuity witness for `Theorem 1` (`model7` / `model8` equality at
$E_k = 1$) with strictly positive non-Archimedean floor $\varepsilon = 1/100$. -/
theorem twoStageTheorem1_positive_eps_witness :
    let P : TwoStageNetwork 2 1 1 1 :=
      ⟨fun j _ ↦ if j = 0 then 1 else 2, fun _ _ ↦ 1, fun _ _ ↦ 1⟩
    let ε : ℝ := 1 / 100
    0 < ε ∧
      (∀ i, 0 < P.inputs 0 i) ∧ (∀ d, 0 < P.intermediates 0 d) ∧ (∀ r, 0 < P.outputs 0 r) ∧
      (∃ u v w, P.IsRelationalLinearFeasible 0 ε u v w) ∧
      P.relationalLinearEfficiency 0 ε = 1 ∧
      P.model7Stage1Efficiency 0 1 ε = 1 ∧ P.model8Stage2Efficiency 0 1 ε = 1 := by
  intro P ε
  have hfeas : P.IsRelationalLinearFeasible 0 ε (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) := by
    refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp [P, dotProduct]
    · fin_cases j <;> simp [P, dotProduct]
    · fin_cases j <;> simp [P, dotProduct]
    · fin_cases j <;> simp [P, dotProduct]
    · norm_num [ε]
    · norm_num [ε]
    · norm_num [ε]
  have hrel_one : P.relationalLinearEfficiency 0 ε = 1 := by
    rw [TwoStageNetwork.relationalLinearEfficiency_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, _, _, _, hfeas, rfl⟩ ?_
      rintro val ⟨u, v, w, hf, rfl⟩
      exact hf.obj_le_one
    · refine le_csSup ⟨1, by rintro _ ⟨u, v, w, hf, rfl⟩; exact hf.obj_le_one⟩ ?_
      refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, hfeas, ?_⟩
      simp [ccrLinearObj_def, P, dotProduct]
  have hthm1 := P.model7_eq_one_and_model8_eq_one_of_relationalLinearEfficiency_eq_one
    (k := 0) (ε := ε) (by intro _; simp [P]) (by intro _; simp [P]) (by intro _; simp [P])
    (by norm_num [ε]) ⟨_, _, _, hfeas⟩ hrel_one
  exact ⟨by norm_num [ε], by intro _; simp [P], by intro _; simp [P], by intro _; simp [P],
    ⟨_, _, _, hfeas⟩, hrel_one, hthm1.1, hthm1.2⟩

/-- Non-degenerate multi-dimensional witness for `Theorem 1` (`TwoStageNetwork 2 2 2 2` with
distinct multi-dimensional inputs/intermediates and strictly positive $\varepsilon = 1/100$). -/
theorem twoStageTheorem1_multidim_witness :
    let P : TwoStageNetwork 2 2 2 2 :=
      ⟨fun j i ↦ if j = 0 then 1 else if i = 0 then 2 else 3,
       fun j d ↦ if j = 0 then 1 else if d = 0 then 1 else 2,
       fun _ _ ↦ 1⟩
    let ε : ℝ := 1 / 100
    0 < ε ∧
      (∀ i, 0 < P.inputs 0 i) ∧ (∀ d, 0 < P.intermediates 0 d) ∧ (∀ r, 0 < P.outputs 0 r) ∧
      (∃ u v w, P.IsRelationalLinearFeasible 0 ε u v w) ∧
      P.relationalLinearEfficiency 0 ε = 1 ∧
      P.model7Stage1Efficiency 0 1 ε = 1 ∧ P.model8Stage2Efficiency 0 1 ε = 1 := by
  intro P ε
  let u : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let v : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hfeas : P.IsRelationalLinearFeasible 0 ε u v w := by
    refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp only [P, u, dotProduct, Fin.sum_univ_two, ↓reduceIte]
      norm_num
    · fin_cases j <;>
        (simp only [P, u, v, dotProduct, Fin.sum_univ_two, Fin.isValue]; norm_num)
    · fin_cases j <;>
        (simp only [P, u, w, dotProduct, Fin.sum_univ_two, Fin.isValue]; norm_num)
    · fin_cases j <;>
        (simp only [P, v, w, dotProduct, Fin.sum_univ_two, Fin.isValue]; norm_num)
    · norm_num [ε, u]
    · norm_num [ε, v]
    · norm_num [ε, w]
  have hrel_one : P.relationalLinearEfficiency 0 ε = 1 := by
    rw [TwoStageNetwork.relationalLinearEfficiency_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, u, v, w, hfeas, rfl⟩ ?_
      rintro val ⟨u', v', w', hf, rfl⟩
      exact hf.obj_le_one
    · refine le_csSup ⟨1, by rintro _ ⟨u', v', w', hf, rfl⟩; exact hf.obj_le_one⟩ ?_
      refine ⟨u, v, w, hfeas, ?_⟩
      simp only [ccrLinearObj_def, P, v, dotProduct, Fin.sum_univ_two]
      norm_num
  have hthm1 := P.model7_eq_one_and_model8_eq_one_of_relationalLinearEfficiency_eq_one
    (k := 0) (ε := ε) (by intro _; simp [P]) (by intro _; simp [P]) (by intro _; simp [P])
    (by norm_num [ε]) ⟨u, v, w, hfeas⟩ hrel_one
  exact ⟨by norm_num [ε], by intro _; simp [P], by intro _; simp [P], by intro _; simp [P],
    ⟨u, v, w, hfeas⟩, hrel_one, hthm1.1, hthm1.2⟩

/-- Table 2 discrepancy for $D_5$ (IIM Indore): the printed Stage 2 score `0.0823` differs from
the exact `Model 8` Stage 2 efficiency `6687571977 / 80737545016` ($\approx 0.082831$). -/
theorem iim_d5_stage2_ne_table2 :
    iimNetwork.model8Stage2Efficiency 4 (iimNetwork.relationalLinearEfficiency 4 0) 0 ≠
      (823 : ℝ) / 10000 := by
  rw [iim_model8_eq 4, iimStage2Value_eq]
  have hden : (0 : ℝ) < natStage2Den 4 := by exact_mod_cast natStage2Den_pos 4
  have hnat : natStage2Num 4 * 10000 ≠ 823 * natStage2Den 4 := by decide
  intro heq
  rw [div_eq_div_iff hden.ne' (by norm_num : (10000 : ℝ) ≠ 0)] at heq
  have heq' : ((natStage2Num 4 * 10000 : ℕ) : ℝ) = ((823 * natStage2Den 4 : ℕ) : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using heq
  exact hnat (Nat.cast_injective heq')

/-- Sharper 4-decimal rounding erratum for $D_5$ (IIM Indore) in Table 2: the printed `0.0823`
is off from the exact `Model 8` Stage 2 efficiency by strictly more than `0.0005`, whereas the
true 4-decimal rounding is `0.0828`. -/
theorem iim_d5_stage2_rounding_erratum :
    (5 : ℝ) / 10000 <
      |iimNetwork.model8Stage2Efficiency 4 (iimNetwork.relationalLinearEfficiency 4 0) 0 -
        823 / 10000| ∧
    |iimNetwork.model8Stage2Efficiency 4 (iimNetwork.relationalLinearEfficiency 4 0) 0 -
        828 / 10000| < 5 / 100000 := by
  rw [iim_model8_eq 4, iimStage2Value_eq]
  have hnum : natStage2Num 4 = 13375143954 := by decide
  have hden : natStage2Den 4 = 161475090032 := by decide
  rw [hnum, hden]
  norm_num

/-- Table 3 discrepancy for $D_{13}$ (IIM Ranchi): the printed conventional CCR score `0052`
differs from the exact `Model 1` CCR efficiency `80731941072225 / 15575233796370401`
($\approx 0.00518335$). -/
theorem iim_d13_ccr_ne_table3 :
    iimNetwork.overallCcrLinearEfficiency 12 0 ≠ (52 : ℝ) := by
  rw [iim_overallCcr_eq 12, iimOverallCcrValue_eq]
  have hden : (0 : ℝ) < natCcrDen 12 := by exact_mod_cast natCcrDen_pos 12
  have hnat : natCcrNum 12 ≠ 52 * natCcrDen 12 := by decide
  intro heq
  rw [div_eq_iff hden.ne'] at heq
  have heq' : ((natCcrNum 12 : ℕ) : ℝ) = ((52 * natCcrDen 12 : ℕ) : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using heq
  exact hnat (Nat.cast_injective heq')

/-- 4-decimal rounding confirmation for $D_{13}$ (IIM Ranchi) in Table 3: the exact `Model 1` CCR
efficiency rounds to `0.0052`, confirming that Table 3's `0052` omits the decimal point. -/
theorem iim_d13_ccr_rounding_erratum :
    |iimNetwork.overallCcrLinearEfficiency 12 0 - 52 / 10000| < 5 / 100000 := by
  rw [iim_overallCcr_eq 12, iimOverallCcrValue_eq]
  have hnum : natCcrNum 12 = 1937566585733400 := by decide
  have hden : natCcrDen 12 = 373805611112889624 := by decide
  rw [hnum, hden]
  norm_num

/-- Section 3.2 (line 446) between-rank count discrepancy: under Table 2's dense ranking, 11 of
13 IIMs have $E_k$ rank inside the closed interval between $E_k^1$ and $E_k^2$ ranks (and 12 under
competition ranking `rankDesc`), rather than 10. -/
theorem iim_between_count_eq_eleven_ne_ten :
    (Finset.univ.filter fun k : Fin 13 ↦
      min (iimTable2DenseRankE1 k) (iimTable2RankE2 k) ≤ iimTable3RelRank k ∧
      iimTable3RelRank k ≤ max (iimTable2DenseRankE1 k) (iimTable2RankE2 k)).card = 11 ∧
    ((Finset.univ.filter fun k : Fin 13 ↦
      min (1 + (Finset.univ.filter fun j ↦
          natStage1Num k * natStage1Den j < natStage1Num j * natStage1Den k).card)
        (iimTable2RankE2 k) ≤ iimTable3RelRank k ∧
      iimTable3RelRank k ≤
        max (1 + (Finset.univ.filter fun j ↦
            natStage1Num k * natStage1Den j < natStage1Num j * natStage1Den k).card)
          (iimTable2RankE2 k)).card = 12) := by
  decide

end NonVacuityAndErrata

end Papers.arxiv_2206_01561
