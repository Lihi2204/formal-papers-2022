module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang, Csaba Sándor, "On disjoint
   sets", arXiv:2208.11357, https://arxiv.org/abs/2208.11357. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.DisjointDiffSets
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Preliminaries on Disjoint Difference Sets

This module formalizes the missing-sum asymptotics (`Proposition 1`), divergence, interval
block-packing bounds, halving limits, and quarter-flatness foundations for disjoint difference
sets `A, B ⊆ ℕ` achieving extremal upper product density `2` along a strictly increasing
positive sequence `x : ℕ → ℕ`, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_11357.missingSumCount`,
  `Papers.arxiv_2208_11357.missingSumCount_eq_sub`,
  `Papers.arxiv_2208_11357.missingSumCount_Icc_le`,
  `Papers.arxiv_2208_11357.missing_sum_upper_le`,
  `Papers.arxiv_2208_11357.proposition1`,
  `Papers.arxiv_2208_11357.tendsto_missing_sum_Icc_uniform`: exact missing-sum counting
  identities, interval upper bounds, and asymptotic vanishing (`o(x n)`) in `[0, 2 * x n]`.
- `Papers.arxiv_2208_11357.infinite_left`,
  `Papers.arxiv_2208_11357.infinite_right`,
  `Papers.arxiv_2208_11357.tendsto_realCount_left_atTop`,
  `Papers.arxiv_2208_11357.tendsto_realCount_right_atTop`,
  `Papers.arxiv_2208_11357.tendsto_half_div_left`,
  `Papers.arxiv_2208_11357.tendsto_half_div_right`,
  `Papers.arxiv_2208_11357.tendsto_quarter_prod_zero`,
  `Papers.arxiv_2208_11357.IsQuarterFlat`: divergence of both counting functions, midpoint
  halving limits `1 / 2`, and the vanishing quarter-interval product limit.
- `Papers.arxiv_2208_11357.ncard_Icc_le_of_two_sum_covers`,
  `Papers.arxiv_2208_11357.realCount_mul_ge_sub_missing`,
  `Papers.arxiv_2208_11357.three_block_middle_prod_le`,
  `Papers.arxiv_2208_11357.realCount_mul_le_add_missing`,
  `Papers.arxiv_2208_11357.tendsto_squeeze_missing`,
  `Papers.arxiv_2208_11357.tendsto_realCount_div_squeeze`: reusable interval packing and
  missing-sum squeeze bounds used in `Papers.arxiv-2208.11357.Proposition2`.

## Source correspondence

Corresponds to Section 2 (`Proposition 1` and the initial growth/halving part of
`Proposition 2`, lines 318–366) of `main.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2208_11357

/-! ### 1. Missing sums in `[0, 2 * X]` and asymptotic density -/

section Proposition1

/-- Number of integers in `[0, 2 * X]` not representable as `a + b` with `a ∈ A`, `b ∈ B`,
`a ≤ X`, and `b ≤ X`. -/
noncomputable def missingSumCount (A B : Set ℕ) (X : ℕ) : ℕ :=
  {m : ℕ | m ≤ 2 * X ∧ ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ X ∧ b ≤ X ∧ a + b = m}.ncard

/-- Definitional unfolding of `missingSumCount`. -/
theorem missingSumCount_def (A B : Set ℕ) (X : ℕ) :
    missingSumCount A B X =
      {m : ℕ | m ≤ 2 * X ∧ ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ X ∧ b ≤ X ∧ a + b = m}.ncard := rfl

private lemma missingSumCount_add_prod (A B : Set ℕ) (hAB : A.AreDisjointDiffSets B) (X : ℕ) :
    missingSumCount A B X + A.natCount X * B.natCount X = 2 * X + 1 := by
  let R : Set ℕ := {m : ℕ | m ≤ 2 * X ∧ ∃ a ∈ A, ∃ b ∈ B, a ≤ X ∧ b ≤ X ∧ a + b = m}
  let M : Set ℕ := {m : ℕ | m ≤ 2 * X ∧ ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ X ∧ b ≤ X ∧ a + b = m}
  have hfinIic : (Set.Iic (2 * X)).Finite := Set.finite_Iic (2 * X)
  have hpart : R ∪ M = Set.Iic (2 * X) := by
    ext m
    simp only [R, M, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Iic]
    constructor
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    · intro hm
      by_cases hex : ∃ a ∈ A, ∃ b ∈ B, a ≤ X ∧ b ≤ X ∧ a + b = m
      · exact Or.inl ⟨hm, hex⟩
      · exact Or.inr ⟨hm, hex⟩
  have hdisj : Disjoint R M :=
    Set.disjoint_left.mpr fun _ ⟨_, hex⟩ ⟨_, hnex⟩ ↦ hnex hex
  have hfinR : R.Finite := hfinIic.subset fun _ ⟨hm, _⟩ ↦ hm
  have hfinM : M.Finite := hfinIic.subset fun _ ⟨hm, _⟩ ↦ hm
  have hcard_union : R.ncard + M.ncard = 2 * X + 1 := by
    rw [← Set.ncard_union_eq hdisj hfinR hfinM, hpart]
    have hcoe : ((Finset.Iic (2 * X) : Finset ℕ) : Set ℕ) = Set.Iic (2 * X) := by
      ext k; simp
    rw [← hcoe, Set.ncard_coe_finset, Nat.card_Iic]
  have hR_prod : ((A ∩ Set.Iic X) ×ˢ (B ∩ Set.Iic X)).ncard = R.ncard := by
    refine Set.ncard_congr (fun p _ ↦ p.1 + p.2) ?_ ?_ ?_
    · rintro ⟨a, b⟩ ⟨⟨ha, haX⟩, ⟨hb, hbX⟩⟩
      simp only [Set.mem_Iic] at haX hbX
      exact ⟨by omega, a, ha, b, hb, haX, hbX, rfl⟩
    · intro p₁ p₂ hp₁ hp₂ heq
      exact (Set.areDisjointDiffSets_iff_injOn_add.mp hAB)
        (x₁ := p₁) (x₂ := p₂) ⟨hp₁.1.1, hp₁.2.1⟩ ⟨hp₂.1.1, hp₂.2.1⟩ heq
    · rintro m ⟨_, a, ha, b, hb, haX, hbX, rfl⟩
      exact ⟨(a, b), ⟨⟨ha, haX⟩, ⟨hb, hbX⟩⟩, rfl⟩
  rw [← hR_prod, Set.ncard_prod, ← Set.natCount_def, ← Set.natCount_def] at hcard_union
  rw [missingSumCount_def]
  change M.ncard + A.natCount X * B.natCount X = 2 * X + 1
  omega

/-- Exact formula for `missingSumCount`: for disjoint difference sets `A, B`, the number of
non-representable sums in `[0, 2 * X]` equals `2 * X + 1 - A.natCount X * B.natCount X`. -/
theorem missingSumCount_eq_sub {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B) (X : ℕ) :
    missingSumCount A B X = 2 * X + 1 - A.natCount X * B.natCount X := by
  have h := missingSumCount_add_prod A B hAB X
  omega

/-- Finset-filter formula for `missingSumCount`. -/
theorem missingSumCount_eq_card_filter (A B : Set ℕ) (X : ℕ)
    [DecidablePred (fun m ↦ ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ X ∧ b ≤ X ∧ a + b = m)] :
    missingSumCount A B X =
      ((Finset.Iic (2 * X)).filter
        (fun m ↦ ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ X ∧ b ≤ X ∧ a + b = m)).card := by
  rw [missingSumCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext m
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic, Set.mem_ofPred_eq]

/-- Set-cardinality bound on missing sums in any subinterval `Set.Icc u v ⊆ [0, 2 * X]`. -/
theorem missingSumCount_Icc_le {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {X u v : ℕ} (hv : v ≤ 2 * X) :
    {m : ℕ | m ∈ Set.Icc u v ∧ ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ X ∧ b ≤ X ∧ a + b = m}.ncard ≤
      2 * X + 1 - A.natCount X * B.natCount X := by
  rw [← missingSumCount_eq_sub hAB X, missingSumCount_def]
  refine Set.ncard_le_ncard ?_ ((Set.finite_Iic (2 * X)).subset fun _ h ↦ h.1)
  rintro m ⟨⟨_, hmv⟩, hm⟩
  exact ⟨hmv.trans hv, hm⟩

/-- For disjoint difference sets `A, B` and any interval `[u, v] ⊆ [0, 2 * X]`, the number of
elements of `[u, v]` not representable as `a + b` with `a ∈ A`, `b ∈ B`, `a ≤ X`, `b ≤ X` is
at most `2 * X + 1 - A.natCount X * B.natCount X`. -/
theorem missing_sum_upper_le {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {X u v : ℕ} (hv : v ≤ 2 * X)
    [DecidablePred (fun m ↦ ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ X ∧ b ≤ X ∧ a + b = m)] :
    ((Finset.Icc u v).filter
        (fun m ↦ ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ X ∧ b ≤ X ∧ a + b = m)).card ≤
      2 * X + 1 - A.natCount X * B.natCount X := by
  rw [← Set.ncard_coe_finset]
  have hsub : ((Finset.Icc u v).filter
      (fun m ↦ ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ X ∧ b ≤ X ∧ a + b = m) : Set ℕ) =
      {m : ℕ | m ∈ Set.Icc u v ∧ ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ X ∧ b ≤ X ∧ a + b = m} := by
    ext m
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq, Set.mem_Icc]
  rw [hsub]
  exact missingSumCount_Icc_le hAB hv

/-- Set-cardinality version of the missing-sum asymptotic: if `A, B ⊆ ℕ` have disjoint
differences and `A(x n) * B(x n) / x n → 2` along a strictly increasing positive sequence `x`,
then `missingSumCount A B (x n) / x n → 0`. -/
theorem tendsto_missingSumCount_div {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    Filter.Tendsto (fun n ↦ (missingSumCount A B (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 0) := by
  have hx_top : Filter.Tendsto (fun n ↦ (x n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hx_mono.tendsto_atTop
  have hinv : Filter.Tendsto (fun n ↦ (1 : ℝ) / (x n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hx_top
  have heq : ∀ n, (missingSumCount A B (x n) : ℝ) / (x n : ℝ) =
      2 + (1 : ℝ) / (x n : ℝ) -
        (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ) := by
    intro n
    have hxn_pos : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
    have hle : A.natCount (x n) * B.natCount (x n) ≤ 2 * x n + 1 :=
      hAB.natCount_mul_natCount_le (x n)
    rw [missingSumCount_eq_sub hAB (x n), Nat.cast_sub hle]
    simp only [Set.realCount_natCast]
    push_cast
    field_simp
  simp_rw [heq]
  have hcomb : Filter.Tendsto
      (fun n ↦ (2 : ℝ) + (1 : ℝ) / (x n : ℝ) -
        (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds ((2 + 0) - 2)) :=
    ((tendsto_const_nhds (x := (2 : ℝ))).add hinv).sub hlim
  simpa using hcomb

/-- If `A, B ⊆ ℕ` have disjoint differences and `A(x n) * B(x n) / x n → 2` along a strictly
increasing positive sequence `x`, then the fraction of integers in `[0, 2 * x n]` not
representable as `a + b` with `a ∈ A`, `b ∈ B`, `a ≤ x n`, `b ≤ x n` tends to `0`. -/
theorem proposition1 {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    [∀ n, DecidablePred (fun m ↦ ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ x n ∧ b ≤ x n ∧ a + b = m)] :
    Filter.Tendsto
      (fun n ↦ (((Finset.Iic (2 * x n)).filter
          (fun m ↦ ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ x n ∧ b ≤ x n ∧ a + b = m)).card : ℝ) /
        (x n : ℝ))
      Filter.atTop (nhds 0) := by
  have hcongr : ∀ n, (((Finset.Iic (2 * x n)).filter
      (fun m ↦ ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ x n ∧ b ≤ x n ∧ a + b = m)).card : ℝ) / (x n : ℝ) =
      (missingSumCount A B (x n) : ℝ) / (x n : ℝ) := fun n ↦ by
    rw [← missingSumCount_eq_card_filter A B (x n)]
  simp_rw [hcongr]
  exact tendsto_missingSumCount_div hAB hx_mono hx_pos hlim

/-- Uniform `o(x n)` upper bound on missing sums in arbitrary subintervals `[u, v] ⊆ [0, 2 * x n]`
(set-cardinality form). -/
theorem tendsto_missing_sum_ncard_Icc_uniform {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ u v : ℕ, u ≤ v → v ≤ 2 * x n →
      ({m : ℕ | m ∈ Set.Icc u v ∧
          ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ x n ∧ b ≤ x n ∧ a + b = m}.ncard : ℝ) / (x n : ℝ) < ε := by
  intro ε hε
  have ht := tendsto_missingSumCount_div hAB hx_mono hx_pos hlim
  filter_upwards [ht (Metric.ball_mem_nhds 0 hε)] with n hn u v _ hv
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
    abs_of_nonneg (by positivity)] at hn
  have hle : ({m : ℕ | m ∈ Set.Icc u v ∧
      ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ x n ∧ b ≤ x n ∧ a + b = m}.ncard : ℝ) ≤
      (missingSumCount A B (x n) : ℝ) := by
    exact_mod_cast (missingSumCount_eq_sub hAB (x n) ▸ missingSumCount_Icc_le hAB hv)
  have hdiv : ({m : ℕ | m ∈ Set.Icc u v ∧
      ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ x n ∧ b ≤ x n ∧ a + b = m}.ncard : ℝ) / (x n : ℝ) ≤
      (missingSumCount A B (x n) : ℝ) / (x n : ℝ) :=
    div_le_div_of_nonneg_right hle (by positivity)
  exact hdiv.trans_lt hn

/-- Uniform `o(x n)` upper bound on missing sums in arbitrary subintervals `[u, v] ⊆ [0, 2 * x n]`
(finset-filter form). -/
theorem tendsto_missing_sum_Icc_uniform {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    [∀ n, DecidablePred (fun m ↦ ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ x n ∧ b ≤ x n ∧ a + b = m)] :
    ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ u v : ℕ, u ≤ v → v ≤ 2 * x n →
      (((Finset.Icc u v).filter
          (fun m ↦ ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ x n ∧ b ≤ x n ∧ a + b = m)).card : ℝ) /
        (x n : ℝ) < ε := by
  intro ε hε
  filter_upwards [tendsto_missing_sum_ncard_Icc_uniform hAB hx_mono hx_pos hlim ε hε] with
    n hn u v huv hv
  have hcard := hn u v huv hv
  have heq : ((Finset.Icc u v).filter
      (fun m ↦ ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ x n ∧ b ≤ x n ∧ a + b = m)).card =
      {m : ℕ | m ∈ Set.Icc u v ∧
        ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ x n ∧ b ≤ x n ∧ a + b = m}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext m
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq, Set.mem_Icc]
  rwa [heq]

end Proposition1

/-! ### 2. Divergence, interval packing bounds, halving limits, and quarter-flatness -/

section HalfAndQuarter

/-- If `A, B ⊆ ℕ` have disjoint differences and `A(x n) * B(x n) / x n → 2` along a strictly
increasing positive sequence `x`, then `A` is infinite. -/
theorem infinite_left {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    A.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let M : ℕ := hfin.toFinset.sup id
  have hbd : ∀ n, (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ) ≤
      1 + (M + 1 : ℝ) / (x n : ℝ) := by
    intro n
    have hxn_pos : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
    have hsubA : A ∩ Set.Iic (x n) ⊆ A ∩ Set.Iic M := by
      rintro a ⟨haA, _⟩
      refine ⟨haA, Set.mem_Iic.mpr ?_⟩
      exact Finset.le_sup (f := id) (hfin.mem_toFinset.mpr haA)
    have hsubB : B ∩ Set.Iic (x n) ⊆ B ∩ Set.Iic (x n) := Set.Subset.rfl
    have hle := hAB.ncard_mul_ncard_le_of_sum_Icc
      (hsubA.trans (Set.inter_subset_inter_right A fun _ h ↦ ⟨Nat.zero_le _, h⟩))
      (hsubB.trans (Set.inter_subset_inter_right B fun _ h ↦ ⟨Nat.zero_le _, h⟩))
      (Nat.zero_le M) (Nat.zero_le (x n))
    rw [← Set.natCount_def, ← Set.natCount_def] at hle
    have hreal : (A.realCount (x n) * B.realCount (x n) : ℝ) ≤ (M : ℝ) + (x n : ℝ) + 1 := by
      simp only [Set.realCount_natCast]
      have hle' : ((A.natCount (x n) * B.natCount (x n) : ℕ) : ℝ) ≤ ((M + x n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show A.natCount (x n) * B.natCount (x n) ≤ M + x n + 1 by omega)
      push_cast at hle'
      linarith
    rw [div_le_iff₀ hxn_pos]
    calc (A.realCount (x n) * B.realCount (x n) : ℝ) ≤ (M : ℝ) + (x n : ℝ) + 1 := hreal
      _ = (1 + (M + 1 : ℝ) / (x n : ℝ)) * (x n : ℝ) := by field_simp; ring
  have hrhs : Filter.Tendsto (fun n ↦ 1 + (M + 1 : ℝ) / (x n : ℝ)) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n ↦ (M + 1 : ℝ) / (x n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hx_mono.tendsto_atTop)
    simpa using tendsto_const_nhds.add h0
  have hle_lim : (2 : ℝ) ≤ 1 :=
    le_of_tendsto_of_tendsto' hlim hrhs hbd
  linarith

/-- Symmetric infinitude of `B` under `A(x n) * B(x n) / x n → 2`. -/
theorem infinite_right {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    B.Infinite :=
  infinite_left hAB.symm hx_mono hx_pos (by simpa [mul_comm] using hlim)

/-- Divergence `A.realCount (x n) → ∞` in `ℕ` under `A(x n) * B(x n) / x n → 2`. -/
theorem tendsto_realCount_left_atTop {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    Filter.Tendsto (fun n ↦ A.realCount (x n)) Filter.atTop Filter.atTop := by
  have hinf := infinite_left hAB hx_mono hx_pos hlim
  exact (Set.tendsto_realCount_atTop_iff_infinite.mpr hinf).comp
    (tendsto_natCast_atTop_atTop.comp hx_mono.tendsto_atTop)

/-- Divergence `B.realCount (x n) → ∞` in `ℕ` under `A(x n) * B(x n) / x n → 2`. -/
theorem tendsto_realCount_right_atTop {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    Filter.Tendsto (fun n ↦ B.realCount (x n)) Filter.atTop Filter.atTop :=
  tendsto_realCount_left_atTop hAB.symm hx_mono hx_pos (by simpa [mul_comm] using hlim)

/-- Divergence `(A.realCount (x n) : ℝ) → ∞` in `ℝ` under `A(x n) * B(x n) / x n → 2`. -/
theorem tendsto_realCount_left_atTop_real {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    Filter.Tendsto (fun n ↦ (A.realCount (x n) : ℝ)) Filter.atTop Filter.atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_realCount_left_atTop hAB hx_mono hx_pos hlim)

/-- Divergence `(B.realCount (x n) : ℝ) → ∞` in `ℝ` under `A(x n) * B(x n) / x n → 2`. -/
theorem tendsto_realCount_right_atTop_real {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    Filter.Tendsto (fun n ↦ (B.realCount (x n) : ℝ)) Filter.atTop Filter.atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_realCount_right_atTop hAB hx_mono hx_pos hlim)

/-- Missing-sum cardinality bound for `[u, v] ⊆ [0, 2 * X]` covered by two product blocks. -/
theorem ncard_Icc_le_of_two_sum_covers {A B SA1 SB1 SA2 SB2 : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) {X u v : ℕ} (hv : v ≤ 2 * X)
    (hfin1 : SA1.Finite) (hfin2 : SB1.Finite) (hfin3 : SA2.Finite) (hfin4 : SB2.Finite)
    (hcover : ∀ m ∈ Set.Icc u v, ∀ a ∈ A, ∀ b ∈ B, a ≤ X → b ≤ X → a + b = m →
      (a ∈ SA1 ∧ b ∈ SB1) ∨ (a ∈ SA2 ∧ b ∈ SB2)) :
    (Set.Icc u v).ncard ≤
      SA1.ncard * SB1.ncard + SA2.ncard * SB2.ncard + missingSumCount A B X := by
  let R : Set ℕ := {m : ℕ | m ∈ Set.Icc u v ∧ ∃ a ∈ A, ∃ b ∈ B, a ≤ X ∧ b ≤ X ∧ a + b = m}
  let M : Set ℕ := {m : ℕ | m ∈ Set.Icc u v ∧ ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ X ∧ b ≤ X ∧ a + b = m}
  have hfin : (Set.Icc u v).Finite := Set.finite_Icc u v
  have hpart : R ∪ M = Set.Icc u v := by
    ext m; simp only [R, M, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    · intro hm
      by_cases hex : ∃ a ∈ A, ∃ b ∈ B, a ≤ X ∧ b ≤ X ∧ a + b = m
      · exact Or.inl ⟨hm, hex⟩
      · exact Or.inr ⟨hm, hex⟩
  have hdisj : Disjoint R M := Set.disjoint_left.mpr fun _ ⟨_, hex⟩ ⟨_, hnex⟩ ↦ hnex hex
  have hcard_union : R.ncard + M.ncard = (Set.Icc u v).ncard := by
    rw [← Set.ncard_union_eq hdisj (hfin.subset fun _ h ↦ h.1) (hfin.subset fun _ h ↦ h.1), hpart]
  have hp1 : (SA1 ×ˢ SB1).Finite := hfin1.prod hfin2
  have hp2 : (SA2 ×ˢ SB2).Finite := hfin3.prod hfin4
  have hR_sub : R ⊆ (fun p : ℕ × ℕ ↦ p.1 + p.2) '' (SA1 ×ˢ SB1) ∪
      (fun p : ℕ × ℕ ↦ p.1 + p.2) '' (SA2 ×ˢ SB2) := by
    rintro m ⟨hm, a, ha, b, hb, haX, hbX, rfl⟩
    rcases hcover (a + b) hm a ha b hb haX hbX rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(a, b), ⟨h1, h2⟩, rfl⟩
    · exact Or.inr ⟨(a, b), ⟨h1, h2⟩, rfl⟩
  have hR_le : R.ncard ≤ SA1.ncard * SB1.ncard + SA2.ncard * SB2.ncard := by
    have h1 := Set.ncard_le_ncard hR_sub ((hp1.image _).union (hp2.image _))
    have h2 := Set.ncard_union_le ((fun p : ℕ × ℕ ↦ p.1 + p.2) '' (SA1 ×ˢ SB1))
      ((fun p : ℕ × ℕ ↦ p.1 + p.2) '' (SA2 ×ˢ SB2))
    have h3 := Set.ncard_image_le (f := fun p : ℕ × ℕ ↦ p.1 + p.2) hp1
    have h4 := Set.ncard_image_le (f := fun p : ℕ × ℕ ↦ p.1 + p.2) hp2
    rw [Set.ncard_prod] at h3 h4; omega
  have hM_le : M.ncard ≤ missingSumCount A B X := by
    rw [missingSumCount_eq_sub hAB X]; exact missingSumCount_Icc_le hAB hv
  omega

private lemma ncard_Icc_le_of_sum_cover {A B S_A S_B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {X u v : ℕ} (hv : v ≤ 2 * X) (hSA_fin : S_A.Finite) (hSB_fin : S_B.Finite)
    (hcover : ∀ m ∈ Set.Icc u v, ∀ a ∈ A, ∀ b ∈ B, a ≤ X → b ≤ X → a + b = m →
      a ∈ S_A ∧ b ∈ S_B) :
    (Set.Icc u v).ncard ≤ S_A.ncard * S_B.ncard + missingSumCount A B X := by
  have h := ncard_Icc_le_of_two_sum_covers hAB hv hSA_fin hSB_fin Set.finite_empty
    Set.finite_empty fun m hm a ha b hb haX hbX hab ↦ Or.inl (hcover m hm a ha b hb haX hbX hab)
  simpa using h

/-- Lower bound `y - missingSumCount A B X ≤ A.realCount y * B.realCount y` for `0 ≤ y ≤ X`. -/
theorem realCount_mul_ge_sub_missing {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {X : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (hyX : y ≤ (X : ℝ)) :
    y - (missingSumCount A B X : ℝ) ≤ (A.realCount y : ℝ) * (B.realCount y : ℝ) := by
  let Y : ℕ := ⌊y⌋₊
  have hYX : Y ≤ 2 * X := by
    have h1 : Y ≤ X := Nat.floor_le_of_le (by exact_mod_cast hyX)
    omega
  have hfinY : (Set.Iic Y).Finite := Set.finite_Iic Y
  have hcov := ncard_Icc_le_of_sum_cover hAB (u := 0) (v := Y) hYX
    (hfinY.subset Set.inter_subset_right) (hfinY.subset Set.inter_subset_right)
    fun m hm a ha b hb _ _ hab ↦ by
      simp only [Set.mem_Icc] at hm
      exact ⟨⟨ha, Set.mem_Iic.mpr (by omega)⟩, ⟨hb, Set.mem_Iic.mpr (by omega)⟩⟩
  have hIcc : (Set.Icc 0 Y).ncard = Y + 1 := by
    have hcoe : ((Finset.Icc 0 Y : Finset ℕ) : Set ℕ) = Set.Icc 0 Y := by ext k; simp
    rw [← hcoe, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  rw [hIcc, ← Set.natCount_def, ← Set.natCount_def] at hcov
  have hnat : ((Y + 1 : ℕ) : ℝ) ≤
      ((A.natCount Y * B.natCount Y + missingSumCount A B X : ℕ) : ℝ) := by
    exact_mod_cast hcov
  have hy_lt : y < (Y : ℝ) + 1 := Nat.lt_floor_add_one y
  rw [A.realCount_eq_natCount_floor hy0, B.realCount_eq_natCount_floor hy0]
  push_cast at hnat
  linarith

private lemma upper_tail_mul_ge_sub_missing {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {X : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (hyX : y ≤ (X : ℝ)) :
    y - (missingSumCount A B X : ℝ) ≤
      ((A.realCount (X : ℝ) - A.realCount ((X : ℝ) - y) : ℕ) : ℝ) *
        ((B.realCount (X : ℝ) - B.realCount ((X : ℝ) - y) : ℕ) : ℝ) := by
  let z : ℝ := (X : ℝ) - y
  have hz0 : 0 ≤ z := sub_nonneg.mpr hyX
  have hXz_nonneg : 0 ≤ (X : ℝ) + z := by linarith
  have hXz_le : (X : ℝ) + z ≤ ((2 * X : ℕ) : ℝ) := by push_cast; linarith
  let U : ℕ := ⌊(X : ℝ) + z⌋₊
  have hU_le : U ≤ 2 * X := Nat.floor_le_of_le hXz_le
  let SA : Set ℕ := {a : ℕ | a ∈ A ∧ z < (a : ℝ) ∧ (a : ℝ) ≤ (X : ℝ)}
  let SB : Set ℕ := {b : ℕ | b ∈ B ∧ z < (b : ℝ) ∧ (b : ℝ) ≤ (X : ℝ)}
  have hSA_fin : SA.Finite := (Set.finite_Iic X).subset fun a ⟨_, _, haX⟩ ↦ by exact_mod_cast haX
  have hSB_fin : SB.Finite := (Set.finite_Iic X).subset fun b ⟨_, _, hbX⟩ ↦ by exact_mod_cast hbX
  have hcov := ncard_Icc_le_of_sum_cover hAB (u := U + 1) (v := 2 * X) le_rfl hSA_fin hSB_fin
    fun m hm a ha b hb haX hbX hab ↦ by
      simp only [Set.mem_Icc] at hm
      have hm_gt : (X : ℝ) + z < (m : ℝ) :=
        Nat.lt_of_floor_lt (Nat.succ_le_iff.mp hm.1)
      have haR : (a : ℝ) ≤ (X : ℝ) := by exact_mod_cast haX
      have hbR : (b : ℝ) ≤ (X : ℝ) := by exact_mod_cast hbX
      have hm_eq : (a : ℝ) + (b : ℝ) = (m : ℝ) := by exact_mod_cast hab
      exact ⟨⟨ha, by linarith, haR⟩, ⟨hb, by linarith, hbR⟩⟩
  have hIcc : (Set.Icc (U + 1) (2 * X)).ncard = 2 * X - U := by
    have hcoe : ((Finset.Icc (U + 1) (2 * X) : Finset ℕ) : Set ℕ) = Set.Icc (U + 1) (2 * X) := by
      ext k; simp
    rw [← hcoe, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  rw [hIcc, ← Set.realCount_sub_realCount_eq_ncard_Ioc A (by linarith : z ≤ (X : ℝ)),
    ← Set.realCount_sub_realCount_eq_ncard_Ioc B (by linarith : z ≤ (X : ℝ))] at hcov
  have hreal : ((2 * X - U : ℕ) : ℝ) ≤
      (((A.realCount (X : ℝ) - A.realCount z) * (B.realCount (X : ℝ) - B.realCount z) +
        missingSumCount A B X : ℕ) : ℝ) := by exact_mod_cast hcov
  rw [Nat.cast_sub hU_le] at hreal
  have hU_fl : (U : ℝ) ≤ (X : ℝ) + z := Nat.floor_le hXz_nonneg
  push_cast at hreal
  linarith

private lemma int_abs_lt_real_le_floor {k : ℤ} {y : ℝ}
    (hk : |(k : ℝ)| < y) : -(⌊y⌋₊ : ℤ) ≤ k ∧ k ≤ (⌊y⌋₊ : ℤ) := by
  rw [abs_lt] at hk
  have h1 : k ≤ (⌊y⌋₊ : ℤ) := by
    by_contra hgt
    have hge : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by omega : (⌊y⌋₊ + 1 : ℤ) ≤ k)
    push_cast at hge
    linarith [Nat.lt_floor_add_one y]
  have h2 : -(⌊y⌋₊ : ℤ) ≤ k := by
    by_contra hlt
    have hle : (k : ℝ) ≤ -((⌊y⌋₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k ≤ -((⌊y⌋₊ + 1 : ℕ) : ℤ))
    push_cast at hle
    linarith [Nat.lt_floor_add_one y]
  exact ⟨h2, h1⟩

private lemma three_block_diff_le {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {X : ℕ} {y u v : ℝ} (hy0 : 0 ≤ y) (hyu : y ≤ u) (huv : u ≤ v) (hvz : v ≤ (X : ℝ) - y)
    (hvu : v - u ≤ y) :
    (A.realCount y * B.realCount y : ℝ) +
      ((A.realCount v - A.realCount u : ℕ) : ℝ) * ((B.realCount v - B.realCount u : ℕ) : ℝ) +
      ((A.realCount (X : ℝ) - A.realCount ((X : ℝ) - y) : ℕ) : ℝ) *
        ((B.realCount (X : ℝ) - B.realCount ((X : ℝ) - y) : ℕ) : ℝ) ≤ 2 * y + 1 := by
  let z : ℝ := (X : ℝ) - y
  have hyX : y ≤ (X : ℝ) := by linarith
  have hzX : z ≤ (X : ℝ) := by linarith
  let SA0 : Set ℕ := {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ y}
  let SB0 : Set ℕ := {b : ℕ | b ∈ B ∧ (b : ℝ) ≤ y}
  let SA1 : Set ℕ := {a : ℕ | a ∈ A ∧ u < (a : ℝ) ∧ (a : ℝ) ≤ v}
  let SB1 : Set ℕ := {b : ℕ | b ∈ B ∧ u < (b : ℝ) ∧ (b : ℝ) ≤ v}
  let SA2 : Set ℕ := {a : ℕ | a ∈ A ∧ z < (a : ℝ) ∧ (a : ℝ) ≤ (X : ℝ)}
  let SB2 : Set ℕ := {b : ℕ | b ∈ B ∧ z < (b : ℝ) ∧ (b : ℝ) ≤ (X : ℝ)}
  let SA : Fin 3 → Set ℕ := ![SA0, SA1, SA2]
  let SB : Fin 3 → Set ℕ := ![SB0, SB1, SB2]
  have hfinA : ∀ i ∈ (Finset.univ : Finset (Fin 3)), (SA i).Finite := fun i _ ↦ by
    fin_cases i
    · exact (Set.finite_Iic X).subset fun a ⟨_, ha⟩ ↦ by exact_mod_cast ha.trans hyX
    · exact (Set.finite_Iic X).subset fun a ⟨_, _, ha⟩ ↦ by exact_mod_cast ha.trans (hvz.trans hzX)
    · exact (Set.finite_Iic X).subset fun a ⟨_, _, ha⟩ ↦ by exact_mod_cast ha
  have hfinB : ∀ i ∈ (Finset.univ : Finset (Fin 3)), (SB i).Finite := fun i _ ↦ by
    fin_cases i
    · exact (Set.finite_Iic X).subset fun b ⟨_, hb⟩ ↦ by exact_mod_cast hb.trans hyX
    · exact (Set.finite_Iic X).subset fun b ⟨_, _, hb⟩ ↦ by exact_mod_cast hb.trans (hvz.trans hzX)
    · exact (Set.finite_Iic X).subset fun b ⟨_, _, hb⟩ ↦ by exact_mod_cast hb
  have hdisj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
      fun i ↦ SA i ×ˢ SB i := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro p hp1 hp2
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · have := hp1.1.2; have := hp2.1.2.1; linarith
    · have := hp1.1.2; have := hp2.1.2.1; linarith
    · have := hp1.1.2.1; have := hp2.1.2; linarith
    · exact hij rfl
    · have := hp1.1.2.2; have := hp2.1.2.1; linarith
    · have := hp1.1.2.1; have := hp2.1.2; linarith
    · have := hp1.1.2.1; have := hp2.1.2.2; linarith
    · exact hij rfl
  let F : ℕ := ⌊y⌋₊
  have hsum := hAB.sum_ncard_mul_ncard_le_of_diff_mem_Icc (s := Finset.univ)
    (S_A := SA) (S_B := SB)
    (fun i _ ↦ by fin_cases i <;> exact fun _ h ↦ h.1)
    (fun i _ ↦ by fin_cases i <;> exact fun _ h ↦ h.1)
    hfinA hfinB hdisj (L := -(F : ℤ)) (R := (F : ℤ)) (by omega)
    fun i _ a ha b hb ↦ by
      have habs : |((a : ℤ) - (b : ℤ) : ℝ)| < y ∨
          (-(F : ℤ) ≤ (a : ℤ) - (b : ℤ) ∧ (a : ℤ) - (b : ℤ) ≤ (F : ℤ)) := by
        fin_cases i
        · right
          have haF : a ≤ F := Nat.le_floor ha.2
          have hbF : b ≤ F := Nat.le_floor hb.2
          omega
        · left
          rw [abs_lt]
          have ha1 := ha.2.1; have ha2 := ha.2.2
          have hb1 := hb.2.1; have hb2 := hb.2.2
          push_cast
          constructor <;> linarith
        · left
          rw [abs_lt]
          have ha1 := ha.2.1; have ha2 := ha.2.2
          have hb1 := hb.2.1; have hb2 := hb.2.2
          push_cast
          constructor <;> linarith
      rcases habs with hlt | hmem
      · exact int_abs_lt_real_le_floor (by simpa using hlt)
      · exact hmem
  rw [Fin.sum_univ_three] at hsum
  dsimp only [SA, SB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsum
  have h0A : SA0.ncard = A.realCount y := by rw [Set.realCount_def]
  have h0B : SB0.ncard = B.realCount y := by rw [Set.realCount_def]
  have h1A : SA1.ncard = A.realCount v - A.realCount u :=
    (Set.realCount_sub_realCount_eq_ncard_Ioc A huv).symm
  have h1B : SB1.ncard = B.realCount v - B.realCount u :=
    (Set.realCount_sub_realCount_eq_ncard_Ioc B huv).symm
  have h2A : SA2.ncard = A.realCount (X : ℝ) - A.realCount z :=
    (Set.realCount_sub_realCount_eq_ncard_Ioc A hzX).symm
  have h2B : SB2.ncard = B.realCount (X : ℝ) - B.realCount z :=
    (Set.realCount_sub_realCount_eq_ncard_Ioc B hzX).symm
  have hsum_nat : SA0.ncard * SB0.ncard + SA1.ncard * SB1.ncard + SA2.ncard * SB2.ncard ≤
      2 * F + 1 := by omega
  rw [h0A, h0B, h1A, h1B, h2A, h2B] at hsum_nat
  have hreal : ((A.realCount y * B.realCount y +
      (A.realCount v - A.realCount u) * (B.realCount v - B.realCount u) +
      (A.realCount (X : ℝ) - A.realCount z) * (B.realCount (X : ℝ) - B.realCount z) : ℕ) : ℝ) ≤
      ((2 * F + 1 : ℕ) : ℝ) := by exact_mod_cast hsum_nat
  have hF : (F : ℝ) ≤ y := Nat.floor_le hy0
  push_cast at hreal ⊢
  linarith

private lemma two_block_diff_le {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {X : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (h2y : 2 * y ≤ (X : ℝ)) :
    (A.realCount y * B.realCount y : ℝ) +
      ((A.realCount (X : ℝ) - A.realCount ((X : ℝ) - y) : ℕ) : ℝ) *
        ((B.realCount (X : ℝ) - B.realCount ((X : ℝ) - y) : ℕ) : ℝ) ≤ 2 * y + 1 := by
  have h := three_block_diff_le hAB (X := X) (y := y) (u := y) (v := y) hy0 le_rfl le_rfl
    (by linarith) (by linarith)
  simpa using h

/-- Three-block product bound on `(u, v]` between `[0, y]` and `(X - y, X]`. -/
theorem three_block_middle_prod_le {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {X : ℕ} {y u v : ℝ} (hy0 : 0 ≤ y) (hyu : y ≤ u) (huv : u ≤ v) (hvz : v ≤ (X : ℝ) - y)
    (hvu : v - u ≤ y) :
    ((A.realCount v - A.realCount u : ℕ) : ℝ) * ((B.realCount v - B.realCount u : ℕ) : ℝ) ≤
      2 * (missingSumCount A B X : ℝ) + 1 := by
  have h1 := realCount_mul_ge_sub_missing hAB hy0 (by linarith : y ≤ (X : ℝ))
  have h2 := upper_tail_mul_ge_sub_missing hAB hy0 (by linarith : y ≤ (X : ℝ))
  have h3 := three_block_diff_le hAB hy0 hyu huv hvz hvu
  linarith

/-- Upper bound `A.realCount y * B.realCount y ≤ y + missingSumCount A B X + 1` for
`2 * y ≤ X`. -/
theorem realCount_mul_le_add_missing {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {X : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (h2y : 2 * y ≤ (X : ℝ)) :
    (A.realCount y : ℝ) * (B.realCount y : ℝ) ≤ y + (missingSumCount A B X : ℝ) + 1 := by
  have h2 := upper_tail_mul_ge_sub_missing hAB hy0 (by linarith : y ≤ (X : ℝ))
  have h3 := two_block_diff_le hAB hy0 h2y
  linarith

/-- Missing-sum squeeze convergence `f n / x n → c` when `f` is trapped around `c * x n`. -/
theorem tendsto_squeeze_missing {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    {f : ℕ → ℝ} {c : ℝ}
    (hlo : ∀ n, c * (x n : ℝ) - (missingSumCount A B (x n) : ℝ) ≤ f n)
    (hhi : ∀ n, f n ≤ c * (x n : ℝ) + (missingSumCount A B (x n) : ℝ) + 1) :
    Filter.Tendsto (fun n ↦ f n / (x n : ℝ)) Filter.atTop (nhds c) := by
  have hm := tendsto_missingSumCount_div hAB hx_mono hx_pos hlim
  have hinv : Filter.Tendsto (fun n ↦ (1 : ℝ) / (x n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hx_mono.tendsto_atTop)
  have htlo : Filter.Tendsto (fun n ↦ c - (missingSumCount A B (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds c) := by simpa using (tendsto_const_nhds (x := c)).sub hm
  have hthi : Filter.Tendsto
      (fun n ↦ c + (missingSumCount A B (x n) : ℝ) / (x n : ℝ) + 1 / (x n : ℝ))
      Filter.atTop (nhds c) := by simpa using ((tendsto_const_nhds (x := c)).add hm).add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le htlo hthi ?_ ?_
  · intro n; dsimp only
    have hxpos : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
    rw [le_div_iff₀ hxpos]
    calc (c - (missingSumCount A B (x n) : ℝ) / (x n : ℝ)) * (x n : ℝ)
        = c * (x n : ℝ) - (missingSumCount A B (x n) : ℝ) := by field_simp
      _ ≤ f n := hlo n
  · intro n; dsimp only
    have hxpos : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
    rw [div_le_iff₀ hxpos]
    calc f n ≤ c * (x n : ℝ) + (missingSumCount A B (x n) : ℝ) + 1 := hhi n
      _ = (c + (missingSumCount A B (x n) : ℝ) / (x n : ℝ) + 1 / (x n : ℝ)) * (x n : ℝ) := by
          field_simp

/-- Monotone squeeze convergence for `S.realCount (g n) / S.realCount (x n)`. -/
theorem tendsto_realCount_div_squeeze {S : Set ℕ} {x : ℕ → ℕ} {f g h : ℕ → ℝ} {L : ℝ}
    (hf : Filter.Tendsto (fun n ↦ (S.realCount (f n) : ℝ) / (S.realCount (x n) : ℝ))
      Filter.atTop (nhds L))
    (hh : Filter.Tendsto (fun n ↦ (S.realCount (h n) : ℝ) / (S.realCount (x n) : ℝ))
      Filter.atTop (nhds L))
    (hfg : ∀ n, f n ≤ g n) (hgh : ∀ n, g n ≤ h n) :
    Filter.Tendsto (fun n ↦ (S.realCount (g n) : ℝ) / (S.realCount (x n) : ℝ))
      Filter.atTop (nhds L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hf hh
    (fun n ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (S.realCount_mono (hfg n)))
      (Nat.cast_nonneg _))
    (fun n ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (S.realCount_mono (hgh n)))
      (Nat.cast_nonneg _))

private lemma tendsto_half_prod_div {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    Filter.Tendsto
      (fun n ↦ (A.realCount ((x n : ℝ) / 2) * B.realCount ((x n : ℝ) / 2) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds (1 / 2)) :=
  tendsto_squeeze_missing hAB hx_mono hx_pos hlim
    (fun n ↦ by
      have h := realCount_mul_ge_sub_missing hAB (X := x n) (y := (x n : ℝ) / 2)
        (by positivity) (by linarith)
      linarith)
    (fun n ↦ by
      have h := realCount_mul_le_add_missing hAB (X := x n) (y := (x n : ℝ) / 2)
        (by positivity) (by linarith)
      linarith)

private lemma tendsto_upper_half_prod_div {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    Filter.Tendsto
      (fun n ↦ (((A.realCount (x n) - A.realCount ((x n : ℝ) / 2) : ℕ) : ℝ) *
        ((B.realCount (x n) - B.realCount ((x n : ℝ) / 2) : ℕ) : ℝ)) / (x n : ℝ))
      Filter.atTop (nhds (1 / 2)) :=
  tendsto_squeeze_missing hAB hx_mono hx_pos hlim
    (fun n ↦ by
      have h := upper_tail_mul_ge_sub_missing hAB (X := x n) (y := (x n : ℝ) / 2)
        (by positivity) (by linarith)
      rw [show (x n : ℝ) - (x n : ℝ) / 2 = (x n : ℝ) / 2 by ring] at h
      linarith)
    (fun n ↦ by
      have h1 := realCount_mul_ge_sub_missing hAB (X := x n) (y := (x n : ℝ) / 2)
        (by positivity) (by linarith)
      have h2 := two_block_diff_le hAB (X := x n) (y := (x n : ℝ) / 2)
        (by positivity) (by linarith)
      rw [show (x n : ℝ) - (x n : ℝ) / 2 = (x n : ℝ) / 2 by ring] at h2
      linarith)

private lemma tendsto_half_div_pair {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    Filter.Tendsto (fun n ↦ (A.realCount ((x n : ℝ) / 2) : ℝ) / (A.realCount (x n) : ℝ))
        Filter.atTop (nhds (1 / 2)) ∧
      Filter.Tendsto (fun n ↦ (B.realCount ((x n : ℝ) / 2) : ℝ) / (B.realCount (x n) : ℝ))
        Filter.atTop (nhds (1 / 2)) := by
  let α : ℕ → ℝ := fun n ↦ (A.realCount ((x n : ℝ) / 2) : ℝ) / (A.realCount (x n) : ℝ)
  let β : ℕ → ℝ := fun n ↦ (B.realCount ((x n : ℝ) / 2) : ℝ) / (B.realCount (x n) : ℝ)
  have hAB_pos : ∀ᶠ n in Filter.atTop, 0 < A.realCount (x n) ∧ 0 < B.realCount (x n) := by
    have hA := tendsto_realCount_left_atTop hAB hx_mono hx_pos hlim
    have hB := tendsto_realCount_right_atTop hAB hx_mono hx_pos hlim
    filter_upwards [hA (Filter.Ici_mem_atTop 1), hB (Filter.Ici_mem_atTop 1)] with n ha hb
    exact ⟨ha, hb⟩
  have hhalf := tendsto_half_prod_div hAB hx_mono hx_pos hlim
  have hup := tendsto_upper_half_prod_div hAB hx_mono hx_pos hlim
  have hab_lim : Filter.Tendsto (fun n ↦ α n * β n) Filter.atTop (nhds (1 / 4)) := by
    have hdiv : Filter.Tendsto
        (fun n ↦ ((A.realCount ((x n : ℝ) / 2) * B.realCount ((x n : ℝ) / 2) : ℝ) / (x n : ℝ)) /
          ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ)))
        Filter.atTop (nhds ((1 / 2) / 2)) :=
      hhalf.div hlim (by norm_num)
    rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hAB_pos] with n ⟨_, _⟩
    have hx0 : (x n : ℝ) ≠ 0 := by exact_mod_cast (hx_pos n).ne'
    dsimp only [α, β]
    rw [Set.realCount_natCast, Set.realCount_natCast]
    field_simp
  have h1ab_lim : Filter.Tendsto (fun n ↦ (1 - α n) * (1 - β n)) Filter.atTop (nhds (1 / 4)) := by
    have hdiv : Filter.Tendsto
        (fun n ↦ ((((A.realCount (x n) - A.realCount ((x n : ℝ) / 2) : ℕ) : ℝ) *
            ((B.realCount (x n) - B.realCount ((x n : ℝ) / 2) : ℕ) : ℝ)) / (x n : ℝ)) /
          ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ)))
        Filter.atTop (nhds ((1 / 2) / 2)) :=
      hup.div hlim (by norm_num)
    rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hAB_pos] with n ⟨ha, hb⟩
    have hleA : A.realCount ((x n : ℝ) / 2) ≤ A.realCount (x n) :=
      A.realCount_mono (by linarith)
    have hleB : B.realCount ((x n : ℝ) / 2) ≤ B.realCount (x n) :=
      B.realCount_mono (by linarith)
    have haR : (A.realCount (x n) : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    have hbR : (B.realCount (x n) : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have hx0 : (x n : ℝ) ≠ 0 := by exact_mod_cast (hx_pos n).ne'
    dsimp only [α, β]
    rw [Nat.cast_sub hleA, Nat.cast_sub hleB]
    field_simp
  have hsum : Filter.Tendsto (fun n ↦ α n + β n) Filter.atTop (nhds 1) := by
    have heq : ∀ n, α n + β n = 1 + α n * β n - (1 - α n) * (1 - β n) := fun n ↦ by ring
    simp_rw [heq]
    simpa using (tendsto_const_nhds.add hab_lim).sub h1ab_lim
  have hsq : Filter.Tendsto (fun n ↦ (α n - β n) ^ 2) Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun n ↦ (α n + β n) ^ 2 - (4 : ℝ) * (α n * β n))
        Filter.atTop (nhds (1 ^ 2 - 4 * (1 / 4))) :=
      (hsum.pow 2).sub ((tendsto_const_nhds (x := (4 : ℝ))).mul hab_lim)
    rw [show (1 : ℝ) ^ 2 - 4 * (1 / 4) = 0 by norm_num] at ht
    exact ht.congr fun n ↦ by ring
  have hdiff : Filter.Tendsto (fun n ↦ α n - β n) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hsq ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h
    rw [Real.dist_eq, sub_zero]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' h hε.le)
  refine ⟨?_, ?_⟩
  · have ht := (hsum.add hdiff).div_const 2
    rw [show ((1 : ℝ) + 0) / 2 = 1 / 2 by norm_num] at ht
    exact ht.congr fun n ↦ by dsimp only [α, β]; ring
  · have ht := (hsum.sub hdiff).div_const 2
    rw [show ((1 : ℝ) - 0) / 2 = 1 / 2 by norm_num] at ht
    exact ht.congr fun n ↦ by dsimp only [α, β]; ring

/-- Along `x`, `A(x n / 2) / A(x n) → 1 / 2` whenever `A(x n) * B(x n) / x n → 2`. -/
theorem tendsto_half_div_left {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    Filter.Tendsto (fun n ↦ (A.realCount ((x n : ℝ) / 2) : ℝ) / (A.realCount (x n) : ℝ))
      Filter.atTop (nhds (1 / 2)) :=
  (tendsto_half_div_pair hAB hx_mono hx_pos hlim).1

/-- Along `x`, `B(x n / 2) / B(x n) → 1 / 2` whenever `A(x n) * B(x n) / x n → 2`. -/
theorem tendsto_half_div_right {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    Filter.Tendsto (fun n ↦ (B.realCount ((x n : ℝ) / 2) : ℝ) / (B.realCount (x n) : ℝ))
      Filter.atTop (nhds (1 / 2)) :=
  (tendsto_half_div_pair hAB hx_mono hx_pos hlim).2

/-- The product of relative counts on `(x n / 4, x n / 2]` for `A` and `B` tends to `0`. -/
theorem tendsto_quarter_prod_zero {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    Filter.Tendsto
      (fun n ↦
        (((A.realCount ((x n : ℝ) / 2) - A.realCount ((x n : ℝ) / 4) : ℤ) : ℝ) /
          (A.realCount ((x n : ℝ) / 2) : ℝ)) *
        (((B.realCount ((x n : ℝ) / 2) - B.realCount ((x n : ℝ) / 4) : ℤ) : ℝ) /
          (B.realCount ((x n : ℝ) / 2) : ℝ)))
      Filter.atTop (nhds 0) := by
  have hm := tendsto_missingSumCount_div hAB hx_mono hx_pos hlim
  have hinv : Filter.Tendsto (fun n ↦ (1 : ℝ) / (x n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hx_mono.tendsto_atTop)
  have hhalf := tendsto_half_prod_div hAB hx_mono hx_pos hlim
  have hnum : Filter.Tendsto
      (fun n ↦ (2 * (missingSumCount A B (x n) : ℝ) + 1) / (x n : ℝ))
      Filter.atTop (nhds 0) := by
    have ht := ((tendsto_const_nhds (x := (2 : ℝ))).mul hm).add hinv
    rw [show (2 : ℝ) * 0 + 0 = 0 by norm_num] at ht
    exact ht.congr fun n ↦ by ring
  have hupper : Filter.Tendsto
      (fun n ↦ ((2 * (missingSumCount A B (x n) : ℝ) + 1) / (x n : ℝ)) /
        ((A.realCount ((x n : ℝ) / 2) * B.realCount ((x n : ℝ) / 2) : ℝ) / (x n : ℝ)))
      Filter.atTop (nhds 0) := by
    have ht := hnum.div hhalf (by norm_num)
    rw [zero_div] at ht
    exact ht
  have hpos_half : ∀ᶠ n in Filter.atTop,
      0 < (A.realCount ((x n : ℝ) / 2) : ℝ) ∧ 0 < (B.realCount ((x n : ℝ) / 2) : ℝ) := by
    have hA_ev : ∀ᶠ n in Filter.atTop, 0 < A.realCount (x n) :=
      (tendsto_realCount_left_atTop hAB hx_mono hx_pos hlim) (Filter.Ici_mem_atTop 1)
    have hB_ev : ∀ᶠ n in Filter.atTop, 0 < B.realCount (x n) :=
      (tendsto_realCount_right_atTop hAB hx_mono hx_pos hlim) (Filter.Ici_mem_atTop 1)
    have hAh := (tendsto_half_div_left hAB hx_mono hx_pos hlim)
      (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hBh := (tendsto_half_div_right hAB hx_mono hx_pos hlim)
      (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hA_ev, hB_ev, hAh, hBh] with n ha hb hda hdb
    have haR : (0 : ℝ) < (A.realCount (x n) : ℝ) := by exact_mod_cast ha
    have hbR : (0 : ℝ) < (B.realCount (x n) : ℝ) := by exact_mod_cast hb
    exact ⟨(div_pos_iff_of_pos_right haR).mp hda, (div_pos_iff_of_pos_right hbR).mp hdb⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards with n
    have hleA : A.realCount ((x n : ℝ) / 4) ≤ A.realCount ((x n : ℝ) / 2) :=
      A.realCount_mono (by linarith [Nat.cast_nonneg (α := ℝ) (x n)])
    have hleB : B.realCount ((x n : ℝ) / 4) ≤ B.realCount ((x n : ℝ) / 2) :=
      B.realCount_mono (by linarith [Nat.cast_nonneg (α := ℝ) (x n)])
    have hA0 : (0 : ℝ) ≤
        ((A.realCount ((x n : ℝ) / 2) - A.realCount ((x n : ℝ) / 4) : ℤ) : ℝ) := by
      rw [Int.cast_sub]
      exact sub_nonneg.mpr (by exact_mod_cast hleA)
    have hB0 : (0 : ℝ) ≤
        ((B.realCount ((x n : ℝ) / 2) - B.realCount ((x n : ℝ) / 4) : ℤ) : ℝ) := by
      rw [Int.cast_sub]
      exact sub_nonneg.mpr (by exact_mod_cast hleB)
    positivity
  · filter_upwards [hpos_half] with n ⟨ha2, hb2⟩
    have hx0 : (x n : ℝ) ≠ 0 := by exact_mod_cast (hx_pos n).ne'
    have hxnn : (0 : ℝ) ≤ (x n : ℝ) := Nat.cast_nonneg (x n)
    have hmid := three_block_middle_prod_le hAB (X := x n) (y := (x n : ℝ) / 4)
      (u := (x n : ℝ) / 4) (v := (x n : ℝ) / 2)
      (by positivity) le_rfl (by linarith) (by linarith) (by linarith)
    have hleA : A.realCount ((x n : ℝ) / 4) ≤ A.realCount ((x n : ℝ) / 2) :=
      A.realCount_mono (by linarith)
    have hleB : B.realCount ((x n : ℝ) / 4) ≤ B.realCount ((x n : ℝ) / 2) :=
      B.realCount_mono (by linarith)
    have hprod_eq :
        (((A.realCount ((x n : ℝ) / 2) - A.realCount ((x n : ℝ) / 4) : ℤ) : ℝ) /
          (A.realCount ((x n : ℝ) / 2) : ℝ)) *
        (((B.realCount ((x n : ℝ) / 2) - B.realCount ((x n : ℝ) / 4) : ℤ) : ℝ) /
          (B.realCount ((x n : ℝ) / 2) : ℝ)) =
        (((A.realCount ((x n : ℝ) / 2) - A.realCount ((x n : ℝ) / 4) : ℕ) : ℝ) *
          ((B.realCount ((x n : ℝ) / 2) - B.realCount ((x n : ℝ) / 4) : ℕ) : ℝ)) /
        ((A.realCount ((x n : ℝ) / 2) : ℝ) * (B.realCount ((x n : ℝ) / 2) : ℝ)) := by
      rw [Nat.cast_sub hleA, Nat.cast_sub hleB]
      push_cast
      ring
    have hrhs_eq :
        ((2 * (missingSumCount A B (x n) : ℝ) + 1) / (x n : ℝ)) /
          ((A.realCount ((x n : ℝ) / 2) * B.realCount ((x n : ℝ) / 2) : ℝ) / (x n : ℝ)) =
        (2 * (missingSumCount A B (x n) : ℝ) + 1) /
          ((A.realCount ((x n : ℝ) / 2) : ℝ) * (B.realCount ((x n : ℝ) / 2) : ℝ)) := by
      field_simp
    rw [hprod_eq, hrhs_eq]
    exact div_le_div_of_nonneg_right hmid (by positivity)

/-- `IsQuarterFlat S x` asserts that the relative number of elements of `S` in `(x n / 4, x n / 2]`
compared to `[0, x n / 2]` tends to `0`. -/
def IsQuarterFlat (S : Set ℕ) (x : ℕ → ℕ) : Prop :=
  Filter.Tendsto
    (fun n ↦ (((S.realCount ((x n : ℝ) / 2) - S.realCount ((x n : ℝ) / 4) : ℤ) : ℝ) /
      (S.realCount ((x n : ℝ) / 2) : ℝ)))
    Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsQuarterFlat`. -/
theorem isQuarterFlat_def (S : Set ℕ) (x : ℕ → ℕ) :
    IsQuarterFlat S x =
      Filter.Tendsto
        (fun n ↦ (((S.realCount ((x n : ℝ) / 2) - S.realCount ((x n : ℝ) / 4) : ℤ) : ℝ) /
          (S.realCount ((x n : ℝ) / 2) : ℝ)))
        Filter.atTop (nhds 0) := rfl

/-- Characterization of `IsQuarterFlat`. -/
theorem isQuarterFlat_iff {S : Set ℕ} {x : ℕ → ℕ} :
    IsQuarterFlat S x ↔
      Filter.Tendsto
        (fun n ↦ (((S.realCount ((x n : ℝ) / 2) - S.realCount ((x n : ℝ) / 4) : ℤ) : ℝ) /
          (S.realCount ((x n : ℝ) / 2) : ℝ)))
        Filter.atTop (nhds 0) := Iff.rfl

end HalfAndQuarter

end Papers.arxiv_2208_11357


