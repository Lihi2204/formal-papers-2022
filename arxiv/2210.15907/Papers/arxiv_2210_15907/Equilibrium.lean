module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Jessica Lazarus, Alexandre
   Bayen, Marco Pavone, "Credit-Based Congestion Pricing: Equilibrium Properties and Optimal
   Scheme Design", arXiv:2210.15907 (v1), https://arxiv.org/abs/2210.15907v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.FractionalKnapsack
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Papers.arxiv_2210_15907.Model

import Mathlib.Topology.Algebra.Monoid

/-!
# Optimal Eligible Solutions, Variational Characterization, and CBCP Equilibrium Existence

This module formalizes Section 3.2 Lemma 1 and the existence/variational part of Section 4.1 of
Jalota, Lazarus, Bayen, and Pavone (`arXiv:2210.15907v1`):

- Fractional-knapsack reduction (`userFlowOfExpress`, `isOptimalEligible_iff_knapsack`) and
  canonical greedy solution `greedyEligibleFlow` via `Optimization.greedyFractionalKnapsack`.
- Exact KKT threshold characterization (`isOptimalEligible_iff_threshold`) for all `τ ≥ 0, B ≥ 0`
  and Lemma 1 (`isOptimalEligible_iff_bangPerBuck`,
  `optEligible_bangPerBuck_order`) under positive tolls.
- Lemma 2: variational inequality characterization of CBCP
  equilibria via `cbcpVIOperator` and `GameTheory.IsVariationalInequalitySol`
  (`isCBCPEquilibrium_iff_viSum`, `isCBCPEquilibrium_iff_isVariationalInequalitySol`).
- Lemma 3 and Theorem 1: existence of
  VI solutions and CBCP equilibria for continuous latencies (`exists_cbcpVI_sol`,
  `exists_isCBCPEquilibrium`) via `GameTheory.exists_isVariationalInequalitySol_of_compact_convex`,
  plus an explicit non-uniqueness witness (`cbcp_nonunique_witness`).

## Main declarations

- `Papers.arxiv_2210_15907.userFlowOfExpress`,
  `Papers.arxiv_2210_15907.greedyEligibleFlow`,
  `Papers.arxiv_2210_15907.greedyEligibleFlow_optimal`,
  `Papers.arxiv_2210_15907.isOptimalEligible_iff_threshold`,
  `Papers.arxiv_2210_15907.isOptimalEligible_iff_bangPerBuck`,
  `Papers.arxiv_2210_15907.optEligible_bangPerBuck_order`.
- `Papers.arxiv_2210_15907.cbcpVIOperator`,
  `Papers.arxiv_2210_15907.continuousOn_cbcpVIOperator`,
  `Papers.arxiv_2210_15907.isCBCPEquilibrium_iff_viSum`,
  `Papers.arxiv_2210_15907.isCBCPEquilibrium_iff_isVariationalInequalitySol`,
  `Papers.arxiv_2210_15907.exists_cbcpVI_sol`,
  `Papers.arxiv_2210_15907.exists_isCBCPEquilibrium`,
  `Papers.arxiv_2210_15907.cbcp_nonunique_witness`.

## Source correspondence

Corresponds to `Jalota.ea.Arxiv_Oct27_2022.tex` (`\arxivtrue`):

- Lemma 1 (Section 3.2, Appendix C.1):
  `isOptimalEligible_iff_threshold`, `isOptimalEligible_iff_bangPerBuck`,
  `optEligible_bangPerBuck_order`, `greedyEligibleFlow_optimal`.
- Lemma 2 (Section 4.1, inequality `(3)`, Appendix C.2):
  `isCBCPEquilibrium_iff_viSum`, `isCBCPEquilibrium_iff_isVariationalInequalitySol`.
- Lemma 3 and Theorem 1:
  `exists_cbcpVI_sol`, `exists_isCBCPEquilibrium`.
- Remark after Theorem 1: `cbcp_nonunique_witness`.

## Formalization Notes

None. (Lemma 3 and Theorem 1 generalize to arbitrary tolls `τ : Fin T → ℝ` and continuous
latencies on `Set.Ici 0` without assuming monotonicity or convexity.)
-/

public section

namespace Papers.arxiv_2210_15907

open Filter Set PaperLib

/-! ### Eligible User Fractional Knapsack Reduction and Lemma 1 -/

section Lemma1OptEligible

/-- Lift an express-lane share vector `b : Fin T → ℝ` to a `UserFlow T` assigning `1 - b t` to
the general-purpose lanes. -/
def userFlowOfExpress {T : ℕ} (b : Fin T → ℝ) : UserFlow T :=
  WithLp.toLp 2 (fun p : Fin T × Fin 2 ↦ if p.2 = 0 then b p.1 else 1 - b p.1)

/-- Definitional equality for `userFlowOfExpress`. -/
theorem userFlowOfExpress_def {T : ℕ} (b : Fin T → ℝ) :
    userFlowOfExpress b =
      WithLp.toLp 2 (fun p : Fin T × Fin 2 ↦ if p.2 = 0 then b p.1 else 1 - b p.1) := by rfl

/-- Evaluation of `userFlowOfExpress` on the express lane (`e = 0`). -/
@[simp, grind =]
theorem userFlowOfExpress_zero {T : ℕ} (b : Fin T → ℝ) (t : Fin T) :
    userFlowOfExpress b (t, 0) = b t := by rfl

/-- Evaluation of `userFlowOfExpress` on the general-purpose lanes (`e = 1`). -/
@[simp, grind =]
theorem userFlowOfExpress_one {T : ℕ} (b : Fin T → ℝ) (t : Fin T) :
    userFlowOfExpress b (t, 1) = 1 - b t := by rfl

/-- Characterization of `userFlowOfExpress b ∈ eligibleGroupSet τ B` via bounded fractional
knapsack feasibility. -/
theorem userFlowOfExpress_mem_eligibleGroupSet_iff {T : ℕ} {τ : Fin T → ℝ} {B : ℝ}
    {b : Fin T → ℝ} :
    userFlowOfExpress b ∈ eligibleGroupSet τ B ↔
      Optimization.IsFracKnapsackFeasible Finset.univ τ (fun _ ↦ 1) B b := by
  rw [mem_eligibleGroupSet_iff, Optimization.isFracKnapsackFeasible_iff]
  constructor
  · rintro ⟨⟨hnn, _⟩, hbud⟩
    refine ⟨fun t _ ↦ ⟨hnn (t, 0), ?_⟩, hbud⟩
    have h1 : 0 ≤ 1 - b t := hnn (t, 1)
    linarith
  · rintro ⟨hbox, hbud⟩
    refine ⟨⟨fun ⟨t, e⟩ ↦ ?_, fun t ↦ by simp⟩, hbud⟩
    obtain ⟨hb0, hb1⟩ := hbox t (Finset.mem_univ t)
    dsimp [userFlowOfExpress]
    split_ifs <;> linarith

/-- Any `z ∈ ineligibleGroupSet T` is recovered from its express-lane coordinates. -/
theorem userFlowOfExpress_eq_self {T : ℕ} {z : UserFlow T}
    (hz : z ∈ ineligibleGroupSet T) : userFlowOfExpress (fun t ↦ z (t, 0)) = z := by
  ext ⟨t, e⟩
  dsimp [userFlowOfExpress]
  split_ifs with he
  · rw [he]
  · have h1 : e = 1 := by omega
    rw [h1]
    linarith [(mem_ineligibleGroupSet_iff.mp hz).2 t]

private lemma eligibleCost_eq_sub_savings {GE GI : Type*} {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (x : EdgeFlow T) (g : GE)
    {z : UserFlow T} (hz : z ∈ ineligibleGroupSet T) :
    eligibleCost v l x g z =
      (∑ t : Fin T, v t (.inl g) * l 1 (x (1, t))) -
        ∑ t : Fin T, v t (.inl g) * (l 1 (x (1, t)) - l 0 (x (0, t))) * z (t, 0) := by
  rw [eligibleCost_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Fin.sum_univ_two]
  have hz1 : z (t, 1) = 1 - z (t, 0) := by linarith [(mem_ineligibleGroupSet_iff.mp hz).2 t]
  rw [hz1]
  ring

private lemma isOptimalEligible_iff_knapsack {GE GI : Type*} {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} {l : Fin 2 → ℝ → ℝ} {τ : Fin T → ℝ} {B : ℝ}
    {x : EdgeFlow T} {g : GE} {z : UserFlow T} :
    IsOptimalEligible v l τ B x g z ↔
      z ∈ eligibleGroupSet τ B ∧
        ∀ b' : Fin T → ℝ,
          Optimization.IsFracKnapsackFeasible Finset.univ τ (fun _ ↦ 1) B b' →
          ∑ t : Fin T, v t (.inl g) * (l 1 (x (1, t)) - l 0 (x (0, t))) * b' t ≤
            ∑ t : Fin T, v t (.inl g) * (l 1 (x (1, t)) - l 0 (x (0, t))) * z (t, 0) := by
  rw [isOptimalEligible_iff]
  refine and_congr_right fun hz ↦ ?_
  rw [isMinOn_iff]
  constructor
  · intro hmin b' hb'
    have hz' : userFlowOfExpress b' ∈ eligibleGroupSet τ B :=
      userFlowOfExpress_mem_eligibleGroupSet_iff.mpr hb'
    have hle := hmin (userFlowOfExpress b') hz'
    rw [eligibleCost_eq_sub_savings v l x g
        (mem_ineligibleGroupSet_iff.mpr (mem_eligibleGroupSet_iff.mp hz).1),
      eligibleCost_eq_sub_savings v l x g
        (mem_ineligibleGroupSet_iff.mpr (mem_eligibleGroupSet_iff.mp hz').1)] at hle
    simp only [userFlowOfExpress_zero] at hle
    linarith
  · intro hmax z' hz'
    have hzin : z' ∈ ineligibleGroupSet T :=
      mem_ineligibleGroupSet_iff.mpr (mem_eligibleGroupSet_iff.mp hz').1
    have hb' : Optimization.IsFracKnapsackFeasible Finset.univ τ (fun _ ↦ 1) B
        (fun t ↦ z' (t, 0)) := by
      have := hz'
      rwa [← userFlowOfExpress_eq_self hzin, userFlowOfExpress_mem_eligibleGroupSet_iff] at this
    have hle := hmax (fun t ↦ z' (t, 0)) hb'
    rw [eligibleCost_eq_sub_savings v l x g
        (mem_ineligibleGroupSet_iff.mpr (mem_eligibleGroupSet_iff.mp hz).1),
      eligibleCost_eq_sub_savings v l x g hzin]
    linarith

/-- Canonical greedy express-lane allocation for eligible group `g : GE` built via
`Optimization.greedyFractionalKnapsack`. -/
noncomputable def greedyEligibleFlow {GE GI : Type*} {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ) (B : ℝ)
    (x : EdgeFlow T) (g : GE) : UserFlow T :=
  userFlowOfExpress <|
    Optimization.greedyFractionalKnapsack Finset.univ
      (fun t ↦ v t (.inl g) * (l 1 (x (1, t)) - l 0 (x (0, t)))) τ (fun _ ↦ 1) B

/-- Definitional equality for `greedyEligibleFlow`. -/
theorem greedyEligibleFlow_def {GE GI : Type*} {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ) (B : ℝ)
    (x : EdgeFlow T) (g : GE) :
    greedyEligibleFlow v l τ B x g =
      userFlowOfExpress
        (Optimization.greedyFractionalKnapsack Finset.univ
          (fun t ↦ v t (.inl g) * (l 1 (x (1, t)) - l 0 (x (0, t)))) τ (fun _ ↦ 1) B) := by rfl

/-- Optimality of `greedyEligibleFlow` for the eligible user linear program whenever all tolls are
positive and `0 ≤ B`. -/
theorem greedyEligibleFlow_optimal {GE GI : Type*} {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} {l : Fin 2 → ℝ → ℝ} {τ : Fin T → ℝ} {B : ℝ}
    (hτ : ∀ t, 0 < τ t) (hB : 0 ≤ B) (x : EdgeFlow T) (g : GE) :
    IsOptimalEligible v l τ B x g (greedyEligibleFlow v l τ B x g) := by
  rw [isOptimalEligible_iff_knapsack, greedyEligibleFlow_def]
  have hfeas := Optimization.greedyFractionalKnapsack_feasible (s := Finset.univ)
    (v := fun t ↦ v t (.inl g) * (l 1 (x (1, t)) - l 0 (x (0, t))))
    (w := τ) (u := fun _ ↦ 1) (B := B) (fun t _ ↦ hτ t) (fun _ _ ↦ zero_le_one) hB
  refine ⟨userFlowOfExpress_mem_eligibleGroupSet_iff.mpr hfeas, fun b' hb' ↦ ?_⟩
  simpa [userFlowOfExpress_zero] using
    Optimization.sum_mul_le_greedyFractionalKnapsack (s := Finset.univ)
      (v := fun t ↦ v t (.inl g) * (l 1 (x (1, t)) - l 0 (x (0, t))))
      (w := τ) (u := fun _ ↦ 1) (B := B) (fun t _ ↦ hτ t) (fun _ _ ↦ zero_le_one) hB hb'

/-- KKT threshold characterization of `IsOptimalEligible` valid for all nonnegative tolls
`τ ≥ 0` and budget `B ≥ 0` (including periods with `τ t = 0`). -/
theorem isOptimalEligible_iff_threshold {GE GI : Type*} {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} {l : Fin 2 → ℝ → ℝ} {τ : Fin T → ℝ} {B : ℝ}
    (hτ : ∀ t, 0 ≤ τ t) (hB : 0 ≤ B) {x : EdgeFlow T} {g : GE} {z : UserFlow T} :
    IsOptimalEligible v l τ B x g z ↔
      z ∈ eligibleGroupSet τ B ∧
        ∃ μ : ℝ, 0 ≤ μ ∧
          μ * (B - ∑ t : Fin T, τ t * z (t, 0)) = 0 ∧
          (∀ t : Fin T, 0 < z (t, 0) →
            μ * τ t ≤ v t (.inl g) * (l 1 (x (1, t)) - l 0 (x (0, t)))) ∧
          (∀ t : Fin T, z (t, 0) < 1 →
            v t (.inl g) * (l 1 (x (1, t)) - l 0 (x (0, t))) ≤ μ * τ t) := by
  classical
  let sav : Fin T → ℝ := fun t ↦ v t (.inl g) * (l 1 (x (1, t)) - l 0 (x (0, t)))
  rw [isOptimalEligible_iff_knapsack]
  refine and_congr_right fun hz ↦ ?_
  have hzin : z ∈ ineligibleGroupSet T :=
    mem_ineligibleGroupSet_iff.mpr (mem_eligibleGroupSet_iff.mp hz).1
  have hb_feas : Optimization.IsFracKnapsackFeasible Finset.univ τ (fun _ ↦ 1) B
      (fun t ↦ z (t, 0)) := by
    have := hz
    rwa [← userFlowOfExpress_eq_self hzin, userFlowOfExpress_mem_eligibleGroupSet_iff] at this
  constructor
  · intro hopt
    let sPos : Finset (Fin T) := Finset.univ.filter (fun t ↦ 0 < τ t)
    have hsZero : ∀ t : Fin T, t ∉ sPos → τ t = 0 := fun t ht ↦ by
      simp only [sPos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ht
      exact le_antisymm ht (hτ t)
    have hzero_pos : ∀ t : Fin T, τ t = 0 → 0 < z (t, 0) → 0 ≤ sav t := by
      intro t hτt hzpos
      let b' : Fin T → ℝ := fun s ↦ if s = t then 0 else z (s, 0)
      have hb' : Optimization.IsFracKnapsackFeasible Finset.univ τ (fun _ ↦ 1) B b' := by
        refine ⟨fun s _ ↦ ?_, ?_⟩
        · by_cases hst : s = t
          · simp [b', hst]
          · simpa [b', hst] using hb_feas.1 s (Finset.mem_univ s)
        · have heq : ∑ s : Fin T, τ s * b' s = ∑ s : Fin T, τ s * z (s, 0) :=
            Finset.sum_congr rfl fun s _ ↦ by
              by_cases hst : s = t
              · subst hst; simp [b', hτt]
              · simp [b', hst]
          rw [heq]
          exact hb_feas.2
      have hle := hopt b' hb'
      have hsub : ∑ s : Fin T, sav s * b' s =
          (∑ s : Fin T, sav s * z (s, 0)) - sav t * z (t, 0) := by
        calc ∑ s : Fin T, sav s * b' s
            = ∑ s : Fin T, (sav s * z (s, 0) - if s = t then sav t * z (t, 0) else 0) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              by_cases hst : s = t <;> simp [b', hst]
          _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp
      have hm : 0 ≤ sav t * z (t, 0) := by linarith
      exact nonneg_of_mul_nonneg_left hm hzpos
    have hzero_lt : ∀ t : Fin T, τ t = 0 → z (t, 0) < 1 → sav t ≤ 0 := by
      intro t hτt hzlt
      let b' : Fin T → ℝ := fun s ↦ if s = t then 1 else z (s, 0)
      have hb' : Optimization.IsFracKnapsackFeasible Finset.univ τ (fun _ ↦ 1) B b' := by
        refine ⟨fun s _ ↦ ?_, ?_⟩
        · by_cases hst : s = t
          · simp [b', hst]
          · simpa [b', hst] using hb_feas.1 s (Finset.mem_univ s)
        · have heq : ∑ s : Fin T, τ s * b' s = ∑ s : Fin T, τ s * z (s, 0) :=
            Finset.sum_congr rfl fun s _ ↦ by
              by_cases hst : s = t
              · subst hst; simp [b', hτt]
              · simp [b', hst]
          rw [heq]
          exact hb_feas.2
      have hle := hopt b' hb'
      have hsub : ∑ s : Fin T, sav s * b' s =
          (∑ s : Fin T, sav s * z (s, 0)) + sav t * (1 - z (t, 0)) := by
        calc ∑ s : Fin T, sav s * b' s
            = ∑ s : Fin T, (sav s * z (s, 0) +
                if s = t then sav t * (1 - z (t, 0)) else 0) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              by_cases hst : s = t
              · subst hst; simp [b']; ring
              · simp [b', hst]
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
      by_contra! hpos
      linarith [mul_pos hpos (sub_pos.mpr hzlt)]
    let L := Optimization.knapsackSortedList sPos sav τ
    let gAlloc := Optimization.greedyFractionalKnapsack sPos sav τ (fun _ ↦ 1) B
    have hL_nodup := Optimization.knapsackSortedList_nodup sPos sav τ
    have hL_mem : ∀ t, t ∈ L ↔ t ∈ sPos := fun _ ↦ Optimization.mem_knapsackSortedList
    have hwPos : ∀ t ∈ sPos, 0 < τ t := fun t ht ↦ (Finset.mem_filter.mp ht).2
    have huPos : ∀ t ∈ sPos, (0 : ℝ) ≤ 1 := fun _ _ ↦ zero_le_one
    have hsort := Optimization.pairwise_knapsackSortedList sPos sav τ
    obtain ⟨μ, hμ0, _, hμ_slack, hμ_hi, hμ_lo⟩ :=
      Optimization.exists_threshold_greedyKnapsackAlloc hL_nodup hL_mem hwPos huPos hB hsort
    have hb_sPos_feas : Optimization.IsFracKnapsackFeasible sPos τ (fun _ ↦ 1) B
        (fun t ↦ z (t, 0)) := by
      refine ⟨fun t ht ↦ hb_feas.1 t (Finset.mem_univ t), ?_⟩
      have hsum : ∑ t ∈ sPos, τ t * z (t, 0) = ∑ t : Fin T, τ t * z (t, 0) :=
        Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ by rw [hsZero t ht, zero_mul]
      rw [hsum]
      exact hb_feas.2
    have hg_opt := Optimization.sum_mul_le_greedyFractionalKnapsack
      (s := sPos) (v := sav) (w := τ) (u := fun _ ↦ 1) hwPos huPos hB hb_sPos_feas
    let bComb : Fin T → ℝ := fun t ↦ if t ∈ sPos then gAlloc t else z (t, 0)
    have hg_feas := Optimization.greedyFractionalKnapsack_feasible
      (s := sPos) (v := sav) (w := τ) (u := fun _ ↦ 1) hwPos huPos hB
    have hbComb_feas : Optimization.IsFracKnapsackFeasible Finset.univ τ (fun _ ↦ 1) B bComb := by
      refine ⟨fun t _ ↦ ?_, ?_⟩
      · by_cases ht : t ∈ sPos
        · simpa [bComb, ht] using hg_feas.1 t ht
        · simpa [bComb, ht] using hb_feas.1 t (Finset.mem_univ t)
      · have hsum : ∑ t : Fin T, τ t * bComb t = ∑ t ∈ sPos, τ t * gAlloc t := by
          rw [← Finset.sum_subset (Finset.subset_univ sPos) fun t _ ht ↦ by
            rw [hsZero t ht, zero_mul]]
          exact Finset.sum_congr rfl fun t ht ↦ by simp [bComb, ht]
        rw [hsum]
        exact hg_feas.2
    have hb_ge_g : ∑ t ∈ sPos, sav t * gAlloc t ≤ ∑ t ∈ sPos, sav t * z (t, 0) := by
      have hle := hopt bComb hbComb_feas
      have hdiff : ∑ t : Fin T, sav t * bComb t - ∑ t : Fin T, sav t * z (t, 0) =
          ∑ t ∈ sPos, sav t * gAlloc t - ∑ t ∈ sPos, sav t * z (t, 0) := by
        rw [← Finset.sum_add_sum_compl sPos (fun t ↦ sav t * bComb t),
          ← Finset.sum_add_sum_compl sPos (fun t ↦ sav t * z (t, 0))]
        have h1 : ∑ t ∈ sPos, sav t * bComb t = ∑ t ∈ sPos, sav t * gAlloc t :=
          Finset.sum_congr rfl fun t ht ↦ by simp [bComb, ht]
        have h2 : ∑ t ∈ sPosᶜ, sav t * bComb t = ∑ t ∈ sPosᶜ, sav t * z (t, 0) :=
          Finset.sum_congr rfl fun t ht ↦ by simp [bComb, (Finset.mem_compl.mp ht)]
        rw [h1, h2]
        ring
      linarith
    have hterm_nn : ∀ t ∈ sPos, 0 ≤ (sav t - μ * τ t) * (gAlloc t - z (t, 0)) := by
      intro t ht
      have hτt := hwPos t ht
      rcases lt_trichotomy (sav t / τ t) μ with hlt | heq | hgt
      · have hneg : sav t - μ * τ t ≤ 0 := sub_nonpos.mpr ((div_lt_iff₀ hτt).mp hlt).le
        have hg0 : gAlloc t = 0 := hμ_lo t ht hlt
        have hdiff : gAlloc t - z (t, 0) ≤ 0 := by
          rw [hg0]; linarith [(hb_feas.1 t (Finset.mem_univ t)).1]
        exact mul_nonneg_of_nonpos_of_nonpos hneg hdiff
      · have hz0 : sav t - μ * τ t = 0 := by rw [← heq, div_mul_cancel₀ _ hτt.ne', sub_self]
        rw [hz0, zero_mul]
      · have hpos : 0 ≤ sav t - μ * τ t := sub_nonneg.mpr ((lt_div_iff₀ hτt).mp hgt).le
        have hg1 : gAlloc t = 1 := hμ_hi t ht hgt
        have hdiff : 0 ≤ gAlloc t - z (t, 0) := by
          rw [hg1]; linarith [(hb_feas.1 t (Finset.mem_univ t)).2]
        exact mul_nonneg hpos hdiff
    have hid : ∑ t ∈ sPos, sav t * gAlloc t - ∑ t ∈ sPos, sav t * z (t, 0) =
        ∑ t ∈ sPos, (sav t - μ * τ t) * (gAlloc t - z (t, 0)) +
          (μ * (B - ∑ t ∈ sPos, τ t * z (t, 0)) - μ * (B - ∑ t ∈ sPos, τ t * gAlloc t)) := by
      simp only [sub_mul, mul_sub, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have hμ_slack' : μ * (B - ∑ t ∈ sPos, τ t * gAlloc t) = 0 := by
      simpa only [gAlloc, Optimization.greedyFractionalKnapsack_def] using hμ_slack
    have hg_opt' : ∑ t ∈ sPos, sav t * z (t, 0) ≤ ∑ t ∈ sPos, sav t * gAlloc t := by
      simpa only [gAlloc] using hg_opt
    have hbud_nn : 0 ≤ μ * (B - ∑ t ∈ sPos, τ t * z (t, 0)) :=
      mul_nonneg hμ0 (sub_nonneg.mpr hb_sPos_feas.2)
    have hsum_nn : 0 ≤ ∑ t ∈ sPos, (sav t - μ * τ t) * (gAlloc t - z (t, 0)) :=
      Finset.sum_nonneg hterm_nn
    have hall0 : ∑ t ∈ sPos, (sav t - μ * τ t) * (gAlloc t - z (t, 0)) = 0 ∧
        μ * (B - ∑ t ∈ sPos, τ t * z (t, 0)) = 0 := by
      have htot0 : ∑ t ∈ sPos, (sav t - μ * τ t) * (gAlloc t - z (t, 0)) +
          μ * (B - ∑ t ∈ sPos, τ t * z (t, 0)) = 0 := by linarith
      exact ⟨by linarith, by linarith⟩
    refine ⟨μ, hμ0, ?_, ?_, ?_⟩
    · have hsum : ∑ t ∈ sPos, τ t * z (t, 0) = ∑ t : Fin T, τ t * z (t, 0) :=
        Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ by rw [hsZero t ht, zero_mul]
      rw [← hsum]
      exact hall0.2
    · intro t hzt
      by_cases ht : t ∈ sPos
      · by_contra! hlt
        have hτt := hwPos t ht
        have hdiv : sav t / τ t < μ := (div_lt_iff₀ hτt).mpr hlt
        have hg0 : gAlloc t = 0 := hμ_lo t ht hdiv
        have hterm0 : (sav t - μ * τ t) * (gAlloc t - z (t, 0)) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hall0.1 t ht
        rw [hg0, zero_sub] at hterm0
        have hpos : 0 < (sav t - μ * τ t) * (-z (t, 0)) :=
          mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (neg_neg_of_pos hzt)
        linarith
      · have hτt := hsZero t ht
        rw [hτt, mul_zero]
        exact hzero_pos t hτt hzt
    · intro t hzt
      by_cases ht : t ∈ sPos
      · by_contra! hlt
        have hτt := hwPos t ht
        have hdiv : μ < sav t / τ t := (lt_div_iff₀ hτt).mpr hlt
        have hg1 : gAlloc t = 1 := hμ_hi t ht hdiv
        have hterm0 : (sav t - μ * τ t) * (gAlloc t - z (t, 0)) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hall0.1 t ht
        rw [hg1] at hterm0
        have hpos : 0 < (sav t - μ * τ t) * (1 - z (t, 0)) :=
          mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hzt)
        linarith
      · have hτt := hsZero t ht
        rw [hτt, mul_zero]
        exact hzero_lt t hτt hzt
  · rintro ⟨μ, hμ0, hslack, hpos, hlt⟩ b' hb'
    have hterm : ∀ t : Fin T, 0 ≤ (sav t - μ * τ t) * (z (t, 0) - b' t) := by
      intro t
      have hz0 := (hb_feas.1 t (Finset.mem_univ t)).1
      have hz1 := (hb_feas.1 t (Finset.mem_univ t)).2
      have hb0 := (hb'.1 t (Finset.mem_univ t)).1
      have hb1 := (hb'.1 t (Finset.mem_univ t)).2
      rcases eq_or_lt_of_le hz0 with hz0eq | hz0pos
      · have h1 : μ * τ t ≥ sav t := hlt t (by linarith)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) (by linarith)
      · rcases eq_or_lt_of_le hz1 with hz1eq | hz1lt
        · have h0 : μ * τ t ≤ sav t := hpos t hz0pos
          exact mul_nonneg (sub_nonneg.mpr h0) (by linarith)
        · have heq : sav t = μ * τ t := le_antisymm (hlt t hz1lt) (hpos t hz0pos)
          rw [heq, sub_self, zero_mul]
    have hsum_term : 0 ≤ ∑ t : Fin T, (sav t - μ * τ t) * (z (t, 0) - b' t) :=
      Finset.sum_nonneg fun t _ ↦ hterm t
    have hid : ∑ t : Fin T, sav t * z (t, 0) - ∑ t : Fin T, sav t * b' t =
        ∑ t : Fin T, (sav t - μ * τ t) * (z (t, 0) - b' t) +
          (μ * (B - ∑ t : Fin T, τ t * b' t) - μ * (B - ∑ t : Fin T, τ t * z (t, 0))) := by
      simp only [sub_mul, mul_sub, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have hbud : 0 ≤ μ * (B - ∑ t : Fin T, τ t * b' t) :=
      mul_nonneg hμ0 (sub_nonneg.mpr hb'.2)
    linarith

/-- Bang-per-buck threshold characterization of `IsOptimalEligible` under positive tolls and
`0 ≤ B`. -/
theorem isOptimalEligible_iff_bangPerBuck {GE GI : Type*} {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} {l : Fin 2 → ℝ → ℝ} {τ : Fin T → ℝ} {B : ℝ}
    (hτ : ∀ t, 0 < τ t) (hB : 0 ≤ B) {x : EdgeFlow T} {g : GE} {z : UserFlow T} :
    IsOptimalEligible v l τ B x g z ↔
      z ∈ eligibleGroupSet τ B ∧
        ∃ μ : ℝ, 0 ≤ μ ∧
          μ * (B - ∑ t : Fin T, τ t * z (t, 0)) = 0 ∧
          (∀ t : Fin T, 0 < z (t, 0) → μ ≤ travelBangPerBuck v l τ x t g) ∧
          (∀ t : Fin T, z (t, 0) < 1 → travelBangPerBuck v l τ x t g ≤ μ) := by
  rw [isOptimalEligible_iff_threshold (fun t ↦ (hτ t).le) hB]
  refine and_congr_right fun _ ↦ exists_congr fun μ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  have h1 : (∀ t, 0 < z (t, 0) →
      μ * τ t ≤ v t (.inl g) * (l 1 (x (1, t)) - l 0 (x (0, t)))) ↔
      (∀ t, 0 < z (t, 0) → μ ≤ travelBangPerBuck v l τ x t g) :=
    forall_congr' fun t ↦ imp_congr_right fun _ ↦ by
      rw [travelBangPerBuck_def]; exact (le_div_iff₀ (hτ t)).symm
  have h2 : (∀ t, z (t, 0) < 1 →
      v t (.inl g) * (l 1 (x (1, t)) - l 0 (x (0, t))) ≤ μ * τ t) ↔
      (∀ t, z (t, 0) < 1 → travelBangPerBuck v l τ x t g ≤ μ) :=
    forall_congr' fun t ↦ imp_congr_right fun _ ↦ by
      rw [travelBangPerBuck_def]; exact (div_le_iff₀ (hτ t)).symm
  rw [h1, h2]

/-- Descending-order bang-per-buck optimality and budget saturation: if `z` is optimal for the
eligible user linear program under positive tolls and `0 ≤ B`, then every express-lane period has
at least as high a travel bang-per-buck ratio as every unsaturated period, and if any period with
positive bang-per-buck is not fully on the express lane then the budget `B` is exhausted. -/
theorem optEligible_bangPerBuck_order {GE GI : Type*} {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} {l : Fin 2 → ℝ → ℝ} {τ : Fin T → ℝ} {B : ℝ}
    (hτ : ∀ t, 0 < τ t) (hB : 0 ≤ B) {x : EdgeFlow T} {g : GE} {z : UserFlow T}
    (hz : IsOptimalEligible v l τ B x g z) :
    (∀ t₁ t₂ : Fin T, 0 < z (t₁, 0) → z (t₂, 0) < 1 →
      travelBangPerBuck v l τ x t₂ g ≤ travelBangPerBuck v l τ x t₁ g) ∧
    (∀ t : Fin T, z (t, 0) < 1 → 0 < travelBangPerBuck v l τ x t g →
      ∑ s : Fin T, τ s * z (s, 0) = B) := by
  obtain ⟨_, μ, _, hslack, hpos, hlt⟩ := (isOptimalEligible_iff_bangPerBuck hτ hB).mp hz
  refine ⟨fun t₁ t₂ h1 h2 ↦ (hlt t₂ h2).trans (hpos t₁ h1), fun t hlt1 hpos_bpb ↦ ?_⟩
  have hμ_pos : 0 < μ := lt_of_lt_of_le hpos_bpb (hlt t hlt1)
  have hdiff : B - ∑ s : Fin T, τ s * z (s, 0) = 0 :=
    (mul_eq_zero.mp hslack).resolve_left hμ_pos.ne'
  linarith

end Lemma1OptEligible

/-! ### Variational Inequality Characterization and Equilibrium Existence -/

section Lemma2AndTheorem1

/-- Variational inequality operator `F(y)` on `Flow GE GI T` for a CBCP scheme `(τ, B)`, taking
value `v_{t,g} l_e(x_{e,t}(y))` for `g : GE` and `v_{t,g} l_e(x_{e,t}(y)) + 1_{e=0} τ_t` for
`g : GI`. -/
def cbcpVIOperator {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ) (y : Flow GE GI T) :
    Flow GE GI T :=
  WithLp.toLp 2 (fun p : (GE ⊕ GI) × (Fin T × Fin 2) ↦
    let e := p.2.2
    let t := p.2.1
    match p.1 with
    | .inl g => v t (.inl g) * l e (edgeFlow y (e, t))
    | .inr g => v t (.inr g) * l e (edgeFlow y (e, t)) + (if e = 0 then τ t else 0))

/-- Definitional equality for `cbcpVIOperator`. -/
theorem cbcpVIOperator_def {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ) (y : Flow GE GI T) :
    cbcpVIOperator v l τ y = WithLp.toLp 2 (fun p : (GE ⊕ GI) × (Fin T × Fin 2) ↦
      match p.1 with
      | .inl g => v p.2.1 (.inl g) * l p.2.2 (edgeFlow y (p.2.2, p.2.1))
      | .inr g =>
          v p.2.1 (.inr g) * l p.2.2 (edgeFlow y (p.2.2, p.2.1)) +
            (if p.2.2 = 0 then τ p.2.1 else 0)) := by rfl

private lemma inner_cbcpVIOperator_eq {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ)
    (yStar y : Flow GE GI T) :
    inner ℝ (cbcpVIOperator v l τ yStar) (y - yStar) =
      ∑ t : Fin T, ∑ e : Fin 2,
        ((∑ g : GE, v t (.inl g) * l e (edgeFlow yStar (e, t)) *
            (y (.inl g, t, e) - yStar (.inl g, t, e))) +
          (∑ g : GI, (v t (.inr g) * l e (edgeFlow yStar (e, t)) +
            (if e = 0 then τ t else 0)) * (y (.inr g, t, e) - yStar (.inr g, t, e)))) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  have hL : (∑ g : GE, ∑ p : Fin T × Fin 2,
      (y (.inl g, p) - yStar (.inl g, p)) * cbcpVIOperator v l τ yStar (.inl g, p)) =
      ∑ t : Fin T, ∑ e : Fin 2, ∑ g : GE,
        v t (.inl g) * l e (edgeFlow yStar (e, t)) * (y (.inl g, t, e) - yStar (.inl g, t, e)) := by
    simp only [Fintype.sum_prod_type, cbcpVIOperator_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun g _ ↦ by simp [mul_comm]
  have hR : (∑ g : GI, ∑ p : Fin T × Fin 2,
      (y (.inr g, p) - yStar (.inr g, p)) * cbcpVIOperator v l τ yStar (.inr g, p)) =
      ∑ t : Fin T, ∑ e : Fin 2, ∑ g : GI,
        (v t (.inr g) * l e (edgeFlow yStar (e, t)) +
          (if e = 0 then τ t else 0)) * (y (.inr g, t, e) - yStar (.inr g, t, e)) := by
    simp only [Fintype.sum_prod_type, cbcpVIOperator_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun g _ ↦ by simp [mul_comm]
  rw [hL, hR, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_add_distrib]

/-- Continuity of `cbcpVIOperator` on `feasibleFlows GE GI τ B` when each latency function `l e`
is continuous on `Set.Ici 0`. -/
theorem continuousOn_cbcpVIOperator {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) {l : Fin 2 → ℝ → ℝ} (hl : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (τ : Fin T → ℝ) (B : ℝ) :
    ContinuousOn (cbcpVIOperator (GE := GE) (GI := GI) v l τ) (feasibleFlows GE GI τ B) := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun ⟨g, t, e⟩ ↦ ?_)
  have hedge : Continuous (fun y : Flow GE GI T ↦ edgeFlow y (e, t)) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (e, t)).comp continuous_edgeFlow
  have hl_comp : ContinuousOn (fun y : Flow GE GI T ↦ l e (edgeFlow y (e, t)))
      (feasibleFlows GE GI τ B) :=
    (hl e).comp hedge.continuousOn fun y hy ↦ edgeFlow_nonneg hy e t
  cases g with
  | inl g => exact continuousOn_const.mul hl_comp
  | inr g => exact (continuousOn_const.mul hl_comp).add continuousOn_const

/-- Variational inequality characterization of CBCP `(τ, B)`-equilibria via
`GameTheory.IsVariationalInequalitySol`: `yStar` is a CBCP `(τ, B)`-equilibrium if and only if it
solves `VI(feasibleFlows GE GI τ B, cbcpVIOperator v l τ)`. -/
theorem isCBCPEquilibrium_iff_isVariationalInequalitySol {GE GI : Type*} [Fintype GE]
    [Fintype GI] {T : ℕ} {v : Fin T → GE ⊕ GI → ℝ} {l : Fin 2 → ℝ → ℝ}
    {τ : Fin T → ℝ} {B : ℝ} {yStar : Flow GE GI T} :
    IsCBCPEquilibrium v l τ B yStar ↔
      GameTheory.IsVariationalInequalitySol (feasibleFlows GE GI τ B)
        (cbcpVIOperator v l τ) yStar := by
  rw [isCBCPEquilibrium_iff_optimal, feasibleFlows_def,
    GameTheory.isVariationalInequalitySol_blockProductSet_iff]
  have hEL : ∀ (g : GE) (w : UserFlow T),
      inner ℝ (GameTheory.blockSlice (cbcpVIOperator v l τ yStar) (.inl g))
        (w - GameTheory.blockSlice yStar (.inl g)) =
      eligibleCost v l (edgeFlow yStar) g w -
        eligibleCost v l (edgeFlow yStar) g (GameTheory.blockSlice yStar (.inl g)) := by
    intro g w
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [PiLp.sub_apply, GameTheory.blockSlice_apply, RCLike.inner_apply, conj_trivial,
      cbcpVIOperator_def, eligibleCost_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
  have hIN : ∀ (g : GI) (w : UserFlow T),
      inner ℝ (GameTheory.blockSlice (cbcpVIOperator v l τ yStar) (.inr g))
        (w - GameTheory.blockSlice yStar (.inr g)) =
      ineligibleCost v l τ (edgeFlow yStar) g w -
        ineligibleCost v l τ (edgeFlow yStar) g (GameTheory.blockSlice yStar (.inr g)) := by
    intro g w
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [PiLp.sub_apply, GameTheory.blockSlice_apply, RCLike.inner_apply, conj_trivial,
      cbcpVIOperator_def, ineligibleCost_def, ineligibleEdgeCost_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
  constructor
  · rintro ⟨hy, hI, hE⟩ i
    cases i with
    | inl g =>
      have hEg := isOptimalEligible_iff.mp (hE g)
      rw [groupFeasibleSet_inl]
      refine ⟨hEg.1, fun w hw ↦ ?_⟩
      rw [hEL g w, sub_nonneg]
      exact isMinOn_iff.mp hEg.2 w hw
    | inr g =>
      have hIg := isOptimalIneligible_iff.mp (hI g)
      rw [groupFeasibleSet_inr]
      refine ⟨hIg.1, fun w hw ↦ ?_⟩
      rw [hIN g w, sub_nonneg]
      exact isMinOn_iff.mp hIg.2 w hw
  · intro hvi
    refine ⟨fun i ↦ (hvi i).1,
        fun g ↦ isOptimalIneligible_iff.mpr
          ⟨(groupFeasibleSet_inr GE GI τ B g) ▸ (hvi (.inr g)).1,
            isMinOn_iff.mpr fun w hw ↦ ?_⟩,
        fun g ↦ isOptimalEligible_iff.mpr
          ⟨(groupFeasibleSet_inl GE GI τ B g) ▸ (hvi (.inl g)).1,
            isMinOn_iff.mpr fun w hw ↦ ?_⟩⟩
    · have h := (hvi (.inr g)).2 w (by rwa [groupFeasibleSet_inr])
      rw [hIN g w, sub_nonneg] at h
      exact h
    · have h := (hvi (.inl g)).2 w (by rwa [groupFeasibleSet_inl])
      rw [hEL g w, sub_nonneg] at h
      exact h

/-- Explicit coordinate-sum variational inequality characterization of CBCP `(τ, B)`-equilibria:
`yStar` is a CBCP `(τ, B)`-equilibrium if and only if `yStar ∈ feasibleFlows GE GI τ B` and the
sum pairing with `cbcpVIOperator v l τ yStar` is nonnegative against all
`y ∈ feasibleFlows GE GI τ B`. -/
theorem isCBCPEquilibrium_iff_viSum {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} {l : Fin 2 → ℝ → ℝ} {τ : Fin T → ℝ} {B : ℝ}
    {yStar : Flow GE GI T} :
    IsCBCPEquilibrium v l τ B yStar ↔
      yStar ∈ feasibleFlows GE GI τ B ∧
        ∀ y ∈ feasibleFlows GE GI τ B,
          0 ≤ ∑ t : Fin T, ∑ e : Fin 2,
            ((∑ g : GE, v t (.inl g) * l e (edgeFlow yStar (e, t)) *
                (y (.inl g, t, e) - yStar (.inl g, t, e))) +
              (∑ g : GI, (v t (.inr g) * l e (edgeFlow yStar (e, t)) +
                (if e = 0 then τ t else 0)) * (y (.inr g, t, e) - yStar (.inr g, t, e)))) := by
  rw [isCBCPEquilibrium_iff_isVariationalInequalitySol, GameTheory.isVariationalInequalitySol_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [inner_cbcpVIOperator_eq]

/-- Existence of a solution to the CBCP variational inequality for continuous latencies on
`Set.Ici 0` and `0 ≤ B`. -/
theorem exists_cbcpVI_sol (GE GI : Type*) [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) {l : Fin 2 → ℝ → ℝ} (hl : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (τ : Fin T → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ yStar : Flow GE GI T,
      GameTheory.IsVariationalInequalitySol (feasibleFlows GE GI τ B)
        (cbcpVIOperator v l τ) yStar :=
  GameTheory.exists_isVariationalInequalitySol_of_compact_convex
    (nonempty_feasibleFlows GE GI τ hB) (isCompact_feasibleFlows GE GI τ B)
    (convex_feasibleFlows GE GI τ B) (continuousOn_cbcpVIOperator v hl τ B)

/-- Existence of a CBCP `(τ, B)`-equilibrium for any tolls `τ`, nonnegative budget `0 ≤ B`,
continuous latency functions on `Set.Ici 0`, and potentially time-varying heterogeneous VoTs. -/
theorem exists_isCBCPEquilibrium (GE GI : Type*) [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) {l : Fin 2 → ℝ → ℝ} (hl : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (τ : Fin T → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ yStar : Flow GE GI T, IsCBCPEquilibrium v l τ B yStar := by
  obtain ⟨yStar, hvi⟩ := exists_cbcpVI_sol GE GI v hl τ hB
  exact ⟨yStar, isCBCPEquilibrium_iff_isVariationalInequalitySol.mpr hvi⟩

/-- Explicit equilibrium non-uniqueness witness: with two identical eligible groups (`Fin 2`),
`T = 2`, `τ ≡ 1`, `B = 1`, and symmetric latencies `x ↦ x`, swapping the period-0 and period-1
choices of the two groups yields two distinct CBCP equilibria with identical aggregate edge flows
`(1, 1)`. -/
theorem cbcp_nonunique_witness :
    let v : Fin 2 → Fin 2 ⊕ Empty → ℝ := fun _ _ ↦ 1
    let l : Fin 2 → ℝ → ℝ := fun _ x ↦ x
    let τ : Fin 2 → ℝ := fun _ ↦ 1
    let y₁ : Flow (Fin 2) Empty 2 := WithLp.toLp 2 fun p ↦
      if (p.1 = .inl 0 ∧ p.2 = (0, 0)) ∨ (p.1 = .inl 0 ∧ p.2 = (1, 1)) ∨
          (p.1 = .inl 1 ∧ p.2 = (0, 1)) ∨ (p.1 = .inl 1 ∧ p.2 = (1, 0)) then 1 else 0
    let y₂ : Flow (Fin 2) Empty 2 := WithLp.toLp 2 fun p ↦
      if (p.1 = .inl 0 ∧ p.2 = (0, 1)) ∨ (p.1 = .inl 0 ∧ p.2 = (1, 0)) ∨
          (p.1 = .inl 1 ∧ p.2 = (0, 0)) ∨ (p.1 = .inl 1 ∧ p.2 = (1, 1)) then 1 else 0
    y₁ ≠ y₂ ∧ IsCBCPEquilibrium v l τ 1 y₁ ∧ IsCBCPEquilibrium v l τ 1 y₂ := by
  intro v l τ y₁ y₂
  have hne : y₁ ≠ y₂ := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) (.inl 0, 0, 0)
    simp [y₁, y₂] at h0
  have heq : ∀ y : Flow (Fin 2) Empty 2,
      (∀ t e, edgeFlow y (e, t) = 1) → y ∈ feasibleFlows (Fin 2) Empty τ 1 →
      IsCBCPEquilibrium v l τ 1 y := by
    intro y hedge hy
    rw [isCBCPEquilibrium_def]
    refine ⟨hy, fun g ↦ Empty.elim g, fun g ↦ ?_⟩
    rw [isOptimalEligible_iff_threshold (fun _ ↦ zero_le_one) zero_le_one]
    have hmem : GameTheory.blockSlice y (.inl g) ∈ eligibleGroupSet τ 1 := by
      rw [feasibleFlows_def, GameTheory.mem_blockProductSet_iff] at hy
      simpa only [groupFeasibleSet_inl] using hy (.inl g)
    refine ⟨hmem, 0, le_rfl, by ring, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · simp [v, l, hedge t 0, hedge t 1]
    · simp [v, l, hedge t 0, hedge t 1]
  have hf1 : y₁ ∈ feasibleFlows (Fin 2) Empty τ 1 := by
    rw [mem_feasibleFlows_iff]
    refine ⟨fun ⟨g, t, e⟩ ↦ ?_, fun g t ↦ ?_, fun g ↦ ?_⟩
    · rcases g with g | g; · fin_cases g <;> fin_cases t <;> fin_cases e <;> simp [y₁]
      · exact Empty.elim g
    · rcases g with g | g; · fin_cases g <;> fin_cases t <;> simp [y₁]
      · exact Empty.elim g
    · fin_cases g <;> simp [τ, y₁]
  have hf2 : y₂ ∈ feasibleFlows (Fin 2) Empty τ 1 := by
    rw [mem_feasibleFlows_iff]
    refine ⟨fun ⟨g, t, e⟩ ↦ ?_, fun g t ↦ ?_, fun g ↦ ?_⟩
    · rcases g with g | g; · fin_cases g <;> fin_cases t <;> fin_cases e <;> simp [y₂]
      · exact Empty.elim g
    · rcases g with g | g; · fin_cases g <;> fin_cases t <;> simp [y₂]
      · exact Empty.elim g
    · fin_cases g <;> simp [τ, y₂]
  have hx1 : ∀ t e, edgeFlow y₁ (e, t) = 1 := fun t e ↦ by
    fin_cases t <;> fin_cases e <;> simp [edgeFlow_apply, y₁]
  have hx2 : ∀ t e, edgeFlow y₂ (e, t) = 1 := fun t e ↦ by
    fin_cases t <;> fin_cases e <;> simp [edgeFlow_apply, y₂]
  exact ⟨hne, heq y₁ hx1 hf1, heq y₂ hx2 hf2⟩

end Lemma2AndTheorem1

end Papers.arxiv_2210_15907
