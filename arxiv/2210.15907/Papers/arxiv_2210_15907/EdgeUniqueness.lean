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

public import Papers.arxiv_2210_15907.Equilibrium

/-!
# Shared Equilibrium Comparison Engine and Edge-Flow Uniqueness (Lemma 4)

This module formalizes the equilibrium edge-flow comparison theory and Lemma 4 of Jalota,
Lazarus, Bayen, and Pavone (`arXiv:2210.15907v1`):

- `strictMonoOn_of_strictConvexOn_monotoneOn`: strict convexity together with weak monotonicity on
  `Set.Ici 0` yields strict monotonicity on `Set.Ici 0`.
- `eligibleEdgeFlow_lt_of_edgeFlow_lt` and `eligible_swap_contradiction`: shared `S⁺`
  contradiction engine combining ineligible lane monotonicity with KKT multiplier conservation over
  eligible user groups.
- `cbcp_edgeFlow_le_of_tolls_budgets` and `cbcp_edgeFlow_le_of_uniform_tolls`: unified
  comparative comparison theorems covering Lemma 4, Lemma 5 (and its uniform-toll footnote),
  and Lemma 6.
- `eq_edgeFlow_of_isCBCPEquilibrium`, `eq_edgeFlow_of_isCBCPEquilibrium_of_strictConvexOn`,
  `uniqueEquilibriumEdgeFlow`, and `uniqueEquilibriumEdgeFlow_spec`: uniqueness of aggregate
  equilibrium edge flows across all CBCP `(τ, B)`-equilibria even with time-varying eligible VoTs.

## Main declarations

- `Papers.arxiv_2210_15907.strictMonoOn_of_strictConvexOn_monotoneOn`,
  `Papers.arxiv_2210_15907.eligibleEdgeFlow_lt_of_edgeFlow_lt`,
  `Papers.arxiv_2210_15907.eligible_swap_contradiction`,
  `Papers.arxiv_2210_15907.cbcp_edgeFlow_le_of_tolls_budgets`,
  `Papers.arxiv_2210_15907.cbcp_edgeFlow_le_of_uniform_tolls`,
  `Papers.arxiv_2210_15907.eq_edgeFlow_of_isCBCPEquilibrium`,
  `Papers.arxiv_2210_15907.eq_edgeFlow_of_isCBCPEquilibrium_of_strictConvexOn`,
  `Papers.arxiv_2210_15907.uniqueEquilibriumEdgeFlow`,
  `Papers.arxiv_2210_15907.uniqueEquilibriumEdgeFlow_def`,
  `Papers.arxiv_2210_15907.uniqueEquilibriumEdgeFlow_spec`.

## Source correspondence

Corresponds to `Jalota.ea.Arxiv_Oct27_2022.tex` (`\arxivtrue`):

- Lemma 4 (Section 4.1, Appendix C.3) and its
  strict-convexity remark: `eq_edgeFlow_of_isCBCPEquilibrium` and
  `eq_edgeFlow_of_isCBCPEquilibrium_of_strictConvexOn`.

## Formalization Notes

Lemma 4 requires positive VoTs (`0 < v t g`) and strict
monotonicity (`StrictMonoOn (l e) (Set.Ici 0)`), which follows from strict convexity and weak
monotonicity (`strictMonoOn_of_strictConvexOn_monotoneOn`) but fails under Section 3.1's literal
weak monotonicity alone (see `Papers.arxiv_2210_15907.Errata`).
-/

public section

namespace Papers.arxiv_2210_15907

open Filter Set

/-! ### Shared Equilibrium Comparison and Aggregate Edge-Flow Uniqueness -/

section ComparisonAndEdgeUniqueness

/-- Every strictly convex function on `Set.Ici 0` that is weakly monotone is strictly monotone on
`Set.Ici 0`. -/
theorem strictMonoOn_of_strictConvexOn_monotoneOn {f : ℝ → ℝ}
    (hsc : StrictConvexOn ℝ (Set.Ici 0) f) (hmono : MonotoneOn f (Set.Ici 0)) :
    StrictMonoOn f (Set.Ici 0) := by
  intro x hx y hy hxy
  have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ Set.Ici 0 :=
    hsc.1 hx hy (by positivity) (by positivity) (by norm_num)
  have hxle : f x ≤ f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) :=
    hmono hx hm (by simp only [smul_eq_mul]; linarith)
  have hsc_lt := hsc.2 hx hy hxy.ne (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hsc_lt hxle
  linarith

/-- If `yHigh` and `yLow` are CBCP equilibria under `(τHigh, BHigh)` and `(τLow, BLow)` with
`τLow t ≤ τHigh t` at a period `t` where `edgeFlow yLow (0, t) < edgeFlow yHigh (0, t)`, then
the aggregate eligible express-lane flow is also strictly larger in `yHigh` at period `t`. -/
theorem eligibleEdgeFlow_lt_of_edgeFlow_lt {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ t g, 0 < v t g) {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {τHigh τLow : Fin T → ℝ} {BHigh BLow : ℝ}
    {yHigh yLow : Flow GE GI T} (hyHigh : IsCBCPEquilibrium v l τHigh BHigh yHigh)
    (hyLow : IsCBCPEquilibrium v l τLow BLow yLow) {t : Fin T}
    (hτ_t : τLow t ≤ τHigh t) (hflow : edgeFlow yLow (0, t) < edgeFlow yHigh (0, t)) :
    eligibleEdgeFlow yLow 0 t < eligibleEdgeFlow yHigh 0 t := by
  rw [isCBCPEquilibrium_def] at hyHigh hyLow
  have hx1 : edgeFlow yHigh (1, t) < edgeFlow yLow (1, t) := by
    linarith [edgeFlow_add_eq hyHigh.1 t, edgeFlow_add_eq hyLow.1 t]
  have hl0 : l 0 (edgeFlow yLow (0, t)) < l 0 (edgeFlow yHigh (0, t)) :=
    hl 0 (edgeFlow_nonneg hyLow.1 0 t) (edgeFlow_nonneg hyHigh.1 0 t) hflow
  have hl1 : l 1 (edgeFlow yHigh (1, t)) < l 1 (edgeFlow yLow (1, t)) :=
    hl 1 (edgeFlow_nonneg hyHigh.1 1 t) (edgeFlow_nonneg hyLow.1 1 t) hx1
  have hI : ∀ g : GI, yHigh (.inr g, t, 0) ≤ yLow (.inr g, t, 0) := by
    intro g
    rcases eq_or_lt_of_le ((mem_Icc_of_mem_feasibleFlows hyHigh.1 (.inr g, t, 0)).1) with
      h0 | hpos
    · rw [← h0]; exact (mem_Icc_of_mem_feasibleFlows hyLow.1 (.inr g, t, 0)).1
    · have hcH := hyHigh.2.1 g t 0 hpos 1
      rw [ineligibleEdgeCost_def, ineligibleEdgeCost_def] at hcH
      simp only [↓reduceIte, one_ne_zero, add_zero] at hcH
      have hvg : 0 < v t (.inr g) := hv t (.inr g)
      have hcL : ineligibleEdgeCost v l τLow (edgeFlow yLow) g 0 t <
          ineligibleEdgeCost v l τLow (edgeFlow yLow) g 1 t := by
        rw [ineligibleEdgeCost_def, ineligibleEdgeCost_def]
        simp only [↓reduceIte, one_ne_zero, add_zero]
        have h0_lt := mul_lt_mul_of_pos_left hl0 hvg
        have h1_lt := mul_lt_mul_of_pos_left hl1 hvg
        linarith
      have hyLow1 : yLow (.inr g, t, 1) = 0 := by
        by_contra hne
        have h1pos : 0 < yLow (.inr g, t, 1) :=
          lt_of_le_of_ne (mem_Icc_of_mem_feasibleFlows hyLow.1 (.inr g, t, 1)).1 (Ne.symm hne)
        linarith [hyLow.2.1 g t 1 h1pos 0]
      have hyLow0 : yLow (.inr g, t, 0) = 1 := by
        linarith [(mem_feasibleFlows_iff.mp hyLow.1).2.1 (.inr g) t]
      rw [hyLow0]
      exact (mem_Icc_of_mem_feasibleFlows hyHigh.1 (.inr g, t, 0)).2
  have hI_sum : ineligibleEdgeFlow yHigh 0 t ≤ ineligibleEdgeFlow yLow 0 t := by
    rw [ineligibleEdgeFlow_def, ineligibleEdgeFlow_def]
    exact Finset.sum_le_sum fun g _ ↦ hI g
  rw [edgeFlow_eq_eligible_add_ineligible, edgeFlow_eq_eligible_add_ineligible] at hflow
  linarith

/-- Shared `S⁺` contradiction engine: if `S⁺ := {t | edgeFlow yLow (0, t) < edgeFlow yHigh (0, t)}`
is nonempty, eligible express-lane flows increase on `S⁺`, and every eligible group has `0 < w t`
at strictly increasing points in `S⁺` together with nonpositive `w`-weighted total increase across
`S⁺`, a contradiction follows. -/
theorem eligible_swap_contradiction {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {yHigh yLow : Flow GE GI T} {w : Fin T → ℝ} (hw : ∀ t, 0 ≤ w t)
    (h_elig : ∀ t, edgeFlow yLow (0, t) < edgeFlow yHigh (0, t) →
      eligibleEdgeFlow yLow 0 t < eligibleEdgeFlow yHigh 0 t)
    (h_grp : ∀ g : GE,
      (∃ t, edgeFlow yLow (0, t) < edgeFlow yHigh (0, t) ∧
        yLow (.inl g, t, 0) < yHigh (.inl g, t, 0)) →
      (∀ t, edgeFlow yLow (0, t) < edgeFlow yHigh (0, t) →
        yLow (.inl g, t, 0) < yHigh (.inl g, t, 0) → 0 < w t) ∧
      ∑ t ∈ Finset.univ.filter (fun t ↦ edgeFlow yLow (0, t) < edgeFlow yHigh (0, t)),
        w t * (yHigh (.inl g, t, 0) - yLow (.inl g, t, 0)) ≤ 0)
    (hS : ∃ t, edgeFlow yLow (0, t) < edgeFlow yHigh (0, t)) : False := by
  classical
  let sPlus : Finset (Fin T) :=
    Finset.univ.filter (fun t ↦ edgeFlow yLow (0, t) < edgeFlow yHigh (0, t))
  obtain ⟨t₀, ht₀⟩ := hS
  have ht₀_mem : t₀ ∈ sPlus := Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, ht₀⟩
  have hsum_pos_t₀ : 0 < eligibleEdgeFlow yHigh 0 t₀ - eligibleEdgeFlow yLow 0 t₀ :=
    sub_pos.mpr (h_elig t₀ ht₀)
  have hg₀_ex : ∃ g : GE, 0 < yHigh (.inl g, t₀, 0) - yLow (.inl g, t₀, 0) := by
    rw [eligibleEdgeFlow_def, eligibleEdgeFlow_def, ← Finset.sum_sub_distrib] at hsum_pos_t₀
    by_contra! hle
    have : ∑ g : GE, (yHigh (.inl g, t₀, 0) - yLow (.inl g, t₀, 0)) ≤ 0 :=
      Finset.sum_nonpos fun g _ ↦ hle g
    linarith
  obtain ⟨g₀, hg₀⟩ := hg₀_ex
  have hwt₀ : 0 < w t₀ := (h_grp g₀ ⟨t₀, ht₀, sub_pos.mp hg₀⟩).1 t₀ ht₀ (sub_pos.mp hg₀)
  have h_pos_sum :
      0 < ∑ t ∈ sPlus, w t * (eligibleEdgeFlow yHigh 0 t - eligibleEdgeFlow yLow 0 t) :=
    Finset.sum_pos' (fun t ht ↦ mul_nonneg (hw t)
        (sub_nonneg.mpr (h_elig t (Finset.mem_filter.mp ht).2).le))
      ⟨t₀, ht₀_mem, mul_pos hwt₀ hsum_pos_t₀⟩
  have h_grp_le : ∀ g : GE,
      ∑ t ∈ sPlus, w t * (yHigh (.inl g, t, 0) - yLow (.inl g, t, 0)) ≤ 0 := by
    intro g
    by_cases hex : ∃ t, edgeFlow yLow (0, t) < edgeFlow yHigh (0, t) ∧
        yLow (.inl g, t, 0) < yHigh (.inl g, t, 0)
    · exact (h_grp g hex).2
    · push Not at hex
      exact Finset.sum_nonpos fun t ht ↦
        mul_nonpos_of_nonneg_of_nonpos (hw t) (sub_nonpos.mpr (hex t (Finset.mem_filter.mp ht).2))
  have h_tot_le :
      ∑ t ∈ sPlus, w t * (eligibleEdgeFlow yHigh 0 t - eligibleEdgeFlow yLow 0 t) ≤ 0 := by
    calc ∑ t ∈ sPlus, w t * (eligibleEdgeFlow yHigh 0 t - eligibleEdgeFlow yLow 0 t)
        = ∑ t ∈ sPlus, ∑ g : GE, w t * (yHigh (.inl g, t, 0) - yLow (.inl g, t, 0)) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [eligibleEdgeFlow_def, eligibleEdgeFlow_def, ← Finset.sum_sub_distrib,
            Finset.mul_sum]
      _ = ∑ g : GE, ∑ t ∈ sPlus, w t * (yHigh (.inl g, t, 0) - yLow (.inl g, t, 0)) :=
          Finset.sum_comm
      _ ≤ 0 := Finset.sum_nonpos fun g _ ↦ h_grp_le g
  linarith

private lemma eligible_savings_lt {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ t g, 0 < v t g) {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {τHigh τLow : Fin T → ℝ} {BHigh BLow : ℝ}
    {yHigh yLow : Flow GE GI T} (hyHigh : yHigh ∈ feasibleFlows GE GI τHigh BHigh)
    (hyLow : yLow ∈ feasibleFlows GE GI τLow BLow) (g : GE) {t : Fin T}
    (ht : edgeFlow yLow (0, t) < edgeFlow yHigh (0, t)) :
    v t (.inl g) * (l 1 (edgeFlow yHigh (1, t)) - l 0 (edgeFlow yHigh (0, t))) <
      v t (.inl g) * (l 1 (edgeFlow yLow (1, t)) - l 0 (edgeFlow yLow (0, t))) := by
  have hx1 : edgeFlow yHigh (1, t) < edgeFlow yLow (1, t) := by
    linarith [edgeFlow_add_eq hyHigh t, edgeFlow_add_eq hyLow t]
  have hl0 := hl 0 (edgeFlow_nonneg hyLow 0 t) (edgeFlow_nonneg hyHigh 0 t) ht
  have hl1 := hl 1 (edgeFlow_nonneg hyHigh 1 t) (edgeFlow_nonneg hyLow 1 t) hx1
  exact mul_lt_mul_of_pos_left (by linarith) (hv t (.inl g))

private lemma eligible_savings_le {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ t g, 0 < v t g) {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {τHigh τLow : Fin T → ℝ} {BHigh BLow : ℝ}
    {yHigh yLow : Flow GE GI T} (hyHigh : yHigh ∈ feasibleFlows GE GI τHigh BHigh)
    (hyLow : yLow ∈ feasibleFlows GE GI τLow BLow) (g : GE) {t : Fin T}
    (ht : edgeFlow yHigh (0, t) ≤ edgeFlow yLow (0, t)) :
    v t (.inl g) * (l 1 (edgeFlow yLow (1, t)) - l 0 (edgeFlow yLow (0, t))) ≤
      v t (.inl g) * (l 1 (edgeFlow yHigh (1, t)) - l 0 (edgeFlow yHigh (0, t))) := by
  have hx1 : edgeFlow yLow (1, t) ≤ edgeFlow yHigh (1, t) := by
    linarith [edgeFlow_add_eq hyHigh t, edgeFlow_add_eq hyLow t]
  have hl0 := (hl 0).monotoneOn (edgeFlow_nonneg hyHigh 0 t) (edgeFlow_nonneg hyLow 0 t) ht
  have hl1 := (hl 1).monotoneOn (edgeFlow_nonneg hyLow 1 t) (edgeFlow_nonneg hyHigh 1 t) hx1
  exact mul_le_mul_of_nonneg_left (by linarith) (hv t (.inl g)).le

/-- Unified express-lane comparison theorem (Form 1): whenever `0 ≤ τLow t ≤ τHigh t`,
`0 ≤ BHigh ≤ BLow`, and `τHigh t = τLow t` outside `S⁺ := {t | xLow (0, t) < xHigh (0, t)}`,
no period can lie in `S⁺` (`∀ t, edgeFlow yHigh (0, t) ≤ edgeFlow yLow (0, t)`). -/
theorem cbcp_edgeFlow_le_of_tolls_budgets {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ t g, 0 < v t g) {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {τHigh τLow : Fin T → ℝ}
    (hτHigh : ∀ t, 0 ≤ τHigh t) (hτLow : ∀ t, 0 ≤ τLow t) (hτ_le : ∀ t, τLow t ≤ τHigh t)
    {BHigh BLow : ℝ} (hBHigh : 0 ≤ BHigh) (hBLow : 0 ≤ BLow) (hB_le : BHigh ≤ BLow)
    {yHigh yLow : Flow GE GI T} (hyHigh : IsCBCPEquilibrium v l τHigh BHigh yHigh)
    (hyLow : IsCBCPEquilibrium v l τLow BLow yLow)
    (h_out : ∀ t, edgeFlow yHigh (0, t) ≤ edgeFlow yLow (0, t) → τHigh t = τLow t) :
    ∀ t : Fin T, edgeFlow yHigh (0, t) ≤ edgeFlow yLow (0, t) := by
  by_contra! hS
  let sPlus : Finset (Fin T) :=
    Finset.univ.filter (fun t ↦ edgeFlow yLow (0, t) < edgeFlow yHigh (0, t))
  refine eligible_swap_contradiction (yHigh := yHigh) (yLow := yLow) (w := τLow) hτLow
    (fun t ht ↦ eligibleEdgeFlow_lt_of_edgeFlow_lt hv hl hyHigh hyLow (hτ_le t) ht) ?_ hS
  rw [isCBCPEquilibrium_def] at hyHigh hyLow
  intro g ⟨t₁, ht₁, hgt₁⟩
  obtain ⟨_, μH, hμH0, _, hμH_pos, hμH_lt⟩ :=
    (isOptimalEligible_iff_threshold hτHigh hBHigh).mp (hyHigh.2.2 g)
  obtain ⟨_, μL, hμL0, hμL_slack, hμL_ge, hμL_lt⟩ :=
    (isOptimalEligible_iff_threshold hτLow hBLow).mp (hyLow.2.2 g)
  have hμ_strict : ∀ t, edgeFlow yLow (0, t) < edgeFlow yHigh (0, t) →
      yLow (.inl g, t, 0) < yHigh (.inl g, t, 0) → μH < μL ∧ 0 < τLow t := by
    intro t ht hgt
    have hyHpos : 0 < yHigh (.inl g, t, 0) :=
      lt_of_le_of_lt (mem_Icc_of_mem_feasibleFlows hyLow.1 (.inl g, t, 0)).1 hgt
    have hyLlt : yLow (.inl g, t, 0) < 1 :=
      lt_of_lt_of_le hgt (mem_Icc_of_mem_feasibleFlows hyHigh.1 (.inl g, t, 0)).2
    have hmH : μH * τHigh t < μL * τLow t :=
      (hμH_pos t hyHpos).trans_lt
        ((eligible_savings_lt hv hl hyHigh.1 hyLow.1 g ht).trans_le (hμL_lt t hyLlt))
    have hτL_pos : 0 < τLow t := by
      by_contra! hle
      have h0 : τLow t = 0 := le_antisymm hle (hτLow t)
      rw [h0, mul_zero] at hmH
      linarith [mul_nonneg hμH0 (hτHigh t)]
    have hμHL : μH * τLow t < μL * τLow t :=
      (mul_le_mul_of_nonneg_left (hτ_le t) hμH0).trans_lt hmH
    exact ⟨lt_of_mul_lt_mul_right hμHL (hτLow t), hτL_pos⟩
  obtain ⟨hμ_lt, _⟩ := hμ_strict t₁ ht₁ hgt₁
  have hμL_pos : 0 < μL := lt_of_le_of_lt hμH0 hμ_lt
  have hbud_eq : ∑ t : Fin T, τLow t * yLow (.inl g, t, 0) = BLow := by
    simp only [GameTheory.blockSlice_apply] at hμL_slack
    have hdiff : BLow - ∑ t : Fin T, τLow t * yLow (.inl g, t, 0) = 0 :=
      (mul_eq_zero.mp hμL_slack).resolve_left hμL_pos.ne'
    linarith
  have hbud_le : ∑ t : Fin T, τLow t * yHigh (.inl g, t, 0) ≤
      ∑ t : Fin T, τLow t * yLow (.inl g, t, 0) := by
    calc ∑ t : Fin T, τLow t * yHigh (.inl g, t, 0)
        ≤ ∑ t : Fin T, τHigh t * yHigh (.inl g, t, 0) :=
          Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (hτ_le t)
            (mem_Icc_of_mem_feasibleFlows hyHigh.1 (.inl g, t, 0)).1
      _ ≤ BHigh := (mem_feasibleFlows_iff.mp hyHigh.1).2.2 g
      _ ≤ BLow := hB_le
      _ = ∑ t : Fin T, τLow t * yLow (.inl g, t, 0) := hbud_eq.symm
  have h_out_nn : ∀ t ∉ sPlus, 0 ≤ τLow t * (yHigh (.inl g, t, 0) - yLow (.inl g, t, 0)) := by
    intro t ht
    have hle : edgeFlow yHigh (0, t) ≤ edgeFlow yLow (0, t) := by
      simpa [sPlus, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using ht
    rcases le_or_gt (yLow (.inl g, t, 0)) (yHigh (.inl g, t, 0)) with hge | hlt
    · exact mul_nonneg (hτLow t) (sub_nonneg.mpr hge)
    · have hyLpos : 0 < yLow (.inl g, t, 0) :=
        lt_of_le_of_lt (mem_Icc_of_mem_feasibleFlows hyHigh.1 (.inl g, t, 0)).1 hlt
      have hyHlt : yHigh (.inl g, t, 0) < 1 :=
        lt_of_lt_of_le hlt (mem_Icc_of_mem_feasibleFlows hyLow.1 (.inl g, t, 0)).2
      have hμ_out : μL * τLow t ≤ μH * τHigh t :=
        (hμL_ge t hyLpos).trans
          ((eligible_savings_le hv hl hyHigh.1 hyLow.1 g hle).trans (hμH_lt t hyHlt))
      rw [h_out t hle] at hμ_out
      have hτ0 : τLow t = 0 := by
        by_contra hne
        have hpos := lt_of_le_of_ne (hτLow t) (Ne.symm hne)
        linarith [mul_lt_mul_of_pos_right hμ_lt hpos]
      rw [hτ0, zero_mul]
  refine ⟨fun t ht hgt ↦ (hμ_strict t ht hgt).2, ?_⟩
  have htot : ∑ t : Fin T, τLow t * (yHigh (.inl g, t, 0) - yLow (.inl g, t, 0)) ≤ 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  rw [← Finset.sum_add_sum_compl sPlus (fun t ↦ τLow t * (yHigh (.inl g, t, 0) -
      yLow (.inl g, t, 0)))] at htot
  have hcomp_nn : 0 ≤ ∑ t ∈ sPlusᶜ, τLow t * (yHigh (.inl g, t, 0) - yLow (.inl g, t, 0)) :=
    Finset.sum_nonneg fun t ht ↦ h_out_nn t (Finset.mem_compl.mp ht)
  linarith

/-- Uniform-toll comparison theorem: if all periods share a uniform toll `cLow ≤ cHigh`
(`0 ≤ cLow`) and `0 ≤ BHigh ≤ BLow`, then every period satisfies
`edgeFlow yHigh (0, t) ≤ edgeFlow yLow (0, t)`. -/
theorem cbcp_edgeFlow_le_of_uniform_tolls {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ t g, 0 < v t g) {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {cHigh cLow BHigh BLow : ℝ}
    (hcLow : 0 ≤ cLow) (hc_le : cLow ≤ cHigh) (hBHigh : 0 ≤ BHigh) (hBLow : 0 ≤ BLow)
    (hB_le : BHigh ≤ BLow) {yHigh yLow : Flow GE GI T}
    (hyHigh : IsCBCPEquilibrium v l (fun _ ↦ cHigh) BHigh yHigh)
    (hyLow : IsCBCPEquilibrium v l (fun _ ↦ cLow) BLow yLow) :
    ∀ t : Fin T, edgeFlow yHigh (0, t) ≤ edgeFlow yLow (0, t) := by
  by_contra! hS
  have hcHigh : 0 ≤ cHigh := hcLow.trans hc_le
  rcases eq_or_lt_of_le hcLow with rfl | hcL_pos
  · obtain ⟨t₀, ht₀⟩ := hS
    have h_elig := eligibleEdgeFlow_lt_of_edgeFlow_lt hv hl hyHigh hyLow hc_le ht₀
    rw [isCBCPEquilibrium_def] at hyHigh hyLow
    have hex : ∃ g : GE, yLow (.inl g, t₀, 0) < yHigh (.inl g, t₀, 0) := by
      by_contra! hle
      have : ∑ g : GE, yHigh (.inl g, t₀, 0) ≤ ∑ g : GE, yLow (.inl g, t₀, 0) :=
        Finset.sum_le_sum fun g _ ↦ hle g
      rw [← eligibleEdgeFlow_def, ← eligibleEdgeFlow_def] at this
      linarith
    obtain ⟨g, hgt⟩ := hex
    obtain ⟨_, μH, hμH0, _, hμH_pos, _⟩ :=
      (isOptimalEligible_iff_threshold (fun _ ↦ hcHigh) hBHigh).mp (hyHigh.2.2 g)
    obtain ⟨_, _, _, _, _, hμL_lt⟩ :=
      (isOptimalEligible_iff_threshold (fun _ ↦ le_rfl) hBLow).mp (hyLow.2.2 g)
    have hyHpos : 0 < yHigh (.inl g, t₀, 0) :=
      lt_of_le_of_lt (mem_Icc_of_mem_feasibleFlows hyLow.1 (.inl g, t₀, 0)).1 hgt
    have hyLlt : yLow (.inl g, t₀, 0) < 1 :=
      lt_of_lt_of_le hgt (mem_Icc_of_mem_feasibleFlows hyHigh.1 (.inl g, t₀, 0)).2
    have h_le0 := hμL_lt t₀ hyLlt
    simp only [mul_zero] at h_le0
    linarith [hμH_pos t₀ hyHpos, eligible_savings_lt hv hl hyHigh.1 hyLow.1 g ht₀,
      mul_nonneg hμH0 hcHigh]
  · have hcH_pos : 0 < cHigh := hcL_pos.trans_le hc_le
    let sPlus : Finset (Fin T) :=
      Finset.univ.filter (fun t ↦ edgeFlow yLow (0, t) < edgeFlow yHigh (0, t))
    refine eligible_swap_contradiction (yHigh := yHigh) (yLow := yLow) (w := fun _ ↦ 1)
      (fun _ ↦ zero_le_one)
      (fun t ht ↦ eligibleEdgeFlow_lt_of_edgeFlow_lt hv hl hyHigh hyLow hc_le ht) ?_ hS
    rw [isCBCPEquilibrium_def] at hyHigh hyLow
    intro g ⟨t₁, ht₁, hgt₁⟩
    obtain ⟨_, μH, hμH0, _, hμH_pos, hμH_lt⟩ :=
      (isOptimalEligible_iff_threshold (fun _ ↦ hcHigh) hBHigh).mp (hyHigh.2.2 g)
    obtain ⟨_, μL, hμL0, hμL_slack, hμL_ge, hμL_lt⟩ :=
      (isOptimalEligible_iff_threshold (fun _ ↦ hcLow) hBLow).mp (hyLow.2.2 g)
    have hyHpos : 0 < yHigh (.inl g, t₁, 0) :=
      lt_of_le_of_lt (mem_Icc_of_mem_feasibleFlows hyLow.1 (.inl g, t₁, 0)).1 hgt₁
    have hyLlt : yLow (.inl g, t₁, 0) < 1 :=
      lt_of_lt_of_le hgt₁ (mem_Icc_of_mem_feasibleFlows hyHigh.1 (.inl g, t₁, 0)).2
    have hlam_lt : μH * cHigh < μL * cLow :=
      (hμH_pos t₁ hyHpos).trans_lt
        ((eligible_savings_lt hv hl hyHigh.1 hyLow.1 g ht₁).trans_le (hμL_lt t₁ hyLlt))
    have hμL_pos : 0 < μL := by
      by_contra! hle
      have h0 : μL = 0 := le_antisymm hle hμL0
      rw [h0, zero_mul] at hlam_lt
      linarith [mul_nonneg hμH0 hcHigh]
    have hbud_L : ∑ t : Fin T, yLow (.inl g, t, 0) = BLow / cLow := by
      have hsum : ∑ t : Fin T, cLow * yLow (.inl g, t, 0) = BLow := by
        simp only [GameTheory.blockSlice_apply] at hμL_slack
        have hd : BLow - ∑ t : Fin T, cLow * yLow (.inl g, t, 0) = 0 :=
          (mul_eq_zero.mp hμL_slack).resolve_left hμL_pos.ne'
        linarith
      rw [← Finset.mul_sum] at hsum
      exact (eq_div_iff hcL_pos.ne').mpr (by linarith)
    have hbud_H : ∑ t : Fin T, yHigh (.inl g, t, 0) ≤ BHigh / cHigh := by
      have hsum : cHigh * ∑ t : Fin T, yHigh (.inl g, t, 0) ≤ BHigh := by
        rw [Finset.mul_sum]
        exact (mem_feasibleFlows_iff.mp hyHigh.1).2.2 g
      exact (le_div_iff₀ hcH_pos).mpr (by linarith)
    have hbud_le : ∑ t : Fin T, yHigh (.inl g, t, 0) ≤ ∑ t : Fin T, yLow (.inl g, t, 0) := by
      have hdiv : BHigh / cHigh ≤ BLow / cLow :=
        (div_le_div_iff₀ hcH_pos hcL_pos).mpr <| by
          calc BHigh * cLow ≤ BLow * cLow := mul_le_mul_of_nonneg_right hB_le hcL_pos.le
            _ ≤ BLow * cHigh := mul_le_mul_of_nonneg_left hc_le hBLow
      linarith
    have h_out_nn : ∀ t ∉ sPlus, 0 ≤ 1 * (yHigh (.inl g, t, 0) - yLow (.inl g, t, 0)) := by
      intro t ht
      have hle : edgeFlow yHigh (0, t) ≤ edgeFlow yLow (0, t) := by
        simpa [sPlus, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using ht
      by_contra! hlt
      have hgt : yHigh (.inl g, t, 0) < yLow (.inl g, t, 0) := by linarith
      have hyLpos : 0 < yLow (.inl g, t, 0) :=
        lt_of_le_of_lt (mem_Icc_of_mem_feasibleFlows hyHigh.1 (.inl g, t, 0)).1 hgt
      have hyHlt : yHigh (.inl g, t, 0) < 1 :=
        lt_of_lt_of_le hgt (mem_Icc_of_mem_feasibleFlows hyLow.1 (.inl g, t, 0)).2
      linarith [hμL_ge t hyLpos, eligible_savings_le hv hl hyHigh.1 hyLow.1 g hle, hμH_lt t hyHlt]
    refine ⟨fun _ _ _ ↦ zero_lt_one, ?_⟩
    have htot : ∑ t : Fin T, (1 : ℝ) * (yHigh (.inl g, t, 0) - yLow (.inl g, t, 0)) ≤ 0 := by
      simp only [one_mul, Finset.sum_sub_distrib]
      linarith
    rw [← Finset.sum_add_sum_compl sPlus
      (fun t ↦ (1 : ℝ) * (yHigh (.inl g, t, 0) - yLow (.inl g, t, 0)))] at htot
    have hcomp_nn : 0 ≤ ∑ t ∈ sPlusᶜ, (1 : ℝ) * (yHigh (.inl g, t, 0) - yLow (.inl g, t, 0)) :=
      Finset.sum_nonneg fun t ht ↦ h_out_nn t (Finset.mem_compl.mp ht)
    linarith

/-- Aggregate edge-flow uniqueness: for any CBCP scheme `(τ, B)` with `τ ≥ 0` and `B ≥ 0`,
positive values of time, and strictly monotone latencies on `Set.Ici 0`, all CBCP
`(τ, B)`-equilibria share the same aggregate edge flow vector `edgeFlow y`. -/
theorem eq_edgeFlow_of_isCBCPEquilibrium {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ t g, 0 < v t g) {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {τ : Fin T → ℝ} (hτ : ∀ t, 0 ≤ τ t)
    {B : ℝ} (hB : 0 ≤ B) {y₁ y₂ : Flow GE GI T}
    (hy₁ : IsCBCPEquilibrium v l τ B y₁) (hy₂ : IsCBCPEquilibrium v l τ B y₂) :
    edgeFlow y₁ = edgeFlow y₂ := by
  have hle12 : ∀ t, edgeFlow y₁ (0, t) ≤ edgeFlow y₂ (0, t) :=
    cbcp_edgeFlow_le_of_tolls_budgets hv hl hτ hτ (fun _ ↦ le_rfl) hB hB le_rfl hy₁ hy₂
      (fun _ _ ↦ rfl)
  have hle21 : ∀ t, edgeFlow y₂ (0, t) ≤ edgeFlow y₁ (0, t) :=
    cbcp_edgeFlow_le_of_tolls_budgets hv hl hτ hτ (fun _ ↦ le_rfl) hB hB le_rfl hy₂ hy₁
      (fun _ _ ↦ rfl)
  ext ⟨e, t⟩
  have h0 : edgeFlow y₁ (0, t) = edgeFlow y₂ (0, t) := le_antisymm (hle12 t) (hle21 t)
  have h1 : edgeFlow y₁ (1, t) = edgeFlow y₂ (1, t) := by
    rw [isCBCPEquilibrium_def] at hy₁ hy₂
    linarith [edgeFlow_add_eq hy₁.1 t, edgeFlow_add_eq hy₂.1 t]
  fin_cases e <;> [exact h0; exact h1]

/-- Aggregate edge-flow uniqueness under strict convexity and weak monotonicity: for any CBCP
scheme `(τ, B)` with `τ ≥ 0` and `B ≥ 0`, positive values of time, and strictly convex weakly
monotone latencies on `Set.Ici 0`, all CBCP `(τ, B)`-equilibria share the same aggregate edge flow
vector `edgeFlow y`. -/
theorem eq_edgeFlow_of_isCBCPEquilibrium_of_strictConvexOn {GE GI : Type*} [Fintype GE] [Fintype GI]
    {T : ℕ} {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ t g, 0 < v t g) {l : Fin 2 → ℝ → ℝ}
    (hl_sc : ∀ e, StrictConvexOn ℝ (Set.Ici 0) (l e))
    (hl_mono : ∀ e, MonotoneOn (l e) (Set.Ici 0)) {τ : Fin T → ℝ} (hτ : ∀ t, 0 ≤ τ t)
    {B : ℝ} (hB : 0 ≤ B) {y₁ y₂ : Flow GE GI T}
    (hy₁ : IsCBCPEquilibrium v l τ B y₁) (hy₂ : IsCBCPEquilibrium v l τ B y₂) :
    edgeFlow y₁ = edgeFlow y₂ :=
  eq_edgeFlow_of_isCBCPEquilibrium hv
    (fun e ↦ strictMonoOn_of_strictConvexOn_monotoneOn (hl_sc e) (hl_mono e)) hτ hB hy₁ hy₂

/-- Canonical unique aggregate equilibrium edge flow map `(τ, B) ↦ EdgeFlow T`. -/
noncomputable def uniqueEquilibriumEdgeFlow (GE GI : Type*) [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ) (B : ℝ) : EdgeFlow T :=
  let _ := Classical.propDecidable (∃ y : Flow GE GI T, IsCBCPEquilibrium v l τ B y)
  if h : ∃ y : Flow GE GI T, IsCBCPEquilibrium v l τ B y then edgeFlow h.choose else 0

/-- Definitional equality for `uniqueEquilibriumEdgeFlow`. -/
theorem uniqueEquilibriumEdgeFlow_def (GE GI : Type*) [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ) (B : ℝ) :
    uniqueEquilibriumEdgeFlow GE GI v l τ B =
      let _ := Classical.propDecidable (∃ y : Flow GE GI T, IsCBCPEquilibrium v l τ B y)
      if h : ∃ y : Flow GE GI T, IsCBCPEquilibrium v l τ B y then edgeFlow h.choose else 0 := by rfl

/-- Specification of `uniqueEquilibriumEdgeFlow`: for every CBCP `(τ, B)`-equilibrium `y`,
`edgeFlow y = uniqueEquilibriumEdgeFlow GE GI v l τ B`. -/
theorem uniqueEquilibriumEdgeFlow_spec {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv : ∀ t g, 0 < v t g) {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {τ : Fin T → ℝ} (hτ : ∀ t, 0 ≤ τ t)
    {B : ℝ} (hB : 0 ≤ B) {y : Flow GE GI T} (hy : IsCBCPEquilibrium v l τ B y) :
    edgeFlow y = uniqueEquilibriumEdgeFlow GE GI v l τ B := by
  classical
  rw [uniqueEquilibriumEdgeFlow_def]
  split_ifs with h
  · exact eq_edgeFlow_of_isCBCPEquilibrium hv hl hτ hB hy h.choose_spec
  · exact absurd ⟨y, hy⟩ h

end ComparisonAndEdgeUniqueness

end Papers.arxiv_2210_15907
