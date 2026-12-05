module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuto Mitsunobu, Reiji Suda, Vorapong
   Suppakitpaisarn, "Worst-Case Analysis of LPT Scheduling on Small Number of Non-Identical
   Processors", arXiv:2203.02724, https://arxiv.org/abs/2203.02724. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02724.NPlusTwo

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tight Approximation Ratios for `3, 4, 5` Processors (Main Theorem)

This module formalizes Section 5 of Mitsunobu–Suda–Suppakitpaisarn (`arXiv:2203.02724`),
establishing the tight worst-case approximation ratio `ρ_m` of the Longest Processing Time (LPT)
scheduling algorithm on `m ∈ {3, 4, 5}` uniform (non-identical) processors:

* `approxRatio_le_rho_three`, `approxRatio_le_rho_four`, `approxRatio_le_rho_five`: tight upper
  bounds for `m = 3, 4, 5` (including the counting argument ruling out minimal `(5, 8)` instances).
* `theorem_main`: **Theorem 3** — for `m ∈ {3, 4, 5}`, every valid instance satisfies
  `approxRatio I ≤ ρ_m` and the bound is attained.
* `worstCaseApproxRatio_eq_rho`: supremum formulation `worstCaseApproxRatio m = ρ_m`.
* `lpt_makespan_le_rho_mul_opt`: per-schedule form `makespan I A ≤ ρ_m * optMakespan I` for
  every valid LPT schedule `A`.
* Concrete non-degenerate joint non-vacuity witnesses (`witness_main_attained`,
  `isMinimal_gisInstance_two`, `isMinimal_gisInstance_three`).
-/

public section

namespace Papers.arxiv_2203_02724

section MainHelpers

/-- If `m > 0` and `optMakespan I > 0`, then `I` has at least one task (`0 < n`). -/
theorem pos_tasks_of_optMakespan_pos {m n : ℕ} {I : Instance m n}
    (hm : 0 < m) (hopt : 0 < optMakespan I) : 0 < n := by
  by_contra h0
  have hn0 : n = 0 := by omega
  subst hn0
  have hA : makespan I (fun i : Fin 0 ↦ Fin.elim0 i) ≤ 0 := by
    rw [makespan_le_iff hm]
    intro p
    rw [completionTime_eq_div, workload_eq_sum]
    have hemp : taskSet (fun i : Fin 0 ↦ Fin.elim0 i) p = ∅ := by
      ext i; exact Fin.elim0 i
    rw [hemp, Finset.sum_empty, zero_div]
  linarith [optMakespan_le I (fun i : Fin 0 ↦ Fin.elim0 i)]

/-- If `m > 0` and `optMakespan I = 0`, then every schedule has makespan `0`. -/
theorem makespan_eq_zero_of_optMakespan_eq_zero {m n : ℕ} {I : Instance m n}
    (hm : 0 < m) (hopt : optMakespan I = 0) (A : Fin n → Fin m) :
    makespan I A = 0 := by
  obtain ⟨B, hB⟩ := exists_optAssignment I hm
  have hB0 : makespan I B = 0 := by rw [(isOptimal_iff I B).mp hB, hopt]
  have hsize0 : ∀ i : Fin n, I.size i = 0 := by
    intro i
    have hc : completionTime I B (B i) ≤ 0 := by
      rw [← hB0]; exact completionTime_le_makespan I B (B i)
    rw [completionTime_eq_div, div_le_iff₀ (I.speed_pos (B i)), zero_mul] at hc
    have hle : I.size i ≤ workload I B (B i) := size_le_workload I B (mem_taskSet.mpr rfl)
    linarith [I.size_nonneg i]
  apply le_antisymm _ (makespan_nonneg I A)
  rw [makespan_le_iff hm]
  intro p
  rw [completionTime_eq_div, workload_eq_sum]
  have hsum0 : ∑ i ∈ taskSet A p, I.size i = 0 := Finset.sum_eq_zero fun i _ ↦ hsize0 i
  rw [hsum0, zero_div]

/-- Helper: in any minimal normalized `(m, n)` instance with `1 < ρ_I`, we have `m + 1 ≤ n`. -/
private lemma add_one_le_tasks_of_minimal {m n : ℕ} {I : Instance m n} {A A_opt : Fin n → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hoptA : IsOptimal I A_opt) (hρ : 1 < approxRatio I) :
    m + 1 ≤ n := by
  have hn_pos := ((isMinimal_iff I).mp hmin).2.1
  have hsum := sum_card_lptWithoutLast A hn_pos
  have hge : m ≤ ∑ p : Fin m, (lptWithoutLast A p).card := by
    calc m = ∑ _p : Fin m, 1 := by simp
      _ ≤ ∑ p : Fin m, (lptWithoutLast A p).card :=
          Finset.sum_le_sum fun p _ ↦
            Finset.card_pos.mpr (lemma_sec31_lpt hmin hnorm hord hmax hoptA hρ p)
  omega

/-- Shared minimal-reduction helper for `m ≥ 2`: if every strictly smaller processor count
`1 ≤ m' < m` has approximation ratio at most `ρ_m`, and `I : Instance m n` exceeds `ρ_m`, then
there exists a canonical minimal normalized `(m, n')` instance with `ρ_m < approxRatio J'`,
`m + 1 ≤ n'`, and `n' ≤ ∑ t(i) ≤ (m - 1) / (ρ_{J'} - 1)`. -/
private lemma exists_canonical_minimal_of_gt_rho {m n : ℕ} (hm2 : 2 ≤ m)
    (hprev : ∀ (m' n' : ℕ), 1 ≤ m' → m' < m →
      ∀ (J : Instance m' n'), 0 < n' → 0 < optMakespan J → approxRatio J ≤ rho m)
    {I : Instance m n} (hopt : 0 < optMakespan I) (hgt : rho m < approxRatio I) :
    ∃ (n' : ℕ) (J' : Instance m n') (A A_opt : Fin n' → Fin m),
      IsMinimal J' ∧ IsNormalized J' ∧ IsLPTOrdered J' A ∧
      makespan J' A = lptMakespan J' ∧ IsOptimal J' A_opt ∧
      rho m < approxRatio J' ∧ m + 1 ≤ n' ∧
      (n' : ℝ) ≤ ∑ i : Fin n', J'.size i ∧
      ∑ i : Fin n', J'.size i ≤ ((m : ℝ) - 1) / (approxRatio J' - 1) := by
  have hn : 0 < n := pos_tasks_of_optMakespan_pos (by omega) hopt
  obtain ⟨m', n', J, hm'le, _, hminJ, hgtJ⟩ :=
    exists_minimal_of_approxRatio_gt I (by omega) hn hopt hgt
  have hm'pos := ((isMinimal_iff J).mp hminJ).1
  have hm'_eq : m' = m := by
    by_contra hne
    have hle := hprev m' n' hm'pos (by omega) J ((isMinimal_iff J).mp hminJ).2.1
      ((isMinimal_iff J).mp hminJ).2.2.1
    linarith
  subst hm'_eq
  obtain ⟨J', A, A_opt, hmin', hnorm', hratio', hord', hmax', hoptA', _, _⟩ :=
    exists_canonical_minimal hminJ
  rw [← hratio'] at hgtJ
  have hρ_gt1 : 1 < approxRatio J' := lt_trans (one_lt_rho hm2) hgtJ
  obtain ⟨hn'_le, hsum_le⟩ := lemma_lem15 hmin' hnorm' hord' hmax' hoptA' hρ_gt1
  exact ⟨n', J', A, A_opt, hmin', hnorm', hord', hmax', hoptA', hgtJ,
    add_one_le_tasks_of_minimal hmin' hnorm' hord' hmax' hoptA' hρ_gt1, hn'_le, hsum_le⟩

end MainHelpers

section TightBounds

/-- Tight upper bound for `m = 3` processors (Section 5 of `arXiv:2203.02724`). -/
theorem approxRatio_le_rho_three {n : ℕ} (I : Instance 3 n) (hopt : 0 < optMakespan I) :
    approxRatio I ≤ rho 3 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨n', J', _, _, hmin', _, _, _, _, hgtJ, hn'_ge4, hn'_le, hsum_le⟩ :=
    exists_canonical_minimal_of_gt_rho (m := 3) (by omega)
      (fun m' _ hm1 hlt J hnJ hoptJ ↦ by
        rcases (by omega : m' = 1 ∨ m' = 2) with rfl | rfl
        · linarith [approxRatio_one_proc J hoptJ, one_lt_rho (by omega : 2 ≤ 3)]
        · linarith [approxRatio_le_rho_two J hnJ hoptJ,
            rho_strictMono (by omega : 1 ≤ 2) (by omega : 2 < 3)])
      hopt hgt
  have hρ_138 : (69 : ℝ) / 50 < approxRatio J' := lt_trans rho_three_gt hgtJ
  have hn'_lt6 : n' < 6 := by
    have hbound : ((3 : ℝ) - 1) / (approxRatio J' - 1) < 6 := by
      rw [div_lt_iff₀ (by linarith : 0 < approxRatio J' - 1)]
      linarith
    have hcast : (n' : ℝ) < 6 := lt_of_le_of_lt (le_trans hn'_le hsum_le) hbound
    exact_mod_cast hcast
  rcases (by omega : n' = 4 ∨ n' = 5) with rfl | rfl
  · linarith [theorem_thm1 hmin']
  · exact theorem_thm2 J' hmin'

/-- Tight upper bound for `m = 4` processors (Section 5 of `arXiv:2203.02724`). -/
theorem approxRatio_le_rho_four {n : ℕ} (I : Instance 4 n) (hopt : 0 < optMakespan I) :
    approxRatio I ≤ rho 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨n', J', _, _, hmin', _, _, _, _, hgtJ, hn'_ge5, hn'_le, hsum_le⟩ :=
    exists_canonical_minimal_of_gt_rho (m := 4) (by omega)
      (fun m' _ hm1 hlt J hnJ hoptJ ↦ by
        rcases (by omega : m' = 1 ∨ m' = 2 ∨ m' = 3) with rfl | rfl | rfl
        · linarith [approxRatio_one_proc J hoptJ, one_lt_rho (by omega : 2 ≤ 4)]
        · linarith [approxRatio_le_rho_two J hnJ hoptJ,
            rho_strictMono (by omega : 1 ≤ 2) (by omega : 2 < 4)]
        · linarith [approxRatio_le_rho_three J hoptJ,
            rho_strictMono (by omega : 1 ≤ 3) (by omega : 3 < 4)])
      hopt hgt
  have hρ_143 : (143 : ℝ) / 100 < approxRatio J' := lt_trans rho_four_gt hgtJ
  have hn'_lt7 : n' < 7 := by
    have hbound : ((4 : ℝ) - 1) / (approxRatio J' - 1) < 7 := by
      rw [div_lt_iff₀ (by linarith : 0 < approxRatio J' - 1)]
      linarith
    have hcast : (n' : ℝ) < 7 := lt_of_le_of_lt (le_trans hn'_le hsum_le) hbound
    exact_mod_cast hcast
  rcases (by omega : n' = 5 ∨ n' = 6) with rfl | rfl
  · linarith [theorem_thm1 hmin']
  · exact theorem_thm2 J' hmin'

/-- Tight upper bound for `m = 5` processors (Section 5 of `arXiv:2203.02724`). -/
theorem approxRatio_le_rho_five {n : ℕ} (I : Instance 5 n) (hopt : 0 < optMakespan I) :
    approxRatio I ≤ rho 5 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨n', J', A, A_opt, hmin', hnorm', hord', hmax', hoptA', hgtJ, hn'_ge6, hn'_le, hsum_le⟩ :=
    exists_canonical_minimal_of_gt_rho (m := 5) (by omega)
      (fun m' _ hm1 hlt J hnJ hoptJ ↦ by
        rcases (by omega : m' = 1 ∨ m' = 2 ∨ m' = 3 ∨ m' = 4) with rfl | rfl | rfl | rfl
        · linarith [approxRatio_one_proc J hoptJ, one_lt_rho (by omega : 2 ≤ 5)]
        · linarith [approxRatio_le_rho_two J hnJ hoptJ,
            rho_strictMono (by omega : 1 ≤ 2) (by omega : 2 < 5)]
        · linarith [approxRatio_le_rho_three J hoptJ,
            rho_strictMono (by omega : 1 ≤ 3) (by omega : 3 < 5)]
        · linarith [approxRatio_le_rho_four J hoptJ,
            rho_strictMono (by omega : 1 ≤ 4) (by omega : 4 < 5)])
      hopt hgt
  have hρ_gt1 : 1 < approxRatio J' := lt_trans (one_lt_rho (by omega : 2 ≤ 5)) hgtJ
  have hρ_145 : (29 : ℝ) / 20 < approxRatio J' := lt_trans rho_five_gt hgtJ
  have hsum_lt : ∑ i : Fin n', J'.size i < 80 / 9 := by
    have hbound : ((5 : ℝ) - 1) / (approxRatio J' - 1) < 80 / 9 := by
      rw [div_lt_iff₀ (by linarith : 0 < approxRatio J' - 1)]
      linarith
    exact lt_of_le_of_lt hsum_le hbound
  have hn'_lt9 : n' < 9 := by
    have hcast : (n' : ℝ) < 9 := by linarith
    exact_mod_cast hcast
  rcases (by omega : n' = 6 ∨ n' = 7 ∨ n' = 8) with rfl | rfl | rfl
  · linarith [theorem_thm1 hmin']
  · exact theorem_thm2 J' hmin'
  · -- `(m', n') = (5, 8)`: every processor has `|T*_J(p)| ≤ |T'_J(p)|`, contradicting `8 ≤ 7`.
    have hsubset_lt : ∀ S : Finset (Fin 8), ∑ i ∈ S, J'.size i < (S.card : ℝ) + 8 / 9 := by
      intro S
      have hsplit : ∑ i ∈ S, J'.size i + ∑ i ∈ Sᶜ, J'.size i = ∑ i : Fin 8, J'.size i :=
        Finset.sum_add_sum_compl S J'.size
      have hcompl_ge : (Sᶜ.card : ℝ) ≤ ∑ i ∈ Sᶜ, J'.size i := by
        calc (Sᶜ.card : ℝ) = ∑ _i ∈ Sᶜ, (1 : ℝ) := by simp
          _ ≤ ∑ i ∈ Sᶜ, J'.size i :=
              Finset.sum_le_sum fun i _ ↦ one_le_size_of_normalized hnorm' i
      have hcard_sum : (S.card : ℝ) + (Sᶜ.card : ℝ) = 8 := by
        have h := Finset.card_add_card_compl S
        rw [Fintype.card_fin] at h
        exact_mod_cast h
      linarith
    have hcard_le : ∀ p : Fin 5, (taskSet A_opt p).card ≤ (lptWithoutLast A p).card := by
      intro p
      have hlpt_ge1 : 1 ≤ (lptWithoutLast A p).card :=
        Finset.card_pos.mpr (lemma_sec31_lpt hmin' hnorm' hord' hmax' hoptA' hρ_gt1 p)
      by_contra hlt
      push Not at hlt
      have hk_ge2 : 2 ≤ (taskSet A_opt p).card := by omega
      have hk_ge2_real : (2 : ℝ) ≤ (taskSet A_opt p).card := by exact_mod_cast hk_ge2
      have hcard_step : ((lptWithoutLast A p).card : ℝ) + 1 ≤ (taskSet A_opt p).card := by
        exact_mod_cast (by omega : (lptWithoutLast A p).card + 1 ≤ (taskSet A_opt p).card)
      have hs_ge_k : ((taskSet A_opt p).card : ℝ) ≤ J'.speed p := by
        have hw_ge : ((taskSet A_opt p).card : ℝ) ≤ workload J' A_opt p := by
          rw [workload_eq_sum]
          calc ((taskSet A_opt p).card : ℝ) = ∑ _i ∈ taskSet A_opt p, (1 : ℝ) := by simp
            _ ≤ ∑ i ∈ taskSet A_opt p, J'.size i :=
                Finset.sum_le_sum fun i _ ↦ one_le_size_of_normalized hnorm' i
        exact le_trans hw_ge (workload_le_speed_of_optimal hnorm' hoptA' p)
      have hw'_lt : workloadWithoutLast J' A p + 1 < ((taskSet A_opt p).card : ℝ) + 8 / 9 := by
        rw [workloadWithoutLast_eq_sum]
        linarith [hsubset_lt (lptWithoutLast A p)]
      have hsec21 : approxRatio J' * J'.speed p ≤ workloadWithoutLast J' A p + 1 :=
        (le_div_iff₀ (J'.speed_pos p)).mp (lemma_sec21 hmin' hnorm' hord' hmax' p)
      have hmul1 : (29 : ℝ) / 20 * (taskSet A_opt p).card <
          approxRatio J' * (taskSet A_opt p).card :=
        mul_lt_mul_of_pos_right hρ_145 (by linarith)
      have hmul2 : approxRatio J' * (taskSet A_opt p).card ≤ approxRatio J' * J'.speed p :=
        mul_le_mul_of_nonneg_left hs_ge_k (by linarith)
      linarith
    have hsum_le_card : ∑ p : Fin 5, (taskSet A_opt p).card ≤
        ∑ p : Fin 5, (lptWithoutLast A p).card := Finset.sum_le_sum fun p _ ↦ hcard_le p
    rw [sum_card_taskSet A_opt, sum_card_lptWithoutLast A (by omega : 0 < 8)] at hsum_le_card
    omega

/-- The worst-case approximation ratio of LPT on `m` uniform processors, defined as the supremum
of `approxRatio I` over all instances `I` on `m` processors with positive optimal makespan. -/
noncomputable def worstCaseApproxRatio (m : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ (n : ℕ) (I : Instance m n), 0 < optMakespan I ∧ approxRatio I = r }

/-- **Theorem 3** (Main Theorem, Section 5 of `arXiv:2203.02724`):
When `m ∈ {3, 4, 5}`, the worst-case approximation ratio of LPT on `m` uniform processors is `ρ_m`
(every valid instance has approximation ratio at most `ρ_m`, and `ρ_m` is attained). -/
theorem theorem_main {m : ℕ} (hm : m = 3 ∨ m = 4 ∨ m = 5) :
    (∀ (n : ℕ) (I : Instance m n), 0 < optMakespan I → approxRatio I ≤ rho m) ∧
    (∃ (n : ℕ) (I : Instance m n), 0 < optMakespan I ∧ approxRatio I = rho m) := by
  refine ⟨?_, ?_⟩
  · intro n I hopt
    rcases hm with rfl | rfl | rfl
    · exact approxRatio_le_rho_three I hopt
    · exact approxRatio_le_rho_four I hopt
    · exact approxRatio_le_rho_five I hopt
  · have hm1 : 1 ≤ m := by rcases hm with rfl | rfl | rfl <;> omega
    exact ⟨m + 1, gisInstance m hm1, by rw [optMakespan_gisInstance hm1]; norm_num,
      approxRatio_gisInstance hm1⟩

/-- Supremum formulation of **Theorem 3** (Section 5 of `arXiv:2203.02724`):
for `m ∈ {3, 4, 5}`, `worstCaseApproxRatio m = ρ_m`. -/
theorem worstCaseApproxRatio_eq_rho {m : ℕ} (hm : m = 3 ∨ m = 4 ∨ m = 5) :
    worstCaseApproxRatio m = rho m := by
  obtain ⟨hub, n₀, I₀, hopt₀, hrat₀⟩ := theorem_main hm
  unfold worstCaseApproxRatio
  let S : Set ℝ := { r : ℝ | ∃ (n : ℕ) (I : Instance m n), 0 < optMakespan I ∧ approxRatio I = r }
  have hne : S.Nonempty := ⟨rho m, n₀, I₀, hopt₀, hrat₀⟩
  have hbdd : BddAbove S := ⟨rho m, by rintro r ⟨n, I, hopt, rfl⟩; exact hub n I hopt⟩
  apply le_antisymm
  · exact csSup_le hne fun r ⟨n, I, hopt, hr⟩ ↦ hr ▸ hub n I hopt
  · exact le_csSup hbdd ⟨n₀, I₀, hopt₀, hrat₀⟩

/-- Per-schedule formulation of **Theorem 3** (Section 5 of `arXiv:2203.02724`):
for `m ∈ {3, 4, 5}`, every valid LPT schedule `A` on any `m`-processor instance `I` satisfies
`makespan I A ≤ ρ_m * optMakespan I`. -/
theorem lpt_makespan_le_rho_mul_opt {m n : ℕ} (hm : m = 3 ∨ m = 4 ∨ m = 5)
    (I : Instance m n) (A : Fin n → Fin m) (hA : IsLPTSchedule I A) :
    makespan I A ≤ rho m * optMakespan I := by
  have hm_pos : 0 < m := by rcases hm with rfl | rfl | rfl <;> omega
  rcases eq_or_lt_of_le (optMakespan_nonneg I) with h0 | hpos
  · rw [makespan_eq_zero_of_optMakespan_eq_zero hm_pos h0.symm A, ← h0, mul_zero]
  · have hrat := (theorem_main hm).1 n I hpos
    rw [approxRatio_eq_div, div_le_iff₀ hpos] at hrat
    exact le_trans (makespan_le_lptMakespan hA) hrat

end TightBounds

section Witnesses

/-- Non-degenerate joint witness for **Theorem 3** (`m ∈ {3, 4, 5}`):
the Gonzalez–Ibarra–Sahni instance `gisInstance m` has positive optimal makespan `1`,
an explicit LPT schedule attaining `makespan = ρ_m * optMakespan`, an optimal schedule,
and strictly non-trivial approximation ratio `1 < ρ_m`. -/
theorem witness_main_attained {m : ℕ} (hm : m = 3 ∨ m = 4 ∨ m = 5) :
    ∃ (n : ℕ) (I : Instance m n) (A A_opt : Fin n → Fin m),
      0 < optMakespan I ∧ IsLPTSchedule I A ∧ IsOptimal I A_opt ∧
      1 < approxRatio I ∧ approxRatio I = rho m ∧ makespan I A = rho m * optMakespan I := by
  have hm1 : 1 ≤ m := by rcases hm with rfl | rfl | rfl <;> omega
  have hm2 : 2 ≤ m := by rcases hm with rfl | rfl | rfl <;> omega
  let I := gisInstance m hm1
  obtain ⟨A, hA⟩ := exists_lptSchedule I (by omega)
  obtain ⟨A_opt, hoptA⟩ := exists_optAssignment I (by omega)
  have hopt1 : optMakespan I = 1 := optMakespan_gisInstance hm1
  have hmA : makespan I A = rho m := makespan_gisInstance_of_isLPTSchedule hm1 hA
  refine ⟨m + 1, I, A, A_opt, by rw [hopt1]; norm_num, hA, hoptA, ?_, approxRatio_gisInstance hm1,
    by rw [hmA, hopt1, mul_one]⟩
  rw [approxRatio_gisInstance hm1]
  exact one_lt_rho hm2

/-- Non-degenerate witness that `IsMinimal` is non-vacuously inhabited on `(2, 3)`:
`gisInstance 2` is a minimal instance with `1 < approxRatio = ρ_2`. -/
theorem isMinimal_gisInstance_two : IsMinimal (gisInstance 2 (by omega)) := by
  rw [isMinimal_iff]
  refine ⟨by omega, by omega, by rw [optMakespan_gisInstance (by omega)]; norm_num, ?_⟩
  intro m' n' hm' hn' hne J hm'pos hn'pos hoptJ
  rw [approxRatio_gisInstance (by omega)]
  by_contra hge
  push Not at hge
  have hne' : ¬ (m' = 2 ∧ n' = 3) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
  rcases (by omega : m' = 1 ∨ (m' = 2 ∧ n' ≤ 2)) with rfl | ⟨rfl, hn'2⟩
  · have h1 := approxRatio_one_proc J hoptJ
    linarith [one_lt_rho (by omega : 2 ≤ 2)]
  · have hgt1 : 1 < approxRatio J := lt_of_lt_of_le (one_lt_rho (by omega : 2 ≤ 2)) hge
    obtain ⟨m'', n'', K, hm''le, hn''le, hminK, hgtK⟩ :=
      exists_minimal_of_approxRatio_gt J (by omega) hn'pos hoptJ hgt1
    have hm''pos := ((isMinimal_iff K).mp hminK).1
    have hm''2 : m'' = 2 := by
      by_contra hne2
      have hm''1 : m'' = 1 := by omega
      subst hm''1
      linarith [approxRatio_one_proc K ((isMinimal_iff K).mp hminK).2.2.1]
    subst hm''2
    obtain ⟨K', A, A_opt, hmin', hnorm', hratio', hord', hmax', hoptA', _, _⟩ :=
      exists_canonical_minimal hminK
    rw [← hratio'] at hgtK
    have hge3 := add_one_le_tasks_of_minimal hmin' hnorm' hord' hmax' hoptA' hgtK
    omega

/-- Non-degenerate witness that `IsMinimal` is non-vacuously inhabited on `(3, 4)`:
`gisInstance 3` is a minimal instance with `1 < approxRatio = ρ_3`. -/
theorem isMinimal_gisInstance_three : IsMinimal (gisInstance 3 (by omega)) := by
  rw [isMinimal_iff]
  refine ⟨by omega, by omega, by rw [optMakespan_gisInstance (by omega)]; norm_num, ?_⟩
  intro m' n' hm' hn' hne J hm'pos hn'pos hoptJ
  rw [approxRatio_gisInstance (by omega)]
  by_contra hge
  push Not at hge
  have hne' : ¬ (m' = 3 ∧ n' = 4) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
  rcases (by omega : m' = 1 ∨ m' = 2 ∨ (m' = 3 ∧ n' ≤ 3)) with rfl | rfl | ⟨rfl, hn'3⟩
  · linarith [approxRatio_one_proc J hoptJ, one_lt_rho (by omega : 2 ≤ 3)]
  · linarith [approxRatio_le_rho_two J hn'pos hoptJ,
      rho_strictMono (by omega : 1 ≤ 2) (by omega : 2 < 3)]
  · have hgt2 : rho 2 < approxRatio J :=
      lt_of_lt_of_le (rho_strictMono (by omega : 1 ≤ 2) (by omega : 2 < 3)) hge
    obtain ⟨m'', n'', K, hm''le, hn''le, hminK, hgtK⟩ :=
      exists_minimal_of_approxRatio_gt J (by omega) hn'pos hoptJ hgt2
    have hm''pos := ((isMinimal_iff K).mp hminK).1
    have hm''3 : m'' = 3 := by
      by_contra hne3
      rcases (by omega : m'' = 1 ∨ m'' = 2) with rfl | rfl
      · linarith [approxRatio_one_proc K ((isMinimal_iff K).mp hminK).2.2.1,
          one_lt_rho (by omega : 2 ≤ 2)]
      · linarith [approxRatio_le_rho_two K ((isMinimal_iff K).mp hminK).2.1
          ((isMinimal_iff K).mp hminK).2.2.1]
    subst hm''3
    obtain ⟨K', A, A_opt, hmin', hnorm', hratio', hord', hmax', hoptA', _, _⟩ :=
      exists_canonical_minimal hminK
    rw [← hratio'] at hgtK
    have hρ1 : 1 < approxRatio K' := lt_trans (one_lt_rho (by omega : 2 ≤ 2)) hgtK
    have hge4 := add_one_le_tasks_of_minimal hmin' hnorm' hord' hmax' hoptA' hρ1
    omega

end Witnesses

end Papers.arxiv_2203_02724
