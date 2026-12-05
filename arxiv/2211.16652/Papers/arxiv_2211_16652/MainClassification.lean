module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annalisa Iuorio, Gaspard Jankowiak, Peter
   Szmolyan, Marie-Therese Wolfram, "Canards in a bottleneck", arXiv:2211.16652,
   https://arxiv.org/abs/2211.16652v1, DOI: https://doi.org/10.1016/j.physd.2023.133768. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16652.CanardPersistence

/-!
# Main Classification Theorem (`Theorem 1`), Corner Counterexample, and Non-Vacuity

Combines the singular orbit classification (`Proposition 1`), the outer
sharp `\Theta(\varepsilon \log(1/\varepsilon))` bounds (`case1_lower_branch_persistence`,
`case3_upper_branch_persistence`), and the interior canard `O(\varepsilon^{1/2})` persistence
(`case2_canard_persistence`) into the unified `Theorem 1` of Annalisa Iuorio,
Gaspard Jankowiak, Peter Szmolyan, and Marie-Therese Wolfram, *Canards in a bottleneck*
(`arXiv:2211.16652v1`), establishes the impossibility of an `O(\varepsilon)` (`\mu = 1`) bound in
the four outer regions (`thm_k_mu_one_corner_counterexample`), and proves joint non-vacuity across
all eight parameter regions `\mathcal{G}_1, \dots, \mathcal{G}_8` on `unitEndBottleneck (3/4)`.

## Main declarations

- `Papers.arxiv_2211_16652.thm_k_stationary_profiles_persistence`
- `Papers.arxiv_2211_16652.thm_k_mu_one_corner_counterexample`
- `Papers.arxiv_2211_16652.thm_k_nonvacuous_unitEndBottleneck`

## Source correspondence

- `main.tex` (`arXiv:2211.16652v1`), Section 2.

## Formalization notes

- In `arXiv:2211.16652v1`, `\label{thm:k}` asserts Hausdorff distance `O(\varepsilon^\mu)` with
  `\mu = 1` (`O(\varepsilon)`) in the four outer regions `\mathcal{G}_1, \mathcal{G}_2,
  \mathcal{G}_7, \mathcal{G}_8` and `\mu = 1/2` (`O(\varepsilon^{1/2})`) in the four canard
  regions `\mathcal{G}_3, \mathcal{G}_4, \mathcal{G}_5, \mathcal{G}_6`. While `\mu = 1/2` holds
  across all eight regions (`thm_k_stationary_profiles_persistence`), exponential relaxation across
  a nontrivial fast–slow corner forces
  `\mathrm{dist}_H(\Gamma^i_\varepsilon, \Gamma^i) = \Theta(\varepsilon \log(1/\varepsilon))`
  in `\mathcal{G}_1, \mathcal{G}_2, \mathcal{G}_7, \mathcal{G}_8`
  (`thm_k_mu_one_corner_counterexample`).
-/

public section

open Filter Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2211_16652

private lemma singularSlowProfile_continuousOn {k : ℝ → ℝ} {xStar α β : ℝ}
    (hk : IsBottleneck k xStar) :
    ContinuousOn (singularSlowProfile k xStar α β) (Icc 0 1) := by
  have hk_cont : ContinuousOn k (Icc 0 1) := hk.contDiffOn.continuousOn
  have hrad : ContinuousOn
      (fun ξ ↦ Real.sqrt (1 - 4 * (singularFlux k xStar α β / k ξ))) (Icc 0 1) :=
    Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub (continuousOn_const.mul
        (continuousOn_const.div hk_cont fun x hx ↦ (hk.pos hx).ne')))
  by_cases h1 : α < canardEntryRho k xStar ∧ alphaExitMap k xStar α < β
  · exact (((continuousOn_const (c := (1 : ℝ))).sub hrad).div_const 2).congr fun ξ _ ↦ by
      rw [singularSlowProfile_def, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        lowerCritRoot_def]; rfl
  · by_cases h2 : β < 1 - canardExitRho k xStar
    · exact (((continuousOn_const (c := (1 : ℝ))).add hrad).div_const 2).congr fun ξ _ ↦ by
        rw [singularSlowProfile_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), upperCritRoot_def]; rfl
    · exact (canardOrbit_continuousOn hk).congr fun ξ _ ↦ by
        rw [singularSlowProfile_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]

private lemma nonempty_isBounded_bvp_and_singular_traces {k : ℝ → ℝ} {xStar α β ε : ℝ}
    (hk : IsBottleneck k xStar) (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) :
    { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 1,
        p = (riccatiBVPFlux k α β ε / k x, x, riccatiBVPSol k α β ε x) }.Nonempty ∧
      (singularOrbitTrace k (singularFlux k xStar α β)
        (singularEntryRho k xStar α β) (singularExitRho k xStar α β)
        (singularSlowProfile k xStar α β)).Nonempty ∧
      Bornology.IsBounded
        { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 1,
          p = (riccatiBVPFlux k α β ε / k x, x, riccatiBVPSol k α β ε x) } ∧
      Bornology.IsBounded
        (singularOrbitTrace k (singularFlux k xStar α β)
          (singularEntryRho k xStar α β) (singularExitRho k xStar α β)
          (singularSlowProfile k xStar α β)) := by
  have hk_cont : ContinuousOn k (Icc 0 1) := hk.contDiffOn.continuousOn
  have hbvp := isRiccatiBVPSol_riccatiBVPSol hk_cont (fun _ hx ↦ hk.pos hx) hα hβ hε
  refine ⟨⟨_, ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩⟩, ?_, ?_, ?_⟩
  · rw [singularOrbitTrace_def]
    exact ⟨_, Or.inl (Or.inr ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩)⟩
  · have heq : { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 1,
        p = (riccatiBVPFlux k α β ε / k x, x, riccatiBVPSol k α β ε x) } =
        (fun x ↦ (riccatiBVPFlux k α β ε / k x, x, riccatiBVPSol k α β ε x)) '' Icc 0 1 := by
      ext p; simp [eq_comm]
    rw [heq]
    exact (isCompact_Icc.image_of_continuousOn
      ((continuousOn_const.div hk_cont (fun x hx ↦ (hk.pos hx).ne')).prodMk
        (continuousOn_id.prodMk hbvp.contDiffOn.continuousOn))).isBounded
  · rw [singularOrbitTrace_def]
    have h1 : IsCompact { p : ℝ × ℝ × ℝ | ∃ s ∈ uIcc (singularEntryRho k xStar α β)
        (singularSlowProfile k xStar α β 0), p = (singularFlux k xStar α β / k 0, 0, s) } := by
      have heq : { p : ℝ × ℝ × ℝ | ∃ s ∈ uIcc (singularEntryRho k xStar α β)
          (singularSlowProfile k xStar α β 0), p = (singularFlux k xStar α β / k 0, 0, s) } =
          (fun s ↦ (singularFlux k xStar α β / k 0, 0, s)) ''
            uIcc (singularEntryRho k xStar α β) (singularSlowProfile k xStar α β 0) := by
        ext p; simp [eq_comm]
      rw [heq]
      exact isCompact_uIcc.image (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have h2 : IsCompact { p : ℝ × ℝ × ℝ | ∃ ξ ∈ Icc 0 1,
        p = (singularFlux k xStar α β / k ξ, ξ, singularSlowProfile k xStar α β ξ) } := by
      have heq : { p : ℝ × ℝ × ℝ | ∃ ξ ∈ Icc 0 1,
          p = (singularFlux k xStar α β / k ξ, ξ, singularSlowProfile k xStar α β ξ) } =
          (fun ξ ↦ (singularFlux k xStar α β / k ξ, ξ, singularSlowProfile k xStar α β ξ)) ''
            Icc 0 1 := by
        ext p; simp [eq_comm]
      rw [heq]
      exact isCompact_Icc.image_of_continuousOn
        ((continuousOn_const.div hk_cont (fun x hx ↦ (hk.pos hx).ne')).prodMk
          (continuousOn_id.prodMk (singularSlowProfile_continuousOn hk)))
    have h3 : IsCompact { p : ℝ × ℝ × ℝ | ∃ t ∈ uIcc (singularSlowProfile k xStar α β 1)
        (singularExitRho k xStar α β), p = (singularFlux k xStar α β / k 1, 1, t) } := by
      have heq : { p : ℝ × ℝ × ℝ | ∃ t ∈ uIcc (singularSlowProfile k xStar α β 1)
          (singularExitRho k xStar α β), p = (singularFlux k xStar α β / k 1, 1, t) } =
          (fun t ↦ (singularFlux k xStar α β / k 1, 1, t)) ''
            uIcc (singularSlowProfile k xStar α β 1) (singularExitRho k xStar α β) := by
        ext p; simp [eq_comm]
      rw [heq]
      exact isCompact_uIcc.image (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact ((h1.union h2).union h3).isBounded

/-- **`Theorem 1` — Persistence of stationary profiles across
`\mathcal{G}_1, \dots, \mathcal{G}_8`**: for every bottleneck `k` at `x^\ast \in (0, 1)`, every
orbit type `i \in \{0, \dots, 7\}` (types 1–8), and every `(\alpha, \beta) \in \mathcal{G}_{i+1}`,
there exist `C > 0` and `\varepsilon_0 \in (0, 1)` such that for every
`\varepsilon \in (0, \varepsilon_0)` the unique stationary Fokker–Planck BVP solution
`\rho_\varepsilon` (`IsStationarySolution`, with constant flux
`J_\varepsilon = \mathrm{riccatiBVPFlux}`) satisfies:
1. `|J_\varepsilon - J_0(\alpha, \beta)| \le C \varepsilon`;
2. `\mathrm{dist}_H(\Gamma_\varepsilon, \Gamma_{\mathrm{sing}}) \le C \varepsilon^{1/2}` (and
   `\mathrm{dist}_H(\iota(\Gamma_\varepsilon), \iota(\Gamma_{\mathrm{sing}})) \le \sqrt{3}\,C
   \varepsilon^{1/2}` in `EuclideanSpace ℝ (Fin 3)`);
3. in the four outer regions `\mathcal{G}_1, \mathcal{G}_2, \mathcal{G}_7, \mathcal{G}_8`
   (`i \in \{0, 1, 6, 7\}`), the sharper two-sided corner-layer bound
   `c \varepsilon \log(1/\varepsilon) \le \mathrm{dist}_H(\Gamma_\varepsilon,
   \Gamma_{\mathrm{sing}})` and `\mathrm{dist}_H(\Gamma_\varepsilon, \Gamma_{\mathrm{sing}})
   \le C \varepsilon \log(1/\varepsilon)` hold for some `c > 0` (clarifying the `\mu = 1`
   exponent stated for outer regions in `arXiv:2211.16652v1`). -/
theorem thm_k_stationary_profiles_persistence {k : ℝ → ℝ} {xStar α β : ℝ}
    (hk : IsBottleneck k xStar) (i : Fin 8) (hp : (α, β) ∈ paramRegion k xStar i) :
    IsSingularOrbitOfType k xStar α β i
      (singularFlux k xStar α β) (singularEntryRho k xStar α β)
      (singularExitRho k xStar α β) (singularSlowProfile k xStar α β) ∧
    ∃ c > 0, ∃ C > 0, ∃ ε₀ ∈ Ioo 0 1, ∀ {ε : ℝ}, ε ∈ Ioo 0 ε₀ →
      let Γ_ε : Set (ℝ × ℝ × ℝ) :=
        { p | ∃ x ∈ Icc 0 1, p = (riccatiBVPFlux k α β ε / k x, x, riccatiBVPSol k α β ε x) }
      let Γ_sing : Set (ℝ × ℝ × ℝ) :=
        singularOrbitTrace k (singularFlux k xStar α β)
          (singularEntryRho k xStar α β) (singularExitRho k xStar α β)
          (singularSlowProfile k xStar α β)
      IsStationarySolution k α β ε (riccatiBVPSol k α β ε) ∧
        (∀ ρ', IsStationarySolution k α β ε ρ' →
          EqOn ρ' (riccatiBVPSol k α β ε) (Icc 0 1)) ∧
        IsRiccatiBVPSol k α β ε (riccatiBVPFlux k α β ε) (riccatiBVPSol k α β ε) ∧
        (∀ J' ρ', IsRiccatiBVPSol k α β ε J' ρ' →
          J' = riccatiBVPFlux k α β ε ∧ EqOn ρ' (riccatiBVPSol k α β ε) (Icc 0 1)) ∧
        |riccatiBVPFlux k α β ε - singularFlux k xStar α β| ≤ C * ε ∧
        Metric.hausdorffDist Γ_ε Γ_sing ≤ C * Real.sqrt ε ∧
        Metric.hausdorffDist (toEuclideanPhase '' Γ_ε) (toEuclideanPhase '' Γ_sing) ≤
          Real.sqrt 3 * C * Real.sqrt ε ∧
        (i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7 →
          c * ε * Real.log (1 / ε) ≤ Metric.hausdorffDist Γ_ε Γ_sing ∧
            Metric.hausdorffDist Γ_ε Γ_sing ≤ C * ε * Real.log (1 / ε)) := by
  refine ⟨(prop_singsol_exists_unique hk i hp).1, ?_⟩
  have hk_cont : ContinuousOn k (Icc 0 1) := hk.contDiffOn.continuousOn
  have hp_sq := paramRegion_subset_unitSquare hk i hp
  have hα_pos : 0 < α := hp_sq.1.1
  have hβ_pos : 0 < β := hp_sq.2.1
  have hstat_iff : ∀ {ε : ℝ} (_ : 0 < ε),
      IsStationarySolution k α β ε (riccatiBVPSol k α β ε) ∧
        (∀ ρ', IsStationarySolution k α β ε ρ' →
          EqOn ρ' (riccatiBVPSol k α β ε) (Icc 0 1)) ∧
        IsRiccatiBVPSol k α β ε (riccatiBVPFlux k α β ε) (riccatiBVPSol k α β ε) ∧
        (∀ J' ρ', IsRiccatiBVPSol k α β ε J' ρ' →
          J' = riccatiBVPFlux k α β ε ∧ EqOn ρ' (riccatiBVPSol k α β ε) (Icc 0 1)) := by
    intro ε hε_pos
    have hbvp := isRiccatiBVPSol_riccatiBVPSol hk_cont (fun _ hx ↦ hk.pos hx) hα_pos hβ_pos hε_pos
    have hstat : IsStationarySolution k α β ε (riccatiBVPSol k α β ε) :=
      (isStationarySolution_iff_const_flux hk.contDiffOn (fun _ hx ↦ hk.pos hx) hε_pos).mpr
        ⟨hbvp.contDiffOn, riccatiBVPFlux k α β ε, fun _ hx ↦ hbvp.ode_eq hx,
          hbvp.left_bc, hbvp.right_bc⟩
    have hstat_uniq : ∀ ρ', IsStationarySolution k α β ε ρ' →
        EqOn ρ' (riccatiBVPSol k α β ε) (Icc 0 1) := by
      intro ρ' hρ'
      obtain ⟨hcd', J', hode', hbc0', hbc1'⟩ :=
        (isStationarySolution_iff_const_flux hk.contDiffOn (fun _ hx ↦ hk.pos hx) hε_pos).mp hρ'
      exact (eq_riccatiBVPFlux_and_eqOn_riccatiBVPSol hk_cont (fun _ hx ↦ hk.pos hx)
        hα_pos hβ_pos hε_pos ⟨hcd', hode', hbc0', hbc1'⟩).2
    have hbvp_uniq : ∀ J' ρ', IsRiccatiBVPSol k α β ε J' ρ' →
        J' = riccatiBVPFlux k α β ε ∧ EqOn ρ' (riccatiBVPSol k α β ε) (Icc 0 1) :=
      fun _ _ hsol ↦ eq_riccatiBVPFlux_and_eqOn_riccatiBVPSol hk_cont (fun _ hx ↦ hk.pos hx)
        hα_pos hβ_pos hε_pos hsol
    exact ⟨hstat, hstat_uniq, hbvp, hbvp_uniq⟩
  have houter_case : (α, β) ∈ regionG1 k xStar ∪ regionG2 k xStar ∨
      (α, β) ∈ regionG3 k xStar ∪ regionG4 k xStar ∪ regionG5 k xStar ∪ regionG6 k xStar ∨
      (α, β) ∈ regionG7 k xStar ∪ regionG8 k xStar := by
    fin_cases i
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr hp)
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl hp))))
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hp))))
    · exact Or.inr (Or.inl (Or.inl (Or.inr hp)))
    · exact Or.inr (Or.inl (Or.inr hp))
    · exact Or.inr (Or.inr (Or.inl hp))
    · exact Or.inr (Or.inr (Or.inr hp))
  rcases houter_case with hp12 | hp3456 | hp78
  · obtain ⟨C_J, hCJ_pos, ε_J, hεJ_pos, hJ_bd⟩ := case1_flux_bound hk hp12
    obtain ⟨c, hc_pos, C_H, hCH_pos, ε_H, hεH_mem, hH_bd⟩ := case1_lower_branch_persistence hk hp12
    let C : ℝ := max C_J (2 * C_H)
    let ε₀ : ℝ := min ε_J ε_H
    refine ⟨c, hc_pos, C, lt_of_lt_of_le hCJ_pos (le_max_left _ _), ε₀,
      ⟨lt_min hεJ_pos hεH_mem.1, (min_le_right _ _).trans_lt hεH_mem.2⟩, fun {ε} hε ↦ ?_⟩
    obtain ⟨hstat, hstat_uniq, hbvp, hbvp_uniq⟩ := hstat_iff hε.1
    obtain ⟨hΓε_ne, hΓsing_ne, hΓε_bdd, hΓsing_bdd⟩ :=
      nonempty_isBounded_bvp_and_singular_traces hk hα_pos hβ_pos hε.1
    have hJ : |riccatiBVPFlux k α β ε - singularFlux k xStar α β| ≤ C * ε :=
      (hJ_bd (ε := ε) ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le)
    obtain ⟨hlo, hup_log, hup_sqrt⟩ :=
      hH_bd (ε := ε) ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
    have hC_ge_2CH : 2 * C_H ≤ C := le_max_right _ _
    have hCH_le_C : C_H ≤ C := by linarith only [hCH_pos, hC_ge_2CH]
    have hsqrt : Metric.hausdorffDist _ _ ≤ C * Real.sqrt ε :=
      hup_sqrt.trans (mul_le_mul_of_nonneg_right hC_ge_2CH (Real.sqrt_nonneg ε))
    have heuc : Metric.hausdorffDist (toEuclideanPhase '' _) (toEuclideanPhase '' _) ≤
        Real.sqrt 3 * C * Real.sqrt ε :=
      (hausdorffDist_toEuclideanPhase_le hΓε_ne hΓsing_ne hΓε_bdd hΓsing_bdd).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg 3))
    refine ⟨hstat, hstat_uniq, hbvp, hbvp_uniq, hJ, hsqrt, heuc,
      fun _ ↦ ⟨hlo, hup_log.trans ?_⟩⟩
    have hlog_pos : 0 < Real.log (1 / ε) :=
      Real.log_pos (one_lt_one_div hε.1 (hε.2.trans ((min_le_right _ _).trans_lt hεH_mem.2)))
    calc C_H * ε * Real.log (1 / ε)
      _ = C_H * (ε * Real.log (1 / ε)) := by ring
      _ ≤ C * (ε * Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_right hCH_le_C (mul_pos hε.1 hlog_pos).le
      _ = C * ε * Real.log (1 / ε) := by ring
  · have hnot_outer : ¬ (i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7) := by
      intro hmem
      have hdisj : ∀ {i j : Fin 8}, i ≠ j →
          Disjoint (paramRegion k xStar i) (paramRegion k xStar j) :=
        fun hij ↦ paramRegion_pairwise_disjoint hk hij
      rcases hp3456 with ((h3 | h4) | h5) | h6
      · rw [← paramRegion_two k xStar] at h3
        rcases hmem with rfl | rfl | rfl | rfl <;>
          exact Set.disjoint_left.mp (hdisj (by decide)) hp h3
      · rw [← paramRegion_three k xStar] at h4
        rcases hmem with rfl | rfl | rfl | rfl <;>
          exact Set.disjoint_left.mp (hdisj (by decide)) hp h4
      · rw [← paramRegion_four k xStar] at h5
        rcases hmem with rfl | rfl | rfl | rfl <;>
          exact Set.disjoint_left.mp (hdisj (by decide)) hp h5
      · rw [← paramRegion_five k xStar] at h6
        rcases hmem with rfl | rfl | rfl | rfl <;>
          exact Set.disjoint_left.mp (hdisj (by decide)) hp h6
    obtain ⟨C_J, hCJ_pos, ε_J, hεJ_pos, hJ_bd⟩ := case2_flux_bound hk hp3456
    obtain ⟨C_H, hCH_pos, ε_H, hεH_mem, hH_bd⟩ := case2_canard_persistence hk hp3456
    let C : ℝ := max C_J C_H
    let ε₀ : ℝ := min ε_J ε_H
    refine ⟨1, zero_lt_one, C, lt_of_lt_of_le hCJ_pos (le_max_left _ _), ε₀,
      ⟨lt_min hεJ_pos hεH_mem.1, (min_le_right _ _).trans_lt hεH_mem.2⟩, fun {ε} hε ↦ ?_⟩
    obtain ⟨hstat, hstat_uniq, hbvp, hbvp_uniq⟩ := hstat_iff hε.1
    obtain ⟨hΓε_ne, hΓsing_ne, hΓε_bdd, hΓsing_bdd⟩ :=
      nonempty_isBounded_bvp_and_singular_traces hk hα_pos hβ_pos hε.1
    have hJ : |riccatiBVPFlux k α β ε - singularFlux k xStar α β| ≤ C * ε :=
      (hJ_bd (ε := ε) ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le)
    have hsqrt : Metric.hausdorffDist _ _ ≤ C * Real.sqrt ε :=
      (hH_bd (ε := ε) ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg ε))
    have heuc : Metric.hausdorffDist (toEuclideanPhase '' _) (toEuclideanPhase '' _) ≤
        Real.sqrt 3 * C * Real.sqrt ε :=
      (hausdorffDist_toEuclideanPhase_le hΓε_ne hΓsing_ne hΓε_bdd hΓsing_bdd).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg 3))
    exact ⟨hstat, hstat_uniq, hbvp, hbvp_uniq, hJ, hsqrt, heuc, fun h ↦ absurd h hnot_outer⟩
  · obtain ⟨C_J, hCJ_pos, ε_J, hεJ_pos, hJ_bd⟩ := case3_flux_bound hk hp78
    obtain ⟨c, hc_pos, C_H, hCH_pos, ε_H, hεH_mem, hH_bd⟩ := case3_upper_branch_persistence hk hp78
    let C : ℝ := max C_J (2 * C_H)
    let ε₀ : ℝ := min ε_J ε_H
    refine ⟨c, hc_pos, C, lt_of_lt_of_le hCJ_pos (le_max_left _ _), ε₀,
      ⟨lt_min hεJ_pos hεH_mem.1, (min_le_right _ _).trans_lt hεH_mem.2⟩, fun {ε} hε ↦ ?_⟩
    obtain ⟨hstat, hstat_uniq, hbvp, hbvp_uniq⟩ := hstat_iff hε.1
    obtain ⟨hΓε_ne, hΓsing_ne, hΓε_bdd, hΓsing_bdd⟩ :=
      nonempty_isBounded_bvp_and_singular_traces hk hα_pos hβ_pos hε.1
    have hJ : |riccatiBVPFlux k α β ε - singularFlux k xStar α β| ≤ C * ε :=
      (hJ_bd (ε := ε) ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le)
    obtain ⟨hlo, hup_log, hup_sqrt⟩ :=
      hH_bd (ε := ε) ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
    have hC_ge_2CH : 2 * C_H ≤ C := le_max_right _ _
    have hCH_le_C : C_H ≤ C := by linarith only [hCH_pos, hC_ge_2CH]
    have hsqrt : Metric.hausdorffDist _ _ ≤ C * Real.sqrt ε :=
      hup_sqrt.trans (mul_le_mul_of_nonneg_right hC_ge_2CH (Real.sqrt_nonneg ε))
    have heuc : Metric.hausdorffDist (toEuclideanPhase '' _) (toEuclideanPhase '' _) ≤
        Real.sqrt 3 * C * Real.sqrt ε :=
      (hausdorffDist_toEuclideanPhase_le hΓε_ne hΓsing_ne hΓε_bdd hΓsing_bdd).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg 3))
    refine ⟨hstat, hstat_uniq, hbvp, hbvp_uniq, hJ, hsqrt, heuc,
      fun _ ↦ ⟨hlo, hup_log.trans ?_⟩⟩
    have hlog_pos : 0 < Real.log (1 / ε) :=
      Real.log_pos (one_lt_one_div hε.1 (hε.2.trans ((min_le_right _ _).trans_lt hεH_mem.2)))
    calc C_H * ε * Real.log (1 / ε)
      _ = C_H * (ε * Real.log (1 / ε)) := by ring
      _ ≤ C * (ε * Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_right hCH_le_C (mul_pos hε.1 hlog_pos).le
      _ = C * ε * Real.log (1 / ε) := by ring

/-- **Counterexample to the `O(\varepsilon)` (`\mu = 1`) outer-region exponent in `Theorem 1`**:
for any bottleneck `k` and any `(\alpha, \beta)` in any of the four outer
regions `\mathcal{G}_1, \mathcal{G}_2, \mathcal{G}_7, \mathcal{G}_8`, there do not exist
`C > 0` and `\varepsilon_1 > 0` such that
`\mathrm{dist}_H(\Gamma_\varepsilon, \Gamma_{\mathrm{sing}}) \le C \varepsilon` for all
`\varepsilon \in (0, \varepsilon_1)`. -/
theorem thm_k_mu_one_corner_counterexample {k : ℝ → ℝ} {xStar α β : ℝ}
    (hk : IsBottleneck k xStar)
    (hp : (α, β) ∈ regionG1 k xStar ∪ regionG2 k xStar ∪ regionG7 k xStar ∪ regionG8 k xStar) :
    ¬ ∃ C > 0, ∃ ε₁ > 0, ∀ {ε : ℝ}, ε ∈ Ioo 0 ε₁ →
      let Γ_ε : Set (ℝ × ℝ × ℝ) :=
        { p | ∃ x ∈ Icc 0 1, p = (riccatiBVPFlux k α β ε / k x, x, riccatiBVPSol k α β ε x) }
      let Γ_sing : Set (ℝ × ℝ × ℝ) :=
        singularOrbitTrace k (singularFlux k xStar α β)
          (singularEntryRho k xStar α β) (singularExitRho k xStar α β)
          (singularSlowProfile k xStar α β)
      Metric.hausdorffDist Γ_ε Γ_sing ≤ C * ε := by
  have hlow : ∃ c > 0, ∃ ε₀ ∈ Ioo 0 1, ∀ {ε : ℝ}, ε ∈ Ioo 0 ε₀ →
      c * ε * Real.log (1 / ε) ≤ Metric.hausdorffDist
        { p : ℝ × ℝ × ℝ | ∃ x ∈ Icc 0 1,
          p = (riccatiBVPFlux k α β ε / k x, x, riccatiBVPSol k α β ε x) }
        (singularOrbitTrace k (singularFlux k xStar α β)
          (singularEntryRho k xStar α β) (singularExitRho k xStar α β)
          (singularSlowProfile k xStar α β)) := by
    rcases hp with ((h1 | h2) | h7) | h8
    · obtain ⟨c, hc, _, _, ε₀, hε₀, hb⟩ := case1_lower_branch_persistence hk (Or.inl h1)
      exact ⟨c, hc, ε₀, hε₀, fun hε ↦ (hb hε).1⟩
    · obtain ⟨c, hc, _, _, ε₀, hε₀, hb⟩ := case1_lower_branch_persistence hk (Or.inr h2)
      exact ⟨c, hc, ε₀, hε₀, fun hε ↦ (hb hε).1⟩
    · obtain ⟨c, hc, _, _, ε₀, hε₀, hb⟩ := case3_upper_branch_persistence hk (Or.inl h7)
      exact ⟨c, hc, ε₀, hε₀, fun hε ↦ (hb hε).1⟩
    · obtain ⟨c, hc, _, _, ε₀, hε₀, hb⟩ := case3_upper_branch_persistence hk (Or.inr h8)
      exact ⟨c, hc, ε₀, hε₀, fun hε ↦ (hb hε).1⟩
  obtain ⟨c, hc_pos, ε₀, hε₀_mem, hlower⟩ := hlow
  rintro ⟨C, hC_pos, ε₁, hε₁_pos, hupper⟩
  set ε : ℝ := min (min ε₀ ε₁ / 2) (Real.exp (-((C + 1) / c)))
  have hε_pos : 0 < ε := lt_min (div_pos (lt_min hε₀_mem.1 hε₁_pos) two_pos) (Real.exp_pos _)
  have hε_lt_ε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith [min_le_left ε₀ ε₁, hε₀_mem.1])
  have hε_lt_ε₁ : ε < ε₁ := (min_le_left _ _).trans_lt (by linarith [min_le_right ε₀ ε₁, hε₁_pos])
  have h_lo := hlower ⟨hε_pos, hε_lt_ε₀⟩
  have h_up := hupper ⟨hε_pos, hε_lt_ε₁⟩
  have hε_le_exp : ε ≤ Real.exp (-((C + 1) / c)) := min_le_right _ _
  have hlog_ge : (C + 1) / c ≤ Real.log (1 / ε) := by
    rw [one_div, Real.log_inv, le_neg]
    calc Real.log ε ≤ Real.log (Real.exp (-((C + 1) / c))) := Real.log_le_log hε_pos hε_le_exp
      _ = -((C + 1) / c) := Real.log_exp _
  have hc_log : C < c * Real.log (1 / ε) := by
    have h1 : C + 1 ≤ c * Real.log (1 / ε) := by
      calc C + 1 = c * ((C + 1) / c) := by field_simp [hc_pos.ne']
        _ ≤ c * Real.log (1 / ε) := mul_le_mul_of_nonneg_left hlog_ge hc_pos.le
    linarith
  have hmul_lt : C * ε < c * ε * Real.log (1 / ε) := by
    calc C * ε < (c * Real.log (1 / ε)) * ε := mul_lt_mul_of_pos_right hc_log hε_pos
      _ = c * ε * Real.log (1 / ε) := by ring
  linarith

/-- **Joint non-vacuity of `Theorem 1` across all eight parameter regions `\mathcal{G}_1, \dots,
\mathcal{G}_8`**: on the explicit quadratic bottleneck `unitEndBottleneck (3/4)` (`x^\ast = 1/2`),
every parameter region `\mathcal{G}_{i+1}` (`i \in \{0, \dots, 7\}`) is nonempty and satisfies all
hypotheses of `thm_k_stationary_profiles_persistence`. -/
theorem thm_k_nonvacuous_unitEndBottleneck :
    IsBottleneck (unitEndBottleneck (3 / 4)) (1 / 2) ∧
      ∀ i : Fin 8, ∃ α β : ℝ, (α, β) ∈ paramRegion (unitEndBottleneck (3 / 4)) (1 / 2) i := by
  have hk : IsBottleneck (unitEndBottleneck (3 / 4)) (1 / 2) :=
    isBottleneck_unitEndBottleneck (by norm_num) (by norm_num)
  refine ⟨hk, fun i ↦ ?_⟩
  have hk0 : unitEndBottleneck (3 / 4) 0 = 1 := unitEndBottleneck_zero (3 / 4)
  have hk1 : unitEndBottleneck (3 / 4) 1 = 1 := unitEndBottleneck_one (3 / 4)
  have hkh : unitEndBottleneck (3 / 4) (1 / 2) = 3 / 4 := unitEndBottleneck_half (3 / 4)
  have hsq1 : Real.sqrt (1 - 3 / 4 / 1) = 1 / 2 := by
    rw [show 1 - 3 / 4 / 1 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrc0 : canardEntryRho (unitEndBottleneck (3 / 4)) (1 / 2) = 1 / 4 := by
    rw [canardEntryRho_def, canardLowerBranch_def, hkh, hk0, hsq1]; norm_num
  have hrc1 : canardExitRho (unitEndBottleneck (3 / 4)) (1 / 2) = 3 / 4 := by
    rw [canardExitRho_def, canardUpperBranch_def, hkh, hk1, hsq1]; norm_num
  have hsq2 : Real.sqrt (1 - 4 * (1 / 8 * (1 - 1 / 8) * (1 / 1))) = 3 / 4 := by
    rw [show 1 - 4 * (1 / 8 * (1 - 1 / 8) * (1 / 1)) = (3 / 4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have ha : alphaExitMap (unitEndBottleneck (3 / 4)) (1 / 2) (1 / 8) = 1 / 8 := by
    rw [alphaExitMap_def, hrc0, ite_eq_left_iff.mpr (by norm_num), hk0, hk1,
      lowerCritRoot_def, hsq2]
    norm_num
  have hb : betaEntryMap (unitEndBottleneck (3 / 4)) (1 / 2) (1 / 8) = 7 / 8 := by
    rw [betaEntryMap_def, hrc1, ite_eq_left_iff.mpr (by norm_num), hk0, hk1,
      upperCritRoot_def, hsq2]
    norm_num
  fin_cases i
  · refine ⟨1 / 8, 1 / 2, ?_⟩
    change _ ∈ paramRegion _ _ 0; rw [paramRegion_zero, mem_regionG1_iff, hrc0, ha]; norm_num
  · refine ⟨1 / 8, 15 / 16, ?_⟩
    change _ ∈ paramRegion _ _ 1; rw [paramRegion_one, mem_regionG2_iff, hrc0, ha]; norm_num
  · refine ⟨1 / 2, 1 / 2, ?_⟩
    change _ ∈ paramRegion _ _ 2; rw [paramRegion_two, mem_regionG3_iff, hrc0, hrc1]; norm_num
  · refine ⟨1 / 2, 7 / 8, ?_⟩
    change _ ∈ paramRegion _ _ 3; rw [paramRegion_three, mem_regionG4_iff, hrc0, hrc1]; norm_num
  · refine ⟨7 / 8, 1 / 2, ?_⟩
    change _ ∈ paramRegion _ _ 4; rw [paramRegion_four, mem_regionG5_iff, hrc0, hrc1]; norm_num
  · refine ⟨7 / 8, 7 / 8, ?_⟩
    change _ ∈ paramRegion _ _ 5; rw [paramRegion_five, mem_regionG6_iff, hrc0, hrc1]; norm_num
  · refine ⟨1 / 2, 1 / 8, ?_⟩
    change _ ∈ paramRegion _ _ 6; rw [paramRegion_six, mem_regionG7_iff, hrc1, hb]; norm_num
  · refine ⟨15 / 16, 1 / 8, ?_⟩
    change _ ∈ paramRegion _ _ 7; rw [paramRegion_seven, mem_regionG8_iff, hrc1, hb]; norm_num

end Papers.arxiv_2211_16652
