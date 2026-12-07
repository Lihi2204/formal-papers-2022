module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hichem Hajaiej, Linjie Song, "Comment on the
   Uniqueness of the Ground State Solutions of a Fractional NLS with a Harmonic Potential",
   arXiv:2209.05389v1, https://arxiv.org/abs/2209.05389v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05389.GroundStateBranch

/-!
# Normalized Solutions: 1D Crossing Calculus, Sard's Lemma, and Theorem 2.3

This module completes the formalization of Section 2, Theorem 2.3 of Hajaiej and Song
(`arXiv:2209.05389v1`) on top of `Papers.arxiv_2209_05389.GroundStateBranch`:
1. 1D global maximizer attainment on $(-\infty, \lambda_1)$ (`exists_global_maximizer_on_Iio`),
   leftmost and rightmost level-set crossings with signed derivatives
   (`exists_leftmost_crossing_deriv_nonneg`, `exists_rightmost_crossing_deriv_nonpos`), and the 1D
   Sard lemma (`volume_critical_values_eq_zero`).
2. **Theorem 2.3** (`normalized_solutions_classification` for general $0 < s \le 1$ under explicit
   fractional continuation and local Cauchy hypotheses, and
   `normalized_solutions_classification_one` unconditionally at the local Schrödinger order
   $s = 1$): positivity of
   $c_0 = \sup_{\lambda < \lambda_{1,s}} \int_{\mathbb{R}^N} u_\lambda^2 \, dx > 0$, multiplicity
   and almost-everywhere orbital instability/stability for $0 < c < c_0$, attainment at $c = c_0$,
   and non-existence of any ground state with mass $c > c_0$.
3. Unconditional intended-domain non-vacuity witnesses at $(N, s, q) = (1, 1/2, 5)$ and
   $(N, s, q) = (1, 1, 7)$.

## Main declarations

* `exists_global_maximizer_on_Iio`, `exists_leftmost_crossing_deriv_nonneg`,
  `exists_rightmost_crossing_deriv_nonpos`, `volume_critical_values_eq_zero`.
* `normalized_solutions_of_branch_properties`, `normalized_solutions_classification`,
  `normalized_solutions_classification_one`.
* `nonvacuity_witness_exponents_and_energy`, `nonvacuity_witness_groundStateBranch_and_nls`.

See `README.md` (`## Formalization Notes`) for citation and
preprint-dependency notes on Section 1 and Section 2 (`main.tex:45, 63, 100, 128, 135`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TemperedDistribution TopologicalSpace Topology
open scoped ComplexInnerProductSpace ENNReal InnerProductSpace Real SchwartzMap Topology

namespace Papers.arxiv_2209_05389

/-! ### 1D Global Maximum, Level Crossings, Sard's Lemma, and Theorem 2.3 -/

section NormalizedSolutionsProof

variable {N : ℕ}

/-- A strictly positive continuous function on `(-∞, λ₁)` tending to `0` at both `-∞` and `λ₁⁻`
attains a strictly positive global maximum on `(-∞, λ₁)`. -/
theorem exists_global_maximizer_on_Iio {f : ℝ → ℝ} {lam₁ : ℝ}
    (hf_cont : ContinuousOn f (Iio lam₁))
    (hf_pos : ∀ lam : ℝ, lam < lam₁ → 0 < f lam)
    (hf_bot : Tendsto f atBot (nhds 0))
    (hf_top : Tendsto f (nhdsWithin lam₁ (Iio lam₁)) (nhds 0)) :
    ∃ lam₀ : ℝ, lam₀ < lam₁ ∧ 0 < f lam₀ ∧ ∀ lam : ℝ, lam < lam₁ → f lam ≤ f lam₀ := by
  let μ₀ : ℝ := lam₁ - 1
  have hμ₀_lt : μ₀ < lam₁ := by dsimp only [μ₀]; linarith
  have hε : 0 < f μ₀ / 2 := half_pos (hf_pos μ₀ hμ₀_lt)
  have h_ev_bot : ∀ᶠ lam : ℝ in atBot, f lam < f μ₀ / 2 :=
    hf_bot.eventually (gt_mem_nhds hε)
  rw [Filter.eventually_atBot] at h_ev_bot
  rcases h_ev_bot with ⟨A₀, hA₀⟩
  let A : ℝ := min A₀ (μ₀ - 1)
  have hA_lt_μ₀ : A < μ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hA_bound : ∀ lam : ℝ, lam ≤ A → f lam < f μ₀ / 2 := fun lam hlam ↦
    hA₀ lam (hlam.trans (min_le_left _ _))
  have h_ev_top : ∀ᶠ lam : ℝ in nhdsWithin lam₁ (Iio lam₁), f lam < f μ₀ / 2 :=
    hf_top.eventually (gt_mem_nhds hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev_top
  rcases h_ev_top with ⟨δ, hδ_pos, hδ⟩
  let B : ℝ := max (μ₀ + (lam₁ - μ₀) / 2) (lam₁ - δ / 2)
  have hμ₀_lt_B : μ₀ < B := by
    have : μ₀ < μ₀ + (lam₁ - μ₀) / 2 := by linarith
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hB_lt_lam₁ : B < lam₁ := max_lt (by linarith) (by linarith)
  have hB_bound : ∀ lam : ℝ, B ≤ lam → lam < lam₁ → f lam < f μ₀ / 2 := by
    intro lam hBlam hlam1
    refine hδ ?_ hlam1
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlam1)]
    have : lam₁ - δ / 2 ≤ lam := (le_max_right _ _).trans hBlam
    linarith
  have hIcc_sub : Icc A B ⊆ Iio lam₁ := fun x hx ↦ lt_of_le_of_lt hx.2 hB_lt_lam₁
  have hne_Icc : (Icc A B).Nonempty := ⟨μ₀, hA_lt_μ₀.le, hμ₀_lt_B.le⟩
  rcases isCompact_Icc.exists_isMaxOn hne_Icc (hf_cont.mono hIcc_sub) with ⟨lam₀, hlam₀_in, hmax⟩
  have hμ₀_le : f μ₀ ≤ f lam₀ := hmax ⟨hA_lt_μ₀.le, hμ₀_lt_B.le⟩
  refine ⟨lam₀, lt_of_le_of_lt hlam₀_in.2 hB_lt_lam₁, ?_, ?_⟩
  · linarith [hf_pos μ₀ hμ₀_lt]
  · intro lam hlam1
    by_cases hleA : lam ≤ A
    · linarith [hA_bound lam hleA]
    · by_cases hgeB : B ≤ lam
      · linarith [hB_bound lam hgeB hlam1]
      · exact hmax ⟨le_of_not_ge hleA, le_of_not_ge hgeB⟩

/-- Leftmost level-crossing `λ = inf {μ ∈ [lam_lo, lam₀] : f(μ) ≥ c}` of a differentiable function
on `(-∞, λ₁)` with `f(lam_lo) < c < f(lam₀)` satisfies `lam_lo < λ < lam₀`, `f(λ) = c`, and
`f'(λ) ≥ 0`. -/
theorem exists_leftmost_crossing_deriv_nonneg {f : ℝ → ℝ} {lam₁ lam_lo lam₀ c : ℝ}
    (hf_diff : ∀ μ : ℝ, μ < lam₁ → DifferentiableAt ℝ f μ)
    (hlam_lo : lam_lo < lam₀) (hlam₀ : lam₀ < lam₁)
    (hf_lo : f lam_lo < c) (hf_c₀ : c < f lam₀) :
    ∃ lam : ℝ, lam_lo < lam ∧ lam < lam₀ ∧ f lam = c ∧ 0 ≤ deriv f lam := by
  let S : Set ℝ := { μ ∈ Icc lam_lo lam₀ | c ≤ f μ }
  have hS_ne : S.Nonempty := ⟨lam₀, ⟨hlam_lo.le, le_rfl⟩, hf_c₀.le⟩
  have hS_bdd : BddBelow S := ⟨lam_lo, fun _ h ↦ h.1.1⟩
  have hf_cont_Icc : ContinuousOn f (Icc lam_lo lam₀) := fun μ hμ ↦
    (hf_diff μ (lt_of_le_of_lt hμ.2 hlam₀)).continuousAt.continuousWithinAt
  have hS_eq : S = Icc lam_lo lam₀ ∩ (Icc lam_lo lam₀ ∩ f ⁻¹' Ici c) := by ext μ; simp [S]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_Icc.inter (hf_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  let lam : ℝ := sInf S
  have hlam_mem : lam ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hlam_ge : lam_lo ≤ lam := hlam_mem.1.1
  have hlam_le : lam ≤ lam₀ := hlam_mem.1.2
  have hflam_ge : c ≤ f lam := hlam_mem.2
  have hlam_gt : lam_lo < lam := by
    refine lt_of_le_of_ne hlam_ge fun heq ↦ ?_
    rw [← heq] at hflam_ge; linarith
  have hlam_lt_lam₀ : lam < lam₀ := by
    have hcont₀ : ContinuousAt f lam₀ := (hf_diff lam₀ hlam₀).continuousAt
    have hev : ∀ᶠ μ : ℝ in nhds lam₀, c < f μ := hcont₀.eventually (lt_mem_nhds hf_c₀)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ_pos, hδ⟩
    let μ₁ : ℝ := max lam_lo (lam₀ - δ / 2)
    have hμ₁_lt : μ₁ < lam₀ := max_lt hlam_lo (by linarith)
    have hμ₁_in : μ₁ ∈ S := by
      refine ⟨⟨le_max_left _ _, hμ₁_lt.le⟩, (hδ ?_).le⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hμ₁_lt)]
      have : lam₀ - δ / 2 ≤ μ₁ := le_max_right _ _
      linarith
    exact lt_of_le_of_lt (csInf_le hS_bdd hμ₁_in) hμ₁_lt
  have hflam_lt : ∀ μ : ℝ, μ ∈ Ico lam_lo lam → f μ < c := by
    intro μ hμ
    by_contra hge; push Not at hge
    exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hμ.1, hμ.2.le.trans hlam_le⟩, hge⟩) hμ.2
  have hflam_eq : f lam = c := by
    refine le_antisymm ?_ hflam_ge
    have hcont : ContinuousWithinAt f (Iio lam) lam :=
      (hf_diff lam (hlam_lt_lam₀.trans hlam₀)).continuousAt.continuousWithinAt
    have hev : ∀ᶠ μ : ℝ in nhdsWithin lam (Iio lam), f μ ≤ c := by
      filter_upwards [Ioo_mem_nhdsLT hlam_gt] with μ hμ
      exact (hflam_lt μ ⟨hμ.1.le, hμ.2⟩).le
    exact le_of_tendsto hcont hev
  have hderiv_nonneg : 0 ≤ deriv f lam := by
    have hd : HasDerivWithinAt f (deriv f lam) (Iio lam) lam :=
      (hf_diff lam (hlam_lt_lam₀.trans hlam₀)).hasDerivAt.hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd
    have hdiff_set : Iio lam \ {lam} = Iio lam := by
      ext x
      simp only [Set.mem_sdiff, mem_Iio, mem_singleton_iff, and_iff_left_iff_imp]
      exact ne_of_lt
    rw [hdiff_set] at hd
    have hev_slope : ∀ᶠ μ : ℝ in nhdsWithin lam (Iio lam),
        0 ≤ (μ - lam)⁻¹ • (f μ - f lam) := by
      filter_upwards [Ioo_mem_nhdsLT hlam_gt] with μ hμ
      have hnum : f μ - f lam ≤ 0 := by
        rw [hflam_eq]; exact sub_nonpos.mpr (hflam_lt μ ⟨hμ.1.le, hμ.2⟩).le
      have hden : μ - lam < 0 := sub_neg.mpr hμ.2
      rw [smul_eq_mul]
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hden.le) hnum
    exact ge_of_tendsto hd hev_slope
  exact ⟨lam, hlam_gt, hlam_lt_lam₀, hflam_eq, hderiv_nonneg⟩

/-- Rightmost level-crossing `λ̃ = sup {μ ∈ [lam₀, lam_hi] : f(μ) ≥ c}` of a differentiable function
on `(-∞, λ₁)` with `f(lam_hi) < c < f(lam₀)` satisfies `lam₀ < λ̃ < lam_hi`, `f(λ̃) = c`, and
`f'(λ̃) ≤ 0`. -/
theorem exists_rightmost_crossing_deriv_nonpos {f : ℝ → ℝ} {lam₁ lam₀ lam_hi c : ℝ}
    (hf_diff : ∀ μ : ℝ, μ < lam₁ → DifferentiableAt ℝ f μ)
    (hlam₀ : lam₀ < lam_hi) (hlam_hi : lam_hi < lam₁)
    (hf_c₀ : c < f lam₀) (hf_hi : f lam_hi < c) :
    ∃ lam_tilde : ℝ,
      lam₀ < lam_tilde ∧ lam_tilde < lam_hi ∧ f lam_tilde = c ∧ deriv f lam_tilde ≤ 0 := by
  let T : Set ℝ := { μ ∈ Icc lam₀ lam_hi | c ≤ f μ }
  have hT_ne : T.Nonempty := ⟨lam₀, ⟨le_rfl, hlam₀.le⟩, hf_c₀.le⟩
  have hT_bdd : BddAbove T := ⟨lam_hi, fun _ h ↦ h.1.2⟩
  have hf_cont_Icc : ContinuousOn f (Icc lam₀ lam_hi) := fun μ hμ ↦
    (hf_diff μ (lt_of_le_of_lt hμ.2 hlam_hi)).continuousAt.continuousWithinAt
  have hT_eq : T = Icc lam₀ lam_hi ∩ (Icc lam₀ lam_hi ∩ f ⁻¹' Ici c) := by ext μ; simp [T]
  have hT_closed : IsClosed T := by
    rw [hT_eq]
    exact isClosed_Icc.inter (hf_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  let lam_tilde : ℝ := sSup T
  have hlt_mem : lam_tilde ∈ T := hT_closed.csSup_mem hT_ne hT_bdd
  have hlt_ge : lam₀ ≤ lam_tilde := hlt_mem.1.1
  have hlt_le : lam_tilde ≤ lam_hi := hlt_mem.1.2
  have hflt_ge : c ≤ f lam_tilde := hlt_mem.2
  have hlt_lt_hi : lam_tilde < lam_hi := by
    refine lt_of_le_of_ne hlt_le fun heq ↦ ?_
    rw [heq] at hflt_ge; linarith
  have hlam₀_lt_lt : lam₀ < lam_tilde := by
    have hcont₀ : ContinuousAt f lam₀ := (hf_diff lam₀ (hlam₀.trans hlam_hi)).continuousAt
    have hev : ∀ᶠ μ : ℝ in nhds lam₀, c < f μ := hcont₀.eventually (lt_mem_nhds hf_c₀)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ_pos, hδ⟩
    let μ₂ : ℝ := min lam_hi (lam₀ + δ / 2)
    have hμ₂_gt : lam₀ < μ₂ := lt_min hlam₀ (by linarith)
    have hμ₂_in : μ₂ ∈ T := by
      refine ⟨⟨hμ₂_gt.le, min_le_left _ _⟩, (hδ ?_).le⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hμ₂_gt)]
      have : μ₂ ≤ lam₀ + δ / 2 := min_le_right _ _
      linarith
    exact lt_of_lt_of_le hμ₂_gt (le_csSup hT_bdd hμ₂_in)
  have hflt_lt : ∀ μ : ℝ, μ ∈ Ioc lam_tilde lam_hi → f μ < c := by
    intro μ hμ
    by_contra hge; push Not at hge
    exact not_lt_of_ge (le_csSup hT_bdd ⟨⟨hlt_ge.trans hμ.1.le, hμ.2⟩, hge⟩) hμ.1
  have hflt_eq : f lam_tilde = c := by
    refine le_antisymm ?_ hflt_ge
    have hcont : ContinuousWithinAt f (Ioi lam_tilde) lam_tilde :=
      (hf_diff lam_tilde (hlt_lt_hi.trans hlam_hi)).continuousAt.continuousWithinAt
    have hev : ∀ᶠ μ : ℝ in nhdsWithin lam_tilde (Ioi lam_tilde), f μ ≤ c := by
      filter_upwards [Ioo_mem_nhdsGT hlt_lt_hi] with μ hμ
      exact (hflt_lt μ ⟨hμ.1, hμ.2.le⟩).le
    exact le_of_tendsto hcont hev
  have hderiv_nonpos : deriv f lam_tilde ≤ 0 := by
    have hd : HasDerivWithinAt f (deriv f lam_tilde) (Ioi lam_tilde) lam_tilde :=
      (hf_diff lam_tilde (hlt_lt_hi.trans hlam_hi)).hasDerivAt.hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd
    have hdiff_set : Ioi lam_tilde \ {lam_tilde} = Ioi lam_tilde := by
      ext x
      simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
      exact ne_of_gt
    rw [hdiff_set] at hd
    have hev_slope : ∀ᶠ μ : ℝ in nhdsWithin lam_tilde (Ioi lam_tilde),
        (μ - lam_tilde)⁻¹ • (f μ - f lam_tilde) ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT hlt_lt_hi] with μ hμ
      have hnum : f μ - f lam_tilde ≤ 0 := by
        rw [hflt_eq]; exact sub_nonpos.mpr (hflt_lt μ ⟨hμ.1, hμ.2.le⟩).le
      have hden : 0 < μ - lam_tilde := sub_pos.mpr hμ.1
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hden.le) hnum
    exact le_of_tendsto hd hev_slope
  exact ⟨lam_tilde, hlam₀_lt_lt, hlt_lt_hi, hflt_eq, hderiv_nonpos⟩

/-- Combined leftmost/rightmost crossing pair on `(-∞, λ₁)` for `0 < c < f(lam₀)`. -/
private lemma exists_crossing_pair_of_lt_max {f : ℝ → ℝ} {lam₁ lam₀ c : ℝ}
    (hf_diff : ∀ μ : ℝ, μ < lam₁ → DifferentiableAt ℝ f μ)
    (hf_bot : Tendsto f atBot (nhds 0))
    (hf_top : Tendsto f (nhdsWithin lam₁ (Iio lam₁)) (nhds 0))
    (hlam₀ : lam₀ < lam₁) (hc_pos : 0 < c) (hc_lt : c < f lam₀) :
    ∃ lam lam_tilde : ℝ,
      lam < lam₀ ∧ lam₀ < lam_tilde ∧ lam_tilde < lam₁ ∧
      f lam = c ∧ f lam_tilde = c ∧ 0 ≤ deriv f lam ∧ deriv f lam_tilde ≤ 0 := by
  obtain ⟨A₀, hA₀⟩ := Filter.eventually_atBot.mp (hf_bot.eventually (gt_mem_nhds hc_pos))
  let lam_lo : ℝ := min A₀ (lam₀ - 1)
  have hlam_lo_lt : lam_lo < lam₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hfc_lo : f lam_lo < c := hA₀ lam_lo (min_le_left _ _)
  have h_ev_top : ∀ᶠ μ : ℝ in nhdsWithin lam₁ (Iio lam₁), f μ < c :=
    hf_top.eventually (gt_mem_nhds hc_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev_top
  rcases h_ev_top with ⟨δ, _, hδ⟩
  let lam_hi : ℝ := max (lam₀ + (lam₁ - lam₀) / 2) (lam₁ - δ / 2)
  have hlam₀_lt_hi : lam₀ < lam_hi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hlam_hi_lt : lam_hi < lam₁ := max_lt (by linarith) (by linarith)
  have hfc_hi : f lam_hi < c := hδ (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlam_hi_lt)]
    linarith [le_max_right (lam₀ + (lam₁ - lam₀) / 2) (lam₁ - δ / 2)]) hlam_hi_lt
  rcases exists_leftmost_crossing_deriv_nonneg hf_diff hlam_lo_lt hlam₀ hfc_lo hc_lt with
    ⟨lam, _, hlam_lt_lam₀, hflam, hderiv_ge⟩
  rcases exists_rightmost_crossing_deriv_nonpos hf_diff hlam₀_lt_hi hlam_hi_lt hc_lt hfc_hi with
    ⟨lam_tilde, hlam₀_lt_lt, hlt_lt_hi, hflt, hderiv_le⟩
  exact ⟨lam, lam_tilde, hlam_lt_lam₀, hlam₀_lt_lt, hlt_lt_hi.trans hlam_hi_lt, hflam, hflt,
    hderiv_ge, hderiv_le⟩

/-- 1D Sard lemma: for any function `f : ℝ → ℝ` differentiable on `(-∞, λ₁)`, the set of
critical values `f '' {μ < λ₁ | f'(μ) = 0}` has Lebesgue measure zero. -/
theorem volume_critical_values_eq_zero {f : ℝ → ℝ} {lam₁ : ℝ}
    (hf_diff : ∀ μ : ℝ, μ < lam₁ → DifferentiableAt ℝ f μ) :
    volume (f '' { μ : ℝ | μ < lam₁ ∧ deriv f μ = 0 }) = 0 := by
  refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
    (E := ℝ) (μ := volume) (f' := fun _ ↦ (0 : ℝ →L[ℝ] ℝ)) ?_ ?_
  · intro μ hμ
    have hd : HasDerivAt f 0 μ := hμ.2 ▸ (hf_diff μ hμ.1).hasDerivAt
    have hfd : HasFDerivAt f (0 : ℝ →L[ℝ] ℝ) μ := by
      simpa using hasDerivAt_iff_hasFDerivAt.mp hd
    exact hfd.hasFDerivWithinAt
  · intro _ _; simp

/-- Abstract normalized-solution classification engine deducing parts (i)–(iii) of Theorem 2.3 from
branch mass differentiability, the Vakhitov–Kolokolov slope criteria, and ground-state mass
uniqueness. -/
theorem normalized_solutions_of_branch_properties (hN : 1 ≤ N) {s q : ℝ} (hs : 0 < s)
    (hs₁ : s ≤ 1) (hq : IsL2SupercriticalSubcritical N s q)
    (hm_diff : ∀ lam : ℝ, lam < firstEigenvalue N s →
      DifferentiableAt ℝ (fun μ : ℝ ↦ (groundStateBranch N s q μ).mass) lam)
    (hstab : ∀ lam : ℝ, lam < firstEigenvalue N s →
      deriv (fun μ : ℝ ↦ (groundStateBranch N s q μ).mass) lam < 0 →
      IsOrbitallyStable hs q (groundStateBranch N s q lam))
    (hunstab : ∀ lam : ℝ, lam < firstEigenvalue N s →
      0 < deriv (fun μ : ℝ ↦ (groundStateBranch N s q μ).mass) lam →
      IsOrbitallyUnstable hs q (groundStateBranch N s q lam))
    (hmass_eq : ∀ lam : ℝ, lam < firstEigenvalue N s →
      ∀ v : WeightedHs N s, IsGroundState q lam v →
        v.mass = (groundStateBranch N s q lam).mass) :
    (let lam₁ := firstEigenvalue N s
     let u := groundStateBranch N s q
     let c₀ := sSup ((fun lam : ℝ ↦ (u lam).mass) '' Iio lam₁)
     0 < c₀ ∧
     (∀ c : ℝ, 0 < c → c < c₀ →
       ∃ lam lam_tilde : ℝ,
         lam < lam_tilde ∧ lam_tilde < lam₁ ∧
         IsPositiveGroundState q lam (u lam) ∧
         IsPositiveGroundState q lam_tilde (u lam_tilde) ∧
         (u lam).mass = c ∧ (u lam_tilde).mass = c) ∧
     (∀ᵐ c : ℝ ∂volume, c ∈ Ioo 0 c₀ →
       ∃ lam lam_tilde : ℝ,
         lam < lam_tilde ∧ lam_tilde < lam₁ ∧
         IsPositiveGroundState q lam (u lam) ∧
         IsPositiveGroundState q lam_tilde (u lam_tilde) ∧
         (u lam).mass = c ∧ (u lam_tilde).mass = c ∧
         IsOrbitallyUnstable hs q (u lam) ∧
         IsOrbitallyStable hs q (u lam_tilde)) ∧
     (∃ lam : ℝ, lam < lam₁ ∧ IsPositiveGroundState q lam (u lam) ∧ (u lam).mass = c₀) ∧
     (∀ c : ℝ, c₀ < c →
       ∀ lam : ℝ, lam < lam₁ →
         ∀ v : WeightedHs N s, IsGroundState q lam v → v.mass ≠ c)) := by
  intro lam₁ u c₀
  have hsub := hq.isSobolevSubcritical hN hs
  let m : ℝ → ℝ := fun lam ↦ (u lam).mass
  have hm_cont : ContinuousOn m (Iio lam₁) := fun lam hlam ↦
    (hm_diff lam hlam).continuousAt.continuousWithinAt
  have hm_pos : ∀ lam : ℝ, lam < lam₁ → 0 < m lam := fun lam hlam ↦
    mass_pos_of_ne_zero (isPositiveGroundState_groundStateBranch hN hs hs₁ hsub hlam).1.2.1
  have hm_bot : Tendsto m atBot (nhds 0) :=
    tendsto_groundStateBranch_mass_atBot hN hs hs₁ hq
  have hm_top : Tendsto m (nhdsWithin lam₁ (Iio lam₁)) (nhds 0) :=
    tendsto_groundStateBranch_mass_nhdsLT hN hs hs₁ hsub
  rcases exists_global_maximizer_on_Iio hm_cont hm_pos hm_bot hm_top with
    ⟨lam₀, hlam₀_lt, hm₀_pos, hm₀_max⟩
  have hc₀_eq : c₀ = m lam₀ := by
    dsimp only [c₀]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨m lam₀, lam₀, hlam₀_lt, rfl⟩ ?_
      rintro _ ⟨lam, hlam, rfl⟩
      exact hm₀_max lam hlam
    · exact le_csSup ⟨m lam₀, by rintro _ ⟨lam, hlam, rfl⟩; exact hm₀_max lam hlam⟩
        ⟨lam₀, hlam₀_lt, rfl⟩
  have hc₀_pos : 0 < c₀ := hc₀_eq ▸ hm₀_pos
  have h_mult :
      ∀ c : ℝ, 0 < c → c < c₀ →
        ∃ lam lam_tilde : ℝ,
          lam < lam_tilde ∧ lam_tilde < lam₁ ∧
          IsPositiveGroundState q lam (u lam) ∧
          IsPositiveGroundState q lam_tilde (u lam_tilde) ∧
          (u lam).mass = c ∧ (u lam_tilde).mass = c := by
    intro c hc_pos hc_lt
    rcases exists_crossing_pair_of_lt_max (f := m) hm_diff hm_bot hm_top hlam₀_lt hc_pos
        (hc₀_eq ▸ hc_lt) with
      ⟨lam, lam_tilde, hlam_lt₀, h₀_lt_lt, hlt_lt₁, hmlam, hmlt, _, _⟩
    exact ⟨lam, lam_tilde, hlam_lt₀.trans h₀_lt_lt, hlt_lt₁,
      isPositiveGroundState_groundStateBranch hN hs hs₁ hsub (hlam_lt₀.trans hlam₀_lt),
      isPositiveGroundState_groundStateBranch hN hs hs₁ hsub hlt_lt₁,
      hmlam, hmlt⟩
  have h_ae :
      ∀ᵐ c : ℝ ∂volume, c ∈ Ioo 0 c₀ →
        ∃ lam lam_tilde : ℝ,
          lam < lam_tilde ∧ lam_tilde < lam₁ ∧
          IsPositiveGroundState q lam (u lam) ∧
          IsPositiveGroundState q lam_tilde (u lam_tilde) ∧
          (u lam).mass = c ∧ (u lam_tilde).mass = c ∧
          IsOrbitallyUnstable hs q (u lam) ∧
          IsOrbitallyStable hs q (u lam_tilde) := by
    let Ecrit : Set ℝ := m '' { μ : ℝ | μ < lam₁ ∧ deriv m μ = 0 }
    have hE_null : volume Ecrit = 0 := volume_critical_values_eq_zero hm_diff
    have h_not_mem : ∀ᵐ c : ℝ ∂volume, c ∉ Ecrit :=
      compl_mem_ae_iff.mpr (by simpa [compl_compl] using hE_null)
    filter_upwards [h_not_mem] with c hc_not_crit hc_in
    rcases exists_crossing_pair_of_lt_max (f := m) hm_diff hm_bot hm_top hlam₀_lt hc_in.1
        (hc₀_eq ▸ hc_in.2) with
      ⟨lam, lam_tilde, hlam_lt₀, h₀_lt_lt, hlt_lt₁, hmlam, hmlt, hderiv_ge, hderiv_le⟩
    have hlam_lt₁ : lam < lam₁ := hlam_lt₀.trans hlam₀_lt
    have hderiv_pos : 0 < deriv m lam :=
      lt_of_le_of_ne hderiv_ge fun hzero ↦ hc_not_crit ⟨lam, ⟨hlam_lt₁, hzero.symm⟩, hmlam⟩
    have hderiv_neg : deriv m lam_tilde < 0 :=
      lt_of_le_of_ne hderiv_le fun hzero ↦ hc_not_crit ⟨lam_tilde, ⟨hlt_lt₁, hzero⟩, hmlt⟩
    exact ⟨lam, lam_tilde, hlam_lt₀.trans h₀_lt_lt, hlt_lt₁,
      isPositiveGroundState_groundStateBranch hN hs hs₁ hsub hlam_lt₁,
      isPositiveGroundState_groundStateBranch hN hs hs₁ hsub hlt_lt₁,
      hmlam, hmlt, hunstab lam hlam_lt₁ hderiv_pos, hstab lam_tilde hlt_lt₁ hderiv_neg⟩
  refine ⟨hc₀_pos, h_mult, h_ae,
    ⟨lam₀, hlam₀_lt, isPositiveGroundState_groundStateBranch hN hs hs₁ hsub hlam₀_lt,
      hc₀_eq.symm⟩, ?_⟩
  intro c hc_gt lam hlam v hv hmass
  have hveq_mass : v.mass = m lam := hmass_eq lam hlam v hv
  have hle : m lam ≤ c₀ := hc₀_eq ▸ hm₀_max lam hlam
  linarith

/-- **Theorem 2.3 (Existence, Non-Existence, Multiplicity, and Orbital Stability/Instability of
Normalized Solutions)**:
Suppose `N ≥ 1`, `0 < s ≤ 1`, and `2 + 4s/N < q < 2_s^*`, and assume fractional Morse-index-`1`
nondegeneracy on `(0, 1)`, compact-box `L^q` boundedness above `s`, and energy-space local Cauchy
well-posedness `HasFracNLSLocalWellPosed N hs q`. Let `u_λ = groundStateBranch N s q λ`
(`λ < λ₁ = firstEigenvalue N s`) be the unique positive ground-state branch of (2.1). Then
`c₀ = sup_{λ < λ₁} ∫_{ℝ^N} u_λ^2 dx > 0` and:
- **(i)** For every `0 < c < c₀`, there exist `λ < λ̃ < λ₁` such that `u_λ` and `u_{λ̃}` are
  positive ground states of (2.1) with `∫_{ℝ^N} u_λ^2 dx = ∫_{ℝ^N} u_{λ̃}^2 dx = c`; moreover, for
  almost every `c ∈ (0, c₀)`, there exist such `λ < λ̃ < λ₁` with `u_λ` orbitally unstable and
  `u_{λ̃}` orbitally stable.
- **(ii)** There exists `λ < λ₁` such that `u_λ` is a positive ground state of (2.1) with
  `∫_{ℝ^N} u_λ^2 dx = c₀`.
- **(iii)** For every `c > c₀`, (2.1) has no ground state `v` at any frequency `λ < λ₁` with
  `∫_{ℝ^N} v^2 dx = c`. -/
theorem normalized_solutions_classification (hN : 1 ≤ N) {s q : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hq : IsL2SupercriticalSubcritical N s q)
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsMorseOneNondegenerate N τ)
    (hapriori : HasMorseOneLpBounded N s q)
    (hlwp : HasFracNLSLocalWellPosed N hs q) :
    (let lam₁ := firstEigenvalue N s
     let u := groundStateBranch N s q
     let c₀ := sSup ((fun lam : ℝ ↦ (u lam).mass) '' Iio lam₁)
     0 < c₀ ∧
     (∀ c : ℝ, 0 < c → c < c₀ →
       ∃ lam lam_tilde : ℝ,
         lam < lam_tilde ∧ lam_tilde < lam₁ ∧
         IsPositiveGroundState q lam (u lam) ∧
         IsPositiveGroundState q lam_tilde (u lam_tilde) ∧
         (u lam).mass = c ∧ (u lam_tilde).mass = c) ∧
     (∀ᵐ c : ℝ ∂volume, c ∈ Ioo 0 c₀ →
       ∃ lam lam_tilde : ℝ,
         lam < lam_tilde ∧ lam_tilde < lam₁ ∧
         IsPositiveGroundState q lam (u lam) ∧
         IsPositiveGroundState q lam_tilde (u lam_tilde) ∧
         (u lam).mass = c ∧ (u lam_tilde).mass = c ∧
         IsOrbitallyUnstable hs q (u lam) ∧
         IsOrbitallyStable hs q (u lam_tilde)) ∧
     (∃ lam : ℝ, lam < lam₁ ∧ IsPositiveGroundState q lam (u lam) ∧ (u lam).mass = c₀) ∧
     (∀ c : ℝ, c₀ < c →
       ∀ lam : ℝ, lam < lam₁ →
         ∀ v : WeightedHs N s, IsGroundState q lam v → v.mass ≠ c)) := by
  have hsub := hq.isSobolevSubcritical hN hs
  exact normalized_solutions_of_branch_properties hN hs hs₁ hq
    (fun _ hlam ↦ differentiableAt_groundStateBranch_mass hN hs hs₁ hsub hnd hapriori hlam)
    (fun _ hlam hneg ↦
      isOrbitallyStable_groundStateBranch_of_deriv_mass_neg hN hs hs₁ hsub hnd hapriori hlam hneg)
    (fun _ hlam hpos ↦
      isOrbitallyUnstable_groundStateBranch_of_deriv_mass_pos hN hs hs₁ hsub hnd hapriori hlwp
        hlam hpos)
    (fun _ hlam _ hv ↦
      mass_eq_groundStateBranch_of_isGroundState hN hs hs₁ hsub hnd hapriori hlam hv)

/-- **Unconditional Theorem 2.3 at the local Schrödinger order `s = 1`**:
Suppose `N ≥ 1`, `s = 1`, and `2 + 4/N < q < 2_1^*`, and let `u_λ = groundStateBranch N s q λ`
(`λ < λ₁ = firstEigenvalue N s`). Then `c₀ = sup_{λ < λ₁} ∫_{ℝ^N} u_λ^2 dx > 0` and parts (i),
(ii), and (iii) of Theorem 2.3 hold unconditionally without any auxiliary hypothesis binders. -/
theorem normalized_solutions_classification_one (hN : 1 ≤ N) {s q : ℝ} (hs : 0 < s)
    (hs₁ : s = 1) (hq : IsL2SupercriticalSubcritical N s q) :
    (let lam₁ := firstEigenvalue N s
     let u := groundStateBranch N s q
     let c₀ := sSup ((fun lam : ℝ ↦ (u lam).mass) '' Iio lam₁)
     0 < c₀ ∧
     (∀ c : ℝ, 0 < c → c < c₀ →
       ∃ lam lam_tilde : ℝ,
         lam < lam_tilde ∧ lam_tilde < lam₁ ∧
         IsPositiveGroundState q lam (u lam) ∧
         IsPositiveGroundState q lam_tilde (u lam_tilde) ∧
         (u lam).mass = c ∧ (u lam_tilde).mass = c) ∧
     (∀ᵐ c : ℝ ∂volume, c ∈ Ioo 0 c₀ →
       ∃ lam lam_tilde : ℝ,
         lam < lam_tilde ∧ lam_tilde < lam₁ ∧
         IsPositiveGroundState q lam (u lam) ∧
         IsPositiveGroundState q lam_tilde (u lam_tilde) ∧
         (u lam).mass = c ∧ (u lam_tilde).mass = c ∧
         IsOrbitallyUnstable hs q (u lam) ∧
         IsOrbitallyStable hs q (u lam_tilde)) ∧
     (∃ lam : ℝ, lam < lam₁ ∧ IsPositiveGroundState q lam (u lam) ∧ (u lam).mass = c₀) ∧
     (∀ c : ℝ, c₀ < c →
       ∀ lam : ℝ, lam < lam₁ →
         ∀ v : WeightedHs N s, IsGroundState q lam v → v.mass ≠ c)) := by
  have hsub := hq.isSobolevSubcritical hN hs
  exact normalized_solutions_of_branch_properties hN hs hs₁.le hq
    (fun _ hlam ↦ differentiableAt_groundStateBranch_mass_one hN hs hs₁ hsub hlam)
    (fun _ hlam hneg ↦
      isOrbitallyStable_groundStateBranch_of_deriv_mass_neg_one hN hs hs₁ hsub hlam hneg)
    (fun _ hlam hpos ↦
      isOrbitallyUnstable_groundStateBranch_of_deriv_mass_pos_one hN hs hs₁ hsub hlam hpos)
    (fun _ hlam _ hv ↦ mass_eq_groundStateBranch_of_isGroundState_one hN hs hs₁ hsub hlam hv)

end NormalizedSolutionsProof

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete fractional (`N = 1`, `s = 1 / 2`, `q = 5`) non-vacuity witness: `2 + 4s/N < q < 2_s^*`
holds, `k > 0`, `λ_{1,1/2} > 0`, the Gaussian profile is non-zero with strictly positive mass and
potential energy, and `groundStateBranch 1 (1 / 2) 5 (-1)` is unconditionally a strictly positive
ground state satisfying `PohozaevIdentity` and generating a global standing-wave fractional NLS
solution. -/
theorem nonvacuity_witness_exponents_and_energy :
    let hs : (0 : ℝ) < 1 / 2 := by norm_num
    let u_half := groundStateBranch 1 (1 / 2) 5 (-1)
    IsL2SupercriticalSubcritical 1 (1 / 2) 5 ∧
    0 < pohozaevRatioCoeff 1 (1 / 2) 5 ∧
    0 < firstEigenvalue 1 (1 / 2) ∧
    WeightedHs.gaussian 1 (1 / 2) ≠ 0 ∧
    0 < (WeightedHs.gaussian 1 (1 / 2)).mass ∧
    0 < (WeightedHs.gaussian 1 (1 / 2)).potentialEnergy ∧
    IsPositiveGroundState 5 (-1) u_half ∧
    PohozaevIdentity 5 (-1) u_half ∧
    IsFracNLSSolutionOn hs 5 ⊤
      (fun t ↦ ComplexWeightedHs.phaseRotate t (toComplexWeightedHs u_half)) := by
  intro hs u_half
  have hN : 1 ≤ 1 := le_rfl
  have hs₁ : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsub : IsL2SupercriticalSubcritical 1 (1 / 2) 5 := by
    refine ⟨by norm_num, ?_⟩
    rw [criticalSobolevExp_of_le (by norm_num)]
    exact ENNReal.ofReal_lt_top
  have hsob := hsub.isSobolevSubcritical hN hs
  have hlam : (-1 : ℝ) < firstEigenvalue 1 (1 / 2) :=
    lt_trans (by norm_num : (-1 : ℝ) < 0) (firstEigenvalue_pos hN hs)
  have hu_pos : IsPositiveGroundState 5 (-1) u_half :=
    isPositiveGroundState_groundStateBranch hN hs hs₁ hsob hlam
  have hsw := standingWave_isFracNLSSolutionOn hN hs hsob hu_pos.1.1
  have hsw' : IsFracNLSSolutionOn hs 5 ⊤
      (fun t ↦ ComplexWeightedHs.phaseRotate t (toComplexWeightedHs u_half)) := by
    simpa [neg_neg, one_mul] using hsw
  exact ⟨hsub, pohozaevRatioCoeff_pos hN hs hsub, firstEigenvalue_pos hN hs,
    WeightedHs.gaussian_ne_zero 1 (1 / 2), WeightedHs.mass_gaussian_pos 1 (1 / 2),
    WeightedHs.potentialEnergy_gaussian_pos hN (1 / 2), hu_pos,
    pohozaev_identity hN hs hs₁ hsob hu_pos.1.1, hsw'⟩

/-- Concrete unconditional full-Theorem-2.3 non-vacuity witness on `WeightedHs 1 1` (`N = 1`,
`s = 1`, `q = 7`, where `2 + 4s/N = 6 < 7 < ∞ = 2_1^*`): `u_{-1} = groundStateBranch 1 1 7 (-1)`
is the unique positive ground state at `λ = -1`, satisfies `PohozaevIdentity`, has strictly
positive mass, `c₀ > 0` with full Theorem 2.3 multiplicity/stability/non-existence classification,
generates a global standing-wave NLS solution, and strictly excludes discontinuous jump
trajectories. -/
theorem nonvacuity_witness_groundStateBranch_and_nls :
    let hs : (0 : ℝ) < 1 := zero_lt_one
    let u_neg1 := groundStateBranch 1 1 7 (-1)
    let c₀ := sSup ((fun lam : ℝ ↦ (groundStateBranch 1 1 7 lam).mass) ''
      Iio (firstEigenvalue 1 1))
    (∃! u : WeightedHs 1 1, IsPositiveGroundState 7 (-1) u) ∧
    IsPositiveGroundState 7 (-1) u_neg1 ∧
    PohozaevIdentity 7 (-1) u_neg1 ∧
    0 < u_neg1.mass ∧
    0 < c₀ ∧
    IsFracNLSSolutionOn hs 7 ⊤
      (fun t ↦ ComplexWeightedHs.phaseRotate t (toComplexWeightedHs u_neg1)) ∧
    ¬ IsFracNLSSolutionOn hs 7 ⊤
      (fun t ↦ if t = 0 then toComplexWeightedHs u_neg1 else 0) := by
  intro hs u_neg1 c₀
  have hN : 1 ≤ 1 := le_rfl
  have hq : IsL2SupercriticalSubcritical 1 1 7 := by
    refine ⟨by norm_num, ?_⟩
    rw [criticalSobolevExp_of_le (by norm_num)]
    exact ENNReal.ofReal_lt_top
  have hsub := hq.isSobolevSubcritical hN hs
  have hlam : (-1 : ℝ) < firstEigenvalue 1 1 :=
    lt_trans (by norm_num : (-1 : ℝ) < 0) (firstEigenvalue_pos hN hs)
  have hu_uniq := existsUnique_positiveGroundState_one hN hs rfl hsub hlam
  have hu_pos : IsPositiveGroundState 7 (-1) u_neg1 :=
    isPositiveGroundState_groundStateBranch hN hs le_rfl hsub hlam
  have hpoh : PohozaevIdentity 7 (-1) u_neg1 :=
    pohozaev_identity hN hs le_rfl hsub hu_pos.1.1
  have hmass_pos : 0 < u_neg1.mass := mass_pos_of_ne_zero hu_pos.1.2.1
  have hc₀_pos : 0 < c₀ := (normalized_solutions_classification_one hN hs rfl hq).1
  have hsw := standingWave_isFracNLSSolutionOn hN hs hsub hu_pos.1.1
  have hsw' : IsFracNLSSolutionOn hs 7 ⊤
      (fun t ↦ ComplexWeightedHs.phaseRotate t (toComplexWeightedHs u_neg1)) := by
    simpa [neg_neg, one_mul] using hsw
  have hψ_ne : toComplexWeightedHs u_neg1 ≠ 0 := fun h0 ↦
    hu_pos.1.2.1 (congrArg ComplexWeightedHs.re h0)
  exact ⟨hu_uniq, hu_pos, hpoh, hmass_pos, hc₀_pos, hsw',
    not_isFracNLSSolutionOn_jump_to_zero hs hψ_ne⟩

end NonVacuity

end Papers.arxiv_2209_05389
