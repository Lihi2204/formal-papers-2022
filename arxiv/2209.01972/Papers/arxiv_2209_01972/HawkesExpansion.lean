module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2209_01972.HawkesPseudoChaosCoeff

/-!
# Explicit Linear Hawkes Pseudo-Chaotic Expansion (Theorem 4.5 and Remark 4.6)

Formalizes the closed-form pseudo-chaotic expansion of linear Hawkes processes from Theorem 4.5
(`\label{th:explicitHawkes}`) and Remark 4.6 in Section 4.2 of Hillairet and Réveillac, *On the
chaotic expansion for counting processes* (`arXiv:2209.01972v1`) under standard Lean axioms:

- Exact identification with the truncated pseudo-chaotic coefficients of `hawkesTruncH`
  (`hawkesTruncH_eq_boundedCountingTM`, `pseudoChaosCoeffTM_hawkesTruncH_eq`,
  `hawkesTruncH_pseudoChaoticExpansionTM`) and finite stabilization of partial sums
  (`hawkesTruncH_partialSum_eq_of_injOn`).
- Full-space factorial integral agreement on $\Omega^M$
  (`factorialInt_hawkesPseudoChaosCoeff_eq_TM_of_mem_hawkesOmegaM`) and almost-sure finitely
  stabilizing pseudo-chaotic expansion under bounded $\Phi$ (`ae_tendsto_hawkesPseudoChaos`,
  `theorem_explicitHawkes`) and under integrable intensity supremum
  (`ae_tendsto_hawkesPseudoChaos_of_integrable_iSup`).

## Main declarations

- `Papers.«arxiv-2209.01972».hawkesTruncH_eq_boundedCountingTM`,
  `Papers.«arxiv-2209.01972».hawkesTruncLambda_window_Iio`,
  `Papers.«arxiv-2209.01972».pseudoChaosCoeffTM_hawkesTruncH_eq`,
  `Papers.«arxiv-2209.01972».hawkesTruncH_pseudoChaoticExpansionTM`,
  `Papers.«arxiv-2209.01972».hawkesTruncH_partialSum_eq_of_injOn`,
  `Papers.«arxiv-2209.01972».factorialInt_hawkesPseudoChaosCoeff_eq_TM_of_mem_hawkesOmegaM`,
  `Papers.«arxiv-2209.01972».ae_tendsto_hawkesPseudoChaos_of_integrable_iSup`,
  `Papers.«arxiv-2209.01972».ae_tendsto_hawkesPseudoChaos`,
  `Papers.«arxiv-2209.01972».theorem_explicitHawkes`.

## Source correspondence

- `main.tex`:
  - `\label{th:explicitHawkes}` (`main.tex:821-910`): `hawkesTruncH_pseudoChaoticExpansionTM`,
    `ae_tendsto_hawkesPseudoChaos`, `theorem_explicitHawkes`.
  - Remark 4.6 (`main.tex:912-914`): `ae_tendsto_hawkesPseudoChaos_of_integrable_iSup`.

## Formalization notes

- See `README.md#formalization-notes` for the horizon cutoff $t_i \le T$ in
  `\label{th:explicitHawkes}` (`main.tex:836, 841`), the Markov tail bound (`main.tex:858`), and
  the self-consistent truncated SDE (`\label{eq:HawkesM}`, `main.tex:866`).
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972


/-! ### 2. Truncated Hawkes Expansion, Full-Space Theorem 4.5, and Remark 4.6 -/

/-- The bounded-mark truncated Hawkes process `hawkesTruncH M μ Φ T` agrees identically with the
bounded-intensity counting functional `boundedCountingTM T M (hawkesTruncLambda M μ Φ)`. -/
theorem hawkesTruncH_eq_boundedCountingTM (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) (T : ℝ≥0) :
    hawkesTruncH M μ Φ T = boundedCountingTM T M (hawkesTruncLambda M μ Φ) := by
  funext ω
  rw [hawkesTruncH_eq_tsum_rectTM, boundedCountingTM_apply]
  refine tsum_congr fun x ↦ ?_
  have hxM : (x.1.2 : ℝ) ≤ (M : ℝ) := NNReal.coe_le_coe.mpr (mem_rectTM_iff.mp x.2.2).2
  simp [hxM, le_min_iff]

/-- Strict-past window invariance `Iio s ×ˢ univ` for `hawkesTruncLambda M μ Φ` at all `s ≤ T`. -/
theorem hawkesTruncLambda_window_Iio (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) {s T : ℝ≥0} (_hs : s ≤ T)
    (ω : ConfigX) :
    hawkesTruncLambda M μ Φ s (ω.window (Set.Iio s ×ˢ Set.univ)) =
      hawkesTruncLambda M μ Φ s ω :=
  (window_rectTM_and_Iio_of_window_Iio_Icc
    (fun u _ η ↦ hawkesTruncLambda_window_Iio_Icc M μ Φ u η)).2 s le_rfl ω

private lemma hawkesHENN_insertPt_zero (μ : ℝ) (Φ : ℝ → ℝ) (T : ℝ≥0) {ω : ConfigX}
    {z : SpaceX} (hz : z.1 = 0) :
    hawkesHENN μ Φ T (ω.insertPt z) = hawkesHENN μ Φ T ω := by
  by_cases hzω : z ∈ ω.pts
  · rw [PointConfig.insertPt_of_mem hzω]
  · have hlam : ∀ t : ℝ≥0, hawkesLambdaENN μ Φ t (ω.insertPt z) = hawkesLambdaENN μ Φ t ω :=
      fun t ↦ by
        rw [hawkesLambdaENN_apply, hawkesLambdaENN_apply]
        exact iSup_congr fun k ↦ hawkesLambdaIterENN_insertPt_of_not_accept μ Φ (Or.inl hz) k t
    rw [hawkesHENN_apply, hawkesHENN_apply, tsum_pts_insertPt_enn_eq hzω (fun y ↦
      if (0 : ℝ≥0) < y.1 ∧ y.1 ≤ T ∧ (y.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ y.1 (ω.insertPt z)
        then (1 : ℝ≥0∞) else 0),
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by simp [hz]), zero_add]
    exact tsum_congr fun y ↦ by rw [hlam y.1.1]

private lemma hawkesTruncH_insertPt_zero (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) (T : ℝ≥0)
    {ω : ConfigX} {z : SpaceX} (hz : z.1 = 0) :
    hawkesTruncH M μ Φ T (ω.insertPt z) = hawkesTruncH M μ Φ T ω := by
  rw [hawkesTruncH_apply, hawkesTruncH_apply, hawkesH_apply, hawkesH_apply]
  by_cases hzM : z ∈ (Set.univ : Set ℝ≥0) ×ˢ Set.Icc (0 : ℝ≥0) M
  · have hwin : (ω.insertPt z).window (Set.univ ×ˢ Set.Icc 0 M) =
        (ω.window (Set.univ ×ˢ Set.Icc 0 M)).insertPt z := by
      ext y; simp only [PointConfig.pts_window, PointConfig.pts_insertPt, Set.mem_inter_iff,
        Set.mem_insert_iff]
      exact ⟨fun ⟨hy, hyM⟩ ↦ hy.elim Or.inl fun h ↦ Or.inr ⟨h, hyM⟩,
        fun h ↦ h.elim (fun heq ↦ ⟨Or.inl heq, heq ▸ hzM⟩) fun ⟨hy, hyM⟩ ↦ ⟨Or.inr hy, hyM⟩⟩
    rw [hwin, hawkesHENN_insertPt_zero μ Φ T hz]
  · have hwin : (ω.insertPt z).window (Set.univ ×ˢ Set.Icc 0 M) =
        ω.window (Set.univ ×ˢ Set.Icc 0 M) := by
      ext y; simp only [PointConfig.pts_window, PointConfig.pts_insertPt, Set.mem_inter_iff,
        Set.mem_insert_iff]
      exact ⟨fun ⟨hy, hyM⟩ ↦ ⟨hy.elim (fun heq ↦ absurd (heq ▸ hyM) hzM) id, hyM⟩,
        fun ⟨hy, hyM⟩ ↦ ⟨Or.inr hy, hyM⟩⟩
    rw [hwin]

private lemma finset_sum_pow_neg_cancel {n : ℕ} (i₀ : Fin n) (F : Finset (Fin n) → ℝ)
    (hF : ∀ J : Finset (Fin n), i₀ ∉ J → F (insert i₀ J) = F J) :
    ∑ J : Finset (Fin n), (-1 : ℝ) ^ (n - J.card) * F J = 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun J : Finset (Fin n) ↦ i₀ ∈ J)]
  have hpair : (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) ↦ i₀ ∈ J),
        (-1 : ℝ) ^ (n - J.card) * F J) =
      - ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) ↦ i₀ ∉ J),
        (-1 : ℝ) ^ (n - J.card) * F J := by
    rw [← Finset.sum_neg_distrib]; symm
    refine Finset.sum_bij (fun J _ ↦ insert i₀ J)
      (fun J _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i₀ J⟩)
      (fun J₁ hJ₁ J₂ hJ₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₁ hJ₂
        simpa [Finset.erase_insert hJ₁, Finset.erase_insert hJ₂] using
          congrArg (fun K ↦ K.erase i₀) heq)
      (fun J hJ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
        exact ⟨J.erase i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i₀ J⟩,
          Finset.insert_erase hJ⟩)
      (fun J hJ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
        have hle : (insert i₀ J).card ≤ n := by simpa using Finset.card_le_univ (insert i₀ J)
        have hexp : n - J.card = (n - (insert i₀ J).card) + 1 := by
          rw [Finset.card_insert_of_notMem hJ] at hle ⊢; omega
        rw [hF J hJ, hexp, pow_succ]; ring)
  rw [hpair, neg_add_cancel]

/-- Exact identification of the truncated pseudo-chaotic coefficient of `hawkesTruncH M μ Φ T`
with `hawkesPseudoChaosCoeff μ Φ T k` on all tuples in `rectTM T M` with distinct event times. -/
theorem pseudoChaosCoeffTM_hawkesTruncH_eq (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) (T : ℝ≥0)
    {k : ℕ} (hk : 1 ≤ k) {x : Fin k → SpaceX}
    (hrect : ∀ i, x i ∈ rectTM T M) (hinj : Function.Injective (fun i ↦ (x i).1)) :
    pseudoChaosCoeffTM T M k (hawkesTruncH M μ Φ T) x = hawkesPseudoChaosCoeff μ Φ T k x := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  by_cases hpos : ∀ i : Fin (m + 1), (0 : ℝ≥0) < (x i).1
  · rw [hawkesTruncH_eq_boundedCountingTM,
      pseudoChaosCoeffTM_boundedCountingTM_eq T M
        (fun s hs ω ↦ hawkesTruncLambda_window_Iio M μ Φ hs ω) hpos hrect hinj]
    let y := orderByTime x
    have hguard : (∀ i : Fin (m + 1), (0 : ℝ≥0) < (x i).1 ∧ (x i).1 ≤ T) ∧
        Function.Injective (fun i ↦ (x i).1) :=
      ⟨fun i ↦ ⟨hpos i, (mem_rectTM_iff.mp (hrect i)).1⟩, hinj⟩
    rw [hawkesPseudoChaosCoeff_succ, ite_eq_left_iff.mpr fun h ↦ absurd hguard h]
    dsimp only
    have hyT : (y (Fin.last m)).1 ≤ T := by
      dsimp only [y]; rw [orderByTime_eq_comp_perm, Function.comp_apply]
      exact (mem_rectTM_iff.mp (hrect _)).1
    have hcongr : (fun ω : ConfigX ↦ vanishingDensity T M ω *
          iterDiff (Fin.init y) (fun η ↦
            if ((y (Fin.last m)).2 : ℝ) ≤ hawkesTruncLambda M μ Φ (y (Fin.last m)).1 η
              then (1 : ℝ) else 0) ω) =
        fun ω ↦ vanishingDensity T M ω *
          ∑ J : Finset (Fin m), (-1 : ℝ) ^ (m - J.card) *
            if ((y (Fin.last m)).2 : ℝ) ≤
                hawkesLambda μ Φ (y (Fin.last m)).1 (addFinset (Fin.init y) J PointConfig.empty)
              then (1 : ℝ) else 0 := by
      funext ω
      by_cases h0 : canonN ω (rectTM T M) = 0
      · have hdisj : ω.pts ∩ rectTM T M = ∅ := by
          rwa [canonN_def, ω.toMeasure_apply (measurableSet_rectTM T M), ENat.toENNReal_eq_zero,
            Set.encard_eq_zero] at h0
        congr 1; rw [iterDiff_eq_sum_powerset]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        congr 1
        have hwin_eq :
            (addFinset (Fin.init y) J ω).window (Set.Iio (y (Fin.last m)).1 ×ˢ Set.Icc 0 M) =
            (addFinset (Fin.init y) J PointConfig.empty).window
              (Set.Iio (y (Fin.last m)).1 ×ˢ Set.Icc 0 M) := by
          ext z
          simp only [PointConfig.pts_window, addFinset_def, PointConfig.pts_union,
            PointConfig.pts_empty, Set.empty_union, Set.mem_inter_iff, Set.mem_union,
            Set.mem_prod, Set.mem_Iio, Set.mem_Icc, zero_le, true_and]
          exact ⟨fun ⟨hz, hzt, hzM⟩ ↦ ⟨hz.elim (fun hω ↦ False.elim (by
              have hzR : z ∈ ω.pts ∩ rectTM T M :=
                ⟨hω, mem_rectTM_iff.mpr ⟨hzt.le.trans hyT, hzM⟩⟩
              rw [hdisj] at hzR; exact hzR)) id, hzt, hzM⟩,
            fun ⟨hzJ, hzt, hzM⟩ ↦ ⟨Or.inr hzJ, hzt, hzM⟩⟩
        have hmark : ∀ z ∈ (addFinset (Fin.init y) J PointConfig.empty).pts,
            z.1 < (y (Fin.last m)).1 → z.2 ≤ M := fun z hz _ ↦ by
          simp only [addFinset_def, PointConfig.pts_union, PointConfig.pts_empty, Set.empty_union,
            Finset.coe_image, Set.mem_image, Finset.mem_coe, Fin.init_def] at hz
          rcases hz with ⟨a, _, rfl⟩
          dsimp only [y]; rw [orderByTime_eq_comp_perm, Function.comp_apply]
          exact (mem_rectTM_iff.mp (hrect _)).2
        rw [← hawkesTruncLambda_window_Iio_Icc, hwin_eq, hawkesTruncLambda_window_Iio_Icc,
          hawkesTruncLambda_eq_hawkesLambda_of_pts_mark_le μ Φ hmark]
      · rw [vanishingDensity_eq_zero_of_ne_zero h0, zero_mul, zero_mul]
    rw [hcongr, integral_mul_const, integral_vanishingDensity, one_mul]
  · push Not at hpos; obtain ⟨i₀, hi₀⟩ := hpos
    have hi0_eq : (x i₀).1 = 0 := le_antisymm hi₀ zero_le
    rw [hawkesPseudoChaosCoeff_succ,
      ite_eq_right_iff.mpr fun h ↦ absurd (h.1 i₀).1 (not_lt_of_ge hi₀), pseudoChaosCoeffTM_apply]
    have hiter0 : ∀ ω : ConfigX, iterDiff x (hawkesTruncH M μ Φ T) ω = 0 := fun ω ↦ by
      rw [iterDiff_eq_sum_powerset]
      exact finset_sum_pow_neg_cancel i₀ _ fun J _ ↦ by
        rw [addFinset_insert_eq_insertPt, hawkesTruncH_insertPt_zero M μ Φ T hi0_eq]
    simp_rw [hiter0, mul_zero]; exact integral_zero _ _

private lemma factorialIntTM_ae_eq_of_ae_eq (T M : ℝ≥0) (j : ℕ)
    {f g : (Fin j → SpaceX) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hae : f =ᵐ[rectMeasureTM T M j] g) :
    factorialIntTM T M j f =ᵐ[poissonP] factorialIntTM T M j g := by
  let G : (Fin j → SpaceX) × ConfigX → ℝ := fun p ↦ |f p.1 - g p.1|
  have hGm : Measurable G := continuous_abs.measurable.comp ((hf.sub hg).comp measurable_fst)
  have hae_prod : (fun p : (Fin j → SpaceX) × ConfigX ↦ G (p.1, addPoints p.1 p.2)) =ᵐ[
      (rectMeasureTM T M j).prod poissonP] 0 := by
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae] with p hp
    simp [G, hp]
  have hint_prod : Integrable (fun p : (Fin j → SpaceX) × ConfigX ↦ G (p.1, addPoints p.1 p.2))
      ((rectMeasureTM T M j).prod poissonP) := (integrable_zero _ _ _).congr hae_prod.symm
  obtain ⟨hint_abs, heq_abs⟩ := mecke_factorialIntTM T M j hGm hint_prod
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦ by
    rw [factorialIntTM_def]; exact tsum_nonneg fun _ ↦ abs_nonneg _) hint_abs).mp
    (by rw [heq_abs, ← integral_prod _ hint_prod, integral_eq_zero_of_ae hae_prod])
  filter_upwards [hae0] with ω hω
  classical
  have := (finite_distinctTuples_rectTM T M j ω).to_subtype
  have := Fintype.ofFinite (distinctTuples j (ω.pts ∩ rectTM T M))
  have hle : |factorialIntTM T M j f ω - factorialIntTM T M j g ω| ≤
      factorialIntTM T M j (fun x ↦ |f x - g x|) ω := by
    rw [← factorialIntTM_sub, factorialIntTM_def, factorialIntTM_def, tsum_fintype, tsum_fintype]
    exact Finset.abs_sum_le_sum_abs _ _
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hle.trans_eq hω) (abs_nonneg _)))

/-- The truncated Hawkes counting variable `hawkesTruncH M μ Φ T` admits a pseudo-chaotic
expansion with explicit coefficients `hawkesPseudoChaosCoeff μ Φ T` in $L^2(\mathbb{P})$. -/
theorem hawkesTruncH_pseudoChaoticExpansionTM (M : ℝ≥0) (μ : ℝ) {Φ : ℝ → ℝ}
    (hΦ : Measurable Φ) (T : ℝ≥0) :
    HasPseudoChaoticExpansionTM T M (hawkesTruncH M μ Φ T) (hawkesPseudoChaosCoeff μ Φ T) := by
  have hexp := hasPseudoChaoticExpansionTM_boundedCountingTM T M
    (measurable_hawkesTruncLambda_uncurry M μ hΦ)
    (fun s hs ω ↦ hawkesTruncLambda_window_rectTM M μ Φ hs ω)
  rw [← hawkesTruncH_eq_boundedCountingTM M μ Φ T, hasPseudoChaoticExpansionTM_iff] at hexp
  rw [hasPseudoChaoticExpansionTM_iff]
  refine ⟨hexp.1, fun k hk ↦ ⟨isSymmetricFun_hawkesPseudoChaosCoeff μ Φ T k,
      measurable_hawkesPseudoChaosCoeff μ hΦ T k, ?_⟩, ?_⟩
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
    exact MemLp.of_bound
      (measurable_hawkesPseudoChaosCoeff μ hΦ T (m + 1)).aestronglyMeasurable ((2 : ℝ) ^ m)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_hawkesPseudoChaosCoeff_le μ Φ T m x)
  · have hae_all : ∀ᵐ ω ∂poissonP, ∀ j : ℕ, 1 ≤ j →
        factorialIntTM T M j (pseudoChaosCoeffTM T M j (hawkesTruncH M μ Φ T)) ω =
          factorialIntTM T M j (hawkesPseudoChaosCoeff μ Φ T j) ω := by
      rw [ae_all_iff]; intro j
      by_cases hj : 1 ≤ j
      · have hje := factorialIntTM_ae_eq_of_ae_eq T M j
          (measurable_pseudoChaosCoeffTM T M j (measurable_hawkesTruncH M μ hΦ T))
          (measurable_hawkesPseudoChaosCoeff μ hΦ T j) (by
            filter_upwards [ae_rectMeasureTM_pos_and_injective_fst T M j] with x ⟨_, hrect, hinj⟩
            exact pseudoChaosCoeffTM_hawkesTruncH_eq M μ Φ T hj hrect hinj)
        filter_upwards [hje] with ω hω _; exact hω
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hj
    refine hexp.2.2.congr fun N ↦ eLpNorm_congr_ae ?_
    filter_upwards [hae_all] with ω hω
    congr 1; exact Finset.sum_congr rfl fun j hj ↦ by rw [hω j (Finset.mem_Icc.mp hj).1]

/-- Finite stabilization of the truncated pseudo-chaotic sum for `hawkesTruncH M μ Φ T` at every
configuration with pairwise distinct event times. -/
theorem hawkesTruncH_partialSum_eq_of_injOn (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) (T : ℝ≥0)
    {ω : ConfigX} (hdist : Set.InjOn Prod.fst ω.pts)
    {K : ℕ} (hK : (ω.pts ∩ rectTM T M).ncard ≤ K) :
    ∑ k ∈ Finset.Icc 1 K,
        (1 / (k.factorial : ℝ)) * factorialIntTM T M k (hawkesPseudoChaosCoeff μ Φ T k) ω =
      hawkesTruncH M μ Φ T ω := by
  have h0 : (∫ η, vanishingDensity T M η * hawkesTruncH M μ Φ T η ∂poissonP) = 0 := by
    rw [hawkesTruncH_eq_boundedCountingTM]
    simp_rw [vanishingDensity_mul_boundedCountingTM_eq_zero]; exact integral_zero _ _
  have hpart := pseudoChaosPartialSumTM_eq_of_window
    (fun η ↦ hawkesTruncH_window_rectTM M μ Φ le_rfl η) h0 ω hK
  rw [pseudoChaosPartialSumTM_apply] at hpart; rw [← hpart]
  refine Finset.sum_congr rfl fun k hk ↦ congrArg ((1 / (k.factorial : ℝ)) * ·) ?_
  rw [factorialIntTM_def, factorialIntTM_def]
  refine tsum_congr fun x ↦ (pseudoChaosCoeffTM_hawkesTruncH_eq M μ Φ T (Finset.mem_Icc.mp hk).1
    (fun i ↦ ((mem_distinctTuples_iff.mp x.2).2 ⟨i, rfl⟩).2)
    (fun i j hij ↦ (mem_distinctTuples_iff.mp x.2).1 (hdist
      ((mem_distinctTuples_iff.mp x.2).2 ⟨i, rfl⟩).1
      ((mem_distinctTuples_iff.mp x.2).2 ⟨j, rfl⟩).1 hij))).symm

/-- On $\Omega^M$ (where $\lambda^{\mathrm{ENN}}_t(\omega) < \infty$ on $[0, T]$), the full-space
factorial integral of `hawkesPseudoChaosCoeff` coincides with the truncated factorial integral on
`rectTM T M` for every `k ≥ 1`. -/
theorem factorialInt_hawkesPseudoChaosCoeff_eq_TM_of_mem_hawkesOmegaM {M : ℝ≥0} (μ : ℝ)
    (Φ : ℝ → ℝ) {T : ℝ≥0} {ω : ConfigX} (hω : ω ∈ hawkesOmegaM M μ Φ T)
    (hlam : ∀ t ≤ T, hawkesLambdaENN μ Φ t ω < ⊤) {k : ℕ} (hk : 1 ≤ k) :
    factorialInt k (hawkesPseudoChaosCoeff μ Φ T k) ω =
      factorialIntTM T M k (hawkesPseudoChaosCoeff μ Φ T k) ω := by
  rw [factorialInt_def, factorialIntTM_def]
  let inc : distinctTuples k (ω.pts ∩ rectTM T M) → distinctTuples k ω.pts := fun x ↦
    ⟨x.1, mem_distinctTuples_iff.mpr
      ⟨(mem_distinctTuples_iff.mp x.2).1, fun z hz ↦ ((mem_distinctTuples_iff.mp x.2).2 hz).1⟩⟩
  have hinc : Function.Injective inc := fun _ _ h ↦ Subtype.ext
    (congrArg (Subtype.val : distinctTuples k ω.pts → Fin k → SpaceX) h)
  refine (hinc.tsum_eq (f := fun x : distinctTuples k ω.pts ↦
    hawkesPseudoChaosCoeff μ Φ T k x.1) fun x hx ↦ ?_).symm
  by_contra hnot
  have hnot_rect : ¬ ∀ i : Fin k, x.1 i ∈ rectTM T M := fun hall ↦ hnot ⟨⟨x.1,
    mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp x.2).1, by
      rintro z ⟨i, rfl⟩
      exact ⟨(mem_distinctTuples_iff.mp x.2).2 ⟨i, rfl⟩, hall i⟩⟩⟩, Subtype.ext rfl⟩
  push Not at hnot_rect; obtain ⟨i₀, hi₀⟩ := hnot_rect
  rw [mem_rectTM_iff, not_and_or, not_le, not_le] at hi₀
  rcases hi₀ with hiT | hiM
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
    exact hx (by
      change hawkesPseudoChaosCoeff μ Φ T (m + 1) x.1 = 0
      rw [hawkesPseudoChaosCoeff_succ,
        ite_eq_right_iff.mpr fun h ↦ absurd (h.1 i₀).2 (not_le_of_gt hiT)])
  · exact hx (hawkesPseudoChaosCoeff_eq_zero_of_exists_gt_bound μ Φ T hω hlam hk
      (fun i ↦ (mem_distinctTuples_iff.mp x.2).2 ⟨i, rfl⟩) ⟨i₀, hiM⟩)

private lemma tendsto_hawkesPseudoChaos_of_mem_hawkesOmegaM {M : ℝ≥0} (μ : ℝ) (Φ : ℝ → ℝ)
    {T : ℝ≥0} {ω : ConfigX} (hω : ω ∈ hawkesOmegaM M μ Φ T)
    (hlam : ∀ t ≤ T, hawkesLambdaENN μ Φ t ω < ⊤) (hdist : Set.InjOn Prod.fst ω.pts) :
    (∃ K₀ : ℕ, ∀ K ≥ K₀,
      ∑ k ∈ Finset.Icc 1 K,
        (1 / (k.factorial : ℝ)) * factorialInt k (hawkesPseudoChaosCoeff μ Φ T k) ω =
      hawkesH μ Φ T ω) ∧
    Tendsto (fun K : ℕ ↦
      ∑ k ∈ Finset.Icc 1 K,
        (1 / (k.factorial : ℝ)) * factorialInt k (hawkesPseudoChaosCoeff μ Φ T k) ω)
      atTop (𝓝 (hawkesH μ Φ T ω)) := by
  have hstab : ∀ K ≥ (ω.pts ∩ rectTM T M).ncard,
      ∑ k ∈ Finset.Icc 1 K,
        (1 / (k.factorial : ℝ)) * factorialInt k (hawkesPseudoChaosCoeff μ Φ T k) ω =
      hawkesH μ Φ T ω := fun K hK ↦ by
    rw [Finset.sum_congr rfl fun k hk ↦ by
          rw [factorialInt_hawkesPseudoChaosCoeff_eq_TM_of_mem_hawkesOmegaM μ Φ hω hlam
            (Finset.mem_Icc.mp hk).1],
      hawkesTruncH_partialSum_eq_of_injOn M μ Φ T hdist hK,
      (hawkesTruncLambda_eq_hawkesLambda_of_mem_hawkesOmegaM hω hlam T le_rfl).2]
  exact ⟨⟨(ω.pts ∩ rectTM T M).ncard, hstab⟩,
    tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨(ω.pts ∩ rectTM T M).ncard, fun K hK ↦ (hstab K hK).symm⟩)⟩

/-- Almost-sure finitely stabilizing pseudo-chaotic expansion of `hawkesH μ Φ T` under an
integrable pathwise intensity supremum on `[0, T]`. -/
theorem ae_tendsto_hawkesPseudoChaos_of_integrable_iSup {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) (T : ℝ≥0)
    (hbdd : ∀ᵐ ω ∂poissonP,
      BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T ↦ hawkesLambda μ Φ t.1 ω))
    (hint : Integrable (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, hawkesLambda μ Φ t.1 ω) poissonP) :
    ∀ᵐ ω ∂poissonP,
      (∃ K₀ : ℕ, ∀ K ≥ K₀,
        ∑ k ∈ Finset.Icc 1 K,
          (1 / (k.factorial : ℝ)) * factorialInt k (hawkesPseudoChaosCoeff μ Φ T k) ω =
        hawkesH μ Φ T ω) ∧
      Tendsto (fun K : ℕ ↦
        ∑ k ∈ Finset.Icc 1 K,
          (1 / (k.factorial : ℝ)) * factorialInt k (hawkesPseudoChaosCoeff μ Φ T k) ω)
        atTop (𝓝 (hawkesH μ Φ T ω)) := by
  filter_upwards [ae_exists_hawkesOmegaM_of_integrable_iSup μ Φ T hbdd hint,
    ae_forall_hawkesLambdaENN_lt_top hμ hΦ, ae_poissonP_distinct_fst] with ω ⟨M, hM⟩ hlam hdist
  exact tendsto_hawkesPseudoChaos_of_mem_hawkesOmegaM μ Φ hM (fun t _ ↦ hlam t) hdist

/-- Almost-sure finitely stabilizing pseudo-chaotic expansion of `hawkesH μ Φ T` when `Φ` is
bounded on `[0, ∞)`. -/
theorem ae_tendsto_hawkesPseudoChaos {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ)
    {C : ℝ} (hΦC : ∀ u ≥ 0, Φ u ≤ C) (T : ℝ≥0) :
    ∀ᵐ ω ∂poissonP,
      (∃ K₀ : ℕ, ∀ K ≥ K₀,
        ∑ k ∈ Finset.Icc 1 K,
          (1 / (k.factorial : ℝ)) * factorialInt k (hawkesPseudoChaosCoeff μ Φ T k) ω =
        hawkesH μ Φ T ω) ∧
      Tendsto (fun K : ℕ ↦
        ∑ k ∈ Finset.Icc 1 K,
          (1 / (k.factorial : ℝ)) * factorialInt k (hawkesPseudoChaosCoeff μ Φ T k) ω)
        atTop (𝓝 (hawkesH μ Φ T ω)) := by
  filter_upwards [ae_exists_hawkesOmegaM_of_bound hμ hΦ hΦC T,
    ae_forall_hawkesLambdaENN_lt_top hμ hΦ, ae_poissonP_distinct_fst] with ω ⟨M, hM⟩ hlam hdist
  exact tendsto_hawkesPseudoChaos_of_mem_hawkesOmegaM μ Φ hM (fun t _ ↦ hlam t) hdist

/-- Explicit pseudo-chaotic expansion for linear Hawkes processes with bounded subcritical
excitation kernel `Φ` and baseline intensity `μ > 0`. -/
theorem theorem_explicitHawkes {μ : ℝ} (hμ : 0 < μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ)
    {C : ℝ} (hΦC : ∀ u ≥ 0, Φ u ≤ C) (T : ℝ≥0) :
    IsLinearHawkesProcess poissonP natFiltration μ Φ (hawkesH μ Φ) (hawkesLambda μ Φ) ∧
      (∀ k : ℕ, 1 ≤ k →
        IsSymmetricFun (hawkesPseudoChaosCoeff μ Φ T k) ∧
        Measurable (hawkesPseudoChaosCoeff μ Φ T k) ∧
        MemLp (hawkesPseudoChaosCoeff μ Φ T k) 2 (spaceMeasure k)) ∧
      (∀ M : ℝ≥0, μ ≤ (M : ℝ) →
        HasPseudoChaoticExpansionTM T M (hawkesTruncH M μ Φ T) (hawkesPseudoChaosCoeff μ Φ T)) ∧
      (∀ᵐ ω ∂poissonP,
        (∃ K₀ : ℕ, ∀ K ≥ K₀,
          ∑ k ∈ Finset.Icc 1 K,
            (1 / (k.factorial : ℝ)) * factorialInt k (hawkesPseudoChaosCoeff μ Φ T k) ω =
          hawkesH μ Φ T ω) ∧
        Tendsto (fun K : ℕ ↦
          ∑ k ∈ Finset.Icc 1 K,
            (1 / (k.factorial : ℝ)) * factorialInt k (hawkesPseudoChaosCoeff μ Φ T k) ω)
          atTop (𝓝 (hawkesH μ Φ T ω))) :=
  ⟨isLinearHawkesProcess_hawkesH hμ hΦ,
    fun k _ ↦ ⟨isSymmetricFun_hawkesPseudoChaosCoeff μ Φ T k,
      measurable_hawkesPseudoChaosCoeff μ hΦ.measurable T k,
      memLp_hawkesPseudoChaosCoeff_two hμ.le hΦ.measurable hΦ.nonneg hΦC T k⟩,
    fun M _ ↦ hawkesTruncH_pseudoChaoticExpansionTM M μ hΦ.measurable T,
    ae_tendsto_hawkesPseudoChaos hμ.le hΦ hΦC T⟩


end Papers.arxiv_2209_01972
