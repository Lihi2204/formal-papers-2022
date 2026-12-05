module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eustasio del Barrio, Alberto Gonzalez-Sanz,
Jean-Michel Loubes, Jonathan Niles-Weed, "An improved central limit theorem and fast convergence
rates for entropic transportation costs", arXiv:2204.09105 (v1), https://arxiv.org/abs/2204.09105
(SIAM Journal on Mathematics of Data Science, 2023, DOI: 10.1137/22m149260x). Original paper
copyright (c) 2022-2023 Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan
Niles-Weed, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied. See
README.md.
-/

public import Papers.arxiv_2204_09105.PotentialStability

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Sequences

/-!
# Fast Convergence Rates for Empirical Optimal Potentials (**Theorem 4.1**)

Formalization of **Theorem 4.1** (, `sinkhornFINAL.tex:596–606`,
`886–910`) of `arXiv:2204.09105v1`.

## Main declarations

- `Papers.arxiv_2204_09105.empirical_potential_smoothNorm_rate_of_lt`: general-$s$ ($d < 2 s$)
  empirical potential mean-squared $\mathcal{C}^s(\Omega)$ convergence rate on compact supports.
- `Papers.arxiv_2204_09105.empirical_potential_smoothNorm_rate`: **Theorem 4.1**
  (, one-sample and two-sample) across all compact supports
  $\Omega \subset \mathbb{R}^d$ with $(1 + D_\Omega)^{5(d + 1)}$.
- `Papers.arxiv_2204_09105.empirical_potential_smoothNorm_rate_diam_ge_one`: verbatim
  **Theorem 4.1** when $D_\Omega \ge 1$.

## Source correspondence

-  (`sinkhornFINAL.tex:596–606`, `886–910`):
  `empirical_potential_smoothNorm_rate_of_lt`, `empirical_potential_smoothNorm_rate`,
  `empirical_potential_smoothNorm_rate_diam_ge_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09105

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

private lemma empiricalMeasure_eq_fintype {α : Type*} [MeasurableSpace α] (x : ℕ → α) (n : ℕ) :
    TauCeti.Probability.empiricalMeasure x n =
      TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ x i) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [TauCeti.Probability.empiricalMeasure_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range _ (n + 1)).symm

private lemma holderSmoothNorm_mono_set {d : ℕ} (s : ℕ)
    {Ω K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hsub : Ω ⊆ K)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    holderSmoothNorm s Ω h ≤ holderSmoothNorm s K h := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · have hemp : holderSmoothNorm s (∅ : Set (EuclideanSpace ℝ (Fin d))) h = 0 := by
      simp [holderSmoothNorm_def, Analysis.smoothNormOn_def]
    rw [hemp]
    rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · simp [holderSmoothNorm_def, Analysis.smoothNormOn_def]
    · rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
      refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun α _ ↦ ?_
      rcases hK_ne with ⟨u₀, hu₀⟩
      exact (abs_nonneg _).trans (le_csSup (hK.image
        (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
          (hh.of_le (WithTop.coe_le_coe.2 le_top))).continuous.abs).bddAbove ⟨u₀, hu₀, rfl⟩)
  · rw [holderSmoothNorm_def, holderSmoothNorm_def, Analysis.smoothNormOn_def,
      Analysis.smoothNormOn_def]
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun α _ ↦ ?_
    exact csSup_le_csSup (hK.image
      (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
        (hh.of_le (WithTop.coe_le_coe.2 le_top))).continuous.abs).bddAbove
      (hΩ_ne.image _) (fun _ ⟨x, hx, heq⟩ ↦ ⟨x, hsub hx, heq⟩)

/-! ### 3. Measurability of `holderSmoothNorm` and **Theorem 4.1** (`Theorem_Potential`) -/

private lemma measurable_holderSmoothNorm_of_joint_continuous {d : ℕ} (s : ℕ) {T : Type*}
    [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {F : T → EuclideanSpace ℝ (Fin d) → ℝ} (hF_c : ∀ t, ContDiff ℝ s (F t))
    (hα_c : ∀ α : Fin d → ℕ, ∑ i, α i ≤ s →
      Continuous (fun p : T × EuclideanSpace ℝ (Fin d) ↦
        Analysis.euclideanPartialDeriv α (F p.1) p.2)) :
    Measurable (fun t : T ↦ holderSmoothNorm s Ω (F t)) := by
  let E := EuclideanSpace ℝ (Fin d)
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · have h0 : (fun t : T ↦ holderSmoothNorm s (∅ : Set E) (F t)) = fun _ ↦ 0 :=
      funext fun _ ↦ by simp [holderSmoothNorm_def, Analysis.smoothNormOn_def]
    rw [h0]; exact measurable_const
  · let _ : Nonempty Ω := hΩ_ne.to_subtype
    let u := TopologicalSpace.denseSeq Ω
    let z : ℕ → E := fun m ↦ (u m).1
    have hz_mem : ∀ m, z m ∈ Ω := fun m ↦ (u m).2
    have hsup_eq : ∀ {G : E → ℝ}, Continuous G →
        sSup ((fun x ↦ |G x|) '' Ω) = ⨆ m : ℕ, |G (z m)| := fun {G} hG ↦ by
      have hbdd : BddAbove (range fun m : ℕ ↦ |G (z m)|) := by
        refine ⟨sSup ((fun x ↦ |G x|) '' Ω), ?_⟩
        rintro _ ⟨m, rfl⟩
        exact le_csSup (hΩ.image hG.abs).bddAbove ⟨z m, hz_mem m, rfl⟩
      refine le_antisymm (csSup_le (hΩ_ne.image _) ?_)
        (ciSup_le fun m ↦ le_csSup (hΩ.image hG.abs).bddAbove ⟨z m, hz_mem m, rfl⟩)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨w_seq, hw_mem, hw_tend⟩ := mem_closure_iff_seq_limit.1
        (TopologicalSpace.denseRange_denseSeq Ω (⟨x, hx⟩ : Ω))
      choose idx_r hidx_r using fun r : ℕ ↦ hw_mem r
      have hz_t : Tendsto (fun r ↦ z (idx_r r)) atTop (𝓝 x) := by
        have heq : (fun r ↦ z (idx_r r)) = fun r ↦ (w_seq r).1 := funext fun r ↦
          congr_arg Subtype.val (hidx_r r)
        rw [heq]; exact continuous_subtype_val.continuousAt.tendsto.comp hw_tend
      exact le_of_tendsto (hG.abs.continuousAt.tendsto.comp hz_t)
        (Eventually.of_forall fun r ↦ le_ciSup hbdd (idx_r r))
    have hfn_eq : (fun t : T ↦ holderSmoothNorm s Ω (F t)) = fun t ↦
        ∑ k ∈ Finset.range (s + 1),
          ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
            (fun α : Fin d → ℕ ↦ ∑ i, α i = k),
            ⨆ m : ℕ, |Analysis.euclideanPartialDeriv α (F t) (z m)| := funext fun t ↦ by
      rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun α hα ↦ ?_
      have hαs : ∑ i, α i ≤ s := by
        rw [(Finset.mem_filter.1 hα).2]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      exact hsup_eq (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
        ((hF_c t).of_le (by exact_mod_cast (by omega : 0 + ∑ i, α i ≤ s)))).continuous
    rw [hfn_eq]
    refine Finset.measurable_sum _ fun k hk ↦ Finset.measurable_sum _ fun α hα ↦ ?_
    have hαs : ∑ i, α i ≤ s := by
      rw [(Finset.mem_filter.1 hα).2]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact Measurable.iSup fun m ↦
      ((hα_c α hαs).comp (continuous_id.prodMk continuous_const)).abs.measurable

/-- General-$s$ ($d < 2 s$) empirical potential mean-squared $\mathcal{C}^s(\Omega)$ convergence
rate on compact supports, underlying **Theorem 4.1** (,
`sinkhornFINAL.tex:596–606`, `886–910`). -/
theorem empirical_potential_smoothNorm_rate_of_lt {d s : ℕ} [NeZero d] (hds : d < 2 * s) :
    ∃ C_ds : ℝ, 0 < C_ds ∧
      ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
        {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω →
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q], P Ωᶜ = 0 → Q Ωᶜ = 0 →
      ∀ {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)},
      (∀ i, Measurable (X i)) → iIndepFun X μ → (∀ i, HasLaw (X i) P μ) →
      (∀ j, Measurable (Y j)) → iIndepFun Y μ → (∀ j, HasLaw (Y j) Q μ) →
      ∀ {f_star g_star : EuclideanSpace ℝ (Fin d) → ℝ},
      IsZeroMeanOptimalPotentialPair P Q f_star g_star →
      (∀ (n : ℕ) {fn gn : Ω₀ → EuclideanSpace ℝ (Fin d) → ℝ},
        (∀ᵐ ω ∂μ, IsZeroMeanOptimalPotentialPair
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _) Q (fn ω) (gn ω)) →
        Integrable (fun ω ↦ (holderSmoothNorm s Ω (fn ω - f_star)) ^ 2) μ ∧
        Integrable (fun ω ↦ (holderSmoothNorm s Ω (gn ω - g_star)) ^ 2) μ ∧
        ∫ ω, (holderSmoothNorm s Ω (fn ω - f_star)) ^ 2 ∂μ ≤
          C_ds * (1 + Metric.diam Ω) ^ (4 * s + d) * Real.exp (15 * Metric.diam Ω ^ 2) /
            ((n + 1 : ℕ) : ℝ) ∧
        ∫ ω, (holderSmoothNorm s Ω (gn ω - g_star)) ^ 2 ∂μ ≤
          C_ds * (1 + Metric.diam Ω) ^ (4 * s + d) * Real.exp (15 * Metric.diam Ω ^ 2) /
            ((n + 1 : ℕ) : ℝ)) ∧
      (∀ (n m : ℕ) {fnm gnm : Ω₀ → EuclideanSpace ℝ (Fin d) → ℝ},
        (∀ᵐ ω ∂μ, IsZeroMeanOptimalPotentialPair
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure _)
          (fnm ω) (gnm ω)) →
        Integrable (fun ω ↦ (holderSmoothNorm s Ω (fnm ω - f_star)) ^ 2) μ ∧
        Integrable (fun ω ↦ (holderSmoothNorm s Ω (gnm ω - g_star)) ^ 2) μ ∧
        ∫ ω, (holderSmoothNorm s Ω (fnm ω - f_star)) ^ 2 ∂μ ≤
          C_ds * (1 + Metric.diam Ω) ^ (4 * s + d) * Real.exp (15 * Metric.diam Ω ^ 2) /
            ((min (n + 1) (m + 1) : ℕ) : ℝ) ∧
        ∫ ω, (holderSmoothNorm s Ω (gnm ω - g_star)) ^ 2 ∂μ ≤
          C_ds * (1 + Metric.diam Ω) ^ (4 * s + d) * Real.exp (15 * Metric.diam Ω ^ 2) /
            ((min (n + 1) (m + 1) : ℕ) : ℝ)) := by
  obtain ⟨c_1s, hc1_pos, h1_det⟩ := zeroMean_holderSmoothNorm_diff_le (d := d) s
  obtain ⟨c_2s, hc2_pos, h2_det⟩ := zeroMean_holderSmoothNorm_diff_twoSample_le (d := d) s
  obtain ⟨C_emp, hCemp_pos, hemp_bd⟩ := integral_holderDualNorm_empirical_convex_sq_le (d := d) hds
  let K_tot : ℝ := 4 * max (c_1s ^ 2) c_2s * C_emp + 1
  refine ⟨K_tot, by dsimp only [K_tot]; positivity,
    fun {Ω₀} _ {μ} _ {Ω} hΩ {P Q} _ _ hPΩ hQΩ {X Y}
      hX_m hX_ind hX_law hY_m hY_ind hY_law {f_star g_star} hfg_star ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨_, _, hreg0⟩ := compact_potential_regularity (d := d) 0
  obtain ⟨hΩ_ne, hf_star_c, hg_star_c, -⟩ := hreg0 hΩ hPΩ hQΩ hfg_star.1
  obtain ⟨σP, hP_sub⟩ := isEuclideanSubgaussian_of_compact_support hΩ hPΩ
  obtain ⟨σQ, hQ_sub⟩ := isEuclideanSubgaussian_of_compact_support hΩ hQΩ
  -- Closed convex hull `K = closure (convexHull ℝ Ω)`
  let K : Set E := closure (convexHull ℝ Ω)
  have hsub_K : Ω ⊆ K := (subset_convexHull ℝ Ω).trans subset_closure
  have hch_bdd : Bornology.IsBounded (convexHull ℝ Ω) := by
    rcases hΩ_ne with ⟨u₀, hu₀⟩
    exact (Metric.isBounded_closedBall (x := u₀) (r := Metric.diam Ω)).subset
      (convexHull_min (fun q hq ↦ Metric.mem_closedBall.2
        (Metric.dist_le_diam_of_mem hΩ.isBounded hq hu₀)) (convex_closedBall u₀ (Metric.diam Ω)))
  have hK_comp : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hch_bdd.closure
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ Ω).closure
  have hK_ne : K.Nonempty := hΩ_ne.mono hsub_K
  have hPKc : P Kᶜ = 0 := measure_mono_null (compl_subset_compl.2 hsub_K) hPΩ
  have hQKc : Q Kᶜ = 0 := measure_mono_null (compl_subset_compl.2 hsub_K) hQΩ
  have hdiam_K : Metric.diam K = Metric.diam Ω := by
    rw [Metric.diam_closure]
    refine le_antisymm (Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun u hu v hv ↦ ?_)
      (Metric.diam_mono (subset_convexHull ℝ Ω) hch_bdd)
    have h1 : ∀ w ∈ convexHull ℝ Ω, ∀ z ∈ Ω, ‖w - z‖ ≤ Metric.diam Ω := fun w hw z hz ↦ by
      have hsub : Ω ⊆ Metric.closedBall z (Metric.diam Ω) := fun q hq ↦
        Metric.mem_closedBall.2 (Metric.dist_le_diam_of_mem hΩ.isBounded hq hz)
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        convexHull_min hsub (convex_closedBall z (Metric.diam Ω)) hw
    have hsub2 : Ω ⊆ Metric.closedBall u (Metric.diam Ω) := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h1 u hu z hz
    have hv_b := convexHull_min hsub2 (convex_closedBall u (Metric.diam Ω)) hv
    rw [Metric.mem_closedBall, dist_comm] at hv_b; exact hv_b
  let D := Metric.diam Ω
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have hpow_comb : (1 + D ^ d) * (1 + D) ^ (4 * s) ≤ 2 * (1 + D) ^ (4 * s + d) := by
    have h1 : 1 ≤ (1 + D) ^ d := one_le_pow₀ (by linarith)
    have h2 : D ^ d ≤ (1 + D) ^ d := pow_le_pow_left₀ hD_nn (by linarith) d
    calc (1 + D ^ d) * (1 + D) ^ (4 * s)
      _ ≤ (2 * (1 + D) ^ d) * (1 + D) ^ (4 * s) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * (1 + D) ^ (4 * s + d) := by rw [pow_add]; ring
  -- Almost-sure support of empirical measures on `Ω`
  obtain ⟨_, _, hemp_reg⟩ := empirical_compact_potential_regularity (d := d) 0
  have hae_supp := hemp_reg hΩ hPΩ hQΩ hX_m hX_law hY_m hY_law
  refine ⟨fun n {fn gn} hae_opt ↦ ?_, fun n m {fnm gnm} hae_opt ↦ ?_⟩
  · -- One-sample measurability via `zeroMeanPotentialLeft / Right`
    let F_1 : (Fin (n + 1) → E) → E → ℝ := fun w ↦
      zeroMeanPotentialLeft (TauCeti.Probability.empiricalMeasureOfFintype w : Measure E) Q - f_star
    let G_1 : (Fin (n + 1) → E) → E → ℝ := fun w ↦
      zeroMeanPotentialRight
        (TauCeti.Probability.empiricalMeasureOfFintype w : Measure E) Q - g_star
    have hm_F1 : Measurable (fun ω ↦ holderSmoothNorm s Ω (F_1 (fun i : Fin (n + 1) ↦ X i ω))) := by
      refine (measurable_holderSmoothNorm_of_joint_continuous s hΩ (F := F_1)
        (fun w ↦ ((zeroMeanPotentialPair_spec
          (isEuclideanSubgaussian_empiricalMeasureOfFintype w) hQ_sub).1.sub hf_star_c).of_le
          (WithTop.coe_le_coe.2 le_top)) (fun α _ ↦ ?_)).comp
        (Measurable.of_eval fun i : Fin (n + 1) ↦ hX_m i)
      obtain ⟨hc_α, -⟩ := continuous_partialDeriv_zeroMeanPotential_oneSample
        (κ := Fin (n + 1)) hQ_sub α
      have hpop_α := (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
        (hf_star_c.of_le (WithTop.coe_le_coe.2 le_top))).continuous
      have heq : (fun p : (Fin (n + 1) → E) × E ↦ Analysis.euclideanPartialDeriv α (F_1 p.1) p.2) =
          fun p ↦ Analysis.euclideanPartialDeriv α
            (zeroMeanPotentialLeft
              (TauCeti.Probability.empiricalMeasureOfFintype p.1 : Measure E) Q) p.2 -
            Analysis.euclideanPartialDeriv α f_star p.2 :=
        funext fun p ↦ by
          rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
            Analysis.euclideanPartialDeriv_def,
            iteratedFDeriv_sub_apply
              ((zeroMeanPotentialPair_spec
                (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1) hQ_sub).1.contDiffAt.of_le
                (WithTop.coe_le_coe.2 le_top))
              (hf_star_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
            sub_apply]
      rw [heq]; exact hc_α.sub (hpop_α.comp continuous_snd)
    have hm_G1 : Measurable (fun ω ↦ holderSmoothNorm s Ω (G_1 (fun i : Fin (n + 1) ↦ X i ω))) := by
      refine (measurable_holderSmoothNorm_of_joint_continuous s hΩ (F := G_1)
        (fun w ↦ ((zeroMeanPotentialPair_spec
          (isEuclideanSubgaussian_empiricalMeasureOfFintype w) hQ_sub).2.1.sub hg_star_c).of_le
          (WithTop.coe_le_coe.2 le_top)) (fun α _ ↦ ?_)).comp
        (Measurable.of_eval fun i : Fin (n + 1) ↦ hX_m i)
      obtain ⟨-, hc_α⟩ := continuous_partialDeriv_zeroMeanPotential_oneSample
        (κ := Fin (n + 1)) hQ_sub α
      have hpop_α := (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
        (hg_star_c.of_le (WithTop.coe_le_coe.2 le_top))).continuous
      have heq : (fun p : (Fin (n + 1) → E) × E ↦ Analysis.euclideanPartialDeriv α (G_1 p.1) p.2) =
          fun p ↦ Analysis.euclideanPartialDeriv α
            (zeroMeanPotentialRight
              (TauCeti.Probability.empiricalMeasureOfFintype p.1 : Measure E) Q) p.2 -
            Analysis.euclideanPartialDeriv α g_star p.2 :=
        funext fun p ↦ by
          rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
            Analysis.euclideanPartialDeriv_def,
            iteratedFDeriv_sub_apply
              ((zeroMeanPotentialPair_spec
                (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1) hQ_sub).2.1.contDiffAt.of_le
                (WithTop.coe_le_coe.2 le_top))
              (hg_star_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
            sub_apply]
      rw [heq]; exact hc_α.sub (hpop_α.comp continuous_snd)
    obtain ⟨hdual_int, hdual_bd⟩ := hemp_bd hK_comp hK_conv hK_ne hPKc hX_m hX_ind hX_law n
    rw [hdiam_K] at hdual_bd
    have hae_all : ∀ᵐ ω ∂μ,
        let w := fun i : Fin (n + 1) ↦ X i ω;
        let Pn := (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E);
        fn ω = zeroMeanPotentialLeft Pn Q ∧
        gn ω = zeroMeanPotentialRight Pn Q ∧
        (holderSmoothNorm s Ω (F_1 w)) ^ 2 ≤
          c_1s ^ 2 * (1 + D) ^ (4 * s) * Real.exp (15 * D ^ 2) *
            (holderDualNorm s K P Pn) ^ 2 ∧
        (holderSmoothNorm s Ω (G_1 w)) ^ 2 ≤
          c_1s ^ 2 * (1 + D) ^ (4 * s) * Real.exp (15 * D ^ 2) *
            (holderDualNorm s K P Pn) ^ 2 := by
      filter_upwards [hae_supp, hae_opt] with ω hsupp hopt_ω
      obtain ⟨hPnΩ, -, -⟩ := hsupp n 0
      have hPnKc : (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Kᶜ = 0 :=
        measure_mono_null (compl_subset_compl.2 hsub_K) hPnΩ
      obtain ⟨_, hPn_sub⟩ : ∃ σ, IsEuclideanSubgaussian σ
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) := by
        rw [empiricalMeasure_eq_fintype]
        exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i ω)⟩
      obtain ⟨hfn_sm, hgn_sm, hzm_can, _, huniq⟩ := zeroMeanPotentialPair_spec hPn_sub hQ_sub
      obtain ⟨hf_eq, hg_eq⟩ := huniq (fn ω) (gn ω) hopt_ω
      have hdet_K := h1_det hK_comp hPKc hQKc hPnKc hfg_star hzm_can
      rw [hdiam_K] at hdet_K
      have hsq_K := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdet_K 2
      rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, mul_pow,
        ← pow_mul, show 2 * s * 2 = 4 * s by omega,
        sq (Real.exp _), ← Real.exp_add,
        show (15 / 2 : ℝ) * D ^ 2 + (15 / 2 : ℝ) * D ^ 2 = 15 * D ^ 2 by ring] at hsq_K
      have hmon_f := holderSmoothNorm_mono_set s hK_comp hsub_K (hfn_sm.sub hf_star_c)
      have hmon_g := holderSmoothNorm_mono_set s hK_comp hsub_K (hgn_sm.sub hg_star_c)
      have hnf_nn : 0 ≤ holderSmoothNorm s Ω
          (zeroMeanPotentialLeft
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q - f_star) := by
        rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
        refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun α _ ↦ ?_
        rcases hΩ_ne with ⟨u₀, hu₀⟩
        exact (abs_nonneg _).trans (le_csSup (hΩ.image
          (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
            ((hfn_sm.sub hf_star_c).of_le (WithTop.coe_le_coe.2 le_top))).continuous.abs).bddAbove
          ⟨u₀, hu₀, rfl⟩)
      have hng_nn : 0 ≤ holderSmoothNorm s Ω
          (zeroMeanPotentialRight
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q - g_star) := by
        rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
        refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun α _ ↦ ?_
        rcases hΩ_ne with ⟨u₀, hu₀⟩
        exact (abs_nonneg _).trans (le_csSup (hΩ.image
          (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
            ((hgn_sm.sub hg_star_c).of_le (WithTop.coe_le_coe.2 le_top))).continuous.abs).bddAbove
          ⟨u₀, hu₀, rfl⟩)
      have hF1_eq : F_1 (fun i : Fin (n + 1) ↦ X i ω) =
          zeroMeanPotentialLeft
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q - f_star := by
        dsimp only [F_1]; rw [empiricalMeasure_eq_fintype]
      have hG1_eq : G_1 (fun i : Fin (n + 1) ↦ X i ω) =
          zeroMeanPotentialRight
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q - g_star := by
        dsimp only [G_1]; rw [empiricalMeasure_eq_fintype]
      refine ⟨hf_eq, hg_eq, ?_, ?_⟩
      · rw [hF1_eq]
        exact (pow_le_pow_left₀ hnf_nn hmon_f 2).trans
          ((le_add_of_nonneg_right (sq_nonneg _)).trans hsq_K)
      · rw [hG1_eq]
        exact (pow_le_pow_left₀ hng_nn hmon_g 2).trans
          ((le_add_of_nonneg_left (sq_nonneg _)).trans hsq_K)
    let C_fac := c_1s ^ 2 * (1 + D) ^ (4 * s) * Real.exp (15 * D ^ 2)
    have hint_F1 : Integrable (fun ω ↦ (holderSmoothNorm s Ω
        (F_1 (fun i : Fin (n + 1) ↦ X i ω))) ^ 2) μ :=
      (hdual_int.const_mul C_fac).mono' (hm_F1.pow_const 2).aestronglyMeasurable
        (hae_all.mono fun ω h ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h.2.2.1)
    have hint_G1 : Integrable (fun ω ↦ (holderSmoothNorm s Ω
        (G_1 (fun i : Fin (n + 1) ↦ X i ω))) ^ 2) μ :=
      (hdual_int.const_mul C_fac).mono' (hm_G1.pow_const 2).aestronglyMeasurable
        (hae_all.mono fun ω h ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h.2.2.2)
    have hae_eq_f : (fun ω ↦ (holderSmoothNorm s Ω (fn ω - f_star)) ^ 2) =ᵐ[μ]
        fun ω ↦ (holderSmoothNorm s Ω (F_1 (fun i : Fin (n + 1) ↦ X i ω))) ^ 2 :=
      hae_all.mono fun ω h ↦ by
        dsimp only [F_1]; rw [h.1, empiricalMeasure_eq_fintype]
    have hae_eq_g : (fun ω ↦ (holderSmoothNorm s Ω (gn ω - g_star)) ^ 2) =ᵐ[μ]
        fun ω ↦ (holderSmoothNorm s Ω (G_1 (fun i : Fin (n + 1) ↦ X i ω))) ^ 2 :=
      hae_all.mono fun ω h ↦ by
        dsimp only [G_1]; rw [h.2.1, empiricalMeasure_eq_fintype]
    have hfin_rate : C_fac * (C_emp * (1 + D ^ d) / ((n + 1 : ℕ) : ℝ)) ≤
        K_tot * (1 + D) ^ (4 * s + d) * Real.exp (15 * D ^ 2) / ((n + 1 : ℕ) : ℝ) := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      dsimp only [C_fac, K_tot]
      have hc1_le : c_1s ^ 2 ≤ max (c_1s ^ 2) c_2s := le_max_left _ _
      calc c_1s ^ 2 * (1 + D) ^ (4 * s) * Real.exp (15 * D ^ 2) * (C_emp * (1 + D ^ d))
        _ = (c_1s ^ 2 * C_emp * Real.exp (15 * D ^ 2)) * ((1 + D ^ d) * (1 + D) ^ (4 * s)) := by
            ring
        _ ≤ (max (c_1s ^ 2) c_2s * C_emp * Real.exp (15 * D ^ 2)) *
              (2 * (1 + D) ^ (4 * s + d)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hc1_le hCemp_pos.le) (Real.exp_nonneg _))
              hpow_comb (by positivity) (by positivity)
        _ = (2 * max (c_1s ^ 2) c_2s * C_emp) *
              ((1 + D) ^ (4 * s + d) * Real.exp (15 * D ^ 2)) := by ring
        _ ≤ (4 * max (c_1s ^ 2) c_2s * C_emp + 1) *
              (1 + D) ^ (4 * s + d) * Real.exp (15 * D ^ 2) := by
            have : 0 ≤ (1 + D) ^ (4 * s + d) * Real.exp (15 * D ^ 2) := by positivity
            have : 0 ≤ max (c_1s ^ 2) c_2s * C_emp := by positivity
            nlinarith
    refine ⟨hint_F1.congr hae_eq_f.symm, hint_G1.congr hae_eq_g.symm, ?_, ?_⟩
    · rw [integral_congr_ae hae_eq_f]
      exact (integral_mono_ae hint_F1 (hdual_int.const_mul C_fac)
        (hae_all.mono fun ω h ↦ h.2.2.1)).trans
        ((integral_const_mul C_fac _).le.trans
          ((mul_le_mul_of_nonneg_left hdual_bd (by dsimp only [C_fac]; positivity)).trans
            hfin_rate))
    · rw [integral_congr_ae hae_eq_g]
      exact (integral_mono_ae hint_G1 (hdual_int.const_mul C_fac)
        (hae_all.mono fun ω h ↦ h.2.2.2)).trans
        ((integral_const_mul C_fac _).le.trans
          ((mul_le_mul_of_nonneg_left hdual_bd (by dsimp only [C_fac]; positivity)).trans
            hfin_rate))
  · -- Two-sample case
    let F_2 : ((Fin (n + 1) → E) × (Fin (m + 1) → E)) → E → ℝ := fun uv ↦
      zeroMeanPotentialLeft
        (TauCeti.Probability.empiricalMeasureOfFintype uv.1 : Measure E)
        (TauCeti.Probability.empiricalMeasureOfFintype uv.2 : Measure E) - f_star
    let G_2 : ((Fin (n + 1) → E) × (Fin (m + 1) → E)) → E → ℝ := fun uv ↦
      zeroMeanPotentialRight
        (TauCeti.Probability.empiricalMeasureOfFintype uv.1 : Measure E)
        (TauCeti.Probability.empiricalMeasureOfFintype uv.2 : Measure E) - g_star
    have hm_pair : Measurable (fun ω ↦
        ((fun i : Fin (n + 1) ↦ X i ω), (fun j : Fin (m + 1) ↦ Y j ω))) :=
      (Measurable.of_eval fun i : Fin (n + 1) ↦ hX_m i).prodMk
        (Measurable.of_eval fun j : Fin (m + 1) ↦ hY_m j)
    have hm_F2 : Measurable (fun ω ↦ holderSmoothNorm s Ω
        (F_2 ((fun i : Fin (n + 1) ↦ X i ω), (fun j : Fin (m + 1) ↦ Y j ω)))) := by
      refine (measurable_holderSmoothNorm_of_joint_continuous s hΩ (F := F_2)
        (fun uv ↦ ((zeroMeanPotentialPair_spec
          (isEuclideanSubgaussian_empiricalMeasureOfFintype uv.1)
          (isEuclideanSubgaussian_empiricalMeasureOfFintype uv.2)).1.sub hf_star_c).of_le
          (WithTop.coe_le_coe.2 le_top)) (fun α _ ↦ ?_)).comp hm_pair
      obtain ⟨hc_α, -⟩ := continuous_partialDeriv_zeroMeanPotential_twoSample (d := d)
        (κ := Fin (n + 1)) (ι := Fin (m + 1)) α
      have hpop_α := (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
        (hf_star_c.of_le (WithTop.coe_le_coe.2 le_top))).continuous
      have heq : (fun p : ((Fin (n + 1) → E) × (Fin (m + 1) → E)) × E ↦
          Analysis.euclideanPartialDeriv α (F_2 p.1) p.2) =
          fun p ↦ Analysis.euclideanPartialDeriv α
            (zeroMeanPotentialLeft
              (TauCeti.Probability.empiricalMeasureOfFintype p.1.1 : Measure E)
              (TauCeti.Probability.empiricalMeasureOfFintype p.1.2 : Measure E)) p.2 -
            Analysis.euclideanPartialDeriv α f_star p.2 :=
        funext fun p ↦ by
          rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
            Analysis.euclideanPartialDeriv_def,
            iteratedFDeriv_sub_apply
              ((zeroMeanPotentialPair_spec
                (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1.1)
                (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1.2)).1.contDiffAt.of_le
                (WithTop.coe_le_coe.2 le_top))
              (hf_star_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
            sub_apply]
      rw [heq]; exact hc_α.sub (hpop_α.comp continuous_snd)
    have hm_G2 : Measurable (fun ω ↦ holderSmoothNorm s Ω
        (G_2 ((fun i : Fin (n + 1) ↦ X i ω), (fun j : Fin (m + 1) ↦ Y j ω)))) := by
      refine (measurable_holderSmoothNorm_of_joint_continuous s hΩ (F := G_2)
        (fun uv ↦ ((zeroMeanPotentialPair_spec
          (isEuclideanSubgaussian_empiricalMeasureOfFintype uv.1)
          (isEuclideanSubgaussian_empiricalMeasureOfFintype uv.2)).2.1.sub hg_star_c).of_le
          (WithTop.coe_le_coe.2 le_top)) (fun α _ ↦ ?_)).comp hm_pair
      obtain ⟨-, hc_α⟩ := continuous_partialDeriv_zeroMeanPotential_twoSample (d := d)
        (κ := Fin (n + 1)) (ι := Fin (m + 1)) α
      have hpop_α := (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
        (hg_star_c.of_le (WithTop.coe_le_coe.2 le_top))).continuous
      have heq : (fun p : ((Fin (n + 1) → E) × (Fin (m + 1) → E)) × E ↦
          Analysis.euclideanPartialDeriv α (G_2 p.1) p.2) =
          fun p ↦ Analysis.euclideanPartialDeriv α
            (zeroMeanPotentialRight
              (TauCeti.Probability.empiricalMeasureOfFintype p.1.1 : Measure E)
              (TauCeti.Probability.empiricalMeasureOfFintype p.1.2 : Measure E)) p.2 -
            Analysis.euclideanPartialDeriv α g_star p.2 :=
        funext fun p ↦ by
          rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
            Analysis.euclideanPartialDeriv_def,
            iteratedFDeriv_sub_apply
              ((zeroMeanPotentialPair_spec
                (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1.1)
                (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1.2)).2.1.contDiffAt.of_le
                (WithTop.coe_le_coe.2 le_top))
              (hg_star_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
            sub_apply]
      rw [heq]; exact hc_α.sub (hpop_α.comp continuous_snd)
    obtain ⟨hdualP_int, hdualP_bd⟩ := hemp_bd hK_comp hK_conv hK_ne hPKc hX_m hX_ind hX_law n
    obtain ⟨hdualQ_int, hdualQ_bd⟩ := hemp_bd hK_comp hK_conv hK_ne hQKc hY_m hY_ind hY_law m
    rw [hdiam_K] at hdualP_bd hdualQ_bd
    have hae_all : ∀ᵐ ω ∂μ,
        let uv := ((fun i : Fin (n + 1) ↦ X i ω), (fun j : Fin (m + 1) ↦ Y j ω));
        let Pn := (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E);
        let Qm := (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E);
        fnm ω = zeroMeanPotentialLeft Pn Qm ∧
        gnm ω = zeroMeanPotentialRight Pn Qm ∧
        (holderSmoothNorm s Ω (F_2 uv)) ^ 2 ≤
          c_2s * (1 + D) ^ (4 * s) * Real.exp (15 * D ^ 2) *
            ((holderDualNorm s K P Pn) ^ 2 + (holderDualNorm s K Q Qm) ^ 2) ∧
        (holderSmoothNorm s Ω (G_2 uv)) ^ 2 ≤
          c_2s * (1 + D) ^ (4 * s) * Real.exp (15 * D ^ 2) *
            ((holderDualNorm s K P Pn) ^ 2 + (holderDualNorm s K Q Qm) ^ 2) := by
      filter_upwards [hae_supp, hae_opt] with ω hsupp hopt_ω
      obtain ⟨hPnΩ, hQmΩ, -⟩ := hsupp n m
      have hPnKc : (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Kᶜ = 0 :=
        measure_mono_null (compl_subset_compl.2 hsub_K) hPnΩ
      have hQmKc : (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) Kᶜ = 0 :=
        measure_mono_null (compl_subset_compl.2 hsub_K) hQmΩ
      obtain ⟨_, hPn_sub⟩ : ∃ σ, IsEuclideanSubgaussian σ
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) := by
        rw [empiricalMeasure_eq_fintype]
        exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i ω)⟩
      obtain ⟨_, hQm_sub⟩ : ∃ σ, IsEuclideanSubgaussian σ
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) := by
        rw [empiricalMeasure_eq_fintype]
        exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun j : Fin (m + 1) ↦ Y j ω)⟩
      obtain ⟨hfnm_sm, hgnm_sm, hzm_can, _, huniq⟩ := zeroMeanPotentialPair_spec hPn_sub hQm_sub
      obtain ⟨hf_eq, hg_eq⟩ := huniq (fnm ω) (gnm ω) hopt_ω
      obtain ⟨hK_f, hK_g⟩ := h2_det hK_comp hPKc hQKc hPnKc hQmKc hfg_star hzm_can
      rw [hdiam_K] at hK_f hK_g
      have hmon_f := holderSmoothNorm_mono_set s hK_comp hsub_K (hfnm_sm.sub hf_star_c)
      have hmon_g := holderSmoothNorm_mono_set s hK_comp hsub_K (hgnm_sm.sub hg_star_c)
      have hnf_nn : 0 ≤ holderSmoothNorm s Ω
          (zeroMeanPotentialLeft
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
            (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) - f_star) := by
        rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
        refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun α _ ↦ ?_
        rcases hΩ_ne with ⟨u₀, hu₀⟩
        exact (abs_nonneg _).trans (le_csSup (hΩ.image
          (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
            ((hfnm_sm.sub hf_star_c).of_le (WithTop.coe_le_coe.2 le_top))).continuous.abs).bddAbove
          ⟨u₀, hu₀, rfl⟩)
      have hng_nn : 0 ≤ holderSmoothNorm s Ω
          (zeroMeanPotentialRight
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
            (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) - g_star) := by
        rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
        refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun α _ ↦ ?_
        rcases hΩ_ne with ⟨u₀, hu₀⟩
        exact (abs_nonneg _).trans (le_csSup (hΩ.image
          (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
            ((hgnm_sm.sub hg_star_c).of_le (WithTop.coe_le_coe.2 le_top))).continuous.abs).bddAbove
          ⟨u₀, hu₀, rfl⟩)
      have hF2_eq : F_2 ((fun i : Fin (n + 1) ↦ X i ω), (fun j : Fin (m + 1) ↦ Y j ω)) =
          zeroMeanPotentialLeft
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
            (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) - f_star := by
        dsimp only [F_2]; rw [empiricalMeasure_eq_fintype, empiricalMeasure_eq_fintype]
      have hG2_eq : G_2 ((fun i : Fin (n + 1) ↦ X i ω), (fun j : Fin (m + 1) ↦ Y j ω)) =
          zeroMeanPotentialRight
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
            (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) - g_star := by
        dsimp only [G_2]; rw [empiricalMeasure_eq_fintype, empiricalMeasure_eq_fintype]
      exact ⟨hf_eq, hg_eq,
        by rw [hF2_eq]; exact (pow_le_pow_left₀ hnf_nn hmon_f 2).trans hK_f,
        by rw [hG2_eq]; exact (pow_le_pow_left₀ hng_nn hmon_g 2).trans hK_g⟩
    let C_fac2 := c_2s * (1 + D) ^ (4 * s) * Real.exp (15 * D ^ 2)
    have hsum_dual_int := (hdualP_int.add hdualQ_int).const_mul C_fac2
    have hint_F2 : Integrable (fun ω ↦ (holderSmoothNorm s Ω
        (F_2 ((fun i : Fin (n + 1) ↦ X i ω), (fun j : Fin (m + 1) ↦ Y j ω)))) ^ 2) μ :=
      hsum_dual_int.mono' (hm_F2.pow_const 2).aestronglyMeasurable
        (hae_all.mono fun ω h ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h.2.2.1)
    have hint_G2 : Integrable (fun ω ↦ (holderSmoothNorm s Ω
        (G_2 ((fun i : Fin (n + 1) ↦ X i ω), (fun j : Fin (m + 1) ↦ Y j ω)))) ^ 2) μ :=
      hsum_dual_int.mono' (hm_G2.pow_const 2).aestronglyMeasurable
        (hae_all.mono fun ω h ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h.2.2.2)
    have hae_eq_f : (fun ω ↦ (holderSmoothNorm s Ω (fnm ω - f_star)) ^ 2) =ᵐ[μ]
        fun ω ↦ (holderSmoothNorm s Ω
          (F_2 ((fun i : Fin (n + 1) ↦ X i ω), (fun j : Fin (m + 1) ↦ Y j ω)))) ^ 2 :=
      hae_all.mono fun ω h ↦ by
        dsimp only [F_2]; rw [h.1, empiricalMeasure_eq_fintype, empiricalMeasure_eq_fintype]
    have hae_eq_g : (fun ω ↦ (holderSmoothNorm s Ω (gnm ω - g_star)) ^ 2) =ᵐ[μ]
        fun ω ↦ (holderSmoothNorm s Ω
          (G_2 ((fun i : Fin (n + 1) ↦ X i ω), (fun j : Fin (m + 1) ↦ Y j ω)))) ^ 2 :=
      hae_all.mono fun ω h ↦ by
        dsimp only [G_2]; rw [h.2.1, empiricalMeasure_eq_fintype, empiricalMeasure_eq_fintype]
    have hmin_pos : (0 : ℝ) < ((min (n + 1) (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast lt_min (Nat.succ_pos n) (Nat.succ_pos m)
    have hsum_nm : C_emp * (1 + D ^ d) / ((n + 1 : ℕ) : ℝ) +
        C_emp * (1 + D ^ d) / ((m + 1 : ℕ) : ℝ) ≤
        2 * C_emp * (1 + D ^ d) / ((min (n + 1) (m + 1) : ℕ) : ℝ) := by
      have hn_le : C_emp * (1 + D ^ d) / ((n + 1 : ℕ) : ℝ) ≤
          C_emp * (1 + D ^ d) / ((min (n + 1) (m + 1) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hmin_pos
          (by exact_mod_cast min_le_left (n + 1) (m + 1))
      have hm_le : C_emp * (1 + D ^ d) / ((m + 1 : ℕ) : ℝ) ≤
          C_emp * (1 + D ^ d) / ((min (n + 1) (m + 1) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hmin_pos
          (by exact_mod_cast min_le_right (n + 1) (m + 1))
      linarith [show C_emp * (1 + D ^ d) / ((min (n + 1) (m + 1) : ℕ) : ℝ) +
          C_emp * (1 + D ^ d) / ((min (n + 1) (m + 1) : ℕ) : ℝ) =
        2 * C_emp * (1 + D ^ d) / ((min (n + 1) (m + 1) : ℕ) : ℝ) by ring]
    have hfin_rate2 : C_fac2 * (2 * C_emp * (1 + D ^ d) / ((min (n + 1) (m + 1) : ℕ) : ℝ)) ≤
        K_tot * (1 + D) ^ (4 * s + d) * Real.exp (15 * D ^ 2) /
          ((min (n + 1) (m + 1) : ℕ) : ℝ) := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hmin_pos.le
      dsimp only [C_fac2, K_tot]
      have hc2_le : c_2s ≤ max (c_1s ^ 2) c_2s := le_max_right _ _
      calc c_2s * (1 + D) ^ (4 * s) * Real.exp (15 * D ^ 2) * (2 * C_emp * (1 + D ^ d))
        _ = (2 * c_2s * C_emp * Real.exp (15 * D ^ 2)) * ((1 + D ^ d) * (1 + D) ^ (4 * s)) := by
            ring
        _ ≤ (2 * max (c_1s ^ 2) c_2s * C_emp * Real.exp (15 * D ^ 2)) *
              (2 * (1 + D) ^ (4 * s + d)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hc2_le zero_le_two) hCemp_pos.le)
                (Real.exp_nonneg _))
              hpow_comb (by positivity) (by positivity)
        _ = (4 * max (c_1s ^ 2) c_2s * C_emp) *
              ((1 + D) ^ (4 * s + d) * Real.exp (15 * D ^ 2)) := by ring
        _ ≤ (4 * max (c_1s ^ 2) c_2s * C_emp + 1) *
              (1 + D) ^ (4 * s + d) * Real.exp (15 * D ^ 2) := by
            have : 0 ≤ (1 + D) ^ (4 * s + d) * Real.exp (15 * D ^ 2) := by positivity
            nlinarith
    have hdom_int_bd : ∫ ω, C_fac2 *
        ((holderDualNorm s K P
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)) ^ 2 +
         (holderDualNorm s K Q
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E)) ^ 2) ∂μ ≤
        K_tot * (1 + D) ^ (4 * s + d) * Real.exp (15 * D ^ 2) /
          ((min (n + 1) (m + 1) : ℕ) : ℝ) := by
      rw [integral_const_mul, integral_add hdualP_int hdualQ_int]
      exact (mul_le_mul_of_nonneg_left
        ((add_le_add hdualP_bd hdualQ_bd).trans hsum_nm)
        (by dsimp only [C_fac2]; positivity)).trans hfin_rate2
    refine ⟨hint_F2.congr hae_eq_f.symm, hint_G2.congr hae_eq_g.symm, ?_, ?_⟩
    · rw [integral_congr_ae hae_eq_f]
      exact (integral_mono_ae hint_F2 hsum_dual_int
        (hae_all.mono fun ω h ↦ h.2.2.1)).trans hdom_int_bd
    · rw [integral_congr_ae hae_eq_g]
      exact (integral_mono_ae hint_G2 hsum_dual_int
        (hae_all.mono fun ω h ↦ h.2.2.2)).trans hdom_int_bd

/-- **Theorem 4.1** (, `sinkhornFINAL.tex:596–606`) for
$s = \lceil d / 2 \rceil + 1 = (d + 1) / 2 + 1$ (`sinkhornFINAL.tex:499`), valid across all compact
supports $\Omega \subset \mathbb{R}^d$ with $(1 + D_\Omega)^{5(d + 1)}$. -/
theorem empirical_potential_smoothNorm_rate {d : ℕ} [NeZero d] :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
        {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω →
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q], P Ωᶜ = 0 → Q Ωᶜ = 0 →
      ∀ {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)},
      (∀ i, Measurable (X i)) → iIndepFun X μ → (∀ i, HasLaw (X i) P μ) →
      (∀ j, Measurable (Y j)) → iIndepFun Y μ → (∀ j, HasLaw (Y j) Q μ) →
      ∀ {f_star g_star : EuclideanSpace ℝ (Fin d) → ℝ},
      IsZeroMeanOptimalPotentialPair P Q f_star g_star →
      let s := (d + 1) / 2 + 1;
      (∀ (n : ℕ) {fn gn : Ω₀ → EuclideanSpace ℝ (Fin d) → ℝ},
        (∀ᵐ ω ∂μ, IsZeroMeanOptimalPotentialPair
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _) Q (fn ω) (gn ω)) →
        Integrable (fun ω ↦ (holderSmoothNorm s Ω (fn ω - f_star)) ^ 2) μ ∧
        Integrable (fun ω ↦ (holderSmoothNorm s Ω (gn ω - g_star)) ^ 2) μ ∧
        ∫ ω, (holderSmoothNorm s Ω (fn ω - f_star)) ^ 2 ∂μ ≤
          C_d * (1 + Metric.diam Ω) ^ (5 * (d + 1)) * Real.exp (15 * Metric.diam Ω ^ 2) /
            ((n + 1 : ℕ) : ℝ) ∧
        ∫ ω, (holderSmoothNorm s Ω (gn ω - g_star)) ^ 2 ∂μ ≤
          C_d * (1 + Metric.diam Ω) ^ (5 * (d + 1)) * Real.exp (15 * Metric.diam Ω ^ 2) /
            ((n + 1 : ℕ) : ℝ)) ∧
      (∀ (n m : ℕ) {fnm gnm : Ω₀ → EuclideanSpace ℝ (Fin d) → ℝ},
        (∀ᵐ ω ∂μ, IsZeroMeanOptimalPotentialPair
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure _)
          (fnm ω) (gnm ω)) →
        Integrable (fun ω ↦ (holderSmoothNorm s Ω (fnm ω - f_star)) ^ 2) μ ∧
        Integrable (fun ω ↦ (holderSmoothNorm s Ω (gnm ω - g_star)) ^ 2) μ ∧
        ∫ ω, (holderSmoothNorm s Ω (fnm ω - f_star)) ^ 2 ∂μ ≤
          C_d * (1 + Metric.diam Ω) ^ (5 * (d + 1)) * Real.exp (15 * Metric.diam Ω ^ 2) /
            ((min (n + 1) (m + 1) : ℕ) : ℝ) ∧
        ∫ ω, (holderSmoothNorm s Ω (gnm ω - g_star)) ^ 2 ∂μ ≤
          C_d * (1 + Metric.diam Ω) ^ (5 * (d + 1)) * Real.exp (15 * Metric.diam Ω ^ 2) /
            ((min (n + 1) (m + 1) : ℕ) : ℝ)) := by
  let s := (d + 1) / 2 + 1
  have hd_pos : 1 ≤ d := NeZero.one_le
  have hds : d < 2 * s := by dsimp only [s]; omega
  have hexp_le : 4 * s + d ≤ 5 * (d + 1) := by dsimp only [s]; omega
  obtain ⟨C_ds, hC_pos, hgen⟩ := empirical_potential_smoothNorm_rate_of_lt (d := d) hds
  refine ⟨C_ds, hC_pos, fun {Ω₀} _ {μ} _ {Ω} hΩ {P Q} _ _ hPΩ hQΩ {X Y}
    hX_m hX_ind hX_law hY_m hY_ind hY_law {f_star g_star} hfg_star ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hgen hΩ hPΩ hQΩ hX_m hX_ind hX_law hY_m hY_ind hY_law hfg_star
  have hpow : (1 + Metric.diam Ω) ^ (4 * s + d) ≤ (1 + Metric.diam Ω) ^ (5 * (d + 1)) :=
    pow_le_pow_right₀ (by linarith [Metric.diam_nonneg (s := Ω)]) hexp_le
  have hnum : C_ds * (1 + Metric.diam Ω) ^ (4 * s + d) * Real.exp (15 * Metric.diam Ω ^ 2) ≤
      C_ds * (1 + Metric.diam Ω) ^ (5 * (d + 1)) * Real.exp (15 * Metric.diam Ω ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC_pos.le) (Real.exp_nonneg _)
  refine ⟨fun n {fn gn} hae ↦ ?_, fun n m {fnm gnm} hae ↦ ?_⟩
  · obtain ⟨hi1, hi2, hb1, hb2⟩ := h1 n hae
    exact ⟨hi1, hi2,
      hb1.trans (div_le_div_of_nonneg_right hnum (by positivity)),
      hb2.trans (div_le_div_of_nonneg_right hnum (by positivity))⟩
  · obtain ⟨hi1, hi2, hb1, hb2⟩ := h2 n m hae
    have hmin_nn : (0 : ℝ) ≤ ((min (n + 1) (m + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    exact ⟨hi1, hi2,
      hb1.trans (div_le_div_of_nonneg_right hnum hmin_nn),
      hb2.trans (div_le_div_of_nonneg_right hnum hmin_nn)⟩

/-- Verbatim **Theorem 4.1** (, `sinkhornFINAL.tex:596–606`) when
$D_\Omega \ge 1$. -/
theorem empirical_potential_smoothNorm_rate_diam_ge_one {d : ℕ} [NeZero d] :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
        {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω → 1 ≤ Metric.diam Ω →
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q], P Ωᶜ = 0 → Q Ωᶜ = 0 →
      ∀ {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)},
      (∀ i, Measurable (X i)) → iIndepFun X μ → (∀ i, HasLaw (X i) P μ) →
      (∀ j, Measurable (Y j)) → iIndepFun Y μ → (∀ j, HasLaw (Y j) Q μ) →
      ∀ {f_star g_star : EuclideanSpace ℝ (Fin d) → ℝ},
      IsZeroMeanOptimalPotentialPair P Q f_star g_star →
      let s := (d + 1) / 2 + 1;
      (∀ (n : ℕ) {fn gn : Ω₀ → EuclideanSpace ℝ (Fin d) → ℝ},
        (∀ᵐ ω ∂μ, IsZeroMeanOptimalPotentialPair
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _) Q (fn ω) (gn ω)) →
        Integrable (fun ω ↦ (holderSmoothNorm s Ω (fn ω - f_star)) ^ 2) μ ∧
        Integrable (fun ω ↦ (holderSmoothNorm s Ω (gn ω - g_star)) ^ 2) μ ∧
        ∫ ω, (holderSmoothNorm s Ω (fn ω - f_star)) ^ 2 ∂μ ≤
          C_d * Metric.diam Ω ^ (5 * (d + 1)) * Real.exp (15 * Metric.diam Ω ^ 2) /
            ((n + 1 : ℕ) : ℝ) ∧
        ∫ ω, (holderSmoothNorm s Ω (gn ω - g_star)) ^ 2 ∂μ ≤
          C_d * Metric.diam Ω ^ (5 * (d + 1)) * Real.exp (15 * Metric.diam Ω ^ 2) /
            ((n + 1 : ℕ) : ℝ)) ∧
      (∀ (n m : ℕ) {fnm gnm : Ω₀ → EuclideanSpace ℝ (Fin d) → ℝ},
        (∀ᵐ ω ∂μ, IsZeroMeanOptimalPotentialPair
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure _)
          (fnm ω) (gnm ω)) →
        Integrable (fun ω ↦ (holderSmoothNorm s Ω (fnm ω - f_star)) ^ 2) μ ∧
        Integrable (fun ω ↦ (holderSmoothNorm s Ω (gnm ω - g_star)) ^ 2) μ ∧
        ∫ ω, (holderSmoothNorm s Ω (fnm ω - f_star)) ^ 2 ∂μ ≤
          C_d * Metric.diam Ω ^ (5 * (d + 1)) * Real.exp (15 * Metric.diam Ω ^ 2) /
            ((min (n + 1) (m + 1) : ℕ) : ℝ) ∧
        ∫ ω, (holderSmoothNorm s Ω (gnm ω - g_star)) ^ 2 ∂μ ≤
          C_d * Metric.diam Ω ^ (5 * (d + 1)) * Real.exp (15 * Metric.diam Ω ^ 2) /
            ((min (n + 1) (m + 1) : ℕ) : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hrate⟩ := empirical_potential_smoothNorm_rate (d := d)
  refine ⟨C₀ * (2 : ℝ) ^ (5 * (d + 1)), by positivity,
    fun {Ω₀} _ {μ} _ {Ω} hΩ hD1 {P Q} _ _ hPΩ hQΩ {X Y}
      hX_m hX_ind hX_law hY_m hY_ind hY_law {f_star g_star} hfg_star ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hrate hΩ hPΩ hQΩ hX_m hX_ind hX_law hY_m hY_ind hY_law hfg_star
  have hpow : (1 + Metric.diam Ω) ^ (5 * (d + 1)) ≤
      (2 : ℝ) ^ (5 * (d + 1)) * Metric.diam Ω ^ (5 * (d + 1)) :=
    (pow_le_pow_left₀ (by linarith) (by linarith : 1 + Metric.diam Ω ≤ 2 * Metric.diam Ω)
      (5 * (d + 1))).trans_eq (mul_pow _ _ _)
  have hnum : C₀ * (1 + Metric.diam Ω) ^ (5 * (d + 1)) * Real.exp (15 * Metric.diam Ω ^ 2) ≤
      C₀ * (2 : ℝ) ^ (5 * (d + 1)) * Metric.diam Ω ^ (5 * (d + 1)) *
        Real.exp (15 * Metric.diam Ω ^ 2) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC₀_pos.le)
      (Real.exp_nonneg _)).trans_eq (by ring)
  refine ⟨fun n {fn gn} hae ↦ ?_, fun n m {fnm gnm} hae ↦ ?_⟩
  · obtain ⟨hi1, hi2, hb1, hb2⟩ := h1 n hae
    exact ⟨hi1, hi2,
      hb1.trans (div_le_div_of_nonneg_right hnum (by positivity)),
      hb2.trans (div_le_div_of_nonneg_right hnum (by positivity))⟩
  · obtain ⟨hi1, hi2, hb1, hb2⟩ := h2 n m hae
    have hmin_nn : (0 : ℝ) ≤ ((min (n + 1) (m + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    exact ⟨hi1, hi2,
      hb1.trans (div_le_div_of_nonneg_right hnum hmin_nn),
      hb2.trans (div_le_div_of_nonneg_right hnum hmin_nn)⟩

end Papers.arxiv_2204_09105
