module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harshvardhan, Avishek Ghosh, and Arya
   Mazumdar, "An Improved Algorithm for Clustered Federated Learning", arXiv:2210.11538 (v1),
   https://arxiv.org/abs/2210.11538v1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11538.Convergence

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Multi-Step `REFINE()` and Cluster Iterate Convergence (`thm:convergence`)

Multi-step non-asymptotic probabilistic guarantees and cluster iterate convergence bounds for
resampled and non-resampled `SR-FCA` ("An Improved Algorithm for Clustered Federated Learning",
`arXiv:2210.11538v1`, Section 4 and Appendix E):

1. **Resampled product measure (`resampledMeasure`)**: `(R + 1)`-fold product of
   `globalMeasure 𝒟 n` on `Fin (R + 1) → (i : Fin m) → Fin (n i) → 𝒵`, together with
   `resampledMeasure_def` and `isProbabilityMeasure_resampledMeasure`.
2. **Multi-step resampled `SR-FCA` (`R ≥ 1`, linear-in-`R`)**:
   `measureReal_not_equivOptClustering_srFcaResampled_le` proves a linear-in-`(R - 1)` failure
   bound `q_init + q_proxy + (R - 1) * q_true` via `srFcaResampled_succ`,
   `MeasurableEquiv.piFinSuccAbove` at `Fin.last (R + 1)`, and fixed-point stability of
   `EquivOptClustering` (`refineStep_of_equivOpt_recovers_of_notMem_refineProxyBadEvent`).
3. **Multi-step non-resampled `SR-FCA` (`R ≥ 1`)**:
   `measureReal_not_equivOptClustering_srFca_le` and `measureReal_srFca_convergence_le` show that
   for all `R ≥ 1`, single-batch `srFca` succeeds with constant-in-`R` failure probability outside
   `E_init ∪ E_cl ∪ E_node`.
4. **Corrected `thm:convergence` and logarithmic YCKB specialization**:
   - `measureReal_srFcaResampled_convergence_le` establishes both the failure upper bound and the
     `1 - (...)` success lower bound after `(R + 1)` resampled steps with step-`(R + 1)` accuracy
     parameters `(δ_opt, r_opt, s_opt, δ_node_opt, r_node_opt)`.
   - `measureReal_srFcaResampled_convergence_yckb_le` and `yckb_cluster_tail_le_cmin` specialize
     step `R + 1` to the logarithmic YCKB choice (`δ_opt = 2 * D / K`,
     `K = n * c_min * L̂ * D`), simplifying `q_opt` to
     `2 * d * (C + 2) / (1 + K)^d ≤ 4 * d * (m / c_min + 1) / (1 + K)^d`.

## Main declarations

* `Papers.arxiv_2210_11538.resampledMeasure`,
  `Papers.arxiv_2210_11538.resampledMeasure_def`,
  `Papers.arxiv_2210_11538.isProbabilityMeasure_resampledMeasure`.
* `Papers.arxiv_2210_11538.measureReal_not_equivOptClustering_srFcaResampled_le`.
* `Papers.arxiv_2210_11538.measureReal_not_equivOptClustering_srFca_le`,
  `Papers.arxiv_2210_11538.measureReal_srFca_convergence_le`.
* `Papers.arxiv_2210_11538.measureReal_srFcaResampled_convergence_le`,
  `Papers.arxiv_2210_11538.measureReal_srFcaResampled_convergence_yckb_le`,
  `Papers.arxiv_2210_11538.yckb_cluster_tail_le_cmin`.

## Source correspondence

* `theoretical_results.tex`: Section `\label{sec:theory}`
  (Theorem `\label{thm:convergence}`).
* `proof.tex`: Appendix `\label{sec:convergence_proof}`
  (Proof of `\label{thm:convergence}`).

## Formalization Notes

* The paper's exponential-in-`R` Multi-step `REFINE()` claim (`theoretical_results.tex:83–87`)
  and `thm:convergence` (`theoretical_results.tex:97–103`) are refuted in
  `Papers/arxiv_2210_11538/ErrataMultiStep.lean` and
  `Papers/arxiv_2210_11538/ErrataConvergenceThm.lean` (see `Papers/arxiv_2210_11538/README.md`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2210_11538

/-! ### 1. Resampled Product Probability Measure -/

section ResampledMeasure

/-- `(R + 1)`-fold i.i.d. resampled product probability measure over `globalMeasure 𝒟 n`
for initialization (`samps 0`) and `R` refinement rounds (`samps 1, ..., samps R`). -/
@[expose] def resampledMeasure {m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (𝒟 : Fin m → Measure 𝒵) (n : Fin m → ℕ) (R : ℕ) :
    Measure (Fin (R + 1) → (i : Fin m) → Fin (n i) → 𝒵) :=
  Measure.pi fun _ : Fin (R + 1) ↦ globalMeasure 𝒟 n

/-- Definitional unfolding of `resampledMeasure`. -/
theorem resampledMeasure_def {m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (𝒟 : Fin m → Measure 𝒵) (n : Fin m → ℕ) (R : ℕ) :
    resampledMeasure 𝒟 n R = Measure.pi fun _ : Fin (R + 1) ↦ globalMeasure 𝒟 n := rfl

/-- `resampledMeasure 𝒟 n R` is a probability measure whenever each `𝒟 i` is a probability
measure. -/
theorem isProbabilityMeasure_resampledMeasure {m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)] (n : Fin m → ℕ) (R : ℕ) :
    IsProbabilityMeasure (resampledMeasure 𝒟 n R) := by
  rw [resampledMeasure_def]
  infer_instance

end ResampledMeasure

/-! ### 2. Multi-Step Resampled `SR-FCA` (`R ≥ 1`, Linear-in-`R`) -/

section MultiStepResampled

private lemma clusterNodes_true_pairwiseDisjoint' {m C : ℕ} (CStar : Fin m → Fin C) :
    ∀ c₁ ∈ (Finset.univ : Finset (Fin C)), ∀ c₂ ∈ (Finset.univ : Finset (Fin C)),
      c₁ ≠ c₂ → Disjoint (clusterNodes CStar c₁) (clusterNodes CStar c₂) := by
  intro c₁ _ c₂ _ hne
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  exact hne ((mem_clusterNodes_iff.mp hi₁).symm.trans (mem_clusterNodes_iff.mp hi₂))

private lemma sum_exp_neg_card_le' {ι : Type*} (s : Finset ι) (size : ι → ℕ)
    {t : ℕ} (ht : ∀ a ∈ s, t ≤ size a) {M : ℝ} (hM : (s.card : ℝ) ≤ M)
    (c n_min r2 B : ℝ) (hc : 0 ≤ c) (hn : 0 ≤ n_min) (hr : 0 ≤ r2) (hB : 0 < B) :
    ∑ a ∈ s, Real.exp (-c * (size a : ℝ) * n_min * r2 / B) ≤
      M * Real.exp (-c * (t : ℝ) * n_min * r2 / B) := by
  have hterm : ∀ a ∈ s, Real.exp (-c * (size a : ℝ) * n_min * r2 / B) ≤
      Real.exp (-c * (t : ℝ) * n_min * r2 / B) := fun a ha ↦ by
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hB.le)
    have hcard : (t : ℝ) ≤ (size a : ℝ) := Nat.cast_le.mpr (ht a ha)
    have hfac : 0 ≤ c * n_min * r2 := mul_nonneg (mul_nonneg hc hn) hr
    have hmul : (t : ℝ) * (c * n_min * r2) ≤ (size a : ℝ) * (c * n_min * r2) :=
      mul_le_mul_of_nonneg_right hcard hfac
    linarith
  calc
    ∑ a ∈ s, Real.exp (-c * (size a : ℝ) * n_min * r2 / B)
      ≤ ∑ _a ∈ s, Real.exp (-c * (t : ℝ) * n_min * r2 / B) := Finset.sum_le_sum hterm
    _ = (s.card : ℝ) * Real.exp (-c * (t : ℝ) * n_min * r2 / B) := by simp
    _ ≤ M * Real.exp (-c * (t : ℝ) * n_min * r2 / B) :=
        mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le

private def trueClusterStepTail (d m C n_min c_min : ℕ)
    (D Lhat δ_cl r_cl s_cl δ_node r_node : ℝ) : ℝ :=
  2 * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d *
      ((C : ℝ) * Real.exp (-(c_min : ℝ) * (n_min : ℝ) * r_cl ^ 2 / (2 * Lhat ^ 2)) +
        (m : ℝ) * Real.exp (-(n_min : ℝ) * s_cl ^ 2 / (2 * Lhat ^ 2))) +
    2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_node) ^ d *
      Real.exp (-(n_min : ℝ) * r_node ^ 2 / (2 * Lhat ^ 2))

private lemma measureReal_refineProxyBadEvent_true_le {d m C : ℕ} [NeZero m]
    [NeZero C] {𝒵 : Type*} [MeasurableSpace 𝒵] {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {μ L D δ_cl δ_node r_cl s_cl r_node : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord) (CStar : Fin m → Fin C)
    (hδ_cl : 0 < δ_cl) (hr_cl : 0 ≤ r_cl) (hs_cl : 0 ≤ s_cl) (hr_node : 0 ≤ r_node)
    {N_cl N_node : Finset (EuclideanSpace ℝ (Fin d))}
    (hN_clW : (N_cl : Set _) ⊆ 𝒲) (hN_nodeW : (N_node : Set _) ⊆ 𝒲)
    (hN_cl_card : (N_cl.card : ℝ) ≤ (1 + 2 * D / δ_cl) ^ d)
    (hN_node_card : (N_node.card : ℝ) ≤ (1 + 2 * D / δ_node) ^ d) :
    (globalMeasure 𝒟 n).real
        (refineProxyBadEvent gradF 𝒟 n
          (Finset.univ.filter (fun c : Fin C ↦ (clusterNodes CStar c).Nonempty))
          (fun c ↦ clusterNodes CStar c) N_cl N_node r_cl s_cl r_node) ≤
      trueClusterStepTail d m C (minSampleSize n) (minClusterSize CStar)
        D (euclidLipNorm Lcoord) δ_cl r_cl s_cl δ_node r_node := by
  let activeC : Finset (Fin C) :=
    Finset.univ.filter (fun c : Fin C ↦ (clusterNodes CStar c).Nonempty)
  have hbad0 : ∀ c ∈ activeC,
      ((clusterNodes CStar c \ clusterNodes CStar c).card : ℝ) ≤
        0 * ((clusterNodes CStar c).card : ℝ) := fun c _ ↦ by simp
  have hmeas := measureReal_refineProxyBadEvent_le hreg 𝒟 hf_meas h𝒲 n hn_pos hLhat
    activeC (fun c ↦ clusterNodes CStar c) (fun c ↦ clusterNodes CStar c)
    (fun c₁ _ c₂ _ hne ↦ clusterNodes_true_pairwiseDisjoint' CStar c₁ (Finset.mem_univ _)
      c₂ (Finset.mem_univ _) hne)
    (fun _ _ ↦ Finset.Subset.rfl) (fun c hc ↦ (Finset.mem_filter.mp hc).2) hbad0
    hN_clW hN_nodeW hδ_cl hN_cl_card hN_node_card hr_cl hs_cl hr_node
  refine hmeas.trans ?_
  have hD_nn : 0 ≤ 1 + 2 * D / δ_cl :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two h𝒲.2.2.2.1) hδ_cl.le)
  have hK_nn : 0 ≤ 2 * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d := by positivity
  have hcard_le : (activeC.card : ℝ) ≤ (C : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin C)
  have hsum_le :
      ∑ c ∈ activeC, Real.exp (-(1 - (0 : ℝ)) * ((clusterNodes CStar c).card : ℝ) *
        (minSampleSize n : ℝ) * r_cl ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      (C : ℝ) * Real.exp (-(minClusterSize CStar : ℝ) * (minSampleSize n : ℝ) * r_cl ^ 2 /
        (2 * euclidLipNorm Lcoord ^ 2)) := by
    simpa [sub_zero, neg_mul, one_mul] using sum_exp_neg_card_le' activeC
      (fun c ↦ (clusterNodes CStar c).card) (fun c _ ↦ minClusterSize_le CStar c) hcard_le
      1 (minSampleSize n : ℝ) (r_cl ^ 2) (2 * euclidLipNorm Lcoord ^ 2)
      zero_le_one (Nat.cast_nonneg _) (sq_nonneg _) (by positivity)
  rw [trueClusterStepTail]
  gcongr

private lemma srFcaResampled_succ_fail_le {d m C : ℕ} [NeZero d] [NeZero m] [NeZero C]
    {𝒵 : Type*} [MeasurableSpace 𝒵] {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {μ L D ε₁ ε₂ thresh β η H_grad δ_cl r_cl s_cl δ_node r_node : ℝ}
    {Lcoord : Fin d → ℝ} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord) {CStar : Fin m → Fin C}
    (hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂)
    (hhet : ∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
      |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ H_grad)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2)
    {t : ℕ} (ht : t ≤ minClusterSize CStar)
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T R : ℕ)
    (hδ_cl : 0 < δ_cl) (hδ_node : 0 < δ_node) (hH : 0 ≤ H_grad)
    (hr_cl : 0 ≤ r_cl) (hs_cl : 0 ≤ s_cl) (hr_node : 0 ≤ r_node)
    (hgap_recluster : 2 *
      (((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * r_node + 2 * L * δ_node)) +
        Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
        ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))) < ε₂)
    (hgap_merge : Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
      ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
          ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))) <
      min (thresh - ε₁) (ε₂ - thresh) / 2) :
    (resampledMeasure 𝒟 n (R + 1)).real
      {samps : Fin (R + 2) → (i : Fin m) → Fin (n i) → 𝒵 |
        let res := srFcaResampled 𝒲 gradF n β η thresh t T (R + 1) w₀ samps
        ¬ (EquivOptClustering res.1 CStar ∧
            ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
                (1 - μ * η) ^ ((T : ℝ) / 2) * D +
                  (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
                    ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))} ≤
      (resampledMeasure 𝒟 n R).real
        {samps : Fin (R + 1) → (i : Fin m) → Fin (n i) → 𝒵 |
          ¬ EquivOptClustering
            (srFcaResampled 𝒲 gradF n β η thresh t T R w₀ samps).1 CStar} +
        trueClusterStepTail d m C (minSampleSize n) (minClusterSize CStar)
          D (euclidLipNorm Lcoord) δ_cl r_cl s_cl δ_node r_node := by
  classical
  obtain ⟨N_cl, hN_clW, _, hN_cl_cov, hN_cl_card⟩ :=
    exists_finset_isCover_of_isBoundedClosedConvex h𝒲 hδ_cl
  obtain ⟨N_node, hN_nodeW, _, hN_node_cov, hN_node_card⟩ :=
    exists_finset_isCover_of_isBoundedClosedConvex h𝒲 hδ_node
  let Ω₁ := (i : Fin m) → Fin (n i) → 𝒵
  let μ₁ : Measure Ω₁ := globalMeasure 𝒟 n
  let P_R : Measure (Fin (R + 1) → Ω₁) := resampledMeasure 𝒟 n R
  have hP_R_prob : IsProbabilityMeasure P_R := isProbabilityMeasure_resampledMeasure 𝒟 n R
  have hP_next_prob : IsProbabilityMeasure (resampledMeasure 𝒟 n (R + 1)) :=
    isProbabilityMeasure_resampledMeasure 𝒟 n (R + 1)
  let activeC : Finset (Fin C) :=
    Finset.univ.filter (fun c : Fin C ↦ (clusterNodes CStar c).Nonempty)
  let BadTrue : Set Ω₁ :=
    refineProxyBadEvent gradF 𝒟 n activeC (fun c ↦ clusterNodes CStar c)
      N_cl N_node r_cl s_cl r_node
  let Fail_prev : Set (Fin (R + 1) → Ω₁) :=
    {samps | ¬ EquivOptClustering (srFcaResampled 𝒲 gradF n β η thresh t T R w₀ samps).1 CStar}
  let GoodNext : (Fin m → Option (Fin m)) × (Fin m → EuclideanSpace ℝ (Fin d)) → Prop :=
    fun res ↦ EquivOptClustering res.1 CStar ∧
      ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
        ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
          (1 - μ * η) ^ ((T : ℝ) / 2) * D +
            (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
              ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))
  let Fail_next : Set (Fin (R + 2) → Ω₁) :=
    {samps | ¬ GoodNext (srFcaResampled 𝒲 gradF n β η thresh t T (R + 1) w₀ samps)}
  let e : (Fin (R + 2) → Ω₁) ≃ᵐ Ω₁ × (Fin (R + 1) → Ω₁) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (R + 2) ↦ Ω₁) (Fin.last (R + 1))
  let Target : Set (Ω₁ × (Fin (R + 1) → Ω₁)) :=
    (Set.univ ×ˢ toMeasurable P_R Fail_prev) ∪ (toMeasurable μ₁ BadTrue ×ˢ Set.univ)
  have hTarget_meas : MeasurableSet Target :=
    (MeasurableSet.univ.prod (measurableSet_toMeasurable P_R Fail_prev)).union
      ((measurableSet_toMeasurable μ₁ BadTrue).prod MeasurableSet.univ)
  have he_apply : ∀ samps : Fin (R + 2) → Ω₁,
      e samps = (samps (Fin.last (R + 1)), fun r : Fin (R + 1) ↦ samps r.castSucc) := by
    intro samps
    simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
      Fin.removeNth_last]
    rfl
  have hFail_sub : Fail_next ⊆ e ⁻¹' Target := by
    intro samps hsamps
    rw [Set.mem_preimage, he_apply]
    simp only [Target, Set.mem_union, Set.mem_prod, Set.mem_univ, true_and, and_true]
    by_cases hprev : (fun r : Fin (R + 1) ↦ samps r.castSucc) ∈ Fail_prev
    · exact Or.inl (subset_toMeasurable P_R Fail_prev hprev)
    · refine Or.inr (subset_toMeasurable μ₁ BadTrue ?_)
      by_contra hnot_bad
      have hprev_eq : EquivOptClustering
          (srFcaResampled 𝒲 gradF n β η thresh t T R w₀
            (fun r : Fin (R + 1) ↦ samps r.castSucc)).1 CStar :=
        not_not.mp hprev
      have hrec := refineStep_of_equivOpt_recovers_of_notMem_refineProxyBadEvent
        hreg 𝒟 hf_meas hf_int h𝒲 n hclust hhet hprev_eq hβ0 hβ1 ht hη0 hηL hw₀ T
        hδ_cl.le hδ_node.le hH hr_cl hs_cl hr_node hN_cl_cov hN_node_cov
        hgap_recluster hgap_merge hnot_bad
      have hsucc : srFcaResampled 𝒲 gradF n β η thresh t T (R + 1) w₀ samps =
          refineStep 𝒲 gradF n (samps (Fin.last (R + 1)))
            (localTrainGD 𝒲 gradF n (samps (Fin.last (R + 1))) η T w₀)
            β η thresh t T w₀
            (srFcaResampled 𝒲 gradF n β η thresh t T R w₀
              (fun r : Fin (R + 1) ↦ samps r.castSucc)).1 :=
        srFcaResampled_succ 𝒲 gradF n β η thresh t T R w₀ samps
      change ¬ GoodNext (srFcaResampled 𝒲 gradF n β η thresh t T (R + 1) w₀ samps) at hsamps
      rw [hsucc] at hsamps
      exact hsamps hrec
  have hmp_raw := measurePreserving_piFinSuccAbove (fun _ : Fin (R + 2) ↦ μ₁) (Fin.last (R + 1))
  have hmp : MeasurePreserving e (resampledMeasure 𝒟 n (R + 1)) (μ₁.prod P_R) := by
    convert hmp_raw using 1
    · rw [resampledMeasure_def]
    · simp only [P_R, resampledMeasure_def]
      rfl
  have hBadTrue_le : μ₁.real BadTrue ≤
      trueClusterStepTail d m C (minSampleSize n) (minClusterSize CStar)
        D (euclidLipNorm Lcoord) δ_cl r_cl s_cl δ_node r_node :=
    measureReal_refineProxyBadEvent_true_le hreg 𝒟 hf_meas h𝒲 n hn_pos hLhat CStar
      hδ_cl hr_cl hs_cl hr_node hN_clW hN_nodeW hN_cl_card hN_node_card
  have hTarget_le : (μ₁.prod P_R).real Target ≤ P_R.real Fail_prev + μ₁.real BadTrue := by
    have h1 : (μ₁.prod P_R).real (Set.univ ×ˢ toMeasurable P_R Fail_prev) =
        P_R.real Fail_prev := by
      simp only [Measure.real, Measure.prod_prod, measure_univ, one_mul, measure_toMeasurable]
    have h2 : (μ₁.prod P_R).real (toMeasurable μ₁ BadTrue ×ˢ Set.univ) =
        μ₁.real BadTrue := by
      simp only [Measure.real, Measure.prod_prod, measure_univ, mul_one, measure_toMeasurable]
    calc
      (μ₁.prod P_R).real Target
        ≤ (μ₁.prod P_R).real (Set.univ ×ˢ toMeasurable P_R Fail_prev) +
            (μ₁.prod P_R).real (toMeasurable μ₁ BadTrue ×ˢ Set.univ) :=
          measureReal_union_le _ _
      _ = P_R.real Fail_prev + μ₁.real BadTrue := by rw [h1, h2]
  calc
    (resampledMeasure 𝒟 n (R + 1)).real Fail_next
      ≤ (resampledMeasure 𝒟 n (R + 1)).real (e ⁻¹' Target) :=
        measureReal_mono hFail_sub (measure_ne_top _ _)
    _ = (μ₁.prod P_R).real Target := by
        rw [Measure.real, Measure.real, hmp.measure_preimage hTarget_meas.nullMeasurableSet]
    _ ≤ P_R.real Fail_prev + μ₁.real BadTrue := hTarget_le
    _ ≤ P_R.real Fail_prev + _ := add_le_add_right hBadTrue_le _

/-- Multi-step resampled `SR-FCA` guarantee (`R ≥ 1`): for all `R ≥ 1`, failure after `R`
resampled `REFINE()` rounds under `resampledMeasure 𝒟 n R` is bounded linearly in `R - 1` by
`q_init + q_proxy + (R - 1) * q_true` (refining the paper's refuted exponential-in-`R` claim). -/
theorem measureReal_not_equivOptClustering_srFcaResampled_le {d m C : ℕ}
    [NeZero d] [NeZero m] [NeZero C] {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {μ L D ε₁ ε₂ thresh α β η H_grad δ_init r_init δ_cl r_cl s_cl δ_node r_node : ℝ}
    {Lcoord : Fin d → ℝ} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord) {CStar : Fin m → Fin C}
    (hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂)
    (hhet : ∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
      |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ H_grad)
    (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β < 1 / 2)
    {t : ℕ} (ht_le : (t : ℝ) ≤ (5 / 8 : ℝ) * (minClusterSize CStar : ℝ))
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T : ℕ)
    (R : ℕ) (hR : 1 ≤ R)
    (hδ_init : 0 < δ_init) (hr_init : 0 ≤ r_init)
    (hmargin_init : Real.sqrt d * r_init + 2 * L * δ_init <
      (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 - (1 - μ * η) ^ ((T : ℝ) / 2) * D))
    (hq_survive : 2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      (minClusterSize CStar : ℝ) / (16 * (m : ℝ)))
    (hq_imp : 2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      α * (t : ℝ) / (8 * (m : ℝ)))
    (hδ_cl : 0 < δ_cl) (hδ_node : 0 < δ_node) (hH : 0 ≤ H_grad)
    (hr_cl : 0 ≤ r_cl) (hs_cl : 0 ≤ s_cl) (hr_node : 0 ≤ r_node)
    (hgap_recluster : 2 *
      (((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * r_node + 2 * L * δ_node)) +
        Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
        ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))) < ε₂)
    (hgap_merge : Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
      ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
          ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))) <
      min (thresh - ε₁) (ε₂ - thresh) / 2) :
    (resampledMeasure 𝒟 n R).real
      {samps : Fin (R + 1) → (i : Fin m) → Fin (n i) → 𝒵 |
        let res := srFcaResampled 𝒲 gradF n β η thresh t T R w₀ samps
        ¬ (EquivOptClustering res.1 CStar ∧
            ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
                (1 - μ * η) ^ ((T : ℝ) / 2) * D +
                  (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
                    ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))} ≤
      Real.exp (-(minClusterSize CStar : ℝ) ^ 2 / (128 * (m : ℝ))) +
        Real.exp (-α ^ 2 * (t : ℝ) ^ 2 / (32 * (m : ℝ))) +
        (2 * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d *
          (((m : ℝ) / (t : ℝ)) *
            Real.exp (-(1 - α) * (t : ℝ) * (minSampleSize n : ℝ) * r_cl ^ 2 /
              (2 * euclidLipNorm Lcoord ^ 2)) +
            (m : ℝ) * Real.exp (-(minSampleSize n : ℝ) * s_cl ^ 2 /
              (2 * euclidLipNorm Lcoord ^ 2))) +
          2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_node) ^ d *
            Real.exp (-(minSampleSize n : ℝ) * r_node ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))) +
        ((R - 1 : ℕ) : ℝ) *
          (2 * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d *
            ((C : ℝ) *
              Real.exp (-(minClusterSize CStar : ℝ) * (minSampleSize n : ℝ) * r_cl ^ 2 /
                (2 * euclidLipNorm Lcoord ^ 2)) +
              (m : ℝ) * Real.exp (-(minSampleSize n : ℝ) * s_cl ^ 2 /
                (2 * euclidLipNorm Lcoord ^ 2))) +
            2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_node) ^ d *
              Real.exp (-(minSampleSize n : ℝ) * r_node ^ 2 /
                (2 * euclidLipNorm Lcoord ^ 2))) := by
  have ht_min : t ≤ minClusterSize CStar := by
    exact_mod_cast ht_le.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num))
  have hβ0 : 0 ≤ β := hα0.le.trans hαβ
  induction R, hR using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    rw [resampledMeasure_def]
    exact measureReal_not_equivOptClustering_srFcaResampled_one_le hreg 𝒟 hf_meas hf_int h𝒲 n
      hn_pos hLhat hclust hhet hα0 hαβ hβ1 ht_le hη0 hηL hw₀ T hδ_init hr_init hmargin_init
      hq_survive hq_imp hδ_cl hδ_node hH hr_cl hs_cl hr_node hgap_recluster hgap_merge
  | succ R hR ih =>
    have hP_R_prob : IsProbabilityMeasure (resampledMeasure 𝒟 n R) :=
      isProbabilityMeasure_resampledMeasure 𝒟 n R
    have hsub_prev :
        {samps : Fin (R + 1) → (i : Fin m) → Fin (n i) → 𝒵 |
          ¬ EquivOptClustering (srFcaResampled 𝒲 gradF n β η thresh t T R w₀ samps).1 CStar} ⊆
        {samps : Fin (R + 1) → (i : Fin m) → Fin (n i) → 𝒵 |
          let res := srFcaResampled 𝒲 gradF n β η thresh t T R w₀ samps
          ¬ (EquivOptClustering res.1 CStar ∧
              ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
                ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
                  (1 - μ * η) ^ ((T : ℝ) / 2) * D +
                    (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
                      ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))} :=
      fun samps hsamp hgood ↦ hsamp hgood.1
    have hprev_le := (measureReal_mono hsub_prev (measure_ne_top _ _)).trans ih
    have hstep := srFcaResampled_succ_fail_le hreg 𝒟 hf_meas hf_int h𝒲 n hn_pos hLhat
      hclust hhet hβ0 hβ1 ht_min hη0 hηL hw₀ T R hδ_cl hδ_node hH hr_cl hs_cl hr_node
      hgap_recluster hgap_merge
    rw [trueClusterStepTail] at hstep
    have hcast : (((R + 1 - 1 : ℕ) : ℝ)) = ((R - 1 : ℕ) : ℝ) + 1 := by
      have hnat : R + 1 - 1 = (R - 1) + 1 := by omega
      rw [hnat, Nat.cast_add, Nat.cast_one]
    have hfinal := hstep.trans (add_le_add_left hprev_le _)
    refine hfinal.trans_eq ?_
    rw [hcast]
    ring

end MultiStepResampled

/-! ### 3. Multi-Step Non-Resampled `SR-FCA` (`R ≥ 1`) -/

section MultiStepSingleBatch

private lemma notMem_clusterNetBadEvent_of_forall_notMem_nodeNetBadEvent {d m : ℕ}
    {𝒵 : Type*} [MeasurableSpace 𝒵]
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (𝒟 : Fin m → Measure 𝒵) (n : Fin m → ℕ)
    (N : Finset (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    {R_good : Finset (Fin m)} (hRne : R_good.Nonempty)
    {samp : (i : Fin m) → Fin (n i) → 𝒵}
    (hnode : ∀ i : Fin m, samp i ∉ nodeNetBadEvent gradF 𝒟 n i N s) :
    samp ∉ clusterNetBadEvent gradF 𝒟 n R_good N s s := by
  intro hbad
  rw [clusterNetBadEvent_def] at hbad
  rcases hbad with ⟨v, hvN, k, hmean⟩ | ⟨i, _, hi_bad⟩
  · have hR_pos : (0 : ℝ) < ((R_good.card : ℕ) : ℝ) := Nat.cast_pos.mpr hRne.card_pos
    have hpt : ∀ i ∈ R_good,
        |coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k| < s := fun i _ ↦ by
      by_contra hge
      exact hnode i ⟨v, hvN, k, le_of_not_gt hge⟩
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hRne fun i hi ↦ hpt i hi
    have havg_lt :
        |(1 / ((R_good.card : ℕ) : ℝ)) *
          ∑ i ∈ R_good, coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k| < s := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
      calc
        (1 / ((R_good.card : ℕ) : ℝ)) *
            |∑ i ∈ R_good, coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k|
          ≤ (1 / ((R_good.card : ℕ) : ℝ)) *
              ∑ i ∈ R_good, |coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
        _ < (1 / ((R_good.card : ℕ) : ℝ)) * ∑ _i ∈ R_good, s :=
            mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hR_pos)
        _ = s := by simp only [Finset.sum_const, nsmul_eq_mul]; field_simp [hR_pos.ne']
    linarith
  · exact hnode i hi_bad

private lemma measureReal_compl_ge_one_sub_of_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {Bad : Set α} {B : ℝ}
    (hBad : μ.real Bad ≤ B) :
    1 - B ≤ μ.real Badᶜ := by
  let M : Set α := toMeasurable μ Bad
  have hM_null : NullMeasurableSet M μ := (measurableSet_toMeasurable μ Bad).nullMeasurableSet
  have hM_sub : Mᶜ ⊆ Badᶜ := Set.compl_subset_compl.mpr (subset_toMeasurable μ Bad)
  have hM_real : μ.real M = μ.real Bad := by
    simp only [M, Measure.real, measure_toMeasurable]
  have hcompl : μ.real Mᶜ = 1 - μ.real M := probReal_compl_eq_one_sub₀ hM_null
  have hmono : μ.real Mᶜ ≤ μ.real Badᶜ := measureReal_mono hM_sub (measure_ne_top μ _)
  linarith

private lemma measureReal_iUnion_nodeNetBadEvent_le' {d m : ℕ} [NeZero m] {𝒵 : Type*}
    [MeasurableSpace 𝒵] {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L D δ : ℝ}
    {Lcoord : Fin d → ℝ} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n) (hLhat : 0 < euclidLipNorm Lcoord)
    {N : Finset (EuclideanSpace ℝ (Fin d))} (hNW : (N : Set _) ⊆ 𝒲)
    (hNcard : (N.card : ℝ) ≤ (1 + 2 * D / δ) ^ d) {r : ℝ} (hr : 0 ≤ r) :
    (globalMeasure 𝒟 n).real
        (⋃ i : Fin m, Function.eval i ⁻¹' nodeNetBadEvent gradF 𝒟 n i N r) ≤
      2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) := by
  let p_node : ℝ := 2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
    Real.exp (-(minSampleSize n : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))
  calc
    (globalMeasure 𝒟 n).real
        (⋃ i : Fin m, Function.eval i ⁻¹' nodeNetBadEvent gradF 𝒟 n i N r)
      ≤ ∑ i : Fin m, (globalMeasure 𝒟 n).real
          (Function.eval i ⁻¹' nodeNetBadEvent gradF 𝒟 n i N r) :=
        measureReal_iUnion_fintype_le _
    _ = ∑ i : Fin m, (clientMeasure 𝒟 n i).real (nodeNetBadEvent gradF 𝒟 n i N r) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmp := measurePreserving_eval (fun i' : Fin m ↦ clientMeasure 𝒟 n i') i
        rw [globalMeasure_def, Measure.real, Measure.real,
          hmp.measure_preimage (nullMeasurableSet_nodeNetBadEvent hreg 𝒟 hf_meas n i N r)]
    _ ≤ ∑ _i : Fin m, p_node := Finset.sum_le_sum fun i _ ↦
        measureReal_nodeNetBadEvent_le hreg 𝒟 hf_meas n hn_pos (minSampleSize_le n) hLhat i
          hNW hNcard hr
    _ = 2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ) ^ d *
          Real.exp (-(minSampleSize n : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, p_node]
        ring

/-- Multi-step non-resampled `SR-FCA` guarantee (`srFca` for all `R ≥ 1` on single-batch
`globalMeasure 𝒟 n` with `r_cl = s_cl`): failure after `R` refinement rounds is bounded by the
same constant-in-`R` union bound as `R = 1`. -/
theorem measureReal_not_equivOptClustering_srFca_le {d m C : ℕ}
    [NeZero d] [NeZero m] [NeZero C] {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {μ L D ε₁ ε₂ thresh α β η H_grad δ_init r_init δ_cl s_cl δ_node r_node : ℝ}
    {Lcoord : Fin d → ℝ} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord) {CStar : Fin m → Fin C}
    (hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂)
    (hhet : ∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
      |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ H_grad)
    (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β < 1 / 2)
    {t : ℕ} (ht_le : (t : ℝ) ≤ (5 / 8 : ℝ) * (minClusterSize CStar : ℝ))
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T : ℕ)
    (R : ℕ) (hR : 1 ≤ R)
    (hδ_init : 0 < δ_init) (hr_init : 0 ≤ r_init)
    (hmargin_init : Real.sqrt d * r_init + 2 * L * δ_init <
      (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 - (1 - μ * η) ^ ((T : ℝ) / 2) * D))
    (hq_survive : 2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      (minClusterSize CStar : ℝ) / (16 * (m : ℝ)))
    (hq_imp : 2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      α * (t : ℝ) / (8 * (m : ℝ)))
    (hδ_cl : 0 < δ_cl) (hδ_node : 0 < δ_node) (hH : 0 ≤ H_grad)
    (hs_cl : 0 ≤ s_cl) (hr_node : 0 ≤ r_node)
    (hgap_recluster : 2 *
      (((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * r_node + 2 * L * δ_node)) +
        Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
        ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((s_cl + 3 * β * s_cl) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))) < ε₂)
    (hgap_merge : Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
      ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * ((s_cl + 3 * β * s_cl) / (1 - 2 * β) +
          ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))) <
      min (thresh - ε₁) (ε₂ - thresh) / 2) :
    (globalMeasure 𝒟 n).real
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        let res := srFca 𝒲 gradF n samp β η thresh t T R w₀
        ¬ (EquivOptClustering res.1 CStar ∧
            ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
                (1 - μ * η) ^ ((T : ℝ) / 2) * D +
                  (2 / μ) * (Real.sqrt d * ((s_cl + 3 * β * s_cl) / (1 - 2 * β) +
                    ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))} ≤
      Real.exp (-(minClusterSize CStar : ℝ) ^ 2 / (128 * (m : ℝ))) +
        Real.exp (-α ^ 2 * (t : ℝ) ^ 2 / (32 * (m : ℝ))) +
        2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d *
          Real.exp (-(minSampleSize n : ℝ) * s_cl ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) +
        2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_node) ^ d *
          Real.exp (-(minSampleSize n : ℝ) * r_node ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) := by
  classical
  have ht_min : t ≤ minClusterSize CStar := by
    exact_mod_cast ht_le.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num))
  have hα1 : α < 1 / 2 := hαβ.trans_lt hβ1
  have hβ0 : 0 ≤ β := hα0.le.trans hαβ
  obtain ⟨N_cl, hN_clW, _, hN_cl_cov, hN_cl_card⟩ :=
    exists_finset_isCover_of_isBoundedClosedConvex h𝒲 hδ_cl
  obtain ⟨N_node, hN_nodeW, _, hN_node_cov, hN_node_card⟩ :=
    exists_finset_isCover_of_isBoundedClosedConvex h𝒲 hδ_node
  let GoodResult : (Fin m → Option (Fin m)) × (Fin m → EuclideanSpace ℝ (Fin d)) → Prop :=
    fun res ↦ EquivOptClustering res.1 CStar ∧
      ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
        ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
          (1 - μ * η) ^ ((T : ℝ) / 2) * D +
            (2 / μ) * (Real.sqrt d * ((s_cl + 3 * β * s_cl) / (1 - 2 * β) +
              ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))
  let E_init : Set ((i : Fin m) → Fin (n i) → 𝒵) :=
    {samp | ¬ IsGoodProxyClustering
      (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)) CStar α}
  let E_cl : Set ((i : Fin m) → Fin (n i) → 𝒵) :=
    ⋃ i : Fin m, Function.eval i ⁻¹' nodeNetBadEvent gradF 𝒟 n i N_cl s_cl
  let E_node : Set ((i : Fin m) → Fin (n i) → 𝒵) :=
    ⋃ i : Fin m, Function.eval i ⁻¹' nodeNetBadEvent gradF 𝒟 n i N_node r_node
  have hgood_all : ∀ samp, samp ∉ E_init ∪ (E_cl ∪ E_node) →
      ∀ k : ℕ, 1 ≤ k → GoodResult (srFca 𝒲 gradF n samp β η thresh t T k w₀) := by
    intro samp hnot k hk
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage, not_or, not_exists, E_init,
      E_cl, E_node, Set.mem_ofPred_eq, not_not] at hnot
    rcases hnot with ⟨hgood, hcl_good, hnode_good⟩
    induction k, hk using Nat.le_induction with
    | base =>
      let 𝒞₀ := oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)
      obtain ⟨label, hsurj, hgood_lbl⟩ := exists_label_of_isGoodProxyClustering hgood
      let R_good : Fin m → Finset (Fin m) := fun a ↦
        (clusterNodes 𝒞₀ (some a)).filter (fun i ↦ CStar i = label a)
      have hcl_net_ok : samp ∉ refineProxyBadEvent gradF 𝒟 n (activeClusters 𝒞₀) R_good
          N_cl N_node s_cl s_cl r_node := by
        rw [mem_refineProxyBadEvent_iff, not_or]
        refine ⟨?_, fun ⟨i, hi⟩ ↦ hnode_good i hi⟩
        rintro ⟨a, ha, hbad_a⟩
        exact notMem_clusterNetBadEvent_of_forall_notMem_nodeNetBadEvent gradF 𝒟 n N_cl s_cl
          (hgood_lbl a ha).2.1 hcl_good hbad_a
      have hrec := refineStep_recovers_of_notMem_refineProxyBadEvent hreg 𝒟 hf_meas hf_int h𝒲 n
        hclust hhet hsurj (fun a ha ↦ (hgood_lbl a ha).1) (fun a ha ↦ (hgood_lbl a ha).2.1)
        (fun a _ i hi ↦ (Finset.mem_filter.mp hi).2)
        (fun a ha ↦ ((hgood_lbl a ha).2.2.1).trans
          (mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg _)))
        (fun a ha ↦ (hgood_lbl a ha).2.2.2) hβ0 hβ1 ht_min hη0 hηL hw₀ T
        hδ_cl.le hδ_node.le hH hs_cl hs_cl hr_node hN_cl_cov hN_node_cov
        hgap_recluster hgap_merge hcl_net_ok
      have hsr_eq : srFca 𝒲 gradF n samp β η thresh t T 1 w₀ =
          refineStep 𝒲 gradF n samp (localTrainGD 𝒲 gradF n samp η T w₀)
            β η thresh t T w₀ 𝒞₀ := by
        rw [srFca_def]
        rfl
      rw [hsr_eq]
      exact hrec
    | succ k hk ih =>
      let activeC : Finset (Fin C) :=
        Finset.univ.filter (fun c : Fin C ↦ (clusterNodes CStar c).Nonempty)
      have hbad_ok : samp ∉ refineProxyBadEvent gradF 𝒟 n activeC
          (fun c ↦ clusterNodes CStar c) N_cl N_node s_cl s_cl r_node := by
        rw [mem_refineProxyBadEvent_iff, not_or]
        refine ⟨?_, fun ⟨i, hi⟩ ↦ hnode_good i hi⟩
        rintro ⟨c, hc, hbad_c⟩
        exact notMem_clusterNetBadEvent_of_forall_notMem_nodeNetBadEvent gradF 𝒟 n N_cl s_cl
          (Finset.mem_filter.mp hc).2 hcl_good hbad_c
      have hrec := refineStep_of_equivOpt_recovers_of_notMem_refineProxyBadEvent hreg 𝒟 hf_meas
        hf_int h𝒲 n hclust hhet ih.1 hβ0 hβ1 ht_min hη0 hηL hw₀ T
        hδ_cl.le hδ_node.le hH hs_cl hs_cl hr_node hN_cl_cov hN_node_cov
        hgap_recluster hgap_merge hbad_ok
      have hsr_eq : srFca 𝒲 gradF n samp β η thresh t T (k + 1) w₀ =
          refineStep 𝒲 gradF n samp (localTrainGD 𝒲 gradF n samp η T w₀)
            β η thresh t T w₀ (srFca 𝒲 gradF n samp β η thresh t T k w₀).1 := by
        rw [srFca_def, srFca_def]
        exact Function.iterate_succ_apply' _ k _
      rw [hsr_eq]
      exact hrec
  have hsub :
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        ¬ GoodResult (srFca 𝒲 gradF n samp β η thresh t T R w₀)} ⊆
      E_init ∪ (E_cl ∪ E_node) := by
    intro samp hsamp
    by_contra hnot
    exact hsamp (hgood_all samp hnot R hR)
  have hE_init := measureReal_not_isGoodProxyClustering_oneShot_le hreg 𝒟 hf_meas hf_int h𝒲 n
    hn_pos hLhat hclust hα0 hα1 ht_le hη0 hηL hw₀ T hδ_init hr_init hmargin_init hq_survive hq_imp
  have hE_cl := measureReal_iUnion_nodeNetBadEvent_le' hreg 𝒟 hf_meas n hn_pos hLhat
    hN_clW hN_cl_card hs_cl
  have hE_node := measureReal_iUnion_nodeNetBadEvent_le' hreg 𝒟 hf_meas n hn_pos hLhat
    hN_nodeW hN_node_card hr_node
  have hmono := measureReal_mono hsub (measure_ne_top (globalMeasure 𝒟 n) _)
  have hu1 := measureReal_union_le E_init (E_cl ∪ E_node) (μ := globalMeasure 𝒟 n)
  have hu2 := measureReal_union_le E_cl E_node (μ := globalMeasure 𝒟 n)
  linarith

/-- Success probability lower bound for multi-step non-resampled `SR-FCA` (`srFca`, `R ≥ 1`):
complementary form of `measureReal_not_equivOptClustering_srFca_le` via
`probReal_compl_eq_one_sub₀`. -/
theorem measureReal_srFca_convergence_le {d m C : ℕ}
    [NeZero d] [NeZero m] [NeZero C] {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {μ L D ε₁ ε₂ thresh α β η H_grad δ_init r_init δ_cl s_cl δ_node r_node : ℝ}
    {Lcoord : Fin d → ℝ} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord) {CStar : Fin m → Fin C}
    (hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂)
    (hhet : ∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
      |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ H_grad)
    (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β < 1 / 2)
    {t : ℕ} (ht_le : (t : ℝ) ≤ (5 / 8 : ℝ) * (minClusterSize CStar : ℝ))
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T : ℕ)
    (R : ℕ) (hR : 1 ≤ R)
    (hδ_init : 0 < δ_init) (hr_init : 0 ≤ r_init)
    (hmargin_init : Real.sqrt d * r_init + 2 * L * δ_init <
      (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 - (1 - μ * η) ^ ((T : ℝ) / 2) * D))
    (hq_survive : 2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      (minClusterSize CStar : ℝ) / (16 * (m : ℝ)))
    (hq_imp : 2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      α * (t : ℝ) / (8 * (m : ℝ)))
    (hδ_cl : 0 < δ_cl) (hδ_node : 0 < δ_node) (hH : 0 ≤ H_grad)
    (hs_cl : 0 ≤ s_cl) (hr_node : 0 ≤ r_node)
    (hgap_recluster : 2 *
      (((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * r_node + 2 * L * δ_node)) +
        Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
        ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((s_cl + 3 * β * s_cl) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))) < ε₂)
    (hgap_merge : Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
      ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * ((s_cl + 3 * β * s_cl) / (1 - 2 * β) +
          ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))) <
      min (thresh - ε₁) (ε₂ - thresh) / 2) :
    1 - (Real.exp (-(minClusterSize CStar : ℝ) ^ 2 / (128 * (m : ℝ))) +
        Real.exp (-α ^ 2 * (t : ℝ) ^ 2 / (32 * (m : ℝ))) +
        2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d *
          Real.exp (-(minSampleSize n : ℝ) * s_cl ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) +
        2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_node) ^ d *
          Real.exp (-(minSampleSize n : ℝ) * r_node ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))) ≤
      (globalMeasure 𝒟 n).real
        {samp : (i : Fin m) → Fin (n i) → 𝒵 |
          let res := srFca 𝒲 gradF n samp β η thresh t T R w₀
          EquivOptClustering res.1 CStar ∧
            ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
                (1 - μ * η) ^ ((T : ℝ) / 2) * D +
                  (2 / μ) * (Real.sqrt d * ((s_cl + 3 * β * s_cl) / (1 - 2 * β) +
                    ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))} := by
  have hfail := measureReal_not_equivOptClustering_srFca_le hreg 𝒟 hf_meas hf_int h𝒲 n hn_pos
    hLhat hclust hhet hα0 hαβ hβ1 ht_le hη0 hηL hw₀ T R hR hδ_init hr_init hmargin_init
    hq_survive hq_imp hδ_cl hδ_node hH hs_cl hr_node hgap_recluster hgap_merge
  have hcompl := measureReal_compl_ge_one_sub_of_le (globalMeasure 𝒟 n) hfail
  simpa only [Set.compl_ofPred, not_not] using hcompl

end MultiStepSingleBatch

/-! ### 4. Corrected `thm:convergence` and Logarithmic YCKB Specialization -/

section ConvergenceTheorem

/-- Corrected volumetric `thm:convergence`: after `(R + 1)` resampled steps of `REFINE()`
(`R ≥ 1`), with first-`R`-step parameters `(δ_cl, r_cl, s_cl, δ_node, r_node)` and step-`(R + 1)`
parameters `(δ_opt, r_opt, s_opt, δ_node_opt, r_node_opt)`, `srFcaResampled` recovers `CStar` and
approximates every `clusterMinimizer` within `δ_opt_err` with failure probability at most
`q_init + q_proxy + (R - 1) * q_true + q_opt` and success probability at least `1` minus that
bound. -/
theorem measureReal_srFcaResampled_convergence_le {d m C : ℕ}
    [NeZero d] [NeZero m] [NeZero C] {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {μ L D ε₁ ε₂ thresh α β η H_grad δ_init r_init δ_cl r_cl s_cl δ_node r_node
      δ_opt r_opt s_opt δ_node_opt r_node_opt : ℝ}
    {Lcoord : Fin d → ℝ} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord) {CStar : Fin m → Fin C}
    (hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂)
    (hhet : ∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
      |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ H_grad)
    (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β < 1 / 2)
    {t : ℕ} (ht_le : (t : ℝ) ≤ (5 / 8 : ℝ) * (minClusterSize CStar : ℝ))
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T : ℕ)
    (R : ℕ) (hR : 1 ≤ R)
    (hδ_init : 0 < δ_init) (hr_init : 0 ≤ r_init)
    (hmargin_init : Real.sqrt d * r_init + 2 * L * δ_init <
      (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 - (1 - μ * η) ^ ((T : ℝ) / 2) * D))
    (hq_survive : 2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      (minClusterSize CStar : ℝ) / (16 * (m : ℝ)))
    (hq_imp : 2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      α * (t : ℝ) / (8 * (m : ℝ)))
    (hδ_cl : 0 < δ_cl) (hδ_node : 0 < δ_node) (hH : 0 ≤ H_grad)
    (hr_cl : 0 ≤ r_cl) (hs_cl : 0 ≤ s_cl) (hr_node : 0 ≤ r_node)
    (hgap_recluster : 2 *
      (((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * r_node + 2 * L * δ_node)) +
        Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
        ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))) < ε₂)
    (hgap_merge : Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
      ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
          ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))) <
      min (thresh - ε₁) (ε₂ - thresh) / 2)
    (hδ_opt : 0 < δ_opt) (hδ_node_opt : 0 < δ_node_opt)
    (hr_opt : 0 ≤ r_opt) (hs_opt : 0 ≤ s_opt) (hr_node_opt : 0 ≤ r_node_opt)
    (hgap_recluster_opt : 2 *
      (((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * r_node_opt + 2 * L * δ_node_opt)) +
        Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
        ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((r_opt + 3 * β * s_opt) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_opt + H_grad))))) < ε₂)
    (hgap_merge_opt : Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
      ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * ((r_opt + 3 * β * s_opt) / (1 - 2 * β) +
          ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_opt + H_grad)))) <
      min (thresh - ε₁) (ε₂ - thresh) / 2) :
    let δ_opt_err := (1 - μ * η) ^ ((T : ℝ) / 2) * D +
      (2 / μ) * (Real.sqrt d * ((r_opt + 3 * β * s_opt) / (1 - 2 * β) +
        ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_opt + H_grad)))
    let q_init := Real.exp (-(minClusterSize CStar : ℝ) ^ 2 / (128 * (m : ℝ))) +
      Real.exp (-α ^ 2 * (t : ℝ) ^ 2 / (32 * (m : ℝ)))
    let q_proxy := 2 * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d *
        (((m : ℝ) / (t : ℝ)) *
          Real.exp (-(1 - α) * (t : ℝ) * (minSampleSize n : ℝ) * r_cl ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2)) +
          (m : ℝ) * Real.exp (-(minSampleSize n : ℝ) * s_cl ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2))) +
      2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_node) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r_node ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))
    let q_true := 2 * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d *
        ((C : ℝ) *
          Real.exp (-(minClusterSize CStar : ℝ) * (minSampleSize n : ℝ) * r_cl ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2)) +
          (m : ℝ) * Real.exp (-(minSampleSize n : ℝ) * s_cl ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2))) +
      2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_node) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r_node ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))
    let q_opt := 2 * (d : ℝ) * (1 + 2 * D / δ_opt) ^ d *
        ((C : ℝ) *
          Real.exp (-(minClusterSize CStar : ℝ) * (minSampleSize n : ℝ) * r_opt ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2)) +
          (m : ℝ) * Real.exp (-(minSampleSize n : ℝ) * s_opt ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2))) +
      2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_node_opt) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r_node_opt ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))
    let B := q_init + q_proxy + ((R - 1 : ℕ) : ℝ) * q_true + q_opt
    (resampledMeasure 𝒟 n (R + 1)).real
        {samps : Fin (R + 2) → (i : Fin m) → Fin (n i) → 𝒵 |
          let res := srFcaResampled 𝒲 gradF n β η thresh t T (R + 1) w₀ samps
          ¬ (EquivOptClustering res.1 CStar ∧
              ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
                ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤ δ_opt_err)} ≤ B ∧
      1 - B ≤ (resampledMeasure 𝒟 n (R + 1)).real
        {samps : Fin (R + 2) → (i : Fin m) → Fin (n i) → 𝒵 |
          let res := srFcaResampled 𝒲 gradF n β η thresh t T (R + 1) w₀ samps
          EquivOptClustering res.1 CStar ∧
            ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤ δ_opt_err} := by
  dsimp only
  have ht_min : t ≤ minClusterSize CStar := by
    exact_mod_cast ht_le.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num))
  have hβ0 : 0 ≤ β := hα0.le.trans hαβ
  have hP_R_prob : IsProbabilityMeasure (resampledMeasure 𝒟 n R) :=
    isProbabilityMeasure_resampledMeasure 𝒟 n R
  have hP_next_prob : IsProbabilityMeasure (resampledMeasure 𝒟 n (R + 1)) :=
    isProbabilityMeasure_resampledMeasure 𝒟 n (R + 1)
  have hR_bound := measureReal_not_equivOptClustering_srFcaResampled_le hreg 𝒟 hf_meas hf_int h𝒲
    n hn_pos hLhat hclust hhet hα0 hαβ hβ1 ht_le hη0 hηL hw₀ T R hR hδ_init hr_init hmargin_init
    hq_survive hq_imp hδ_cl hδ_node hH hr_cl hs_cl hr_node hgap_recluster hgap_merge
  have hsub_prev :
      {samps : Fin (R + 1) → (i : Fin m) → Fin (n i) → 𝒵 |
        ¬ EquivOptClustering (srFcaResampled 𝒲 gradF n β η thresh t T R w₀ samps).1 CStar} ⊆
      {samps : Fin (R + 1) → (i : Fin m) → Fin (n i) → 𝒵 |
        let res := srFcaResampled 𝒲 gradF n β η thresh t T R w₀ samps
        ¬ (EquivOptClustering res.1 CStar ∧
            ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
                (1 - μ * η) ^ ((T : ℝ) / 2) * D +
                  (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
                    ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))} :=
    fun samps hsamp hgood ↦ hsamp hgood.1
  have hprev_le := (measureReal_mono hsub_prev (measure_ne_top _ _)).trans hR_bound
  have hstep := srFcaResampled_succ_fail_le hreg 𝒟 hf_meas hf_int h𝒲 n hn_pos hLhat
    hclust hhet hβ0 hβ1 ht_min hη0 hηL hw₀ T R hδ_opt hδ_node_opt hH hr_opt hs_opt hr_node_opt
    hgap_recluster_opt hgap_merge_opt
  rw [trueClusterStepTail] at hstep
  have hfail :
      (resampledMeasure 𝒟 n (R + 1)).real
        {samps : Fin (R + 2) → (i : Fin m) → Fin (n i) → 𝒵 |
          let res := srFcaResampled 𝒲 gradF n β η thresh t T (R + 1) w₀ samps
          ¬ (EquivOptClustering res.1 CStar ∧
              ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
                ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
                  (1 - μ * η) ^ ((T : ℝ) / 2) * D +
                    (2 / μ) * (Real.sqrt d * ((r_opt + 3 * β * s_opt) / (1 - 2 * β) +
                      ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_opt + H_grad))))} ≤ _ :=
    hstep.trans (add_le_add_left hprev_le _)
  refine ⟨hfail, ?_⟩
  have hcompl := measureReal_compl_ge_one_sub_of_le (resampledMeasure 𝒟 n (R + 1)) hfail
  simpa only [Set.compl_ofPred, not_not] using hcompl

private lemma minClusterSize_pos_of_hq_imp {d m C : ℕ} [NeZero d] [NeZero m] [NeZero C]
    {D δ_init α Lhat r_init : ℝ} {n : Fin m → ℕ} {CStar : Fin m → Fin C} {t : ℕ}
    (hD : 0 ≤ D) (hδ_init : 0 < δ_init) (hα0 : 0 < α)
    (ht_le : (t : ℝ) ≤ (5 / 8 : ℝ) * (minClusterSize CStar : ℝ))
    (hq_imp : 2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * Lhat ^ 2)) ≤
      α * (t : ℝ) / (8 * (m : ℝ))) :
    0 < minClusterSize CStar := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hpow_pos : 0 < (1 + 2 * D / δ_init) ^ d := by
    have : 1 ≤ 1 + 2 * D / δ_init := le_add_of_nonneg_right (div_nonneg (mul_nonneg zero_le_two hD)
      hδ_init.le)
    exact pow_pos (by linarith) d
  have hlhs_pos : 0 < 2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * Lhat ^ 2)) :=
    mul_pos (mul_pos (mul_pos two_pos hd_pos) hpow_pos) (Real.exp_pos _)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have hdiv : 0 < α * (t : ℝ) / (8 * (m : ℝ)) := hlhs_pos.trans_le hq_imp
    exact (mul_pos_iff_of_pos_left hα0).mp ((div_pos_iff_of_pos_right (by positivity)).mp hdiv)
  have hc_pos : (0 : ℝ) < (minClusterSize CStar : ℝ) := by linarith
  exact_mod_cast hc_pos

private lemma yckb_q_opt_eq {d m C : ℕ} [NeZero m]
    {n_min c_min : ℕ} (hn : 0 < n_min) (hc : 0 < c_min) {Lhat D : ℝ}
    (hLhat : 0 < Lhat) (hD : 0 < D) :
    let K := (n_min : ℝ) * (c_min : ℝ) * Lhat * D
    let δ_opt := 2 * D / K
    let r_opt := Lhat * Real.sqrt
      (4 * (d : ℝ) * Real.log (1 + K) / ((c_min : ℝ) * (n_min : ℝ)))
    let s_opt := Lhat * Real.sqrt
      (2 * (2 * (d : ℝ) * Real.log (1 + K) + Real.log (m : ℝ)) / (n_min : ℝ))
    2 * (d : ℝ) * (1 + 2 * D / δ_opt) ^ d *
        ((C : ℝ) *
          Real.exp (-(c_min : ℝ) * (n_min : ℝ) * r_opt ^ 2 / (2 * Lhat ^ 2)) +
          (m : ℝ) * Real.exp (-(n_min : ℝ) * s_opt ^ 2 / (2 * Lhat ^ 2))) +
      2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_opt) ^ d *
        Real.exp (-(n_min : ℝ) * s_opt ^ 2 / (2 * Lhat ^ 2)) =
      2 * (d : ℝ) * ((C : ℝ) + 2) / (1 + K) ^ d := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n_min : ℝ) := Nat.cast_pos.mpr hn
  have hc_pos : (0 : ℝ) < (c_min : ℝ) := Nat.cast_pos.mpr hc
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  set K := (n_min : ℝ) * (c_min : ℝ) * Lhat * D
  have hK_pos : 0 < K := by positivity
  have h1K_pos : 0 < 1 + K := by linarith
  have hlogK_pos : 0 < Real.log (1 + K) := Real.log_pos (by linarith)
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
  have hnet_eq : 1 + 2 * D / (2 * D / K) = 1 + K := by
    have hD_ne : D ≠ 0 := hD.ne'
    have hK_ne : K ≠ 0 := hK_pos.ne'
    field_simp [hD_ne, hK_ne]
  have hr_sq :
      (Lhat * Real.sqrt (4 * (d : ℝ) * Real.log (1 + K) / ((c_min : ℝ) * (n_min : ℝ)))) ^ 2 =
        Lhat ^ 2 * (4 * (d : ℝ) * Real.log (1 + K) / ((c_min : ℝ) * (n_min : ℝ))) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hs_sq :
      (Lhat * Real.sqrt (2 * (2 * (d : ℝ) * Real.log (1 + K) + Real.log (m : ℝ)) /
        (n_min : ℝ))) ^ 2 =
        Lhat ^ 2 * (2 * (2 * (d : ℝ) * Real.log (1 + K) + Real.log (m : ℝ)) / (n_min : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hexp_1K :
      Real.exp (-((2 * d : ℕ) : ℝ) * Real.log (1 + K)) = ((1 + K) ^ (2 * d))⁻¹ := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log h1K_pos]
  have hexp_r :
      Real.exp (-(c_min : ℝ) * (n_min : ℝ) *
        (Lhat * Real.sqrt (4 * (d : ℝ) * Real.log (1 + K) / ((c_min : ℝ) * (n_min : ℝ)))) ^ 2 /
          (2 * Lhat ^ 2)) = ((1 + K) ^ (2 * d))⁻¹ := by
    rw [hr_sq]
    have hexp_arg :
        -(c_min : ℝ) * (n_min : ℝ) *
          (Lhat ^ 2 * (4 * (d : ℝ) * Real.log (1 + K) / ((c_min : ℝ) * (n_min : ℝ)))) /
            (2 * Lhat ^ 2) =
          -((2 * d : ℕ) : ℝ) * Real.log (1 + K) := by
      push_cast
      field_simp [hc_pos.ne', hn_pos.ne', hLhat.ne']
      ring
    rw [hexp_arg, hexp_1K]
  have hexp_s :
      Real.exp (-(n_min : ℝ) *
        (Lhat * Real.sqrt (2 * (2 * (d : ℝ) * Real.log (1 + K) + Real.log (m : ℝ)) /
          (n_min : ℝ))) ^ 2 / (2 * Lhat ^ 2)) =
        ((1 + K) ^ (2 * d))⁻¹ * (m : ℝ)⁻¹ := by
    rw [hs_sq]
    have hexp_arg :
        -(n_min : ℝ) *
          (Lhat ^ 2 * (2 * (2 * (d : ℝ) * Real.log (1 + K) + Real.log (m : ℝ)) / (n_min : ℝ))) /
            (2 * Lhat ^ 2) =
          -((2 * d : ℕ) : ℝ) * Real.log (1 + K) + -Real.log (m : ℝ) := by
      push_cast
      field_simp [hn_pos.ne', hLhat.ne']
      ring
    rw [hexp_arg, Real.exp_add, hexp_1K, Real.exp_neg, Real.exp_log hm_pos]
  rw [hnet_eq, hexp_r, hexp_s]
  have h2d : (1 + K) ^ (2 * d) = (1 + K) ^ d * (1 + K) ^ d := by
    rw [two_mul, pow_add]
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have h1K_pow_ne : (1 + K) ^ d ≠ 0 := (pow_pos h1K_pos d).ne'
  rw [h2d]
  field_simp [hm_ne, h1K_pow_ne]
  ring

/-- Logarithmic YCKB specialization (`proof.tex`, Section `sec:convergence_proof`) of
`measureReal_srFcaResampled_convergence_le` at step `R + 1` (`R ≥ 1`): sets `δ_opt = 2 D / K`,
`r_opt = L̂ √(4 d log(1 + K) / (c_min n_min))`, and
`s_opt = L̂ √(2 (2 d log(1 + K) + log m) / n_min)` with `K = n_min c_min L̂ D`, simplifying the
step-`(R + 1)` failure tail to `2 d (C + 2) / (1 + K)^d`. -/
theorem measureReal_srFcaResampled_convergence_yckb_le {d m C : ℕ}
    [NeZero d] [NeZero m] [NeZero C] {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {μ L D ε₁ ε₂ thresh α β η H_grad δ_init r_init δ_cl r_cl s_cl δ_node r_node : ℝ}
    {Lcoord : Fin d → ℝ} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord) (hD : 0 < D) {CStar : Fin m → Fin C}
    (hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂)
    (hhet : ∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
      |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ H_grad)
    (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β < 1 / 2)
    {t : ℕ} (ht_le : (t : ℝ) ≤ (5 / 8 : ℝ) * (minClusterSize CStar : ℝ))
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T : ℕ)
    (R : ℕ) (hR : 1 ≤ R)
    (hδ_init : 0 < δ_init) (hr_init : 0 ≤ r_init)
    (hmargin_init : Real.sqrt d * r_init + 2 * L * δ_init <
      (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 - (1 - μ * η) ^ ((T : ℝ) / 2) * D))
    (hq_survive : 2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      (minClusterSize CStar : ℝ) / (16 * (m : ℝ)))
    (hq_imp : 2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      α * (t : ℝ) / (8 * (m : ℝ)))
    (hδ_cl : 0 < δ_cl) (hδ_node : 0 < δ_node) (hH : 0 ≤ H_grad)
    (hr_cl : 0 ≤ r_cl) (hs_cl : 0 ≤ s_cl) (hr_node : 0 ≤ r_node)
    (hgap_recluster : 2 *
      (((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * r_node + 2 * L * δ_node)) +
        Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
        ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))) < ε₂)
    (hgap_merge : Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
      ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
          ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))) <
      min (thresh - ε₁) (ε₂ - thresh) / 2)
    (hgap_recluster_opt :
      let K := (minSampleSize n : ℝ) * (minClusterSize CStar : ℝ) * euclidLipNorm Lcoord * D
      let δ_opt := 2 * D / K
      let r_opt := euclidLipNorm Lcoord * Real.sqrt
        (4 * (d : ℝ) * Real.log (1 + K) / ((minClusterSize CStar : ℝ) * (minSampleSize n : ℝ)))
      let s_opt := euclidLipNorm Lcoord * Real.sqrt
        (2 * (2 * (d : ℝ) * Real.log (1 + K) + Real.log (m : ℝ)) / (minSampleSize n : ℝ))
      2 *
        (((1 - μ * η) ^ ((T : ℝ) / 2) * D +
            (2 / μ) * (Real.sqrt d * s_opt + 2 * L * δ_opt)) +
          Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
          ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
            (2 / μ) * (Real.sqrt d * ((r_opt + 3 * β * s_opt) / (1 - 2 * β) +
              ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_opt + H_grad))))) < ε₂)
    (hgap_merge_opt :
      let K := (minSampleSize n : ℝ) * (minClusterSize CStar : ℝ) * euclidLipNorm Lcoord * D
      let δ_opt := 2 * D / K
      let r_opt := euclidLipNorm Lcoord * Real.sqrt
        (4 * (d : ℝ) * Real.log (1 + K) / ((minClusterSize CStar : ℝ) * (minSampleSize n : ℝ)))
      let s_opt := euclidLipNorm Lcoord * Real.sqrt
        (2 * (2 * (d : ℝ) * Real.log (1 + K) + Real.log (m : ℝ)) / (minSampleSize n : ℝ))
      Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
        ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((r_opt + 3 * β * s_opt) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_opt + H_grad)))) <
        min (thresh - ε₁) (ε₂ - thresh) / 2) :
    let K := (minSampleSize n : ℝ) * (minClusterSize CStar : ℝ) * euclidLipNorm Lcoord * D
    let δ_opt := 2 * D / K
    let r_opt := euclidLipNorm Lcoord * Real.sqrt
      (4 * (d : ℝ) * Real.log (1 + K) / ((minClusterSize CStar : ℝ) * (minSampleSize n : ℝ)))
    let s_opt := euclidLipNorm Lcoord * Real.sqrt
      (2 * (2 * (d : ℝ) * Real.log (1 + K) + Real.log (m : ℝ)) / (minSampleSize n : ℝ))
    let δ_opt_err := (1 - μ * η) ^ ((T : ℝ) / 2) * D +
      (2 / μ) * (Real.sqrt d * ((r_opt + 3 * β * s_opt) / (1 - 2 * β) +
        ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_opt + H_grad)))
    let q_init := Real.exp (-(minClusterSize CStar : ℝ) ^ 2 / (128 * (m : ℝ))) +
      Real.exp (-α ^ 2 * (t : ℝ) ^ 2 / (32 * (m : ℝ)))
    let q_proxy := 2 * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d *
        (((m : ℝ) / (t : ℝ)) *
          Real.exp (-(1 - α) * (t : ℝ) * (minSampleSize n : ℝ) * r_cl ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2)) +
          (m : ℝ) * Real.exp (-(minSampleSize n : ℝ) * s_cl ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2))) +
      2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_node) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r_node ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))
    let q_true := 2 * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d *
        ((C : ℝ) *
          Real.exp (-(minClusterSize CStar : ℝ) * (minSampleSize n : ℝ) * r_cl ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2)) +
          (m : ℝ) * Real.exp (-(minSampleSize n : ℝ) * s_cl ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2))) +
      2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_node) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r_node ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))
    let B := q_init + q_proxy + ((R - 1 : ℕ) : ℝ) * q_true +
      2 * (d : ℝ) * ((C : ℝ) + 2) / (1 + K) ^ d
    (resampledMeasure 𝒟 n (R + 1)).real
        {samps : Fin (R + 2) → (i : Fin m) → Fin (n i) → 𝒵 |
          let res := srFcaResampled 𝒲 gradF n β η thresh t T (R + 1) w₀ samps
          ¬ (EquivOptClustering res.1 CStar ∧
              ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
                ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤ δ_opt_err)} ≤ B ∧
      1 - B ≤ (resampledMeasure 𝒟 n (R + 1)).real
        {samps : Fin (R + 2) → (i : Fin m) → Fin (n i) → 𝒵 |
          let res := srFcaResampled 𝒲 gradF n β η thresh t T (R + 1) w₀ samps
          EquivOptClustering res.1 CStar ∧
            ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤ δ_opt_err} := by
  dsimp only
  have hc_min_pos : 0 < minClusterSize CStar :=
    minClusterSize_pos_of_hq_imp (D := D) (Lhat := euclidLipNorm Lcoord) (n := n)
      h𝒲.2.2.2.1 hδ_init hα0 ht_le hq_imp
  have hn_pos_r : (0 : ℝ) < (minSampleSize n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hc_pos_r : (0 : ℝ) < (minClusterSize CStar : ℝ) := Nat.cast_pos.mpr hc_min_pos
  let K := (minSampleSize n : ℝ) * (minClusterSize CStar : ℝ) * euclidLipNorm Lcoord * D
  let δ_opt := 2 * D / K
  let r_opt := euclidLipNorm Lcoord * Real.sqrt
    (4 * (d : ℝ) * Real.log (1 + K) / ((minClusterSize CStar : ℝ) * (minSampleSize n : ℝ)))
  let s_opt := euclidLipNorm Lcoord * Real.sqrt
    (2 * (2 * (d : ℝ) * Real.log (1 + K) + Real.log (m : ℝ)) / (minSampleSize n : ℝ))
  have hK_pos : 0 < K := by positivity
  have hδ_opt : 0 < δ_opt := by positivity
  have hr_opt : 0 ≤ r_opt := mul_nonneg hLhat.le (Real.sqrt_nonneg _)
  have hs_opt : 0 ≤ s_opt := mul_nonneg hLhat.le (Real.sqrt_nonneg _)
  have hbase := measureReal_srFcaResampled_convergence_le (δ_opt := δ_opt)
    (δ_node_opt := δ_opt) (r_opt := r_opt) (s_opt := s_opt) (r_node_opt := s_opt)
    hreg 𝒟 hf_meas hf_int h𝒲 n hn_pos hLhat hclust hhet hα0 hαβ hβ1 ht_le hη0 hηL hw₀ T R hR
    hδ_init hr_init hmargin_init hq_survive hq_imp hδ_cl hδ_node hH hr_cl hs_cl hr_node
    hgap_recluster hgap_merge hδ_opt hδ_opt hr_opt hs_opt hs_opt hgap_recluster_opt
    hgap_merge_opt
  have hq_eq := yckb_q_opt_eq (d := d) (m := m) (C := C) hn_pos hc_min_pos hLhat hD
  dsimp only at hbase hq_eq
  rw [hq_eq] at hbase
  exact hbase

private lemma card_mul_minClusterSize_le {m C : ℕ} [NeZero C] (CStar : Fin m → Fin C) :
    C * minClusterSize CStar ≤ m := by
  have hsum : ∑ c : Fin C, (clusterNodes CStar c).card = m := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := CStar)
      (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin C)))
      fun i _ ↦ Finset.mem_univ (CStar i)
    rw [Finset.card_fin] at hpart
    refine Eq.trans (Finset.sum_congr rfl fun c _ ↦ ?_) hpart.symm
    rw [clusterNodes_def]
  calc
    C * minClusterSize CStar = ∑ _c : Fin C, minClusterSize CStar := by
      simp [Finset.sum_const]
    _ ≤ ∑ c : Fin C, (clusterNodes CStar c).card :=
      Finset.sum_le_sum fun c _ ↦ minClusterSize_le CStar c
    _ = m := hsum

/-- Elementary cluster-count comparison `C * c_min ≤ m` relating the sharp YCKB cluster tail
`2 * d * (C + 2) / (1 + K)^d` to `4 * d * (m / c_min + 1) / (1 + K)^d`. -/
theorem yckb_cluster_tail_le_cmin {d m C : ℕ} [NeZero C]
    {CStar : Fin m → Fin C} (hc : 0 < minClusterSize CStar) {K : ℝ} (hK : 0 ≤ K) :
    2 * (d : ℝ) * ((C : ℝ) + 2) / (1 + K) ^ d ≤
      4 * (d : ℝ) * ((m : ℝ) / (minClusterSize CStar : ℝ) + 1) / (1 + K) ^ d := by
  have hc_pos_r : (0 : ℝ) < (minClusterSize CStar : ℝ) := Nat.cast_pos.mpr hc
  have hC_le : (C : ℝ) ≤ (m : ℝ) / (minClusterSize CStar : ℝ) := by
    rw [le_div_iff₀ hc_pos_r]
    exact_mod_cast card_mul_minClusterSize_le CStar
  have hpow_pos : 0 < (1 + K) ^ d := pow_pos (by linarith) d
  have hm_div_nn : 0 ≤ (m : ℝ) / (minClusterSize CStar : ℝ) := by positivity
  have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hnum_le : 2 * (d : ℝ) * ((C : ℝ) + 2) ≤
      4 * (d : ℝ) * ((m : ℝ) / (minClusterSize CStar : ℝ) + 1) := by nlinarith
  exact div_le_div_of_nonneg_right hnum_le hpow_pos.le

end ConvergenceTheorem

end Papers.arxiv_2210_11538

end
