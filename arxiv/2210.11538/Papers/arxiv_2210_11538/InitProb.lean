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

public import Papers.arxiv_2210_11538.Clustering
public import Papers.arxiv_2210_11538.Concentration

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.Independence.Basic

/-!
# Probabilistic `ONE_SHOT` Volumetric Tail and Combinatorial Survival Bounds

Non-asymptotic probabilistic guarantees for local training and the `ONE_SHOT` initialization
subroutine of `SR-FCA` ("An Improved Algorithm for Clustered Federated Learning",
`arXiv:2210.11538v1`, Section 3, Appendix C, and Appendix D.2):

1. **Null measurability of `ONE_SHOT` events**: `nullMeasurableSet_oneShotCluster_preimage`,
   via finite Boolean threshold-graph decomposition on Borel space and Carathéodory
   measurability of `localTrainGD`.
2. **Independent-indicator Hoeffding tail**: `measureReal_sum_indicator_ge_le` for finite sums
   of independent client-level bad-event indicators on `globalMeasure 𝒟 n`.
3. **Volumetric node iterate & `ONE_SHOT` tail bounds**: non-asymptotic volumetric covering-net
   bounds `measureReal_localTrainGD_sub_ge_le_client`, `measureReal_localTrainGD_sub_ge_le`, and
   `measureReal_not_equivOptClustering_oneShot_le`.
4. **Cluster label survival & bounded impurity volumetric bounds**:
   `measureReal_missing_clusterLabel_oneShot_le` and
   `measureReal_impurity_ge_oneShot_le` conditioned on explicit single-client failure thresholds
   `q ≤ c_min / (16 m)` and `q ≤ α t / (8 m)`.

## Main declarations

* `Papers.arxiv_2210_11538.nullMeasurableSet_oneShotCluster_preimage`,
  `Papers.arxiv_2210_11538.measureReal_sum_indicator_ge_le`.
* `Papers.arxiv_2210_11538.measureReal_localTrainGD_sub_ge_le_client`,
  `Papers.arxiv_2210_11538.measureReal_localTrainGD_sub_ge_le`,
  `Papers.arxiv_2210_11538.measureReal_not_equivOptClustering_oneShot_le`.
* `Papers.arxiv_2210_11538.measureReal_missing_clusterLabel_oneShot_le`,
  `Papers.arxiv_2210_11538.measureReal_impurity_ge_oneShot_le`.

## Source correspondence

* Non-asymptotic volumetric counterparts to `proof.tex`
  (Appendix C and Appendix D.2) and `theoretical_results.tex` (Lemma `\label{thm:init}`).

## Formalization Notes

* Lemma `\label{lem:conv_node}` (`proof.tex:143–149`), Lemma `\label{thm:init}`
  (`theoretical_results.tex:49–55`), and Lemma `\label{lem:cluster_recover}` (`proof.tex:261–266`)
  as stated in the paper are refuted in `Papers/arxiv_2210_11538/Errata.lean` and
  `ErrataMultiStep.lean` (see `Papers/arxiv_2210_11538/README.md`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2210_11538

/-! ### 1. Null Measurability of `ONE_SHOT` Events -/

section OneShotMeasurability

private def oneShotOfBool {m : ℕ} (t : ℕ) (R : Fin m → Fin m → Bool) :
    Fin m → Option (Fin m) :=
  let adj : Fin m → Fin m → Prop := fun i j ↦ R i j = true
  let P := @optCorrCluster (Fin m) _ _ adj (Classical.decRel _)
  fun i ↦ if t ≤ (clusterNodes P (P i)).card then some (P i) else none

private lemma oneShotCluster_eq_oneShotOfBool {d m : ℕ} (thresh : ℝ) (t : ℕ)
    (wLocal : Fin m → EuclideanSpace ℝ (Fin d)) (R : Fin m → Fin m → Bool)
    (hR : ∀ i j : Fin m, thresholdAdj thresh wLocal i j ↔ R i j = true) :
    oneShotCluster thresh t wLocal = oneShotOfBool t R := by
  have hadj : thresholdAdj thresh wLocal = (fun i j ↦ R i j = true) :=
    funext fun i ↦ funext fun j ↦ propext (hR i j)
  rw [oneShotCluster_def, oneShotOfBool, hadj]

private lemma measurableSet_boolCell {d m : ℕ} (thresh : ℝ) (R : Fin m → Fin m → Bool) :
    MeasurableSet {wLocal : Fin m → EuclideanSpace ℝ (Fin d) |
      ∀ i j : Fin m, thresholdAdj thresh wLocal i j ↔ R i j = true} := by
  have heq :
      {wLocal : Fin m → EuclideanSpace ℝ (Fin d) |
        ∀ i j : Fin m, thresholdAdj thresh wLocal i j ↔ R i j = true} =
      ⋂ i : Fin m, ⋂ j : Fin m,
        if R i j = true then {wLocal | thresholdAdj thresh wLocal i j}
        else {wLocal | ¬ thresholdAdj thresh wLocal i j} := by
    ext wLocal
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
    cases R i j <;> simp
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  have hcont : Continuous (fun wLocal : Fin m → EuclideanSpace ℝ (Fin d) ↦
      ‖wLocal i - wLocal j‖) :=
    ((continuous_apply i).sub (continuous_apply j)).norm
  have hnorm_meas : MeasurableSet {wLocal : Fin m → EuclideanSpace ℝ (Fin d) |
      ‖wLocal i - wLocal j‖ ≤ thresh} :=
    (isClosed_le hcont continuous_const).measurableSet
  have hadj_meas : MeasurableSet {wLocal : Fin m → EuclideanSpace ℝ (Fin d) |
      thresholdAdj thresh wLocal i j} := by
    by_cases hij : i = j
    · subst hij
      have hemp : {wLocal : Fin m → EuclideanSpace ℝ (Fin d) |
          thresholdAdj thresh wLocal i i} = ∅ := by
        ext w; simp [thresholdAdj_iff]
      rw [hemp]
      exact MeasurableSet.empty
    · have heq_ij : {wLocal : Fin m → EuclideanSpace ℝ (Fin d) |
          thresholdAdj thresh wLocal i j} =
          {wLocal | ‖wLocal i - wLocal j‖ ≤ thresh} := by
        ext w; simp [thresholdAdj_iff, hij]
      rw [heq_ij]
      exact hnorm_meas
  split_ifs
  · exact hadj_meas
  · exact hadj_meas.compl

private lemma nullMeasurableSet_preimage_measurableSet_of_aemeasurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {φ : α → β}
    (hφ : AEMeasurable φ μ) {S : Set β} (hS : MeasurableSet S) :
    NullMeasurableSet (φ ⁻¹' S) μ := by
  have h1 : NullMeasurableSet (hφ.mk φ ⁻¹' S) μ :=
    (hS.preimage hφ.measurable_mk).nullMeasurableSet
  refine h1.congr ?_
  filter_upwards [hφ.ae_eq_mk] with x hx
  simp [hx]

/-- Every predicate on `oneShotCluster thresh t (localTrainGD ...)` defines a `NullMeasurableSet`
event on `globalMeasure 𝒟 n`. -/
theorem nullMeasurableSet_oneShotCluster_preimage {d m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L η : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (n : Fin m → ℕ) (thresh : ℝ) (t : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (Q : (Fin m → Option (Fin m)) → Prop) :
    NullMeasurableSet
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        Q (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀))}
      (globalMeasure 𝒟 n) := by
  classical
  let goodR : Finset (Fin m → Fin m → Bool) :=
    Finset.univ.filter fun R ↦ Q (oneShotOfBool t R)
  let S_target : Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
    ⋃ R ∈ goodR, {wLocal | ∀ i j : Fin m, thresholdAdj thresh wLocal i j ↔ R i j = true}
  have hS_meas : MeasurableSet S_target :=
    Finset.measurableSet_biUnion goodR fun R _ ↦ measurableSet_boolCell thresh R
  have hpre :
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        Q (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀))} =
      (fun samp ↦ localTrainGD 𝒲 gradF n samp η T w₀) ⁻¹' S_target := by
    ext samp
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S_target, Set.mem_iUnion, goodR,
      Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    constructor
    · intro hQ
      let R : Fin m → Fin m → Bool := fun i j ↦
        decide (thresholdAdj thresh (localTrainGD 𝒲 gradF n samp η T w₀) i j)
      have hR : ∀ i j, thresholdAdj thresh (localTrainGD 𝒲 gradF n samp η T w₀) i j ↔
          R i j = true := fun i j ↦ by simp [R]
      refine ⟨R, ?_, hR⟩
      rwa [← oneShotCluster_eq_oneShotOfBool thresh t _ R hR]
    · rintro ⟨R, hQR, hR⟩
      rwa [oneShotCluster_eq_oneShotOfBool thresh t _ R hR]
  rw [hpre]
  exact nullMeasurableSet_preimage_measurableSet_of_aemeasurable
    (aemeasurable_localTrainGD_of_isRegularSampleLoss (η := η) hreg 𝒟 hf_meas n w₀ T) hS_meas

end OneShotMeasurability

/-! ### 2. Hoeffding Tail for Independent Indicator Counts -/

section IndicatorHoeffding

/-- On `globalMeasure 𝒟 n`, if `E i` (`i ∈ S`, `S.Nonempty`) are null-measurable client events
with `(clientMeasure 𝒟 n i).real (E i) ≤ q` (`0 ≤ q`) and `q * S.card ≤ τ`, then the indicator
sum `∑ i ∈ S, (E i).indicator 1 (samp i)` exceeds `τ` with probability at most
`exp (-2 * (τ - q * S.card)^2 / S.card)`. -/
theorem measureReal_sum_indicator_ge_le {m : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (n : Fin m → ℕ) (E : ∀ i : Fin m, Set (Fin (n i) → 𝒵))
    (hE : ∀ i, NullMeasurableSet (E i) (clientMeasure 𝒟 n i))
    {q τ : ℝ} (_hq : 0 ≤ q) (hprob : ∀ i, (clientMeasure 𝒟 n i).real (E i) ≤ q)
    {S : Finset (Fin m)} (hS : S.Nonempty) (hτ : q * (S.card : ℝ) ≤ τ) :
    (globalMeasure 𝒟 n).real
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        τ ≤ ∑ i ∈ S, (E i).indicator (fun _ ↦ (1 : ℝ)) (samp i)} ≤
      Real.exp (-2 * (τ - q * (S.card : ℝ)) ^ 2 / (S.card : ℝ)) := by
  let p : Fin m → ℝ := fun i ↦ (clientMeasure 𝒟 n i).real (E i)
  let X_loc : ∀ i : Fin m, (Fin (n i) → 𝒵) → ℝ := fun i samp_i ↦
    (E i).indicator (fun _ ↦ (1 : ℝ)) samp_i - p i
  have hm_ind : ∀ i : Fin m,
      AEMeasurable (fun samp_i ↦ (E i).indicator (fun _ ↦ (1 : ℝ)) samp_i)
        (clientMeasure 𝒟 n i) := fun i ↦
    (aemeasurable_indicator_const_iff (1 : ℝ)).mpr (hE i)
  have hm_loc : ∀ i : Fin m, AEMeasurable (X_loc i) (clientMeasure 𝒟 n i) := fun i ↦
    (hm_ind i).sub_const (p i)
  have hint_ind : ∀ i : Fin m,
      ∫ samp_i, (E i).indicator (fun _ ↦ (1 : ℝ)) samp_i ∂(clientMeasure 𝒟 n i) = p i := by
    intro i
    rw [integral_indicator₀ (hE i)]
    simp [p, Measure.real]
  have hsg_loc : ∀ i : Fin m, HasSubgaussianMGF (X_loc i) (1 / 4 : ℝ≥0) (clientMeasure 𝒟 n i) := by
    intro i
    have hb : ∀ᵐ samp_i ∂(clientMeasure 𝒟 n i),
        (E i).indicator (fun _ ↦ (1 : ℝ)) samp_i ∈ Set.Icc (0 : ℝ) 1 := by
      refine Eventually.of_forall fun samp_i ↦ ?_
      by_cases hx : samp_i ∈ E i <;> simp [hx]
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hm_ind i) hb
    have hfun : (fun samp_i ↦ (E i).indicator (fun _ ↦ (1 : ℝ)) samp_i -
        (clientMeasure 𝒟 n i)[fun samp_i ↦ (E i).indicator (fun _ ↦ (1 : ℝ)) samp_i]) =
        X_loc i := by
      ext samp_i
      rw [hint_ind i]
    rw [hfun] at hsg
    have hparam : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by
      ext
      norm_num
    rwa [hparam] at hsg
  have hindep : iIndepFun (fun i (samp : (i' : Fin m) → Fin (n i') → 𝒵) ↦ X_loc i (samp i))
      (globalMeasure 𝒟 n) := by
    rw [globalMeasure_def]
    exact iIndepFun_pi hm_loc
  have hterm_sg : ∀ i : Fin m,
      HasSubgaussianMGF (fun samp : (i' : Fin m) → Fin (n i') → 𝒵 ↦ X_loc i (samp i))
        (1 / 4 : ℝ≥0) (globalMeasure 𝒟 n) := fun i ↦ by
    have hmp := measurePreserving_eval (fun i' : Fin m ↦ clientMeasure 𝒟 n i') i
    have hmap : (globalMeasure 𝒟 n).map (fun samp : (i' : Fin m) → Fin (n i') → 𝒵 ↦ samp i) =
        clientMeasure 𝒟 n i := by
      rw [globalMeasure_def]
      exact hmp.map_eq
    exact HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable
      (by rw [hmap]; exact hsg_loc i)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep (s := S) (c := fun _ ↦ (1 / 4 : ℝ≥0))
    fun i _ ↦ hterm_sg i
  let cTot : ℝ≥0 := ∑ _i ∈ S, (1 / 4 : ℝ≥0)
  have hc_pos : (0 : ℝ≥0) < cTot := by
    change (0 : ℝ) < (cTot : ℝ)
    simp only [cTot, Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    exact mul_pos (Nat.cast_pos.mpr hS.card_pos) (by norm_num)
  have hcTot_eq : (cTot : ℝ) = (S.card : ℝ) / 4 := by
    simp only [cTot, Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul]
    change (S.card : ℝ) * (1 / 4 : ℝ) = (S.card : ℝ) / 4
    ring
  have hsub :
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        τ ≤ ∑ i ∈ S, (E i).indicator (fun _ ↦ (1 : ℝ)) (samp i)} ⊆
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        τ - q * (S.card : ℝ) ≤ ∑ i ∈ S, X_loc i (samp i)} := by
    intro samp hsamp
    simp only [Set.mem_ofPred_eq] at hsamp ⊢
    have hp_sum : ∑ i ∈ S, p i ≤ q * (S.card : ℝ) := by
      calc
        ∑ i ∈ S, p i ≤ ∑ _i ∈ S, q := Finset.sum_le_sum fun i _ ↦ hprob i
        _ = (S.card : ℝ) * q := by simp
        _ = q * (S.card : ℝ) := by ring
    have hsum_eq : ∑ i ∈ S, X_loc i (samp i) =
        (∑ i ∈ S, (E i).indicator (fun _ ↦ (1 : ℝ)) (samp i)) - ∑ i ∈ S, p i := by
      simp [X_loc, Finset.sum_sub_distrib]
    linarith
  have hmono :
      (globalMeasure 𝒟 n).real
        {samp | τ ≤ ∑ i ∈ S, (E i).indicator (fun _ ↦ (1 : ℝ)) (samp i)} ≤
      (globalMeasure 𝒟 n).real
        {samp | τ - q * (S.card : ℝ) ≤ ∑ i ∈ S, X_loc i (samp i)} :=
    measureReal_mono hsub (measure_ne_top _ _)
  have htail := hsum.measure_ge_le_of_pos hc_pos (sub_nonneg.mpr hτ)
  refine hmono.trans (htail.trans_eq ?_)
  congr 1
  rw [hcTot_eq]
  have hS_ne : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS.card_pos).ne'
  field_simp [hS_ne]
  ring

end IndicatorHoeffding

/-! ### 3. Volumetric Node Iterate and `ONE_SHOT` Error Bounds -/

section OneShotBounds

/-- Non-asymptotic volumetric tail bound for a single client's `T`-step local GD iterate
under `clientMeasure 𝒟 n i`: for any `0 < δ`, `0 ≤ r` satisfying `√d * r + 2 * L * δ < Δ`,
`(clientMeasure 𝒟 n i).real {samp_i | Δ_thresh / 2 ≤ ‖w_{i,T} - w_i^*‖} ≤`
`2 * d * (1 + 2 * D / δ)^d * exp (- minSampleSize n * r^2 / (2 * L̂^2))`. -/
theorem measureReal_localTrainGD_sub_ge_le_client {d m : ℕ} [NeZero d] [NeZero m]
    {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L D Δ_thresh η δ r : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord)
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T : ℕ)
    (hδ : 0 < δ) (hr : 0 ≤ r)
    (hmargin : Real.sqrt d * r + 2 * L * δ <
      (μ / 2) * (Δ_thresh / 2 - (1 - μ * η) ^ ((T : ℝ) / 2) * D))
    (i : Fin m) :
    (clientMeasure 𝒟 n i).real
      {samp_i : Fin (n i) → 𝒵 |
        Δ_thresh / 2 ≤
          ‖(projGDStep 𝒲 η (localEmpGrad gradF (n i) samp_i))^[T] w₀ -
            nodeMinimizer f 𝒟 𝒲 i‖} ≤
      2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) := by
  classical
  obtain ⟨N, hNW, _, hNcov, hNcard⟩ := exists_finset_isCover_of_isBoundedClosedConvex h𝒲 hδ
  have hn_le : ∀ j : Fin m, minSampleSize n ≤ n j := minSampleSize_le n
  have hsub :
      {samp_i : Fin (n i) → 𝒵 |
        Δ_thresh / 2 ≤
          ‖(projGDStep 𝒲 η (localEmpGrad gradF (n i) samp_i))^[T] w₀ -
            nodeMinimizer f 𝒟 𝒲 i‖} ⊆
      nodeNetBadEvent gradF 𝒟 n i N r := by
    intro samp_i hsamp
    by_contra hgood
    let dummy : (i' : Fin m) → Fin (n i') → 𝒵 := fun i' ↦
      if h : i' = i then h ▸ samp_i else samp_i ∘ fun _ ↦ ⟨0, Nat.pos_of_ne_zero (by
        have := lt_of_lt_of_le hn_pos (hn_le i)
        omega)⟩
    have hdum : dummy i = samp_i := by simp [dummy]
    have hgood' : dummy i ∉ nodeNetBadEvent gradF 𝒟 n i N r := by rwa [hdum]
    have hnorm := norm_localTrainGD_sub_le_of_notMem_nodeNetBadEvent hreg 𝒟 hf_meas hf_int h𝒲
      hδ.le hr hη0 hηL hw₀ n i hNcov hgood' T
    have heq_gd : localTrainGD 𝒲 gradF n dummy η T w₀ i =
        (projGDStep 𝒲 η (localEmpGrad gradF (n i) samp_i))^[T] w₀ := by
      rw [localTrainGD_def]
      congr 2
      ext w
      rw [empGrad_eq_localEmpGrad, hdum]
    rw [heq_gd] at hnorm
    have hmul : (2 / μ) * (Real.sqrt d * r + 2 * L * δ) <
        Δ_thresh / 2 - (1 - μ * η) ^ ((T : ℝ) / 2) * D := by
      have h2 := mul_lt_mul_of_pos_left hmargin (show (0 : ℝ) < 2 / μ by positivity [hreg.1])
      refine h2.trans_eq ?_
      field_simp [hreg.1.ne']
    simp only [Set.mem_ofPred_eq] at hsamp
    linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_nodeNetBadEvent_le hreg 𝒟 hf_meas n hn_pos hn_le hLhat i hNW hNcard hr)

/-- Global-measure form of `measureReal_localTrainGD_sub_ge_le_client`. -/
theorem measureReal_localTrainGD_sub_ge_le {d m : ℕ} [NeZero d] [NeZero m]
    {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L D Δ_thresh η δ r : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord)
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T : ℕ)
    (hδ : 0 < δ) (hr : 0 ≤ r)
    (hmargin : Real.sqrt d * r + 2 * L * δ <
      (μ / 2) * (Δ_thresh / 2 - (1 - μ * η) ^ ((T : ℝ) / 2) * D))
    (i : Fin m) :
    (globalMeasure 𝒟 n).real
      {samp : (i' : Fin m) → Fin (n i') → 𝒵 |
        Δ_thresh / 2 ≤ ‖localTrainGD 𝒲 gradF n samp η T w₀ i - nodeMinimizer f 𝒟 𝒲 i‖} ≤
      2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) := by
  classical
  obtain ⟨N, hNW, _, hNcov, hNcard⟩ := exists_finset_isCover_of_isBoundedClosedConvex h𝒲 hδ
  have hn_le : ∀ j : Fin m, minSampleSize n ≤ n j := minSampleSize_le n
  have hsub :
      {samp : (i' : Fin m) → Fin (n i') → 𝒵 |
        Δ_thresh / 2 ≤ ‖localTrainGD 𝒲 gradF n samp η T w₀ i - nodeMinimizer f 𝒟 𝒲 i‖} ⊆
      Function.eval i ⁻¹' nodeNetBadEvent gradF 𝒟 n i N r := by
    intro samp hsamp
    by_contra hgood
    have hnorm := norm_localTrainGD_sub_le_of_notMem_nodeNetBadEvent hreg 𝒟 hf_meas hf_int h𝒲
      hδ.le hr hη0 hηL hw₀ n i hNcov hgood T
    have hmul : (2 / μ) * (Real.sqrt d * r + 2 * L * δ) <
        Δ_thresh / 2 - (1 - μ * η) ^ ((T : ℝ) / 2) * D := by
      have h2 := mul_lt_mul_of_pos_left hmargin (show (0 : ℝ) < 2 / μ by positivity [hreg.1])
      refine h2.trans_eq ?_
      field_simp [hreg.1.ne']
    simp only [Set.mem_ofPred_eq] at hsamp
    linarith
  have hmp := measurePreserving_eval (fun i' : Fin m ↦ clientMeasure 𝒟 n i') i
  have hnode := nullMeasurableSet_nodeNetBadEvent hreg 𝒟 hf_meas n i N r
  calc
    (globalMeasure 𝒟 n).real
        {samp | Δ_thresh / 2 ≤ ‖localTrainGD 𝒲 gradF n samp η T w₀ i - nodeMinimizer f 𝒟 𝒲 i‖}
      ≤ (globalMeasure 𝒟 n).real (Function.eval i ⁻¹' nodeNetBadEvent gradF 𝒟 n i N r) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = (clientMeasure 𝒟 n i).real (nodeNetBadEvent gradF 𝒟 n i N r) := by
        rw [globalMeasure_def, Measure.real, Measure.real, hmp.measure_preimage hnode]
    _ ≤ 2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
          Real.exp (-(minSampleSize n : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) :=
        measureReal_nodeNetBadEvent_le hreg 𝒟 hf_meas n hn_pos hn_le hLhat i hNW hNcard hr

/-- Non-asymptotic volumetric `ONE_SHOT` error bound:
under `IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂`, `ε₁ < thresh < ε₂`, and
`t ≤ minClusterSize CStar`, for any `0 < δ`, `0 ≤ r` with `√d * r + 2 * L * δ < Δ`,
`(globalMeasure 𝒟 n).real {samp | ¬ EquivOptClustering (oneShotCluster thresh t ...) CStar} ≤
  2 * m * d * (1 + 2 * D / δ)^d * exp (- minSampleSize n * r^2 / (2 * L̂^2))`. -/
theorem measureReal_not_equivOptClustering_oneShot_le {d m C : ℕ} [NeZero d] [NeZero m] [NeZero C]
    {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L D ε₁ ε₂ thresh η δ r : ℝ}
    {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord)
    {CStar : Fin m → Fin C}
    (hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂)
    {t : ℕ} (ht : t ≤ minClusterSize CStar)
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T : ℕ)
    (hδ : 0 < δ) (hr : 0 ≤ r)
    (hmargin : Real.sqrt d * r + 2 * L * δ <
      (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 -
        (1 - μ * η) ^ ((T : ℝ) / 2) * D)) :
    (globalMeasure 𝒟 n).real
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        ¬ EquivOptClustering
          (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)) CStar} ≤
      2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) := by
  let Δ_thresh : ℝ := min (thresh - ε₁) (ε₂ - thresh)
  have hsub :
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        ¬ EquivOptClustering
          (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)) CStar} ⊆
      ⋃ i : Fin m,
        {samp | Δ_thresh / 2 ≤
          ‖localTrainGD 𝒲 gradF n samp η T w₀ i - nodeMinimizer f 𝒟 𝒲 i‖} := by
    intro samp hsamp
    rw [Set.mem_iUnion]
    by_contra hnone
    simp only [Set.mem_ofPred_eq] at hnone
    push Not at hnone
    exact hsamp (oneShotCluster_equivOptClustering hclust ht hnone)
  let p_node := 2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
    Real.exp (-(minSampleSize n : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))
  calc
    (globalMeasure 𝒟 n).real
        {samp | ¬ EquivOptClustering
          (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)) CStar}
      ≤ (globalMeasure 𝒟 n).real
          (⋃ i : Fin m,
            {samp | Δ_thresh / 2 ≤
              ‖localTrainGD 𝒲 gradF n samp η T w₀ i - nodeMinimizer f 𝒟 𝒲 i‖}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i : Fin m, (globalMeasure 𝒟 n).real
          {samp | Δ_thresh / 2 ≤
            ‖localTrainGD 𝒲 gradF n samp η T w₀ i - nodeMinimizer f 𝒟 𝒲 i‖} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin m, p_node := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact measureReal_localTrainGD_sub_ge_le hreg 𝒟 hf_meas hf_int h𝒲 n hn_pos hLhat
          hη0 hηL hw₀ T hδ hr hmargin i
    _ = 2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ) ^ d *
          Real.exp (-(minSampleSize n : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, p_node]
        ring

end OneShotBounds

/-! ### 4. Volumetric Cluster Survival and Impurity Bounds -/

section ClusterSurvivalAndImpurity

/-- Non-asymptotic volumetric cluster-label survival bound:
if `(t : ℝ) ≤ (5 / 8 : ℝ) * minClusterSize CStar`, `0 < δ`, `0 ≤ r`, `√d * r + 2 * L * δ < Δ`,
and the single-client volumetric tail bound satisfies
`2 * d * (1 + 2 * D / δ)^d * exp (- minSampleSize n * r^2 / (2 * L̂^2)) ≤ minClusterSize CStar /
(16 * m)`, then the probability that some cluster `c : Fin C` lacks a strict-majority proxy in
`oneShotCluster` is at most `exp (- (minClusterSize CStar)^2 / (128 * m))`. -/
theorem measureReal_missing_clusterLabel_oneShot_le {d m C : ℕ} [NeZero d] [NeZero m] [NeZero C]
    {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L D ε₁ ε₂ thresh η δ r : ℝ}
    {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord)
    {CStar : Fin m → Fin C}
    (hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂)
    {t : ℕ} (ht_le : (t : ℝ) ≤ (5 / 8 : ℝ) * (minClusterSize CStar : ℝ))
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T : ℕ)
    (hδ : 0 < δ) (hr : 0 ≤ r)
    (hmargin : Real.sqrt d * r + 2 * L * δ <
      (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 -
        (1 - μ * η) ^ ((T : ℝ) / 2) * D))
    (hq_small : 2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      (minClusterSize CStar : ℝ) / (16 * (m : ℝ))) :
    (globalMeasure 𝒟 n).real
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        ∃ c : Fin C, ¬ ∃ a ∈ activeClusters
            (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)),
          IsClusterLabel
            (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀))
            CStar (some a) c} ≤
      Real.exp (-(minClusterSize CStar : ℝ) ^ 2 / (128 * (m : ℝ))) := by
  classical
  obtain ⟨N, hNW, _, hNcov, hNcard⟩ := exists_finset_isCover_of_isBoundedClosedConvex h𝒲 hδ
  have hn_le : ∀ j : Fin m, minSampleSize n ≤ n j := minSampleSize_le n
  let E : ∀ i : Fin m, Set (Fin (n i) → 𝒵) := fun i ↦ nodeNetBadEvent gradF 𝒟 n i N r
  let q := 2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
    Real.exp (-(minSampleSize n : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))
  let τ : ℝ := (minClusterSize CStar : ℝ) / 8
  have hq0 : 0 ≤ q := by
    have hD_nn : 0 ≤ 1 + 2 * D / δ :=
      add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two h𝒲.2.2.2.1) hδ.le)
    positivity
  have hprob : ∀ i : Fin m, (clientMeasure 𝒟 n i).real (E i) ≤ q := fun i ↦
    measureReal_nodeNetBadEvent_le hreg 𝒟 hf_meas n hn_pos hn_le hLhat i hNW hNcard hr
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hτ_ge : q * (m : ℝ) ≤ τ := by
    calc
      q * (m : ℝ) ≤ ((minClusterSize CStar : ℝ) / (16 * (m : ℝ))) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hq_small hm_pos.le
      _ = (minClusterSize CStar : ℝ) / 16 := by field_simp [hm_pos.ne']
      _ ≤ (minClusterSize CStar : ℝ) / 8 := by
        linarith [show (0 : ℝ) ≤ minClusterSize CStar from Nat.cast_nonneg _]
  have hsub :
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        ∃ c : Fin C, ¬ ∃ a ∈ activeClusters
            (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)),
          IsClusterLabel
            (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀))
            CStar (some a) c} ⊆
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        τ ≤ ∑ i : Fin m, (E i).indicator (fun _ ↦ (1 : ℝ)) (samp i)} := by
    intro samp hsamp
    by_contra hlt
    have hlt' : ∑ i : Fin m, (E i).indicator (fun _ ↦ (1 : ℝ)) (samp i) < τ :=
      lt_of_not_ge hlt
    let Bad := (Finset.univ : Finset (Fin m)).filter (fun i ↦ samp i ∈ E i)
    have hBad_eq : (Bad.card : ℝ) =
        ∑ i : Fin m, (E i).indicator (fun _ ↦ (1 : ℝ)) (samp i) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hx : samp i ∈ E i <;> simp [hx]
    have hBad_lt : (Bad.card : ℝ) < (minClusterSize CStar : ℝ) / 8 := by
      rw [hBad_eq]
      exact hlt'
    have h8_all : ∀ c : Fin C, 8 * Bad.card < (clusterNodes CStar c).card := fun c ↦ by
      have h1 : ((8 * Bad.card : ℕ) : ℝ) < (minClusterSize CStar : ℝ) := by
        push_cast
        linarith
      have h1_nat : 8 * Bad.card < minClusterSize CStar := by exact_mod_cast h1
      exact lt_of_lt_of_le h1_nat (minClusterSize_le CStar c)
    have ht_all : ∀ c : Fin C, t + 3 * Bad.card ≤ (clusterNodes CStar c).card := fun c ↦ by
      have h1 : ((t + 3 * Bad.card : ℕ) : ℝ) < (minClusterSize CStar : ℝ) := by
        push_cast
        linarith
      have h1_nat : t + 3 * Bad.card < minClusterSize CStar := by exact_mod_cast h1
      exact (le_of_lt h1_nat).trans (minClusterSize_le CStar c)
    have hBad_ok : ∀ i : Fin m, i ∉ Bad →
        ‖localTrainGD 𝒲 gradF n samp η T w₀ i - nodeMinimizer f 𝒟 𝒲 i‖ <
          min (thresh - ε₁) (ε₂ - thresh) / 2 := fun i hi ↦ by
      have hiE : samp i ∉ E i := fun hi' ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩)
      have hnorm := norm_localTrainGD_sub_le_of_notMem_nodeNetBadEvent hreg 𝒟 hf_meas hf_int h𝒲
        hδ.le hr hη0 hηL hw₀ n i hNcov hiE T
      have hmul : (2 / μ) * (Real.sqrt d * r + 2 * L * δ) <
          min (thresh - ε₁) (ε₂ - thresh) / 2 - (1 - μ * η) ^ ((T : ℝ) / 2) * D := by
        have h2 := mul_lt_mul_of_pos_left hmargin (show (0 : ℝ) < 2 / μ by positivity [hreg.1])
        refine h2.trans_eq ?_
        field_simp [hreg.1.ne']
      linarith
    rcases hsamp with ⟨c, hc⟩
    exact hc (exists_isClusterLabel_oneShotCluster_of_bad_lt hclust c Bad hBad_ok
      (h8_all c) (ht_all c))
  have hhoeff := measureReal_sum_indicator_ge_le 𝒟 n E
    (fun i ↦ nullMeasurableSet_nodeNetBadEvent hreg 𝒟 hf_meas n i N r) hq0 hprob
    (Finset.univ_nonempty (α := Fin m)) (by simpa [Finset.card_fin] using hτ_ge)
  have hmono := measureReal_mono hsub (measure_ne_top (globalMeasure 𝒟 n) _)
  refine hmono.trans (hhoeff.trans ?_)
  simp only [Finset.card_fin]
  have hdiff : (minClusterSize CStar : ℝ) / 16 ≤ τ - q * (m : ℝ) := by
    have hqm : q * (m : ℝ) ≤ (minClusterSize CStar : ℝ) / 16 := by
      calc
        q * (m : ℝ) ≤ ((minClusterSize CStar : ℝ) / (16 * (m : ℝ))) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hq_small hm_pos.le
        _ = (minClusterSize CStar : ℝ) / 16 := by field_simp [hm_pos.ne']
    dsimp only [τ]
    linarith
  refine Real.exp_le_exp.mpr ?_
  have hsq : ((minClusterSize CStar : ℝ) / 16) ^ 2 ≤ (τ - q * (m : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiff 2
  have hexp :
      -2 * (τ - q * (m : ℝ)) ^ 2 / (m : ℝ) ≤
        -2 * ((minClusterSize CStar : ℝ) / 16) ^ 2 / (m : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hm_pos.le
    linarith
  refine hexp.trans_eq ?_
  ring

/-- Non-asymptotic volumetric bounded-impurity guarantee:
if `0 < α < 1/2`, `0 < δ`, `0 ≤ r`, `√d * r + 2 * L * δ < Δ`, and
`2 * d * (1 + 2 * D / δ)^d * exp (- minSampleSize n * r^2 / (2 * L̂^2)) ≤ α * t / (8 * m)`, then
the probability that some active cluster of `oneShotCluster` lacks a strict-majority cluster label
with `< α` fraction of impurities is at most `exp (- α^2 * t^2 / (32 * m))`. -/
theorem measureReal_impurity_ge_oneShot_le {d m C : ℕ} [NeZero d] [NeZero m]
    {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L D ε₁ ε₂ thresh α η δ r : ℝ}
    {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord)
    {CStar : Fin m → Fin C}
    (hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂)
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (t : ℕ)
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T : ℕ)
    (hδ : 0 < δ) (hr : 0 ≤ r)
    (hmargin : Real.sqrt d * r + 2 * L * δ <
      (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 -
        (1 - μ * η) ^ ((T : ℝ) / 2) * D))
    (hq_small : 2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      α * (t : ℝ) / (8 * (m : ℝ))) :
    (globalMeasure 𝒟 n).real
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        ∃ a ∈ activeClusters
            (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)),
          ¬ ∃ cMax : Fin C,
            IsClusterLabel
              (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀))
              CStar (some a) cMax ∧
            (((clusterNodes
                (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀))
                (some a)).filter (fun i ↦ CStar i ≠ cMax)).card : ℝ) <
              α * ((clusterNodes
                (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀))
                (some a)).card : ℝ)} ≤
      Real.exp (-α ^ 2 * (t : ℝ) ^ 2 / (32 * (m : ℝ))) := by
  classical
  obtain ⟨N, hNW, _, hNcov, hNcard⟩ := exists_finset_isCover_of_isBoundedClosedConvex h𝒲 hδ
  have hn_le : ∀ j : Fin m, minSampleSize n ≤ n j := minSampleSize_le n
  let E : ∀ i : Fin m, Set (Fin (n i) → 𝒵) := fun i ↦ nodeNetBadEvent gradF 𝒟 n i N r
  let q := 2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
    Real.exp (-(minSampleSize n : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))
  let τ : ℝ := α * (t : ℝ) / 4
  have hq0 : 0 ≤ q := by
    have hD_nn : 0 ≤ 1 + 2 * D / δ :=
      add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two h𝒲.2.2.2.1) hδ.le)
    positivity
  have hprob : ∀ i : Fin m, (clientMeasure 𝒟 n i).real (E i) ≤ q := fun i ↦
    measureReal_nodeNetBadEvent_le hreg 𝒟 hf_meas n hn_pos hn_le hLhat i hNW hNcard hr
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hτ_ge : q * (m : ℝ) ≤ τ := by
    calc
      q * (m : ℝ) ≤ (α * (t : ℝ) / (8 * (m : ℝ))) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hq_small hm_pos.le
      _ = α * (t : ℝ) / 8 := by field_simp [hm_pos.ne']
      _ ≤ α * (t : ℝ) / 4 := by
        have : 0 ≤ α * (t : ℝ) := mul_nonneg hα0.le ht0
        linarith
  have hsub :
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        ∃ a ∈ activeClusters
            (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)),
          ¬ ∃ cMax : Fin C,
            IsClusterLabel
              (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀))
              CStar (some a) cMax ∧
            (((clusterNodes
                (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀))
                (some a)).filter (fun i ↦ CStar i ≠ cMax)).card : ℝ) <
              α * ((clusterNodes
                (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀))
                (some a)).card : ℝ)} ⊆
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        τ ≤ ∑ i : Fin m, (E i).indicator (fun _ ↦ (1 : ℝ)) (samp i)} := by
    intro samp hsamp
    by_contra hlt
    have hlt' : ∑ i : Fin m, (E i).indicator (fun _ ↦ (1 : ℝ)) (samp i) < τ :=
      lt_of_not_ge hlt
    let Bad := (Finset.univ : Finset (Fin m)).filter (fun i ↦ samp i ∈ E i)
    have hBad_eq : (Bad.card : ℝ) =
        ∑ i : Fin m, (E i).indicator (fun _ ↦ (1 : ℝ)) (samp i) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hx : samp i ∈ E i <;> simp [hx]
    have hBad_lt : 4 * (Bad.card : ℝ) < α * (t : ℝ) := by
      rw [hBad_eq]
      dsimp only [τ] at hlt'
      linarith
    have hBad_ok : ∀ i : Fin m, i ∉ Bad →
        ‖localTrainGD 𝒲 gradF n samp η T w₀ i - nodeMinimizer f 𝒟 𝒲 i‖ <
          min (thresh - ε₁) (ε₂ - thresh) / 2 := fun i hi ↦ by
      have hiE : samp i ∉ E i := fun hi' ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩)
      have hnorm := norm_localTrainGD_sub_le_of_notMem_nodeNetBadEvent hreg 𝒟 hf_meas hf_int h𝒲
        hδ.le hr hη0 hηL hw₀ n i hNcov hiE T
      have hmul : (2 / μ) * (Real.sqrt d * r + 2 * L * δ) <
          min (thresh - ε₁) (ε₂ - thresh) / 2 - (1 - μ * η) ^ ((T : ℝ) / 2) * D := by
        have h2 := mul_lt_mul_of_pos_left hmargin (show (0 : ℝ) < 2 / μ by positivity [hreg.1])
        refine h2.trans_eq ?_
        field_simp [hreg.1.ne']
      linarith
    rcases hsamp with ⟨a, ha, hnot⟩
    exact hnot (impurity_lt_of_oneShotCluster_of_bad_lt hclust hα0 hα1 Bad hBad_ok hBad_lt ha)
  have hhoeff := measureReal_sum_indicator_ge_le 𝒟 n E
    (fun i ↦ nullMeasurableSet_nodeNetBadEvent hreg 𝒟 hf_meas n i N r) hq0 hprob
    (Finset.univ_nonempty (α := Fin m)) (by simpa [Finset.card_fin] using hτ_ge)
  have hmono := measureReal_mono hsub (measure_ne_top (globalMeasure 𝒟 n) _)
  refine hmono.trans (hhoeff.trans ?_)
  simp only [Finset.card_fin]
  have hdiff : α * (t : ℝ) / 8 ≤ τ - q * (m : ℝ) := by
    have hqm : q * (m : ℝ) ≤ α * (t : ℝ) / 8 := by
      calc
        q * (m : ℝ) ≤ (α * (t : ℝ) / (8 * (m : ℝ))) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hq_small hm_pos.le
        _ = α * (t : ℝ) / 8 := by field_simp [hm_pos.ne']
    dsimp only [τ]
    linarith
  refine Real.exp_le_exp.mpr ?_
  have hsq : (α * (t : ℝ) / 8) ^ 2 ≤ (τ - q * (m : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiff 2
  have hexp :
      -2 * (τ - q * (m : ℝ)) ^ 2 / (m : ℝ) ≤
        -2 * (α * (t : ℝ) / 8) ^ 2 / (m : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hm_pos.le
    linarith
  refine hexp.trans_eq ?_
  ring

end ClusterSurvivalAndImpurity

end Papers.arxiv_2210_11538

end
