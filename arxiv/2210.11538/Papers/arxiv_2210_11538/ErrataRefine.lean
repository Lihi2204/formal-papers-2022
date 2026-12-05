module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harshvardhan, Avishek Ghosh, Arya Mazumdar,
   "An Improved Algorithm for Clustered Federated Learning", arXiv:2210.11538 (v1),
   https://arxiv.org/abs/2210.11538v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11538.ClusterConvergence
public import Papers.arxiv_2210_11538.ErrataModels

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Counterexamples for Single-Step and Multi-Step `REFINE()` (`arXiv:2210.11538v1`)

Constructs explicit counterexamples on canonical `IsRegularSampleLoss`, `IsBoundedClosedConvex`,
`IsClusteringStructure`, `globalMeasure`, and `resampledMeasure` models refuting the single-step
and multi-step `REFINE()` misclustering bounds in `arXiv:2210.11538`:

1. **Single-step `REFINE()` (`erratum_thm_refine_counterexample`)**:
   For arbitrary positive constants `(u, a₁, a₂, a₃, b₂, ρ₁, ρ₂, Δ₀)` with `ρ₂ < 1` and
   thresholds `(m₀, n₀)`, constructs a 1D, 2-cluster (`C = 2`), `m ≥ m₀`,
   `minSampleSize n ≥ n₀` model with `t = minClusterSize CStar > 0`, `η = 1 / L`, `ε₁ = 0`,
   `H_grad = 0`, and `Δ = Δ' ≥ Δ₀` satisfying both the initialization and refinement
   sample-complexity side conditions, such that for EVERY `β ∈ (0, 1/2)`, `γ₁ ∈ (1, 2)`, and
   `γ₂ ∈ (1, 2 - μ B / (2 Δ))`, both the explicit five-term upper bound and `(ρ₁ / m^(1 - ρ₂)) p`
   are strictly smaller than both the resampled (`srFcaResampled ... 1`) and single-batch
   (`srFca ... 1`) misclustering probabilities (`≥ 3 / 32`).
2. **Multi-step `REFINE()` (`erratum_multistep_refine_counterexample`)**:
   For arbitrary `ρ₁ ∈ (0, 1)`, `ρ₂ > 0`, `b₂ > 0`, and `n₀ : ℕ`, constructs a 16-client,
   2-cluster (`c_min = 8`, `t = 4`, `β = 1/4`, `μ = L = η = T = 1`, `H_grad = 0`) model with
   `minSampleSize n ≥ n₀` such that for EVERY `R ≥ 1`, `((ρ₂ / m^(1 - ρ₁)) p)^R` is strictly
   smaller than the `R`-step resampled misclustering probability under `resampledMeasure 𝒟 n R`.

## Main declarations

* `Papers.arxiv_2210_11538.erratum_thm_refine_counterexample`,
  `Papers.arxiv_2210_11538.erratum_multistep_refine_counterexample`.

## Source correspondence

* `theoretical_results.tex`: Theorems `\label{thm:refine}` and
  Multi-step `REFINE()`.
* `proof.tex`: Appendix D.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2210_11538

/-! ### 1. Scaled Loss Regularity, Minimizers, and Step-Size Cancellation -/

section ScaledHelpers

private lemma scaledLq_mul_regular {μ M : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M) :
    IsRegularSampleLoss (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2)
      μ μ (fun _ ↦ μ * (2 + M))
      (fun w z ↦ μ * scaledLqLoss M w z)
      (fun w z ↦ μ • scaledLqGrad M w z) := by
  have hbase := isRegularSampleLoss_scaledLqLoss hM
  have hder : ∀ z (w : EuclideanSpace ℝ (Fin 1)),
      HasFDerivAt (fun u ↦ μ * scaledLqLoss M u z)
        (innerSL ℝ (μ • scaledLqGrad M w z)) w := by
    intro z w
    refine ((scaledLqLoss_hasFDerivAt M w z).const_smul μ).congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  refine ⟨hμ, hμ, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · refine strongConvexOn_iff_convex.mpr ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    have hlin : ∀ w : EuclideanSpace ℝ (Fin 1),
        μ * scaledLqLoss M w z - μ / 2 * ‖w‖ ^ 2 = -(μ * M * clamp1 z * coord w 0) :=
      fun w ↦ by rw [scaledLqLoss_def]; ring
    dsimp only
    rw [hlin, hlin, hlin]
    simp only [coord_add, coord_smul, smul_eq_mul]
    linarith
  · refine ⟨hμ.le, hder z, fun x y ↦ ?_⟩
    have hsub : μ • scaledLqGrad M x z - μ • scaledLqGrad M y z = μ • (x - y) := by
      rw [← smul_sub, scaledLqGrad_def, scaledLqGrad_def]
      congr 1
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hμ.le]
  · refine ⟨fun _ ↦ mul_nonneg hμ.le (by linarith), hder z, fun w hw k ↦ ?_⟩
    have hk_base := (hbase.2.2.2.2 z).2.2 w hw k
    rw [coord_smul, abs_mul, abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_left hk_base hμ.le

private lemma aestronglyMeasurable_mul_scaledLqLoss {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    (μ M : ℝ) (i : Fin m) (w : EuclideanSpace ℝ (Fin 1)) :
    AEStronglyMeasurable (fun z ↦ μ * scaledLqLoss M w z) (𝒟 i) := by
  have hcont : Continuous (fun z : ℝ ↦ μ * ((1 / 2) * ‖w‖ ^ 2 - M * clamp1 z * coord w 0)) :=
    continuous_const.mul
      (continuous_const.sub ((continuous_const.mul continuous_clamp1).mul continuous_const))
  exact hcont.aestronglyMeasurable

private lemma integrable_mul_scaledLqLoss {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (𝒟 i)] (μ M : ℝ) (i : Fin m)
    (w : EuclideanSpace ℝ (Fin 1)) :
    Integrable (fun z ↦ μ * scaledLqLoss M w z) (𝒟 i) := by
  have h1 : Integrable (fun _ : ℝ ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (𝒟 i) := integrable_const _
  have h2 : Integrable (fun z : ℝ ↦ M * clamp1 z * coord w 0) (𝒟 i) := by
    have h := ((integrable_clamp1 (𝒟 i)).const_mul M).mul_const (coord w 0)
    exact h.congr (Eventually.of_forall fun _ ↦ rfl)
  exact ((h1.sub h2).const_mul μ).congr (Eventually.of_forall fun _ ↦ rfl)

private lemma popLoss_mul_scaledLqLoss {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (𝒟 i)] (μ M : ℝ) (i : Fin m)
    (w : EuclideanSpace ℝ (Fin 1)) :
    popLoss (fun u z ↦ μ * scaledLqLoss M u z) 𝒟 i w =
      (μ / 2) * ‖w‖ ^ 2 - (μ * (M * ∫ z, clamp1 z ∂(𝒟 i))) * coord w 0 := by
  rw [popLoss_def, integral_const_mul, ← popLoss_def, popLoss_scaledLqLoss]; ring

private lemma nodeMinimizer_mul_scaledLqLoss_of_bound {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (𝒟 i)] {μ : ℝ} (hμ : 0 < μ) (M : ℝ) (i : Fin m)
    (hb : |M * ∫ z, clamp1 z ∂(𝒟 i)| ≤ 2) :
    nodeMinimizer (fun u z ↦ μ * scaledLqLoss M u z) 𝒟 (Metric.closedBall 0 2) i =
      ofCoord ![M * ∫ z, clamp1 z ∂(𝒟 i)] := by
  rw [nodeMinimizer_def]
  have hF : popLoss (fun u z ↦ μ * scaledLqLoss M u z) 𝒟 i =
      fun w ↦ (μ / 2) * ‖w‖ ^ 2 - (μ * (M * ∫ z, clamp1 z ∂(𝒟 i))) * coord w 0 := by
    ext w; exact popLoss_mul_scaledLqLoss 𝒟 μ M i w
  have hdiv : μ * (M * ∫ z, clamp1 z ∂(𝒟 i)) / μ = M * ∫ z, clamp1 z ∂(𝒟 i) := by
    field_simp [hμ.ne']
  rw [hF, argminOn_quad_interior hμ (by simpa [hdiv] using hb), hdiv]

private lemma nodeMinimizer_mul_scaledLqLoss_rademacher {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (𝒟 i)] {μ : ℝ} (hμ : 0 < μ) (M : ℝ) {i : Fin m}
    (h𝒟 : 𝒟 i = TauCeti.Probability.rademacherMeasure) :
    nodeMinimizer (fun u z ↦ μ * scaledLqLoss M u z) 𝒟 (Metric.closedBall 0 2) i = 0 := by
  have hint : ∫ z, clamp1 z ∂(𝒟 i) = 0 := by
    rw [h𝒟, TauCeti.Probability.integral_rademacherMeasure,
      clamp1_eq_self (by norm_num), clamp1_eq_self (by norm_num)]; norm_num
  have hb : |M * ∫ z, clamp1 z ∂(𝒟 i)| ≤ 2 := by rw [hint, mul_zero, abs_zero]; norm_num
  rw [nodeMinimizer_mul_scaledLqLoss_of_bound 𝒟 hμ M i hb, hint, mul_zero]
  ext k; fin_cases k; simp

private lemma nodeMinimizer_mul_scaledLqLoss_dirac {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (𝒟 i)] {μ : ℝ} (hμ : 0 < μ) (M z : ℝ) {i : Fin m}
    (h𝒟 : 𝒟 i = Measure.dirac z) (hz : |z| ≤ 1) (hMz : |M * z| ≤ 2) :
    nodeMinimizer (fun u z' ↦ μ * scaledLqLoss M u z') 𝒟 (Metric.closedBall 0 2) i =
      ofCoord ![M * z] := by
  have hint : ∫ t, clamp1 t ∂(𝒟 i) = z := by rw [h𝒟, integral_dirac, clamp1_eq_self hz]
  rw [nodeMinimizer_mul_scaledLqLoss_of_bound 𝒟 hμ M i (by simpa [hint] using hMz), hint]

private lemma popGrad_mul_scaledLqGrad {m : ℕ} (𝒟 : Fin m → Measure ℝ) (μ M : ℝ) (i : Fin m)
    (w : EuclideanSpace ℝ (Fin 1)) :
    popGrad (fun u z ↦ μ • scaledLqGrad M u z) 𝒟 i w = μ • popGrad (scaledLqGrad M) 𝒟 i w := by
  rw [popGrad_def, integral_smul, popGrad_def]

private lemma empGrad_mul_scaledLqGrad {m : ℕ} (μ M : ℝ) (n : Fin m → ℕ)
    (samp : (i : Fin m) → Fin (n i) → ℝ) (i : Fin m) (w : EuclideanSpace ℝ (Fin 1)) :
    empGrad (fun u z ↦ μ • scaledLqGrad M u z) n samp i w =
      μ • empGrad (scaledLqGrad M) n samp i w := by
  rw [empGrad_def, empGrad_def, ← Finset.smul_sum, smul_smul, smul_smul, mul_comm]

private lemma localTrainGD_mul_scaledLqGrad_inv {m : ℕ}
    (𝒲 : Set (EuclideanSpace ℝ (Fin 1))) {μ : ℝ} (hμ : μ ≠ 0) (M : ℝ) (n : Fin m → ℕ)
    (samp : (i : Fin m) → Fin (n i) → ℝ) (T : ℕ) (w₀ : EuclideanSpace ℝ (Fin 1)) :
    localTrainGD 𝒲 (fun u z ↦ μ • scaledLqGrad M u z) n samp (1 / μ) T w₀ =
      localTrainGD 𝒲 (scaledLqGrad M) n samp 1 T w₀ := by
  ext i k; rw [localTrainGD_def, localTrainGD_def]
  have hstep : projGDStep 𝒲 (1 / μ) (empGrad (fun u z ↦ μ • scaledLqGrad M u z) n samp i) =
      projGDStep 𝒲 1 (empGrad (scaledLqGrad M) n samp i) := by
    ext w k'
    rw [projGDStep_def, projGDStep_def, empGrad_mul_scaledLqGrad, smul_smul,
      one_div_mul_cancel hμ, one_smul]
  rw [hstep]

end ScaledHelpers

/-! ### 2. Singleton Collapse and Measurability Helpers -/

section CollapseHelpers

private lemma oneShotCluster_single_active_of_mid_outlier {K : ℕ} (hK : 2 ≤ K)
    (wLocal : Fin (2 * K) → EuclideanSpace ℝ (Fin 1))
    (hw0 : wLocal ⟨0, by omega⟩ = ofCoord ![2])
    (hwMid : ∀ i : Fin (2 * K), i.1 ≠ 0 → i.1 < K → wLocal i = 0)
    (hwTop : ∀ i : Fin (2 * K), K ≤ i.1 → wLocal i = ofCoord ![2]) :
    ∃ rep : Fin (2 * K), activeClusters (oneShotCluster 1 K wLocal) = {rep} := by
  classical
  let m : ℕ := 2 * K
  let i0 : Fin m := ⟨0, by omega⟩
  let CStar : Fin m → Fin 2 := fun i ↦ if i.1 < K then 0 else 1
  have hc0 : (clusterNodes CStar 0).card = K := by
    have heq : clusterNodes CStar 0 =
        Finset.univ.image (fun r : Fin K ↦ (⟨r.1, by omega⟩ : Fin m)) := by
      ext i
      simp only [mem_clusterNodes_iff, Finset.mem_image, Finset.mem_univ, true_and, CStar]
      constructor
      · intro hi
        by_cases hK' : i.1 < K
        · exact ⟨⟨i.1, hK'⟩, Fin.ext rfl⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hK'] at hi; exact absurd hi (by decide)
      · rintro ⟨r, rfl⟩; simp [r.2]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦
      Fin.ext (by simpa using congrArg Fin.val h)), Finset.card_fin]
  let Q : Fin m → Fin 2 := fun i ↦ if i.1 ≠ 0 ∧ i.1 < K then 0 else 1
  have hQ0 : Q i0 = 1 := by simp [Q, i0]
  have hQ_mid : ∀ x : Fin m, x.1 ≠ 0 → x.1 < K → Q x = 0 := fun x hx0 hxK ↦ by
    simp [Q, hx0, hxK]
  have hQ_top : ∀ x : Fin m, K ≤ x.1 → Q x = 1 := fun x hxK ↦ by
    simp [Q, show ¬ (x.1 ≠ 0 ∧ x.1 < K) by omega]
  have hw_high : ∀ x : Fin m, ¬ (x.1 ≠ 0 ∧ x.1 < K) → wLocal x = ofCoord ![2] := fun x hx ↦ by
    by_cases hx0 : x.1 = 0
    · have : x = i0 := Fin.ext hx0; rw [this]; exact hw0
    · exact hwTop x (by omega)
  have hdist2 : ‖(0 : EuclideanSpace ℝ (Fin 1)) - ofCoord ![2]‖ = 2 := by
    rw [zero_sub, norm_neg, norm_ofCoord_one]; norm_num
  have hQ : ∀ u v : Fin m, u ≠ v → (Q u = Q v ↔ thresholdAdj 1 wLocal u v) := by
    intro u v huv
    rw [thresholdAdj_iff]
    by_cases hu : u.1 ≠ 0 ∧ u.1 < K <;> by_cases hv : v.1 ≠ 0 ∧ v.1 < K
    · rw [hQ_mid u hu.1 hu.2, hQ_mid v hv.1 hv.2, hwMid u hu.1 hu.2, hwMid v hv.1 hv.2]
      simp [huv]
    · have hQv : Q v = 1 := by simp [Q, hv]
      rw [hQ_mid u hu.1 hu.2, hQv, hwMid u hu.1 hu.2, hw_high v hv, hdist2]
      constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨_, hle⟩; linarith
    · have hQu : Q u = 1 := by simp [Q, hu]
      rw [hQu, hQ_mid v hv.1 hv.2, hw_high u hu, hwMid v hv.1 hv.2,
        norm_sub_rev (ofCoord ![2]) 0, hdist2]
      constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨_, hle⟩; linarith
    · have hQu : Q u = 1 := by simp [Q, hu]
      have hQv : Q v = 1 := by simp [Q, hv]
      rw [hQu, hQv, hw_high u hu, hw_high v hv]
      simp [huv]
  have hP := (@optCorrCluster_eq_of_zero_cost (Fin m) (Fin 2) _ _
    (thresholdAdj 1 wLocal) (Classical.decRel _) Q hQ).1
  let P := @optCorrCluster (Fin m) _ _ (thresholdAdj 1 wLocal) (Classical.decRel _)
  have hcard_mid : ∀ i : Fin m, i.1 ≠ 0 → i.1 < K → (clusterNodes P (P i)).card < K := by
    intro i hi0 hiK
    have hsub : clusterNodes P (P i) ⊆ clusterNodes CStar 0 \ {i0} := by
      intro j hj
      rw [mem_clusterNodes_iff, hP j i, hQ_mid i hi0 hiK] at hj
      by_cases hj0 : j.1 = 0
      · have : j = i0 := Fin.ext hj0; rw [this, hQ0] at hj; exact absurd hj (by decide)
      · by_cases hjK : j.1 < K
        · exact Finset.mem_sdiff.mpr ⟨by simp [mem_clusterNodes_iff, CStar, hjK],
            fun hji0 ↦ hj0 (by rw [Finset.mem_singleton.mp hji0])⟩
        · rw [hQ_top j (by omega)] at hj; exact absurd hj (by decide)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
      (by simp [mem_clusterNodes_iff, CStar, i0, show 0 < K by omega])),
      hc0, Finset.card_singleton] at hle
    omega
  have hcard0 : K ≤ (clusterNodes P (P i0)).card := by
    have hsub : Finset.univ.image (fun r : Fin K ↦ (⟨K + r.1, by omega⟩ : Fin m)) ⊆
        clusterNodes P (P i0) := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
      rw [mem_clusterNodes_iff, hP _ i0, hQ0, hQ_top _ (Nat.le_add_right K r.1)]
    have himg : (Finset.univ.image (fun r : Fin K ↦ (⟨K + r.1, by omega⟩ : Fin m))).card = K := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]
    exact himg ▸ Finset.card_le_card hsub
  have hos_eq : ∀ i : Fin m,
      oneShotCluster 1 K wLocal i =
        if i.1 ≠ 0 ∧ i.1 < K then none else some (P i0) := fun i ↦ by
    rw [oneShotCluster_def]
    dsimp only
    by_cases hi : i.1 ≠ 0 ∧ i.1 < K
    · have hlt := hcard_mid i hi.1 hi.2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hlt)]
    · have hPi : P i = P i0 := (hP i i0).mpr (by rw [hQ0]; simp [Q, hi])
      have hcard_i : K ≤ (clusterNodes
          (@optCorrCluster (Fin m) _ _ (thresholdAdj 1 wLocal) (Classical.decRel _))
          (@optCorrCluster (Fin m) _ _ (thresholdAdj 1 wLocal) (Classical.decRel _) i)).card := by
        change K ≤ (clusterNodes P (P i)).card; rw [hPi]; exact hcard0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
        ite_eq_left_iff.mpr fun h ↦ absurd hcard_i h]
      exact congrArg some hPi
  refine ⟨P i0, ?_⟩
  ext c
  simp only [mem_activeClusters_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi⟩
    rw [hos_eq i] at hi
    split_ifs at hi
    exact (Option.some.inj hi).symm
  · rintro rfl
    refine ⟨i0, ?_⟩
    rw [hos_eq i0]
    simp [i0]

end CollapseHelpers

/-! ### 3. Counterexample to Single-Step `REFINE()` (`thm:refine`) -/

section ThmRefine

/-- Counterexample to Theorem `\label{thm:refine}` (`theoretical_results.tex:64–75`,
`proof.tex:299–312`): for arbitrary positive constants `(u, a₁, a₂, a₃, b₂, ρ₁, ρ₂, Δ₀)` with
`ρ₂ < 1` and thresholds `(m₀, n₀)`, there exists a genuine 1D, 2-cluster (`C = 2 > 1`)
`IsRegularSampleLoss` system with `m ≥ m₀`, `minSampleSize n ≥ n₀`,
`t = minClusterSize CStar > 0`, `0 < η ≤ 1 / L`, `ε₁ < thresh < ε₂`, zero gradient
heterogeneity, `Δ₀ ≤ Δ`, and `0 < Δ'`, satisfying both the `thm:init` and `thm:refine`
sample-complexity side conditions, such that for EVERY `β ∈ (0, 1/2)`, `γ₁ ∈ (1, 2)`, and
`γ₂ ∈ (1, 2 - μ B / (2 Δ))`, both the explicit five-term upper bound and `(ρ₁ / m^(1 - ρ₂)) * p`
are strictly smaller than both the resampled (`srFcaResampled ... 1`) and single-batch
(`srFca ... 1`) misclustering probabilities (`≥ 3 / 32`). -/
theorem erratum_thm_refine_counterexample
    (u a₁ a₂ a₃ b₂ ρ₁ ρ₂ Δ₀ : ℝ)
    (hu : 0 < u) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hb₂ : 0 < b₂)
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hρ₂_lt : ρ₂ < 1) (_hΔ₀ : 0 < Δ₀)
    (m₀ n₀ : ℕ) :
    ∃ (d m C : ℕ) (_ : NeZero d) (_ : NeZero m) (_ : NeZero C)
      (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (μ L D ε₁ ε₂ thresh η : ℝ)
      (Lcoord : Fin d → ℝ)
      (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (gradF : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
      (𝒟 : Fin m → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (𝒟 i))
      (n : Fin m → ℕ) (CStar : Fin m → Fin C) (t T : ℕ)
      (w₀ : EuclideanSpace ℝ (Fin d)),
      1 < C ∧
      m₀ ≤ m ∧
      n₀ ≤ minSampleSize n ∧
      IsRegularSampleLoss 𝒲 μ L Lcoord f gradF ∧
      (∀ i w, AEStronglyMeasurable (f w) (𝒟 i)) ∧
      (∀ i, Integrable (f w₀) (𝒟 i)) ∧
      IsBoundedClosedConvex 𝒲 D ∧
      0 < minSampleSize n ∧
      0 < euclidLipNorm Lcoord ∧
      IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂ ∧
      ε₁ < thresh ∧ thresh < ε₂ ∧
      0 < t ∧ t = minClusterSize CStar ∧
      0 < η ∧ η ≤ 1 / L ∧ w₀ ∈ 𝒲 ∧ 0 < T ∧
      (∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
        |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ 0) ∧
      let Lhat : ℝ := euclidLipNorm Lcoord
      let Δ : ℝ := (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 -
        (1 - μ * η) ^ ((T : ℝ) / 2) * D)
      let B : ℝ := Real.sqrt (2 * Lhat * ε₁ / μ)
      let Δ' : ℝ := Δ - μ * B / 2
      let c_min : ℕ := minClusterSize CStar
      Δ₀ ≤ Δ ∧ 0 < Δ ∧ 0 < Δ' ∧
      u * (d : ℝ) ≤ ((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * Δ ^ ((4 : ℝ) / 3)) /
        (D ^ ((2 : ℝ) / 3) * Lhat ^ ((2 : ℝ) / 3)) ∧
      u * (d : ℝ) ≤ min
        (((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * Δ' ^ ((4 : ℝ) / 3)) / D ^ ((2 : ℝ) / 3))
        (((minSampleSize n : ℝ) ^ 2 * Δ' ^ 2) / (Lhat ^ 2 * Real.log (c_min : ℝ))) ∧
      ∀ (β γ₁ γ₂ : ℝ), 0 < β → β < 1 / 2 → 1 < γ₁ → γ₁ < 2 →
        1 < γ₂ → γ₂ < 2 - μ * B / (2 * Δ) →
        β * (t : ℝ) ≤ (c_min : ℝ) ∧
        let p : ℝ := (m : ℝ) * (d : ℝ) * Real.exp (-(minSampleSize n : ℝ) * b₂ * Δ /
          (Lhat * Real.sqrt d))
        let fiveTerm : ℝ :=
          ((m : ℝ) / (c_min : ℝ)) * Real.exp (-a₁ * (c_min : ℝ)) +
          ((m : ℝ) / (t : ℝ)) * Real.exp (-a₂ * (m : ℝ)) +
          (1 - β) * (m : ℝ) * (p / (m : ℝ)) ^ γ₁ +
          (m : ℝ) * (p / (m : ℝ)) ^ γ₂ +
          8 * (d : ℝ) * ((m : ℝ) / (t : ℝ)) *
            Real.exp (-a₃ * (minSampleSize n : ℝ) * Δ' / (2 * Lhat))
        let rhoTerm : ℝ := (ρ₁ / (m : ℝ) ^ (1 - ρ₂)) * p
        fiveTerm < (resampledMeasure 𝒟 n 1).real {samps |
          ¬ EquivOptClustering
            (srFcaResampled 𝒲 gradF n β η thresh t T 1 w₀ samps).1 CStar} ∧
        fiveTerm < (globalMeasure 𝒟 n).real {samp |
          ¬ EquivOptClustering
            (srFca 𝒲 gradF n samp β η thresh t T 1 w₀).1 CStar} ∧
        rhoTerm < (resampledMeasure 𝒟 n 1).real {samps |
          ¬ EquivOptClustering
            (srFcaResampled 𝒲 gradF n β η thresh t T 1 w₀ samps).1 CStar} ∧
        rhoTerm < (globalMeasure 𝒟 n).real {samp |
          ¬ EquivOptClustering
            (srFca 𝒲 gradF n samp β η thresh t T 1 w₀).1 CStar} := by
  classical
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (90 / a₁ + 1)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (45 / a₂ + 1)
  let K : ℕ := max (max K₁ K₂) (max m₀ 2)
  have hK_ge2 : 2 ≤ K := (le_max_right m₀ 2).trans (le_max_right _ _)
  have hK_pos : 0 < K := by omega
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have ha₁K : 90 < a₁ * (K : ℝ) := by
    have h1 : 90 / a₁ < (K : ℝ) := by
      have : (K₁ : ℝ) ≤ (K : ℝ) :=
        Nat.cast_le.mpr ((le_max_left K₁ K₂).trans (le_max_left _ _))
      linarith
    exact ((div_lt_iff₀ ha₁).mp h1).trans_eq (mul_comm _ _)
  have ha₂K : 45 < a₂ * (K : ℝ) := by
    have h1 : 45 / a₂ < (K : ℝ) := by
      have : (K₂ : ℝ) ≤ (K : ℝ) :=
        Nat.cast_le.mpr ((le_max_right K₁ K₂).trans (le_max_left _ _))
      linarith
    exact ((div_lt_iff₀ ha₂).mp h1).trans_eq (mul_comm _ _)
  have hexp_K :
      2 * Real.exp (-a₁ * (K : ℝ)) + 2 * Real.exp (-a₂ * (2 * (K : ℝ))) < 3 / 64 := by
    have h1 : Real.exp (-a₁ * (K : ℝ)) ≤ 1 / (a₁ * (K : ℝ)) := by
      rw [neg_mul]; exact real_exp_neg_le_inv_of_pos (by linarith)
    have h2 : Real.exp (-a₂ * (2 * (K : ℝ))) ≤ 1 / (2 * a₂ * (K : ℝ)) := by
      have harg : -a₂ * (2 * (K : ℝ)) = -(2 * a₂ * (K : ℝ)) := by ring
      rw [harg]
      exact real_exp_neg_le_inv_of_pos (by linarith)
    have hinv1 : 1 / (a₁ * (K : ℝ)) < 1 / 90 :=
      one_div_lt_one_div_of_lt (by norm_num) ha₁K
    have hinv2 : 1 / (2 * a₂ * (K : ℝ)) < 1 / 90 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith
  let m : ℕ := 2 * K
  have hm_pos : 0 < m := by omega
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hm_ge : m₀ ≤ m := by
    have : m₀ ≤ K := (le_max_left m₀ 2).trans (le_max_right _ _)
    omega
  let c_exp : ℝ := min (a₃ / 8) (b₂ / 4)
  let ε_tail : ℝ := min ((3 / 64 : ℝ) / (4 * (K : ℝ) + 16))
    ((3 / 32 : ℝ) / max 1 (ρ₁ * (m : ℝ)))
  have hc_exp_pos : 0 < c_exp := lt_min (by positivity) (by positivity)
  have hε_tail_pos : 0 < ε_tail := by
    refine lt_min (div_pos (by norm_num) (by positivity))
      (div_pos (by norm_num) (lt_max_of_lt_left zero_lt_one))
  let u_req : ℝ := max u (n₀ : ℝ)
  have hu_req : 0 < u_req := lt_max_of_lt_left hu
  obtain ⟨N, hN_ge1, hN_cond1, hN_cond2, hN_cond3, hN_exp⟩ :=
    exists_nat_asymptotic_M hu_req (by norm_num : (0 : ℝ) < 1 / 4)
      (by exact_mod_cast hK_ge2 : (2 : ℝ) ≤ (K : ℝ)) hc_exp_pos hε_tail_pos
  have hN_pos : 0 < N := by omega
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hn₀_le_N : n₀ ≤ N := by
    have hrpow_le : (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num : (2 : ℝ) / 3 ≤ 1)).trans_eq
        (Real.rpow_one _)
    have hq_le : (1 / 4 : ℝ) ^ ((4 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have h4_ge : (1 : ℝ) ≤ (4 : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have hfrac_le : ((N : ℝ) ^ ((2 : ℝ) / 3) * (1 / 4 : ℝ) ^ ((4 : ℝ) / 3)) /
        (4 : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) := by
      calc ((N : ℝ) ^ ((2 : ℝ) / 3) * (1 / 4 : ℝ) ^ ((4 : ℝ) / 3)) /
            (4 : ℝ) ^ ((2 : ℝ) / 3)
          ≤ ((N : ℝ) * 1) / (4 : ℝ) ^ ((2 : ℝ) / 3) :=
            div_le_div_of_nonneg_right
              (mul_le_mul hrpow_le hq_le (by positivity) hN_real_pos.le) (by positivity)
        _ = (N : ℝ) / (4 : ℝ) ^ ((2 : ℝ) / 3) := by rw [mul_one]
        _ ≤ (N : ℝ) / 1 := div_le_div_of_nonneg_left hN_real_pos.le zero_lt_one h4_ge
        _ = (N : ℝ) := div_one _
    have hn₀_real : (n₀ : ℝ) ≤ (N : ℝ) :=
      (le_max_right u (n₀ : ℝ)).trans (hN_cond2.trans hfrac_le)
    exact_mod_cast hn₀_real
  let μ_val : ℝ := max 1 (4 * Δ₀)
  have hμ_ge1 : 1 ≤ μ_val := le_max_left 1 (4 * Δ₀)
  have hμ_pos : 0 < μ_val := by linarith
  have hμ_geΔ₀ : 4 * Δ₀ ≤ μ_val := le_max_right 1 (4 * Δ₀)
  let M : ℝ := 8 * Real.sqrt N
  have hsqrt1 : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1_real
  have hM_ge : 8 ≤ M := by dsimp only [M]; linarith
  have hM_nn : 0 ≤ M := by linarith
  have h2M_pos : 0 < 2 + M := by linarith
  have hz_abs : |2 / M| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hMz_abs : |M * (2 / M)| ≤ 2 := by
    rw [mul_div_cancel₀ _ (by linarith), abs_of_pos zero_lt_two]
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
  let Lcoord : Fin 1 → ℝ := fun _ ↦ μ_val * (2 + M)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun w z ↦ μ_val * scaledLqLoss M w z
  let gradF : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun w z ↦ μ_val • scaledLqGrad M w z
  let zVal : Fin m → ℝ := fun i ↦ if i.1 < K then 0 else 2 / M
  let 𝒟 : Fin m → Measure ℝ := fun i ↦
    if i.1 = 0 then TauCeti.Probability.rademacherMeasure else Measure.dirac (zVal i)
  have h𝒟_prob : ∀ i : Fin m, IsProbabilityMeasure (𝒟 i) := fun i ↦ by
    dsimp only [𝒟]; split_ifs <;> infer_instance
  let n : Fin m → ℕ := fun _ ↦ N
  let CStar : Fin m → Fin 2 := fun i ↦ if i.1 < K then 0 else 1
  have hreg : IsRegularSampleLoss 𝒲 μ_val μ_val Lcoord f gradF :=
    scaledLq_mul_regular hμ_pos hM_nn
  have h𝒲 : IsBoundedClosedConvex 𝒲 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num]
    exact isBoundedClosedConvex_closedBall (d := 1) (D₀ := 2) (by norm_num)
  have hn_min : minSampleSize n = N := minSampleSize_const N
  have hLhat_eq : euclidLipNorm Lcoord = μ_val * (2 + M) :=
    euclidLipNorm_one_const (mul_nonneg hμ_pos.le h2M_pos.le)
  have hLhat_pos : 0 < euclidLipNorm Lcoord := by rw [hLhat_eq]; positivity
  have hcmin : minClusterSize CStar = K :=
    minClusterSize_two_split (by omega : K < m) (by omega : K ≤ m - K)
  have hnode : ∀ i : Fin m, nodeMinimizer f 𝒟 𝒲 i =
      if i.1 < K then 0 else ofCoord ![2] := fun i ↦ by
    by_cases hi0 : i.1 = 0
    · have h𝒟i : 𝒟 i = TauCeti.Probability.rademacherMeasure := by
        dsimp only [𝒟]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi0 h
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : i.1 < K) h]
      exact nodeMinimizer_mul_scaledLqLoss_rademacher 𝒟 hμ_pos M h𝒟i
    · have h𝒟i : 𝒟 i = Measure.dirac (zVal i) := by
        dsimp only [𝒟]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi0
      by_cases hiK : i.1 < K
      · have hz0 : zVal i = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hiK h
        rw [hz0] at h𝒟i
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hiK h,
          nodeMinimizer_mul_scaledLqLoss_dirac 𝒟 hμ_pos M 0 h𝒟i (by norm_num) (by norm_num),
          mul_zero]
        ext k; fin_cases k; simp
      · have hz2 : zVal i = 2 / M := ite_eq_right_iff.mpr fun h ↦ absurd h hiK
        rw [hz2] at h𝒟i
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiK,
          nodeMinimizer_mul_scaledLqLoss_dirac 𝒟 hμ_pos M (2 / M) h𝒟i hz_abs hMz_abs,
          mul_div_cancel₀ _ (by linarith)]
  have hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar 0 2 := by
    refine ⟨le_rfl, zero_lt_two, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hnode i, hnode j]
      by_cases hiK : i.1 < K <;> by_cases hjK : j.1 < K
      · simp [hiK, hjK]
      · exfalso; simp [CStar, hiK, hjK] at hij
      · exfalso; simp [CStar, hiK, hjK] at hij
      · simp [hiK, hjK]
    · rw [hnode i, hnode j]
      by_cases hiK : i.1 < K <;> by_cases hjK : j.1 < K
      · exfalso; simp [CStar, hiK, hjK] at hij
      · simp [hiK, hjK, norm_ofCoord_one]
      · simp [hiK, hjK, norm_ofCoord_one]
      · exfalso; simp [CStar, hiK, hjK] at hij
  have hhet : ∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin 1,
      |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ 0 := by
    have hconst : ∀ c : Fin 2, (clusterNodes CStar c).Nonempty →
        ∃ g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
          ∀ i ∈ clusterNodes CStar c, ∀ w, popGrad gradF 𝒟 i w = g w := by
      intro c _
      fin_cases c
      · refine ⟨fun w ↦ μ_val • w, fun i hi w ↦ ?_⟩
        have hiK : i.1 < K := by
          have := mem_clusterNodes_iff.mp hi
          dsimp only [CStar] at this
          split_ifs at this with h
          · exact h
          · exact absurd this (by decide)
        rw [popGrad_mul_scaledLqGrad]
        by_cases hi0 : i.1 = 0
        · have h𝒟i : 𝒟 i = TauCeti.Probability.rademacherMeasure := by
            dsimp only [𝒟]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi0 h
          rw [popGrad_scaledLqGrad_rademacher 𝒟 M h𝒟i]
        · have h𝒟i : 𝒟 i = Measure.dirac 0 := by
            dsimp only [𝒟, zVal]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
              ite_eq_left_iff.mpr fun h ↦ absurd hiK h]
          rw [popGrad_scaledLqGrad_dirac 𝒟 M 0 h𝒟i (by norm_num), mul_zero]
          have h0 : ofCoord ![(0 : ℝ)] = 0 := by ext k; fin_cases k; simp
          rw [h0, sub_zero]
      · refine ⟨fun w ↦ μ_val • (w - ofCoord ![2]), fun i hi w ↦ ?_⟩
        have hiK : ¬ i.1 < K := by
          have := mem_clusterNodes_iff.mp hi
          dsimp only [CStar] at this
          split_ifs at this with h
          · exact absurd this (by decide)
          · exact h
        have hi0 : i.1 ≠ 0 := by omega
        have h𝒟i : 𝒟 i = Measure.dirac (2 / M) := by
          dsimp only [𝒟, zVal]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hiK]
        rw [popGrad_mul_scaledLqGrad, popGrad_scaledLqGrad_dirac 𝒟 M (2 / M) h𝒟i hz_abs,
          mul_div_cancel₀ _ (by linarith)]
    intro w _ i k
    exact het_zero_of_const_popGrad gradF 𝒟 CStar hconst w i k
  have hΔ_eq : (μ_val / 2) * (min ((1 : ℝ) - 0) (2 - 1) / 2 -
      (1 - μ_val * (1 / μ_val)) ^ (((1 : ℕ) : ℝ) / 2) * 4) = μ_val / 4 := by
    rw [mul_one_div_cancel hμ_pos.ne', sub_self]
    norm_num [Real.zero_rpow]
    ring
  have hB_eq : Real.sqrt (2 * euclidLipNorm Lcoord * 0 / μ_val) = 0 := by simp
  have hΔ'_eq : (μ_val / 4) - μ_val * 0 / 2 = μ_val / 4 := by ring
  have hside1 : u * ((1 : ℕ) : ℝ) ≤
      ((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * (μ_val / 4) ^ ((4 : ℝ) / 3)) /
        ((4 : ℝ) ^ ((2 : ℝ) / 3) * euclidLipNorm Lcoord ^ ((2 : ℝ) / 3)) := by
    rw [hn_min, hLhat_eq, Nat.cast_one, mul_one]
    have hsplit :
        ((N : ℝ) ^ ((2 : ℝ) / 3) * (μ_val / 4) ^ ((4 : ℝ) / 3)) /
          ((4 : ℝ) ^ ((2 : ℝ) / 3) * (μ_val * (2 + M)) ^ ((2 : ℝ) / 3)) =
        μ_val ^ ((2 : ℝ) / 3) * (((N : ℝ) ^ ((2 : ℝ) / 3) * (1 / 4 : ℝ) ^ ((4 : ℝ) / 3)) /
          ((4 : ℝ) ^ ((2 : ℝ) / 3) * (2 + M) ^ ((2 : ℝ) / 3))) := by
      have hμ4 : (μ_val / 4) ^ ((4 : ℝ) / 3) =
          μ_val ^ ((4 : ℝ) / 3) * (1 / 4 : ℝ) ^ ((4 : ℝ) / 3) := by
        rw [div_eq_mul_one_div, Real.mul_rpow hμ_pos.le (by norm_num)]
      have hμL : (μ_val * (2 + M)) ^ ((2 : ℝ) / 3) =
          μ_val ^ ((2 : ℝ) / 3) * (2 + M) ^ ((2 : ℝ) / 3) :=
        Real.mul_rpow hμ_pos.le h2M_pos.le
      have hμ_sub : μ_val ^ ((4 : ℝ) / 3) = μ_val ^ ((2 : ℝ) / 3) * μ_val ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hμ_pos, show (2 : ℝ) / 3 + 2 / 3 = 4 / 3 by norm_num]
      have hμne : μ_val ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hμ_pos _).ne'
      rw [hμ4, hμL, hμ_sub]
      field_simp [hμne]
    rw [hsplit]
    have hμ_pow : 1 ≤ μ_val ^ ((2 : ℝ) / 3) := Real.one_le_rpow hμ_ge1 (by norm_num)
    have hbase : u ≤ ((N : ℝ) ^ ((2 : ℝ) / 3) * (1 / 4 : ℝ) ^ ((4 : ℝ) / 3)) /
        ((4 : ℝ) ^ ((2 : ℝ) / 3) * (2 + M) ^ ((2 : ℝ) / 3)) :=
      (le_max_left u (n₀ : ℝ)).trans hN_cond1
    calc u = 1 * u := (one_mul u).symm
      _ ≤ μ_val ^ ((2 : ℝ) / 3) * _ :=
          mul_le_mul hμ_pow hbase hu.le (by positivity)
  have hside2 : u * ((1 : ℕ) : ℝ) ≤ min
      (((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * (μ_val / 4) ^ ((4 : ℝ) / 3)) /
        (4 : ℝ) ^ ((2 : ℝ) / 3))
      (((minSampleSize n : ℝ) ^ 2 * (μ_val / 4) ^ 2) /
        (euclidLipNorm Lcoord ^ 2 * Real.log (minClusterSize CStar : ℝ))) := by
    rw [hn_min, hLhat_eq, hcmin, Nat.cast_one, mul_one]
    refine le_min ?_ ?_
    · have hμ4 : (μ_val / 4) ^ ((4 : ℝ) / 3) =
          μ_val ^ ((4 : ℝ) / 3) * (1 / 4 : ℝ) ^ ((4 : ℝ) / 3) := by
        rw [div_eq_mul_one_div, Real.mul_rpow hμ_pos.le (by norm_num)]
      have hμ_pow : 1 ≤ μ_val ^ ((4 : ℝ) / 3) := Real.one_le_rpow hμ_ge1 (by norm_num)
      have hbase : u ≤ ((N : ℝ) ^ ((2 : ℝ) / 3) * (1 / 4 : ℝ) ^ ((4 : ℝ) / 3)) /
          (4 : ℝ) ^ ((2 : ℝ) / 3) :=
        (le_max_left u (n₀ : ℝ)).trans hN_cond2
      calc u = 1 * u := (one_mul u).symm
        _ ≤ μ_val ^ ((4 : ℝ) / 3) * (((N : ℝ) ^ ((2 : ℝ) / 3) * (1 / 4 : ℝ) ^ ((4 : ℝ) / 3)) /
            (4 : ℝ) ^ ((2 : ℝ) / 3)) := mul_le_mul hμ_pow hbase hu.le (by positivity)
        _ = ((N : ℝ) ^ ((2 : ℝ) / 3) * (μ_val / 4) ^ ((4 : ℝ) / 3)) /
            (4 : ℝ) ^ ((2 : ℝ) / 3) := by rw [hμ4]; ring
    · have hlog_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast hK_ge2)
      have hcancel :
          ((N : ℝ) ^ 2 * (μ_val / 4) ^ 2) / ((μ_val * (2 + M)) ^ 2 * Real.log (K : ℝ)) =
          ((N : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) / ((2 + M) ^ 2 * Real.log (K : ℝ)) := by
        field_simp [hμ_pos.ne', h2M_pos.ne', hlog_pos.ne']
      rw [hcancel]
      exact (le_max_left u (n₀ : ℝ)).trans hN_cond3
  let i0 : Fin m := ⟨0, by omega⟩
  let BigSum0 : Set ((i : Fin m) → Fin N → ℝ) :=
    {samp | Real.sqrt N / 2 < ∑ j : Fin N, samp i0 j}
  let GoodAE : Set ((i : Fin m) → Fin N → ℝ) := {samp |
    (∀ i ∈ ({i0} : Finset (Fin m)), ∀ j : Fin N, samp i j = 1 ∨ samp i j = -1) ∧
    (∀ i : Fin m, i ∉ ({i0} : Finset (Fin m)) → ∀ j : Fin N, samp i j = zVal i)}
  have hBad0_meas : MeasurableSet (BigSum0 ∩ GoodAE) :=
    measurableSet_bigSum_inter_goodAE m N i0 zVal
  have hBad0_prob : (3 / 32 : ℝ) ≤ (globalMeasure 𝒟 n).real (BigSum0 ∩ GoodAE) :=
    globalMeasure_rademacher_dirac_bigSum_ge hN_pos 𝒟 i0 zVal
      (by dsimp only [𝒟, i0]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
      (fun i hi ↦ by
        have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        dsimp only [𝒟]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi0)
  have hsingle_act : ∀ samp ∈ BigSum0 ∩ GoodAE,
      ∃ rep : Fin m, activeClusters
        (oneShotCluster 1 K (localTrainGD 𝒲 gradF n samp (1 / μ_val) 1 0)) = {rep} := by
    intro samp ⟨hbig, hg0_all, hgrest⟩
    have hlocal_eq : localTrainGD 𝒲 gradF n samp (1 / μ_val) 1 0 =
        localTrainGD 𝒲 (scaledLqGrad M) n samp 1 1 0 :=
      localTrainGD_mul_scaledLqGrad_inv 𝒲 hμ_pos.ne' M n samp 1 0
    rw [hlocal_eq]
    have hg0 : ∀ j : Fin N, samp i0 j = 1 ∨ samp i0 j = -1 := hg0_all i0 (by simp)
    have hw0 : localTrainGD 𝒲 (scaledLqGrad M) n samp 1 1 0 i0 = ofCoord ![2] :=
      (scaledLqGrad_posBigSum hN_ge1 samp hg0 hbig).2
    have hdir : ∀ i : Fin m, i.1 ≠ 0 →
        localTrainGD 𝒲 (scaledLqGrad M) n samp 1 1 0 i = ofCoord ![M * zVal i] := fun i hi0 ↦ by
      have hgi := hgrest i (by simpa [Finset.mem_singleton] using (Fin.ne_of_val_ne hi0))
      have hz_i : |zVal i| ≤ 1 := by
        dsimp only [zVal]; split_ifs <;> [norm_num; exact hz_abs]
      have hMz_i : |M * zVal i| ≤ 2 := by
        dsimp only [zVal]; split_ifs <;> [norm_num; exact hMz_abs]
      exact (scaledLqGrad_dirac_samp M (zVal i) n samp hN_pos hgi hz_i hMz_i).2
    refine oneShotCluster_single_active_of_mid_outlier hK_ge2 _ hw0 (fun i hi0 hiK ↦ ?_)
      (fun i hiK ↦ ?_)
    · rw [hdir i hi0, show zVal i = 0 from ite_eq_left_iff.mpr fun h ↦ absurd hiK h, mul_zero]
      ext k; fin_cases k; simp
    · rw [hdir i (by omega),
        show zVal i = 2 / M from ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        mul_div_cancel₀ _ (by linarith)]
  have hfail_glob : ∀ β : ℝ, BigSum0 ∩ GoodAE ⊆
      {samp | ¬ EquivOptClustering
        (srFca 𝒲 gradF n samp β (1 / μ_val) 1 K 1 1 0).1 CStar} := by
    intro β samp hs
    obtain ⟨rep, hact⟩ := hsingle_act samp hs
    rw [Set.mem_ofPred_eq, srFca_def]
    dsimp only
    rw [Function.iterate_one]
    obtain ⟨rep', hrep'⟩ := refineStep_of_activeClusters_singleton 𝒲 gradF n samp
      (localTrainGD 𝒲 gradF n samp (1 / μ_val) 1 0) β (1 / μ_val) 1
      (by omega : K ≤ m) 1 0 hact
    intro hequiv
    have heq := ((equivOptClustering_iff.mp hequiv).2 i0 ⟨K, by omega⟩).mp
      ((hrep' i0).trans (hrep' ⟨K, by omega⟩).symm)
    have hC0 : CStar i0 = 0 := by simp [CStar, i0, hK_pos]
    have hCK : CStar ⟨K, by omega⟩ = 1 := by simp [CStar]
    rw [hC0, hCK] at heq
    exact absurd heq (by decide)
  have hfail_res : ∀ β : ℝ, Function.eval (0 : Fin 2) ⁻¹' (BigSum0 ∩ GoodAE) ⊆
      {samps | ¬ EquivOptClustering
        (srFcaResampled 𝒲 gradF n β (1 / μ_val) 1 K 1 1 0 samps).1 CStar} := by
    intro β samps hs
    obtain ⟨rep, hact⟩ := hsingle_act (samps 0) hs
    rw [Set.mem_ofPred_eq, srFcaResampled_succ]
    dsimp only
    rw [srFcaResampled_zero]
    dsimp only
    have hcast0 : (0 : Fin 1).castSucc = (0 : Fin 2) := Fin.castSucc_zero
    rw [hcast0]
    obtain ⟨rep', hrep'⟩ := refineStep_of_activeClusters_singleton 𝒲 gradF n (samps 1)
      (localTrainGD 𝒲 gradF n (samps 1) (1 / μ_val) 1 0) β (1 / μ_val) 1
      (by omega : K ≤ m) 1 0 hact
    intro hequiv
    have heq := ((equivOptClustering_iff.mp hequiv).2 i0 ⟨K, by omega⟩).mp
      ((hrep' i0).trans (hrep' ⟨K, by omega⟩).symm)
    have hC0 : CStar i0 = 0 := by simp [CStar, i0, hK_pos]
    have hCK : CStar ⟨K, by omega⟩ = 1 := by simp [CStar]
    rw [hC0, hCK] at heq
    exact absurd heq (by decide)
  have hprob_glob : ∀ β : ℝ, (3 / 32 : ℝ) ≤ (globalMeasure 𝒟 n).real {samp |
      ¬ EquivOptClustering (srFca 𝒲 gradF n samp β (1 / μ_val) 1 K 1 1 0).1 CStar} := fun β ↦
    hBad0_prob.trans (measureReal_mono (hfail_glob β) (measure_ne_top _ _))
  have hprob_res : ∀ β : ℝ, (3 / 32 : ℝ) ≤ (resampledMeasure 𝒟 n 1).real {samps |
      ¬ EquivOptClustering
        (srFcaResampled 𝒲 gradF n β (1 / μ_val) 1 K 1 1 0 samps).1 CStar} := by
    intro β
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ globalMeasure 𝒟 n) (0 : Fin 2)
    have hpre :
        (resampledMeasure 𝒟 n 1).real (Function.eval (0 : Fin 2) ⁻¹' (BigSum0 ∩ GoodAE)) =
        (globalMeasure 𝒟 n).real (BigSum0 ∩ GoodAE) := by
      rw [resampledMeasure_def, Measure.real, Measure.real,
        hmp.measure_preimage hBad0_meas.nullMeasurableSet]
    have : IsProbabilityMeasure (resampledMeasure 𝒟 n 1) :=
      isProbabilityMeasure_resampledMeasure 𝒟 n 1
    exact hBad0_prob.trans (hpre ▸ measureReal_mono (hfail_res β) (measure_ne_top _ _))
  refine ⟨1, m, 2, inferInstance, inferInstance, inferInstance, 𝒲, μ_val, μ_val, 4, 0, 2, 1,
    1 / μ_val, Lcoord, f, gradF, 𝒟, h𝒟_prob, n, CStar, K, 1, 0,
    by decide, hm_ge, hn_min ▸ hn₀_le_N, hreg,
    fun i w ↦ aestronglyMeasurable_mul_scaledLqLoss 𝒟 μ_val M i w,
    fun i ↦ integrable_mul_scaledLqLoss 𝒟 μ_val M i 0,
    h𝒲, hn_min ▸ hN_pos, hLhat_pos, hclust, by norm_num, by norm_num, hK_pos, hcmin.symm,
    by positivity, le_rfl, Metric.mem_closedBall_self (by norm_num), zero_lt_one, hhet, ?_⟩
  dsimp only
  rw [hΔ_eq, hB_eq, hΔ'_eq]
  refine ⟨by linarith, by positivity, by positivity, hside1, hside2, ?_⟩
  intro β γ₁ γ₂ hβ0 hβ1 hγ₁0 _ hγ₂0 _
  refine ⟨?_, ?_⟩
  · rw [hcmin]
    exact mul_le_of_le_one_left hK_real_pos.le (by linarith)
  · rw [hn_min, hLhat_eq, hcmin, Nat.cast_one, Real.sqrt_one, mul_one, mul_one]
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hmK : (m : ℝ) / (K : ℝ) = 2 := by
      dsimp only [m]; push_cast; field_simp [hK_real_pos.ne']
    let y : ℝ := (N : ℝ) * b₂ * (μ_val / 4) / (μ_val * (2 + M))
    have hy_nn : 0 ≤ y := by dsimp only [y]; positivity
    have hy_eq : y = (b₂ / 4) * (N : ℝ) / (2 + 8 * Real.sqrt N) := by
      dsimp only [y, M]; field_simp [hμ_pos.ne', h2M_pos.ne']
    have hz_eq : -a₃ * (N : ℝ) * (μ_val / 4) / (2 * (μ_val * (2 + M))) =
        -(a₃ / 8) * (N : ℝ) / (2 + 8 * Real.sqrt N) := by
      dsimp only [M]; field_simp [hμ_pos.ne', h2M_pos.ne']; ring
    let E : ℝ := Real.exp (-c_exp * (N : ℝ) / (2 + 8 * Real.sqrt N))
    have hE_pos : 0 < E := Real.exp_pos _
    have h2M' : 0 ≤ 2 + 8 * Real.sqrt N := h2M_pos.le
    have hexp_y_le : Real.exp (-y) ≤ E := by
      rw [hy_eq, ← neg_div]
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ h2M')
      rw [neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hN_real_pos.le)
    have hexp_z_le : Real.exp (-a₃ * (N : ℝ) * (μ_val / 4) / (2 * (μ_val * (2 + M)))) ≤ E := by
      rw [hz_eq]
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ h2M')
      rw [neg_mul, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hN_real_pos.le)
    have hp_div : ((m : ℝ) * Real.exp (-(N : ℝ) * b₂ * (μ_val / 4) /
        (μ_val * (2 + M)))) / (m : ℝ) = Real.exp (-y) := by
      dsimp only [y]
      rw [mul_div_cancel_left₀ _ hm_real_pos.ne']
      congr 1; ring
    have hpow1 : Real.exp (-y) ^ γ₁ ≤ E := (exp_neg_rpow_le hy_nn hγ₁0.le).trans hexp_y_le
    have hpow2 : Real.exp (-y) ^ γ₂ ≤ E := (exp_neg_rpow_le hy_nn hγ₂0.le).trans hexp_y_le
    have h5_le :
        ((m : ℝ) / (K : ℝ)) * Real.exp (-a₁ * (K : ℝ)) +
        ((m : ℝ) / (K : ℝ)) * Real.exp (-a₂ * (m : ℝ)) +
        (1 - β) * (m : ℝ) * (((m : ℝ) * Real.exp (-(N : ℝ) * b₂ * (μ_val / 4) /
          (μ_val * (2 + M)))) / (m : ℝ)) ^ γ₁ +
        (m : ℝ) * (((m : ℝ) * Real.exp (-(N : ℝ) * b₂ * (μ_val / 4) /
          (μ_val * (2 + M)))) / (m : ℝ)) ^ γ₂ +
        8 * 1 * ((m : ℝ) / (K : ℝ)) *
          Real.exp (-a₃ * (N : ℝ) * (μ_val / 4) / (2 * (μ_val * (2 + M)))) < 3 / 32 := by
      rw [hmK, hp_div]
      have hm_eq_real : (m : ℝ) = 2 * (K : ℝ) := by dsimp only [m]; push_cast; ring
      have ht3 : (1 - β) * (m : ℝ) * Real.exp (-y) ^ γ₁ ≤ (m : ℝ) * E :=
        calc (1 - β) * (m : ℝ) * Real.exp (-y) ^ γ₁
            ≤ 1 * (m : ℝ) * E := mul_le_mul
                (mul_le_mul_of_nonneg_right (by linarith) hm_real_pos.le)
                hpow1 (Real.rpow_nonneg (Real.exp_pos _).le _) (by positivity)
          _ = (m : ℝ) * E := by rw [one_mul]
      have ht4 : (m : ℝ) * Real.exp (-y) ^ γ₂ ≤ (m : ℝ) * E :=
        mul_le_mul_of_nonneg_left hpow2 hm_real_pos.le
      have ht5 : 8 * 1 * 2 * Real.exp
          (-a₃ * (N : ℝ) * (μ_val / 4) / (2 * (μ_val * (2 + M)))) ≤ 16 * E := by
        linarith
      have hE_tail : (4 * (K : ℝ) + 16) * E < 3 / 64 := by
        have hE1 : E < (3 / 64 : ℝ) / (4 * (K : ℝ) + 16) :=
          hN_exp.trans_le (min_le_left _ _)
        exact (mul_comm (4 * (K : ℝ) + 16) E).trans_lt ((lt_div_iff₀ (by positivity)).mp hE1)
      have hsum_345 : (1 - β) * (m : ℝ) * Real.exp (-y) ^ γ₁ +
          (m : ℝ) * Real.exp (-y) ^ γ₂ +
          8 * 1 * 2 * Real.exp (-a₃ * (N : ℝ) * (μ_val / 4) / (2 * (μ_val * (2 + M)))) <
          3 / 64 := by
        have hm2K : (m : ℝ) * E + (m : ℝ) * E + 16 * E = (4 * (K : ℝ) + 16) * E := by
          rw [hm_eq_real]; ring
        linarith
      have hlt_364 : 2 * Real.exp (-a₁ * (K : ℝ)) + 2 * Real.exp (-a₂ * (2 * (K : ℝ))) < 3 / 64 :=
        hexp_K
      have hsum_345' :
          (1 - β) * (2 * (K : ℝ)) * Real.exp (-y) ^ γ₁ +
          (2 * (K : ℝ)) * Real.exp (-y) ^ γ₂ +
          8 * 1 * 2 * Real.exp (-a₃ * (N : ℝ) * (μ_val / 4) / (2 * (μ_val * (2 + M)))) <
          3 / 64 := by
        simpa only [hm_eq_real] using hsum_345
      rw [hm_eq_real]
      linarith [hlt_364, hsum_345']
    have hrho_lt : (ρ₁ / (m : ℝ) ^ (1 - ρ₂)) * ((m : ℝ) * Real.exp
        (-(N : ℝ) * b₂ * (μ_val / 4) / (μ_val * (2 + M)))) < 3 / 32 := by
      have hm_pow : 1 ≤ (m : ℝ) ^ (1 - ρ₂) := Real.one_le_rpow hm_ge1 (by linarith)
      have hρ_div : ρ₁ / (m : ℝ) ^ (1 - ρ₂) ≤ ρ₁ := div_le_self hρ₁.le hm_pow
      have hexp_arg : -(N : ℝ) * b₂ * (μ_val / 4) / (μ_val * (2 + M)) = -y := by
        dsimp only [y]; ring
      rw [hexp_arg]
      have hprod_le : (ρ₁ / (m : ℝ) ^ (1 - ρ₂)) * ((m : ℝ) * Real.exp (-y)) ≤
          max 1 (ρ₁ * (m : ℝ)) * E := by
        calc (ρ₁ / (m : ℝ) ^ (1 - ρ₂)) * ((m : ℝ) * Real.exp (-y))
            ≤ ρ₁ * ((m : ℝ) * E) :=
              mul_le_mul hρ_div (mul_le_mul_of_nonneg_left hexp_y_le hm_real_pos.le)
                (by positivity) hρ₁.le
          _ = (ρ₁ * (m : ℝ)) * E := by ring
          _ ≤ max 1 (ρ₁ * (m : ℝ)) * E :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hE_pos.le
      have hE2 : E < (3 / 32 : ℝ) / max 1 (ρ₁ * (m : ℝ)) :=
        hN_exp.trans_le (min_le_right _ _)
      have hmax_pos : 0 < max 1 (ρ₁ * (m : ℝ)) := lt_max_of_lt_left zero_lt_one
      have hlt : max 1 (ρ₁ * (m : ℝ)) * E < 3 / 32 :=
        (mul_comm (max 1 (ρ₁ * (m : ℝ))) E).trans_lt ((lt_div_iff₀ hmax_pos).mp hE2)
      exact hprod_le.trans_lt hlt
    exact ⟨h5_le.trans_le (hprob_res β), h5_le.trans_le (hprob_glob β),
      hrho_lt.trans_le (hprob_res β), hrho_lt.trans_le (hprob_glob β)⟩

end ThmRefine

/-! ### 4. Counterexample to Multi-Step `REFINE()` (`theoretical_results.tex:83–87`) -/

section MultiStepRefine

private lemma mergeClusters_collapse_of_twin
    (𝒞' : Fin 16 → Option (Fin 16)) (ω : Fin 16 → EuclideanSpace ℝ (Fin 1)) (a0 a8 : Fin 16)
    (h𝒞'0 : 𝒞' 0 = some a0) (h𝒞'_top : ∀ i : Fin 16, 8 ≤ i.1 → 𝒞' i = some a8)
    (hω_same : ω a0 = ω a8) :
    ¬ EquivOptClustering (mergeClusters 𝒞' ω (1 / 2) 4).1
      (fun i : Fin 16 ↦ if i.1 < 8 then (0 : Fin 2) else 1) := by
  let active' := activeClusters 𝒞'
  have ha0' : a0 ∈ active' := mem_activeClusters_iff.mpr ⟨0, h𝒞'0⟩
  have ha8' : a8 ∈ active' := mem_activeClusters_iff.mpr ⟨8, h𝒞'_top 8 (by decide)⟩
  let adj' : active' → active' → Prop :=
    fun u v ↦ thresholdAdj (1 / 2) (fun x : active' ↦ ω x.1) u v
  let P' := @optCorrCluster active' _ _ adj' (Classical.decRel _)
  have hP'_eq : P' ⟨a0, ha0'⟩ = P' ⟨a8, ha8'⟩ := by
    by_cases heq : a0 = a8
    · have hsub : (⟨a0, ha0'⟩ : active') = ⟨a8, ha8'⟩ := Subtype.ext heq
      rw [hsub]
    · have hne : (⟨a0, ha0'⟩ : active') ≠ ⟨a8, ha8'⟩ := fun h ↦ heq (Subtype.ext_iff.mp h)
      refine @optCorrCluster_true_twin_eq active' _ _ adj' (Classical.decRel _)
        (fun x y ↦ by
          dsimp only [adj']; rw [thresholdAdj_iff, thresholdAdj_iff, ne_comm, norm_sub_rev])
        ⟨a0, ha0'⟩ ⟨a8, ha8'⟩ hne ?_ ?_
      · refine ⟨hne, ?_⟩
        dsimp only
        rw [hω_same, sub_self, norm_zero]
        norm_num
      · intro w hwa0 hwa8
        dsimp only [adj']
        rw [thresholdAdj_iff, thresholdAdj_iff, hω_same]
        simp [hwa0.symm, hwa8.symm]
  let groupOf : active' → Finset (Fin 16) :=
    fun u ↦ (Finset.univ.filter (fun v : active' ↦ P' v = P' u)).image Subtype.val
  let mergedClients : active' → Finset (Fin 16) :=
    fun u ↦ (groupOf u).biUnion (fun c ↦ clusterNodes 𝒞' (some c))
  let repOf : active' → Fin 16 :=
    fun u ↦ (groupOf u).min' ⟨u.1, Finset.mem_image.mpr ⟨u, by simp, rfl⟩⟩
  have hgrp_eq : groupOf ⟨a0, ha0'⟩ = groupOf ⟨a8, ha8'⟩ := by
    dsimp only [groupOf]; simp_rw [hP'_eq]
  have hmc_eq : mergedClients ⟨a0, ha0'⟩ = mergedClients ⟨a8, ha8'⟩ := by
    dsimp only [mergedClients]; rw [hgrp_eq]
  have hrep_eq : repOf ⟨a0, ha0'⟩ = repOf ⟨a8, ha8'⟩ := by
    dsimp only [repOf]; simp_rw [hgrp_eq]
  have hsub8 : ({8, 9, 10, 11, 12, 13, 14, 15} : Finset (Fin 16)) ⊆
      mergedClients ⟨a8, ha8'⟩ := by
    intro i hi
    have hi8 : 8 ≤ i.1 := by fin_cases i <;> first | (exfalso; revert hi; decide) | decide
    refine Finset.mem_biUnion.mpr ⟨a8, ?_, mem_clusterNodes_iff.mpr (h𝒞'_top i hi8)⟩
    exact Finset.mem_image.mpr ⟨⟨a8, ha8'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have hmc8_card : 4 ≤ (mergedClients ⟨a8, ha8'⟩).card :=
    (by decide : 4 ≤ ({8, 9, 10, 11, 12, 13, 14, 15} : Finset (Fin 16)).card).trans
      (Finset.card_le_card hsub8)
  have hmc0_card : 4 ≤ (mergedClients ⟨a0, ha0'⟩).card := hmc_eq ▸ hmc8_card
  have hout0 : (mergeClusters 𝒞' ω (1 / 2) 4).1 0 = some (repOf ⟨a0, ha0'⟩) := by
    rw [mergeClusters_def]
    dsimp only
    rw [h𝒞'0]
    change (if h : a0 ∈ active' then
      if 4 ≤ (mergedClients ⟨a0, h⟩).card then some (repOf ⟨a0, h⟩) else none else none) =
      some (repOf ⟨a0, ha0'⟩)
    rw [dite_eq_left_of_eq_true (eq_true ha0'),
      ite_eq_left_iff.mpr (fun h ↦ absurd hmc0_card h)]
  have hout8 : (mergeClusters 𝒞' ω (1 / 2) 4).1 8 = some (repOf ⟨a8, ha8'⟩) := by
    rw [mergeClusters_def]
    dsimp only
    rw [h𝒞'_top 8 (by decide)]
    change (if h : a8 ∈ active' then
      if 4 ≤ (mergedClients ⟨a8, h⟩).card then some (repOf ⟨a8, h⟩) else none else none) =
      some (repOf ⟨a8, ha8'⟩)
    rw [dite_eq_left_of_eq_true (eq_true ha8'),
      ite_eq_left_iff.mpr (fun h ↦ absurd hmc8_card h)]
  intro hequiv
  have hres08 : (mergeClusters 𝒞' ω (1 / 2) 4).1 0 = (mergeClusters 𝒞' ω (1 / 2) 4).1 8 := by
    rw [hout0, hout8, hrep_eq]
  have hC08 := ((equivOptClustering_iff.mp hequiv).2 0 8).mp hres08
  exact absurd hC08 (by decide)

private lemma refineStep_collapse_sixteen {N : ℕ} (hN : 1 ≤ N)
    (𝒞_prev : Fin 16 → Option (Fin 16))
    (hact_ne : (activeClusters 𝒞_prev).Nonempty)
    (hact_card : ∀ a ∈ activeClusters 𝒞_prev, 4 ≤ (clusterNodes 𝒞_prev (some a)).card)
    (sampLast : Fin 16 → Fin N → ℝ)
    (hbig : Real.sqrt N / 2 < ∑ j : Fin N, sampLast 0 j)
    (h01 : ∀ j : Fin N, sampLast 0 j = 1 ∨ sampLast 0 j = -1)
    (hrest : ∀ i : Fin 16, i ≠ 0 → ∀ j : Fin N,
      sampLast i j = if i.1 < 8 then 0 else 1 / (8 * Real.sqrt N)) :
    ¬ EquivOptClustering
      (refineStep (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2)
        (scaledLqGrad (8 * Real.sqrt N)) (fun _ ↦ N) sampLast
        (localTrainGD (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2)
          (scaledLqGrad (8 * Real.sqrt N)) (fun _ ↦ N) sampLast 1 1 0)
        (1 / 4) 1 (1 / 2) 4 1 0 𝒞_prev).1
      (fun i : Fin 16 ↦ if i.1 < 8 then (0 : Fin 2) else 1) := by
  let M : ℝ := 8 * Real.sqrt N
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
  let n : Fin 16 → ℕ := fun _ ↦ N
  have hN_pos : 0 < N := by omega
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hsqrt1 : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hM_ge : 8 ≤ M := by dsimp only [M]; linarith
  have hinv_abs : |1 / M| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hMz_abs : |M * (1 / M)| ≤ 2 := by
    rw [mul_one_div_cancel (by linarith), abs_one]; norm_num
  let wLocal := localTrainGD 𝒲 (scaledLqGrad M) n sampLast 1 1 0
  let active := activeClusters 𝒞_prev
  let ω : Fin 16 → EuclideanSpace ℝ (Fin 1) :=
    fun c ↦ trimmedMeanGD 𝒲 (scaledLqGrad M) n sampLast (1 / 4) 1 1 0
      (clusterNodes 𝒞_prev (some c))
  have hgrad0 : coord (empGrad (scaledLqGrad M) n sampLast 0 0) 0 < -4 :=
    (scaledLqGrad_posBigSum hN sampLast h01 hbig).1
  have hw0 : wLocal 0 = ofCoord ![2] :=
    (scaledLqGrad_posBigSum hN sampLast h01 hbig).2
  have hgrad_mid : ∀ i : Fin 16, i.1 ≠ 0 → i.1 < 8 →
      empGrad (scaledLqGrad M) n sampLast i 0 = 0 := fun i hi0 hi8 ↦ by
    have hgi : ∀ j : Fin N, sampLast i j = 0 := fun j ↦ by
      rw [hrest i (Fin.ne_of_val_ne hi0) j, ite_eq_left_iff.mpr fun h ↦ absurd hi8 h]
    have he := (scaledLqGrad_dirac_samp M 0 n sampLast hN_pos hgi (by norm_num) (by norm_num)).1
    rw [mul_zero, neg_zero] at he
    rw [he]
    ext k; fin_cases k; simp
  have hgrad_top : ∀ i : Fin 16, 8 ≤ i.1 →
      empGrad (scaledLqGrad M) n sampLast i 0 = ofCoord ![-1] := fun i hi8 ↦ by
    have hgi : ∀ j : Fin N, sampLast i j = 1 / M := fun j ↦ by
      rw [hrest i (Fin.ne_of_val_ne (by omega)) j,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    have he := (scaledLqGrad_dirac_samp M (1 / M) n sampLast hN_pos hgi hinv_abs hMz_abs).1
    rwa [mul_one_div_cancel (by linarith)] at he
  have hw_top : ∀ i : Fin 16, 8 ≤ i.1 → wLocal i = ofCoord ![1] := fun i hi8 ↦ by
    have hgi : ∀ j : Fin N, sampLast i j = 1 / M := fun j ↦ by
      rw [hrest i (Fin.ne_of_val_ne (by omega)) j,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    have hw := (scaledLqGrad_dirac_samp M (1 / M) n sampLast hN_pos hgi hinv_abs hMz_abs).2
    rwa [mul_one_div_cancel (by linarith)] at hw
  have hω_mem : ∀ a ∈ active, ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ω a = ofCoord ![c] := by
    intro a ha
    refine trimmedMeanGD_scaledLqGrad_quarter_mem_Icc M 0 1 (by norm_num) (by norm_num) n
      sampLast (hact_card a ha) (fun i _ ↦ ?_) ⟨0, fun i _ hi0 ↦ ?_⟩
    · by_cases hi0 : i.1 = 0
      · have : i = 0 := Fin.ext hi0; rw [this]; linarith
      · by_cases hi8 : i.1 < 8
        · rw [hgrad_mid i hi0 hi8, coord_zero, neg_zero]
        · rw [hgrad_top i (by omega), coord_ofCoord, Matrix.cons_val_zero]; norm_num
    · have hi0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      by_cases hi8 : i.1 < 8
      · rw [hgrad_mid i hi0' hi8, coord_zero]; norm_num
      · rw [hgrad_top i (by omega), coord_ofCoord, Matrix.cons_val_zero]
  let cOf : Fin 16 → ℝ := fun a ↦ coord (ω a) 0
  have hω_eq : ∀ a ∈ active, ω a = ofCoord ![cOf a] ∧ 0 ≤ cOf a ∧ cOf a ≤ 1 := by
    intro a ha
    obtain ⟨c, hc0, hc1, hωa⟩ := hω_mem a ha
    have hc_eq : cOf a = c := by dsimp only [cOf]; rw [hωa, coord_ofCoord, Matrix.cons_val_zero]
    rw [hc_eq]
    exact ⟨hωa, hc0, hc1⟩
  let a0 : Fin 16 := nearestCluster active ω (wLocal 0)
  let a8 : Fin 16 := nearestCluster active ω (wLocal 8)
  have ha0_mem : a0 ∈ active := nearestCluster_mem hact_ne ω (wLocal 0)
  have ha8_mem : a8 ∈ active := nearestCluster_mem hact_ne ω (wLocal 8)
  have hdist0 : ∀ a ∈ active, ‖wLocal 0 - ω a‖ = 2 - cOf a := fun a ha ↦ by
    obtain ⟨hωa, _, hc1⟩ := hω_eq a ha
    rw [hw0, hωa, ← abs_coord_one_eq_norm, coord_sub, coord_ofCoord, coord_ofCoord,
      Matrix.cons_val_zero, Matrix.cons_val_zero, abs_of_nonneg (by linarith)]
  have hdist8 : ∀ a ∈ active, ‖wLocal 8 - ω a‖ = 1 - cOf a := fun a ha ↦ by
    obtain ⟨hωa, _, hc1⟩ := hω_eq a ha
    rw [hw_top 8 (by decide), hωa, ← abs_coord_one_eq_norm, coord_sub, coord_ofCoord,
      coord_ofCoord, Matrix.cons_val_zero, Matrix.cons_val_zero, abs_of_nonneg (by linarith)]
  have hc_le1 : cOf a8 ≤ cOf a0 := by
    have hle := nearestCluster_le hact_ne ω (wLocal 0) ha8_mem
    change ‖wLocal 0 - ω a0‖ ≤ ‖wLocal 0 - ω a8‖ at hle
    rw [hdist0 a0 ha0_mem, hdist0 a8 ha8_mem] at hle
    linarith
  have hc_le2 : cOf a0 ≤ cOf a8 := by
    have hle := nearestCluster_le hact_ne ω (wLocal 8) ha0_mem
    change ‖wLocal 8 - ω a8‖ ≤ ‖wLocal 8 - ω a0‖ at hle
    rw [hdist8 a8 ha8_mem, hdist8 a0 ha0_mem] at hle
    linarith
  have hω_same : ω a0 = ω a8 := by
    rw [(hω_eq a0 ha0_mem).1, (hω_eq a8 ha8_mem).1, le_antisymm hc_le2 hc_le1]
  let 𝒞' := recluster active ω wLocal
  have h𝒞'0 : 𝒞' 0 = some a0 := recluster_of_nonempty hact_ne ω wLocal 0
  have h𝒞'_top : ∀ i : Fin 16, 8 ≤ i.1 → 𝒞' i = some a8 := fun i hi8 ↦ by
    dsimp only [𝒞']
    rw [recluster_of_nonempty hact_ne, hw_top i hi8, ← hw_top 8 (by decide)]
  rw [refineStep_def]
  dsimp only
  exact mergeClusters_collapse_of_twin 𝒞' ω a0 a8 h𝒞'0 h𝒞'_top hω_same

private lemma multistep_collapse_sixteen {N : ℕ} (hN : 1 ≤ N) (R' : ℕ)
    (samps : Fin (R' + 2) → (i : Fin 16) → Fin N → ℝ)
    (hs0 : ∀ i : Fin 16, 8 ≤ i.1 → ∀ j : Fin N, samps 0 i j = 1 / (8 * Real.sqrt N))
    (hbig : Real.sqrt N / 2 < ∑ j : Fin N, samps (Fin.last (R' + 1)) 0 j)
    (h01 : ∀ j : Fin N, samps (Fin.last (R' + 1)) 0 j = 1 ∨
      samps (Fin.last (R' + 1)) 0 j = -1)
    (hrest : ∀ i : Fin 16, i ≠ 0 → ∀ j : Fin N,
      samps (Fin.last (R' + 1)) i j = if i.1 < 8 then 0 else 1 / (8 * Real.sqrt N)) :
    ¬ EquivOptClustering
      (srFcaResampled (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2)
        (scaledLqGrad (8 * Real.sqrt N)) (fun _ ↦ N) (1 / 4) 1 (1 / 2) 4 1 (R' + 1) 0 samps).1
      (fun i : Fin 16 ↦ if i.1 < 8 then (0 : Fin 2) else 1) := by
  let sampsPrev : Fin (R' + 1) → (i : Fin 16) → Fin N → ℝ := fun r ↦ samps r.castSucc
  have hsPrev0 : ∀ i : Fin 16, 8 ≤ i.1 → ∀ j : Fin N,
      sampsPrev 0 i j = 1 / (8 * Real.sqrt N) := fun i hi j ↦ by
    dsimp only [sampsPrev]; rw [Fin.castSucc_zero]; exact hs0 i hi j
  obtain ⟨hact_ne, hact_card⟩ := srFcaResampled_sixteen_inv hN R' sampsPrev hsPrev0
  rw [srFcaResampled_succ]
  exact refineStep_collapse_sixteen hN _ hact_ne hact_card _ hbig h01 hrest

/-- Counterexample to Multi-step `REFINE()` (`theoretical_results.tex:83–87`): for arbitrary
`ρ₁ ∈ (0, 1)`, `ρ₂ > 0`, `b₂ > 0`, and `n₀ : ℕ`, there exists a genuine 1D, 2-cluster (`m = 16`,
`C = 2`, `c_min = 8`, `t = 4`, `β = 1/4`, `thresh = 1/2`, `μ = L = η = T = 1`, `ε₁ = 0`, `ε₂ = 1`,
`H_grad = 0`) system with `n₀ ≤ minSampleSize n` and satisfying the initialization and refinement
side conditions, such that for EVERY `R : ℕ` with `1 ≤ R`, `((ρ₂ / m^(1 - ρ₁)) * p)^R` is
strictly smaller than the `R`-step resampled misclustering probability under
`resampledMeasure 𝒟 n R`. -/
theorem erratum_multistep_refine_counterexample
    (ρ₁ ρ₂ b₂ : ℝ) (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ < 1) (hρ₂ : 0 < ρ₂) (hb₂ : 0 < b₂)
    (n₀ : ℕ) :
    ∃ (d m C : ℕ) (_ : NeZero d) (_ : NeZero m) (_ : NeZero C)
      (𝒲 : Set (EuclideanSpace ℝ (Fin d))) (μ L D ε₁ ε₂ thresh β η : ℝ)
      (Lcoord : Fin d → ℝ)
      (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (gradF : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
      (𝒟 : Fin m → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (𝒟 i))
      (n : Fin m → ℕ) (CStar : Fin m → Fin C) (t T : ℕ)
      (w₀ : EuclideanSpace ℝ (Fin d)),
      1 < C ∧
      n₀ ≤ minSampleSize n ∧
      IsRegularSampleLoss 𝒲 μ L Lcoord f gradF ∧
      (∀ i w, AEStronglyMeasurable (f w) (𝒟 i)) ∧
      (∀ i, Integrable (f w₀) (𝒟 i)) ∧
      IsBoundedClosedConvex 𝒲 D ∧
      0 < minSampleSize n ∧
      0 < euclidLipNorm Lcoord ∧
      IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂ ∧
      ε₁ < thresh ∧ thresh < ε₂ ∧
      0 < β ∧ β < 1 / 2 ∧
      0 < t ∧ t ≤ minClusterSize CStar ∧
      0 < η ∧ η ≤ 1 / L ∧ w₀ ∈ 𝒲 ∧ 0 < T ∧
      (∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
        |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ 0) ∧
      let Lhat : ℝ := euclidLipNorm Lcoord
      let Δ : ℝ := (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 -
        (1 - μ * η) ^ ((T : ℝ) / 2) * D)
      let B : ℝ := Real.sqrt (2 * Lhat * ε₁ / μ)
      let Δ' : ℝ := Δ - μ * B / 2
      0 < Δ ∧ 0 < Δ' ∧
      1 ≤ ((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * Δ ^ ((4 : ℝ) / 3)) /
        (D ^ ((2 : ℝ) / 3) * Lhat ^ ((2 : ℝ) / 3)) ∧
      1 ≤ min
        (((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * Δ' ^ ((4 : ℝ) / 3)) / D ^ ((2 : ℝ) / 3))
        (((minSampleSize n : ℝ) ^ 2 * Δ' ^ 2) /
          (Lhat ^ 2 * Real.log (minClusterSize CStar : ℝ))) ∧
      ∀ (R : ℕ), 1 ≤ R →
        let p : ℝ := (m : ℝ) * (d : ℝ) * Real.exp (-(minSampleSize n : ℝ) * b₂ * Δ /
          (Lhat * Real.sqrt d))
        ((ρ₂ / (m : ℝ) ^ (1 - ρ₁)) * p) ^ R <
          (resampledMeasure 𝒟 n R).real {samps |
            ¬ EquivOptClustering
              (srFcaResampled 𝒲 gradF n β η thresh t T R w₀ samps).1 CStar} := by
  classical
  let u_req : ℝ := max 1 (n₀ : ℝ)
  let ε_tail : ℝ := (3 / 32 : ℝ) / max 1 (ρ₂ * 16)
  have hε_tail_pos : 0 < ε_tail :=
    div_pos (by norm_num) (lt_max_of_lt_left zero_lt_one)
  obtain ⟨N, hN_ge1, hN_cond1, hN_cond2, hN_cond3, hN_exp⟩ :=
    exists_nat_asymptotic_M (lt_max_of_lt_left zero_lt_one : 0 < u_req)
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (2 : ℝ) ≤ 8)
      (by positivity : 0 < b₂ / 8) hε_tail_pos
  have hN_pos : 0 < N := by omega
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hn₀_le_N : n₀ ≤ N := by
    have hrpow_le : (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num : (2 : ℝ) / 3 ≤ 1)).trans_eq
        (Real.rpow_one _)
    have hq_le : (1 / 8 : ℝ) ^ ((4 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have h4_ge : (1 : ℝ) ≤ (4 : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by norm_num) (by norm_num)
    have hfrac_le : ((N : ℝ) ^ ((2 : ℝ) / 3) * (1 / 8 : ℝ) ^ ((4 : ℝ) / 3)) /
        (4 : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) := by
      calc ((N : ℝ) ^ ((2 : ℝ) / 3) * (1 / 8 : ℝ) ^ ((4 : ℝ) / 3)) / (4 : ℝ) ^ ((2 : ℝ) / 3)
          ≤ ((N : ℝ) * 1) / (4 : ℝ) ^ ((2 : ℝ) / 3) := div_le_div_of_nonneg_right
              (mul_le_mul hrpow_le hq_le (by positivity) hN_real_pos.le) (by positivity)
        _ ≤ (N : ℝ) / 1 := by
            rw [mul_one]
            exact div_le_div_of_nonneg_left hN_real_pos.le zero_lt_one h4_ge
        _ = (N : ℝ) := div_one _
    exact_mod_cast (le_max_right 1 (n₀ : ℝ)).trans (hN_cond2.trans hfrac_le)
  let M : ℝ := 8 * Real.sqrt N
  have hsqrt1 : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1_real
  have hM_ge : 8 ≤ M := by dsimp only [M]; linarith
  have hM_nn : 0 ≤ M := by linarith
  have h2M_pos : 0 < 2 + M := by linarith
  have hinv_abs : |1 / M| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hMz_abs : |M * (1 / M)| ≤ 2 := by
    rw [mul_one_div_cancel (by linarith), abs_one]; norm_num
  let 𝒲 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
  let Lcoord : Fin 1 → ℝ := fun _ ↦ 2 + M
  let zVal : Fin 16 → ℝ := fun i ↦ if i.1 < 8 then 0 else 1 / M
  let 𝒟 : Fin 16 → Measure ℝ := fun i ↦
    if i.1 = 0 then TauCeti.Probability.rademacherMeasure else Measure.dirac (zVal i)
  have h𝒟_prob : ∀ i : Fin 16, IsProbabilityMeasure (𝒟 i) := fun i ↦ by
    dsimp only [𝒟]; split_ifs <;> infer_instance
  let n : Fin 16 → ℕ := fun _ ↦ N
  let CStar : Fin 16 → Fin 2 := fun i ↦ if i.1 < 8 then 0 else 1
  have hreg : IsRegularSampleLoss 𝒲 1 1 Lcoord (scaledLqLoss M) (scaledLqGrad M) :=
    isRegularSampleLoss_scaledLqLoss hM_nn
  have h𝒲 : IsBoundedClosedConvex 𝒲 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num]
    exact isBoundedClosedConvex_closedBall (d := 1) (D₀ := 2) (by norm_num)
  have hn_min : minSampleSize n = N := minSampleSize_const N
  have hLhat_eq : euclidLipNorm Lcoord = 2 + M := euclidLipNorm_one_const h2M_pos.le
  have hLhat_pos : 0 < euclidLipNorm Lcoord := by rw [hLhat_eq]; exact h2M_pos
  have hcmin : minClusterSize CStar = 8 :=
    minClusterSize_two_split (by omega : 8 < 16) (by omega : 8 ≤ 16 - 8)
  have hnode : ∀ i : Fin 16, nodeMinimizer (scaledLqLoss M) 𝒟 𝒲 i =
      if i.1 < 8 then 0 else ofCoord ![1] := fun i ↦ by
    by_cases hi0 : i.1 = 0
    · have h𝒟i : 𝒟 i = TauCeti.Probability.rademacherMeasure := by
        dsimp only [𝒟]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi0 h
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : i.1 < 8) h]
      exact nodeMinimizer_scaledLqLoss_rademacher 𝒟 M h𝒟i
    · have h𝒟i : 𝒟 i = Measure.dirac (zVal i) := by
        dsimp only [𝒟]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi0
      by_cases hi8 : i.1 < 8
      · have hz0 : zVal i = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hi8 h
        rw [hz0] at h𝒟i
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hi8 h,
          nodeMinimizer_scaledLqLoss_dirac 𝒟 M 0 h𝒟i (by norm_num) (by norm_num), mul_zero]
        ext k; fin_cases k; simp
      · have hz1 : zVal i = 1 / M := ite_eq_right_iff.mpr fun h ↦ absurd h hi8
        rw [hz1] at h𝒟i
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi8,
          nodeMinimizer_scaledLqLoss_dirac 𝒟 M (1 / M) h𝒟i hinv_abs hMz_abs,
          mul_one_div_cancel (by linarith)]
  have hclust : IsClusteringStructure (nodeMinimizer (scaledLqLoss M) 𝒟 𝒲) CStar 0 1 := by
    refine ⟨le_rfl, zero_lt_one, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hnode i, hnode j]
      by_cases hi8 : i.1 < 8 <;> by_cases hj8 : j.1 < 8
      · simp [hi8, hj8]
      · exfalso; simp [CStar, hi8, hj8] at hij
      · exfalso; simp [CStar, hi8, hj8] at hij
      · simp [hi8, hj8]
    · rw [hnode i, hnode j]
      by_cases hi8 : i.1 < 8 <;> by_cases hj8 : j.1 < 8
      · exfalso; simp [CStar, hi8, hj8] at hij
      · simp [hi8, hj8, norm_ofCoord_one]
      · simp [hi8, hj8, norm_ofCoord_one]
      · exfalso; simp [CStar, hi8, hj8] at hij
  have hhet : ∀ w ∈ 𝒲, ∀ i : Fin 16, ∀ k : Fin 1,
      |coord (popGrad (scaledLqGrad M) 𝒟 i w -
        clusterPopGrad (scaledLqGrad M) 𝒟 CStar (CStar i) w) k| ≤ 0 := by
    have hconst : ∀ c : Fin 2, (clusterNodes CStar c).Nonempty →
        ∃ g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
          ∀ i ∈ clusterNodes CStar c, ∀ w, popGrad (scaledLqGrad M) 𝒟 i w = g w := by
      intro c _
      fin_cases c
      · refine ⟨fun w ↦ w, fun i hi w ↦ ?_⟩
        have hi8 : i.1 < 8 := by
          have := mem_clusterNodes_iff.mp hi
          dsimp only [CStar] at this
          split_ifs at this with h
          · exact h
          · exact absurd this (by decide)
        by_cases hi0 : i.1 = 0
        · exact popGrad_scaledLqGrad_rademacher 𝒟 M
            (by dsimp only [𝒟]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi0 h) w
        · have h𝒟i : 𝒟 i = Measure.dirac 0 := by
            dsimp only [𝒟, zVal]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
              ite_eq_left_iff.mpr fun h ↦ absurd hi8 h]
          rw [popGrad_scaledLqGrad_dirac 𝒟 M 0 h𝒟i (by norm_num), mul_zero]
          ext k; fin_cases k; simp
      · refine ⟨fun w ↦ w - ofCoord ![1], fun i hi w ↦ ?_⟩
        have hi8 : ¬ i.1 < 8 := by
          have := mem_clusterNodes_iff.mp hi
          dsimp only [CStar] at this
          split_ifs at this with h
          · exact absurd this (by decide)
          · exact h
        have hi0 : i.1 ≠ 0 := by omega
        have h𝒟i : 𝒟 i = Measure.dirac (1 / M) := by
          dsimp only [𝒟, zVal]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hi8]
        rw [popGrad_scaledLqGrad_dirac 𝒟 M (1 / M) h𝒟i hinv_abs,
          mul_one_div_cancel (by linarith)]
    intro w _ i k
    exact het_zero_of_const_popGrad (scaledLqGrad M) 𝒟 CStar hconst w i k
  have hΔ_eq : ((1 : ℝ) / 2) * (min ((1 / 2 : ℝ) - 0) (1 - 1 / 2) / 2 -
      (1 - 1 * 1) ^ (((1 : ℕ) : ℝ) / 2) * 4) = 1 / 8 := by
    norm_num [Real.zero_rpow]
  have hB_eq : Real.sqrt (2 * euclidLipNorm Lcoord * 0 / 1) = 0 := by simp
  have hΔ'_eq : (1 / 8 : ℝ) - 1 * 0 / 2 = 1 / 8 := by norm_num
  have hside1 : 1 ≤
      ((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * (1 / 8 : ℝ) ^ ((4 : ℝ) / 3)) /
        ((4 : ℝ) ^ ((2 : ℝ) / 3) * euclidLipNorm Lcoord ^ ((2 : ℝ) / 3)) := by
    rw [hn_min, hLhat_eq]
    exact (le_max_left 1 (n₀ : ℝ)).trans hN_cond1
  have hside2 : 1 ≤ min
      (((minSampleSize n : ℝ) ^ ((2 : ℝ) / 3) * (1 / 8 : ℝ) ^ ((4 : ℝ) / 3)) /
        (4 : ℝ) ^ ((2 : ℝ) / 3))
      (((minSampleSize n : ℝ) ^ 2 * (1 / 8 : ℝ) ^ 2) /
        (euclidLipNorm Lcoord ^ 2 * Real.log (minClusterSize CStar : ℝ))) := by
    rw [hn_min, hLhat_eq, hcmin]
    exact le_min ((le_max_left 1 (n₀ : ℝ)).trans hN_cond2)
      ((le_max_left 1 (n₀ : ℝ)).trans hN_cond3)
  let BigSum0 : Set ((i : Fin 16) → Fin N → ℝ) :=
    {samp | Real.sqrt N / 2 < ∑ j : Fin N, samp 0 j}
  let GoodAE : Set ((i : Fin 16) → Fin N → ℝ) := {samp |
    (∀ i ∈ ({0} : Finset (Fin 16)), ∀ j : Fin N, samp i j = 1 ∨ samp i j = -1) ∧
    (∀ i : Fin 16, i ∉ ({0} : Finset (Fin 16)) → ∀ j : Fin N, samp i j = zVal i)}
  have hBad0_meas : MeasurableSet (BigSum0 ∩ GoodAE) :=
    measurableSet_bigSum_inter_goodAE 16 N 0 zVal
  have hBad0_prob : (3 / 32 : ℝ) ≤ (globalMeasure 𝒟 n).real (BigSum0 ∩ GoodAE) :=
    globalMeasure_rademacher_dirac_bigSum_ge hN_pos 𝒟 0 zVal rfl
      (fun i hi ↦ by
        have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        dsimp only [𝒟]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi0)
  have hGc_single : (globalMeasure 𝒟 n) GoodAEᶜ = 0 :=
    globalMeasure_posBigSum_compl_null 𝒟 n {0} zVal
      (fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; rfl)
      (fun i hi ↦ by
        have hi0 : i.1 ≠ 0 := fun h ↦ hi (Finset.mem_singleton.mpr (Fin.ext h))
        dsimp only [𝒟]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi0)
  let G_top : Set ((i : Fin 16) → Fin N → ℝ) :=
    {samp | ∀ i : Fin 16, 8 ≤ i.1 → ∀ j : Fin N, samp i j = 1 / M}
  have hG_top_meas : MeasurableSet G_top := by
    have heq : G_top = ⋂ i : {i : Fin 16 // 8 ≤ i.1}, ⋂ j : Fin N,
        (fun samp : (i' : Fin 16) → Fin N → ℝ ↦ samp i.1 j) ⁻¹' {1 / M} := by
      ext samp; simp [G_top]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    exact ((measurable_pi_apply j).comp (measurable_pi_apply i.1))
      (measurableSet_singleton (1 / M))
  have hGood_sub_top : GoodAE ⊆ G_top := fun samp ⟨_, hgrest⟩ i hi8 j ↦ by
    have hi0 : i ∉ ({0} : Finset (Fin 16)) := by
      rw [Finset.mem_singleton]
      intro h; subst h; omega
    have hEq := hgrest i hi0 j
    simpa [zVal, show ¬ i.1 < 8 by omega] using hEq
  have hG_top_null : (globalMeasure 𝒟 n) G_topᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hGood_sub_top) hGc_single
  refine ⟨1, 16, 2, inferInstance, inferInstance, inferInstance, 𝒲, 1, 1, 4, 0, 1, 1 / 2,
    1 / 4, 1, Lcoord, scaledLqLoss M, scaledLqGrad M, 𝒟, h𝒟_prob, n, CStar, 4, 1, 0,
    by decide, hn_min ▸ hn₀_le_N, hreg,
    fun i w ↦ aestronglyMeasurable_mul_scaledLqLoss 𝒟 1 M i w |>.congr
      (Eventually.of_forall fun z ↦ by simp),
    fun i ↦ (integrable_mul_scaledLqLoss 𝒟 1 M i 0).congr
      (Eventually.of_forall fun z ↦ by simp),
    h𝒲, hn_min ▸ hN_pos, hLhat_pos, hclust, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by rw [hcmin]; norm_num, zero_lt_one, by norm_num,
    Metric.mem_closedBall_self (by norm_num), zero_lt_one, hhet, ?_⟩
  dsimp only
  rw [hΔ_eq, hB_eq, hΔ'_eq]
  refine ⟨by norm_num, by norm_num, hside1, hside2, ?_⟩
  intro R hR
  obtain ⟨R', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R ≠ 0)
  rw [hn_min, hLhat_eq, Nat.cast_one, Nat.cast_ofNat, Real.sqrt_one, mul_one, mul_one]
  let p : ℝ := (16 : ℝ) * Real.exp (-(N : ℝ) * b₂ * (1 / 8) / (2 + M))
  let x : ℝ := (ρ₂ / (16 : ℝ) ^ (1 - ρ₁)) * p
  have hx_nn : 0 ≤ x := by dsimp only [x, p]; positivity
  have hexp_eq :
      -(N : ℝ) * b₂ * (1 / 8) / (2 + M) = -(b₂ / 8) * (N : ℝ) / (2 + 8 * Real.sqrt N) := by
    dsimp only [M]; ring
  have hx_lt : x < 3 / 32 := by
    have hm_pow : 1 ≤ (16 : ℝ) ^ (1 - ρ₁) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have hρ_div : ρ₂ / (16 : ℝ) ^ (1 - ρ₁) ≤ ρ₂ := div_le_self hρ₂.le hm_pow
    have hprod_le : x ≤ max 1 (ρ₂ * 16) *
        Real.exp (-(b₂ / 8) * (N : ℝ) / (2 + 8 * Real.sqrt N)) := by
      dsimp only [x, p]
      rw [hexp_eq]
      calc (ρ₂ / (16 : ℝ) ^ (1 - ρ₁)) *
            ((16 : ℝ) * Real.exp (-(b₂ / 8) * (N : ℝ) / (2 + 8 * Real.sqrt N)))
          ≤ ρ₂ * ((16 : ℝ) * Real.exp (-(b₂ / 8) * (N : ℝ) / (2 + 8 * Real.sqrt N))) :=
            mul_le_mul_of_nonneg_right hρ_div (by positivity)
        _ = (ρ₂ * 16) * Real.exp (-(b₂ / 8) * (N : ℝ) / (2 + 8 * Real.sqrt N)) := by ring
        _ ≤ max 1 (ρ₂ * 16) * Real.exp (-(b₂ / 8) * (N : ℝ) / (2 + 8 * Real.sqrt N)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    have hmax_pos : 0 < max 1 (ρ₂ * 16) := lt_max_of_lt_left zero_lt_one
    have hlt : max 1 (ρ₂ * 16) *
        Real.exp (-(b₂ / 8) * (N : ℝ) / (2 + 8 * Real.sqrt N)) < 3 / 32 :=
      (mul_comm (max 1 (ρ₂ * 16)) _).trans_lt ((lt_div_iff₀ hmax_pos).mp hN_exp)
    exact hprod_le.trans_lt hlt
  have hx_pow_lt : x ^ (R' + 1) < 3 / 32 :=
    (pow_le_of_le_one hx_nn (by linarith) (Nat.succ_ne_zero R')).trans_lt hx_lt
  let S_last : Set (Fin (R' + 2) → (i : Fin 16) → Fin N → ℝ) :=
    Function.eval (Fin.last (R' + 1)) ⁻¹' (BigSum0 ∩ GoodAE)
  let S₀ : Set (Fin (R' + 2) → (i : Fin 16) → Fin N → ℝ) :=
    Function.eval (0 : Fin (R' + 2)) ⁻¹' G_top
  have hS_last_prob : (3 / 32 : ℝ) ≤ (resampledMeasure 𝒟 n (R' + 1)).real S_last := by
    have hmp := measurePreserving_eval (fun _ : Fin (R' + 2) ↦ globalMeasure 𝒟 n)
      (Fin.last (R' + 1))
    have hpre : (resampledMeasure 𝒟 n (R' + 1)).real S_last =
        (globalMeasure 𝒟 n).real (BigSum0 ∩ GoodAE) := by
      rw [resampledMeasure_def, Measure.real, Measure.real,
        hmp.measure_preimage hBad0_meas.nullMeasurableSet]
    exact hBad0_prob.trans_eq hpre.symm
  have hS₀_null : (resampledMeasure 𝒟 n (R' + 1)) S₀ᶜ = 0 := by
    rw [resampledMeasure_def]
    exact measure_pi_eval_compl_null (fun _ : Fin (R' + 2) ↦ globalMeasure 𝒟 n)
      (0 : Fin (R' + 2)) hG_top_meas hG_top_null
  have : IsProbabilityMeasure (resampledMeasure 𝒟 n (R' + 1)) :=
    isProbabilityMeasure_resampledMeasure 𝒟 n (R' + 1)
  have hJoint_prob : (3 / 32 : ℝ) ≤ (resampledMeasure 𝒟 n (R' + 1)).real (S_last ∩ S₀) :=
    hS_last_prob.trans
      (measureReal_inter_ge_of_compl_null (resampledMeasure 𝒟 n (R' + 1)) hS₀_null)
  have hsub_fail : S_last ∩ S₀ ⊆ {samps |
      ¬ EquivOptClustering
        (srFcaResampled 𝒲 (scaledLqGrad M) n (1 / 4) 1 (1 / 2) 4 1 (R' + 1) 0 samps).1
        CStar} := by
    intro samps ⟨⟨hbig, hg0_all, hgrest⟩, htop0⟩
    have h01 : ∀ j : Fin N, samps (Fin.last (R' + 1)) 0 j = 1 ∨
        samps (Fin.last (R' + 1)) 0 j = -1 := hg0_all 0 (by simp)
    have hrest' : ∀ i : Fin 16, i ≠ 0 → ∀ j : Fin N,
        samps (Fin.last (R' + 1)) i j = if i.1 < 8 then 0 else 1 / M := fun i hi j ↦
      hgrest i (by simpa [Finset.mem_singleton] using hi) j
    exact multistep_collapse_sixteen hN_ge1 R' samps htop0 hbig h01 hrest'
  have hmono : (resampledMeasure 𝒟 n (R' + 1)).real (S_last ∩ S₀) ≤
      (resampledMeasure 𝒟 n (R' + 1)).real {samps |
        ¬ EquivOptClustering
          (srFcaResampled 𝒲 (scaledLqGrad M) n (1 / 4) 1 (1 / 2) 4 1 (R' + 1) 0 samps).1
          CStar} :=
    measureReal_mono hsub_fail (measure_ne_top _ _)
  exact hx_pow_lt.trans_le (hJoint_prob.trans hmono)

end MultiStepRefine

end Papers.arxiv_2210_11538

end
